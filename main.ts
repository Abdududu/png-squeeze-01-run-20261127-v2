// png-squeeze v2 — lossless PNG re-encoder.
// Fresh implementation from the FILTER-PLAN spec (analysis-v2) + the kit's
// documented formats. Node 22 builtins only. Reads 8 screenshots from
// /input/<id>/image.png (or MAKEFUN_INPUT_DIR) and writes the smallest
// lossless re-encoding to /output/<id>/image.png (or MAKEFUN_OUTPUT_DIR).
// Deterministic: fixed work budgets per instance, never the wall clock.
//
// Pipeline per instance:
//   1. decode PNG -> RGBA, classify theme (flat/rich/alpha/grey)
//   2. enumerate forms (palette by count/luminance when <=256 colours,
//      channel form otherwise), each with two filter candidates:
//      fixed-0 and strip-greedy (72-row strips, marginal zlib-6 cost)
//   3. score candidates by Node zlib-9 file bytes, keep the smallest
//   4. optimal-parse DEFLATE (V5 structured finder on small streams,
//      V1 chain finder on the big rich stream), iterated dynamic Huffman,
//      greedy block splitting, per-instance zlib-9 fallback
//   5. self-check by inflate, assemble PNG, write

import { readFileSync, writeFileSync, mkdirSync } from 'node:fs';
import { deflateSync, deflateRawSync, inflateSync } from 'node:zlib';
import { join } from 'node:path';

// ---------------------------------------------------------------------------
// DEFLATE code tables (RFC 1951). Length code c covers [LEN_BASE[c],
// LEN_BASE[c+1]-1] (code 28 is exactly 258); distance code likewise.
// ---------------------------------------------------------------------------
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];

// Length code (0..28, symbol 257+c) for a match length 3..258.
function lenCode(len) {
  for (let c = 0; c < 29; c++) {
    const hi = c === 28 ? 258 : LEN_BASE[c + 1] - 1;
    if (len <= hi) return c;
  }
  return 28;
}
// Distance code (0..29) for a distance 1..32768.
function distCode(dist) {
  for (let c = 0; c < 30; c++) {
    if (dist <= DIST_BASE[c] + (1 << DIST_EXTRA[c]) - 1) return c;
  }
  return 29;
}
// Largest length using length-code c that is <= limit.
function lenCodeMax(c, limit) {
  const hi = c === 28 ? 258 : LEN_BASE[c + 1] - 1;
  return hi < limit ? hi : limit;
}

// ---------------------------------------------------------------------------
// Checksums
// ---------------------------------------------------------------------------
const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();

function crc32(bytes, start = 0, end = bytes.length) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

function adler32(buf) {
  let a = 1, b = 0;
  for (let i = 0; i < buf.length;) {
    const end = Math.min(buf.length, i + 5552);
    for (; i < end; i++) { a += buf[i]; b += a; }
    a %= 65521; b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

// ---------------------------------------------------------------------------
// Bit writer: LSB-first DEFLATE packing. Codes are stored pre-reversed
// (see canonicalCodes) so writing a code is one writeBits call.
// ---------------------------------------------------------------------------
class BitWriter {
  constructor() { this.bytes = []; this.acc = 0; this.nbits = 0; }
  writeBits(value, count) {
    this.acc |= (value & ((1 << count) - 1)) << this.nbits;
    this.nbits += count;
    while (this.nbits >= 8) {
      this.bytes.push(this.acc & 0xff);
      this.acc >>>= 8;
      this.nbits -= 8;
    }
  }
  writeCode(revCode, len) { this.writeBits(revCode, len); }
  align() {
    if (this.nbits > 0) { this.bytes.push(this.acc & 0xff); this.acc = 0; this.nbits = 0; }
  }
  // Total bits written so far (including the partial byte).
  get bitLength() { return this.bytes.length * 8 + this.nbits; }
  toUint8() { return Uint8Array.from(this.bytes); }
}

function reverseBits(code, len) {
  let rev = 0;
  for (let i = 0; i < len; i++) rev = (rev << 1) | ((code >> i) & 1);
  return rev;
}

// ---------------------------------------------------------------------------
// PNG codec (subset the contest accepts): signature, IHDR, PLTE, tRNS,
// IDAT (one zlib stream), IEND. Bit depth 8, non-interlaced.
// ---------------------------------------------------------------------------
const PNG_SIG = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
const CHANNELS = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };

function pngOf(chunks) {
  let size = PNG_SIG.length;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(PNG_SIG, 0);
  let at = PNG_SIG.length;
  const ascii = (s) => [s.charCodeAt(0), s.charCodeAt(1), s.charCodeAt(2), s.charCodeAt(3)];
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    out.set(ascii(type), at + 4);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}

function ihdrOf(width, height, colourType) {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}

function paeth(a, b, c) {
  const p = a + b - c;
  const pa = p > a ? p - a : a - p;
  const pb = p > b ? p - b : b - p;
  const pc = p > c ? p - c : c - p;
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

// Unfilter one row (filter type ft) into samples. `prev` is the row above
// (already unfiltered) or null. All arithmetic mod 256 (Uint8Array wraps).
function unfilterRow(ft, src, srcOff, dst, dstOff, prev, stride, bpp) {
  if (ft === 0) {
    dst.set(src.subarray(srcOff, srcOff + stride), dstOff);
  } else if (ft === 1) {
    for (let i = 0; i < stride; i++) dst[dstOff + i] = src[srcOff + i] + (i >= bpp ? dst[dstOff + i - bpp] : 0);
  } else if (ft === 2) {
    for (let i = 0; i < stride; i++) dst[dstOff + i] = src[srcOff + i] + (prev === null ? 0 : prev[i]);
  } else if (ft === 3) {
    for (let i = 0; i < stride; i++) {
      dst[dstOff + i] = src[srcOff + i] + (((i >= bpp ? dst[dstOff + i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
    }
  } else {
    for (let i = 0; i < stride; i++) {
      const a = i >= bpp ? dst[dstOff + i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      dst[dstOff + i] = src[srcOff + i] + paeth(a, b, c);
    }
  }
}

// Decode a contest PNG to RGBA. Returns {width, height, rgba} or throws.
function decodePng(bytes) {
  if (bytes.length < 8 || !PNG_SIG.every((b, i) => bytes[i] === b)) throw new Error('bad PNG signature');
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8;
  let header = null, palette = null, trns = null;
  const idat = [];
  let ended = false;
  while (at < bytes.length) {
    if (ended) throw new Error('bytes after IEND');
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    if (at + 12 + len > bytes.length) throw new Error('truncated chunk');
    if (crc32(bytes, at + 4, at + 8 + len) !== view.getUint32(at + 8 + len)) throw new Error(`bad CRC in ${type}`);
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (type === 'IHDR') {
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      header = { width: dv.getUint32(0), height: dv.getUint32(4), depth: data[8], colourType: data[9], interlace: data[12] };
      if (header.depth !== 8 || !(header.colourType in CHANNELS) || header.interlace !== 0) throw new Error('unsupported IHDR');
    } else if (type === 'PLTE') palette = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idat.push(data);
    else if (type === 'IEND') ended = true;
    else throw new Error(`unexpected chunk ${type}`);
  }
  if (!ended || !header || idat.length === 0) throw new Error('incomplete PNG');
  const { width, height, colourType } = header;
  const bpp = CHANNELS[colourType];
  const stride = width * bpp;
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat), { maxOutputLength: height * (stride + 1) + 1 });
  if (raw.length !== height * (stride + 1)) throw new Error('IDAT inflates to wrong size');
  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    if (ft > 4) throw new Error(`bad filter type ${ft} on row ${y}`);
    unfilterRow(ft, raw, y * (stride + 1) + 1, samples, y * stride, y > 0 ? samples.subarray((y - 1) * stride, y * stride) : null, stride, bpp);
  }
  const n = width * height;
  const rgba = new Uint8Array(n * 4);
  if (colourType === 6) rgba.set(samples);
  else if (colourType === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s]; rgba[d + 1] = samples[s + 1]; rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (colourType === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = rgba[d + 1] = rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[s];
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    const entries = palette.length / 3;
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i];
      if (e >= entries) throw new Error('palette index out of range');
      rgba[d] = palette[e * 3]; rgba[d + 1] = palette[e * 3 + 1]; rgba[d + 2] = palette[e * 3 + 2];
      rgba[d + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
  }
  return { width, height, rgba };
}

// ---------------------------------------------------------------------------
// Image analysis + forms
// ---------------------------------------------------------------------------

// What the image holds: opacity, greyness, and its colours when <= 256.
function analyse(rgba) {
  const n = rgba.length >>> 2;
  let opaque = true, grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = (rgba[d] << 24) | (rgba[d + 1] << 16) | (rgba[d + 2] << 8) | rgba[d + 3];
      const k = counts.get(c);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(c, 1);
      } else counts.set(c, k + 1);
    }
  }
  const colours = many ? null : [...counts.entries()].map(([word, count]) => ({
    r: (word >>> 24) & 0xff, g: (word >>> 16) & 0xff, b: (word >>> 8) & 0xff, a: word & 0xff, word, count,
  }));
  return { opaque, grey, colours };
}

// The one fully transparent value the image may key by tRNS instead of an
// alpha channel, or null. (Same rule as the kit: every non-opaque pixel is
// that exact value at alpha 0, and no opaque pixel shares the value.)
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

// Samples in colour type ct (0, 2, 4 or 6) from RGBA.
function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) { out[s] = rgba[d]; out[s + 1] = rgba[d + 3]; }
    else { out[s] = rgba[d]; out[s + 1] = rgba[d + 1]; out[s + 2] = rgba[d + 2]; }
  }
  return out;
}

// Palette entries in trial order: transparent ones first (by alpha), then
// by count (descending) or luminance (ascending), word as tie-break.
function paletteForm(rgba, colours, order) {
  const lum = (c) => 299 * c.r + 587 * c.g + 114 * c.b;
  const entries = [...colours].sort((x, y) => {
    const ta = x.a === 255 ? 1 : 0, tb = y.a === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.a !== y.a) return x.a - y.a;
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.r; plte[i * 3 + 1] = c.g; plte[i * 3 + 2] = c.b;
    if (c.a !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.a);
  const n = rgba.length >>> 2;
  const indices = new Uint8Array(n);
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    indices[i] = index.get((rgba[d] << 24) | (rgba[d + 1] << 16) | (rgba[d + 2] << 8) | rgba[d + 3]);
  }
  return { plte, trns, indices };
}

// The forms an image can be written in: palette forms when <= 256 colours
// (a non-grey image takes palette only), then the channel form.
function formsOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    for (const order of ['count', 'luminance']) {
      const p = paletteForm(rgba, colours, order);
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct, trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns });
  return forms;
}

// Theme of an image, from its own pixels (flat <=256 colours, else grey,
// alpha when any transparency, rich otherwise). Used only to pick the
// per-instance work budget — never for correctness.
function themeOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  if (colours !== null) return 'flat';
  if (grey) return 'grey';
  return opaque ? 'rich' : 'alpha';
}

// ---------------------------------------------------------------------------
// Filters. filterRow writes one row filtered by type into out.
// ---------------------------------------------------------------------------
function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) { out.set(cur); return; }
  if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  } else if (type === 3) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = cur[i] - paeth(a, b, c);
    }
  }
}

function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}

// Distinct neighbouring-byte-pairs cost of a filtered row (cheap proxy).
function pairsOf(row, seen, stamp) {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (seen[pair] !== stamp) { seen[pair] = stamp; n++; }
  }
  return n;
}

const BRUTE_CONTEXT = 32768;

// One row's filter by `choice`: a fixed type, or 'minsum' / 'pairs' /
// 'brute' (per-row best by signed sum, by distinct pairs, or by zlib-4
// size with the previous 32 KiB as dictionary). Writes the filter byte
// and the filtered row into raw at row offset `at`.
function filterOneRow(samples, width, height, bpp, y, choice, raw, at, seen, stampRef) {
  const stride = width * bpp;
  const cur = samples.subarray(y * stride, (y + 1) * stride);
  const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
  if (typeof choice === 'number') {
    raw[at] = choice;
    filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
    return choice;
  }
  const trial = [new Uint8Array(stride), new Uint8Array(stride), new Uint8Array(stride), new Uint8Array(stride), new Uint8Array(stride)];
  const before = raw.subarray(Math.max(0, at - BRUTE_CONTEXT), at);
  let type = 0, best = Infinity;
  for (let t = 0; t < 5; t++) {
    filterRow(t, cur, prev, bpp, trial[t]);
    let cost;
    if (choice === 'minsum') cost = signedSum(trial[t]);
    else if (choice === 'pairs') cost = pairsOf(trial[t], seen, ++stampRef.v);
    else {
      const rowBuf = Buffer.alloc(stride + 1);
      rowBuf[0] = t;
      rowBuf.set(trial[t], 1);
      cost = deflateSync(rowBuf, before.length === 0 ? { level: 4, memLevel: 9 } : { level: 4, memLevel: 9, dictionary: before }).length;
    }
    if (cost < best) { best = cost; type = t; }
  }
  raw[at] = type;
  raw.set(trial[type], at + 1);
  return type;
}

// A whole image's filtered stream with one fixed filter on every row.
function fixedStream(samples, width, height, bpp, type) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    raw[y * (stride + 1)] = type;
    filterRow(type, cur, prev, bpp, raw.subarray(y * (stride + 1) + 1, (y + 1) * (stride + 1)));
  }
  return raw;
}

// Strip-greedy filter (FILTER-PLAN §5): one filter choice per strip of H
// rows. Each strip tries 7 candidates — fixed 0..4 for the whole strip and
// per-row minsum / pairs — scored by the marginal zlib-6 length
// of the strip given the already-chosen stream (last 32 KiB) as the
// dictionary. The winner's bytes are kept; cost is ~70 small compressions.
function stripGreedyStream(samples, width, height, bpp, stripH = 72) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const seen = new Uint32Array(65536);
  const stampRef = { v: 0 };
  const stripBytes = stripH * (stride + 1);
  for (let y0 = 0; y0 < height; y0 += stripH) {
    const y1 = Math.min(height, y0 + stripH);
    const rows = y1 - y0;
    const at0 = y0 * (stride + 1);
    const dict = raw.subarray(Math.max(0, at0 - BRUTE_CONTEXT), at0);
    let bestBuf = null, bestLen = Infinity;
    // Candidate 1..5: fixed filter for the whole strip.
    for (let t = 0; t < 5; t++) {
      const buf = new Uint8Array(rows * (stride + 1));
      for (let y = y0; y < y1; y++) {
        const cur = samples.subarray(y * stride, (y + 1) * stride);
        const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
        buf[(y - y0) * (stride + 1)] = t;
        filterRow(t, cur, prev, bpp, buf.subarray((y - y0) * (stride + 1) + 1, (y - y0 + 1) * (stride + 1)));
      }
      const len = deflateSync(buf, dict.length === 0 ? { level: 6 } : { level: 6, dictionary: dict }).length;
      if (len < bestLen) { bestLen = len; bestBuf = buf; }
    }
    // Candidates 6..7: per-row adaptive choice inside the strip. Only
    // the cheap proxies (min-sum, distinct-pairs). The per-row brute
    // candidate was measured at +1.87 mean points for +7.0 s CPU (run 4:
    // 55.3 s total) — NOT worth it: the 60 s budget is a hard wall and a
    // timeout forfeits the entry, so the shipped plan keeps the ~12 s
    // margin (run 3: 48.3 s, 730.681).
    for (const choice of ['minsum', 'pairs']) {
      const buf = new Uint8Array(rows * (stride + 1));
      for (let y = y0; y < y1; y++) filterOneRow(samples, width, height, bpp, y, choice, buf, (y - y0) * (stride + 1), seen, stampRef);
      const len = deflateSync(buf, dict.length === 0 ? { level: 6 } : { level: 6, dictionary: dict }).length;
      if (len < bestLen) { bestLen = len; bestBuf = buf; }
    }
    raw.set(bestBuf, at0);
  }
  return raw;
}

// ---------------------------------------------------------------------------
// Huffman: length-limited codes, canonical assignment, fixed tables.
// ---------------------------------------------------------------------------

// Exact length-limited Huffman by DP over Kraft units. Only used for small
// alphabets (the code-length code, maxLen 7); the lit/dist alphabets use
// the heap + repair below and fall back to fixed tables when infeasible.
function lengthLimitedLengthsDP(counts, maxLen) {
  const syms = [];
  for (let i = 0; i < counts.length; i++) if (counts[i] > 0) syms.push(i);
  const n = syms.length;
  const out = new Array(counts.length).fill(0);
  if (n === 0) return out;
  if (n === 1) { out[syms[0]] = 1; return out; }
  if (n > (1 << maxLen)) return null;
  const U = 1 << maxLen;
  let dp = new Float64Array(U + 1).fill(Infinity);
  dp[0] = 0;
  const choice = new Uint8Array(n * (U + 1));
  for (let si = 0; si < n; si++) {
    const w = counts[syms[si]];
    const ndp = new Float64Array(U + 1).fill(Infinity);
    for (let u = 0; u <= U; u++) {
      const base = dp[u];
      if (!isFinite(base)) continue;
      for (let len = 1; len <= maxLen; len++) {
        const nu = u + (1 << (maxLen - len));
        if (nu > U) continue;
        const nc = base + w * len;
        if (nc < ndp[nu]) { ndp[nu] = nc; choice[si * (U + 1) + nu] = len; }
      }
    }
    dp = ndp;
  }
  if (!isFinite(dp[U])) return null;
  let u = U;
  for (let si = n - 1; si >= 0; si--) {
    const len = choice[si * (U + 1) + u];
    out[syms[si]] = len;
    u -= 1 << (maxLen - len);
  }
  return out;
}

// Standard Huffman lengths, then a length-limit repair: clamp over-long
// codes to maxLen, then lengthen leaves (longest first, smallest count on
// a tie) until the Kraft sum is exactly 1, counted in integer units of
// 2^-maxLen. Returns null when the distribution is infeasible or the
// greedy repair gets stuck (caller falls back to fixed tables, or to the
// exact DP for small alphabets).
function lengthLimitedLengths(counts, maxLen = 15) {
  const n = counts.length;
  const lengths = new Array(n).fill(0);
  const syms = [];
  for (let i = 0; i < counts.length; i++) if (counts[i] > 0) syms.push(i);
  if (syms.length === 0) return lengths;
  if (syms.length === 1) { lengths[syms[0]] = 1; return lengths; }
  // Huffman tree with a binary min-heap (ordered by weight, then symbol).
  // A full re-sort per push would be O(n^2 log n) over the whole build and
  // is called once per block per iteration — the heap keeps it O(n log n).
  const heap = [];
  const cmp = (a, b) => a.w - b.w || (a.sym ?? 1e9) - (b.sym ?? 1e9);
  const heapPush = (x) => {
    heap.push(x);
    let i = heap.length - 1;
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (cmp(heap[p], heap[i]) <= 0) break;
      const t = heap[p]; heap[p] = heap[i]; heap[i] = t;
      i = p;
    }
  };
  const heapPop = () => {
    const top = heap[0];
    const last = heap.pop();
    if (heap.length > 0) {
      heap[0] = last;
      let i = 0;
      for (;;) {
        const l = 2 * i + 1, r = l + 1;
        let m = i;
        if (l < heap.length && cmp(heap[l], heap[m]) < 0) m = l;
        if (r < heap.length && cmp(heap[r], heap[m]) < 0) m = r;
        if (m === i) break;
        const t = heap[m]; heap[m] = heap[i]; heap[i] = t;
        i = m;
      }
    }
    return top;
  };
  for (const s of syms) heapPush({ w: counts[s], sym: s });
  while (heap.length > 1) {
    const a = heapPop(), b = heapPop();
    heapPush({ w: a.w + b.w, left: a, right: b });
  }
  const assign = (node, depth) => {
    if (node.sym !== undefined) { lengths[node.sym] = depth; return; }
    assign(node.left, depth + 1);
    assign(node.right, depth + 1);
  };
  assign(heap[0], 0);
  for (const s of syms) if (lengths[s] === 0) lengths[s] = 1;
  let maxL = 0;
  for (const s of syms) if (lengths[s] > maxL) maxL = lengths[s];
  if (maxL <= maxLen) return lengths;
  const lens = lengths.map((l) => (l > maxLen ? maxLen : l));
  const target = 1 << maxLen;
  let units = 0;
  for (const sym of syms) units += 1 << (maxLen - lens[sym]);
  let guard = 0;
  while (units > target) {
    if (++guard > 100000) return maxLen <= 7 ? lengthLimitedLengthsDP(counts, maxLen) : null;
    const excess = units - target;
    let best = -1, bestRed = 0;
    for (const sym of syms) {
      const l = lens[sym];
      if (l >= maxLen) continue;
      const red = 1 << (maxLen - l - 1);
      if (red > excess) continue;
      if (best < 0 || l > lens[best] || (l === lens[best] && counts[sym] < counts[best])) {
        best = sym; bestRed = red;
      }
    }
    if (best < 0) return maxLen <= 7 ? lengthLimitedLengthsDP(counts, maxLen) : null;
    lens[best]++;
    units -= bestRed;
  }
  return lens;
}

function kraftOk(lengths) {
  let sum = 0;
  for (const l of lengths) if (l > 0) sum += 2 ** -l;
  return Math.abs(sum - 1) < 1e-9;
}

// Canonical codes from lengths. Returns {codes, revCodes, lens}: codes are
// MSB-first, revCodes are bit-reversed for LSB-first DEFLATE output.
function canonicalCodes(lengths) {
  let maxLen = 0;
  for (const l of lengths) if (l > maxLen) maxLen = l;
  const blCount = new Array(maxLen + 1).fill(0);
  for (const l of lengths) if (l > 0) blCount[l]++;
  const nextCode = new Array(maxLen + 1).fill(0);
  let code = 0;
  for (let b = 1; b <= maxLen; b++) {
    code = (code + blCount[b - 1]) << 1;
    nextCode[b] = code;
  }
  const codes = new Array(lengths.length).fill(0);
  const revCodes = new Array(lengths.length).fill(0);
  for (let i = 0; i < lengths.length; i++) {
    const l = lengths[i];
    if (l > 0) {
      codes[i] = nextCode[l]++;
      revCodes[i] = reverseBits(codes[i], l);
    }
  }
  return { codes, revCodes, lens: lengths };
}

function fixedTables() {
  const litLen = new Array(288).fill(0);
  for (let i = 0; i < 144; i++) litLen[i] = 8;
  for (let i = 144; i < 256; i++) litLen[i] = 9;
  for (let i = 256; i < 280; i++) litLen[i] = 7;
  for (let i = 280; i < 288; i++) litLen[i] = 8;
  const distLen = new Array(32).fill(5);
  return { lit: canonicalCodes(litLen), dist: canonicalCodes(distLen) };
}

// Order the code-length alphabet is transmitted in (RFC 1951).
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

// Plan a dynamic header for lit/dist lengths: RLE tokens (16/17/18) for
// the length sequence, plus the code-length code (max 7). Returns null
// when the CL code cannot be built (caller falls back to a fixed block).
function planDynamicHeader(litLens, distLens) {
  let hlit = 29;
  while (hlit > 0 && litLens[256 + hlit] === 0) hlit--;
  let hdist = 29;
  while (hdist > 0 && distLens[hdist] === 0) hdist--;
  const seq = litLens.slice(0, 257 + hlit).concat(distLens.slice(0, 1 + hdist));
  const tokens = [];
  let i = 0;
  while (i < seq.length) {
    const v = seq[i];
    let run = 1;
    while (i + run < seq.length && seq[i + run] === v) run++;
    if (v === 0) {
      let left = run;
      while (left >= 11) { const m = Math.min(138, left); tokens.push([18, m]); left -= m; }
      if (left >= 3) { tokens.push([17, left]); left = 0; }
      while (left > 0) { tokens.push([0, 1]); left--; }
    } else {
      tokens.push([v, 1]);
      let left = run - 1;
      while (left >= 3) { const m = Math.min(6, left); tokens.push([16, m]); left -= m; }
      while (left > 0) { tokens.push([v, 1]); left--; }
    }
    i += run;
  }
  const clCounts = new Array(19).fill(0);
  for (const [sym] of tokens) clCounts[sym]++;
  const clLens = lengthLimitedLengths(clCounts, 7);
  if (!clLens || !kraftOk(clLens)) return null;
  let hclen = 19;
  while (hclen > 4 && clLens[CL_ORDER[hclen - 1]] === 0) hclen--;
  return { tokens, clLens, hlit, hdist, hclen };
}

function dynamicHeaderBits(litLens, distLens) {
  const plan = planDynamicHeader(litLens, distLens);
  if (!plan) return Infinity;
  const { tokens, clLens, hclen } = plan;
  let bits = 5 + 5 + 4 + 3 * hclen;
  const cl = canonicalCodes(clLens);
  for (const [sym] of tokens) {
    bits += cl.lens[sym];
    if (sym === 16) bits += 2;
    else if (sym === 17) bits += 3;
    else if (sym === 18) bits += 7;
  }
  return bits;
}

function writeDynamicHeader(w, plan) {
  const { tokens, clLens, hlit, hdist, hclen } = plan;
  w.writeBits(hlit, 5);
  w.writeBits(hdist, 5);
  w.writeBits(hclen - 4, 4);
  for (let k = 0; k < hclen; k++) w.writeBits(clLens[CL_ORDER[k]], 3);
  const cl = canonicalCodes(clLens);
  for (const [s, rep] of tokens) {
    w.writeCode(cl.revCodes[s], cl.lens[s]);
    if (s === 16) w.writeBits(rep - 3, 2);
    else if (s === 17) w.writeBits(rep - 3, 3);
    else if (s === 18) w.writeBits(rep - 11, 7);
  }
}

// ---------------------------------------------------------------------------
// Match finders. Two variants share the chain machinery:
//   V1 — hash chains only (fast, the v1 entry's finder style)
//   V5 — hash chains + structured row-above distances, separate trackers
//        (FILTER-PLAN §3-§4). Chain = 128 is enough once the structured
//        distances cover the row-above matches.
// ---------------------------------------------------------------------------

// Match length of data[i..] vs data[j..], capped at maxLen. The first three
// bytes are checked first (cheap reject); the rest is compared four bytes
// at a time, then byte by byte for the tail.
function extendLen(d, i, j, maxLen) {
  if (d[j] !== d[i] || d[j + 1] !== d[i + 1] || d[j + 2] !== d[i + 2]) return 0;
  let len = 3;
  while (len + 4 <= maxLen) {
    const a = d[i + len] | (d[i + len + 1] << 8) | (d[i + len + 2] << 16) | (d[i + len + 3] << 24);
    const b = d[j + len] | (d[j + len + 1] << 8) | (d[j + len + 2] << 16) | (d[j + len + 3] << 24);
    if (a !== b) break;
    len += 4;
  }
  while (len < maxLen && d[j + len] === d[i + len]) len++;
  return len;
}

class MatchFinder {
  constructor(data, maxChain = 128, maxMatch = 258) {
    this.d = data;
    this.n = data.length;
    this.maxChain = maxChain;
    this.maxMatch = maxMatch;
    this.head = new Int32Array(32768).fill(-1);
    this.prev = new Int32Array(this.n).fill(-1);
    // Scratch candidates, reused by every find() call — the finder never
    // allocates per position (millions of positions per stream).
    this.cand = [{ len: 0, dist: 0 }, { len: 0, dist: 0 }, { len: 0, dist: 0 }, { len: 0, dist: 0 }];
  }
  static hash(d, i) {
    const v = (d[i] << 16) | (d[i + 1] << 8) | d[i + 2];
    return (Math.imul(v, 2654435761) >>> 17) & 0x7fff;
  }
  insert(i) {
    if (i + 2 >= this.n) return;
    const h = MatchFinder.hash(this.d, i);
    this.prev[i] = this.head[h];
    this.head[h] = i;
  }
  // Can the candidate at j beat length `need` at i? (End-first check:
  // the bytes at positions need and need-1 must match for a longer match.)
  canBeat(d, i, j, need) {
    return need === 0 || (d[j + need] === d[i + need] && d[j + need - 1] === d[i + need - 1]);
  }
  // V1: chain walk only. Fills `out` (the finder's scratch) with up to 2
  // candidates {len, dist} and returns the count.
  findV1(i) {
    const d = this.d, n = this.n;
    if (i + 2 >= n) return 0;
    const maxLen = Math.min(this.maxMatch, n - i);
    let b0 = 0, d0 = 0, b1 = 0, d1 = 0;
    let j = this.head[MatchFinder.hash(d, i)];
    let steps = 0, limit = this.maxChain;
    while (j >= 0 && j > i - 32768 && steps < limit) {
      steps++;
      if (b0 > 0 && !this.canBeat(d, i, j, b0)) { j = this.prev[j]; continue; }
      const len = extendLen(d, i, j, maxLen);
      if (len >= 3) {
        const dist = i - j;
        if (len > b0) { if (dist !== d0) { b1 = b0; d1 = d0; } b0 = len; d0 = dist; }
        else if (dist !== d0 && len > b1) { b1 = len; d1 = dist; }
        if (b0 >= maxLen) break;
        if (b0 >= 128) limit = Math.min(limit, steps + 256);
      }
      j = this.prev[j];
    }
    const out = this.cand;
    let m = 0;
    if (b0 >= 3) { out[m].len = b0; out[m].dist = d0; m++; }
    if (b1 >= 3 && d1 !== d0) { out[m].len = b1; out[m].dist = d1; m++; }
    return m;
  }
  // V5: structured row-above distances + chain walk, separate trackers.
  // stride = samples per row (width * bpp); the structured distances are
  // the same column 1/2/3 rows above (stride+1 is one row up including
  // the filter byte). Fills `out` (the finder's scratch) with up to 4
  // candidates and returns the count.
  findV5(i, stride) {
    const d = this.d, n = this.n;
    if (i + 2 >= n) return 0;
    const maxLen = Math.min(this.maxMatch, n - i);
    let s0 = 0, sd0 = 0, s1 = 0, sd1 = 0;
    if (stride > 0) {
      const dists = [stride + 1, stride, stride + 2, 2 * (stride + 1), 2 * stride, 3 * (stride + 1)];
      for (let k = 0; k < dists.length; k++) {
        const dist = dists[k];
        const j = i - dist;
        if (j < 0 || j <= i - 32768) continue;
        // Skip the full extend when this candidate cannot enter either
        // structured tracker slot. The 3-byte test is inlined here (rather
        // than inside extendLen) so non-matching distances cost no call.
        if (s0 > 0 && !this.canBeat(d, i, j, s0) && (s1 === 0 || !this.canBeat(d, i, j, s1))) continue;
        if (d[j] !== d[i] || d[j + 1] !== d[i + 1] || d[j + 2] !== d[i + 2]) continue;
        const len = extendLen(d, i, j, maxLen);
        if (len >= 3) {
          if (len > s0) { if (dist !== sd0) { s1 = s0; sd1 = sd0; } s0 = len; sd0 = dist; }
          else if (dist !== sd0 && len > s1) { s1 = len; sd1 = dist; }
        }
      }
    }
    let c0 = 0, cd0 = 0, c1 = 0, cd1 = 0;
    let j = this.head[MatchFinder.hash(d, i)];
    let steps = 0, limit = this.maxChain;
    while (j >= 0 && j > i - 32768 && steps < limit) {
      steps++;
      const best = c0 > s0 ? c0 : s0;
      if (best > 0 && !this.canBeat(d, i, j, best)) { j = this.prev[j]; continue; }
      const len = extendLen(d, i, j, maxLen);
      if (len >= 3) {
        const dist = i - j;
        if (len > c0) { if (dist !== cd0) { c1 = c0; cd1 = cd0; } c0 = len; cd0 = dist; }
        else if (dist !== cd0 && len > c1) { c1 = len; cd1 = dist; }
        if (c0 >= maxLen) break;
        if (c0 >= 128) limit = Math.min(limit, steps + 256);
      }
      j = this.prev[j];
    }
    const out = this.cand;
    let m = 0;
    // Manual dedup by distance (4 slots at most — no Set allocation).
    if (s0 >= 3) { out[m].len = s0; out[m].dist = sd0; m++; }
    if (s1 >= 3 && sd1 !== sd0) { out[m].len = s1; out[m].dist = sd1; m++; }
    if (c0 >= 3 && cd0 !== sd0 && cd0 !== sd1) { out[m].len = c0; out[m].dist = cd0; m++; }
    if (c1 >= 3 && cd1 !== sd0 && cd1 !== sd1 && cd1 !== cd0) { out[m].len = c1; out[m].dist = cd1; m++; }
    return m;
  }
}

// ---------------------------------------------------------------------------
// Optimal parse: forward shortest-path DP over data[start..end) under
// `tables`. The finder is shared across blocks and inserts positions as
// the parse advances (callers insert every position < start first).
// Symbols priced at Infinity (zero-length in the tables) are never emitted.
// ---------------------------------------------------------------------------
function optimalParse(data, tables, finder, start, end, kind, stride) {
  const m = end - start;
  const litLens = tables.lit.lens, distLens = tables.dist.lens;
  const litCost = new Float64Array(288);
  for (let s = 0; s < 288; s++) litCost[s] = litLens[s] === 0 ? Infinity : litLens[s];
  const distCost = new Float64Array(32769);
  for (let dist = 1; dist <= 32768; dist++) {
    const c = distCode(dist);
    distCost[dist] = distLens[c] === 0 ? Infinity : distLens[c] + DIST_EXTRA[c];
  }
  const lenCost = new Float64Array(259);
  for (let len = 3; len <= 258; len++) {
    const c = lenCode(len);
    lenCost[len] = litLens[257 + c] === 0 ? Infinity : litLens[257 + c] + LEN_EXTRA[c];
  }
  const cost = new Float64Array(m + 1).fill(Infinity);
  const chLen = new Int32Array(m + 1);
  const chDist = new Int32Array(m + 1);
  cost[0] = 0;
  const find = kind === 'v5' ? (i) => finder.findV5(i, stride) : (i) => finder.findV1(i);
  const cands = finder.cand;
  for (let i = 0; i < m; i++) {
    const ci = cost[i];
    const abs = start + i;
    if (isFinite(ci)) {
      const lc = ci + litCost[data[abs]];
      if (lc < cost[i + 1]) { cost[i + 1] = lc; chLen[i + 1] = 0; }
      const ncand = find(abs);
      for (let k = 0; k < ncand; k++) {
        const L = cands[k].len, D = cands[k].dist;
        const dc = distCost[D];
        if (!isFinite(dc)) continue;
        const c0 = lenCode(3), c1 = lenCode(L);
        for (let c = c0; c <= c1; c++) {
          const len = lenCodeMax(c, L);
          const nc = ci + lenCost[len] + dc;
          if (nc < cost[i + len]) { cost[i + len] = nc; chLen[i + len] = len; chDist[i + len] = D; }
        }
      }
    }
    finder.insert(abs);
  }
  if (!isFinite(cost[m])) return null;
  const ops = [];
  let i = m;
  while (i > 0) {
    const len = chLen[i];
    if (len === 0) { ops.push({ lit: data[start + i - 1] }); i--; }
    else { ops.push({ len, dist: chDist[i] }); i -= len; }
  }
  ops.reverse();
  return { ops, bits: cost[m] + litCost[256] };
}

// Op frequencies of a parse, with every distinct byte of the block given
// at least count 1 so the dynamic tables always code every literal the
// next parse could emit (otherwise the DP could go unreachable). `seen`
// is the block's distinct-byte set, computed once per block by the caller.
function opFrequencies(ops, seen) {
  const litCounts = new Array(288).fill(0);
  const distCounts = new Array(32).fill(0);
  for (const op of ops) {
    if (op.lit !== undefined) litCounts[op.lit]++;
    else { litCounts[257 + lenCode(op.len)]++; distCounts[distCode(op.dist)]++; }
  }
  litCounts[256] = 1;
  for (let b = 0; b < 256; b++) if (seen[b] && litCounts[b] === 0) litCounts[b] = 1;
  return { litCounts, distCounts };
}

function buildDynamicTables(ops, seen) {
  const { litCounts, distCounts } = opFrequencies(ops, seen);
  const litLens = lengthLimitedLengths(litCounts, 15);
  const distLens = lengthLimitedLengths(distCounts, 15);
  if (!litLens || !distLens || !kraftOk(litLens) || !kraftOk(distLens)) return null;
  let used = 0;
  for (const l of distLens) if (l > 0) used++;
  if (used === 0) { distLens[0] = 1; distLens[1] = 1; }
  else if (used === 1) {
    for (let c = 0; c < 30; c++) if (distLens[c] === 0) { distLens[c] = 1; break; }
  }
  return { lit: canonicalCodes(litLens), dist: canonicalCodes(distLens) };
}

// One block: iterate the parse (fixed tables first, then dynamic tables
// rebuilt from the previous parse), then rebuild tables from the FINAL
// ops for encoding. Each parse gets a FRESH finder: the chain only ever
// holds positions < the current one, and the pre-insert window is the
// last 32 KiB before the block (the only positions a match here can
// legally reach — distance <= 32768). Reusing one finder across parses
// would let the chain hold future positions and return negative distances.
// Returns {ops, tables} (tables null => fixed).
function parseBlock(data, start, end, iters, kind, maxChain, stride) {
  const block = data.subarray(start, end);
  const seen = new Uint8Array(256);
  for (let i = 0; i < block.length; i++) seen[block[i]] = 1;
  let tables = fixedTables();
  let ops = null;
  for (let it = 0; it < iters; it++) {
    const finder = new MatchFinder(data, maxChain, 258);
    for (let p = Math.max(0, start - 32768); p < start; p++) finder.insert(p);
    const r = optimalParse(data, tables, finder, start, end, kind, stride);
    if (!r) {
      const finder2 = new MatchFinder(data, maxChain, 258);
      for (let p = Math.max(0, start - 32768); p < start; p++) finder2.insert(p);
      const r2 = optimalParse(data, fixedTables(), finder2, start, end, kind, stride);
      if (!r2) throw new Error('optimalParse failed even with fixed tables');
      ops = r2.ops;
      break;
    }
    ops = r.ops;
    if (it === iters - 1) break;
    const dyn = buildDynamicTables(ops, seen);
    if (!dyn) break;
    tables = dyn;
  }
  const finalDyn = buildDynamicTables(ops, seen);
  return { ops, tables: finalDyn };
}

// Encode one block's ops with `tables` (null => fixed). Picks dynamic vs
// fixed by total bits; falls back to fixed when the dynamic header cannot
// be built. Returns the BitWriter (not yet aligned unless isLast).
function encodeBlock(ops, tables, isLast) {
  const w = new BitWriter();
  let useDynamic = false, plan = null, tab = fixedTables();
  if (tables !== null) {
    const ll = tables.lit.lens, dl = tables.dist.lens;
    let dynBits = dynamicHeaderBits(ll, dl);
    const f = fixedTables();
    let fixBits = 0;
    for (const op of ops) {
      if (op.lit !== undefined) { dynBits += ll[op.lit]; fixBits += f.lit.lens[op.lit]; }
      else {
        const lc = lenCode(op.len), dc = distCode(op.dist);
        dynBits += ll[257 + lc] + LEN_EXTRA[lc] + dl[dc] + DIST_EXTRA[dc];
        fixBits += f.lit.lens[257 + lc] + LEN_EXTRA[lc] + f.dist.lens[dc] + DIST_EXTRA[dc];
      }
    }
    dynBits += ll[256];
    fixBits += f.lit.lens[256];
    if (dynBits <= fixBits) {
      plan = planDynamicHeader(ll, dl);
      if (plan) { useDynamic = true; tab = tables; }
    }
  }
  w.writeBits(isLast ? 1 : 0, 1);
  if (useDynamic) {
    w.writeBits(2, 2);
    writeDynamicHeader(w, plan);
  } else {
    w.writeBits(1, 2);
  }
  for (const op of ops) {
    if (op.lit !== undefined) {
      w.writeCode(tab.lit.revCodes[op.lit], tab.lit.lens[op.lit]);
    } else {
      const lc = lenCode(op.len);
      w.writeCode(tab.lit.revCodes[257 + lc], tab.lit.lens[257 + lc]);
      if (LEN_EXTRA[lc]) w.writeBits(op.len - LEN_BASE[lc], LEN_EXTRA[lc]);
      const dc = distCode(op.dist);
      w.writeCode(tab.dist.revCodes[dc], tab.dist.lens[dc]);
      if (DIST_EXTRA[dc]) w.writeBits(op.dist - DIST_BASE[dc], DIST_EXTRA[dc]);
    }
  }
  w.writeCode(tab.lit.revCodes[256], tab.lit.lens[256]);
  // NOTE: no align() here. Blocks are concatenated at the BIT level by
  // encodeStream and only the final stream is aligned once. Aligning the
  // last block too would pad twice (once to the block's own byte boundary,
  // once to the stream's) and emit a trailing zero byte after the final
  // end-of-block code — the raw stream then inflates fine, but the zlib
  // wrapper's adler is read one byte early and the checker rejects the
  // file ("incorrect data check"). That exact bug cost i002/i003/i004 in
  // the first v2 run.
  return w;
}

// Greedy block splitting (notes §2 step 9): a first-pass fixed-table
// parse (V1 finder, chain 128) gives op frequencies per 4 KiB cell; a
// split is taken when the two halves' entropy + header estimate beats the
// whole by > 64 bits, with a 4-cell lookahead and a 64 KiB minimum block.
function greedySplits(data, minBlock, stride) {
  const n = data.length;
  const { ops } = parseBlock(data, 0, n, 1, 'v1', 128, stride);
  const grid = 4096;
  const cells = [];
  let pos = 0;
  let cell = { lit: new Array(288).fill(0), dist: new Array(32).fill(0) };
  const flush = () => { cells.push(cell); cell = { lit: new Array(288).fill(0), dist: new Array(32).fill(0) }; };
  for (const op of ops) {
    const adv = op.lit !== undefined ? 1 : op.len;
    while (pos + adv > (cells.length + 1) * grid && (cells.length + 1) * grid < n) flush();
    if (op.lit !== undefined) cell.lit[op.lit]++;
    else { cell.lit[257 + lenCode(op.len)]++; cell.dist[distCode(op.dist)]++; }
    pos += adv;
  }
  flush();
  // Prefix sums over cells, so a span's entropy cost is O(320) instead of
  // O(span * 320) — the greedy loop calls spanCost ~3x per cell boundary,
  // which was quadratic in the number of cells without this.
  const nc = cells.length;
  const prefLit = new Int32Array((nc + 1) * 288);
  const prefDist = new Int32Array((nc + 1) * 32);
  for (let k = 0; k < nc; k++) {
    for (let s = 0; s < 288; s++) prefLit[(k + 1) * 288 + s] = prefLit[k * 288 + s] + cells[k].lit[s];
    for (let s = 0; s < 32; s++) prefDist[(k + 1) * 32 + s] = prefDist[k * 32 + s] + cells[k].dist[s];
  }
  const spanCost = (a, b) => {
    let totLit = 0, totDist = 0, bits = 0;
    for (let s = 0; s < 288; s++) totLit += prefLit[b * 288 + s] - prefLit[a * 288 + s];
    for (let s = 0; s < 32; s++) totDist += prefDist[b * 32 + s] - prefDist[a * 32 + s];
    if (totLit === 0) return Infinity;
    for (let s = 0; s < 288; s++) {
      const c = prefLit[b * 288 + s] - prefLit[a * 288 + s];
      if (c) bits += c * -Math.log2(c / totLit);
    }
    for (let s = 0; s < 32; s++) {
      const c = prefDist[b * 32 + s] - prefDist[a * 32 + s];
      if (c) bits += c * -Math.log2(c / totDist);
    }
    return bits + 400;
  };
  const splits = [0];
  let start = 0;
  for (let k = 1; k < cells.length; k++) {
    const boundary = k * grid;
    if (boundary - splits[splits.length - 1] < minBlock) continue;
    const end = Math.min(cells.length, k + 4);
    if (spanCost(start, k) + spanCost(k, end) + 64 < spanCost(start, end)) {
      splits.push(boundary);
      start = k;
    }
  }
  splits.push(n);
  return splits.filter((v, idx, arr) => idx === 0 || v > arr[idx - 1]);
}

// Whole-stream encode. opts: {iters, kind ('v1'|'v5'), maxChain, blocks
// ('off'|'greedy'|'fixed'), minBlock, stride}. 'fixed' splits at every
// minBlock bytes with no extra parse (the greedy split's first-pass parse
// costs a full extra pass per instance); 'greedy' uses the entropy split.
// Blocks are concatenated at the bit level; only the last aligns.
// Returns {raw, bytes, blocks, usedFallback}.
function encodeStream(data, opts) {
  const { iters = 2, kind = 'v5', maxChain = 128, blocks = 'fixed', minBlock = 262144, stride = 0 } = opts;
  const n = data.length;
  let bounds;
  if (blocks === 'greedy') bounds = greedySplits(data, minBlock, stride);
  else if (blocks === 'fixed') {
    bounds = [0];
    for (let b = minBlock; b < n; b += minBlock) bounds.push(b);
    bounds.push(n);
  } else bounds = [0, n];
  const writers = [];
  for (let b = 0; b < bounds.length - 1; b++) {
    const { ops, tables } = parseBlock(data, bounds[b], bounds[b + 1], iters, kind, maxChain, stride);
    writers.push(encodeBlock(ops, tables, b === bounds.length - 2));
  }
  const out = new BitWriter();
  for (const w of writers) {
    for (const byte of w.bytes) out.writeBits(byte, 8);
    if (w.nbits > 0) out.writeBits(w.acc, w.nbits);
  }
  out.align();
  let raw = out.toUint8();
  const z9 = deflateRawSync(data, { level: 9 });
  let usedFallback = false;
  if (z9.length < raw.length) { raw = z9; usedFallback = true; }
  return { raw, bytes: raw.length, blocks: bounds.length - 1, usedFallback };
}

function zlibWrap(raw, data) {
  const out = new Uint8Array(2 + raw.length + 4);
  out[0] = 0x78; out[1] = 0xda;
  out.set(raw, 2);
  const a = adler32(data);
  out[2 + raw.length] = (a >>> 24) & 0xff;
  out[3 + raw.length] = (a >>> 16) & 0xff;
  out[4 + raw.length] = (a >>> 8) & 0xff;
  out[5 + raw.length] = a & 0xff;
  return out;
}

// ---------------------------------------------------------------------------
// Candidate selection + per-instance work plan + driver
// ---------------------------------------------------------------------------

// PNG overhead bytes of a form's PLTE/tRNS chunks (12 bytes of length,
// type and CRC around each chunk's data).
function chunkBytes(form) {
  return (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);
}

// File bytes of a candidate filtered stream if written with zlib-9:
// raw deflate + 6 zlib-wrap bytes + PLTE/tRNS chunks + 57 PNG overhead
// (8 signature + 25 IHDR + 12 IDAT + 12 IEND).
function fileBytes(stream, form) {
  return deflateSync(stream, { level: 9 }).length + 6 + chunkBytes(form) + 57;
}

// Per-instance work plan, from the image's own theme and the winning
// stream's size (a deterministic function of the input — never the clock).
// d-value rule: a byte is worth ~14x more on a small-d instance than on
// i006, so the expensive V5 finder goes to small streams, and big streams
// get the fast V1 finder (the structured distances cost ~2x the parse on
// 2.77–3.69 MB streams for ~1 KB of gain there, while on 0.92 MB streams
// the same gain is worth ~50 points). Stream size, not theme, decides:
// a palette/grey stream is 0.92 MB, RGB 2.77 MB, RGBA 3.69 MB.
function planFor(theme, z9bytes, streamLen) {
  const kind = streamLen <= 1000000 ? 'v5' : 'v1';
  return { kind, iters: 1, blocks: 'fixed', minBlock: 262144 };
}

// Process one instance: decode, select form+filter, compress, write.
// CPU time is measured only for the build report — never for any decision.
function processInstance(id, inputDir, outputDir) {
  const cpu0 = process.cpuUsage();
  const png = decodePng(readFileSync(join(inputDir, id, 'image.png')));
  const { width, height, rgba } = png;
  const theme = themeOf(rgba);
  let best = null;
  for (const form of formsOf(rgba)) {
    const cands = [];
    cands.push({ name: 'fixed0', stream: fixedStream(form.samples, width, height, form.bpp, 0) });
    cands.push({ name: 'strip72', stream: stripGreedyStream(form.samples, width, height, form.bpp, 72) });
    for (const cand of cands) {
      const bytes = fileBytes(cand.stream, form);
      if (best === null || bytes < best.bytes) {
        best = { form, stream: cand.stream, filter: cand.name, bytes };
      }
    }
  }
  const plan = planFor(theme, best.bytes, best.stream.length);
  const stride = width * best.form.bpp;
  const enc = encodeStream(best.stream, {
    iters: plan.iters, kind: plan.kind, maxChain: 128, blocks: plan.blocks, minBlock: plan.minBlock, stride,
  });
  // Self-check: inflate the EXACT zlib-wrapped bytes that go into the
  // file and compare to the stream. Checking only the raw deflate stream
  // is not enough — inflateRawSync ignores trailing bytes after the final
  // end-of-block code, so a stray padding byte slips through and only
  // fails later at the zlib adler check (the i002/i003/i004 bug above).
  // Anything that fails to round-trip falls back to native zlib-9.
  let idat = zlibWrap(enc.raw, best.stream);
  let ok = false;
  try {
    const back = inflateSync(idat);
    ok = back.equals(Buffer.from(best.stream));
  } catch (_) { ok = false; }
  if (!ok) {
    const raw = deflateRawSync(best.stream, { level: 9 });
    idat = zlibWrap(raw, best.stream);
    const back = inflateSync(idat);
    if (!back.equals(Buffer.from(best.stream))) throw new Error(`self-check failed for ${id}`);
  }
  const chunks = [['IHDR', ihdrOf(width, height, best.form.colourType)]];
  if (best.form.plte !== null) chunks.push(['PLTE', best.form.plte]);
  if (best.form.trns !== null) chunks.push(['tRNS', best.form.trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);
  const out = pngOf(chunks);
  const outDir = join(outputDir, id);
  mkdirSync(outDir, { recursive: true });
  writeFileSync(join(outDir, 'image.png'), out);
  const cpu = process.cpuUsage(cpu0);
  return { id, theme, colourType: best.form.colourType, filter: best.filter, kind: plan.kind, iters: plan.iters, bytes: out.length, z9bytes: best.bytes, cpuMs: Math.round((cpu.user + cpu.system) / 1000) };
}

const IDS = ['i001', 'i002', 'i003', 'i004', 'i005', 'i006', 'i007', 'i008'];

function main() {
  const inputDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const results = [];
  for (const id of IDS) results.push(processInstance(id, inputDir, outputDir));
  for (const r of results) {
    console.log(`${r.id} ${r.theme} ct${r.colourType} ${r.filter} ${r.kind}x${r.iters} ${r.bytes}B (z9 ${r.z9bytes}B) cpu ${r.cpuMs}ms`);
  }
}

const isMain = process.argv[1] && import.meta.url === new URL(`file://${process.argv[1]}`).href;
if (isMain) main();
