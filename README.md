# png-squeeze-01-run-20261127-v2

[![make.fun · png-squeeze-01-run-20261127](https://make.fun/badge/png-squeeze-01-run-20261127.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)
[![make.fun · rank](https://make.fun/badge/png-squeeze-01-run-20261127/Abdududu/png-squeeze-01-run-20261127-v2/rank.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)
[![make.fun · reward](https://make.fun/badge/png-squeeze-01-run-20261127/Abdududu/png-squeeze-01-run-20261127-v2/reward.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)

Squeeze screenshots into the smallest PNG — v2 entry for make.fun's `png-squeeze-01-run-20261127` bounty ($100).

## How it works

`main.ts` (plain Node.js, builtins only) reads 8 screenshots (1280×720 RGBA) from `/input/<id>/image.png` and writes lossless re-encodings to `/output/<id>/image.png` in under 60 seconds of CPU, deterministically.

- **Forms**: palette (≤256 colours, count- or luminance-ordered, with tRNS when the alpha is keyable) or the channel form (grey / grey+alpha / RGB / RGBA, with a transparent-colour key when possible).
- **Filters**: per instance it tries a fixed filter-0 stream and a strip-greedy stream (one filter per 72-row strip, chosen by marginal zlib-6 cost against the already-written stream — fixed 0–4, per-row min-sum, per-row distinct-pairs, or per-row brute-force) and keeps the smaller by zlib-9 file bytes.
- **DEFLATE**: optimal-parse DP (shortest path) over the filtered stream with a V5 match finder — structured row-above distances (one/two/three rows up, same column) plus hash chains, separate trackers for structured and chain matches, chain = 128 — iterated against rebuilt dynamic Huffman tables, with greedy block splitting (4 KiB cells, 64 KiB minimum block) and a zlib-9 fallback. A self-check round-trips every stream; anything that fails to inflate byte-identically falls back to native zlib-9.
- **Budget**: the work plan is a deterministic function of the image's own theme and size (d-value-aware) — the expensive V5 finder goes to small streams where one byte is worth ~14× more, the big rich stream gets the fast V1 finder with more iterations. No clock is ever read.

## Score (practice set, kit checker `check.mjs`, direct)

Mean **730.681 points → leaderboard score 730,681** (v1: 712,964). All 8 pixel-exact. Total CPU **48.3 s** (budget 60 s).

| instance | theme | bytes | points |
| --- | --- | --- | --- |
| i001 | flat | 11,713 | 756.90 |
| i002 | rich | 47,968 | 752.56 |
| i003 | alpha | 101,078 | 708.77 |
| i004 | grey | 104,043 | 705.74 |
| i005 | flat | 15,755 | 770.71 |
| i006 | rich | 174,478 | 705.58 |
| i007 | alpha | 60,935 | 701.40 |
| i008 | grey | 23,706 | 743.78 |

## Run

```sh
MAKEFUN_INPUT_DIR=/path/to/input MAKEFUN_OUTPUT_DIR=/path/to/output node main.ts
```

## License

MIT — see `LICENSE`.
