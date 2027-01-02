# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computation script for `matroid-reconstruction-fails`. | Sections 1, 3, 4, 7 | 2 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| Prop. 5: Rank/corank <= 2 and loop/coloop minor-reconstructibility, truncation invariance, pure-kernel Greenwell (1971), and rank-3 => Harary ERC | Lean proof assuming the rank-3 conjecture for its graph reconstruction part Lean proves without conditions: reconstruction for rank or corank at most 2 and with a loop or coloop, the invariance under truncation (MaxLeanStruct.lean), and Greenwell's theorem of 1971, that for a graph with at least four edges and no isolated vertex the edge deck determines the vertex deck (MaxLeanGreenwell.lean). The two results on reconstructing a graph are proved only under the assumption that every rank-3 matroid is minor-reconstructible, which is an open conjecture (MaxLeanERC.lean): from both decks for a graph with at least two edges, and from the edge deck alone for a graph with at least four edges and no isolated vertex. No other assumption is used. | none named |

The paper lists these external checks.

- `paper/compute.py` checks the hypothesis Independent pure-Python replay of all three 8-element failing pairs (M1/M2, point-transitive A/B, and C/D), all 16 Lean minor-card permutations, the Z^3 integer realization of M1 (all 70 quadruples), the generic multivariate polynomial identity for M2, rank-3 truncations (U_{3,8}), and a reading of the class totals and of the failures for n <= 9 that data/counts.out quotes (the censuses of Remark 8 are reported, not replayed; raw compute logs not archived).

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. The `numbers.json` that they gave is the copy here, not the original that Checksums names beside it.
The timed runs used Python 3.11.2.
The Python import scan found no third-party imports.

These files belong to the edition 2027-01-01-v11 of the paper.
<!-- edition folder 2027-01-01-v11 -->

## Checksums

`SHA256SUMS` covers the files that were laid into this folder and its subfolders for the paper, except this `README.md` and `SHA256SUMS` itself. A file here that it does not list comes with the Lean package. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `6e9054ea8c68ef1441bb83dcdbf38b26f380d8bbd20a52f644f244a8fb6b79ac`; of this copy: `54a7c9e6d9d26d34db323172689508e6280d884599ea35b7ace8387c121eedb6`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and where no path is given the output goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.
