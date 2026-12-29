# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact algebraic and numerical verifier for `optimal-frustration-free-gap-thresholds` (100% pure Python standard library). | Sections 3, 8 | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
The Python import scan found no third-party imports.

These files belong to the edition 2026-12-28-v12 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `b18686043ff6e4d1445d2849425b90e9be6c167a44232c4c061c09f19e0d433a`; of this copy: `2db49fe2fede089da0f40d2b60230a66f1296855db8d27e0c99a88ae1bb710d3`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `eb930f908f5ac2b28978030152e251e5b270416c2df1a30eddac3854d9bc9d9b`; of this copy: `470d14876363070b8dbb145f3ce13268080150ff41876dc2376baa0468cdce28`.
