# How to check this release

Lean proofs for the paper *Parking functions and fixed points for real reflection groups* by W. J. Cahill (December 2026), release `strong-parking-v1.11`.

## 1. What is proved, and what is compared

Let `W` be a finite irreducible real reflection group with Coxeter number `h`. The compared theorems are about the homogeneous `W`-equivariant polynomial maps of degree `kh + 1` that vanish only at zero, and about the `k`-noncrossing parking functions of `W`.

- `Palomar.theorem_1_1` (Theorem 1.1): if all fixed points of the map are simple, the parking functions correspond to the fixed points, with the actions of `W` and of the cyclic group of order `kh`; the theorem also gives the number of parking functions that a group element fixes.
- `Palomar.theorem_1_2` (Theorem 1.2): for each map there is an equivariant surjection from the parking functions to the fixed points whose fibres have the multiplicities as sizes, and the list of ranks and `k` for which the conjecture is true for all maps.
- `Palomar.theorem_1_3` and `Palomar.theorem_1_3_objects` (Theorem 1.3, and the existence of its objects for some choice of basic invariants): the reconstruction of a line in the orbit space from a factorization of the Coxeter element.
- `Palomar.example_2_2` (the main numbers of Example 2.2): a map for the symmetric group on four letters with 77 fixed points, 61 of multiplicity one and 16 of multiplicity four, against 125 parking functions.

`Challenge.lean` states these results from Mathlib definitions only, and each proof there is `sorry`. `Solution.lean` has the same 5 theorems with proofs. The program `lake comparator` checks that the statements agree, that the proofs use only the permitted axioms, and that the Lean kernel accepts them.

The other statements in the table of `README.md` have Lean proofs too, but `Challenge.lean` does not state them, and the comparison does not cover them. The section "Differences between the compared statements and the print" of `README.md` is part of what you must read.

Lean cannot tell you whether a statement says what the paper says. For that, read `Challenge.lean`.

**Axioms.** The proofs use only the three standard axioms of Lean and Mathlib: `propext`, `Classical.choice` and `Quot.sound`. `sorryAx`, the sign of a missing proof, is not among them.

## 2. Commands

You need Linux, `git`, `bash` and [elan](https://github.com/leanprover/elan); the last step also needs `bwrap` (package `bubblewrap`). The versions of Lean and Mathlib are in `lean-toolchain` and `lake-manifest.json`. `LEAN_NUM_THREADS=4` in front of a command limits the number of threads and so the memory.

```bash
bash check.sh files      # hashes and form of the files; needs no Lean
lake exe cache get       # compiled Mathlib
bash check.sh build      # lake build, then lake build Challenge Solution
bash check.sh axioms     # the axioms of 64 names, among them all Lean names in the table of README.md
bash check.sh compare    # lake comparator --config comparator.json
```

`bash check.sh` alone does the four steps in this order. `bash check.sh StrongParking` is a longer axiom check: it takes the 414 theorems that `StrongParking/` lists in `CLAIMS.tsv` and `Solution.lean`, with the numbers of a longer text, and compares the result with `StrongParking/AXIOMS.txt`. It ends with `CHECK PASS: StrongParking`.

## 3. Expected output

```text
step files: hashes of VERIFY.md, form of the files
  15 hashes agree
  285 Lean files: each is a module of at most 10000 lines, and sorry is only in Challenge.lean
  comparator.json: 5 theorems, three permitted axioms
step build: lake build (from an empty build folder this can take an hour; log: .lake/check-build.log)
  Build completed successfully (18733 jobs).
  Build completed successfully (18459 jobs).
step axioms
  64 names, only the axioms propext, Classical.choice, Quot.sound
step compare: lake comparator --config comparator.json (log: .lake/check-compare.log)
  Lean default kernel accepts the solution
  Your solution is okay!
CHECK PASS: all
```

If a step fails, the script prints a line that starts with `FAIL:` and stops with an exit code that is not 0. The numbers of jobs can differ a little from one run to the next. The build log has a warning for each `sorry` in `Challenge.lean`; this is correct.

## 4. What was run on these files

| Command | Run on these files | Result |
|---|---|---|
| `lake build Library StrongParking Challenge Solution`, from an empty build folder | yes, 31 December 2026, before the last change of a comment | all 285 of 285 Lean files compiled, 18733 jobs, no error, 754 seconds |
| `bash check.sh`, on the final files | yes, 31 December 2026 | pass |
| `bash check.sh files` | yes, 31 December 2026 | pass |
| `bash check.sh build` | yes, 31 December 2026 | pass, 18733 and 18459 jobs |
| `bash check.sh axioms` | yes, 31 December 2026 | pass, 64 names |
| `bash check.sh compare` | yes, 31 December 2026 | pass, the Lean kernel accepts |
| `bash check.sh StrongParking` | yes, 31 December 2026 | pass, 414 theorems |
| `#print axioms` for a statement of `Challenge.lean` | yes, 31 December 2026, before the last change of the files | `sorryAx`, as it must be |
| `lake comparator` with the kernels con-ron and NanoDa added to `comparator.json` | yes, 31 December 2026, before the last change of a comment | both accept, and the Lean kernel accepts |
| the comparison with a changed `Challenge.lean` (78 in place of 77) | yes, 31 December 2026, before the last change of a comment | refused, as it must be |

The machine was a rented Linux server. AI agents started the commands and wrote this page. `lake comparator` ran there through a small wrapper that changes some options of the sandbox program `bwrap`, because the server was itself a container. The build from an empty folder had the present Lean files, except for the first comment of `Library/Noncrossing/InvariantTheory.lean` (the notice for its third-party parts); only the compiled files of Mathlib and its packages were there, as `lake exe cache get` fetches them, and the build had 12 threads. After it the text pages, the list of names of `check.sh` and that comment were changed, and Lean compiled the file again. The last runs of `check.sh` started from the compiled files of that build.

## 5. File hashes

These are SHA-256 values. The value of a folder is the SHA-256 of the list that `sha256sum` prints for its files, sorted by name, without `*.olean` and `*.ilean`. For example, for `Library/`:

```bash
find Library -type f ! -name '*.olean' ! -name '*.ilean' -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum
```

The list has every file and folder of the release except this page.

```text
9ca1079da1eb805f0cdf26d0de3f2320e28e2d1cb2dfaf3afad0178aafbabc7b  .gitignore
bdfbac6735c582c1e6051b1441a4d17d2b82ab613d908e45f09126bc73406e4b  CITATION.cff
f184a63f668678ce9ef3280d4bb7b726b5df2104318b705ad352413c9f479d1b  Challenge.lean
dc149098545d3c9aa61ff6662ea27f39f9d66f7dfc7f14ddf04a61829db38c00  LICENSE
ed698591d78f6c82375c873068c428a37da7bd1b57da7496c08c497765a661e9  LICENSE-TEXT.md
a3de713cccc7aa0df6ce50c1a5923ac942effc6811521c952a493d456b023d41  Library/
682b6a26ed745ad2439612995f9b5cbff3a1bef6e3fae08c028d89d431e1f4d1  README.md
8abb3c99b2f82969f799762584712d5e1a43390ae8f5b3268012e59ede789915  Solution.lean
aee92d516ee789c755d23a9c0fd1f7770cb98f0b256f76d0fcee9d30a164cf27  StrongParking/
1cc2e72255f4f4df0e4691a6750fe40f4364296c6c6fd119c2a83fe4ebb39804  check.sh
10912337adb243bbc566c78b27cc9a9057b3178441495d892b599cd88ca3139a  comparator.json
bc50e4e1cd97500489f3416ab2cd6af1dd752655e71f6299dc78a9aaab58e085  formalization.yaml
59fedc2fd4c51490504c751abd36de57b6a87a42c7d8ea6bee9424b5a4808af8  lake-manifest.json
30711c2b87a2422a7b3ba772c4d76de28381df6ebdb09284997bcd2ea0bf8242  lakefile.toml
d581a24b57a4ae9e0b2132ca8ac7cc3ac336a9fc2751fe6b29414e2d434d54c4  lean-toolchain
```
