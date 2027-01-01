# How to check this release

Lean proofs for the paper *Parking functions and fixed points for real reflection groups* by W. J. Cahill (December 2026), release `strong-parking-v1.13`.

## 1. What is proved, and what is compared

Let `W` be a finite irreducible real reflection group with Coxeter number `h`. The compared theorems are about the homogeneous `W`-equivariant polynomial maps of degree `kh + 1` that vanish only at zero, and about the `k`-noncrossing parking functions of `W`.

- `Palomar.theorem_1_1` (Theorem 1.1): there are maps of this kind whose fixed points are all simple, and for each of them the parking functions correspond to the fixed points, with the actions of `W` and of the cyclic group of order `kh`; the theorem also gives the number of parking functions that a group element fixes.
- `Palomar.theorem_1_2` (Theorem 1.2): for each map there is an equivariant surjection from the parking functions to the fixed points whose fibres have the multiplicities as sizes, and the exact list of the cases, given by the rank, `k` and the parity of `h`, in which the conjecture is true for all maps; so in rank three and more it is not true for every map.
- `Palomar.theorem_1_3` and `Palomar.theorem_1_3_objects` (Theorem 1.3, and the existence of its objects, with the vector `v` for each choice of the basic invariants): for a finite non-empty set `Z` of complex numbers, the lines in the direction of the last coordinate of the orbit space that have all their roots in `Z` correspond one to one, by their monodromy, to the homomorphisms from the deck group of the universal covering of `ℂ \ Z` to `W` that satisfy the two conditions of the theorem.
- `Palomar.example_2_2` (the main numbers of Example 2.2): a map for the symmetric group on four letters with 77 fixed points, 61 of multiplicity one and 16 of multiplicity four, against 125 parking functions.

`Challenge.lean` states these results from Mathlib definitions only, and each proof there is `sorry`. `Solution.lean` has the same 5 theorems with proofs. The program `lake comparator` checks that the statements agree, that the proofs use only the permitted axioms, and that the Lean kernel accepts them.

The other statements in the two tables of `README.md` have Lean proofs too, but `Challenge.lean` does not state them, and the comparison does not cover them. One clause of one of them, `StrongParking.Statement.remark_12_8`, has a published list of groups as a hypothesis; the second table says so. The section "Differences between the compared statements and the print" of `README.md` is part of what you must read.

Lean cannot tell you whether a statement says what the paper says. For that, read `Challenge.lean`.

**Axioms.** The proofs use only the three standard axioms of Lean and Mathlib: `propext`, `Classical.choice` and `Quot.sound`. `sorryAx`, the sign of a missing proof, is not among them.

## 2. Commands

You need Linux, `git`, `bash` and [elan](https://github.com/leanprover/elan); the last step also needs `bwrap` (package `bubblewrap`). The versions of Lean and Mathlib are in `lean-toolchain` and `lake-manifest.json`. `LEAN_NUM_THREADS=4` in front of a command limits the number of threads and so the memory.

```bash
bash check.sh files      # hashes and form of the files; needs no Lean
lake exe cache get       # compiled Mathlib
bash check.sh build      # lake build, then lake build Challenge Solution
bash check.sh axioms     # the axioms of 72 names, among them all Lean names in the two tables of README.md
bash check.sh compare    # lake comparator --config comparator.json
```

`bash check.sh` alone does the four steps in this order. `bash check.sh StrongParking` is a longer axiom check: it takes the 422 theorems that `StrongParking/` lists in `CLAIMS.tsv` and `Solution.lean`, with the numbers of a longer text, and compares the result with `StrongParking/AXIOMS.txt`. It ends with `CHECK PASS: StrongParking`.

## 3. Expected output

```text
step files: hashes of VERIFY.md, form of the files
  14 hashes agree
  290 Lean files: each is a module of at most 10000 lines, and sorry is only in Challenge.lean
  comparator.json: 5 theorems, three permitted axioms
step build: lake build (from an empty build folder this can take an hour; log: .lake/check-build.log)
  Build completed successfully (18743 jobs).
  Build completed successfully (18459 jobs).
step axioms
  72 names, only the axioms propext, Classical.choice, Quot.sound
step compare: lake comparator --config comparator.json (log: .lake/check-compare.log)
  Lean default kernel accepts the solution
  Your solution is okay!
CHECK PASS: all
```

If a step fails, the script prints a line that starts with `FAIL:` and stops with an exit code that is not 0. The numbers of jobs can differ a little from one run to the next. The build log has a warning for each `sorry` in `Challenge.lean`; this is correct.

## 4. What was run on these files

| Command | Run on these files | Result |
|---|---|---|
| `lake build`, from an empty build folder | yes, 1 January 2027 | pass, 18743 jobs, no error, 17 minutes |
| `bash check.sh`, all four steps in one call | yes, 1 January 2027 | pass: 14 hashes, 290 Lean files, 18743 and 18459 jobs, 72 names, the comparison |
| `bash check.sh StrongParking` | yes, 1 January 2027 | pass, 422 theorems |
| `lake comparator` with the kernels con-ron and NanoDa added to `comparator.json` | yes, 1 January 2027 | pass: both accept (con-ron 83658 declarations), and the Lean kernel accepts |
| the comparison with a changed `Challenge.lean` (78 in place of 77 in `example_2_2`) | yes, 1 January 2027 | refused, as it must be |
| `leanchecker` on each of the five new modules | yes, 1 January 2027 | pass; it replays these modules in the Lean kernel, not the files that they import |
| NanoDa on the exported proofs of the eight theorems of `StrongParking/StatementCheck.lean` | yes, 1 January 2027 | accepted |
| con-ron on the same export | yes, 1 January 2027 | no result: `lake comparator` printed "con-ron kernel rejected the solution", but con-ron named no declaration, and when it ran again alone on this export the system killed it (exit code 137), because the memory of the server was used up. So the eight theorems went to con-ron in two parts, in the next two rows |
| con-ron on the five of them on Section 9 (`text_before_9_6`, `lemma_9_6`, `corollary_9_7`, `proposition_9_8`, `data_exist`) | yes, 1 January 2027 | accepted, 79209 declarations |
| con-ron on the other three (`remark_12_8`, `corollary_12_10`, `named_groups_exist`) | yes, 1 January 2027, on the compiled files of an earlier build; its five new modules have other comments and the same code, and all modules that they import from the rest of the release are the same | accepted, 81511 declarations |
| `#print axioms` for a statement of `Challenge.lean` | no, on earlier files: 31 December 2026 | `sorryAx`, as it must be |
| the comparison with a changed `Challenge.lean` (the sign in the exponent of the eigenvalue in `theorem_1_3_objects`) | no, on the files of `strong-parking-v1.12`: 1 January 2027 | refused, as it must be |

The machine was a rented Linux server. AI agents started the commands and wrote this page. `lake comparator` ran there through a small wrapper that changes some options of the sandbox program `bwrap`, because the server was itself a container. For the build from an empty folder only the compiled files of Mathlib and its packages were there, as `lake exe cache get` fetches them, and the build had 8 threads. The steps of `check.sh` started from the compiled files of that build. After these runs only this page, the sentences on the reading in `README.md` and one note on Proposition 9.8 in `StrongParking/CORRESPONDENCE.md` changed, and `bash check.sh files` was run again.

The release `strong-parking-v1.12` has the same five compared statements with the same proofs. New since then are the five modules `StrongParking/StatementCheck.lean` and `DunklSystemExists`, `CherednikZeros`, `CherednikSystem` and `NamedGroups` in `StrongParking/Remarks/`, the lines that import them, and the text pages on them. No other Lean file changed.

## 5. File hashes

These are SHA-256 values. The value of a folder is the SHA-256 of the list that `sha256sum` prints for its files, sorted by name, without `*.olean` and `*.ilean`. For example, for `Library/`:

```bash
find Library -type f ! -name '*.olean' ! -name '*.ilean' -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum
```

The list has every file and folder of the release except this page.

```text
e057ff56bb7e4cb54ccb234ff1c3da9827f8e5f826a8007aaa101c6353fc3fd0  .gitignore
1b1de0194dc762965fc94708e735dfbd6cf398e2043fc734c0d7ad085d31b623  CITATION.cff
e64143a29cee71d5e724ddb5fe9db95a3806dd226792aa7b3a45b48ca5898de5  Challenge.lean
dc149098545d3c9aa61ff6662ea27f39f9d66f7dfc7f14ddf04a61829db38c00  LICENSE
05eff959e3c643ca37848064ce0c78a6a12bdc181272cf59874cf9a2f8c2929b  Library/
4152fccd74c64cc99aa48451fd301d7c9b8a864b85b4d5be6efaa73681a8c198  README.md
11f3f13e0c8b70267408a96ebb7f4ce1241dd3f88c655e75b2a23c33ae3c95d0  Solution.lean
a7486ab0194e6b1ead80d2af03a1834af610437c8203a416a58d86f430689f95  StrongParking/
b018fda16d57617b51ab4a791f3cd811ef65fc1afc20a53e35c1e1a800fa8603  check.sh
10912337adb243bbc566c78b27cc9a9057b3178441495d892b599cd88ca3139a  comparator.json
ada3a76921bc8a54e8cc3989f172ecab83c103d1ebda1807b41468f4e681378b  formalization.yaml
59fedc2fd4c51490504c751abd36de57b6a87a42c7d8ea6bee9424b5a4808af8  lake-manifest.json
30711c2b87a2422a7b3ba772c4d76de28381df6ebdb09284997bcd2ea0bf8242  lakefile.toml
d581a24b57a4ae9e0b2132ca8ac7cc3ac336a9fc2751fe6b29414e2d434d54c4  lean-toolchain
```
