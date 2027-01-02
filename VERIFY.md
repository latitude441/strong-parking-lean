# How to check this release

Lean proofs for the paper *Parking functions and fixed points for real reflection groups* by W. J. Cahill (January 2027), release `strong-parking-v1.17`.

## 1. What is proved, and what is compared

Let `W` be a finite irreducible real reflection group with Coxeter number `h`. The compared theorems are about the homogeneous `W`-equivariant polynomial maps of degree `kh + 1` that vanish only at zero, and about the `k`-noncrossing parking functions of `W`.

- `Palomar.theorem_1_1` (Theorem 1.1): there are maps of this kind whose fixed points are all simple, and for each of them the parking functions correspond to the fixed points, with the actions of `W` and of the cyclic group of order `kh`; the theorem also gives the number of parking functions that a group element fixes.
- `Palomar.theorem_1_2` (Theorem 1.2): for each map there is an equivariant surjection from the parking functions to the fixed points whose fibres have the multiplicities as sizes, and the exact list of the cases, given by the rank, `k` and the parity of `h`, in which the conjecture is true for all maps; so in rank three and more it is not true for every map.
- `Palomar.theorem_1_3` and `Palomar.theorem_1_3_objects` (Theorem 1.3, and the existence of its objects, with the vector `v` for each choice of the basic invariants): for a finite non-empty set `Z` of complex numbers, the lines in the direction of the last coordinate of the orbit space that have all their roots in `Z` correspond one to one, by their monodromy, to the homomorphisms from the deck group of the universal covering of `ℂ \ Z` to `W` that satisfy the two conditions of the theorem.
- `Palomar.example_2_2` (the main numbers of Example 2.2): a map for the symmetric group on four letters with 77 fixed points, 61 of multiplicity one and 16 of multiplicity four, against 125 parking functions.

`Challenge.lean` states these results from Mathlib definitions only, and each proof there is `sorry`. `Solution.lean` has the same 5 theorems with proofs. The program `lake comparator` checks that the statements agree, that the proofs use only the permitted axioms, and that the Lean kernel accepts them.

The other statements in the two tables of `README.md` have Lean proofs too, but `Challenge.lean` does not state them, and the comparison does not cover them. None of them assumes a published result as a hypothesis. The section "Differences between the compared statements and the print" of `README.md` is part of what you must read.

Lean cannot tell you whether a statement says what the paper says. For that, read `Challenge.lean`.

**Axioms.** The proofs use only the three standard axioms of Lean and Mathlib: `propext`, `Classical.choice` and `Quot.sound`. `sorryAx`, the sign of a missing proof, is not among them.

## 2. Commands

You need Linux, `git`, `bash` and [elan](https://github.com/leanprover/elan); the last step also needs `bwrap` (package `bubblewrap`). The versions of Lean and Mathlib are in `lean-toolchain` and `lake-manifest.json`. `LEAN_NUM_THREADS=4` in front of a command limits the number of threads and so the memory.

```bash
bash check.sh files      # hashes and form of the files; needs no Lean
lake exe cache get       # compiled Mathlib
bash check.sh build      # lake build, then lake build Challenge Solution
bash check.sh axioms     # the axioms of 74 names, among them all Lean names in the two tables of README.md
bash check.sh compare    # lake comparator --config comparator.json
```

`bash check.sh` alone does the four steps in this order. `bash check.sh StrongParking` is a longer axiom check: it takes the 424 theorems that `StrongParking/` lists in `CLAIMS.tsv` and `Solution.lean`, with the numbers of a longer text, and compares the result with `StrongParking/AXIOMS.txt`. It ends with `CHECK PASS: StrongParking`.

## 3. Expected output

```text
step files: hashes of VERIFY.md, form of the files
  14 hashes agree
  303 Lean files: each is a module of at most 10000 lines, and sorry is only in Challenge.lean
  comparator.json: 5 theorems, three permitted axioms
step build: lake build (from an empty build folder this can take an hour; log: .lake/check-build.log)
  Build completed successfully (18769 jobs).
  Build completed successfully (18459 jobs).
step axioms
  74 names, only the axioms propext, Classical.choice, Quot.sound
step compare: lake comparator --config comparator.json (log: .lake/check-compare.log)
  Lean default kernel accepts the solution
  Your solution is okay!
CHECK PASS: all
```

If a step fails, the script prints a line that starts with `FAIL:` and stops with an exit code that is not 0. The numbers of jobs can differ a little from one run to the next. The build log has a warning for each `sorry` in `Challenge.lean`; this is correct.

## 4. What was run on these files

| Command | Run on these files | Result |
|---|---|---|
| `lake build`, from an empty build folder | yes, 1 January 2027 | pass, 18769 jobs, no error, 35 minutes with 10 threads, beside other builds |
| `bash check.sh`, all four steps in one call | yes, 1 January 2027 | pass: 14 hashes, 303 Lean files, 18769 and 18459 jobs, 74 names, the comparison |
| `bash check.sh StrongParking` | yes, 1 January 2027 | pass, 424 theorems |
| `lake comparator` with the kernels con-ron and NanoDa added to `comparator.json` | yes, 1 January 2027 | pass: both accept (con-ron 83658 declarations), and the Lean kernel accepts |
| the comparison with a changed `Challenge.lean` (78 in place of 77 in `example_2_2`) | yes, 1 January 2027 | refused, as it must be |
| `lake comparator` with the same three kernels for `StrongParking.RankThree.rank_three` and `StrongParking.Statement.remark_12_8`, against a separate file that states them again with `sorry` | yes, 1 January 2027 | pass: all three accept (con-ron 76575 declarations) |
| the same comparison with `h + 2` in place of `h + 1` for the degree in `rank_three` | yes, 1 January 2027 | refused, as it must be |
| `leanchecker` on the 13 modules of `StrongParking/RankThree/`, `StrongParking.Remarks.NamedGroups` and `StrongParking.StatementCheck` | yes, 1 January 2027 | pass, 15 of 15; it replays these modules in the Lean kernel, not the files that they import |
| NanoDa and con-ron on the exported proofs of the other seven theorems of `StrongParking/StatementCheck.lean` | no, for `strong-parking-v1.13`, where these seven have the same statements and proofs: 1 January 2027 | accepted, con-ron in two parts; the part with `corollary_12_10` and `named_groups_exist` ran on compiled files of an earlier build with other comments and the same code |
| `#print axioms` for a statement of `Challenge.lean` | no, on earlier files: 31 December 2026 | `sorryAx`, as it must be |
| the comparison with a changed `Challenge.lean` (the sign in the exponent of the eigenvalue in `theorem_1_3_objects`) | no, on the files of `strong-parking-v1.12`: 1 January 2027 | refused, as it must be |

The machine was a rented Linux server. AI agents started the commands and wrote this page. `lake comparator` ran there through a small wrapper that changes some options of the sandbox program `bwrap`, because the server was itself a container. For the build from an empty folder only the compiled files of Mathlib and its packages were there, as `lake exe cache get` fetches them, and the build had 10 threads. The steps of `check.sh` started from the compiled files of that build. After these runs only texts changed: this page, `README.md`, `CITATION.cff` and `formalization.yaml` (the date of the paper, and the texts that the next paragraph names). Then `bash check.sh files` was run again. So "these files" in the table means the Lean files, the settings and `check.sh`.

This release differs from `strong-parking-v1.16` only in the release name, in `README.md` and `CITATION.cff`, in the sentences on who compared the formal statements with the printed text (the author compared those of the main theorems), in `README.md` and `formalization.yaml`, and in this page. The release `strong-parking-v1.16` differs from `strong-parking-v1.15` only in `README.md`, `CITATION.cff`, `formalization.yaml` and this page. Since then they name the published statements that Theorem 1.2 and Example 2.2 contradict, the two forms of the definition of the parking functions, and the source of the formal proofs. The Lean files, the settings and `check.sh` of this release are those of `strong-parking-v1.16` and of `strong-parking-v1.15`, byte for byte.

The Lean files, the settings and `check.sh` of `strong-parking-v1.15` are those of `strong-parking-v1.14`, byte for byte. In `strong-parking-v1.15` only texts changed: the licence of the comments inside the `.lean` files (now the Apache License 2.0, as for the code) in `StrongParking/LICENSE-TEXT.md` and `README.md`, the release name, the date of the paper (January 2027), `CITATION.cff`, `formalization.yaml` and this page. The release `strong-parking-v1.13` has the same five compared statements with the same proofs. New since then are the 13 modules of `StrongParking/RankThree/`. In `StrongParking/Remarks/NamedGroups.lean` and `StrongParking/StatementCheck.lean` the theorem `remark_12_8` lost its hypothesis, `StrongParking/Remarks.lean` imports the new modules, and in `StrongParking/Remarks/S12_7_Table.lean` a comment changed. The text pages changed with them. No other Lean file changed.

## 5. File hashes

These are SHA-256 values. The value of a folder is the SHA-256 of the list that `sha256sum` prints for its files, sorted by name, without `*.olean` and `*.ilean`. For example, for `Library/`:

```bash
find Library -type f ! -name '*.olean' ! -name '*.ilean' -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum
```

The list has every file and folder of the release except this page.

```text
e057ff56bb7e4cb54ccb234ff1c3da9827f8e5f826a8007aaa101c6353fc3fd0  .gitignore
2a180e80a5a8458134e0bdc889d82f5477a702406d57eda18889c34e60739be2  CITATION.cff
e64143a29cee71d5e724ddb5fe9db95a3806dd226792aa7b3a45b48ca5898de5  Challenge.lean
dc149098545d3c9aa61ff6662ea27f39f9d66f7dfc7f14ddf04a61829db38c00  LICENSE
05eff959e3c643ca37848064ce0c78a6a12bdc181272cf59874cf9a2f8c2929b  Library/
04404fc8b8763b3923864203baaf3ceac1d8316af3ad0e1d3d634ebf6943d8ee  README.md
11f3f13e0c8b70267408a96ebb7f4ce1241dd3f88c655e75b2a23c33ae3c95d0  Solution.lean
6bb2ca7477d25466a1b21105591117fe6a85fb7d7b60ceaa1f15bdb43da3e8e1  StrongParking/
3eeaa5f20fa930b41399ce487283a66a0c4343b2d48c420f7a2480b63d249b27  check.sh
10912337adb243bbc566c78b27cc9a9057b3178441495d892b599cd88ca3139a  comparator.json
3ccb2555f809dc075c552edd3a7168fad2ddf1f908b633650818b520e93ddc6b  formalization.yaml
59fedc2fd4c51490504c751abd36de57b6a87a42c7d8ea6bee9424b5a4808af8  lake-manifest.json
30711c2b87a2422a7b3ba772c4d76de28381df6ebdb09284997bcd2ea0bf8242  lakefile.toml
d581a24b57a4ae9e0b2132ca8ac7cc3ac336a9fc2751fe6b29414e2d434d54c4  lean-toolchain
```
