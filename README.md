# Lean proofs for "The Strong Parking Conjecture for reflection groups"

Lean 4 proofs of the theorems of the paper *The Strong Parking Conjecture for reflection groups* by W. J. Cahill. The statements are in `StrongParking/`. The proofs use `Library/`, which holds only the 104 files that this paper needs.

**To judge the claims, read one file first:** `StrongParking/Challenge.lean` (429 lines). It states Theorems 1.1 to 1.5 from Mathlib definitions only. Theorems 1.6 and 1.7 are not in that file; `VERIFY.md` prints them with their definitions.

**Paper.** W. J. Cahill, *The Strong Parking Conjecture for reflection groups*, December 2026, DOI [10.5281/zenodo.25704555](https://doi.org/10.5281/zenodo.25704555). **Release tag:** `strong-parking-v1.2`. **Toolchain:** `leanprover/lean4:v4.36.0-rc1`, with Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.
The DOI is reserved: until the paper is published there, the link answers "DOI not found". This repository has no copy of the paper; `VERIFY.md` and `CORRESPONDENCE.md` quote the printed statements.

## What is proved, and what is not

Each theorem, proposition, lemma, corollary and example of the paper has a Lean proof, and so has each remark with a mathematical claim. `CLAIMS.tsv` has 166 rows: 98 rows for the numbered statements (95 different numbers; 2.1 has two rows and B.1 has three) and 68 rows for claims in the text and in the proofs.

- **No theorem of the introduction assumes a published result.** Lean lists no such hypothesis for Theorems 1.1 to 1.7.
- **Five published results are named hypotheses of other entries.** Lean does not prove them here. Seven rows of `CLAIMS.tsv` use them and have the status "proved relative to a cited hypothesis":
  - the existence of the map ϑ, in Lemma 9.6, Corollary 9.7 and Proposition 9.8 (Gordon 2003; Gordon and Griffeth 2012, Theorem 2.11). The printed text takes this map from the literature too;
  - formula (5) of Solomon (1963), in the last sentence of Remark 11.6;
  - the degrees of the 12 exceptional groups of rank two, and condition (D) for them, in the list after Proposition 12.6 (Shephard and Todd 1954, Table VII; Bessis 2015, Theorem 2.4);
  - the list of the reflection groups of rank three, in Remark 12.8 (Shephard and Todd 1954);
  - the theorem of Dubrovin (1998) on the Euler field and the unit, in one sentence of Section 5.3.
- **Some passages have no Lean statement:** credits, remarks on the literature, open questions, and in Section B.7 the ranks modulo a prime (the column "rank" of the table) and the text on how the four systems were found. For the four groups of Section B.7 Lean proves the result by another argument, and the column λ of the table has a theorem.
- **Two entries have a smaller scope than the passage that they quote.** The entry on Section B.7 has the column λ and not the ranks. The entry on the text after Theorem 1.1 has the sentence that a constant factor multiplies all fixed points by one number, for real groups; it does not have "explicit for one system only", which says what the paper does. `CORRESPONDENCE.md` names such sentences at the entries.
- **Some formal proofs take another route than the paper.** The comments in the Lean files give the route in words.

AI systems wrote the Lean statements, the Lean proofs and the proofs in words, under the direction of the author. The paper says how AI systems were used.

## Verification guide

`VERIFY.md` has, for each theorem of the introduction: the statement as the paper prints it, the Lean name, the exact Lean statement, the definitions, the axioms, the hypotheses, the versions, and the commands to repeat the check. Start there. `VERIFY-OTHER.md` has the other statements of the paper.

## Check

You need Linux, `git`, `curl`, `bash`, 15 GB of free disk and, for the full check, 24 GB of memory. We have run the check on Linux only. Lean runs on macOS too, but we have not tried `check.sh` there.

**1. Install [elan](https://github.com/leanprover/elan)**, the program that installs the Lean version that `lean-toolchain` names:

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh -s -- -y
. "$HOME/.elan/env"      # puts lake and lean on the PATH of this shell
```

`-y` accepts the standard settings. Without it the installer asks questions, and it stops if there is no terminal, for example in a container.

**2. Get the release, compare it and check it.**

```bash
git clone https://github.com/latitude441/strong-parking-lean
cd strong-parking-lean
git checkout strong-parking-v1.2
# compare the hashes now: VERIFY.md, Section 4
lake exe cache get    # compiled Mathlib, for the commit in lake-manifest.json; about 1.5 minutes
LEAN_NUM_THREADS=8 bash check.sh StrongParking
```

`LEAN_NUM_THREADS=8` limits the number of threads; choose a number for your machine. Without it Lean uses all processors.
While step 1 runs, the script prints nothing. To see that it works: `tail -f .lake/build-StrongParking.log`. That log has many warnings of the form "imports ... from package `mathlib`, which is designed for use with the module system". They are expected and are not errors.

`check.sh` stops at the first failure and ends with the line `CHECK PASS: StrongParking`. It does three things:

1. It builds `StrongParking/` and the files of `Library/` that it imports.
2. It asks Lean for the axioms of each theorem in `CLAIMS.tsv` and `Solution.lean`. Only the three standard axioms `propext`, `Classical.choice` and `Quot.sound` are allowed. A `sorry` or any other axiom is a failure.
3. It compares the result with the committed file `AXIOMS.txt`.

**What `check.sh` does not show.** It does not show that the statements are the released ones: if somebody changes a statement and its proof together, the check still passes. The hashes in Section 4 of `VERIFY.md` show that the files are those of the release. Compare them, and check that git reports no changed file, before you build.

**What it costs, as measured.** We ran `check.sh` on 2026-12-28 on a shared Linux machine with 32 processors under heavy load, with `LEAN_NUM_THREADS=8`, from an empty build folder and with the compiled Mathlib in place. It built the 242 Lean files and passed in 21 minutes of wall time and 83 minutes of processor time. On a slower machine expect an hour. At its peak all Lean processes together had 27 GB of resident memory; shared Mathlib files are counted several times in this number.

| | |
|---|---|
| Memory of the largest process, `StrongParking/Remarks/S12_7.lean` | 20 GB, for about 4 minutes |
| Memory of the second one, `StrongParking/Remarks/S12_7_Converse.lean` | 13 GB |
| Memory of every other file | at most 5.5 GB for each process |
| Disk: Mathlib and its dependencies | 7.3 GB |
| Disk: Lean toolchain | 3.1 GB |
| Disk: build folder of this repository | 2.0 GB |
| Disk: download cache of Mathlib | 0.5 GB |
| Disk, total | 13 GB |

**With less memory, or for the introduction only.** The two large files belong to Remark 12.8. No theorem of the introduction uses them. This builds only the 108 files that Theorems 1.1 to 1.7 need:

```bash
LEAN_NUM_THREADS=4 lake build StrongParking.Solution StrongParking.Remarks.ConstructedMaps
```

With 4 threads this took 12 minutes on the same machine. The largest process had 5.4 GB of memory, and all Lean processes together at most 14 GB, with the shared files counted several times. So a computer with 16 GB is enough. Then print the statements and the axioms with the commands of `VERIFY.md`, Section 5, "Look at one theorem yourself". `check.sh` itself always builds everything.

**Two stronger checks** are in `VERIFY.md`, Section 5. They are optional. `leanchecker` runs the kernel again on the compiled files (25 minutes with 4 processes). `lake comparator` compares `Solution.lean` with `Challenge.lean`; it needs `bwrap`, which cannot start in most containers, and Section 5 says what to do there.

## Files

In `StrongParking/`:

| File | Content |
|---|---|
| `CLAIMS.tsv` | the numbered statements of the paper, and claims in the text without a number: printed number, label, Lean name, status, assumptions, and the second Lean proof, if there is one in `ShortProofs/` |
| `CORRESPONDENCE.md` | for each statement: the printed text, the Lean statement, and the differences. The file is long, so GitHub can show it as plain text only; the same holds for `VERIFY-OTHER.md`. Read them in an editor that shows Markdown |
| `SpecificationAudit.md` | for each main definition: the comparison with the definition in the paper and with the literature, and examples to test it |
| `Challenge.lean` | Theorems 1.1 to 1.5 as propositions; the file imports Mathlib only and writes out every other definition |
| `Solution.lean` | a proof of each proposition of `Challenge.lean` |
| `Statements.lean` | the numbered statements of the paper, among them Theorem 1.6 (`proposition_triv`; the paper proves it as Proposition 7.3) and Theorem 1.7 (`collision_printed`; the paper proves it as Corollary 8.9) |
| `Separate.lean` | statements that need a file of their own, because their library files cannot be imported together with the others |
| `AXIOMS.txt` | the axioms of each theorem, written by `check.sh` |
| `Example*.lean` | the examples of the paper with their proofs |
| `Remarks.lean`, `Remarks/` | the remarks, and claims in the text without a number, with their proofs |
| `ShortProofs/` | second proofs of some statements, written along the proof that the paper prints |

The first comment of most Lean files outside `Library/ThirdParty/` has the proof in words and a statement of the theorems in words ("Hand proof and fidelity statement"). "Reader verdict" there means that a separate AI reader compared the statement in words with the Lean statement. It is not a check by a person.
Numbers in the names of files and theorems can differ from the printed numbers. The numbers in `CLAIMS.tsv`, in `CORRESPONDENCE.md` and in the comments are the printed ones. Some comments quote an earlier wording of a sentence of the paper; `CORRESPONDENCE.md` has the present one. Namespaces such as `PARKRANGE`, `GSTRONG`, `P6R95`, `C86` or `NRK2` are names from the time of the development; they have no mathematical meaning.

Status words in `CLAIMS.tsv`: `proved` (a Lean theorem without `sorry`), `proved relative to a cited hypothesis` (the Lean theorem has a published theorem as a named hypothesis). The column `assumptions` lists each such hypothesis.

## Versions

- Lean: `lean-toolchain`
- Mathlib and its dependencies: `lake-manifest.json` (exact commits)
- This repository: the tag `strong-parking-v1.2`. `git rev-parse 'strong-parking-v1.2^{commit}'` prints its commit. GitHub shows it under "Tags"; the list "Releases" can be empty.
- New in `strong-parking-v1.2`: six modules in `StrongParking/Remarks/` with eight theorems for passages of the paper that had none, or that needed two theorems together (`SecondDegree`, `TextConstantFactor`, `TextOrderTen`, `TextLinePoint`, `TextLineValues`, `TextLeadingOne`); two theorems of `Library/` that belong to Lemma 5.1 and Proposition 11.2 are now in `CLAIMS.tsv` and `AXIOMS.txt` (`ll_exists`, `isLab_iff`); this guide has measured figures and a check for less memory. No Lean statement or proof of the earlier releases was changed.
- The tags `strong-parking-v1` and `strong-parking-v1.1` are the earlier releases. The Lean code is the same in these two.

## Citation

W. J. Cahill, *The Strong Parking Conjecture for reflection groups*, 2026, https://doi.org/10.5281/zenodo.25704555 (reserved; it works when the paper is published). `CITATION.cff` has the data for a citation of the paper and of this release.

## Licence

The Lean code and the scripts have the Apache License 2.0 (`LICENSE`). The text has the Creative Commons Attribution 4.0 International licence (`LICENSE-TEXT.md`).

19 files of `Library/` are, or contain, changed copies of the work of others, under the Apache License 2.0. The first comments of each of these files name the authors and the source.

- The 9 files of `Library/ThirdParty/` come from the Tau Ceti project (https://github.com/TauCetiProject/TauCeti). Seven of them have the copyright of Lean FRO, LLC. `PathHomotopy` and `UnitInterval` come from its commit `62d4da7013af99cbe5dbf073d5be16760c1c721c`, the other seven from its commit `cebc9b6046b14d2bd8d1c1088707109cdbac3a77`.
- Four files of `Library/CoxeterGroups/` (`AlternatingWords`, `ExchangeCondition`, `GeometricRepresentation`, `ParabolicCosets`) and five files of `Library/RootSystem/` (`Basic`, `DihedralParabolic`, `DihedralWords`, `FormA`, `FormB`) are, or contain, changed copies from the same project.
- `Library/Noncrossing/InvariantTheory.lean` has parts from the Tau Ceti project and from PaperLib (https://github.com/google-deepmind/formal-papers).
