# Lean proofs for "The Strong Parking Conjecture for reflection groups"

Lean 4 proofs of the theorems of the paper *The Strong Parking Conjecture for reflection groups* by W. J. Cahill. The statements are in `StrongParking/`. The proofs use `Library/`, which holds only the 113 files that this paper needs.

**Start with [`StrongParking/Challenge.lean`](StrongParking/Challenge.lean)** (689 lines). Using Mathlib definitions only, it states Theorems 1.1 to 1.7, Theorem 12.9 with two local facts from its proof, and Corollary 12.10. `VERIFY.md` prints the statements and their definitions.

**Paper.** W. J. Cahill, *The Strong Parking Conjecture for reflection groups*, December 2026, DOI [10.5281/zenodo.25704555](https://doi.org/10.5281/zenodo.25704555). **Release tag:** `strong-parking-v1.6`. **Toolchain:** `leanprover/lean4:v4.36.0-rc1`, with Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.
The DOI is reserved: until the paper is published there, the link answers "DOI not found". This repository has no copy of the paper; `VERIFY.md` and `CORRESPONDENCE.md` quote the printed statements.

## What is proved, and what is not

Each theorem, proposition, lemma, corollary and example of the paper has a Lean proof, and so has each remark with a mathematical claim. `CLAIMS.tsv` has 170 rows. The 100 rows for numbered statements cover 97 different numbers (2.1 has two rows and B.1 has three). The other 70 rows cover claims in the text and in the proofs.

- **[Theorem 12.9](VERIFY-OTHER.md#unitary-pair)** gives a system of degree $h+1$ that is not reduced for a finite irreducible complex reflection group satisfying (D) with unitary degrees $a$ and $ma<h$, $m\ge 2$. A degree $d$ is unitary when $d-1$ is prime to $h$. The [two local facts](VERIFY-OTHER.md#four-local) hold for every lower unitary degree.
- **[Corollary 12.10](VERIFY-OTHER.md#four-groups)** applies the theorem to G₂₉, G₃₂, G₃₃ and G₃₄ with $m=2$. The system degrees are 21, 31, 19 and 43 respectively. The Lean statements assume the respective degree lists and (D). The paper supplies these data for the named groups.
- **No theorem of the introduction assumes a published result.** Lean lists no such hypothesis for Theorems 1.1 to 1.7.
- **Two published results are named hypotheses of other entries.** Lean does not prove them here. Four rows of `CLAIMS.tsv` use them and have the status "proved relative to a cited hypothesis":
  - the existence of the map ϑ, in Lemma 9.6, Corollary 9.7 and Proposition 9.8 (Gordon 2003; Gordon and Griffeth 2012, Theorem 2.11). The printed text takes this map from the literature too;
  - the list of the reflection groups of rank three, in Remark 12.8 (Shephard and Todd 1954).
- **Some passages have no Lean statement:** credits, remarks on the literature, open questions, and in Section B.7 the sentence that the ranks are the same modulo 107 and the text on how the four systems were found. For the four groups of Section B.7 Lean proves the result by another argument; the column λ of the table and the four ranks over the complex numbers have theorems.
- **Two entries have a smaller scope than the passage that they quote.** The entry on Section B.7 has the column λ and the ranks over the complex numbers, and not the ranks modulo 107. The entry on the text after Theorem 1.1 has the sentence that a constant factor multiplies all fixed points by one number, for real groups; it does not have "explicit for one system only", which says what the paper does. `CORRESPONDENCE.md` names such sentences at the entries.
- **Theorem 1.6 has two formal versions.** `proposition_triv` uses the group of deck transformations of the universal covering, as Section 6.2 of the paper does. `deck_fundamental` proves that this is the fundamental group that the introduction names, and `reconstruction_fundamental` is Theorem 1.6 with that group.
- **Some formal proofs take another route than the paper.** The comments in the Lean files give the route in words.

AI systems wrote the Lean statements, the Lean proofs and the proofs in words, under the direction of the author. Two AI readers of two model families, who did not see the proofs, compared Theorems 1.1 to 1.7 with the printed text. They agree on Theorems 1.2, 1.3, 1.6 and 1.7. For Theorems 1.1, 1.4 and 1.5 one of them reports that the formal statement says more than the print. One more AI reader compared the 15 theorems that are new or have a new form in this release and in `strong-parking-v1.5` with the printed text, or with a description in words where the paper prints no statement, and gave MATCH for each. [`READERS.md`](StrongParking/READERS.md) has the reports. The paper says how AI systems were used.

## Verification guide

`VERIFY.md` has, for each theorem of the introduction: the statement as the paper prints it, the Lean name, the exact Lean statement, the definitions, the axioms, the hypotheses, the versions, and the commands to repeat the check. Start there. `VERIFY-OTHER.md` has the other statements of the paper.

## Check

You need Linux, `git`, `curl` and `bash`. The table under "Resource measurements" gives the disk use. We have run the check on Linux only. Lean runs on macOS too, but we have not tried `check.sh` there.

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
git checkout strong-parking-v1.6
# compare the hashes in VERIFY.md, Section 4
lake exe cache get    # compiled Mathlib, for the commit in lake-manifest.json
LEAN_NUM_THREADS=8 bash check.sh StrongParking
```

**Build status.** On 29 December 2026 `check.sh` passed on this release: 406 theorems, with the three standard axioms only. The files that did not change since `strong-parking-v1.4` were not compiled again in this run; for that release the check passed on the same day from an empty build folder.

`LEAN_NUM_THREADS=8` limits the number of threads; choose a number for your machine. Without it Lean uses all processors.
While step 1 runs, the script prints nothing. To see that it works: `tail -f .lake/build-StrongParking.log`. That log has many warnings of the form "imports ... from package `mathlib`, which is designed for use with the module system". They are expected and are not errors.

`check.sh` stops at the first failure and ends with the line `CHECK PASS: StrongParking`. It does three things:

1. It builds `StrongParking/` and the files of `Library/` that it imports.
2. It asks Lean for the axioms of each theorem in `CLAIMS.tsv` and `Solution.lean`. Only the three standard axioms `propext`, `Classical.choice` and `Quot.sound` are allowed. A `sorry` or any other axiom is a failure.
3. It compares the result with the committed file `AXIOMS.txt`.

**What `check.sh` does not show.** It does not show that the statements are the released ones: if somebody changes a statement and its proof together, the check still passes. The hashes in Section 4 of `VERIFY.md` show that the files are those of the release. Compare them, and check that git reports no changed file, before you build.

**Resource measurements.** The full build covers 257 Lean files. The axiom check expects 406 distinct entries, including the 17 theorems of `Solution.lean` and 38 second proofs. The values in the table are those of `strong-parking-v1.4`, which has 243 Lean files; they were not measured again. The sizes were measured on 29 December 2026 on a rented Linux server with `du -sh`.

| Measurement | Value |
|---|---|
| Full check from an empty build folder, wall time | 13 minutes 28 seconds with `LEAN_NUM_THREADS=8`, on a server with 32 virtual processors that did other work at the same time, with all files in shared memory (`/dev/shm`) and not on a disk |
| Processor time of the same run | 51 minutes |
| Memory | Not measured |
| Disk: Lean toolchain | 3.1 GB |
| Disk: Mathlib and the other packages | 7.3 GB |
| Disk: build folder | 1.8 GB in the run above. It grows with the length of the path of the repository, because Lake writes full paths into its files: 2.0 GB in a folder with a longer path |

**Smaller build.** The following target includes Theorems 1.1 to 1.7, Theorem 12.9 with its two local facts, and Corollary 12.10. It has 109 project files in total, counting the target itself. It omits the large computations for Remark 12.8.

```bash
LEAN_NUM_THREADS=4 lake build StrongParking.Solution
```

Time and memory for this four-thread build have not been measured. Then print the statements and the axioms with the commands in `VERIFY.md`, Section 5, "Look at one theorem yourself". `check.sh` itself always builds everything.

**Two optional checks** are in `VERIFY.md`, Section 5. `leanchecker` runs the kernel again on 256 modules. `lake comparator` compares the 17 theorems of `Solution.lean` with `Challenge.lean` and needs `bwrap`. Section 5 covers containers where `bwrap` cannot start. Both passed on 29 December 2026 for this release: about 12 minutes for `leanchecker` with 12 processes, and about 7 minutes for the comparison, which ran with the sandbox on.

## Files

In `StrongParking/`:

| File | Content |
|---|---|
| `CLAIMS.tsv` | the numbered statements of the paper, and claims in the text without a number: printed number, label, Lean name, the corresponding theorem of `Solution.lean` where available, status, assumptions, and the second Lean proof, if there is one in `ShortProofs/` |
| `CORRESPONDENCE.md` | for each statement: the printed text, the Lean statement, and the differences. The file is long, so GitHub can show it as plain text only; the same holds for `VERIFY-OTHER.md`. Read them in an editor that shows Markdown |
| `SpecificationAudit.md` | for each main definition: the comparison with the definition in the paper and with the literature, and examples to test it |
| `READERS.md` | the reports of two AI readers who compared Theorems 1.1 to 1.7 with the printed text, and the result of one more reader on 15 later theorems |
| `Challenge.lean` | 17 propositions from Mathlib definitions only, covering Theorems 1.1 to 1.7, Theorem 12.9 with its two local facts, and Corollary 12.10 |
| `Solution.lean` | a proof of each of the 17 propositions in `Challenge.lean` |
| `Statements.lean` | the numbered statements of the paper, among them Theorem 1.6 (`proposition_triv`; the paper proves it as Proposition 7.3) and Theorem 1.7 (`collision_printed`; the paper proves it as Corollary 8.9) |
| `OpenCase.lean` | Theorem 12.9 (`unitary_pair_general`), two local facts (`invariantValues`, `normalSeparation`) and Corollary 12.10 (`G29`, `G32`, `G33`, `G34`), indexed in `Statements.lean` |
| `Separate.lean` | statements that need a file of their own, because their library files cannot be imported together with the others |
| `AXIOMS.txt` | the axioms of each theorem, written by `check.sh --write`; a check without `--write` compares its list with this file |
| `Example*.lean` | the examples of the paper with their proofs |
| `Remarks.lean`, `Remarks/` | the remarks, and claims in the text without a number, with their proofs |
| `ShortProofs/` | second proofs of some statements, written along the proof that the paper prints |

The first comment of most Lean files outside `Library/ThirdParty/` has the proof in words and a statement of the theorems in words ("Hand proof and fidelity statement"). "Reader verdict" there means that a separate AI reader compared the statement in words with the Lean statement. It is not a check by a person.
Numbers in the names of files and theorems can differ from the printed numbers. The numbers in `CLAIMS.tsv`, in `CORRESPONDENCE.md` and in the comments are the printed ones. Some comments quote an earlier wording of a sentence of the paper; `CORRESPONDENCE.md` has the present one. Namespaces such as `PARKRANGE`, `GSTRONG`, `P6R95`, `C86` or `NRK2` are names from the time of the development; they have no mathematical meaning.

Status words in `CLAIMS.tsv`: `proved` (a Lean theorem without `sorry`), `proved relative to a cited hypothesis` (the Lean theorem has a published theorem as a named hypothesis). The column `assumptions` lists each such hypothesis.

## Versions

- Lean: `lean-toolchain`
- Mathlib and its dependencies: `lake-manifest.json` (exact commits)
- This repository: the tag `strong-parking-v1.6`. `git rev-parse 'strong-parking-v1.6^{commit}'` prints its commit. GitHub shows it under "Tags"; the list "Releases" can be empty.
- New in `strong-parking-v1.6`: two entries that assumed a published result do not assume it any more. `Remarks/RankTwoGroups.lean` proves the degrees and condition (D) for explicit generators of the 12 exceptional groups in the list after Proposition 12.6. So `rank_two_list` has a new form without a hypothesis, and `table` and `rank_two_orders` are new. `Library/FlatStructure/` and `Remarks/FrobeniusStructure.lean` construct the Frobenius structure on the orbit space of a real reflection group and prove the sentences of Section 5.3 on it (`orbit_frobenius`, `theta_frobenius`, `real_frobenius`). No other Lean statement or proof of the earlier releases was changed.
- New in `strong-parking-v1.5`: `Challenge.lean` states also Theorems 1.6 and 1.7 and the existence of their objects, from Mathlib definitions only, and `Solution.lean` proves these four propositions (`theorem_1_6`, `theorem_1_6_objects`, `theorem_1_7`, `theorem_1_7_objects`). `CLAIMS.tsv` names them in the column `challenge`. `READERS.md` has the reports of two readers on Theorems 1.1 to 1.7. `SpecificationAudit.md` has three more entries. Three files in `Remarks/` are new: `SolomonFormula.lean` proves the formula of Solomon for the groups of the paper, so Remark 11.6 has no assumed theorem any more; `FourRanks.lean` has the four ranks of Section B.7 over the complex numbers; `DeckGroup.lean` proves that the group of the deck transformations is the fundamental group, and Theorem 1.6 with this group. No Lean statement or proof of the earlier releases was changed.
- New in `strong-parking-v1.4`: Theorem 12.9 for every pair of unitary degrees $a$ and $ma<h$ (`unitary_pair_general`), with one row of `CLAIMS.tsv` and one proposition with its solution. The four statements for G₂₉, G₃₂, G₃₃ and G₃₄, which were Theorem 12.9 in `strong-parking-v1.3`, are now Corollary 12.10; their Lean names are the same. No Lean statement of the earlier releases was changed.
- New in `strong-parking-v1.3`: `StrongParking/OpenCase.lean` for the four statements for G₂₉, G₃₂, G₃₃ and G₃₄ and the two local facts, two rows of `CLAIMS.tsv` and six propositions with their solutions.
- New in `strong-parking-v1.2`: six modules in `StrongParking/Remarks/` with eight theorems for passages of the paper that had none, or that needed two theorems together (`SecondDegree`, `TextConstantFactor`, `TextOrderTen`, `TextLinePoint`, `TextLineValues`, `TextLeadingOne`); two theorems of `Library/` that belong to Lemma 5.1 and Proposition 11.2 are now in `CLAIMS.tsv` and `AXIOMS.txt` (`ll_exists`, `isLab_iff`); this guide includes a smaller build. No Lean statement or proof of the earlier releases was changed.
- The tags `strong-parking-v1`, `strong-parking-v1.1`, `strong-parking-v1.2`, `strong-parking-v1.3`, `strong-parking-v1.4` and `strong-parking-v1.5` are the earlier releases. The Lean code is the same in the first two.

## Citation

W. J. Cahill, *The Strong Parking Conjecture for reflection groups*, 2026, https://doi.org/10.5281/zenodo.25704555 (reserved; it works when the paper is published). `CITATION.cff` has the data for a citation of the paper and of this release.

## Licence

The Lean code and the scripts have the Apache License 2.0 (`LICENSE`). The text has the Creative Commons Attribution 4.0 International licence (`LICENSE-TEXT.md`).

19 files of `Library/` are, or contain, changed copies of the work of others, under the Apache License 2.0. The first comments of each of these files name the authors and the source.

- The 9 files of `Library/ThirdParty/` come from the Tau Ceti project (https://github.com/TauCetiProject/TauCeti). Seven of them have the copyright of Lean FRO, LLC. `PathHomotopy` and `UnitInterval` come from its commit `62d4da7013af99cbe5dbf073d5be16760c1c721c`, the other seven from its commit `cebc9b6046b14d2bd8d1c1088707109cdbac3a77`.
- Four files of `Library/CoxeterGroups/` (`AlternatingWords`, `ExchangeCondition`, `GeometricRepresentation`, `ParabolicCosets`) and five files of `Library/RootSystem/` (`Basic`, `DihedralParabolic`, `DihedralWords`, `FormA`, `FormB`) are, or contain, changed copies from the same project.
- `Library/Noncrossing/InvariantTheory.lean` has parts from the Tau Ceti project and from PaperLib (https://github.com/google-deepmind/formal-papers).
