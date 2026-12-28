# Lean proofs for "The Strong Parking Conjecture for reflection groups"

Lean 4 proofs of the theorems of the paper *The Strong Parking Conjecture for reflection groups* by W. J. Cahill. The statements are in `StrongParking/`. The proofs use `Library/`, which holds only the 104 files that this paper needs.

**To judge the claims, read one file first:** `StrongParking/Challenge.lean` (429 lines). It states Theorems 1.1 to 1.5 from Mathlib definitions only. Theorems 1.6 and 1.7 are not in that file; `VERIFY.md` prints them with their definitions.

**Paper.** W. J. Cahill, *The Strong Parking Conjecture for reflection groups*, December 2026, DOI [10.5281/zenodo.25704555](https://doi.org/10.5281/zenodo.25704555). **Release:** `strong-parking-v1.1`. **Toolchain:** `leanprover/lean4:v4.36.0-rc1`, with Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

## What is proved, and what is not

Each theorem, proposition, lemma, corollary and example of the paper has a Lean proof, and so has each remark with a mathematical claim. `CLAIMS.tsv` has 163 rows: 98 rows for the numbered statements (95 different numbers; 2.1 has two rows and B.1 has three) and 65 rows for claims in the text and in the proofs.

- **No theorem of the introduction assumes a published result.** Lean lists no such hypothesis for Theorems 1.1 to 1.7.
- **Five published results are named hypotheses of other entries.** Lean does not prove them here. Seven rows of `CLAIMS.tsv` use them and have the status "proved relative to a cited hypothesis":
  - the existence of the map ϑ, in Lemma 9.6, Corollary 9.7 and Proposition 9.8 (Gordon 2003; Gordon and Griffeth 2012, Theorem 2.11). The printed text takes this map from the literature too;
  - formula (5) of Solomon (1963), in the last sentence of Remark 11.6;
  - the degrees of the 12 exceptional groups of rank two, and condition (D) for them, in the list after Proposition 12.6 (Shephard and Todd 1954, Table VII; Bessis 2015, Theorem 2.4);
  - the list of the reflection groups of rank three, in Remark 12.8 (Shephard and Todd 1954);
  - the theorem of Dubrovin (1998) on the Euler field and the unit, in one sentence of Section 5.3.
- **Some passages have no Lean statement:** credits, remarks on the literature, open questions, the sentences on a constant factor of the map in Section 1.2, and in Section B.7 the table of ranks modulo a prime and the text on how the four systems were found. For the four groups of Section B.7 Lean proves the result by another argument. `CORRESPONDENCE.md` names such sentences at the entries.
- **Some formal proofs take another route than the paper.** The comments in the Lean files give the route in words.

AI systems wrote the Lean statements, the Lean proofs and the proofs in words, under the direction of the author. The paper says how AI systems were used.

## Verification guide

`VERIFY.md` has, for each theorem of the introduction: the statement as the paper prints it, the Lean name, the exact Lean statement, the definitions, the axioms, the hypotheses, the versions, and the commands to repeat the check. Start there. `VERIFY-OTHER.md` has the other statements of the paper.

## Check

You need Linux or macOS, `git`, `curl`, `bash` and [elan](https://github.com/leanprover/elan), with `~/.elan/bin` on the `PATH`. elan installs the Lean version that `lean-toolchain` names. The page of elan gives this command to install it: `curl https://elan.lean-lang.org/elan-init.sh -sSf | sh`.

```bash
git clone https://github.com/latitude441/strong-parking-lean
cd strong-parking-lean
git checkout strong-parking-v1.1
lake exe cache get    # compiled Mathlib, for the commit in lake-manifest.json
bash check.sh StrongParking
```

`check.sh` stops at the first failure and ends with the line `CHECK PASS: StrongParking`. It does three things:

1. It builds `StrongParking/` and the files of `Library/` that it imports.
2. It asks Lean for the axioms of each theorem in `CLAIMS.tsv` and `Solution.lean`. Only the three standard axioms `propext`, `Classical.choice` and `Quot.sound` are allowed. A `sorry` or any other axiom is a failure.
3. It compares the result with the committed file `AXIOMS.txt`.

**What `check.sh` does not show.** It does not show that the statements are the released ones: if somebody changes a statement and its proof together, the check still passes. The hashes in Section 4 of `VERIFY.md` show that the files are those of the release. Compare them, and check that git reports no changed file, before you build.

The build compiles 236 Lean files. From an empty build folder this took 46 minutes of wall time and 84 minutes of processor time on a busy shared machine with 16 processors; the build folder has 2.0 GB. One file (`StrongParking/Remarks/S12_7.lean`) needs about 20 GB of memory.
Mathlib and its dependencies need 7.4 GB of disk and the Lean toolchain 3.1 GB. The download cache of Mathlib comes on top of this.

## Files

In `StrongParking/`:

| File | Content |
|---|---|
| `CLAIMS.tsv` | the numbered statements of the paper, and claims in the text without a number: printed number, label, Lean name, status, assumptions, and the second Lean proof, if there is one in `ShortProofs/` |
| `CORRESPONDENCE.md` | for each statement: the printed text, the Lean statement, and the differences |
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
Numbers in the names of files and theorems can differ from the printed numbers. The numbers in `CLAIMS.tsv`, in `CORRESPONDENCE.md` and in the comments are the printed ones. Namespaces such as `PARKRANGE`, `GSTRONG`, `P6R95`, `C86` or `NRK2` are names from the time of the development; they have no mathematical meaning.

Status words in `CLAIMS.tsv`: `proved` (a Lean theorem without `sorry`), `proved relative to a cited hypothesis` (the Lean theorem has a published theorem as a named hypothesis). The column `assumptions` lists each such hypothesis.

## Versions

- Lean: `lean-toolchain`
- Mathlib and its dependencies: `lake-manifest.json` (exact commits)
- This repository: the tag `strong-parking-v1.1`. `git rev-parse 'strong-parking-v1.1^{commit}'` prints its commit.
- The tag `strong-parking-v1` is the earlier release. The Lean code is the same in both releases; the guides, the lists and the comments follow the present text of the paper.

## Citation

W. J. Cahill, *The Strong Parking Conjecture for reflection groups*, 2026, https://doi.org/10.5281/zenodo.25704555. `CITATION.cff` has the data for a citation of the paper and of this release.

## Licence

The Lean code and the scripts have the Apache License 2.0 (`LICENSE`). The text has the Creative Commons Attribution 4.0 International licence (`LICENSE-TEXT.md`).

19 files of `Library/` are, or contain, changed copies of the work of others, under the Apache License 2.0. The first comments of each of these files name the authors and the source.

- The 9 files of `Library/ThirdParty/` come from the Tau Ceti project (https://github.com/TauCetiProject/TauCeti). Seven of them have the copyright of Lean FRO, LLC. `PathHomotopy` and `UnitInterval` come from its commit `62d4da7013af99cbe5dbf073d5be16760c1c721c`, the other seven from its commit `cebc9b6046b14d2bd8d1c1088707109cdbac3a77`.
- Four files of `Library/CoxeterGroups/` (`AlternatingWords`, `ExchangeCondition`, `GeometricRepresentation`, `ParabolicCosets`) and five files of `Library/RootSystem/` (`Basic`, `DihedralParabolic`, `DihedralWords`, `FormA`, `FormB`) are, or contain, changed copies from the same project.
- `Library/Noncrossing/InvariantTheory.lean` has parts from the Tau Ceti project and from PaperLib (https://github.com/google-deepmind/formal-papers).
