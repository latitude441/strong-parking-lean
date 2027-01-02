# Lean proofs for "Parking functions and fixed points for real reflection groups"

Lean 4 proofs of the theorems of the paper *Parking functions and fixed points for real reflection groups* by W. J. Cahill (January 2027). This is the release `strong-parking-v1.17` of 1 January 2027. It differs from `strong-parking-v1.16` only in texts: they now say that the author compared the formal statements of the main theorems with the printed ones.

**Start with [`Challenge.lean`](Challenge.lean).** It uses Mathlib definitions only. It defines each further notion and states the main theorems. The proofs are left out there on purpose: each theorem has `sorry` in the place of its proof. [`Solution.lean`](Solution.lean) proves the same statements under the same names.

**Toolchain:** `leanprover/lean4:v4.36.0-rc1`, with Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c` (`lake-manifest.json` has all commits).

## The theorems and earlier work

Let `W` be a finite irreducible real reflection group of rank `n` with the Coxeter number `h`, and let `k ≥ 1`. A system is a homogeneous polynomial map of degree `kh + 1` on the complex reflection representation that commutes with `W` and vanishes only at `0`. It is reduced if all its fixed points are simple. D. Armstrong, V. Reiner and B. Rhoades (*Parking spaces*, 2015, for `k = 1`) and Rhoades (*Parking structures: Fuss analogs*, 2014, for every `k`) conjectured that the fixed points of every system correspond one to one to the `k`-noncrossing parking functions of `W`, with the actions of `W` and of a cyclic group of order `kh`.

- **Theorem 1.1.** Reduced systems exist, and for each of them this correspondence exists. An element `w g^j` of the two groups fixes `(kh + 1)^e` parking functions, where `e` is the multiplicity of the eigenvalue `ω^j` of `w`.
- **Theorem 1.2.** The reduced systems are a non-empty Zariski open set. For every system there is an equivariant surjection from the parking functions to the fixed points whose fibres have the multiplicities as sizes. The conjecture for every system is true only for `n = 1`, for `n = 2` and `k = 1`, and for `n = 2`, `k = 2` and `h` odd. So it is false for every `W` of rank at least three.
- **Theorem 1.3.** A line in the orbit space of `W`, in the direction of the last coordinate, is determined by its monodromy. The monodromy is a homomorphism to `W`, and each homomorphism that satisfies the two conditions of the theorem occurs. The paper also says this in terms of factorizations of the Coxeter element; that form is not a part of the compared statement. Theorem 1.3 is a form of the trivialization theorem of D. Bessis (2015).
- **Example 2.2.** For the symmetric group on four letters and `k = 1` a system has 77 fixed points, and there are 125 parking functions.

Before, the correspondence was known for some system in the types B, C and D (Armstrong, Reiner and Rhoades; Rhoades), for the dihedral groups and for type A (Rhoades), and Etingof had proved that reduced systems exist. Some cases of the count in Theorem 1.1 were known too, among them `k = 1` for the exceptional types, by computer or in a preprint of P. Graham of 2026. Section 1.4 of the paper has the details. We know of no earlier formal proof of these theorems. On 1 January 2027 we searched an index of public libraries of formal proofs, made on 10 December 2026, and found none; such a search cannot exclude one.

The conjecture for every system is the strong version of the Main Conjecture of Armstrong, Reiner and Rhoades, which Rhoades stated for every `k`. Theorem 1.2 and Example 2.2 contradict published statements on it. Footnote 9 of *Parking spaces* announces the strong version for the type `A_3` and `k = 1`; Example 2.2 excludes it. Table 1 of Rhoades, *Evidence for parking conjectures* (2017), lists the strong version for the type `A_2` and all `k ≥ 1`; by Theorem 1.2 it holds for `k ≤ 2` only. The last sentence of Proposition 2.13 of *Parking spaces* and the first sentence of Proposition 4.4 of *Parking structures: Fuss analogs* say that the fixed points on lines that are intersections of mirrors have multiplicity one; Example 2.2 of the paper shows that the multiplicity can be four. The numbers of the propositions and of the footnote are those of arXiv:1204.1760 and arXiv:1205.4293; Table 1 is that of the journal article. Section 1.4 of the paper has the details.

## Printed statements and Lean names

"Compared" says whether `lake comparator` compares the statement in `Challenge.lean` with the proved theorem. The names that start with `Palomar.` are in `Challenge.lean` and `Solution.lean`. The other names are in `StrongParking/`; they are proved too, but no statement of `Challenge.lean` restates them.

| Printed statement | Lean name | Compared | Note |
|---|---|---|---|
| Theorem 1.1 | `Palomar.theorem_1_1`<br>`StrongParking.intro_main` | yes: `theorem_1_1` |  |
| Theorem 1.2 | `Palomar.theorem_1_2`<br>`StrongParking.intro_all` | yes: `theorem_1_2` |  |
| Theorem 1.3 | `Palomar.theorem_1_3`<br>`Palomar.theorem_1_3_objects`<br>`StrongParking.ShortPaper.reconstruction_real`<br>`StrongParking.proposition_triv`<br>`StrongParking.DeckGroup.deck_fundamental`<br>`StrongParking.DeckGroup.reconstruction_fundamental` | yes: `theorem_1_3`, `theorem_1_3_objects` | deck group of a universal covering; deck_fundamental: it is the fundamental group; theorem_1_3_objects: the objects exist, the vector v for each choice of basic invariants |
| Section 3.1, the vector v of (3.2) | `StrongParking.ShortPaper.vector_exists` | no | for each choice of basic invariants in the order of their degrees |
| Example 2.1 | `StrongParking.ShortPaper.SThree.example_bijection`<br>`StrongParking.ExampleS3.example_U`<br>`StrongParking.ExampleS3.example_Theta`<br>`StrongParking.ExampleS3.example_roots`<br>`StrongParking.ExampleS3.example_labels`<br>`StrongParking.ExampleS3.example_rotation`<br>`StrongParking.ShortPaper.TwoExamples.plane_example`<br>`StrongParking.ShortPaper.TwoExamples.plane_system` | no | example_U: the group, its reflections, the invariants and the degrees; plane_example: the map, its zero, its 16 fixed points and their multiplicity 1 |
| Example 2.2 | `Palomar.example_2_2`<br>`StrongParking.ExampleS4.example_rank_three`<br>`StrongParking.ShortPaper.SFour.example_types`<br>`StrongParking.Tex_sys`<br>`StrongParking.mult_four`<br>`StrongParking.ExampleS4.example_points`<br>`StrongParking.ShortPaper.local_ring`<br>`StrongParking.ShortPaper.basis` | yes: `example_2_2` | compared: the group, h = 4, the system, the numbers 77, 61, 16, 125 and the multiplicities; the other sentences are not compared; the remark that the line C v is an intersection of mirrors has no Lean statement |
| Lemma 3.1 | `StrongParking.ShortPaper.lemma_carter` | no |  |
| Lemma 3.2 | `StrongParking.ShortPaper.lemma_average_gradients` | no |  |
| Lemma 3.3 | `StrongParking.lemma_order` | no |  |
| Proposition 3.4 | `StrongParking.ShortPaper.chains_real` | no |  |
| Lemma 4.1 | `StrongParking.ShortPaper.lemma_linear_gram`<br>`StrongParking.ShortPaper.gram_pencil` | no |  |
| Lemma 4.2 | `StrongParking.ShortPaper.lemma_monodromy_gram` | no |  |
| Lemma 5.1 | `StrongParking.lemma_finite` | no |  |
| Lemma 5.2 | `StrongParking.lemma_speed_one`<br>`StrongParking.ShortPaper.lemma_speed_field` | no | (1) and (2) |
| Lemma 5.3 | `StrongParking.lemma_zeros_one`<br>`StrongParking.lemma_zeros_two` | no |  |
| Proposition 5.4 | `StrongParking.proposition_map` | no |  |
| Lemma 6.1 | `StrongParking.lemma_lift` | no |  |
| Lemma 6.2 | `StrongParking.lemma_zero` | no | stated for each finite group |
| Lemma 6.3 | `StrongParking.lemma_type`<br>`StrongParking.lemma_inj` | no | (1) and (2) |
| Lemma 6.4 | `StrongParking.lemma_sectors` | no |  |
| Lemma 6.5 | `StrongParking.lemma_limit_cov` | no |  |
| Lemma 7.1 | `StrongParking.ShortPaper.bundle_real` | no | for each choice of real logarithms |
| Proposition 7.2 | `StrongParking.ShortPaper.surjective_real` | no |  |
| Proposition 8.1 | `StrongParking.proposition_Psi_cov` | no | stated for a larger class of groups |
| Lemma 8.2 | `StrongParking.lemma_burnside` | no |  |
| Lemma 8.3 | `StrongParking.lemma_bezout` | no | stated for each complex number ω with ω^(kh) = 1, and for each group of matrices |
| Section 9, last sentence | `StrongParking.ShortPaper.TwoExamples.four_and_one`<br>`StrongParking.ShortPaper.TwoExamples.branch_exists`<br>`StrongParking.ShortPaper.TwoExamples.branch_count` | no | each map of the construction has four parking functions over each of the 16 points and one over each of the other 61; branch_count: the number over a fixed point is its multiplicity |
| Proposition 10.1 | `StrongParking.strong_ranktwo` | no |  |
| Proposition 11.1 | `StrongParking.not_reduced_exists`<br>`AppendixB.not_reduced_three` | no | the second name is the case n >= 3 along the printed proof; the first says it for a larger range |
| Proposition 11.2 | `StrongParking.roots_trace` | no | the printed clause is the first part |
| Lemma 11.3 | `StrongParking.SecondDegree.second_degree` | no |  |

The names `StrongParking.ShortPaper.…` are in `StrongParking/ShortPaper/`. That folder has the statements in the form in which this paper prints them. Many of the other theorems are for a larger class of groups, the finite irreducible complex reflection groups whose degrees and codegrees satisfy $d_i + d_i^* = h$. A real reflection group is a case (`StrongParking.Frobenius.real_setting`).

## New in `strong-parking-v1.13` and `strong-parking-v1.14`: theorems of the longer text

The folder `StrongParking/` also has the theorems of a longer text of the same author, *The Strong Parking Conjecture for reflection groups*. In `strong-parking-v1.12` four of its statements (Lemma 9.6, Corollary 9.7, Proposition 9.8 and Remark 12.8) assumed a published result. In `strong-parking-v1.13` only Remark 12.8 did, in one clause, and in `strong-parking-v1.14` no theorem of the table does. The theorems with the names `StrongParking.Statement.…` are in `StrongParking/StatementCheck.lean`, and `StrongParking.RankThree.…` is in `StrongParking/RankThree/`. `Challenge.lean` does not state them, and `lake comparator` does not compare them.

| Printed statement of the longer text | Lean name | Assumes a published result | Note |
|---|---|---|---|
| Section 9.2, text before Lemma 9.6 | `StrongParking.Statement.text_before_9_6`<br>`StrongParking.Statement.data_exist` | no | for each finite irreducible real reflection group and each `k ≥ 0` the map `ϑ` of the rational Cherednik algebra exists, its image generates an ideal of finite codimension, and 0 is the only zero of its system `T_ϑ`; the print cites both facts. `data_exist`: the hypotheses can be met |
| Lemma 9.6 | `StrongParking.Statement.lemma_9_6` | no | with the existence of `ϑ` |
| Corollary 9.7 | `StrongParking.Statement.corollary_9_7` | no | no condition on the codimension |
| Proposition 9.8 | `StrongParking.Statement.proposition_9_8` | no | all three parts |
| Remark 12.8 | `StrongParking.Statement.remark_12_8`<br>`StrongParking.RankThree.rank_three`<br>`StrongParking.RankThree.rank_three_notRed` | no | `rank_three` is the case `k = 1`, for every `W` of rank three with `d_i + d_i^* = h`, real or not, in the words of Mathlib. The paper takes the groups from the list of G. C. Shephard and J. A. Todd (1954); the proof here uses no list. The sentence of the paper that the list is complete is not a part of these theorems |
| Corollary 12.10 | `StrongParking.Statement.corollary_12_10`<br>`StrongParking.Statement.named_groups_exist` | no | `G_29`, `G_32`, `G_33` and `G_34` are defined by generating reflections, up to conjugation. Irreducibility, the condition `d_i + d_i^* = h` and the printed degrees are proved. That these groups have these names in the list of Shephard and Todd is not a theorem here |

The proof that 0 is the only zero of `T_ϑ` is one argument for all groups and uses no classification; `StrongParking/Remarks/CherednikZeros.lean` has it in words. `StrongParking/RankThree/Statement.lean` has the proof of `rank_three` in words. One published result is still a hypothesis in `StrongParking/`, of two theorems that are not in the table of this section: `rank_three_of_table` says that the list in Remark 12.8 is complete if the table of Shephard and Todd for rank three is right, and the older theorem `remark_12_7_table` has the last conclusion of the remark with this table as a hypothesis. Their tool `remark_12_7` has the complete list as a hypothesis. No other theorem uses these three. `StrongParking/CORRESPONDENCE.md` has each of these statements beside the printed text. An AI reader, who had only Lean statements with their definitions, the eight theorems of `strong-parking-v1.13` among them, with neutral names for the theorems and without comments, proofs or the paper, wrote down in words what they say. For each of them with hypotheses the reader named a case in which the hypotheses hold. The reader found one published result among the hypotheses, the list in the third clause of Remark 12.8 as it was then. This clause now has no such hypothesis, and nothing else changed in the eight theorems. Another AI reader read `rank_three` in the same way, and found no published result among its hypotheses and a group for which they hold. A second AI agent compared these words with the printed text in `StrongParking/CORRESPONDENCE.md`, and found no difference other than those that the table and the notes there give.

## Differences between the compared statements and the print

- $k$ is written `m + 1` with a natural number `m`.
- The multiplicity of an eigenvalue is its multiplicity as a root of the characteristic polynomial. For a matrix of finite order this is the dimension of the eigenspace.
- Theorem 1.3 uses the group of the deck transformations of a universal covering of $\mathbb C \setminus Z$ in place of the fundamental group with the base point far out. `StrongParking.DeckGroup.deck_fundamental` proves that the two groups are the same.
- `theorem_1_3_objects` does not say that the vector $v$ is regular, as (3.2) of the paper does. This follows from $\pi(v) = e_n$, because $e_n$ is not in the discriminant. `StrongParking.ShortPaper.vector_exists` states it, and it is not compared.
- `example_2_2` has the numbers of the example (77 fixed points, 61 of multiplicity one and 16 of multiplicity four, 125 parking functions), and not each sentence of its text.

No theorem of the first table assumes a published result. AI systems wrote the Lean statements, the Lean proofs and the proofs in words, under the direction of the author. **The author compared the formal statements of the main theorems with the printed ones. No person has compared the other formal statements.** AI readers compared other Lean forms of Theorems 1.1, 1.2 and 1.3 with the print. The five compared statements are derived from these forms. On 31 December 2026 an AI reader, who had `Challenge.lean` without its comments and did not have the paper, wrote down in words what the five statements say. A second AI agent compared these words with the print. For Theorems 1.1, 1.2 and 1.3 it found no difference in content. It found that `theorem_1_3_objects` said less than the paper: it had the vector $v$ for some choice of basic invariants only. It also found that `example_2_2` has the numbers of Example 2.2, and not each sentence of its text. On 1 January 2027 `theorem_1_3_objects` was changed to each choice. After this change another AI reader put the five statements into words in the same way, and another AI agent compared them with the print. Theorems 1.1, 1.2 and 1.3 say the same as the paper, with the deck group in Theorem 1.3. `theorem_1_3_objects` says the same as the text before Theorem 1.3, and less than (3.2), because it does not say that $v$ is regular. `example_2_2` says the same as the text after Theorem 1.2, and less than the whole of Example 2.2. In the same way two AI agents read and compared the file `StrongParking/ShortPaper/TwoExamples.lean`. They found no statement that contradicts the print; the file has only a part of the two examples, and other theorems of the table have most of the rest. The other statements of the first table outside `Challenge.lean` have not been compared with this paper in this way.

## Check

You need Linux, `git`, `curl`, `bash`, [elan](https://github.com/leanprover/elan), and `bwrap` for the comparison.

```bash
lake exe cache get
LEAN_NUM_THREADS=8 lake build
lake comparator --config comparator.json
```

`VERIFY.md` has the expected output of each command, the runs on these files, among them a build from an empty folder, and the file hashes. `bash check.sh` does all checks in one call.

The comparison checks that the theorems of `Solution.lean` have the statements of `Challenge.lean`, that they use only the axioms `propext`, `Classical.choice` and `Quot.sound`, and that the kernels accept their proofs.

## Files

| Path | Content |
|---|---|
| `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml` | the compared statements, their proofs, and the data for the registry |
| `StrongParking/ShortPaper/` | the statements of this paper for real groups (`RealGroups`, `Bundle`), its two examples (`SThreeBijection`, `SFourTypes`, `LocalRing`, `TwoExamples`), and the main theorems (`Definitions`, `MainTheorems`) |
| `StrongParking/` | the theorems of the longer text *The Strong Parking Conjecture for reflection groups* by the same author, for which these modules were first written |
| `Library/` | the proofs that these theorems need |

The files `StrongParking/CLAIMS.tsv`, `CORRESPONDENCE.md`, `READERS.md`, `SpecificationAudit.md` and `AXIOMS.txt`, and the numbers of theorems in the comments of `StrongParking/` outside `ShortPaper/`, belong to the longer text. Its Theorem 1.6 is Theorem 1.3 here. Where these files name `VERIFY.md` or `VERIFY-OTHER.md`, they mean pages of the longer text that are not in this release, and not the `VERIFY.md` of this release.

## Licence

The Lean code and the scripts have the Apache License 2.0 (`LICENSE`). The text has the Creative Commons Attribution 4.0 International licence (`StrongParking/LICENSE-TEXT.md`). The comments inside the `.lean` files are under the Apache License 2.0 too, as the code is.

20 files of `Library/` are, or contain, changed copies of the work of others, under the Apache License 2.0. The first comments of each of these files name the authors and the source.

- The 9 files of `Library/ThirdParty/` come from the Tau Ceti project (https://github.com/TauCetiProject/TauCeti).
- Four files of `Library/CoxeterGroups/` (`AlternatingWords`, `ExchangeCondition`, `GeometricRepresentation`, `ParabolicCosets`) and five files of `Library/RootSystem/` (`Basic`, `DihedralParabolic`, `DihedralWords`, `FormA`, `FormB`) are, or contain, changed copies from the same project.
- `Library/Noncrossing/InvariantTheory.lean` and `Library/Noncrossing/InvariantTheory/Part1.lean` have parts from PaperLib (https://github.com/google-deepmind/formal-papers). `InvariantTheory/Part1.lean` also has parts from the Tau Ceti project.
