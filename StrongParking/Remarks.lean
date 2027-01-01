/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.AllSystemsRoots
public import StrongParking.Remarks.AllSystemsS4
public import StrongParking.Remarks.BundleSplitting
public import StrongParking.Remarks.CherednikNotMultiple
public import StrongParking.Remarks.CherednikSystem
public import StrongParking.Remarks.CherednikZeros
public import StrongParking.Remarks.ConstructedMaps
public import StrongParking.Remarks.CountsForAllRoots
public import StrongParking.Remarks.DeckGroup
public import StrongParking.Remarks.DunklSystemExists
public import StrongParking.Remarks.EisensteinRing
public import StrongParking.Remarks.EndNodeHyperplane
public import StrongParking.Remarks.EndNodeLines
public import StrongParking.Remarks.FibresAsInducedSets
public import StrongParking.Remarks.FieldBracketsAndSpectra
public import StrongParking.Remarks.FilteredDeformations
public import StrongParking.Remarks.FilteredDeformationsNumber
public import StrongParking.Remarks.FixedPointQuotient
public import StrongParking.Remarks.FormValues
public import StrongParking.Remarks.FourRanks
public import StrongParking.Remarks.G29Corollary
public import StrongParking.Remarks.G29Matrix
public import StrongParking.Remarks.GaussMirrors
public import StrongParking.Remarks.GeneratedByNReflections
public import StrongParking.Remarks.FrobeniusStructure
public import StrongParking.Remarks.GradientCriticalPoints
public import StrongParking.Remarks.GramCheck
public import StrongParking.Remarks.GramCorollary
public import StrongParking.Remarks.GramCriterion
public import StrongParking.Remarks.GramDegree
public import StrongParking.Remarks.GramDuality
public import StrongParking.Remarks.GramGroup
public import StrongParking.Remarks.GramGroups
public import StrongParking.Remarks.HilbertSeriesCounts
public import StrongParking.Remarks.HyperplanePointCount
public import StrongParking.Remarks.IntervalOrdersAndRoots
public import StrongParking.Remarks.IsotropyOfFixedSpaces
public import StrongParking.Remarks.LabelsForMultiples
public import StrongParking.Remarks.LengthAdditivity
public import StrongParking.Remarks.LineCountBound
public import StrongParking.Remarks.LoopGradientMilnor
public import StrongParking.Remarks.LoopOfSystems
public import StrongParking.Remarks.MirrorBound
public import StrongParking.Remarks.MirrorCount
public import StrongParking.Remarks.MirrorOrbits
public import StrongParking.Remarks.MultiplicityBound
public import StrongParking.Remarks.NamedGroups
public import StrongParking.Remarks.NoContinuousChoice
public import StrongParking.Remarks.NonReducedComponent
public import StrongParking.Remarks.NonReducedDimension
public import StrongParking.Remarks.OrbitEquationMultiplicity
public import StrongParking.Remarks.OrbitMeanExample
public import StrongParking.Remarks.OrbitMultiplicityExample
public import StrongParking.Remarks.ParkInducedModules
public import StrongParking.Remarks.PointsOnLines
public import StrongParking.Remarks.RankTwoFixedPoints
public import StrongParking.Remarks.RankTwoGroups
public import StrongParking.Remarks.RankTwoList
public import StrongParking.Remarks.ReducedSystemsCovering
public import StrongParking.Remarks.RegularFromField
public import StrongParking.Remarks.S10_4
public import StrongParking.Remarks.S11_5
public import StrongParking.Remarks.S11_5b
public import StrongParking.Remarks.S11_6
public import StrongParking.Remarks.S11_6b
public import StrongParking.Remarks.S12_3
public import StrongParking.Remarks.S12_7
public import StrongParking.Remarks.S12_7_Converse
public import StrongParking.Remarks.S12_7_Determinants
public import StrongParking.Remarks.S12_7_Table
public import StrongParking.Remarks.S12_7b
public import StrongParking.Remarks.S8_5
public import StrongParking.Remarks.S9_3
public import StrongParking.Remarks.SecondDegree
public import StrongParking.Remarks.SecondSystemLocalRing
public import StrongParking.Remarks.SecondSystemS4
public import StrongParking.Remarks.SolomonFormula
public import StrongParking.Remarks.TextA2
public import StrongParking.Remarks.TextAngles
public import StrongParking.Remarks.TextApply
public import StrongParking.Remarks.TextBlackWhite
public import StrongParking.Remarks.TextCaseA
public import StrongParking.Remarks.TextChangeInvariants
public import StrongParking.Remarks.TextCone
public import StrongParking.Remarks.TextConstantFactor
public import StrongParking.Remarks.TextDeckClass
public import StrongParking.Remarks.TextDegrees
public import StrongParking.Remarks.TextDiagram
public import StrongParking.Remarks.TextDihedral
public import StrongParking.Remarks.TextDihedralCoxeter
public import StrongParking.Remarks.TextEndNode
public import StrongParking.Remarks.TextFactThree
public import StrongParking.Remarks.TextFacts
public import StrongParking.Remarks.TextFlats
public import StrongParking.Remarks.TextGradients
public import StrongParking.Remarks.TextHarmonic
public import StrongParking.Remarks.TextIntro
public import StrongParking.Remarks.TextLeadingOne
public import StrongParking.Remarks.TextLinePoint
public import StrongParking.Remarks.TextLineValues
public import StrongParking.Remarks.TextNotFaithful
public import StrongParking.Remarks.TextOnlyMap
public import StrongParking.Remarks.TextOrbitMap
public import StrongParking.Remarks.TextOrderTen
public import StrongParking.Remarks.TextOrders
public import StrongParking.Remarks.TextPassages
public import StrongParking.Remarks.TextPsi
public import StrongParking.Remarks.TextRealGroups
public import StrongParking.Remarks.TextRecord
public import StrongParking.Remarks.TextReducible
public import StrongParking.Remarks.TextRotationMaps
public import StrongParking.Remarks.TextRotations
public import StrongParking.Remarks.TextSFour
public import StrongParking.Remarks.TextSection
public import StrongParking.Remarks.TextSection3
public import StrongParking.Remarks.TextSection45
public import StrongParking.Remarks.TextSection6
public import StrongParking.Remarks.TextSmallest
public import StrongParking.Remarks.TextSystems
public import StrongParking.Remarks.TextWeakForm
public import StrongParking.Remarks.TextWhichParking
public import StrongParking.Remarks.ThetaNotGradient
public import StrongParking.Remarks.ZeroCountExample
public import StrongParking.RankThree.Examples

@[expose] public section

/-!
# The remarks of the paper and the claims in the text

This file imports the modules of `Remarks/`: Remarks 8.5, 9.5, 10.4, 11.6, 11.8, 12.4 and 12.8, the paragraph after Theorem 1.4 (`AllSystemsRoots`) and the list of the groups of rank two after Proposition 12.6
(`RankTwoList`). The numbers in the names of the files and of the theorems can differ from the printed numbers; `CLAIMS.tsv` has the printed ones. Each module has its hand proof and its fidelity statement in the first comment. `S11_5b` and `S11_6b` add steps to `S11_5` and `S11_6`. For Remark 12.8 the main theorems are `RankThree.rank_three` (`StrongParking/RankThree/Statement.lean`), `remark_12_7_table` (`S12_7_Table`, with the list of Shephard and Todd as a hypothesis),
`remark_12_7_converse` (`S12_7_Converse`), `remark_12_7_systems` (`S12_7b`) and `remark_12_7_determinants` (`S12_7_Determinants`).

More numbered statements: `IntervalOrdersAndRoots` (Corollaries 4.9, 5.8 and 11.3), `FieldBracketsAndSpectra` (Propositions 5.3 and 9.8), `CherednikNotMultiple` (Proposition 9.8), `BundleSplitting` (Corollary 7.4), `MultiplicityBound` (Lemma 8.6 and Appendix B), `LoopGradientMilnor` (Remark 8.10 and Section B.3),
`FixedPointQuotient` (Proposition 9.3), `FilteredDeformations` (Proposition 11.7), `RankTwoFixedPoints` (Corollary 12.3), `EndNodeHyperplane` (Proposition B.3) and `SecondSystemS4` (the text after Example 2.1).

`OrbitEquationMultiplicity` has Proposition 9.4 (the multiplicities of the zeros of the orbit equations), and `LineCountBound` has the bound after Proposition B.3 with the number of the lines. Two more modules have statements for which `CLAIMS.tsv` has no row:
`OrbitMultiplicityExample` (one value in the text after Proposition 9.4) and `LengthAdditivity` (ranks and reflection lengths below a Coxeter element).

Eleven more modules: `HyperplanePointCount` (Lemma 8.6, Proposition B.3 and the text on Example 2.1 after it), `GeneratedByNReflections` (Section 1.3 and Appendix A), `LabelsForMultiples` (the text after Lemma 6.6), `FibresAsInducedSets` (the text after Corollary 8.9),
`FilteredDeformationsNumber` and `HilbertSeriesCounts` (Proposition 11.7 and the first proof of Theorem 11.1(3) and (4)), `ReducedSystemsCovering` (Section 15.2) and `GradientCriticalPoints` (Section B.3). `SecondSystemLocalRing` has the local ring and the isomorphism of the two sets of fixed points
in the text after Example 2.1. `NoContinuousChoice` (an addition to Remark 8.10) has statements for which `CLAIMS.tsv` has no row.

Five modules complete text that the modules above have in part: `IsotropyOfFixedSpaces` (the text after Corollary 8.9, with `FibresAsInducedSets`), `LoopOfSystems` (Remark 8.10), `CountsForAllRoots` (the first proof of Theorem 11.1(3) and (4), with `HilbertSeriesCounts`),
`ThetaNotGradient` (Section B.3) and `PointsOnLines` (the text after Proposition B.3, with `LineCountBound` and `HyperplanePointCount`).

Seven more modules: `EndNodeLines` (Proposition B.3 in one theorem, with the number of the lines), `NonReducedComponent` and `NonReducedDimension` (the text after Proposition B.3 on the component of the set of the nonreduced systems, and the dimensions),
`ParkInducedModules` (Remark 11.8, the sum of induced modules), `ConstructedMaps` (the maps that the proof of Theorem 8.8 constructs, with Corollary 8.9 (Theorem 1.7) and Proposition 9.4 for them),
`OrbitMeanExample` (the text after Proposition 9.4 on the point `(s,s,s)` of Example 2.1) and `ZeroCountExample` (the next paragraph: all zeros of `G_X` in this example).

Three more modules: `SolomonFormula` (the formula of Solomon in Remark 11.6, proved for the groups with (D)), `FourRanks` (the ranks in the table of Section B.7, over the complex numbers) and `DeckGroup` (Theorem 1.6 and Section 6.2:
the group of the deck transformations is the fundamental group with a base point far out, and Theorem 1.6 with this group).

One more module: `AllSystemsS4` (Proposition 2.2 and the sentence after it: all systems for `S_4` and `k = 1`).

The modules `Text*` hold claims in the text that have no number: the abstract and Section 1 (`TextIntro`, `TextSmallest`, `TextSFour`, `TextPassages`, `TextWhichParking`), Section 3 (`TextSection3`, `TextGradients`, `TextRealGroups`, `TextApply`), Sections 4 and 5 (`TextSection45`, `TextPassages`, `TextGradients`),
Section 6 (`TextDeckClass`, `TextSection6`, `TextPassages`), Section 7 (`TextAngles`, `TextSection`), Sections 8 and 9 (`TextSystems`), Section 10 (`TextOrders`), Section 11 (`TextRotations`, `TextRotationMaps`, `TextOrbitMap`, `TextNotFaithful`, `TextFlats`), Section 13 (`TextDihedral`, `TextDihedralCoxeter`, `TextRotationMaps`, `TextPsi`, `TextA2`, `TextOnlyMap`, `TextChangeInvariants`,
`TextCaseA`, `TextDegrees`, `TextReducible`), Section 14 (`TextWeakForm`), Appendix A (`TextOrders`) and Appendix B (`TextFacts`, `TextFactThree`, `TextFlats`, `TextDiagram`, `TextBlackWhite`, `TextCone`, `TextEndNode`, `TextRecord`, `TextHarmonic`).

Six modules are new in the release `strong-parking-v1.2`: `SecondDegree` (Lemma B.2 in one theorem), `TextConstantFactor` (the text after Theorem 1.1 on a constant factor of the system), `TextOrderTen` (the two reasons in the example after Theorem 1.4),
`TextLinePoint` (the end of Section 2: a fixed point on a line), `TextLineValues` (the column λ of the table in Section B.7) and `TextLeadingOne` (the leading coefficients of `f_2` and `f_3` in Section B.7).

Two modules prove facts that earlier releases took from the literature: `RankTwoGroups` (the degrees and (D) for the 12 exceptional groups of the list after Proposition 12.6, for explicit generators) and
`FrobeniusStructure` (the Frobenius structure on the orbit space of a real group, with the sentences of Sections 1 and 5.3 on it; the steps are in `Library/FlatStructure/`).

Sixteen modules belong to Corollary 12.10. They prove the degrees and (D) for four groups that are given by explicit matrices, so that the four cases hold for these groups without a premise. `G29Corollary` and `GramCorollary` have the four cases;
`G29Matrix` and `GramDuality` have the matrices, the degrees and (D). Steps for every rank: `GramGroup` (a finite irreducible reflection group from a positive definite matrix), `RegularFromField` (an eigenvector on no mirror), `MirrorCount` (the degrees from a bound on the number of the reflections),
`MirrorOrbits` and `MirrorBound` (a bound on the number of the mirrors), `FormValues` (the number of the values of a form over the field with three elements), `GramCriterion` and `EisensteinRing` (the criterion over the ring that a third root of unity generates) and `GaussMirrors` (the criterion over the Gaussian integers).
The checks on the matrices of size 4, 5 and 6: `GramCheck`, `GramDegree` and `GramGroups`. That the four groups have the numbers 29, 32, 33 and 34 in the list of Shephard and Todd is not a Lean statement.

Four modules are new in the release `strong-parking-v1.13`: `DunklSystemExists` (the map `ϑ` before Lemma 9.6 exists), `CherednikZeros` (0 is the only zero of `T_ϑ`), `CherednikSystem` (the image of `ϑ` generates an ideal of finite codimension; Lemma 9.6, Corollary 9.7 and
Proposition 9.8 without a cited theorem) and `NamedGroups` (Corollary 12.10 for the four groups with their names, and Remark 12.8). `StrongParking/StatementCheck.lean` has one theorem for each of these printed statements.

The folder `StrongParking/RankThree/` is new in the release `strong-parking-v1.14`: for `k = 1` each irreducible reflection group of rank three with (D) has a system that is not reduced. The proof uses no list of groups, and with it Remark 12.8 has no cited theorem as a hypothesis.
-/
