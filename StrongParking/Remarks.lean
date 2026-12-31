/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import StrongParking.Remarks.AllSystemsRoots
import StrongParking.Remarks.AllSystemsS4
import StrongParking.Remarks.BundleSplitting
import StrongParking.Remarks.CherednikNotMultiple
import StrongParking.Remarks.ConstructedMaps
import StrongParking.Remarks.CountsForAllRoots
import StrongParking.Remarks.DeckGroup
import StrongParking.Remarks.EisensteinRing
import StrongParking.Remarks.EndNodeHyperplane
import StrongParking.Remarks.EndNodeLines
import StrongParking.Remarks.FibresAsInducedSets
import StrongParking.Remarks.FieldBracketsAndSpectra
import StrongParking.Remarks.FilteredDeformations
import StrongParking.Remarks.FilteredDeformationsNumber
import StrongParking.Remarks.FixedPointQuotient
import StrongParking.Remarks.FormValues
import StrongParking.Remarks.FourRanks
import StrongParking.Remarks.G29Corollary
import StrongParking.Remarks.G29Matrix
import StrongParking.Remarks.GaussMirrors
import StrongParking.Remarks.GeneratedByNReflections
import StrongParking.Remarks.FrobeniusStructure
import StrongParking.Remarks.GradientCriticalPoints
import StrongParking.Remarks.GramCheck
import StrongParking.Remarks.GramCorollary
import StrongParking.Remarks.GramCriterion
import StrongParking.Remarks.GramDegree
import StrongParking.Remarks.GramDuality
import StrongParking.Remarks.GramGroup
import StrongParking.Remarks.GramGroups
import StrongParking.Remarks.HilbertSeriesCounts
import StrongParking.Remarks.HyperplanePointCount
import StrongParking.Remarks.IntervalOrdersAndRoots
import StrongParking.Remarks.IsotropyOfFixedSpaces
import StrongParking.Remarks.LabelsForMultiples
import StrongParking.Remarks.LengthAdditivity
import StrongParking.Remarks.LineCountBound
import StrongParking.Remarks.LoopGradientMilnor
import StrongParking.Remarks.LoopOfSystems
import StrongParking.Remarks.MirrorBound
import StrongParking.Remarks.MirrorCount
import StrongParking.Remarks.MirrorOrbits
import StrongParking.Remarks.MultiplicityBound
import StrongParking.Remarks.NoContinuousChoice
import StrongParking.Remarks.NonReducedComponent
import StrongParking.Remarks.NonReducedDimension
import StrongParking.Remarks.OrbitEquationMultiplicity
import StrongParking.Remarks.OrbitMeanExample
import StrongParking.Remarks.OrbitMultiplicityExample
import StrongParking.Remarks.ParkInducedModules
import StrongParking.Remarks.PointsOnLines
import StrongParking.Remarks.RankTwoFixedPoints
import StrongParking.Remarks.RankTwoGroups
import StrongParking.Remarks.RankTwoList
import StrongParking.Remarks.ReducedSystemsCovering
import StrongParking.Remarks.RegularFromField
import StrongParking.Remarks.S10_4
import StrongParking.Remarks.S11_5
import StrongParking.Remarks.S11_5b
import StrongParking.Remarks.S11_6
import StrongParking.Remarks.S11_6b
import StrongParking.Remarks.S12_3
import StrongParking.Remarks.S12_7
import StrongParking.Remarks.S12_7_Converse
import StrongParking.Remarks.S12_7_Determinants
import StrongParking.Remarks.S12_7_Table
import StrongParking.Remarks.S12_7b
import StrongParking.Remarks.S8_5
import StrongParking.Remarks.S9_3
import StrongParking.Remarks.SecondDegree
import StrongParking.Remarks.SecondSystemLocalRing
import StrongParking.Remarks.SecondSystemS4
import StrongParking.Remarks.SolomonFormula
import StrongParking.Remarks.TextA2
import StrongParking.Remarks.TextAngles
import StrongParking.Remarks.TextApply
import StrongParking.Remarks.TextBlackWhite
import StrongParking.Remarks.TextCaseA
import StrongParking.Remarks.TextChangeInvariants
import StrongParking.Remarks.TextCone
import StrongParking.Remarks.TextConstantFactor
import StrongParking.Remarks.TextDeckClass
import StrongParking.Remarks.TextDegrees
import StrongParking.Remarks.TextDiagram
import StrongParking.Remarks.TextDihedral
import StrongParking.Remarks.TextDihedralCoxeter
import StrongParking.Remarks.TextEndNode
import StrongParking.Remarks.TextFactThree
import StrongParking.Remarks.TextFacts
import StrongParking.Remarks.TextFlats
import StrongParking.Remarks.TextGradients
import StrongParking.Remarks.TextHarmonic
import StrongParking.Remarks.TextIntro
import StrongParking.Remarks.TextLeadingOne
import StrongParking.Remarks.TextLinePoint
import StrongParking.Remarks.TextLineValues
import StrongParking.Remarks.TextNotFaithful
import StrongParking.Remarks.TextOnlyMap
import StrongParking.Remarks.TextOrbitMap
import StrongParking.Remarks.TextOrderTen
import StrongParking.Remarks.TextOrders
import StrongParking.Remarks.TextPassages
import StrongParking.Remarks.TextPsi
import StrongParking.Remarks.TextRealGroups
import StrongParking.Remarks.TextRecord
import StrongParking.Remarks.TextReducible
import StrongParking.Remarks.TextRotationMaps
import StrongParking.Remarks.TextRotations
import StrongParking.Remarks.TextSFour
import StrongParking.Remarks.TextSection
import StrongParking.Remarks.TextSection3
import StrongParking.Remarks.TextSection45
import StrongParking.Remarks.TextSection6
import StrongParking.Remarks.TextSmallest
import StrongParking.Remarks.TextSystems
import StrongParking.Remarks.TextWeakForm
import StrongParking.Remarks.TextWhichParking
import StrongParking.Remarks.ThetaNotGradient
import StrongParking.Remarks.ZeroCountExample

/-!
# The remarks of the paper and the claims in the text

This file imports the modules of `Remarks/`: Remarks 8.5, 9.5, 10.4, 11.6, 11.8, 12.4 and 12.8, the paragraph after Theorem 1.4 (`AllSystemsRoots`) and the list of the groups of rank two after Proposition 12.6
(`RankTwoList`). The numbers in the names of the files and of the theorems can differ from the printed numbers; `CLAIMS.tsv` has the printed ones. Each module has its hand proof and its fidelity statement in the first comment. `S11_5b` and `S11_6b` add steps to `S11_5` and `S11_6`. For Remark 12.8 the main theorems are `remark_12_7_table` (`S12_7_Table`),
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
-/
