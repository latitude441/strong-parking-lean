/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.RankThree.Statement
public import StrongParking.Remarks.S12_7_Converse

/-! # The hypotheses of the rank-three theorem hold for actual groups (a check; no proof uses this file) -/

@[expose] public section

namespace StrongParking.RankThree

open StrongParking.Remark127 NONREAL in
/-- five examples; `Mon 2 2 3` is `G(2,1,3)`, the hyperoctahedral group, which is real (not stated here) -/
theorem rank_three_examples : NotRed (Mon 2 2 3) 7 ∧ NotRed G24 15 ∧ NotRed G25 13 ∧ NotRed G26 19 ∧ NotRed G27 31 :=
  ⟨rank_three_notRed (mon_crg (by omega) (Or.inr rfl)) (Gd13_duality (by omega)), rank_three_notRed G24_crg G24_duality, rank_three_notRed G25_crg G25_duality,
    rank_three_notRed G26_crg G26_duality, rank_three_notRed G27_crg G27_duality⟩

end StrongParking.RankThree
