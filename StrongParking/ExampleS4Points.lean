/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.ExampleS4

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Example 2.1: the parking functions over the 16 points

* `example_points` : each of the 16 points is the image of four parking functions, and the group `S3` is the group of the permutations of the coordinates.

The other printed sentences on the four parking functions over v = (s, s, s) are theorems of the file `Statements.lean`: `example_four` (there are four), `stab_S3` (the stabilizer in W × C_4),
`example_marks` (the fixed points of subgroups of order 2, 3 and 6) and `example_triple` (one fixed parking function, and three that the group permutes transitively).

=== NOTATION
The numbers of statements are the numbers of the paper "The Strong Parking Conjecture for reflection groups". W = `W4`, T = `Tex`, V^T = `VT Tex` and Park_c(1) = `LPark .. 1` are as in `ExampleS4.lean`. `S3` is the subgroup of W
that the reflections s_1 and s_2 generate; they exchange x, y and y, z. `IsDeformMap` says that Φ is a map of Theorem 8.7: the limit for t -> 0 of the bijections from Park_c(1) to the fixed points of (1 - t) T + t T', T' a reduced system.

=== HAND PROOF (written after Lean, from the Lean proof)
By Theorem 8.7 the number of the parking functions with Φ(a) = x is the multiplicity of the fixed point x of T. For the 16 points with x y z ≠ 0 it is 4 by Example 2.1 (`mults` in `ExampleS4.lean`: the points are one orbit of W × C_4, and
16 m = 125 - 61). An element w of W acts as x -> (ε_i x_σ(i)). By the stabilizer statement w is in S3 if and only if it fixes v = (s, s, s), 3s^4 = 1. As s ≠ 0, this is true if and only if all ε_i are 1, that is, w permutes the coordinates.

=== FIDELITY
The printed sentences:
In Theorem~\ref{strong:thm:every} each of them is the image of four parking functions.
So the stabilizer of $v$ is the group $S_3$ of the permutations.

The Lean statement in words:
* example_points : w in W is in S3 if and only if there is a permutation σ with (w x)_i = x_σ(i) for all x and i. For each Coxeter element c of W there are a reduced system T' of degree 5 and a map Φ of Theorem 8.7 from T to T'; and for each such T' and Φ and each fixed
  point x of T with no coordinate 0 exactly four parking functions a in Park_c(1) have Φ(a) = x.

Differences between the Lean statement and the printed text:
- "the 16 points" are the fixed points with no coordinate 0; that there are 16 is in `example_rank_three`.
No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.

=== STATEMENTS
* example_points : the image of the parking functions for each of the 16 points, and S_3 as the group of the permutations.
  Reader verdict: SAME as the printed sentences
The reader compared four theorems of `Statements.lean` with the printed sentences at the same time: `example_four`, `stab_S3` and `example_triple` are the SAME. `example_marks` alone is WEAKER: it has no
count for the subgroup of order 1, and it has one subgroup of order 2, <s_1>. The count 4 for the order 1 is `example_four`. For each other transposition the number 2 follows by hand from `example_triple`:
S_3 fixes one of the four and is transitive on the other three, so each transposition fixes one of these three.
-/

open MvPolynomial Module Matrix

namespace StrongParking.ExampleS4

open PARKDEGEN ComplexParking PARKSTRONG PLF1

/-- **Example 2.1**, the sentence "each of them is the image of four parking functions" for all 16 points, and the group `S3` as the group of the permutations of the coordinates. -/
theorem example_points :
    (∀ w : W4, w ∈ S3 ↔ ∃ σ : Equiv.Perm (Fin 3), ∀ x i, (C86.cM W4 w *ᵥ x) i = x (σ i)) ∧
    ∀ c : W4, NCCount.IsCoxeterElt W4 c →
      (∃ T' Φ, IsGoodMap (P6R95.cx W4) 5 T' ∧ IsDeformMap (HXP6R95Aux.e W4 c) 0 (om 1 4) Tex T' Φ) ∧
      ∀ T' Φ, IsGoodMap (P6R95.cx W4) 5 T' → IsDeformMap (HXP6R95Aux.e W4 c) 0 (om 1 4) Tex T' Φ →
        ∀ x ∈ VT Tex, (∀ i, x i ≠ 0) → {a | a ∈ LPark (HXP6R95Aux.e W4 c) 1 ∧ Φ a = x}.ncard = 4 := by
  obtain ⟨s0, hs⟩ : ∃ s0 : ℂ, 3 * s0 ^ 4 = 1 := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (1 / 3 : ℂ) (show 0 < 4 by norm_num)
    exact ⟨z, by rw [hz]; norm_num⟩
  have s00 : s0 ≠ 0 := by rintro rfl; norm_num at hs
  have cst : ∀ i : Fin 3, (![s0, s0, s0] : Fin 3 → ℂ) i = s0 := all3 rfl rfl rfl
  have st : ∀ w : W4, C86.cM W4 w *ᵥ ![s0, s0, s0] = ![s0, s0, s0] ↔ w ∈ S3 := fun w => by
    have h := stab_S3 hs w 0
    rwa [pmat_mulVec, mat_eq, pow_zero, one_smul, and_iff_right (dvd_zero 4)] at h
  refine ⟨fun w => ?_, fun c hc => ⟨(example_marks hc hs).1, fun T' Φ hT' hΦ x hx h0 => ?_⟩⟩
  · rw [← st]
    constructor
    · intro h
      obtain ⟨σ, ε, -, -, h3⟩ := shape w
      refine ⟨σ, fun x i => ?_⟩
      have h4 := congrFun h i
      rw [h3, cst, cst] at h4
      rw [h3, mul_right_cancel₀ s00 (h4.trans (one_mul s0).symm), one_mul]
    · rintro ⟨σ, h⟩
      funext i; rw [h, cst, cst]
  · obtain ⟨h1, h2, h3, h4, h5⟩ := real_setup finIrr hc 0
    rw [ord_cox hc] at h2 h3 h4 h5
    obtain ⟨-, -, -, -, p5⟩ := deform_props h1 h2 h3 h4 h5 (T := Tex) (T' := T') (Φ := Φ) Tex_sys hT' hΦ
    exact (p5 x hx).trans ((mults hx).2 h0)

end StrongParking.ExampleS4
