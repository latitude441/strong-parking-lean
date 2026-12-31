/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Statements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Remark 12.4 of "The Strong Parking Conjecture for reflection groups".

type_A2. This is the exact range of the strong form (Theorem 12.1) for a real reflection group of rank n = 2 with h = 3. The range is: n = 1, or n = 2 and k = 1, or n = 2, k = 2 and h odd. For h = 3 this is k <= 2.

type_A3. Let W be the symmetric group on four letters in its reflection representation, of rank 3 with h = 4, and let T be the system of Example 2.1, of degree 5. The set Park_c(1) has 5^3 = 125 elements: by the main theorem it is in bijection with V^T' for a reduced system T'. The fixed points of T are finite in number, and the sum of their multiplicities is 5^3 = 125 (Tex_few). Each multiplicity is at least 1. The point (s, s, s) with 3 s^4 = 1 is a fixed point of multiplicity 4 by Example 2.1. So T has less than 125 fixed points. So V^T and Park_c(1) have different numbers of elements, and there is no bijection between them. So the strong form is false for this group and k = 1.

=== STATEMENTS
* type_A2 : Let W be a real reflection group on R^2, c a Coxeter element of W of order 3, and k = m + 1. The following are equivalent: (a) for every system T of degree 3k + 1 there is a bijection between V^T and Park_c(k) that commutes with W and the cyclic group; (b) k <= 2.
  Reader verdict: SAME (compared with this clause of the remark only).
* type_A3 : Let W be the symmetric group on four letters in its reflection representation and c a Coxeter element. Then c has the order 4, the map T of Example 2.1 is a system of degree 5 = 1 * 4 + 1, Park_c(1) has 125 elements, V^T has less than 125 elements, there is no bijection from V^T to Park_c(1), and it is false that for every system of degree 5 the bijection of the strong form exists.
  Reader verdict: SAME (compared with this clause of the remark only).

Differences from the printed text. (1) The type A_2 is stated as a real reflection group of rank 2 whose Coxeter elements have the order 3. (2) What the cited papers assert (the entry "Strong" in Table 1 of Rhoades 2017, footnote 9 of Armstrong, Reiner and Rhoades 2015) is a fact about the literature and is not stated. The theorems give the mathematical part: the exact range for A_2 and the failure for A_3 with k = 1. (3) type_A3 is stronger than the printed sentence: there is no bijection at all, also without the group actions.
-/

namespace StrongParking.Remark123

open MvPolynomial Module Matrix
open ComplexParking
open PaperP
open PLF1 (Tex)
open PARKSTRONG (W4)

/-- **Remark 12.4, first sentence.** Let `W` be a real reflection group of rank `2` with `h = 3` (the type `A_2`). Every system of degree `3 k + 1` has a bijection with
`Park_c(k)` that commutes with `W` and with the cyclic group if and only if `k ≤ 2`. Here `k = m + 1`. -/
theorem type_A2 {W : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))} {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c)
    (h3 : orderOf c = 3) (m : ℕ) : (∀ T, IsSys W ((m + 1) * 3 + 1) T → IsoR c m T) ↔ m + 1 ≤ 2 := by
  have h := (strong_range hW hc m).2
  rw [h3] at h
  rw [h]
  constructor
  · rintro (h1 | ⟨-, h1⟩ | ⟨-, h1, -⟩) <;> omega
  · intro h1
    rcases Nat.lt_or_ge m 1 with h2 | h2
    · exact Or.inr (Or.inl ⟨rfl, by omega⟩)
    · exact Or.inr (Or.inr ⟨rfl, by omega, by decide⟩)

/-- The example is a system. -/
theorem Tex_isSys : IsSys W4 5 Tex :=
  ⟨⟨PLF1.Tex_hom, fun w x i => congrFun (PLF1.eqvT w x) i⟩, PLF1.Tex_zero⟩

/-- The system of Example 2.1 has less than `125` fixed points. -/
theorem Tex_few : (VT Tex).Finite ∧ (VT Tex).ncard < 125 := by
  classical
  have hz := Tex_isSys.2
  have hhom := Tex_isSys.1.1
  have hfin := PARKDEGEN.VT_finite (by norm_num) hhom hz
  refine ⟨hfin, lt_of_le_of_ne ?_ fun h => ?_⟩
  · have h1 := PARKDEGEN.sum_mult (by norm_num) hhom hz
    have := (PARKDEGEN.quot_finrank (by norm_num) hhom hz).1
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at h1
    rw [Set.ncard_eq_toFinset_card _ hfin, Finset.card_eq_sum_ones]
    calc _ ≤ ∑ v ∈ hfin.toFinset, PARKDEGEN.mult Tex v := Finset.sum_le_sum fun v hv => PARKDEGEN.mult_pos (hfin.mem_toFinset.1 hv)
      _ = 125 := by rw [h1]; norm_num
  · obtain ⟨s0, hs⟩ := IsAlgClosed.exists_pow_nat_eq (1 / 3 : ℂ) (n := 4) (by norm_num)
    have hs' : 3 * s0 ^ 4 = 1 := by rw [hs]; norm_num
    have h1 := PARKSTRONGBIJ.simple_of_count (by norm_num) hhom hz (by rw [h]; norm_num) ![s0, s0, s0] ?_
    · rw [mult_four hs'] at h1; exact absurd h1 (by norm_num)
    · refine PARKSTRONG.all3 ?_ ?_ ?_
      · rw [(PLF1.evT _).1]; simp; linear_combination s0 * hs'
      · rw [(PLF1.evT _).2.1]; simp; linear_combination s0 * hs'
      · rw [(PLF1.evT _).2.2]; simp; linear_combination s0 * hs'

/-- **Remark 12.4, second sentence.** `W4` is the symmetric group on four letters in its reflection representation (the type `A_3`), and `k = 1`. The system `Tex` of
Example 2.1 has no bijection with `Park_c(1)` at all, so the strong form is false for this group and `k = 1`. -/
theorem type_A3 {c : W4} (hc : NCCount.IsCoxeterElt W4 c) :
    orderOf c = 4 ∧ IsSys W4 (1 * orderOf c + 1) Tex ∧ (C86.RPark W4 c 1).ncard = 125 ∧ (VT Tex).ncard < 125 ∧
    (¬ ∃ Φ : (Fin 3 → ℂ) → Set W4 × (Fin 2 → W4), Set.BijOn Φ (VT Tex) (C86.RPark W4 c 1)) ∧ ¬ ∀ T, IsSys W4 (1 * orderOf c + 1) T → IsoR c 0 T := by
  have h4 := PARKSTRONG.ord_cox hc
  have hP : (C86.RPark W4 c 1).ncard = 125 := by
    obtain ⟨θ0, a, z, f, e, -, s, Φ, h1, -⟩ := C86.unit_RHOINT _ W4 c 0 PARKSTRONG.finIrr hc
    rw [← h1.image_eq, h1.injOn.ncard_image, (PARKRANGE.conclusion_of_simple PARKSTRONG.finIrr hc ⟨a, z, f, e⟩ s).1, h4]
    norm_num
  have hno : ¬ ∃ Φ : (Fin 3 → ℂ) → Set W4 × (Fin 2 → W4), Set.BijOn Φ (VT Tex) (C86.RPark W4 c 1) := by
    rintro ⟨Φ, h⟩
    have h1 := Tex_few.2
    rw [← h.injOn.ncard_image, h.image_eq, hP] at h1
    exact lt_irrefl _ h1
  have hs : IsSys W4 (1 * orderOf c + 1) Tex := by rw [h4]; exact Tex_isSys
  exact ⟨h4, hs, hP, Tex_few.2, hno, fun h => hno ⟨(h _ hs).choose, (h _ hs).choose_spec.1⟩⟩

end StrongParking.Remark123
