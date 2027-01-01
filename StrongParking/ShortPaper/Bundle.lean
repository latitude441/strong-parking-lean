/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Statements
public import StrongParking.Remarks.TextAngles
public import StrongParking.ShortPaper.RealGroups

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Lemma 7.1 of the short parking paper, with the printed exponents
-/

open MvPolynomial Module Matrix Topology Filter
open scoped ComplexOrder OnePoint
open ComplexParking Printed
open HXP6R95Aux (e e_surj e_inj)
open P6R95 (cx)
open NCCount (IsFinIrrRefl IsCoxeterElt refLen)
open NCL NCL.CRG NCL.CRG.Rp ComplexParking.WellGen
open NCL.CRG.CDat

namespace StrongParking.ShortPaper

variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))}
variable {Z : Finset ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Bs Z} {j : ℂ → Y}

/-- **Lemma 7.1 of the short paper (spine:lem:bundle)**, with (7.1): the numbers `α(w)` are half the ranks.
HAND PROOF. Let `y_1, ..., y_n` be the columns of `Cc`, with `c⁻¹ y_i = e^(2πi τ_i) y_i`. The number `β_i` is `τ_i` or `τ_i - 1`, so `e^(2πi β_i) = e^(2πi τ_i)`.
`c⁻¹` has no fixed vector: the length of `c` is `n` (`intro_main`) and is the rank of `1 - c` (`len_eq`), so `1 - c` is injective. So the general lemma for each choice of exponents (`lemma_bundle`) applies. The formula for
`α(w)`: `w` is a real matrix of finite order, so its eigenvalues other than `1` and `-1` are in conjugate pairs (`alpha_real`).
FIDELITY. `Π_Z` is the group `deck p` of the deck transformations of a universal covering `p` of `ℂ \ Z`, `δi` is `δ_∞`, `dz z` is `δ_z`, `IsSec ρ j Cc β` is the printed sheaf (bounded near the points of `Z`, growth `O(R^(β_i))` of the coordinate `i` at infinity), `IsVB` says holomorphic vector bundle of rank `n`,
`IsDeg _ N` says degree `N`. The printed `τ_n = 1/h` is not used and not assumed; it is a case. `last` is the printed index `n`. The group is written as a group of complex matrices. -/
theorem bundle_real {c : W} (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) (H : IsUCov Z p) (hj : IsEnd p j) {δi : deck p} (hδi : IsDinf p j δi)
    {dz : ℂ → deck p} (hdz : ∀ z ∈ Z, IsLoop p z (dz z)) (ρ : deck p →* cx W) (hρ : ρ δi = (e W c)⁻¹)
    {Cc : Matrix (Fin n) (Fin n) ℂ} (hCc : IsUnit Cc.det) {τ : Fin n → ℝ} (hτ : mat (e W c)⁻¹ * Cc = Cc * diagonal fun k => Complex.exp (2 * Real.pi * Complex.I * τ k)) (last : Fin n) :
    let β : Fin n → ℝ := fun k => if k = last then τ k else τ k - 1
    IsVB p (IsSec ρ j Cc β) ∧
    (∃ N : ℤ, IsDeg p (IsSec ρ j Cc β) N ∧ (N : ℝ) = ∑ k, β k - ∑ z ∈ Z, alph (mat (ρ (dz z)))) ∧
    ∀ w : W, alph (mat (e W w)) = (1 - mat (e W w)).rank / 2 := by
  intro β
  have := hW.fin
  have : Finite (cx W) := Finite.of_surjective _ (e_surj (W := W))
  have hβ : mat (ρ δi) * Cc = Cc * diagonal fun k => Complex.exp (2 * Real.pi * Complex.I * β k) := by
    rw [hρ, hτ]
    congr 2
    funext k
    by_cases h : k = last
    · simp only [β, if_pos h]
    · simp only [β, if_neg h]
      rw [show (2 * Real.pi * Complex.I * ((τ k - 1 : ℝ) : ℂ)) = 2 * Real.pi * Complex.I * τ k - 2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  have hno : ∀ x : Fin n → ℂ, mat (ρ δi) *ᵥ x = x → x = 0 := by
    intro x hx
    have h1 : mat (e W c) *ᵥ x = x := by
      nth_rewrite 1 [← hx]
      rw [hρ, mulVec_mulVec]
      have : mat (e W c) * mat (e W c)⁻¹ = 1 := by
        show ((e W c : cx W) : GL (Fin n) ℂ).1 * (((e W c)⁻¹ : cx W) : GL (Fin n) ℂ).1 = 1
        rw [← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel]; rfl
      rw [this, one_mulVec]
    have h2 : (1 - mat (e W c)).rank = n := by
      rw [← HXP6R95Aux.len_eq hW hc]; exact (StrongParking.intro_main hW hc 0).1
    have h3 := LinearMap.finrank_range_add_finrank_ker (1 - mat (e W c)).mulVecLin
    rw [finrank_fintype_fun_eq_card, Fintype.card_fin] at h3
    have h4 : finrank ℂ (LinearMap.range (1 - mat (e W c)).mulVecLin) = n := h2
    have h5 : LinearMap.ker (1 - mat (e W c)).mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    have h6 : x ∈ LinearMap.ker (1 - mat (e W c)).mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, h1, sub_self]
    rw [h5] at h6; exact (Submodule.mem_bot ℂ).1 h6
  obtain ⟨a, b, -⟩ := StrongParking.lemma_bundle H hj hδi hdz ρ hno hCc hβ
  refine ⟨a, b, fun w => ?_⟩
  have h1 : ∀ k : ℕ, NCL.cmat (w ^ k : W).1 = NCL.cmat w.1 ^ k := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero]; exact NCL.cmat_one
    | succ k ih => rw [pow_succ, pow_succ, NCL.cmat_mul, ih]
  have h2 : (NCL.mat w.1) ^ orderOf w = 1 := by
    have h3 : (algebraMap ℝ ℂ).mapMatrix (NCL.mat w.1 ^ orderOf w) = (algebraMap ℝ ℂ).mapMatrix 1 := by
      rw [map_pow, map_one]
      have h4 := h1 (orderOf w)
      rw [pow_orderOf_eq_one, NCL.cmat_one] at h4
      exact h4.symm
    exact Matrix.map_injective (algebraMap ℝ ℂ).injective h3
  exact StrongParking.TextClaims.alpha_real (NCL.mat w.1) (HXP6R95Aux.order_pos hW w) h2

end StrongParking.ShortPaper
