/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Main.Introduction

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# A constant factor in the system

Place: "The Strong Parking Conjecture for reflection groups", Section 1.2, the text after Theorem 1.1.

=== PRINTED TEXT
Up to a constant factor, the bijection in (2) is explicit for one system only, the map $\Theta$ of Section 1.4. There the monodromy gives the parking function of a fixed point. A constant factor in the system only multiplies all fixed points by one number.

=== PROOF IN WORDS
Let N = kh and choose b with b^N = 1/a. As T is homogeneous of degree N + 1, (aT)(bx) = a b^(N+1) T(x) = b T(x). So bx is a fixed point of aT if and only if x is a fixed point of T.
The derivatives of T are homogeneous of degree N, so d(aT)(bx) = a b^N dT(x) = dT(x), and "reduced" is the same for T and aT. Multiplication by b commutes with W and with the multiplication by omega, so a bijection for T gives one for aT.

=== WHAT THE THEOREM SAYS
`constant_factor`: W is a finite irreducible real reflection group, c an element of W with the order h, k = m + 1, T a system of degree kh + 1 and a a number, a not 0. Then aT is a system of this degree; a number b with b^(kh) = 1/a exists; and for each such b
(1) b is not 0 and the set of the fixed points of aT is b times the set of the fixed points of T; (2) aT is reduced if and only if T is reduced;
(3) if Phi is a bijection from the fixed points of T to Park_c(k) that commutes with W and carries omega to g, then x -> Phi(x/b) is such a bijection for aT.

=== WHAT IT DOES NOT SAY
It does not say for which systems an explicit bijection is known; the words "for one system only" are a remark on the paper and not a theorem. It does not compare multiplicities larger than one.

=== READER
A separate AI reader read the Lean statements and their definitions, not the proofs, and compared them with the printed sentences. This is not a check by a person.
Reader verdict, `constant_factor`: FAITHFUL ON A SMALLER SCOPE than the printed text. The last printed sentence is there in full, for real groups. Of the first sentence the theorem has only that a bijection for T gives one for aT; "explicit for one system only" is not stated. Complex groups with (D) are not covered.
-/

namespace StrongParking.TextConstantFactor

open MvPolynomial Module Matrix
open ComplexParking

variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))}

/-- the fixed points of `a T` are the points `b x`, `x` a fixed point of `T`, if `T` is homogeneous of degree `N + 1` and `b ^ N = a⁻¹` -/
theorem fixed_scale {N : ℕ} {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : ∀ i, (T i).IsHomogeneous (N + 1)) {a b : ℂ} (ha : a ≠ 0) (hb0 : b ≠ 0) (hb : b ^ N = a⁻¹)
    (x : Fin n → ℂ) : b • x ∈ VT (a • T) ↔ x ∈ VT T := by
  have h : ∀ i, eval (b • x) ((a • T) i) = b * eval x (T i) := fun i => by
    have h1 : eval (b • x) (T i) = b ^ (N + 1) * eval x (T i) := N3LAST.homog_scale (hT i) b x
    rw [Pi.smul_apply, smul_eval, h1, pow_succ, hb]
    field_simp
  refine forall_congr' fun i => ?_
  rw [h i, Pi.smul_apply, smul_eq_mul]
  exact mul_right_inj' hb0

theorem constant_factor {c : W} (hW : NCCount.IsFinIrrRefl W) (m : ℕ) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : PaperP.IsSys W ((m + 1) * orderOf c + 1) T)
    {a : ℂ} (ha : a ≠ 0) :
    PaperP.IsSys W ((m + 1) * orderOf c + 1) (a • T) ∧
    (∃ b : ℂ, b ^ ((m + 1) * orderOf c) = a⁻¹) ∧
    ∀ b : ℂ, b ^ ((m + 1) * orderOf c) = a⁻¹ →
      b ≠ 0 ∧ VT (a • T) = (fun x => b • x) '' VT T ∧ (PaperP.Reduced (a • T) ↔ PaperP.Reduced T) ∧
      ∀ Φ : (Fin n → ℂ) → Set W × (Fin (m + 2) → W),
        (Set.BijOn Φ (VT T) (C86.RPark W c (m + 1)) ∧ (∀ w : W, ∀ x ∈ VT T, Φ (C86.cM W w *ᵥ x) = PaperP.lact w (Φ x)) ∧
          ∀ x ∈ VT T, Φ (PaperP.omR c m • x) = PaperP.rot c (Φ x)) →
        (Set.BijOn (fun x => Φ (b⁻¹ • x)) (VT (a • T)) (C86.RPark W c (m + 1)) ∧
          (∀ w : W, ∀ x ∈ VT (a • T), Φ (b⁻¹ • (C86.cM W w *ᵥ x)) = PaperP.lact w (Φ (b⁻¹ • x))) ∧
          ∀ x ∈ VT (a • T), Φ (b⁻¹ • (PaperP.omR c m • x)) = PaperP.rot c (Φ (b⁻¹ • x))) := by
  have hN : 0 < (m + 1) * orderOf c := Nat.mul_pos (Nat.succ_pos m) (HXP6R95Aux.order_pos hW c)
  refine ⟨⟨Submodule.smul_mem _ a hT.1, fun x hx => hT.2 x fun i => ?_⟩, IsAlgClosed.exists_pow_nat_eq _ hN, fun b hb => ?_⟩
  · have h1 := hx i
    rw [Pi.smul_apply, smul_eval] at h1
    exact (mul_eq_zero.mp h1).resolve_left ha
  have hb0 : b ≠ 0 := fun h => by rw [h, zero_pow hN.ne'] at hb; exact inv_ne_zero ha hb.symm
  have key := fixed_scale hT.1.1 ha hb0 hb
  have key' : ∀ x, b⁻¹ • x ∈ VT T ↔ x ∈ VT (a • T) := fun x => by rw [← key, smul_inv_smul₀ hb0]
  have hJ : ∀ x (i j : Fin n), eval (b • x) (pderiv j ((a • T) i)) = eval x (pderiv j (T i)) := fun x i j => by
    have h1 : eval (b • x) (pderiv j (T i)) = b ^ ((m + 1) * orderOf c) * eval x (pderiv j (T i)) :=
      N3LAST.homog_scale ((hT.1.1 i).pderiv (i := j)) b x
    rw [Pi.smul_apply, smul_eq_C_mul, pderiv_C_mul, map_mul, eval_C, h1, hb, mul_inv_cancel_left₀ ha]
  refine ⟨hb0, ?_, ⟨fun H x hx u hu => ?_, fun H x hx u hu => ?_⟩, fun Φ ⟨h1, h2, h3⟩ => ⟨⟨fun x hx => h1.mapsTo ((key' x).mpr hx), fun x hx y hy h => ?_, fun p hp => ?_⟩, fun w x hx => ?_, fun x hx => ?_⟩⟩
  · ext x
    exact ⟨fun hx => ⟨b⁻¹ • x, (key' x).mpr hx, smul_inv_smul₀ hb0 x⟩, by rintro ⟨y, hy, rfl⟩; exact (key y).mpr hy⟩
  · refine H (b • x) ((key x).mpr hx) u ?_
    simp only [hJ]; exact hu
  · refine H (b⁻¹ • x) ((key' x).mpr hx) u ?_
    have h4 := hJ (b⁻¹ • x)
    rw [smul_inv_smul₀ hb0] at h4
    simp only [h4] at hu; exact hu
  · have h4 := h1.injOn ((key' x).mpr hx) ((key' y).mpr hy) h
    exact smul_right_injective _ (inv_ne_zero hb0) h4
  · obtain ⟨x, hx, rfl⟩ := h1.surjOn hp
    exact ⟨b • x, (key x).mpr hx, by simp only [inv_smul_smul₀ hb0]⟩
  · rw [← mulVec_smul]; exact h2 w _ ((key' x).mpr hx)
  · rw [smul_comm]; exact h3 _ ((key' x).mpr hx)

end StrongParking.TextConstantFactor
