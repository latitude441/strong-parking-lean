/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.TextSystems

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Paper: "The Strong Parking Conjecture for reflection groups".

=== PRINTED TEXT
* text before Lemma 7.2 (alpha_real, angles_real) :
For real $W$ the next lemma needs no bundle. The eigenvalues of a real matrix of finite order are $1$, $-1$ and pairs $\{\lambda, \overline\lambda\}$. So $\alpha(w) = \frac12\operatorname{rk}(1-w)$ for such a matrix $w$, and both sides of the equation are $n/2$.

=== HAND PROOF
alpha_real. A matrix of finite order is diagonalizable with the eigenvalues e^(2 pi i t_k), 0 <= t_k < 1, and alpha is the sum of the t_k. The characteristic polynomial is real, so the multiset of the eigenvalues is stable under the complex conjugation. So 2 alpha is the sum over k of tau(e_k) + tau(conj e_k), which is 0 for e_k = 1 and 1 otherwise. The number of the k with e_k != 1 is rk(1 - w).
angles_real. Sum over z: alpha = (1/2) sum of the ranks = n/2. If 1 is not an eigenvalue of the matrix at infinity, the rank of 1 minus this matrix is n, so its alpha is n/2.

=== STATEMENTS
* alpha_real: for every real n x n matrix A with A^N = 1 for some N > 0, alpha(A) = rk(1 - A)/2, where alpha and the rank are taken over C.
* angles_real: for a finite family of real matrices of finite order with the sum n of the ranks of 1 - A_z, and a real matrix of finite order without the eigenvalue 1, both sides of Lemma 7.2 are n/2. The matrices need not come from a homomorphism.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed sentence.
* alpha_real : SAME.
* angles_real : STRONGER: no relation between the matrices is assumed.
-/

set_option autoImplicit false
set_option linter.all false

namespace StrongParking.TextClaims

open Matrix Module
open ComplexParking ComplexParking.Printed
open NCL NCL.CRG NCL.CRG.Rp

variable {n : ℕ}

theorem tau_conj {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    tau (Complex.exp (2 * Real.pi * Complex.I * t)) + tau (star (Complex.exp (2 * Real.pi * Complex.I * t))) = if t = 0 then 0 else 1 := by
  have e : star (Complex.exp (2 * Real.pi * Complex.I * t)) = Complex.exp (2 * Real.pi * Complex.I * ((-t : ℝ) : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1
    rw [map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, show (starRingEnd ℂ) 2 = 2 from Complex.conj_ofNat 2]; push_cast; ring
  rw [e, tau_exp, tau_exp, Int.fract_eq_self.mpr ⟨h0, h1⟩]
  split_ifs with h
  · subst h; simp
  · have : Int.fract t ≠ 0 := by rw [Int.fract_eq_self.mpr ⟨h0, h1⟩]; exact h
    rw [Int.fract_neg this, Int.fract_eq_self.mpr ⟨h0, h1⟩]; ring

/-- **Before Lemma 7.2**: `α(w) = rk(1 - w)/2` for a real matrix `w` of finite order. -/
theorem alpha_real (A : Matrix (Fin n) (Fin n) ℝ) {N : ℕ} (hN : 0 < N) (hA : A ^ N = 1) :
    alph (A.map Complex.ofReal) = (1 - A.map Complex.ofReal).rank / 2 := by
  classical
  set B : Matrix (Fin n) (Fin n) ℂ := A.map Complex.ofReal with hB
  have hBN : B ^ N = 1 := by
    have := congrArg (Complex.ofRealHom.mapMatrix) hA
    rw [map_pow, map_one] at this; exact this
  let g : GL (Fin n) ℂ := Units.ofPowEqOne B N hBN hN.ne'
  have hg : (g : Matrix (Fin n) (Fin n) ℂ) = B := rfl
  have hfin : Finite (Subgroup.zpowers g) := (isOfFinOrder_iff_pow_eq_one.mpr ⟨N, hN, Units.ext (by rw [Units.val_pow_eq_pow_val, hg, hBN]; rfl)⟩).finite_zpowers
  have := Fintype.ofFinite (Subgroup.zpowers g)
  obtain ⟨C, t, hC, ht, h, -⟩ := (rpG (Subgroup.zpowers g)).spec ⟨g, Subgroup.mem_zpowers g⟩
  change B * C = C * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * t k)) at h
  have hu : IsUnit C := (Matrix.isUnit_iff_isUnit_det C).mpr hC
  -- the rank
  have hr : (1 - B).rank = (Finset.univ.filter fun k => t k ≠ 0).card := by
    have h1 : (1 - B) * C = C * diagonal (fun k => 1 - Complex.exp (2 * Real.pi * Complex.I * t k)) := by
      rw [sub_mul, h, one_mul]
      ext i j; simp [Matrix.mul_diagonal, mul_sub]
    rw [← Matrix.rank_mul_eq_left_of_isUnit_det C (1 - B) hC, h1, Matrix.rank_mul_eq_right_of_isUnit_det C _ hC, Matrix.rank_diagonal, Fintype.card_subtype]
    congr 1
    refine Finset.filter_congr fun k _ => not_congr ?_
    constructor
    · intro h0
      have h2 := congrArg tau (sub_eq_zero.mp h0)
      rw [tau_exp, Int.fract_eq_self.mpr (ht k), show (1 : ℂ) = Complex.exp (2 * Real.pi * Complex.I * ((0 : ℝ) : ℂ)) by simp, tau_exp, Int.fract_zero] at h2
      exact h2.symm
    · intro h0; rw [h0]; simp
  -- the characteristic polynomial and its roots
  have h2 : B.charpoly = ∏ k, (Polynomial.X - Polynomial.C (Complex.exp (2 * Real.pi * Complex.I * t k))) := by
    have h3 : B = C * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * t k)) * C⁻¹ := by rw [← h, Matrix.mul_assoc, mul_nonsing_inv _ hC, Matrix.mul_one]
    rw [h3]
    have := Matrix.charpoly_units_conj hu.unit (diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * t k)))
    rw [IsUnit.unit_spec] at this
    exact this.trans (Matrix.charpoly_diagonal _)
  have hroots : B.charpoly.roots = Finset.univ.val.map fun k => Complex.exp (2 * Real.pi * Complex.I * t k) := by
    rw [h2]; exact Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map fun k => Complex.exp (2 * Real.pi * Complex.I * t k)) |>.symm ▸ by
      rw [Multiset.map_map]; rfl
  have hreal : B.charpoly.roots.map star = B.charpoly.roots := by
    have h4 : B.charpoly.map (starRingEnd ℂ) = B.charpoly := by
      rw [hB, show A.map Complex.ofReal = A.map Complex.ofRealHom from rfl, Matrix.charpoly_map, Polynomial.map_map]
      congr 1; ext x; simp
    have h5 := (IsAlgClosed.splits B.charpoly).roots_map (starRingEnd ℂ)
    rw [h4] at h5; exact h5.symm
  have e1 : alph B = ∑ k, tau (Complex.exp (2 * Real.pi * Complex.I * t k)) := by rw [alph, hroots, Multiset.map_map]; rfl
  have e2 : alph B = ∑ k, tau (star (Complex.exp (2 * Real.pi * Complex.I * t k))) := by rw [alph, ← hreal, hroots, Multiset.map_map, Multiset.map_map]; rfl
  have e3 : alph B + alph B = ((Finset.univ.filter fun k => t k ≠ 0).card : ℝ) := by
    nth_rw 1 [e1]; rw [e2, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ => tau_conj (ht k).1 (ht k).2, Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun k _ => by by_cases h : t k = 0 <;> simp [h]
  rw [hr]; linarith

/-- **Before Lemma 7.2**: for real matrices of finite order both sides of Lemma 7.2 are `n/2`. -/
theorem angles_real {ι : Type*} (Z : Finset ι) (A : ι → Matrix (Fin n) (Fin n) ℝ) (Ai : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ z ∈ Z, ∃ N, 0 < N ∧ A z ^ N = 1) (hAi : ∃ N, 0 < N ∧ Ai ^ N = 1)
    (h1 : ∀ v : Fin n → ℂ, Ai.map Complex.ofReal *ᵥ v = v → v = 0) (hsum : ∑ z ∈ Z, (1 - (A z).map Complex.ofReal).rank = n) :
    ∑ z ∈ Z, alph ((A z).map Complex.ofReal) = n / 2 ∧ alph (Ai.map Complex.ofReal) = n / 2 := by
  constructor
  · rw [Finset.sum_congr rfl fun z hz => (by obtain ⟨N, hN, h⟩ := hA z hz; exact alpha_real (A z) hN h), ← Finset.sum_div, ← Nat.cast_sum, hsum]
  · obtain ⟨N, hN, h⟩ := hAi
    rw [alpha_real Ai hN h]
    have : IsUnit (1 - Ai.map Complex.ofReal) := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      intro h0
      obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      rw [sub_mulVec, one_mulVec, sub_eq_zero] at hv0
      exact hv (h1 v hv0.symm)
    rw [Matrix.rank_of_isUnit _ this, Fintype.card_fin]

end StrongParking.TextClaims
