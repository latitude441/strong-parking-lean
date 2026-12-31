/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.AllSystemsRoots

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The dihedral group of order 10: the two reasons

Place: "The Strong Parking Conjecture for reflection groups", the text after Theorem 1.4.

=== PRINTED TEXT
For the dihedral group of order $10$, $k = 1$ and $u = 2$, every system is reduced, and no system has the bijection in (1). Indeed, $\zeta^{-1}$ is a simple eigenvalue of $c$, so by Theorem 1.3 the element $cg$ fixes $h+1 = 6$ parking functions. But $c$ together with multiplication by $\zeta^2$ fixes only the point $0$, because $\zeta^{-2}$ is not an eigenvalue of $c$.
(The first sentence is `StrongParking.Remarks.dihedral_ten`.)

=== PROOF IN WORDS
c has the order h = 5. It has a regular eigenvector with the eigenvalue zeta^(-1), and c is real, so zeta is an eigenvalue also. The two numbers are different and the plane has the dimension 2, so the characteristic polynomial of c is (X - zeta)(X - zeta^(-1)). Hence zeta^(-1) is a simple eigenvalue.
By Theorem 1.1(3) with w = c and j = 1 the element cg fixes (h+1)^1 = 6 elements of Park_c(1). The number zeta^(-2) is not a root of the polynomial, because zeta has the order 5. A point x with zeta^2 c x = x is an eigenvector of c for zeta^(-2), or 0.

=== WHAT THE THEOREM SAYS
`order_ten`: W is an irreducible real reflection group on the plane with 10 elements, c a Coxeter element, zeta = exp(2 pi i/5). Then h = 5; omega is zeta for k = 1, u = 1 and zeta^2 for u = 2; zeta^(-1) is a root of multiplicity 1 of the characteristic polynomial of c; exactly 6 elements of Park_c(1) are fixed by cg; zeta^(-2) has no eigenvector of c;
zeta^2 c x = x holds only for x = 0, in V and in the set of the fixed points of each system of degree 6.
`order_ten_exists`: such W and c exist.

=== WHAT IT DOES NOT SAY
The conclusion of the example is `StrongParking.Remarks.dihedral_ten` and is not repeated here.

=== READER
A separate AI reader read the Lean statements and their definitions, not the proofs, and compared them with the printed sentences. This is not a check by a person.
Reader verdict, `order_ten`: FAITHFUL. It holds for each such W and each Coxeter element. `order_ten_exists`: FAITHFUL; so `order_ten` is not empty.
-/

namespace StrongParking.TextOrderTen

open MvPolynomial Module Matrix
open ComplexParking

variable {W : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))}

/-- a number with an eigenvector is a root of the characteristic polynomial -/
theorem root_of_eigenvector {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ} {x : Fin n → ℂ} (hx : x ≠ 0) (h : A *ᵥ x = μ • x) : A.charpoly.IsRoot μ := by
  rw [Polynomial.IsRoot, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨x, hx, ?_⟩
  rw [sub_mulVec, h, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, smul_mulVec, one_mulVec, sub_self]

theorem order_ten {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (h10 : Nat.card W = 10) {ζ : ℂ} (hζ : ζ = Complex.exp (2 * Real.pi * Complex.I / 5)) :
    orderOf c = 5 ∧ PaperP.omR c 0 = ζ ∧ Remarks.omU c 0 2 = ζ ^ 2 ∧
    (C86.cM W c).charpoly.rootMultiplicity ζ⁻¹ = 1 ∧
    Set.ncard {a | a ∈ C86.RPark W c 1 ∧ PaperP.lact c (PaperP.rot c a) = a} = 6 ∧
    (∀ x : Fin 2 → ℂ, C86.cM W c *ᵥ x = (ζ ^ 2)⁻¹ • x → x = 0) ∧
    (∀ x : Fin 2 → ℂ, ζ ^ 2 • (C86.cM W c *ᵥ x) = x ↔ x = 0) ∧
    ∀ T, PaperP.IsSys W 6 T → {x | x ∈ VT T ∧ ζ ^ 2 • (C86.cM W c *ᵥ x) = x} = {0} := by
  have h5 := Remarks.order_five hW hc h10
  have hp : IsPrimitiveRoot ζ 5 := by rw [hζ]; exact_mod_cast Complex.isPrimitiveRoot_exp 5 (by norm_num)
  have hz0 : ζ ≠ 0 := hp.ne_zero (by norm_num)
  have hom : PaperP.omR c 0 = ζ := by rw [PaperP.omR, h5, hζ]; norm_num
  have hom2 : Remarks.omU c 0 2 = ζ ^ 2 := by
    rw [Remarks.omU, h5, hζ, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hne : ζ ≠ ζ⁻¹ := fun h => by
    have h1 : ζ ^ 2 = 1 := by rw [pow_two]; nth_rewrite 2 [h]; exact mul_inv_cancel₀ hz0
    have := (hp.pow_eq_one_iff_dvd 2).mp h1; omega
  set P := (C86.cM W c).charpoly with hP
  have hmon : P.Monic := Matrix.charpoly_monic _
  have hdeg : P.natDegree = 2 := by rw [hP, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  -- the two eigenvalues
  have e1 : ∃ x : Fin 2 → ℂ, x ≠ 0 ∧ NCL.cmat c.1 *ᵥ x = ζ⁻¹ • x := by
    obtain ⟨v, hv1, hv2⟩ := HXP6R95Aux.regular hW hc
    rw [HXP6R95Aux.mat_e, h5] at hv2
    refine ⟨v, fun h0 => ?_, by rw [hv2, hζ]; norm_num⟩
    have hG := HXP6R95Aux.crg hW hc
    obtain ⟨r, hr⟩ : ∃ r : P6R95.cx W, IsRefl r := by
      by_contra hno
      push Not at hno
      obtain ⟨w, hw⟩ := hG.nontriv
      have h1 := hG.gen
      rw [show {r : P6R95.cx W | IsRefl r} = ∅ from Set.eq_empty_iff_forall_notMem.mpr hno, Subgroup.closure_empty] at h1
      exact hw (Subgroup.mem_bot.mp (h1 ▸ Subgroup.mem_top w))
    exact hv1 r hr (by rw [h0, mulVec_zero])
  have e2 := Remarks.eig_conj c _ e1
  have hconj : (starRingEnd ℂ) ζ⁻¹ = ζ := by
    have := HXP6R95Aux.conj_ze (h := 5) (-1)
    rw [_root_.zpow_neg_one, inv_inv] at this
    rw [hζ]; exact_mod_cast this
  rw [hconj] at e2
  have r1 : P.IsRoot ζ⁻¹ := by obtain ⟨x, h0, h⟩ := e1; exact root_of_eigenvector h0 (by rw [C86.cM_eq]; exact h)
  have r2 : P.IsRoot ζ := by obtain ⟨x, h0, h⟩ := e2; exact root_of_eigenvector h0 (by rw [C86.cM_eq]; exact h)
  have hfac : P = (Polynomial.X - Polynomial.C ζ) * (Polynomial.X - Polynomial.C ζ⁻¹) := by
    refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le ((Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)) hmon ?_ ?_
    · exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit).mul_dvd (Polynomial.dvd_iff_isRoot.mpr r2) (Polynomial.dvd_iff_isRoot.mpr r1)
    · rw [hdeg, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _), Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  have m1 : P.rootMultiplicity ζ = 1 := by
    rw [hfac, Polynomial.rootMultiplicity_mul (hfac ▸ hmon.ne_zero), Polynomial.rootMultiplicity_X_sub_C_self, Polynomial.rootMultiplicity_X_sub_C, ite_eq_right hne]
  have m2 : P.rootMultiplicity ζ⁻¹ = 1 := by
    rw [hfac, Polynomial.rootMultiplicity_mul (hfac ▸ hmon.ne_zero), Polynomial.rootMultiplicity_X_sub_C_self, Polynomial.rootMultiplicity_X_sub_C, ite_eq_right hne.symm]
  have hno : ∀ x : Fin 2 → ℂ, C86.cM W c *ᵥ x = (ζ ^ 2)⁻¹ • x → x = 0 := fun x hx => by
    by_contra h0
    have h1 := root_of_eigenvector h0 hx
    rw [← hP, hfac, Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · have h3 : ζ ^ 3 = 1 := by
        have h4 := sub_eq_zero.mp h2
        rw [pow_succ]; nth_rewrite 2 [← h4]; exact mul_inv_cancel₀ (pow_ne_zero 2 hz0)
      have := (hp.pow_eq_one_iff_dvd 3).mp h3; omega
    · have h4 := inv_injective (sub_eq_zero.mp h2)
      have h3 : ζ ^ 1 = 1 := by
        rw [pow_two] at h4
        rw [pow_one]; exact mul_left_cancel₀ hz0 (by rw [h4, mul_one])
      have := (hp.pow_eq_one_iff_dvd 1).mp h3; omega
  have hfix : ∀ x : Fin 2 → ℂ, ζ ^ 2 • (C86.cM W c *ᵥ x) = x ↔ x = 0 := fun x => by
    refine ⟨fun h => hno x ?_, fun h => by rw [h, mulVec_zero, smul_zero]⟩
    nth_rewrite 2 [← h]
    rw [inv_smul_smul₀ (pow_ne_zero 2 hz0)]
  refine ⟨h5, hom, hom2, m2, ?_, hno, hfix, fun T hT => ?_⟩
  · have h := (PaperP.intro_main hW hc 0).2.2.2.1 c 1
    rw [_root_.zpow_one, _root_.zpow_one, hom, ← hP, m1, h5] at h
    exact h
  · ext x
    rw [Set.mem_ofPred_eq, hfix, Set.mem_singleton_iff]
    refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
    rw [h, Pi.zero_apply]
    have h1 := N3LAST.homog_scale (hT.1.1 i) 0 0
    rw [zero_smul, zero_pow (by norm_num), zero_mul] at h1
    exact h1

/-- the groups of the theorem exist -/
theorem order_ten_exists : ∃ (W : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))) (c : W),
    NCCount.IsFinIrrRefl W ∧ NCCount.IsCoxeterElt W c ∧ Nat.card W = 10 := Remarks.exists_dihedral_ten

end StrongParking.TextOrderTen
