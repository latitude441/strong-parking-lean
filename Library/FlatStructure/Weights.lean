/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FlatStructure.Gradients

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Matrices of polynomials with weights, and the equation of the flat coordinates

Notation. W is a finite irreducible reflection group on R^n, N the number of its reflections, h its Coxeter number, p_1, .., p_n basic invariants of the degrees d_1, .., d_n, p_n the one of degree h. J is the matrix of the gradients of the p_i, delta = det J, B the matrix of polynomials with J J^T = B(p), eta the derivative of B
along the last coordinate. For a reflection s let beta_s be a unit normal of its mirror and b_s(x) = beta_s . x. For x on no mirror, u * v = sum over s of 2 (beta_s . u)(beta_s . v)/b_s(x) beta_s. X = adj(J) e_n, and Xi = sum of X_s d/dx_s, so Xi(q(p)) = delta (dq/dy_n)(p). The weight of the coordinate y_i is d_i.

## Hand proof

(1) A monomial y^r has the weight sum of d_l r_l. So a polynomial of weight k has only monomials of this weight (WH.supp). A polynomial of weight 0 is constant (WH.const). A polynomial whose weight is not a natural number is 0 (WH.zero).
(2) WM.det_C. Let M be a matrix of polynomials without y_n, with entries of the weights d_i + d_j - h - 2 and with M(P(v)) = eta(0) diag(l_j), all l_j not 0. The weight of det M is 2 (sum of the d_j) - n(h + 2) = 0, so det M is a constant, and its value at P(v) is not 0. So M is invertible over the polynomials (WM.solve).
(3) etap_WM and Gm_WM: eta has these properties with l_j = 1, and Gamma with l_j = (d_j - 1)/h.
(4) exists_alpha0. Let C be a matrix as in (2) with l_j = 1, and c = (d_k - 1)/h. The numbers of G = Gamma - c C are (d_j - d_k)/h. They are 0 exactly on the block d_j = d_k. Let M be G plus the columns eta e_j of the block. By (2) there is a vector a without y_n with M a = eta e_k, and a_j has the weight d_k - d_j. On the block a_j is constant by (1),
and at P(v) the equation gives a_j = 1 for j = k and 0 for the other j of the block. So G a = 0, that is, Gamma a = c C a, and a does not contain y_n: B da/dy_n + Gamma a = c C a.

## Fidelity statement

WH D q k says that q has the weight k. WM D M l has the three properties of (2). Lam D G a is B da/dy_n + G a.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
open MvPolynomial Matrix Module NCCount
open scoped RealInnerProductSpace
namespace FlatStructure
namespace Star
variable {n : ℕ}
section
variable {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} [Fintype W] [Fintype (Refl W)] (D : NCL.Dat (Fin n) W)
noncomputable def eul : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ) :=
  ∑ l, (C (D.d l : ℂ) * X l : MvPolynomial (Fin n) ℂ) • pderiv l
theorem eul_apply (q : MvPolynomial (Fin n) ℂ) : eul D q = ∑ l, C (D.d l : ℂ) * X l * pderiv l q := by
  have h := congrArg (fun φ : MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ => φ q)
    (Derivation.coe_sum_linearMap (Finset.univ : Finset (Fin n)) fun l => (C (D.d l : ℂ) * X l : MvPolynomial (Fin n) ℂ) •
      (pderiv l : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ)))
  simp only [LinearMap.sum_apply] at h
  exact h
theorem eul_X (l : Fin n) : eul D (X l) = C (D.d l : ℂ) * X l := by
  rw [eul_apply, Finset.sum_eq_single l]
  · rw [pderiv_X_self, mul_one]
  · intro b _ hb; rw [pderiv_X_of_ne (Ne.symm hb), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
theorem eul_monomial (m : Fin n →₀ ℕ) (a : ℂ) :
    eul D (monomial m a) = C (((∑ k, D.d k * m k : ℕ)) : ℂ) * monomial m a := by
  rw [eul_apply]
  have h : ∀ l, C (D.d l : ℂ) * X l * pderiv l (monomial m a) = C ((D.d l * m l : ℕ) : ℂ) * monomial m a := fun l => by
    rw [mul_assoc, X_mul_pderiv_monomial, nsmul_eq_mul, Nat.cast_mul, C_mul, map_natCast, map_natCast, mul_assoc]
  rw [Finset.sum_congr rfl fun l _ => h l, ← Finset.sum_mul, ← map_sum, Nat.cast_sum]
theorem coeff_eul (q : MvPolynomial (Fin n) ℂ) (m : Fin n →₀ ℕ) :
    (eul D q).coeff m = ((∑ k, D.d k * m k : ℕ) : ℂ) * q.coeff m := by
  classical
  refine MvPolynomial.induction_on' (P := fun q => (eul D q).coeff m = ((∑ k, D.d k * m k : ℕ) : ℂ) * q.coeff m) q
    (fun u a => ?_) (fun p q hp hq => ?_)
  · rw [eul_monomial, coeff_C_mul, coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [mul_zero, mul_zero]
  · have e : ∀ r r' : MvPolynomial (Fin n) ℂ, (r + r').coeff m = r.coeff m + r'.coeff m := fun r r' => by simp
    rw [map_add, e, e, hp, hq, mul_add]
def WH (q : MvPolynomial (Fin n) ℂ) (κ : ℂ) : Prop := eul D q = C κ * q
variable {D}
theorem WH.congr {q : MvPolynomial (Fin n) ℂ} {κ κ' : ℂ} (h : WH D q κ) (e : κ = κ') : WH D q κ' := e ▸ h
theorem WH.supp {q : MvPolynomial (Fin n) ℂ} {κ : ℂ} (h : WH D q κ) {m : Fin n →₀ ℕ} (hm : q.coeff m ≠ 0) :
    ((∑ k, D.d k * m k : ℕ) : ℂ) = κ := by
  have h1 := congrArg (fun r : MvPolynomial (Fin n) ℂ => r.coeff m) h
  simp only [coeff_eul, coeff_C_mul] at h1
  exact mul_right_cancel₀ hm h1
theorem WH.of_two {q : MvPolynomial (Fin n) ℂ} {a b : ℕ} (h : ∀ z, (2 : ℂ) ^ a * eval (D.sc 2 z) q = 2 ^ b * eval z q) :
    WH D q ((b : ℂ) - a) := by
  show eul D q = _
  ext m
  rw [coeff_eul, coeff_C_mul]
  by_cases hm : q.coeff m = 0
  · rw [hm, mul_zero, mul_zero]
  · have h1 := wt_lemma D q a b h m (mem_support_iff.mpr hm)
    congr 1
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (by omega : (∑ k, D.d k * m k) + a = b)
theorem WH.mul {p q : MvPolynomial (Fin n) ℂ} {a b : ℂ} (hp : WH D p a) (hq : WH D q b) : WH D (p * q) (a + b) := by
  have hp' : eul D p = C a * p := hp
  have hq' : eul D q = C b * q := hq
  show eul D (p * q) = _
  rw [Derivation.leibniz, hp', hq', smul_eq_mul, smul_eq_mul, C_add]; ring
theorem WH.C (a : ℂ) : WH D (MvPolynomial.C a) 0 := by
  show eul D (MvPolynomial.C a) = _
  rw [derivation_C, C_0, zero_mul]
theorem WH.C_mul {q : MvPolynomial (Fin n) ℂ} {κ : ℂ} (h : WH D q κ) (a : ℂ) : WH D (MvPolynomial.C a * q) κ :=
  ((WH.C a).mul h).congr (zero_add _)
theorem WH.add {p q : MvPolynomial (Fin n) ℂ} {a : ℂ} (hp : WH D p a) (hq : WH D q a) : WH D (p + q) a := by
  have hp' : eul D p = MvPolynomial.C a * p := hp
  have hq' : eul D q = MvPolynomial.C a * q := hq
  show eul D (p + q) = _
  rw [map_add, hp', hq', mul_add]
theorem WH.neg {p : MvPolynomial (Fin n) ℂ} {a : ℂ} (hp : WH D p a) : WH D (-p) a := by
  have hp' : eul D p = MvPolynomial.C a * p := hp
  show eul D (-p) = _
  rw [map_neg, hp', mul_neg]
theorem WH.sub {p q : MvPolynomial (Fin n) ℂ} {a : ℂ} (hp : WH D p a) (hq : WH D q a) : WH D (p - q) a := by
  rw [sub_eq_add_neg]; exact hp.add hq.neg
theorem WH.sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) ℂ) (κ : ℂ) (h : ∀ i ∈ s, WH D (f i) κ) : WH D (∑ i ∈ s, f i) κ := by
  show eul D (∑ i ∈ s, f i) = _
  rw [map_sum, Finset.mul_sum]; exact Finset.sum_congr rfl h
theorem WH.prod {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) ℂ) (κ : ι → ℂ) (h : ∀ i ∈ s, WH D (f i) (κ i)) :
    WH D (∏ i ∈ s, f i) (∑ i ∈ s, κ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, ← C_1]; exact WH.C 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem WH.det {M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} {a b : Fin n → ℂ} (h : ∀ i j, WH D (M i j) (a i + b j)) :
    WH D M.det (∑ i, a i + ∑ i, b i) := by
  rw [Matrix.det_apply]
  refine WH.sum _ _ _ fun σ _ => ?_
  have h1 : WH D (∏ i, M (σ i) i) (∑ i, (a (σ i) + b i)) := WH.prod _ _ _ fun i _ => h (σ i) i
  have h2 : ∑ i, (a (σ i) + b i) = ∑ i, a i + ∑ i, b i := by rw [Finset.sum_add_distrib, Equiv.sum_comp σ a]
  rw [h2] at h1
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]; exact h1.neg
theorem WH.const {q : MvPolynomial (Fin n) ℂ} (h : WH D q 0) (z : Fin n → ℂ) : q = MvPolynomial.C (eval z q) := by
  classical
  obtain ⟨c, hc⟩ : ∃ c, q = MvPolynomial.C c := by
    refine ⟨q.coeff 0, ?_⟩
    ext m
    rw [coeff_C]
    split_ifs with hm
    · rw [← hm]
    · by_contra h2
      have h3 := h.supp h2
      have h4 : ∑ k, D.d k * m k = 0 := by exact_mod_cast h3
      apply hm
      ext k
      have h5 := Finset.sum_eq_zero_iff.mp h4 k (Finset.mem_univ k)
      have := D.d_ge k
      exact ((mul_eq_zero.mp h5).resolve_left (by omega)).symm
  rw [hc, eval_C]
theorem WH.zero {q : MvPolynomial (Fin n) ℂ} {κ : ℂ} (h : WH D q κ) (hk : ∀ k : ℕ, (k : ℂ) ≠ κ) : q = 0 := by
  ext m
  by_contra h2
  exact hk _ (h.supp (m := m) fun h3 => h2 (by rw [h3]; simp))
variable (D)
theorem eul_pd (q : MvPolynomial (Fin n) ℂ) :
    pderiv D.last (eul D q) = eul D (pderiv D.last q) + C (D.h : ℂ) * pderiv D.last q := by
  have h : ⁅(pderiv D.last : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ)), eul D⁆ =
      (C (D.h : ℂ) : MvPolynomial (Fin n) ℂ) • pderiv D.last := derivation_ext fun i => by
    rw [Derivation.commutator_apply, eul_X, pderiv_C_mul, Derivation.smul_apply, smul_eq_mul]
    by_cases hi : i = D.last
    · rw [hi, pderiv_X_self, D.d_last, Derivation.map_one_eq_zero, sub_zero]
    · rw [pderiv_X_of_ne hi, mul_zero, map_zero, mul_zero, sub_zero]
  have h1 := DFunLike.congr_fun h q
  rw [Derivation.commutator_apply, Derivation.smul_apply, smul_eq_mul] at h1
  rw [← h1]; ring
structure WM (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) (lam : Fin n → ℂ) : Prop where
  wt : ∀ i j, WH D (M i j) ((D.d i : ℂ) + D.d j - (D.h + 2))
  fr : ∀ i j, pderiv D.last (M i j) = 0
  ev : ∀ i j, eval (D.P D.v) (M i j) = D.eta 0 i j * lam j
variable {D}
theorem WM.det_C {M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} {lam : Fin n → ℂ} (hM : WM D M lam) (hl : ∀ j, lam j ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ M.det = C c := by
  have h1 : WH D M.det 0 := by
    have h := WH.det (D := D) (M := M) (a := fun i => (D.d i : ℂ) - (D.h + 2)) (b := fun j => (D.d j : ℂ)) fun i j =>
      (hM.wt i j).congr (by ring)
    refine h.congr ?_
    have h9 := D.d_sum
    rw [Fintype.card_fin] at h9
    have h10 : 2 * ∑ k, (D.d k : ℂ) = n * (D.h + 2) := by exact_mod_cast h9
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linear_combination h10
  refine ⟨_, ?_, h1.const (D.P D.v)⟩
  have h2 : (eval (D.P D.v)).mapMatrix M = D.eta 0 * diagonal lam := by
    ext i j; rw [mul_diagonal]; exact hM.ev i j
  rw [RingHom.map_det, h2, det_mul, det_diagonal]
  exact mul_ne_zero D.det_eta_ne.1 (Finset.prod_ne_zero_iff.mpr fun j _ => hl j)
theorem WM.inj {M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} {lam : Fin n → ℂ} (hM : WM D M lam) (hl : ∀ j, lam j ≠ 0)
    {a : Fin n → MvPolynomial (Fin n) ℂ} (h : M *ᵥ a = 0) : a = 0 := by
  obtain ⟨c, hc, hdet⟩ := hM.det_C hl
  exact Matrix.eq_zero_of_mulVec_eq_zero (by rw [hdet]; exact C_ne_zero.mpr hc) h
theorem WM.solve {M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} {lam : Fin n → ℂ} (hM : WM D M lam) (hl : ∀ j, lam j ≠ 0)
    (b : Fin n → MvPolynomial (Fin n) ℂ) (hb : ∀ i, pderiv D.last (b i) = 0) :
    ∃ a : Fin n → MvPolynomial (Fin n) ℂ, (∀ i, pderiv D.last (a i) = 0) ∧ M *ᵥ a = b := by
  obtain ⟨c, hc, hdet⟩ := hM.det_C hl
  have h0 : M *ᵥ ((C c⁻¹ : MvPolynomial (Fin n) ℂ) • (M.adjugate *ᵥ b)) = b := by
    rw [mulVec_smul, mulVec_mulVec, mul_adjugate, hdet, smul_mulVec, one_mulVec, smul_smul, ← map_mul, inv_mul_cancel₀ hc, map_one, one_smul]
  refine ⟨_, ?_, h0⟩
  generalize (C c⁻¹ : MvPolynomial (Fin n) ℂ) • (M.adjugate *ᵥ b) = a at h0 ⊢
  have h1 : M *ᵥ (fun i => pderiv D.last (a i)) = 0 := by
    funext i
    have h2 := congrArg (pderiv D.last) (congrFun h0 i)
    rw [hb, mulVec, dotProduct, map_sum] at h2
    rw [mulVec, dotProduct, Pi.zero_apply, ← h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.leibniz, hM.fr, smul_zero, add_zero, smul_eq_mul]
  exact fun i => congrFun (hM.inj hl h1) i
theorem WM.wh {M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} {lam : Fin n → ℂ} (hM : WM D M lam) (hl : ∀ j, lam j ≠ 0)
    {a b : Fin n → MvPolynomial (Fin n) ℂ} {ω : ℂ} (h : M *ᵥ a = b) (hb : ∀ i, WH D (b i) ((D.d i : ℂ) + ω - (D.h + 2))) :
    ∀ j, WH D (a j) (ω - D.d j) := by
  have h1 : M *ᵥ (fun j => eul D (a j) - C (ω - D.d j) * a j) = 0 := by
    funext i
    have hb' : eul D (b i) = C ((D.d i : ℂ) + ω - (D.h + 2)) * b i := hb i
    have h2 := congrArg (eul D) (congrFun h i)
    rw [hb', ← congrFun h i, mulVec, dotProduct, map_sum] at h2
    rw [mulVec, dotProduct, Pi.zero_apply]
    have h3 : ∀ j, M i j * (eul D (a j) - C (ω - D.d j) * a j) =
        eul D (M i j * a j) - C ((D.d i : ℂ) + ω - (D.h + 2)) * (M i j * a j) := fun j => by
      have e : eul D (M i j) = C ((D.d i : ℂ) + D.d j - (D.h + 2)) * M i j := hM.wt i j
      rw [Derivation.leibniz, e, smul_eq_mul, smul_eq_mul]
      simp only [C_sub, C_add]
      ring
    rw [Finset.sum_congr rfl fun j _ => h3 j, Finset.sum_sub_distrib, ← Finset.mul_sum, h2, sub_self]
  intro j
  exact sub_eq_zero.mp (congrFun (hM.inj hl h1) j)
variable (D)
theorem Lam_fr {G : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} {a : Fin n → MvPolynomial (Fin n) ℂ}
    (ha : ∀ i, pderiv D.last (a i) = 0) (i : Fin n) : Lam D G a i = (G *ᵥ a) i := by
  rw [Lam_apply, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ => by rw [ha, mul_zero, zero_add]
end
section
variable {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} [Fintype W] [Fintype (Refl W)] (D : NCL.Dat (Fin n) W)
theorem eta_Pv : D.eta (D.P D.v) = D.eta 0 := by
  have := D.eta_line 0 (D.P D.v D.last)
  rwa [zero_add, ← D.P_v] at this
theorem etap_WM : WM D D.etap (fun _ => 1) where
  wt i j := (WH.of_two (D := D) (q := D.etap i j) (a := D.h + 2) (b := D.d i + D.d j) fun z => by
    rw [eval_etap, eval_etap]; exact eta_wt D i j z).congr (by push_cast; ring)
  fr := etap_free D
  ev i j := by rw [eval_etap, eta_Pv, mul_one]
variable {Γ : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (hΓ : ∀ i j, uu D i j = del D * aeval D.p (Γ i j))
include hΓ in
theorem Gm_WM : WM D Γ (fun j => ((D.d j : ℂ) - 1) / D.h) where
  wt i j := (WH.of_two (D := D) (q := Γ i j) (a := D.h + 2) (b := D.d i + D.d j) (Gm_wt D hΓ i j)).congr (by push_cast; ring)
  fr := Gm_free D hΓ
  ev i j := by
    have h := Gm_v D hΓ i j
    have h1 : ((D.d j - 1 : ℕ) : ℂ) = (D.d j : ℂ) - 1 := by
      have := D.d_ge j
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [h1] at h
    have h2 := h_ne D
    field_simp
    linear_combination h
noncomputable def Gr (Γ Cm : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) (c : ℂ) (r : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ) :=
  Matrix.of fun i j => Γ i j + C (r : ℂ) * D.etap i j - C c * Cm i j
omit [Fintype (Refl W)] in
theorem Gr_app (Γ Cm : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) (c : ℂ) (r : ℕ) (i j : Fin n) :
    Gr D Γ Cm c r i j = Γ i j + C (r : ℂ) * D.etap i j - C c * Cm i j := by rw [Gr, Matrix.of_apply]
variable {Cm : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (hC : WM D Cm (fun _ => 1))
include hΓ hC in
theorem Gr_WM (c : ℂ) (r : ℕ) : WM D (Gr D Γ Cm c r) (fun j => ((D.d j : ℂ) - 1) / D.h + r - c) where
  wt i j := by
    rw [Gr_app]
    exact (((Gm_WM D hΓ).wt i j).add (((etap_WM D).wt i j).C_mul _)).sub ((hC.wt i j).C_mul _)
  fr i j := by
    rw [Gr_app, map_sub, map_add, pderiv_C_mul, pderiv_C_mul, (Gm_WM D hΓ).fr, (etap_WM D).fr, hC.fr]; ring
  ev i j := by
    rw [Gr_app, map_sub, map_add, map_mul, map_mul, eval_C, eval_C, (Gm_WM D hΓ).ev, (etap_WM D).ev, hC.ev]; ring
include hΓ hC in
theorem top_sol (k : Fin n) (m : ℕ) (c : ℂ) (hcm : c = m + ((D.d k : ℂ) - 1) / D.h) :
    ∃ a : Fin n → MvPolynomial (Fin n) ℂ, (∀ i, pderiv D.last (a i) = 0) ∧ Gr D Γ Cm c m *ᵥ a = 0 ∧
      (∀ j, WH D (a j) ((D.d k : ℂ) - D.d j)) ∧ ∀ j, D.d j = D.d k → a j = C (if j = k then 1 else 0) := by
  classical
  have hh := h_ne D
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ) := Matrix.of fun i j =>
    Gr D Γ Cm c m i j + C (if D.d j = D.d k then 1 else 0) * D.etap i j
  have hMa : ∀ i j, M i j = Gr D Γ Cm c m i j + C (if D.d j = D.d k then 1 else 0) * D.etap i j := fun i j => rfl
  let lam : Fin n → ℂ := fun j => ((D.d j : ℂ) - D.d k) / D.h + if D.d j = D.d k then 1 else 0
  have hG := Gr_WM D hΓ hC c m
  have hM : WM D M lam :=
    { wt := fun i j => by rw [hMa]; exact (hG.wt i j).add (((etap_WM D).wt i j).C_mul _)
      fr := fun i j => by rw [hMa, map_add, pderiv_C_mul, hG.fr, (etap_WM D).fr, mul_zero, add_zero]
      ev := fun i j => by
        rw [hMa, map_add, map_mul, eval_C, hG.ev, (etap_WM D).ev, hcm]
        show _ = _ * (((D.d j : ℂ) - D.d k) / D.h + if D.d j = D.d k then 1 else 0)
        rw [sub_div, sub_div, sub_div]; ring }
  have hl : ∀ j, lam j ≠ 0 := fun j => by
    show ((D.d j : ℂ) - D.d k) / D.h + (if D.d j = D.d k then 1 else 0) ≠ 0
    split_ifs with h
    · rw [h, sub_self, zero_div, zero_add]; exact one_ne_zero
    · rw [add_zero]
      refine div_ne_zero (sub_ne_zero.mpr ?_) hh
      exact_mod_cast h
  obtain ⟨a, ha1, ha2⟩ := hM.solve hl (fun i => D.etap i k) fun i => (etap_WM D).fr i k
  have ha3 : ∀ j, WH D (a j) ((D.d k : ℂ) - D.d j) := hM.wh hl ha2 fun i => (etap_WM D).wt i k
  have ha4 : ∀ j, D.d j = D.d k → a j = C (if j = k then 1 else 0) := by
    have h1 : D.eta 0 *ᵥ ((fun j => lam j * eval (D.P D.v) (a j)) - Pi.single k 1) = 0 := by
      rw [mulVec_sub]
      funext i
      have h2 := congrArg (eval (D.P D.v)) (congrFun ha2 i)
      rw [mulVec, dotProduct, map_sum, (etap_WM D).ev, mul_one] at h2
      rw [Pi.sub_apply, Pi.zero_apply, mulVec_single_one, Matrix.col_apply, mulVec, dotProduct, ← h2, sub_eq_zero]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul, hM.ev]; ring
    have h3 := Matrix.eq_zero_of_mulVec_eq_zero D.det_eta_ne.1 h1
    intro j hj
    have h4 := congrFun h3 j
    have h5 : lam j = 1 := by
      show ((D.d j : ℂ) - D.d k) / D.h + (if D.d j = D.d k then 1 else 0) = 1
      rw [ite_eq_left hj, hj, sub_self, zero_div, zero_add]
    rw [Pi.sub_apply, Pi.zero_apply, h5, one_mul, sub_eq_zero, Pi.single_apply] at h4
    have h6 : WH D (a j) 0 := (ha3 j).congr (by rw [hj, sub_self])
    rw [h6.const (D.P D.v), h4]
  refine ⟨a, ha1, ?_, ha3, ha4⟩
  funext i
  have h1 := congrFun ha2 i
  rw [mulVec, dotProduct] at h1
  rw [mulVec, dotProduct, Pi.zero_apply]
  have h2 : ∀ j, Gr D Γ Cm c m i j * a j = M i j * a j - D.etap i j * (if j = k then 1 else 0) := fun j => by
    rw [hMa]
    by_cases hj : D.d j = D.d k
    · have h3 := ha4 j hj
      rw [ite_eq_left hj, C_1, one_mul, add_mul]
      by_cases hjk : j = k
      · rw [ite_eq_left hjk] at h3 ⊢; rw [h3, C_1]; ring
      · rw [ite_eq_right hjk] at h3 ⊢; rw [h3, C_0]; ring
    · have hjk : j ≠ k := fun h => hj (by rw [h])
      rw [ite_eq_right hj, ite_eq_right hjk, C_0]; ring
  rw [Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_sub_distrib, h1]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]
omit [Fintype (Refl W)] in
theorem Lam_Gr0 (c : ℂ) (a : Fin n → MvPolynomial (Fin n) ℂ) (i : Fin n) (h : Lam D (Gr D Γ Cm c 0) a i = 0) :
    Lam D Γ a i = C c * ∑ j, Cm i j * a j := by
  rw [Lam_apply] at h ⊢
  rw [Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Gr_app, Nat.cast_zero, C_0]
  ring
include hΓ hC in
theorem exists_alpha0 (k : Fin n) :
    ∃ a : Fin n → MvPolynomial (Fin n) ℂ, (∀ i, pderiv D.last (a i) = 0) ∧
      (∀ i, Lam D Γ a i = C (((D.d k : ℂ) - 1) / D.h) * ∑ j, Cm i j * a j) ∧
      (∀ j, WH D (a j) ((D.d k : ℂ) - D.d j)) ∧ ∀ j, D.d j = D.d k → a j = C (if j = k then 1 else 0) := by
  obtain ⟨a, h1, h2, h3, h4⟩ := top_sol D hΓ hC k 0 (((D.d k : ℂ) - 1) / D.h) (by rw [Nat.cast_zero, zero_add])
  refine ⟨a, h1, fun i => Lam_Gr0 D _ a i ?_, h3, h4⟩
  rw [Lam_fr D h1, h2, Pi.zero_apply]
end
end Star
end FlatStructure
end
