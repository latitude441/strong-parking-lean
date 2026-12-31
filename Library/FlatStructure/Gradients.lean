/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Noncrossing.InvariantTheory

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The Jacobian determinant and the primitive derivation

Notation. W is a finite irreducible reflection group on R^n, N the number of its reflections, h its Coxeter number, p_1, .., p_n basic invariants of the degrees d_1, .., d_n, p_n the one of degree h. J is the matrix of the gradients of the p_i, delta = det J, B the matrix of polynomials with J J^T = B(p), eta the derivative of B
along the last coordinate. For a reflection s let beta_s be a unit normal of its mirror and b_s(x) = beta_s . x. For x on no mirror, u * v = sum over s of 2 (beta_s . u)(beta_s . v)/b_s(x) beta_s. X = adj(J) e_n, and Xi = sum of X_s d/dx_s, so Xi(q(p)) = delta (dq/dy_n)(p). The weight of the coordinate y_i is d_i.

## Hand proof

(1) Xi_aeval: J X = delta e_n, so Xi(p_j) = 0 for j < n, Xi(p_n) = delta, and Xi(q(p)) = delta (dq/dy_n)(p). For w in W: delta(w x) = det(w) delta(x) and X(w x) = det(w) w X(x), because J(w x) w = J(x).
(2) alt_dvd: a polynomial u with u(w x) = det(w) u(x) is 0 on each mirror, so each b_s divides it.
(3) not_dvd_Xi: at a point x on the mirror of s and on no other mirror, X(x) = c beta_s with c not 0. So b_s does not divide Xi(b_s).
(4) del_eq: if delta(x) = 0, the stabilizer of x contains a reflection, so x is on a mirror. So delta divides a power of the product of the b_s (Nullstellensatz). The square of b_s does not divide delta: else b_s divides Xi(delta), and this is false at a point as in (3). So delta is a constant, not 0, times the
product of the b_s. The degree of delta is the sum of the d_i - 1, so this is the number of reflections (card_refl).
(5) exists_Gm: u_ij = sum over s of (d_s p_i) Xi(d_s p_j) is alternating by (1), so u_ij = delta Gamma_ij(p) with polynomials Gamma_ij, by (2) and (4). The degree of Gamma_ij(p) is d_i + d_j - 2 - h < h, so Gamma_ij does not contain y_n.
(6) Gm_v: let v be the eigenvector of a Coxeter element for exp(2 pi i/h). Then p_j(v) = 0 for j < n, and X(v) is parallel to v. By Euler, Gamma(P(v)) = eta(0) diag((d_j - 1)/h).

## Fidelity statement

The statements are the steps above. W is given as a group of linear isometries of R^n, and p, h, v are the fields of the structure NCL.Dat.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

set_option linter.style.haveILetI false
section
open MvPolynomial Matrix Module NCCount
open scoped RealInnerProductSpace
namespace FlatStructure
variable {n : ℕ}
noncomputable def lf (b : NCL.EV n) : MvPolynomial (Fin n) ℂ := ∑ i, C ((b.ofLp i : ℝ) : ℂ) * X i
noncomputable def pair (b : NCL.EV n) (f : Fin n → MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℂ :=
  ∑ i, C ((b.ofLp i : ℝ) : ℂ) * f i
noncomputable def Jac (f : Fin n → MvPolynomial (Fin n) ℂ) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ) :=
  Matrix.of fun i j => pderiv j (f i)
abbrev Refl (W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)) : Type := {g : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n // g ∈ W ∧ IsRefl g}
structure Flat (W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)) (h k : ℕ) (f : Fin n → MvPolynomial (Fin n) ℂ) : Prop where
  hom : ∀ i, (f i).IsHomogeneous (k * h + 1)
  equ : ∀ g ∈ W, ∀ x : Fin n → ℂ, (fun i => eval (NCL.cmat g *ᵥ x) (f i)) = NCL.cmat g *ᵥ fun i => eval x (f i)
  dvd : ∀ b : NCL.EV n, ∀ g ∈ W, IsReflIn b g → lf b ^ (2 * k + 1) ∣ pair b f
end FlatStructure
end
section
open MvPolynomial Matrix Module NCCount
open scoped RealInnerProductSpace
namespace FlatStructure
variable {n : ℕ}
theorem eval_lf (b : NCL.EV n) (x : Fin n → ℂ) : eval x (lf b) = NCL.cr b.ofLp ⬝ᵥ x := by
  simp [lf, NCL.cr, dotProduct]
theorem lf_hom (b : NCL.EV n) : (lf b).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _
theorem lf_coeff (b : NCL.EV n) (i : Fin n) : (lf b).coeff (Finsupp.single i 1) = ((b.ofLp i : ℝ) : ℂ) := by
  classical
  rw [lf, coeff_sum, Finset.sum_eq_single i]
  · rw [coeff_C_mul, coeff_X', if_pos rfl, mul_one]
  · intro j _ hj
    rw [coeff_C_mul, coeff_X', if_neg, mul_zero]
    intro h; exact hj ((Finsupp.single_left_inj one_ne_zero).mp h)
  · simp
theorem exists_ne {b : NCL.EV n} (hb : b ≠ 0) : ∃ i, b.ofLp i ≠ 0 := by
  by_contra h
  push Not at h
  exact hb (by ext i; exact h i)
theorem lf_irr {b : NCL.EV n} (hb : b ≠ 0) : Irreducible (lf b) := by
  obtain ⟨i, hi⟩ := exists_ne hb
  have hi' : ((b.ofLp i : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hi
  have h0 : lf b ≠ 0 := fun h => hi' (by rw [← lf_coeff, h]; rfl)
  refine irreducible_of_totalDegree_eq_one ((lf_hom b).totalDegree h0) fun x hx => ?_
  have := hx (Finsupp.single i 1)
  rw [lf_coeff] at this
  exact isUnit_of_dvd_unit this (isUnit_iff_ne_zero.mpr hi')
theorem lf_dvd {b b' : NCL.EV n} (hb : b ≠ 0) (h : lf b ∣ lf b') : ∃ t : ℝ, b' = t • b := by
  have hbb : ⟪b, b⟫ ≠ 0 := inner_self_ne_zero.mpr hb
  refine ⟨⟪b, b'⟫ / ⟪b, b⟫, ?_⟩
  set x := b' - (⟪b, b'⟫ / ⟪b, b⟫) • b with hx
  have h1 : ⟪b, x⟫ = 0 := by
    rw [hx, inner_sub_right, inner_smul_right]; field_simp; ring
  have h2 : ⟪b', x⟫ = 0 := by
    obtain ⟨q, hq⟩ := h
    have h3 := congrArg (eval (NCL.cr x.ofLp)) hq
    rw [map_mul, eval_lf, eval_lf, NCL.cr_dot, NCL.cr_dot, ← NCL.inner_dot, ← NCL.inner_dot, h1] at h3
    simpa using h3
  have h4 : ⟪x, x⟫ = 0 := by
    conv_lhs => rw [hx]
    rw [inner_sub_left, inner_smul_left, h1, h2]; simp
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h4)
theorem refl_eq {b b' : NCL.EV n} {g g' : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n} (h : IsReflIn b g) (h' : IsReflIn b' g') (hd : lf b ∣ lf b') : g = g' := by
  obtain ⟨t, rfl⟩ := lf_dvd h.1 hd
  have ht : t ≠ 0 := fun h0 => h'.1 (by rw [h0, zero_smul])
  have hbb : ⟪b, b⟫ ≠ 0 := inner_self_ne_zero.mpr h.1
  ext1 x
  rw [h.2, h'.2, inner_smul_left, inner_smul_left, inner_smul_right, smul_smul]
  congr 2
  simp only [conj_trivial]
  field_simp
theorem pw_rel {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} (β : Refl W → NCL.EV n) (hβ : ∀ s, IsReflIn (β s) s.1) (m : ℕ) :
    Pairwise (Function.onFun IsRelPrime fun s => lf (β s) ^ m) := by
  intro s s' hs
  refine IsRelPrime.pow ((lf_irr (hβ s).1).isRelPrime_iff_not_dvd.mpr fun hd => hs ?_)
  exact Subtype.ext (refl_eq (hβ s) (hβ s') hd)
end FlatStructure
end
section
open MvPolynomial Matrix Module NCCount
open scoped RealInnerProductSpace
namespace FlatStructure
variable {n : ℕ}
noncomputable def dbl : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ := aeval fun i => C 2 * X i
theorem eval_dbl (q : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) : eval x (dbl q) = eval ((2 : ℂ) • x) q := by
  have : (eval x).comp (dbl (n := n)).toRingHom = eval ((2 : ℂ) • x) := by
    ext s <;> simp [dbl]
  exact congrArg (fun φ : MvPolynomial (Fin n) ℂ →+* ℂ => φ q) this
noncomputable def evJ (f : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := (eval x).mapMatrix (Jac f)
theorem det_evJ (f : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) : (evJ f x).det = eval x (Jac f).det := (RingHom.map_det _ _).symm
theorem finRefl {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} (hW : IsFinIrrRefl W) : Finite (Refl W) := by
  haveI := hW.fin
  exact Finite.of_injective (fun s : Refl W => (⟨s.1, s.2.1⟩ : W)) (fun s t h => Subtype.ext (congrArg (fun w : W => w.1) h))
end FlatStructure
end
section
open MvPolynomial Matrix Module NCCount
open scoped RealInnerProductSpace
namespace FlatStructure
variable {n : ℕ}
theorem dvd_of_vanish {b : NCL.EV n} (hb : b ≠ 0) {q : MvPolynomial (Fin n) ℂ} (h : ∀ x, NCL.cr b.ofLp ⬝ᵥ x = 0 → eval x q = 0) : lf b ∣ q := by
  have hp : Prime (lf b) := (lf_irr hb).prime
  have hP : (Ideal.span {lf b}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have h1 : q ∈ vanishingIdeal ℂ (zeroLocus ℂ (Ideal.span {lf b})) := fun x hx => by
    have h2 : eval x (lf b) = 0 := hx (lf b) (Ideal.mem_span_singleton_self _)
    rw [eval_lf] at h2
    exact h x h2
  rw [vanishingIdeal_zeroLocus_eq_radical, hP.radical] at h1
  exact Ideal.mem_span_singleton.mp h1
theorem alt_dvd {b : NCL.EV n} {g : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n} (hg : IsReflIn b g) {u : MvPolynomial (Fin n) ℂ}
    (h : ∀ x, eval (NCL.cmat g *ᵥ x) u = -eval x u) : lf b ∣ u := dvd_of_vanish hg.1 fun x hx => by
  have h1 := h x
  rw [NCL.creflG hg, hx, mul_zero, zero_div, zero_smul, sub_zero] at h1
  linear_combination h1 / 2
theorem cr_ne {b : NCL.EV n} (hb : b ≠ 0) : NCL.cr b.ofLp ⬝ᵥ NCL.cr b.ofLp ≠ 0 := by
  rw [NCL.cr_dot, ← NCL.inner_dot]; exact_mod_cast inner_self_ne_zero.mpr hb
theorem fix_iff {b : NCL.EV n} {g : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n} (hg : IsReflIn b g) (u : Fin n → ℂ) :
    NCL.cmat g *ᵥ u = u ↔ NCL.cr b.ofLp ⬝ᵥ u = 0 := by
  have hbb := cr_ne hg.1
  rw [NCL.creflG hg]
  constructor
  · intro h
    have h1 : (2 * (NCL.cr b.ofLp ⬝ᵥ u) / (NCL.cr b.ofLp ⬝ᵥ NCL.cr b.ofLp)) • NCL.cr b.ofLp = 0 := by
      have := congrArg (fun y => u - y) h; simpa using this
    have h2 := congrArg (fun y => NCL.cr b.ofLp ⬝ᵥ y) h1
    simp only [dotProduct_smul, dotProduct_zero, smul_eq_mul] at h2
    rw [div_mul_cancel₀ _ hbb] at h2
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  · intro h; rw [h, mul_zero, zero_div, zero_smul, sub_zero]
section
variable {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} [Fintype W] [Fintype (Refl W)] (β : Refl W → NCL.EV n) (hβ : ∀ s, IsReflIn (β s) s.1)
include hβ in
theorem generic (s0 : Refl W) : ∃ x : Fin n → ℂ, NCL.cr (β s0).ofLp ⬝ᵥ x = 0 ∧ ∀ s, s ≠ s0 → NCL.cr (β s).ofLp ⬝ᵥ x ≠ 0 := by
  classical
  by_contra hc
  push Not at hc
  have h1 : lf (β s0) ∣ ∏ s ∈ Finset.univ.erase s0, lf (β s) := dvd_of_vanish (hβ s0).1 fun x hx => by
    obtain ⟨s, hs, h0⟩ := hc x hx
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ _⟩) (by rw [eval_lf, h0])
  obtain ⟨s, hs, h2⟩ := (lf_irr (hβ s0).1).prime.exists_mem_finset_dvd h1
  exact (Finset.mem_erase.mp hs).1 (Subtype.ext (refl_eq (hβ s0) (hβ s) h2)).symm
variable (D : NCL.Dat (Fin n) W) (hρ : D.ρ = NCL.matH W)
include hρ in
theorem R_eq (g : W) : D.R g = NCL.cmat g.1 := by rw [NCL.Dat.R, hρ]; rfl
include hρ in
theorem act_eq (g : W) (x : Fin n → ℂ) : D.act g x = NCL.cmat g.1 *ᵥ x := by rw [D.act_apply, R_eq D hρ]
include hβ hρ in
theorem Fx_iff (s0 : Refl W) {x : Fin n → ℂ} (h0 : NCL.cr (β s0).ofLp ⬝ᵥ x = 0) (h1 : ∀ s, s ≠ s0 → NCL.cr (β s).ofLp ⬝ᵥ x ≠ 0) (u : Fin n → ℂ) :
    (∀ w, D.act w x = x → D.act w u = u) ↔ NCL.cr (β s0).ofLp ⬝ᵥ u = 0 := by
  constructor
  · intro h
    have h2 := h ⟨s0.1, s0.2.1⟩ (by rw [act_eq D hρ]; exact (fix_iff (hβ s0) x).mpr h0)
    rw [act_eq D hρ] at h2
    exact (fix_iff (hβ s0) u).mp h2
  · intro hu w hw
    have h2 := D.stab x w hw
    refine Subgroup.closure_induction (p := fun w _ => D.act w u = u) ?_ ?_ ?_ ?_ h2
    · rintro s ⟨hs, α, hα, hsα⟩
      have hs' : D.act s x = x := hs
      rw [act_eq D hρ] at hs' ⊢
      have hr : IsRefl s.1 := NCL.isRefl_mat.mpr ⟨α, hα, fun y => by have := hsα y; rw [hρ] at this; exact this⟩
      by_cases hc : (⟨s.1, s.2, hr⟩ : Refl W) = s0
      · have : s.1 = s0.1 := congrArg Subtype.val hc
        rw [this]; exact (fix_iff (hβ s0) u).mpr hu
      · exact absurd ((fix_iff (hβ ⟨s.1, s.2, hr⟩) x).mp hs') (h1 _ hc)
    · exact D.act_one u
    · intro a b _ _ ha hb; rw [D.act_mul, hb, ha]
    · intro a _ ha
      have := D.act_inv_act a u
      rwa [ha] at this
noncomputable def del : MvPolynomial (Fin n) ℂ := (Jac D.p).det
noncomputable def Xv (i : Fin n) : MvPolynomial (Fin n) ℂ := (Jac D.p).adjugate i D.last
noncomputable def Xi : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ) := ∑ s, Xv D s • pderiv s
theorem Xi_apply (q : MvPolynomial (Fin n) ℂ) : Xi D q = ∑ s, Xv D s * pderiv s q := by
  have h := congrArg (fun φ : MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ => φ q)
    (Derivation.coe_sum_linearMap (Finset.univ : Finset (Fin n)) fun s => Xv D s • (pderiv s : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ)))
  simp only [LinearMap.sum_apply] at h
  exact h
theorem J_eq (x : Fin n → ℂ) : (eval x).mapMatrix (Jac D.p) = D.J x := rfl
theorem eval_del (x : Fin n → ℂ) : eval x (del D) = (D.J x).det := (det_evJ D.p x).symm
theorem eval_Xv (x : Fin n → ℂ) (i : Fin n) : eval x (Xv D i) = (D.J x).adjugate i D.last := by
  have h := congrFun (congrFun (RingHom.map_adjugate (eval x) (Jac D.p)) i) D.last
  rw [J_eq] at h; exact h
theorem JX (j : Fin n) : ∑ s, Xv D s * pderiv s (D.p j) = if j = D.last then del D else 0 := by
  have h := congrFun (congrFun (mul_adjugate (Jac D.p)) j) D.last
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at h
  rw [del, ← h]
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _
theorem JX_eval (x : Fin n → ℂ) : D.J x *ᵥ (fun i => eval x (Xv D i)) = eval x (del D) • (Pi.single D.last 1 : Fin n → ℂ) := by
  funext j
  have h := congrArg (eval x) (JX D j)
  rw [map_sum] at h
  rw [mulVec, dotProduct, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [apply_ite (eval x), map_zero] at h
  rw [← h]
  exact Finset.sum_congr rfl fun s _ => by rw [map_mul, mul_comm]; rfl
theorem Xi_aeval (q : MvPolynomial (Fin n) ℂ) : Xi D (aeval D.p q) = del D * aeval D.p (pderiv D.last q) := by
  rw [Xi_apply]
  simp only [NCBez.pderiv_aeval, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ t, ∑ s, Xv D s * (aeval D.p (pderiv t q) * pderiv s (D.p t)) = aeval D.p (pderiv t q) * if t = D.last then del D else 0 := fun t => by
    rw [← JX, Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
  simp only [h, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring
theorem eval_Xi_lf (b : NCL.EV n) (x : Fin n → ℂ) : eval x (Xi D (lf b)) = NCL.cr b.ofLp ⬝ᵥ fun i => eval x (Xv D i) := by
  have h : ∀ s, pderiv s (lf b) = C ((b.ofLp s : ℝ) : ℂ) := fun s => by
    rw [lf, map_sum, Finset.sum_eq_single s]
    · simp [pderiv_C_mul]
    · intro j _ hj; simp [pderiv_C_mul, pderiv_X_of_ne hj]
    · simp
  rw [Xi_apply, map_sum, dotProduct]
  exact Finset.sum_congr rfl fun s _ => by rw [h, map_mul, eval_C, mul_comm]; rfl
end
end FlatStructure
end
section
open MvPolynomial Matrix Module NCCount
open scoped RealInnerProductSpace ComplexOrder
namespace FlatStructure
variable {n : ℕ}
section
variable {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} [Fintype W] [Fintype (Refl W)] (β : Refl W → NCL.EV n) (hβ : ∀ s, IsReflIn (β s) s.1)
  (D : NCL.Dat (Fin n) W) (hρ : D.ρ = NCL.matH W)
theorem cr_ne' {b : NCL.EV n} (hb : b ≠ 0) : NCL.cr b.ofLp ≠ 0 := fun h => cr_ne hb (by rw [h, zero_dotProduct])
include hβ hρ
theorem J_b (s0 : Refl W) {x : Fin n → ℂ} (h0 : NCL.cr (β s0).ofLp ⬝ᵥ x = 0) : D.J x *ᵥ NCL.cr (β s0).ofLp = 0 := by
  have h2 : D.act ⟨s0.1, s0.2.1⟩ x = x := by rw [act_eq D hρ]; exact (fix_iff (hβ s0) x).mpr h0
  have h3 : ∀ a, NCL.cr (β s0).ofLp ⬝ᵥ ((D.J x)ᵀ *ᵥ a) = 0 := fun a => by
    have := D.grad_fixed x a ⟨s0.1, s0.2.1⟩ h2
    rw [act_eq D hρ] at this
    exact (fix_iff (hβ s0) _).mp this
  funext j
  have := h3 (Pi.single j 1)
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_single, mul_one] at this
  exact this
theorem left_ker (s0 : Refl W) {x : Fin n → ℂ} (h0 : NCL.cr (β s0).ofLp ⬝ᵥ x = 0) (h1 : ∀ s, s ≠ s0 → NCL.cr (β s).ofLp ⬝ᵥ x ≠ 0) :
    ∃ a : Fin n → ℂ, (D.J x)ᵀ *ᵥ a = 0 ∧ a D.last ≠ 0 := by
  have hbb := cr_ne (hβ s0).1
  obtain ⟨T, κ, k1, k2, k3⟩ := D.exists_kap (D.P x)
  have hy : D.P x = D.P x - (0 : ℂ) • D.e := by rw [zero_smul, sub_zero]
  have hfr : finrank ℂ (D.K (D.P x) 0) = 1 := by
    rw [D.K_finrank hy, Fintype.card_fin]
    let φ : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun u => NCL.cr (β s0).ofLp ⬝ᵥ u
        map_add' := fun u v => dotProduct_add _ _ _
        map_smul' := fun c u => dotProduct_smul _ _ _ }
    have hF : D.Fx x = LinearMap.ker φ := by
      ext u; exact Fx_iff β hβ D hρ s0 h0 h1 u
    have hsurj : LinearMap.range φ = ⊤ := by
      refine LinearMap.range_eq_top.mpr fun t => ⟨(t / (NCL.cr (β s0).ofLp ⬝ᵥ NCL.cr (β s0).ofLp)) • NCL.cr (β s0).ofLp, ?_⟩
      change NCL.cr (β s0).ofLp ⬝ᵥ _ = t
      rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hbb]
    have h2 := LinearMap.finrank_range_add_finrank_ker φ
    rw [hsurj, finrank_top, finrank_self, finrank_fin_fun] at h2
    rw [hF]; omega
  have hne : D.K (D.P x) 0 ≠ ⊥ := by intro h; rw [h, finrank_bot] at hfr; exact zero_ne_one hfr
  have h0T := k2 0 hne
  have hk := D.kap_ne k1 k3 h0T hne
  refine ⟨κ 0, (D.K_ker hy _).mp (k1 0 h0T), fun hl => hk ?_⟩
  refine D.K_nondeg (k1 0 h0T) fun b' hb' => ?_
  have h6 : κ 0 ⬝ᵥ (D.eta (D.P x) *ᵥ b') = D.h * b' D.last := D.kap_pair k1 k3 h0T hb'
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨κ 0, k1 0 h0T⟩ : D.K (D.P x) 0) (fun h => hk (congrArg Subtype.val h))).mp hfr ⟨b', hb'⟩
  have hc' : b' = c • κ 0 := (congrArg Subtype.val hc).symm
  rw [D.eta_sym, h6, hc', Pi.smul_apply, hl, smul_zero, mul_zero]
theorem X_gen (s0 : Refl W) {x : Fin n → ℂ} (h0 : NCL.cr (β s0).ofLp ⬝ᵥ x = 0) (h1 : ∀ s, s ≠ s0 → NCL.cr (β s).ofLp ⬝ᵥ x ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ (fun i => eval x (Xv D i)) = c • NCL.cr (β s0).ofLp := by
  have hbb := cr_ne (hβ s0).1
  have hb0 := cr_ne' (hβ s0).1
  have hJb := J_b β hβ D hρ s0 h0
  have hsb : star (NCL.cr (β s0).ofLp) = NCL.cr (β s0).ofLp := by funext i; simp [NCL.cr]
  have hF := Fx_iff β hβ D hρ s0 h0 h1
  obtain ⟨a, haJ, ha⟩ := left_ker β hβ D hρ s0 h0 h1
  set b := NCL.cr (β s0).ofLp with hb
  have hker : ∀ u, D.J x *ᵥ u = 0 → ∃ t : ℂ, u = t • b := by
    intro u hu
    refine ⟨(b ⬝ᵥ u) / (b ⬝ᵥ b), ?_⟩
    set v := u - ((b ⬝ᵥ u) / (b ⬝ᵥ b)) • b with hv
    have h2 : b ⬝ᵥ v = 0 := by rw [hv, dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hbb, sub_self]
    have h3 : b ⬝ᵥ star v = 0 := by
      rw [← hsb, star_dotProduct_star, dotProduct_comm, h2, star_zero]
    obtain ⟨a', ha'⟩ := D.grad_span x (star v) ((hF _).mpr h3)
    have hJv : D.J x *ᵥ v = 0 := by rw [hv, mulVec_sub, mulVec_smul, hu, hJb, smul_zero, sub_zero]
    have h4 : v ⬝ᵥ star v = 0 := by rw [← ha', dotProduct_mulVec, vecMul_transpose, hJv, zero_dotProduct]
    exact sub_eq_zero.mp (dotProduct_self_star_eq_zero.mp h4)
  obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := Function.ne_iff.mp hb0
  have hadj : (D.J x).adjugate i D.last ≠ 0 := by
    rw [adjugate_apply]
    intro hd
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    have h7 : ∀ k, k ≠ D.last → (D.J x *ᵥ u) k = 0 := fun k hk => by
      have := congrFun hu k
      simp only [mulVec, updateRow_ne hk] at this
      exact this
    have h10 : u i = 0 := by
      have := congrFun hu D.last
      simp only [mulVec, updateRow_self, single_dotProduct, one_mul] at this
      exact this
    have h8 : a ⬝ᵥ (D.J x *ᵥ u) = 0 := by rw [dotProduct_mulVec, ← mulVec_transpose, haJ, zero_dotProduct]
    have h9 : (D.J x *ᵥ u) D.last = 0 := by
      rw [dotProduct, Finset.sum_eq_single D.last (fun k _ hk => by rw [h7 k hk, mul_zero]) (by simp)] at h8
      exact (mul_eq_zero.mp h8).resolve_left ha
    have h11 : D.J x *ᵥ u = 0 := funext fun k => by
      by_cases hk : k = D.last
      · rw [hk]; exact h9
      · exact h7 k hk
    obtain ⟨t, ht⟩ := hker u h11
    rw [ht, Pi.smul_apply, smul_eq_mul] at h10
    rw [(mul_eq_zero.mp h10).resolve_right hi, zero_smul] at ht
    exact hu0 ht
  have hdet0 : eval x (del D) = 0 := by rw [eval_del]; exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨b, hb0, hJb⟩
  obtain ⟨c, hc⟩ := hker _ (by rw [JX_eval, hdet0, zero_smul])
  refine ⟨c, fun h => hadj ?_, hc⟩
  have := congrFun hc i
  rw [h, zero_smul] at this
  rw [← eval_Xv]; exact this
theorem not_dvd_Xi (s0 : Refl W) : ¬ lf (β s0) ∣ Xi D (lf (β s0)) := by
  rintro ⟨q, hq⟩
  obtain ⟨x, h0, h1⟩ := generic β hβ s0
  obtain ⟨c, hc, hX⟩ := X_gen β hβ D hρ s0 h0 h1
  have h2 := congrArg (eval x) hq
  rw [eval_Xi_lf, hX, dotProduct_smul, map_mul, eval_lf, h0, zero_mul, smul_eq_mul] at h2
  exact mul_ne_zero hc (cr_ne (hβ s0).1) h2
theorem lf_dvd_del (s0 : Refl W) : lf (β s0) ∣ del D := dvd_of_vanish (hβ s0).1 fun x h0 => by
  rw [eval_del]; exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, cr_ne' (hβ s0).1, J_b β hβ D hρ s0 h0⟩
omit [Fintype W] hρ in
theorem prod_dvd {u : MvPolynomial (Fin n) ℂ} (h : ∀ s, lf (β s) ∣ u) : ∏ s, lf (β s) ∣ u :=
  Fintype.prod_dvd_of_isRelPrime (by simpa using pw_rel β hβ 1) h
theorem del_dvd_pow : ∃ m, del D ∣ (∏ s, lf (β s)) ^ m := by
  have h1 : ∏ s, lf (β s) ∈ vanishingIdeal ℂ (zeroLocus ℂ (Ideal.span {del D})) := fun x hx => by
    have h2 : eval x (del D) = 0 := hx _ (Ideal.mem_span_singleton_self _)
    rw [eval_del] at h2
    have h3 : ¬ ∀ w, D.act w x = x → w = 1 := fun h => D.det_J_ne_zero x h h2
    push Not at h3
    obtain ⟨w, hw, hw1⟩ := h3
    have h4 := D.stab x w hw
    change eval x (∏ s, lf (β s)) = 0
    by_contra h5
    refine hw1 ?_
    refine Subgroup.closure_induction (p := fun w _ => w = 1) ?_ rfl (fun a b _ _ ha hb => by rw [ha, hb, mul_one]) (fun a _ ha => by rw [ha, inv_one]) h4
    rintro s ⟨hs, α, hα, hsα⟩
    have hs' : D.act s x = x := hs
    rw [act_eq D hρ] at hs'
    have hr : IsRefl s.1 := NCL.isRefl_mat.mpr ⟨α, hα, fun y => by have := hsα y; rw [hρ] at this; exact this⟩
    refine absurd ?_ h5
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨s.1, s.2, hr⟩ : Refl W)) (by rw [eval_lf]; exact (fix_iff (hβ ⟨s.1, s.2, hr⟩) x).mp hs')
  rw [vanishingIdeal_zeroLocus_eq_radical] at h1
  obtain ⟨m, hm⟩ := h1
  exact ⟨m, Ideal.mem_span_singleton.mp hm⟩
end
end FlatStructure
end
section
open MvPolynomial Matrix Module NCCount
open scoped RealInnerProductSpace
namespace FlatStructure
variable {n : ℕ}
theorem refl_unique {b b' : NCL.EV n} {g : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n} (h : IsReflIn b g) (h' : IsReflIn b' g) : ∃ t : ℝ, b' = t • b := by
  have hbb' : ⟪b', b'⟫ ≠ 0 := inner_self_ne_zero.mpr h'.1
  have h1 : g b' = -b' := by rw [h'.2, mul_div_assoc, div_self hbb', mul_one, two_smul]; abel
  rw [h.2] at h1
  refine ⟨(2 * ⟪b, b'⟫ / ⟪b, b⟫) / 2, ?_⟩
  ext i
  have h2 := congrArg (fun y : NCL.EV n => y.ofLp i) h1
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul] at h2 ⊢
  linarith
theorem inv_app (w : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n) (y : NCL.EV n) : w⁻¹ (w y) = y := DFunLike.congr_fun (inv_mul_cancel w) y
theorem inner_inv (w : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n) (b x : NCL.EV n) : ⟪w⁻¹ b, x⟫ = ⟪b, w x⟫ := by
  have := (w⁻¹).inner_map_map b (w x)
  rwa [inv_app] at this
theorem conj_refl {b : NCL.EV n} {g : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n} (h : IsReflIn b g) (w : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n) :
    IsReflIn (w⁻¹ b) (w⁻¹ * g * w) := by
  constructor
  · intro h0; exact h.1 ((w⁻¹).map_eq_zero_iff.mp h0)
  · intro x
    change w⁻¹ (g (w x)) = _
    rw [h.2, map_sub, map_smul, inv_app, inner_inv, (w⁻¹).inner_map_map]
section
variable {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)}
noncomputable def cj (w : W) (s : Refl W) : Refl W :=
  ⟨w.1⁻¹ * s.1 * w.1, W.mul_mem (W.mul_mem (W.inv_mem w.2) s.2.1) w.2, by obtain ⟨b, hb⟩ := s.2.2; exact ⟨_, conj_refl hb w.1⟩⟩
theorem cj_inj (w : W) : Function.Injective (cj w) := fun s t h => by
  have h1 : w.1⁻¹ * s.1 * w.1 = w.1⁻¹ * t.1 * w.1 := congrArg Subtype.val h
  exact Subtype.ext (mul_left_cancel (mul_right_cancel h1))
variable [Fintype W] [Fintype (Refl W)] (β : Refl W → NCL.EV n) (hβ : ∀ s, IsReflIn (β s) s.1)
  (D : NCL.Dat (Fin n) W) (hρ : D.ρ = NCL.matH W)
include hρ in
theorem cr_move (w : W) (b : NCL.EV n) (x : Fin n → ℂ) : NCL.cr b.ofLp ⬝ᵥ (NCL.cmat w.1 *ᵥ x) = NCL.cr (w.1⁻¹ b).ofLp ⬝ᵥ x := by
  have h1 : NCL.cr (w.1⁻¹ b).ofLp = NCL.cmat w.1⁻¹ *ᵥ NCL.cr b.ofLp := by rw [NCL.cmat_cr, NCL.mat_ofLp]
  have h2 : NCL.cmat w.1⁻¹ = (NCL.cmat w.1)ᵀ := by
    have := D.R_inv w
    rwa [R_eq D hρ, R_eq D hρ] at this
  rw [h1, h2, mulVec_transpose, dotProduct_mulVec]
include hβ hρ in
theorem prod_sq_inv (hβ1 : ∀ s, ‖β s‖ = 1) (w : W) (x : Fin n → ℂ) :
    eval (NCL.cmat w.1 *ᵥ x) ((∏ s, lf (β s)) ^ 2) = eval x ((∏ s, lf (β s)) ^ 2) := by
  have hbij : Function.Bijective (cj w) := Finite.injective_iff_bijective.mp (cj_inj w)
  rw [map_pow, map_pow, map_prod, map_prod, ← Finset.prod_pow, ← Finset.prod_pow, ← hbij.prod_comp (fun s => eval x (lf (β s)) ^ 2)]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [eval_lf, eval_lf, cr_move D hρ]
  obtain ⟨t, ht⟩ := refl_unique (hβ (cj w s)) (conj_refl (hβ s) w.1)
  have ht2 : t ^ 2 = 1 := by
    have h1 := congrArg norm ht
    rw [(w.1⁻¹).norm_map, norm_smul, hβ1, hβ1, mul_one, Real.norm_eq_abs] at h1
    rw [← sq_abs, ← h1, one_pow]
  have h2 : NCL.cr (t • β (cj w s)).ofLp = (t : ℂ) • NCL.cr (β (cj w s)).ofLp := by funext i; simp [NCL.cr]
  rw [ht, h2, smul_dotProduct, smul_eq_mul, mul_pow]
  have h3 : (t : ℂ) ^ 2 = 1 := by exact_mod_cast ht2
  rw [h3, one_mul]
theorem del_ne : del D ≠ 0 := fun h => D.det_J_ne_zero D.v D.v_reg (by rw [← eval_del, h, map_zero])
include hβ hρ in
theorem not_sq_dvd (hβ1 : ∀ s, ‖β s‖ = 1) (s0 : Refl W) : ¬ lf (β s0) ^ 2 ∣ del D := by
  classical
  intro hsq
  have hp : Prime (lf (β s0)) := (lf_irr (hβ s0).1).prime
  obtain ⟨q, hq⟩ := D.gen ((∏ s, lf (β s)) ^ 2) fun w x => by
    have := prod_sq_inv β hβ D hρ hβ1 w x
    rwa [← R_eq D hρ] at this
  have h1 := Xi_aeval D q
  rw [← hq, Derivation.leibniz_pow, pow_one, nsmul_eq_mul, smul_eq_mul] at h1
  set P' := ∏ s ∈ Finset.univ.erase s0, lf (β s) with hP'
  have hP : ∏ s, lf (β s) = lf (β s0) * P' := (Finset.mul_prod_erase _ _ (Finset.mem_univ s0)).symm
  have hnd : ¬ lf (β s0) ∣ P' := fun h => by
    obtain ⟨s, hs, h2⟩ := hp.exists_mem_finset_dvd h
    exact (Finset.mem_erase.mp hs).1 (Subtype.ext (refl_eq (hβ s0) (hβ s) h2)).symm
  have h3 : lf (β s0) * lf (β s0) ∣ lf (β s0) * (((2 : ℕ) : MvPolynomial (Fin n) ℂ) * (P' * Xi D (∏ s, lf (β s)))) := by
    rw [← pow_two]
    refine (hsq.trans (Dvd.intro _ h1.symm)).trans (dvd_of_eq ?_)
    rw [hP]; ring
  have h4 := (mul_dvd_mul_iff_left hp.ne_zero).mp h3
  have h5 : ¬ lf (β s0) ∣ ((2 : ℕ) : MvPolynomial (Fin n) ℂ) := fun h => by
    have : IsUnit (((2 : ℕ) : MvPolynomial (Fin n) ℂ)) := by
      rw [← map_natCast (C : ℂ →+* MvPolynomial (Fin n) ℂ)]
      exact (isUnit_iff_ne_zero.mpr (by norm_num)).map C
    exact hp.not_unit (isUnit_of_dvd_unit h this)
  have h6 := ((hp.dvd_or_dvd h4).resolve_left h5 |> hp.dvd_or_dvd).resolve_left hnd
  rw [hP, Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h6
  have h7 := (dvd_add_right (Dvd.intro _ rfl)).mp h6
  exact ((hp.dvd_or_dvd h7).resolve_left hnd) |> not_dvd_Xi β hβ D hρ s0
include hβ hρ in
theorem del_eq (hβ1 : ∀ s, ‖β s‖ = 1) : ∃ c : ℂ, c ≠ 0 ∧ del D = C c * ∏ s, lf (β s) := by
  obtain ⟨q, hq⟩ := prod_dvd β hβ (lf_dvd_del β hβ D hρ)
  have hq0 : q ≠ 0 := fun h => del_ne D (by rw [hq, h, mul_zero])
  have hu : IsUnit q := by
    by_contra hu
    obtain ⟨π, hπ, hπq⟩ := WfDvdMonoid.exists_irreducible_factor hu hq0
    obtain ⟨m, hm⟩ := del_dvd_pow β hβ D hρ
    have h1 : π ∣ (∏ s, lf (β s)) ^ m := (hπq.trans (Dvd.intro_left _ hq.symm)).trans hm
    obtain ⟨s, -, h2⟩ := hπ.prime.exists_mem_finset_dvd (hπ.prime.dvd_of_dvd_pow h1)
    have h3 : lf (β s) ∣ q := ((hπ.dvd_irreducible_iff_associated (lf_irr (hβ s).1)).mp h2).symm.dvd.trans hπq
    refine not_sq_dvd β hβ D hρ hβ1 s ?_
    rw [hq, pow_two]
    exact mul_dvd_mul (Finset.dvd_prod_of_mem _ (Finset.mem_univ s)) h3
  obtain ⟨r, hr, hqr⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  exact ⟨r, hr.ne_zero, by rw [hq, hqr, mul_comm]⟩
end
end FlatStructure
end
section
open MvPolynomial Matrix Module NCCount
open scoped RealInnerProductSpace
namespace FlatStructure
variable {n : ℕ}
theorem det_refl {b : NCL.EV n} {g : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n} (hg : IsReflIn b g) : (NCL.cmat g).det = -1 := by
  have hbb := cr_ne hg.1
  have h1 : NCL.cmat g = 1 + replicateCol Unit (-(2 / (NCL.cr b.ofLp ⬝ᵥ NCL.cr b.ofLp)) • NCL.cr b.ofLp) * replicateRow Unit (NCL.cr b.ofLp) := by
    ext a i
    have h2 := congrFun (NCL.creflG hg (Pi.single i 1)) a
    rw [mulVec_single_one, dotProduct_single, mul_one] at h2
    rw [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_unique, replicateCol_apply, replicateRow_apply, Matrix.one_apply]
    simp only [Matrix.col_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at h2 ⊢
    rw [h2]; ring
  rw [h1, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul]
  field_simp; ring
section
variable {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} [Fintype W] [Fintype (Refl W)] (D : NCL.Dat (Fin n) W)
theorem J_act (w : W) (x : Fin n → ℂ) : D.J (D.act w x) = D.J x * (D.R w)ᵀ := by
  ext j s
  have h1 := congrFun (D.grad_inv (D.p j) w (fun x => D.inv w x j) x) s
  rw [Matrix.mul_apply]
  refine h1.trans ?_
  rw [D.act_apply, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _
theorem eps_sq (w : W) : (D.R w).det * (D.R w).det = 1 := by
  have := congrArg det (D.R_orth w); rwa [det_mul, det_transpose, det_one] at this
theorem del_act (w : W) (x : Fin n → ℂ) : eval (D.act w x) (del D) = (D.R w).det * eval x (del D) := by
  rw [eval_del, eval_del, J_act, det_mul, det_transpose, mul_comm]
theorem X_act (w : W) (x : Fin n → ℂ) :
    (fun i => eval (D.act w x) (Xv D i)) = (D.R w).det • (D.R w *ᵥ fun i => eval x (Xv D i)) := by
  have h1 : ((D.R w)ᵀ).adjugate = (D.R w).det • D.R w := by
    calc ((D.R w)ᵀ).adjugate = ((D.R w)ᵀ).adjugate * ((D.R w)ᵀ * D.R w) := by rw [D.R_orth, mul_one]
      _ = _ := by rw [← mul_assoc, adjugate_mul, det_transpose, smul_mul_assoc, one_mul]
  funext i
  rw [eval_Xv, J_act, adjugate_mul_distrib, h1, Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Pi.smul_apply, mulVec, dotProduct]
  congr 1
  exact Finset.sum_congr rfl fun t _ => by rw [eval_Xv]
theorem eval_Xi (y : Fin n → ℂ) (q : MvPolynomial (Fin n) ℂ) : eval y (Xi D q) = (fun i => eval y (Xv D i)) ⬝ᵥ NCL.Dat.grad q y := by
  rw [Xi_apply, map_sum, dotProduct]; exact Finset.sum_congr rfl fun s _ => by rw [map_mul]; rfl
theorem Xi_act (w : W) (x : Fin n → ℂ) (q : MvPolynomial (Fin n) ℂ) :
    eval (D.act w x) (Xi D q) = (D.R w).det * eval x (Xi D (NCL.sub (D.R w) q)) := by
  rw [eval_Xi, eval_Xi, X_act, NCL.Dat.grad_sub, smul_dotProduct, smul_eq_mul]
  congr 1
  rw [dotProduct_mulVec, vecMul_transpose]; rfl
noncomputable def uu (i j : Fin n) : MvPolynomial (Fin n) ℂ := ∑ s, pderiv s (D.p i) * Xi D (pderiv s (D.p j))
theorem eval_uu (y : Fin n → ℂ) (i j : Fin n) :
    eval y (uu D i j) = NCL.Dat.grad (D.p i) y ⬝ᵥ (fun s => eval y (Xi D (pderiv s (D.p j)))) := by
  rw [uu, map_sum, dotProduct]; exact Finset.sum_congr rfl fun s _ => by rw [map_mul]; rfl
theorem u_act (w : W) (x : Fin n → ℂ) (i j : Fin n) : eval (D.act w x) (uu D i j) = (D.R w).det * eval x (uu D i j) := by
  have h1 : ∀ s, NCL.sub (D.R w) (pderiv s (D.p j)) = ∑ r, (D.R w s r) • pderiv r (D.p j) := fun s => NCL.pext fun y => by
    rw [NCL.eval_sub, map_sum]
    have := congrFun (D.grad_inv (D.p j) w (fun x => D.inv w x j) y) s
    refine this.trans ?_
    rw [D.act_apply, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun t _ => by rw [smul_eval]; rfl
  have h2 : (fun s => eval (D.act w x) (Xi D (pderiv s (D.p j)))) = (D.R w).det • D.act w (fun s => eval x (Xi D (pderiv s (D.p j)))) := by
    funext s
    rw [Xi_act, h1, map_sum, map_sum, Pi.smul_apply, smul_eq_mul, D.act_apply, mulVec, dotProduct]
    congr 1
    exact Finset.sum_congr rfl fun r _ => by rw [Derivation.map_smul, smul_eval]
  rw [eval_uu, eval_uu, h2, D.grad_inv _ w (fun x => D.inv w x i), dotProduct_smul, D.dot_act, smul_eq_mul]
variable (β : Refl W → NCL.EV n) (hβ : ∀ s, IsReflIn (β s) s.1) (hρ : D.ρ = NCL.matH W)
include hβ hρ in
theorem exists_Gm (hβ1 : ∀ s, ‖β s‖ = 1) (i j : Fin n) : ∃ G : MvPolynomial (Fin n) ℂ, uu D i j = del D * aeval D.p G := by
  obtain ⟨c, hc, hdel⟩ := del_eq β hβ D hρ hβ1
  have h1 : ∀ s, lf (β s) ∣ uu D i j := fun s => alt_dvd (hβ s) fun x => by
    have := u_act D ⟨s.1, s.2.1⟩ x i j
    rw [act_eq D hρ, R_eq D hρ, det_refl (hβ s)] at this
    rw [this]; ring
  have h2 : del D ∣ uu D i j := by
    rw [hdel]; exact (IsUnit.mul_left_dvd ((isUnit_iff_ne_zero.mpr hc).map C)).mpr (prod_dvd β hβ h1)
  obtain ⟨γ, hγ⟩ := h2
  have h3 : ∀ w x, eval (D.act w x) γ = eval x γ := by
    intro w
    have h4 : del D * (NCL.sub (D.R w) γ - γ) = 0 := NCL.pext fun x => by
      have h5 := u_act D w x i j
      rw [hγ, map_mul, map_mul, del_act] at h5
      have h7 : (D.R w).det ≠ 0 := left_ne_zero_of_mul_eq_one (eps_sq D w)
      rw [map_mul, map_sub, NCL.eval_sub, map_zero]
      change eval x (del D) * (eval (D.act w x) γ - eval x γ) = 0
      refine (mul_eq_zero.mp (?_ : (D.R w).det * (eval x (del D) * (eval (D.act w x) γ - eval x γ)) = 0)).resolve_left h7
      linear_combination h5
    have h8 := (mul_eq_zero.mp h4).resolve_left (del_ne D)
    intro x
    have h9 := congrArg (eval x) (sub_eq_zero.mp h8)
    rwa [NCL.eval_sub] at h9
  obtain ⟨q, hq⟩ := D.gen γ h3
  exact ⟨q, by rw [hγ, hq]⟩
theorem wt_lemma (q : MvPolynomial (Fin n) ℂ) (a b : ℕ) (h : ∀ z, (2 : ℂ) ^ a * eval (D.sc 2 z) q = 2 ^ b * eval z q) :
    ∀ m ∈ q.support, a + ∑ k, D.d k * m k = b := by
  intro m hm
  let wt : (Fin n →₀ ℕ) → ℕ := fun m => ∑ k, D.d k * m k
  let g : MvPolynomial (Fin n) ℂ := ∑ m ∈ q.support, monomial m (q.coeff m * ((2 : ℂ) ^ (a + wt m) - 2 ^ b))
  have hg : g = 0 := by
    refine NCL.pext fun z => ?_
    have h1 := h z
    rw [eval_eq', eval_eq', Finset.mul_sum, Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
    rw [map_zero, ← h1]
    simp only [g, map_sum, eval_monomial]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have : ∏ k, D.sc 2 z k ^ m k = 2 ^ wt m * ∏ k, z k ^ m k := by
      simp only [NCL.Dat.sc, mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum, wt]
    rw [this, pow_add]; ring
  have h2 := congrArg (fun q : MvPolynomial (Fin n) ℂ => q.coeff m) hg
  simp [g, AddMonoidAlgebra.coeff_sum, coeff_monomial] at h2
  have h3 : (2 : ℂ) ^ (a + wt m) = 2 ^ b := by
    have h0 := mem_support_iff.mp hm
    exact sub_eq_zero.mp ((h2 h0).resolve_left h0)
  exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h3)
theorem d_le (k : Fin n) : D.d k ≤ D.h := by
  by_cases hk : k = D.last
  · rw [hk, D.d_last]
  · exact (D.d_lt k hk).le
theorem free_last (q : MvPolynomial (Fin n) ℂ) (i j : Fin n)
    (h : ∀ z, (2 : ℂ) ^ (D.h + 2) * eval (D.sc 2 z) q = 2 ^ (D.d i + D.d j) * eval z q) : pderiv D.last q = 0 := by
  refine pderiv_eq_zero_of_notMem_vars fun hv => ?_
  obtain ⟨m, hm, hml⟩ := (mem_vars _).mp hv
  have h1 := wt_lemma D q _ _ h m hm
  have h5 : D.d D.last * m D.last ≤ ∑ k, D.d k * m k := Finset.single_le_sum (f := fun k => D.d k * m k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have h2 : 1 ≤ m D.last := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hml)
  have h3 : D.h * 1 ≤ D.h * m D.last := Nat.mul_le_mul_left _ h2
  have h6 := d_le D i; have h7 := d_le D j
  rw [D.d_last] at h5
  omega
theorem eta_wt (i j : Fin n) (z : Fin n → ℂ) :
    (2 : ℂ) ^ (D.h + 2) * D.eta (D.sc 2 z) i j = 2 ^ (D.d i + D.d j) * D.eta z i j := by
  have h1 := congrFun (congrFun (D.eta_sc 2 z) i) j
  rw [Matrix.smul_apply, smul_eq_mul, mul_diagonal, diagonal_mul] at h1
  rw [h1, pow_add]; ring
theorem eval_etap (z : Fin n → ℂ) (i j : Fin n) : eval z (D.etap i j) = D.eta z i j := congrFun (congrFun (D.ev_etap z) i) j
theorem etap_free (i j : Fin n) : pderiv D.last (D.etap i j) = 0 :=
  free_last D _ i j fun z => by rw [eval_etap, eval_etap]; exact eta_wt D i j z
end
end FlatStructure
end
section
open MvPolynomial Matrix Module NCCount
open scoped RealInnerProductSpace
namespace FlatStructure
variable {n : ℕ}
theorem aux1 {h t dv g m e : ℂ} (h1 : (h * t) * (dv * g) = dv * (m * (t * e))) (ht : t ≠ 0) (hd : dv ≠ 0) : h * g = m * e := by
  refine sub_eq_zero.mp ((mul_eq_zero.mp (?_ : (t * dv) * (h * g - m * e) = 0)).resolve_left (mul_ne_zero ht hd))
  linear_combination h1
theorem aux2 {q r e e' g g' a b : ℂ} (h3 : q * e' = a * b * e) (h4 : q * g' = a * b * g) : q * (r * e' + g') = a * (r * e + g) * b := by
  linear_combination r * h3 + h4
theorem aux3 {q r u u' s : ℂ} (h : q * u' = r * u * r) (hs : s = r * r) : q * u' = s * u := by rw [h, hs]; ring
theorem aux4 {r e g m h : ℂ} (hh : h ≠ 0) (h2 : h * g = m * e) : r * e + g = e * (r + m / h) := by
  field_simp; linear_combination h2
section
variable {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} [Fintype W] [Fintype (Refl W)] (D : NCL.Dat (Fin n) W)
def Nd : ℕ := ∑ i, (D.d i - 1)
def Nx : ℕ := ∑ i ∈ Finset.univ.erase D.last, (D.d i - 1)
theorem Nx_eq : Nx D + D.h = Nd D + 1 := by
  have h1 : (D.d D.last - 1) + Nx D = Nd D := Finset.add_sum_erase Finset.univ (fun i => D.d i - 1) (Finset.mem_univ D.last)
  have h2 := D.h_ge
  rw [D.d_last] at h1
  omega
theorem J_two (x : Fin n → ℂ) : D.J ((2 : ℂ) • x) = diagonal (fun j => (2 : ℂ) ^ (D.d j - 1)) * D.J x := by
  ext j s; rw [D.J_smul, diagonal_mul]
theorem del_hom : (del D).IsHomogeneous (Nd D) := NCL.hom_of_eval fun x => by
  rw [eval_del, eval_del, J_two, det_mul, det_diagonal, Finset.prod_pow_eq_pow_sum]; rfl
theorem Xv_hom (i : Fin n) : (Xv D i).IsHomogeneous (Nx D) := NCL.hom_of_eval fun x => by
  rw [eval_Xv, eval_Xv, J_two, adjugate_mul_distrib, adjugate_diagonal, mul_diagonal, Finset.prod_pow_eq_pow_sum, mul_comm]; rfl
theorem Xi_hom {q : MvPolynomial (Fin n) ℂ} {m : ℕ} (h : q.IsHomogeneous (m + 1)) : (Xi D q).IsHomogeneous (Nx D + m) := by
  rw [Xi_apply]
  exact IsHomogeneous.sum _ _ _ fun s _ => (Xv_hom D s).mul (by simpa using h.pderiv)
theorem uu_hom (i j : Fin n) : (uu D i j).IsHomogeneous ((D.d i - 1) + (Nx D + (D.d j - 2))) :=
  IsHomogeneous.sum _ _ _ fun s _ => ((D.hom i).pderiv).mul (Xi_hom D (by
    have h := (D.hom j).pderiv (i := s)
    have h2 := D.d_ge j
    have h3 : D.d j - 1 = (D.d j - 2) + 1 := by omega
    rwa [h3] at h))
theorem X_v (i : Fin n) : ((D.h : ℂ) * D.P D.v D.last) * eval D.v (Xv D i) = eval D.v (del D) * D.v i := by
  have h1 : D.J D.v *ᵥ D.v = ((D.h : ℂ) * D.P D.v D.last) • (Pi.single D.last 1 : Fin n → ℂ) := by
    funext j
    have h2 := NCL.Dat.euler_eval (D.hom j) D.v
    have h3 := congrFun D.P_v j
    rw [dotProduct_comm] at h2
    refine h2.trans ?_
    change (D.d j : ℂ) * D.P D.v j = _
    by_cases hj : j = D.last
    · rw [hj, D.d_last, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · rw [h3, Pi.smul_apply, Pi.smul_apply, NCL.Dat.e, Pi.single_eq_of_ne hj, smul_zero, smul_zero, mul_zero]
  have h4 : D.J D.v *ᵥ (((D.h : ℂ) * D.P D.v D.last) • (fun i => eval D.v (Xv D i)) - eval D.v (del D) • D.v) = 0 := by
    rw [mulVec_sub, mulVec_smul, mulVec_smul, JX_eval, h1, smul_smul, smul_smul, mul_comm, sub_self]
  have h5 := Matrix.eq_zero_of_mulVec_eq_zero (D.det_J_ne_zero D.v D.v_reg) h4
  exact sub_eq_zero.mp (congrFun h5 i)
theorem Xi_v {q : MvPolynomial (Fin n) ℂ} {m : ℕ} (hq : q.IsHomogeneous m) :
    ((D.h : ℂ) * D.P D.v D.last) * eval D.v (Xi D q) = eval D.v (del D) * (m * eval D.v q) := by
  rw [eval_Xi, ← NCL.Dat.euler_eval hq, dotProduct, dotProduct, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, X_v, mul_assoc]
theorem del_v : eval D.v (del D) ≠ 0 := by rw [eval_del]; exact D.det_J_ne_zero D.v D.v_reg
theorem h_ne : (D.h : ℂ) ≠ 0 := by have := D.h_ge; exact_mod_cast (by omega : D.h ≠ 0)
variable {Γ : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (hΓ : ∀ i j, uu D i j = del D * aeval D.p (Γ i j))
include hΓ in
theorem Gm_wt (i j : Fin n) (z : Fin n → ℂ) :
    (2 : ℂ) ^ (D.h + 2) * eval (D.sc 2 z) (Γ i j) = 2 ^ (D.d i + D.d j) * eval z (Γ i j) := by
  obtain ⟨x, rfl⟩ := D.P_surj z
  rw [← D.P_smul]
  have h0 : del D * (C ((2 : ℂ) ^ (D.h + 2)) * dbl (aeval D.p (Γ i j)) - C ((2 : ℂ) ^ (D.d i + D.d j)) * aeval D.p (Γ i j)) = 0 := NCL.pext fun y => by
    have h1 := congrArg (eval ((2 : ℂ) • y)) (hΓ i j)
    have h2 := congrArg (eval y) (hΓ i j)
    rw [NCL.Dat.hom_eval (uu_hom D i j), map_mul, NCL.Dat.hom_eval (del_hom D)] at h1
    rw [map_mul] at h2
    rw [map_mul, map_sub, map_mul, map_mul, eval_C, eval_C, eval_dbl, map_zero]
    have h3 : (2 : ℂ) ^ (D.h + 2) * 2 ^ ((D.d i - 1) + (Nx D + (D.d j - 2))) = 2 ^ (Nd D) * 2 ^ (D.d i + D.d j) := by
      rw [← pow_add, ← pow_add]; congr 1
      have := Nx_eq D; have := D.d_ge i; have := D.d_ge j; omega
    refine (mul_eq_zero.mp (?_ : (2 : ℂ) ^ (Nd D) * _ = 0)).resolve_left (pow_ne_zero _ two_ne_zero)
    rw [h2] at h1
    linear_combination (-(2 : ℂ) ^ (D.h + 2)) * h1 + (eval y (del D) * eval y (aeval D.p (Γ i j))) * h3
  have h4 := congrArg (eval x) ((mul_eq_zero.mp h0).resolve_left (del_ne D))
  rw [map_sub, map_mul, map_mul, eval_C, eval_C, eval_dbl, map_zero, NCL.eval_aeval, NCL.eval_aeval] at h4
  exact sub_eq_zero.mp h4
include hΓ in
theorem Gm_free (i j : Fin n) : pderiv D.last (Γ i j) = 0 := free_last D _ i j (Gm_wt D hΓ i j)
theorem uu_v (i j : Fin n) :
    ((D.h : ℂ) * D.P D.v D.last) * eval D.v (uu D i j) = eval D.v (del D) * (((D.d j - 1 : ℕ) : ℂ) * D.B (D.P D.v) i j) := by
  have h0 : D.B (D.P D.v) i j = ∑ s, eval D.v (pderiv s (D.p i)) * eval D.v (pderiv s (D.p j)) := by
    rw [D.B_P, Matrix.mul_apply]; rfl
  rw [h0, uu, map_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h2 := Xi_v D ((D.hom j).pderiv (i := s))
  rw [map_mul]
  generalize eval D.v (Xi D (pderiv s (D.p j))) = a1 at *
  generalize eval D.v (pderiv s (D.p i)) = a2 at *
  generalize eval D.v (pderiv s (D.p j)) = a3 at *
  generalize eval D.v (del D) = a4 at *
  generalize (D.h : ℂ) * D.P D.v D.last = a5 at *
  generalize ((D.d j - 1 : ℕ) : ℂ) = a6 at *
  linear_combination a2 * h2
omit [Fintype (Refl W)] in
theorem B_v (i j : Fin n) : D.B (D.P D.v) i j = D.P D.v D.last * D.eta 0 i j := by
  have h4 := D.B_line 0 (D.P D.v D.last)
  rw [zero_add, D.B_zero, zero_add, ← D.P_v] at h4
  rw [h4, Matrix.smul_apply, smul_eq_mul]
include hΓ in
theorem Gm_v (i j : Fin n) : (D.h : ℂ) * eval (D.P D.v) (Γ i j) = ((D.d j - 1 : ℕ) : ℂ) * D.eta 0 i j := by
  have h1 := uu_v D i j
  have h2 : eval D.v (uu D i j) = eval D.v (del D) * eval (D.P D.v) (Γ i j) := by
    rw [hΓ, map_mul, NCL.eval_aeval]; rfl
  rw [B_v, h2] at h1
  exact aux1 h1 D.det_eta_ne.2 (del_v D)
noncomputable def Mr (Γ : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) (r : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ) :=
  Matrix.of fun i j => C (r : ℂ) * D.etap i j + Γ i j
omit [Fintype (Refl W)] in
theorem Mr_app (Γ : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) (r : ℕ) (i j : Fin n) : Mr D Γ r i j = C (r : ℂ) * D.etap i j + Γ i j := by
  rw [Mr, Matrix.of_apply]
omit [Fintype (Refl W)] in
theorem Mr_ev (z : Fin n → ℂ) (r : ℕ) (i j : Fin n) : (eval z).mapMatrix (Mr D Γ r) i j = (r : ℂ) * D.eta z i j + eval z (Γ i j) := by
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Mr_app, map_add, map_mul, eval_C]
  have h : eval z (D.etap i j) = D.eta z i j := congrFun (congrFun (D.ev_etap z) i) j
  rw [h]
include hΓ in
theorem Mr_free (r : ℕ) (i j : Fin n) : pderiv D.last (Mr D Γ r i j) = 0 := by
  rw [Mr_app, map_add, pderiv_C_mul, etap_free, Gm_free D hΓ, mul_zero, add_zero]
include hΓ in
theorem Mr_ne (r : ℕ) : eval (D.P D.v) (Mr D Γ r).det ≠ 0 := by
  have h1 : (eval (D.P D.v)).mapMatrix (Mr D Γ r) = D.eta 0 * diagonal (fun j => (r : ℂ) + ((D.d j - 1 : ℕ) : ℂ) / D.h) := by
    ext i j
    rw [mul_diagonal, Mr_ev]
    have h2 := Gm_v D hΓ i j
    have h3 : D.eta (D.P D.v) = D.eta 0 := by
      have := D.eta_line 0 (D.P D.v D.last)
      rwa [zero_add, ← D.P_v] at this
    rw [h3]
    exact aux4 (h_ne D) h2
  rw [RingHom.map_det, h1, det_mul, det_diagonal]
  refine mul_ne_zero D.det_eta_ne.1 (Finset.prod_ne_zero_iff.mpr fun j _ h0 => ?_)
  have h5 := congrArg (· * (D.h : ℂ)) h0
  simp only [add_mul, div_mul_cancel₀ _ (h_ne D), zero_mul] at h5
  have h6 : r * D.h + (D.d j - 1) = 0 := by exact_mod_cast h5
  have := D.d_ge j
  omega
include hΓ in
theorem Mr_det (r : ℕ) : ∃ c : ℂ, c ≠ 0 ∧ (Mr D Γ r).det = C c := by
  have h1 : ∀ z, (2 : ℂ) ^ (n * (D.h + 2)) * eval (D.sc 2 z) (Mr D Γ r).det = 2 ^ (2 * ∑ k, D.d k) * eval z (Mr D Γ r).det := fun z => by
    have h2 : (2 : ℂ) ^ (D.h + 2) • (eval (D.sc 2 z)).mapMatrix (Mr D Γ r) =
        diagonal (fun k => (2 : ℂ) ^ D.d k) * (eval z).mapMatrix (Mr D Γ r) * diagonal (fun k => (2 : ℂ) ^ D.d k) := by
      ext i j
      rw [Matrix.smul_apply, mul_diagonal, diagonal_mul, smul_eq_mul, Mr_ev, Mr_ev]
      have h3 := eta_wt D i j z
      have h4 := Gm_wt D hΓ i j z
      rw [pow_add (2 : ℂ) (D.d i)] at h3 h4
      exact aux2 h3 h4
    have h5 := congrArg det h2
    rw [det_smul, Fintype.card_fin, det_mul, det_mul, det_diagonal, Finset.prod_pow_eq_pow_sum, ← RingHom.map_det (eval (D.sc 2 z)) (Mr D Γ r), ← RingHom.map_det (eval z) (Mr D Γ r)] at h5
    rw [← pow_mul, mul_comm (D.h + 2)] at h5
    exact aux3 h5 (by rw [two_mul, pow_add])
  have h6 := wt_lemma D _ _ _ h1
  have h7 : ∀ m ∈ (Mr D Γ r).det.support, m = 0 := fun m hm => by
    have h8 := h6 m hm
    have h9 := D.d_sum
    rw [Fintype.card_fin] at h9
    have h10 : ∑ k, D.d k * m k = 0 := by omega
    ext k
    have h11 := Finset.sum_eq_zero_iff.mp h10 k (Finset.mem_univ k)
    have := D.d_ge k
    exact (mul_eq_zero.mp h11).resolve_left (by omega)
  have h12 : (Mr D Γ r).det = C ((Mr D Γ r).det.coeff 0) := by
    classical
    ext m
    rw [coeff_C]
    split_ifs with hm
    · rw [hm]
    · by_contra h13
      exact hm (h7 m (mem_support_iff.mpr h13)).symm
  refine ⟨_, fun h0 => Mr_ne D hΓ r ?_, h12⟩
  rw [h12, h0, map_zero, map_zero]
end
end FlatStructure
end
section
open MvPolynomial Matrix Module NCCount
open scoped RealInnerProductSpace
namespace FlatStructure
variable {n : ℕ}
section
variable {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} [Fintype W] [Fintype (Refl W)] (D : NCL.Dat (Fin n) W)
noncomputable def Lam (Γ : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) : (Fin n → MvPolynomial (Fin n) ℂ) →ₗ[ℂ] (Fin n → MvPolynomial (Fin n) ℂ) where
  toFun a := fun i => ∑ j, (D.Bp i j * pderiv D.last (a j) + Γ i j * a j)
  map_add' a b := by
    funext i
    simp only [Pi.add_apply, map_add, mul_add]
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  map_smul' c a := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, Derivation.map_smul, Finset.smul_sum, smul_add, mul_smul_comm]
omit [Fintype (Refl W)] in
theorem Lam_apply (Γ : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) (a : Fin n → MvPolynomial (Fin n) ℂ) (i : Fin n) :
    Lam D Γ a i = ∑ j, (D.Bp i j * pderiv D.last (a j) + Γ i j * a j) := rfl
variable {Γ : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (hΓ : ∀ i j, uu D i j = del D * aeval D.p (Γ i j))
include hΓ in
theorem solve (r : ℕ) (β : Fin n → MvPolynomial (Fin n) ℂ) (hβ : ∀ i, pderiv D.last (β i) = 0) :
    ∃ α : Fin n → MvPolynomial (Fin n) ℂ, (∀ i, pderiv D.last (α i) = 0) ∧ Mr D Γ r *ᵥ α = β := by
  obtain ⟨c, hc, hdet⟩ := Mr_det D hΓ r
  have hM : Mr D Γ r *ᵥ ((C c⁻¹ : MvPolynomial (Fin n) ℂ) • ((Mr D Γ r).adjugate *ᵥ β)) = β := by
    rw [mulVec_smul, mulVec_mulVec, mul_adjugate, hdet, smul_mulVec, one_mulVec, smul_smul, ← map_mul, inv_mul_cancel₀ hc, map_one, one_smul]
  refine ⟨_, ?_, hM⟩
  generalize (C c⁻¹ : MvPolynomial (Fin n) ℂ) • ((Mr D Γ r).adjugate *ᵥ β) = α at hM ⊢
  have h1 : Mr D Γ r *ᵥ (fun i => pderiv D.last (α i)) = 0 := by
    funext i
    have h2 := congrArg (pderiv D.last) (congrFun hM i)
    rw [hβ, mulVec, dotProduct, map_sum] at h2
    rw [mulVec, dotProduct, Pi.zero_apply, ← h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.leibniz, Mr_free D hΓ, smul_zero, add_zero, smul_eq_mul]
  have h3 := Matrix.eq_zero_of_mulVec_eq_zero (by rw [hdet]; exact C_ne_zero.mpr hc) h1
  exact fun i => congrFun h3 i
theorem det_ne : (Jac D.p).det ≠ 0 := del_ne D
attribute [local irreducible] del Xv Xi
theorem uu_def (i j : Fin n) : uu D i j = ∑ s, pderiv s (D.p i) * Xi D (pderiv s (D.p j)) := by rw [uu]
noncomputable def FF (a : Fin n → MvPolynomial (Fin n) ℂ) (s : Fin n) : MvPolynomial (Fin n) ℂ := ∑ j, aeval D.p (a j) * pderiv s (D.p j)
omit [Fintype (Refl W)] in
theorem FF_act (a : Fin n → MvPolynomial (Fin n) ℂ) (w : W) (x : Fin n → ℂ) (s : Fin n) :
    eval (D.act w x) (FF D a s) = ∑ r, D.R w s r * eval x (FF D a r) := by
  have h1 : ∀ j, eval (D.act w x) (pderiv s (D.p j)) = ∑ r, D.R w s r * eval x (pderiv r (D.p j)) := fun j => by
    refine (congrFun (D.grad_inv (D.p j) w (fun x => D.inv w x j) x) s).trans ?_
    rw [D.act_apply]; rfl
  have h2 : (fun i => eval (D.act w x) (D.p i)) = fun i => eval x (D.p i) := D.P_act w x
  simp only [FF, map_sum, map_mul, NCL.eval_aeval, h1, h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by ring
end
end FlatStructure
end
section
open MvPolynomial Matrix Module NCCount
open scoped RealInnerProductSpace
namespace FlatStructure
variable {n : ℕ}
theorem dot_refl {b : NCL.EV n} {g : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n} (hb : IsReflIn b g) (u : Fin n → ℂ) :
    NCL.cr b.ofLp ⬝ᵥ (NCL.cmat g *ᵥ u) = -(NCL.cr b.ofLp ⬝ᵥ u) := by
  rw [NCL.creflG hb, dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ (cr_ne hb.1)]; ring
theorem eval_pair (b : NCL.EV n) (f : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    eval x (pair b f) = NCL.cr b.ofLp ⬝ᵥ fun i => eval x (f i) := by
  rw [pair, map_sum, dotProduct]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul, eval_C]; rfl
section
variable {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} [Fintype W] [Fintype (Refl W)] (D : NCL.Dat (Fin n) W)
attribute [local irreducible] del Xv Xi
variable (β : Refl W → NCL.EV n) (hβ : ∀ s, IsReflIn (β s) s.1) (hρ : D.ρ = NCL.matH W)
include hβ hρ in
theorem card_refl (hβ1 : ∀ s, ‖β s‖ = 1) : Fintype.card (Refl W) = Nd D := by
  obtain ⟨c, -, h⟩ := del_eq β hβ D hρ hβ1
  have h1 : (C c * ∏ s, lf (β s)).IsHomogeneous (0 + ∑ s : Refl W, 1) := (isHomogeneous_C _ c).mul (IsHomogeneous.prod _ _ _ fun s _ => lf_hom (β s))
  rw [← h] at h1
  rw [(del_hom D).inj_right h1 (del_ne D)]; simp
end
end FlatStructure
end
section
open MvPolynomial Matrix Module NCCount
open scoped RealInnerProductSpace
namespace FlatStructure
variable {n : ℕ}
end FlatStructure
end
namespace FlatStructure
end FlatStructure
