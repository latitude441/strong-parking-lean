/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FlatStructure.StarProduct

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The equation `∂_u g = c u ⋆ g` for the gradient fields

Notation. W is a finite irreducible reflection group on R^n, N the number of its reflections, h its Coxeter number, p_1, .., p_n basic invariants of the degrees d_1, .., d_n, p_n the one of degree h. J is the matrix of the gradients of the p_i, delta = det J, B the matrix of polynomials with J J^T = B(p), eta the derivative of B
along the last coordinate. For a reflection s let beta_s be a unit normal of its mirror and b_s(x) = beta_s . x. For x on no mirror, u * v = sum over s of 2 (beta_s . u)(beta_s . v)/b_s(x) beta_s. X = adj(J) e_n, and Xi = sum of X_s d/dx_s, so Xi(q(p)) = delta (dq/dy_n)(p). The weight of the coordinate y_i is d_i.

## Hand proof

(1) A differential equation. Let f_i be polynomials in one variable t with a t f_i' = a k_i f_i - sum of A_il f_l, a(0) not 0 and A(0) = a(0) diag(l_i), and let no k_i - l_i be a natural number. Then f = 0: compare the coefficients of the lowest power of t (ode_zero).
(2) uniq_ode. Let w_i be polynomials of the weights (d_i - 1) + (o - 1) - d_j with det B dw/dy_n = (Gamma^T + c C^T) adj(B) w, h c = o - 1. On the curve (t^(d_1) y_1, .., t^(d_(n-1)) y_(n-1), y_n) this is an equation as in (1) with k_i - l_i = -d_j. So w = 0.
(3) Let Xi_j be the derivation delta d/dp_j, and Y_j its field. A derivation that is 0 on each p_i is 0. So delta (Xi Xi_j - Xi_j Xi) = Xi(delta) Xi_j - Xi_j(delta) Xi (Xj_comm).
(4) Xi_g. Let g = J^T a(p) with B da/dy_n + Gamma a = c C a. Then J Xi(g) = delta (B da/dy_n + Gamma a)(p) = c J (X * g), so Xi(g) = c X * g off the mirrors.
(5) V_j = Xi_j(g) - c Y_j * g is a polynomial field, because b_s divides beta_s . g. By (3), (4) and the associativity X * (Y_j * g) = Y_j * (X * g): delta Xi(V_j) - Xi(delta) V_j = c delta X * V_j.
(6) grad p_i . V_j is alternating, so it is delta w_i(p). By (5) the w_i satisfy the equation of (2). So w = 0 and V_j = 0.
(7) Off the mirrors the Y_j are a basis. So d_u g = c u * g for each u (dunkl_all).

## Fidelity statement

dunkl_all: for each vector a of polynomials with a_j of the weight o - d_j, h c = o - 1 and B da/dy_n + Gamma a = c C a, the field g = J^T a(p) has d_u g = c u * g at each x on no mirror. The associativity of the product is a hypothesis here (hass); the module Associativity proves it.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
open MvPolynomial Matrix Module NCCount
open scoped RealInnerProductSpace
namespace FlatStructure
namespace Star
variable {n : ℕ}
theorem ev_sum {ι : Type*} (x : ℂ) (s : Finset ι) (f : ι → Polynomial ℂ) : (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s
theorem ode_zero (f : Fin n → Polynomial ℂ) (a : Polynomial ℂ) (A : Fin n → Fin n → Polynomial ℂ) (κ lam : Fin n → ℂ)
    (ha : a.eval 0 ≠ 0) (hA : ∀ i l, (A i l).eval 0 = if l = i then lam i * a.eval 0 else 0)
    (h : ∀ i, a * (Polynomial.X * Polynomial.derivative (f i)) = a * (Polynomial.C (κ i) * f i) - ∑ l, A i l * f l)
    (hk : ∀ i (k : ℕ), κ i - lam i ≠ k) : ∀ i, f i = 0 := by
  have key : ∀ N : ℕ, ∀ i, (Polynomial.X : Polynomial ℂ) ^ N ∣ f i := by
    intro N
    induction N with
    | zero => intro i; rw [pow_zero]; exact one_dvd _
    | succ N ih =>
      choose φ hφ using ih
      have h1 : ∀ i, a * (Polynomial.C (N : ℂ) * φ i + Polynomial.X * Polynomial.derivative (φ i)) =
          a * (Polynomial.C (κ i) * φ i) - ∑ l, A i l * φ l := fun i => by
        have h2 := h i
        have h3 : Polynomial.X * Polynomial.derivative (f i) =
            Polynomial.X ^ N * (Polynomial.C (N : ℂ) * φ i + Polynomial.X * Polynomial.derivative (φ i)) := by
          rw [hφ i, Polynomial.derivative_mul, Polynomial.derivative_X_pow]
          rcases N with _ | N
          · simp
          · rw [Nat.add_sub_cancel, pow_succ]; ring
        have h4 : ∑ l, A i l * f l = Polynomial.X ^ N * ∑ l, A i l * φ l := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by rw [hφ l]; ring
        have h5 : f i = Polynomial.X ^ N * φ i := hφ i
        rw [h3, h4, h5] at h2
        refine mul_left_cancel₀ (pow_ne_zero N Polynomial.X_ne_zero) ?_
        linear_combination h2
      intro i
      have h5 := congrArg (Polynomial.eval 0) (h1 i)
      have h6 : (φ i).eval 0 = 0 := by
        simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, zero_mul, add_zero,
          ev_sum, hA, ite_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h5
        have h7 : a.eval 0 * ((κ i - lam i - N) * (φ i).eval 0) = 0 := by linear_combination -h5
        rcases mul_eq_zero.mp h7 with h8 | h8
        · exact absurd h8 ha
        · exact (mul_eq_zero.mp h8).resolve_left (sub_ne_zero.mpr (hk i N))
      rw [← Polynomial.coeff_zero_eq_eval_zero] at h6
      obtain ⟨ψ, hψ⟩ := Polynomial.X_dvd_iff.mpr h6
      exact ⟨ψ, by rw [hφ i, hψ, pow_succ]; ring⟩
  intro i
  by_contra h0
  have h1 := Polynomial.natDegree_le_of_dvd (key ((f i).natDegree + 1) i) h0
  rw [Polynomial.natDegree_X_pow] at h1
  omega
section
variable {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} [Fintype W] [Fintype (Refl W)] (D : NCL.Dat (Fin n) W)
theorem coeff_X_pderiv (i : Fin n) (q : MvPolynomial (Fin n) ℂ) (m : Fin n →₀ ℕ) :
    (X i * pderiv i q).coeff m = (m i : ℂ) * q.coeff m := by
  classical
  refine MvPolynomial.induction_on' (P := fun q => (X i * pderiv i q).coeff m = (m i : ℂ) * q.coeff m) q
    (fun u a => ?_) (fun p q hp hq => ?_)
  · rw [X_mul_pderiv_monomial, nsmul_eq_mul, ← map_natCast (C : ℂ →+* MvPolynomial (Fin n) ℂ), coeff_C_mul, coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [mul_zero, mul_zero]
  · have e : ∀ r r' : MvPolynomial (Fin n) ℂ, (r + r').coeff m = r.coeff m + r'.coeff m := fun r r' => by simp
    rw [map_add, mul_add, e, e, hp, hq, mul_add]
theorem free_line {q : MvPolynomial (Fin n) ℂ} (h : pderiv D.last q = 0) (z : Fin n → ℂ) (s : ℂ) : eval (z + s • D.e) q = eval z q := by
  rw [eval_eq', eval_eq']
  refine Finset.sum_congr rfl fun m hm => ?_
  have h1 := coeff_X_pderiv D.last q m
  rw [h, mul_zero] at h1
  have h2 : m D.last = 0 := by
    have h3 : (m D.last : ℂ) * q.coeff m = 0 := by rw [← h1]; simp
    exact_mod_cast (mul_eq_zero.mp h3).resolve_right (mem_support_iff.mp hm)
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i = D.last
  · rw [hi, h2, pow_zero, pow_zero]
  · rw [Pi.add_apply, Pi.smul_apply, NCL.Dat.e, Pi.single_eq_of_ne hi, smul_zero, add_zero]
noncomputable def th (y : Fin n → ℂ) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Polynomial ℂ :=
  aeval fun l => if l = D.last then Polynomial.C (y l) else Polynomial.C (y l) * Polynomial.X ^ D.d l
theorem th_X (y : Fin n → ℂ) (l : Fin n) :
    th D y (X l) = if l = D.last then Polynomial.C (y l) else Polynomial.C (y l) * Polynomial.X ^ D.d l := aeval_X _ _
theorem th_C (y : Fin n → ℂ) (c : ℂ) : th D y (C c) = Polynomial.C c := by rw [th, aeval_C]; rfl
theorem th_eul (y : Fin n → ℂ) (q : MvPolynomial (Fin n) ℂ) :
    Polynomial.X * Polynomial.derivative (th D y q) + Polynomial.C (D.h * y D.last) * th D y (pderiv D.last q) = th D y (eul D q) := by
  refine MvPolynomial.induction_on (motive := fun q => Polynomial.X * Polynomial.derivative (th D y q) +
    Polynomial.C (D.h * y D.last) * th D y (pderiv D.last q) = th D y (eul D q)) q (fun a => ?_) (fun p q hp hq => ?_) (fun p l hp => ?_)
  · rw [th_C, Polynomial.derivative_C, pderiv_C, derivation_C, map_zero, mul_zero, mul_zero, add_zero]
  · simp only [map_add]
    linear_combination hp + hq
  · have hX : Polynomial.X * Polynomial.derivative (th D y (X l)) + Polynomial.C (D.h * y D.last) * th D y (pderiv D.last (X l)) =
        th D y (eul D (X l)) := by
      have e1 : th D y (eul D (X l)) = Polynomial.C (D.d l : ℂ) * th D y (X l) := by rw [eul_X, map_mul, th_C]
      rw [e1, th_X]
      by_cases hl : l = D.last
      · rw [ite_eq_left hl, hl, pderiv_X_self, map_one, Polynomial.derivative_C, D.d_last, mul_zero, zero_add, mul_one, Polynomial.C_mul]
      · rw [ite_eq_right hl, pderiv_X_of_ne hl, map_zero, mul_zero, add_zero, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
        obtain ⟨k, hk⟩ : ∃ k, D.d l = k + 1 := ⟨D.d l - 1, by have := D.d_ge l; omega⟩
        rw [hk, Nat.add_sub_cancel, pow_succ]; ring
    have e1 : th D y (p * X l) = th D y p * th D y (X l) := map_mul _ _ _
    have e2 : th D y (pderiv D.last (p * X l)) = th D y p * th D y (pderiv D.last (X l)) + th D y (X l) * th D y (pderiv D.last p) := by
      rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
    have e3 : th D y (eul D (p * X l)) = th D y p * th D y (eul D (X l)) + th D y (X l) * th D y (eul D p) := by
      rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
    rw [e1, e2, e3, Polynomial.derivative_mul]
    linear_combination (th D y (X l)) * hp + (th D y p) * hX
theorem th_zero (y : Fin n → ℂ) (q : MvPolynomial (Fin n) ℂ) : (th D y q).eval 0 = eval (y D.last • D.e) q := by
  have h : (Polynomial.evalRingHom (0 : ℂ)).comp (th D y : MvPolynomial (Fin n) ℂ →+* Polynomial ℂ) = eval (y D.last • D.e) :=
    MvPolynomial.ringHom_ext (fun c => by
      show Polynomial.eval 0 (th D y (C c)) = _
      rw [th_C, Polynomial.eval_C, eval_C]) fun l => by
      show Polynomial.eval 0 (th D y (X l)) = _
      rw [th_X, eval_X, Pi.smul_apply, NCL.Dat.e]
      by_cases hl : l = D.last
      · rw [ite_eq_left hl, hl, Pi.single_eq_same, Polynomial.eval_C, smul_eq_mul, mul_one]
      · have := D.d_ge l
        rw [ite_eq_right hl, Pi.single_eq_of_ne hl, smul_zero, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega), mul_zero]
  exact RingHom.congr_fun h q
theorem th_one (y : Fin n → ℂ) (q : MvPolynomial (Fin n) ℂ) : (th D y q).eval 1 = eval y q := by
  have h : (Polynomial.evalRingHom (1 : ℂ)).comp (th D y : MvPolynomial (Fin n) ℂ →+* Polynomial ℂ) = eval y :=
    MvPolynomial.ringHom_ext (fun c => by
      show Polynomial.eval 1 (th D y (C c)) = _
      rw [th_C, Polynomial.eval_C, eval_C]) fun l => by
      show Polynomial.eval 1 (th D y (X l)) = _
      rw [th_X, eval_X]
      split_ifs
      · rw [Polynomial.eval_C]
      · rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one, Polynomial.eval_C]
  exact RingHom.congr_fun h q
noncomputable def Bm : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ) := Matrix.of D.Bp
theorem Bm_ev (z : Fin n → ℂ) : (eval z).mapMatrix (Bm D) = D.B z := rfl
theorem Bm_det (z : Fin n → ℂ) : eval z (Bm D).det = (D.B z).det := by rw [RingHom.map_det, Bm_ev]
theorem Bm_adj (z : Fin n → ℂ) (i j : Fin n) : eval z ((Bm D).adjugate i j) = (D.B z).adjugate i j := by
  have h := congrFun (congrFun (RingHom.map_adjugate (eval z) (Bm D)) i) j
  rw [Bm_ev] at h; exact h
theorem B_e (r : ℂ) : D.B (r • D.e) = r • D.eta 0 := by
  have h := D.B_line 0 r
  rwa [zero_add, D.B_zero, zero_add] at h
theorem uniq_ode {Γ Cm : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (hΓW : WM D Γ (fun j => ((D.d j : ℂ) - 1) / D.h))
    (hC : WM D Cm (fun _ => 1)) (c ω : ℂ) (hc : (D.h : ℂ) * c = ω - 1) (j : Fin n) (w : Fin n → MvPolynomial (Fin n) ℂ)
    (hw : ∀ i, WH D (w i) ((D.d i : ℂ) - 1 + (ω - 1) - D.d j))
    (hode : ∀ i, (Bm D).det * pderiv D.last (w i) = ∑ l, (Γ l i + C c * Cm l i) * ((Bm D).adjugate *ᵥ w) l) : ∀ i, w i = 0 := by
  have hh := h_ne D
  have key : ∀ y : Fin n → ℂ, y D.last ≠ 0 → ∀ i, th D y (w i) = 0 := fun y hy => by
    refine ode_zero (fun i => th D y (w i)) (th D y (Bm D).det)
      (fun i m => Polynomial.C (D.h * y D.last) * ∑ l, th D y (Γ l i + C c * Cm l i) * th D y ((Bm D).adjugate l m))
      (fun i => (D.d i : ℂ) - 1 + (ω - 1) - D.d j) (fun i => (D.d i : ℂ) - 1 + (ω - 1)) ?_ (fun i m => ?_) (fun i => ?_) (fun i k hk => ?_)
    · rw [th_zero, Bm_det, B_e, det_smul]
      exact mul_ne_zero (pow_ne_zero _ hy) D.det_eta_ne.1
    · have e1 : ∀ l, (th D y (Γ l i + C c * Cm l i)).eval 0 = D.eta 0 l i * (((D.d i : ℂ) - 1) / D.h + c) := fun l => by
        have h1 := free_line D (hΓW.fr l i) 0
        have h2 := free_line D (hC.fr l i) 0
        have h3 := hΓW.ev l i
        have h4 := hC.ev l i
        have h5 := h1 (D.P D.v D.last)
        have h6 := h2 (D.P D.v D.last)
        rw [zero_add, ← D.P_v, h3] at h5
        rw [zero_add, ← D.P_v, h4] at h6
        have h7 := h1 (y D.last)
        have h8 := h2 (y D.last)
        rw [zero_add] at h7 h8
        rw [th_zero, map_add, map_mul, eval_C, h7, h8, ← h5, ← h6]; ring
      have e2 : ∀ l, (th D y ((Bm D).adjugate l m)).eval 0 = (D.B (y D.last • D.e)).adjugate l m := fun l => by rw [th_zero, Bm_adj]
      have e3 : ∑ l, D.B (y D.last • D.e) l i * (D.B (y D.last • D.e)).adjugate l m = if m = i then (D.B (y D.last • D.e)).det else 0 := by
        have h1 := congrFun (congrFun (mul_adjugate (D.B (y D.last • D.e))) i) m
        rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at h1
        have h2 : ∀ l, D.B (y D.last • D.e) l i = D.B (y D.last • D.e) i l := fun l => congrFun (congrFun (D.B_symm (y D.last • D.e)) i) l
        simp only [h2, h1, eq_comm]
      show (Polynomial.C (D.h * y D.last) * ∑ l, th D y (Γ l i + C c * Cm l i) * th D y ((Bm D).adjugate l m)).eval 0 = _
      rw [th_zero, Bm_det, Polynomial.eval_mul, Polynomial.eval_C, ev_sum]
      simp only [Polynomial.eval_mul, e1, e2]
      have e4 : (D.h : ℂ) * y D.last * ∑ l, D.eta 0 l i * (((D.d i : ℂ) - 1) / D.h + c) * (D.B (y D.last • D.e)).adjugate l m =
          ((D.d i : ℂ) - 1 + D.h * c) * ∑ l, D.B (y D.last • D.e) l i * (D.B (y D.last • D.e)).adjugate l m := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        have h1 : D.B (y D.last • D.e) l i = y D.last * D.eta 0 l i := by rw [B_e, Matrix.smul_apply, smul_eq_mul]
        rw [h1]
        field_simp
      rw [e4, e3, hc, mul_ite, mul_zero]
    · have h1 := th_eul D y (w i)
      have h2 : eul D (w i) = C ((D.d i : ℂ) - 1 + (ω - 1) - D.d j) * w i := hw i
      have h3 := congrArg (th D y) (hode i)
      rw [map_mul, map_sum] at h3
      have h2' : th D y (eul D (w i)) = Polynomial.C ((D.d i : ℂ) - 1 + (ω - 1) - D.d j) * th D y (w i) := by rw [h2, map_mul, th_C]
      rw [h2'] at h1
      have h4 : ∑ m, (Polynomial.C (D.h * y D.last) * ∑ l, th D y (Γ l i + C c * Cm l i) * th D y ((Bm D).adjugate l m)) * th D y (w m) =
          Polynomial.C (D.h * y D.last) * (th D y (Bm D).det * th D y (pderiv D.last (w i))) := by
        rw [h3, Finset.mul_sum]
        simp only [Finset.mul_sum, Finset.sum_mul, map_mul, mulVec, dotProduct, map_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
      show _ = th D y (Bm D).det * (Polynomial.C ((D.d i : ℂ) - 1 + (ω - 1) - D.d j) * th D y (w i)) - _
      rw [h4]
      linear_combination (th D y (Bm D).det) * h1
    · have h1 : (k : ℂ) + D.d j = 0 := by linear_combination -hk
      have h2 : k + D.d j = 0 := by exact_mod_cast h1
      have := D.d_ge j
      omega
  intro i
  have h1 : X D.last * w i = 0 := NCL.pext fun y => by
    rw [map_mul, eval_X, map_zero]
    by_cases hy : y D.last = 0
    · rw [hy, zero_mul]
    · rw [← th_one D y (w i), key y hy i, Polynomial.eval_zero, mul_zero]
  exact (mul_eq_zero.mp h1).resolve_left (X_ne_zero _)
end
end Star
end FlatStructure
end

section
open MvPolynomial Matrix Module NCCount
open scoped RealInnerProductSpace
namespace FlatStructure
namespace Star
variable {n : ℕ}
theorem der_sum_apply (φ : Fin n → MvPolynomial (Fin n) ℂ) (q : MvPolynomial (Fin n) ℂ) :
    (∑ s, φ s • (pderiv s : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ))) q = ∑ s, φ s * pderiv s q := by
  have h := congrArg (fun φ : MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ => φ q)
    (Derivation.coe_sum_linearMap (Finset.univ : Finset (Fin n)) fun s => φ s • (pderiv s : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ)))
  simp only [LinearMap.sum_apply] at h
  exact h
theorem der_repr (K : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ)) (f : MvPolynomial (Fin n) ℂ) :
    K f = ∑ s, K (X s) * pderiv s f := by
  have h : K = ∑ s, K (X s) • (pderiv s : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ)) := derivation_ext fun i => by
    rw [der_sum_apply, Finset.sum_eq_single i]
    · rw [pderiv_X_self, mul_one]
    · intro b _ hb; rw [pderiv_X_of_ne (Ne.symm hb), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h1 := DFunLike.congr_fun h f
  rwa [der_sum_apply] at h1
theorem der_C_mul (K : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ)) (c : ℂ) (q : MvPolynomial (Fin n) ℂ) :
    K (C c * q) = C c * K q := by
  rw [Derivation.leibniz, derivation_C, smul_zero, add_zero, smul_eq_mul]
theorem der_mul_C (K : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ)) (c : ℂ) (q : MvPolynomial (Fin n) ℂ) :
    K (q * C c) = K q * C c := by
  rw [mul_comm, der_C_mul, mul_comm]
theorem der_pair (K : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ)) (b : NCL.EV n) (f : Fin n → MvPolynomial (Fin n) ℂ) :
    K (pair b f) = pair b (fun i => K (f i)) := by
  rw [pair, pair, map_sum]; exact Finset.sum_congr rfl fun i _ => der_C_mul K _ _
section
variable {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} [Fintype W] [Fintype (Refl W)] (D : NCL.Dat (Fin n) W)
noncomputable def Yv (j i : Fin n) : MvPolynomial (Fin n) ℂ := (Jac D.p).adjugate i j
noncomputable def Xj (j : Fin n) : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ) := ∑ s, Yv D j s • pderiv s
theorem Xj_apply (j : Fin n) (q : MvPolynomial (Fin n) ℂ) : Xj D j q = ∑ s, Yv D j s * pderiv s q := der_sum_apply _ _
theorem Xi_eq : Xi D = Xj D D.last := rfl
theorem Xj_p (j i : Fin n) : Xj D j (D.p i) = if i = j then del D else 0 := by
  have h := congrFun (congrFun (mul_adjugate (Jac D.p)) i) j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at h
  rw [Xj_apply, del, ← h]
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _
theorem der_zero (K : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ)) (h : ∀ i, K (D.p i) = 0) (f : MvPolynomial (Fin n) ℂ) :
    K f = 0 := by
  have h1 : Jac D.p *ᵥ (fun s => K (X s)) = 0 := funext fun i => by
    rw [mulVec, dotProduct, Pi.zero_apply, ← h i, der_repr K (D.p i)]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  have h2 := Matrix.eq_zero_of_mulVec_eq_zero (det_ne D) h1
  rw [der_repr K f]
  exact Finset.sum_eq_zero fun s _ => by rw [congrFun h2 s, Pi.zero_apply, zero_mul]
theorem Xj_comm (j : Fin n) (f : MvPolynomial (Fin n) ℂ) :
    del D * (Xi D (Xj D j f) - Xj D j (Xi D f)) = Xi D (del D) * Xj D j f - Xj D j (del D) * Xi D f := by
  have h := der_zero D (del D • ⁅Xi D, Xj D j⁆ - Xi D (del D) • Xj D j + Xj D j (del D) • Xi D) (fun i => by
    rw [Derivation.add_apply, Derivation.sub_apply, Derivation.smul_apply, Derivation.smul_apply, Derivation.smul_apply,
      Derivation.commutator_apply, Xj_p, Xi_eq, Xj_p]
    simp only [smul_eq_mul]
    split_ifs <;> (try simp only [map_zero, mul_zero, sub_zero, zero_sub, add_zero]) <;> ring) f
  rw [Derivation.add_apply, Derivation.sub_apply, Derivation.smul_apply, Derivation.smul_apply, Derivation.smul_apply,
    Derivation.commutator_apply] at h
  simp only [smul_eq_mul] at h
  linear_combination h
theorem eux_Xj (j : Fin n) (f : MvPolynomial (Fin n) ℂ) :
    eux (Xj D j f) = Xj D j (eux f) + C ((Nd D : ℂ) - D.d j) * Xj D j f := by
  have e1 : eux (del D) = C (Nd D : ℂ) * del D := HX.of_hom (del_hom D)
  have h := der_zero D (⁅eux, Xj D j⁆ - (C ((Nd D : ℂ) - D.d j) : MvPolynomial (Fin n) ℂ) • Xj D j) (fun i => by
    have e2 : eux (D.p i) = C (D.d i : ℂ) * D.p i := HX.of_hom (D.hom i)
    rw [Derivation.sub_apply, Derivation.smul_apply, Derivation.commutator_apply, e2, der_C_mul, Xj_p, smul_eq_mul]
    split_ifs with hij
    · rw [e1, hij, C_sub]; ring
    · rw [map_zero, mul_zero, mul_zero, sub_zero, sub_zero]) f
  rw [Derivation.sub_apply, Derivation.smul_apply, Derivation.commutator_apply, smul_eq_mul] at h
  linear_combination h
theorem HX.Xj {q : MvPolynomial (Fin n) ℂ} {κ : ℂ} (h : HX q κ) (j : Fin n) : HX (Xj D j q) (κ + (Nd D - D.d j)) := by
  have h' : eux q = MvPolynomial.C κ * q := h
  show eux _ = _
  rw [eux_Xj, h', der_C_mul, MvPolynomial.C_add]; ring
noncomputable def Yx (j : Fin n) (x : Fin n → ℂ) : Fin n → ℂ := fun i => eval x (Yv D j i)
theorem Yx_eq (j : Fin n) (x : Fin n → ℂ) (i : Fin n) : Yx D j x i = (D.J x).adjugate i j := by
  have h := congrFun (congrFun (RingHom.map_adjugate (eval x) (Jac D.p)) i) j
  rw [J_eq] at h; exact h
theorem eval_Xj (j : Fin n) (y : Fin n → ℂ) (q : MvPolynomial (Fin n) ℂ) : eval y (Xj D j q) = Yx D j y ⬝ᵥ NCL.Dat.grad q y := by
  rw [Xj_apply, map_sum, dotProduct]; exact Finset.sum_congr rfl fun s _ => by rw [map_mul]; rfl
theorem eval_Xj_lf (j : Fin n) (b : NCL.EV n) (x : Fin n → ℂ) : eval x (Xj D j (lf b)) = NCL.cr b.ofLp ⬝ᵥ Yx D j x := by
  have h : ∀ s, pderiv s (lf b) = C ((b.ofLp s : ℝ) : ℂ) := fun s => by
    rw [lf, map_sum, Finset.sum_eq_single s]
    · simp
    · intro j _ hj; simp [pderiv_X_of_ne hj]
    · simp
  rw [eval_Xj, dotProduct_comm, dotProduct, dotProduct]
  exact Finset.sum_congr rfl fun s _ => by
    show eval x (pderiv s (lf b)) * _ = _
    rw [h, eval_C]; rfl
theorem Yx_act (j : Fin n) (w : W) (x : Fin n → ℂ) : Yx D j (D.act w x) = (D.R w).det • (D.R w *ᵥ Yx D j x) := by
  have h1 : ((D.R w)ᵀ).adjugate = (D.R w).det • D.R w := by
    calc ((D.R w)ᵀ).adjugate = ((D.R w)ᵀ).adjugate * ((D.R w)ᵀ * D.R w) := by rw [D.R_orth, mul_one]
      _ = _ := by rw [← mul_assoc, adjugate_mul, det_transpose, smul_mul_assoc, one_mul]
  funext i
  rw [Yx_eq, J_act, adjugate_mul_distrib, h1, Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Pi.smul_apply, mulVec, dotProduct]
  congr 1
  exact Finset.sum_congr rfl fun t _ => by rw [Yx_eq]
theorem Xj_act (j : Fin n) (w : W) (x : Fin n → ℂ) (q : MvPolynomial (Fin n) ℂ) :
    eval (D.act w x) (Xj D j q) = (D.R w).det * eval x (Xj D j (NCL.sub (D.R w) q)) := by
  rw [eval_Xj, eval_Xj, Yx_act, NCL.Dat.grad_sub, smul_dotProduct, smul_eq_mul]
  congr 1
  rw [dotProduct_mulVec, vecMul_transpose]; rfl
theorem XjFF_act (j : Fin n) (a : Fin n → MvPolynomial (Fin n) ℂ) (w : W) (x : Fin n → ℂ) :
    (fun t => eval (D.act w x) (Xj D j (FF D a t))) = (D.R w).det • D.act w (fun t => eval x (Xj D j (FF D a t))) := by
  have h1 : ∀ t, NCL.sub (D.R w) (FF D a t) = ∑ r, (D.R w t r) • FF D a r := fun t => NCL.pext fun y => by
    rw [NCL.eval_sub, map_sum]
    refine (FF_act D a w y t).trans ?_
    exact Finset.sum_congr rfl fun r _ => by rw [smul_eval]
  funext t
  rw [Xj_act, h1, map_sum, map_sum, Pi.smul_apply, smul_eq_mul, D.act_apply, mulVec, dotProduct]
  congr 1
  exact Finset.sum_congr rfl fun r _ => by rw [Derivation.map_smul, smul_eval]
variable (β : Refl W → NCL.EV n)
theorem tri_comm12 (x a b c : Fin n → ℂ) : tri β x a b c = tri β x b a c := by
  unfold tri; exact Finset.sum_congr rfl fun s _ => by ring
theorem tri_comm23 (x a b c : Fin n → ℂ) : tri β x a b c = tri β x a c b := by
  unfold tri; exact Finset.sum_congr rfl fun s _ => by ring
theorem tri_add3 (x a b c c' : Fin n → ℂ) : tri β x a b (c + c') = tri β x a b c + tri β x a b c' := by
  unfold tri; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ => by rw [dotProduct_add]; ring
theorem tri_smul3 (r : ℂ) (x a b c : Fin n → ℂ) : tri β x a b (r • c) = r * tri β x a b c := by
  unfold tri; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by rw [dotProduct_smul, smul_eq_mul]; ring
theorem tri_sum3 {ι : Type*} (S : Finset ι) (r : ι → ℂ) (v : ι → Fin n → ℂ) (x a b : Fin n → ℂ) :
    tri β x a b (∑ j ∈ S, r j • v j) = ∑ j ∈ S, r j * tri β x a b (v j) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have := tri_smul3 β 0 x a b 0
    rwa [zero_smul, zero_mul] at this
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, tri_add3, tri_smul3, ih]
noncomputable def st (x u v : Fin n → ℂ) : Fin n → ℂ := fun t => tri β x u v (Pi.single t 1)
theorem dot_st (x u v y : Fin n → ℂ) : y ⬝ᵥ st β x u v = tri β x u v y := by
  have h : y = ∑ t, y t • (Pi.single t 1 : Fin n → ℂ) := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · intro b _ hb; rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hb), smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  conv_rhs => rw [h, tri_sum3]
  rfl
theorem st_apply (x u v : Fin n → ℂ) (t : Fin n) :
    st β x u v t = ∑ s, 2 * (NCL.cr (β s).ofLp ⬝ᵥ u) * (NCL.cr (β s).ofLp ⬝ᵥ v) / (NCL.cr (β s).ofLp ⬝ᵥ x) * NCL.cr (β s).ofLp t := by
  rw [st, tri]
  exact Finset.sum_congr rfl fun s _ => by rw [dotProduct_single_one]; ring
theorem st_add (x u v v' : Fin n → ℂ) : st β x u (v + v') = st β x u v + st β x u v' := funext fun t => by
  show tri β x u (v + v') _ = tri β x u v _ + tri β x u v' _
  rw [tri_comm23, tri_add3, tri_comm23, tri_comm23 β x u _ v']
theorem st_smul (r : ℂ) (x u v : Fin n → ℂ) : st β x u (r • v) = r • st β x u v := funext fun t => by
  show tri β x u (r • v) _ = r * tri β x u v _
  rw [tri_comm23, tri_smul3, tri_comm23]
theorem gp_dot (i : Fin n) (x v : Fin n → ℂ) : gp D i x ⬝ᵥ v = (D.J x *ᵥ v) i := rfl
theorem FF_ev (a : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    (fun t => eval x (FF D a t)) = ∑ j, eval (D.P x) (a j) • gp D j x := by
  funext t
  rw [FF, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul, NCL.eval_aeval, Pi.smul_apply, smul_eq_mul]; rfl
variable {Γ : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (hΓ : ∀ i j, uu D i j = del D * aeval D.p (Γ i j))
include hΓ in
theorem J_Xi_FF (a : Fin n → MvPolynomial (Fin n) ℂ) (i : Fin n) :
    ∑ s, pderiv s (D.p i) * Xi D (FF D a s) = del D * aeval D.p (Lam D Γ a i) := by
  have hB : ∀ i j, aeval D.p (D.Bp i j) = ∑ s, pderiv s (D.p i) * pderiv s (D.p j) := fun i j => (D.exists_Bp.choose_spec i j).symm
  have h1 : ∀ s, Xi D (FF D a s) = ∑ j, (aeval D.p (a j) * Xi D (pderiv s (D.p j)) + pderiv s (D.p j) * (del D * aeval D.p (pderiv D.last (a j)))) := fun s => by
    rw [FF, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h5 := Derivation.leibniz (Xi D) (aeval D.p (a j)) (pderiv s (D.p j))
    rw [Xi_aeval, smul_eq_mul, smul_eq_mul] at h5
    exact h5
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm, Lam_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 := hΓ i j
  rw [uu_def] at h2
  rw [map_add, map_mul, map_mul, hB, mul_add, show del D * (aeval D.p (Γ i j) * aeval D.p (a j)) =
    aeval D.p (a j) * (del D * aeval D.p (Γ i j)) by ring, ← h2, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring
variable (hβ : ∀ s, IsReflIn (β s) s.1) (hρ : D.ρ = NCL.matH W) (hβ1 : ∀ s, ‖β s‖ = 1)
include hβ hρ hβ1 in
theorem J_ne {x : Fin n → ℂ} (hx : Off β x) : (D.J x).det ≠ 0 := by
  obtain ⟨c, hc, hdel⟩ := del_eq β hβ D hρ hβ1
  rw [← eval_del, hdel, map_mul, eval_C, map_prod]
  exact mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun s _ => by rw [eval_lf]; exact hx s)
variable {Cm : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
  (hCx : ∀ x, Off β x → ∀ i j, tri β x (Xx D x) (gp D i x) (gp D j x) = eval x (del D) * eval (D.P x) (Cm i j))
include hΓ hβ hρ hβ1 hCx in
theorem Xi_g {a : Fin n → MvPolynomial (Fin n) ℂ} {c : ℂ} (ha : ∀ i, Lam D Γ a i = C c * ∑ j, Cm i j * a j) {x : Fin n → ℂ} (hx : Off β x) :
    (fun t => eval x (Xi D (FF D a t))) = c • st β x (Xx D x) (fun t => eval x (FF D a t)) := by
  have h1 : D.J x *ᵥ ((fun t => eval x (Xi D (FF D a t))) - c • st β x (Xx D x) (fun t => eval x (FF D a t))) = 0 := by
    funext i
    rw [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, ← gp_dot, ← gp_dot, dot_st, tri_comm23, FF_ev, tri_sum3, Pi.zero_apply, sub_eq_zero]
    have h2 := congrArg (eval x) (J_Xi_FF D hΓ a i)
    rw [map_sum, map_mul, NCL.eval_aeval, ha i, map_mul, eval_C, map_sum] at h2
    have h3 : gp D i x ⬝ᵥ (fun t => eval x (Xi D (FF D a t))) = ∑ s, eval x (pderiv s (D.p i) * Xi D (FF D a s)) :=
      Finset.sum_congr rfl fun s _ => by rw [map_mul]; rfl
    rw [h3, h2, smul_eq_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hCx x hx i j, map_mul]
    change _ = c * (eval (D.P x) (a j) * _)
    change eval x (del D) * (c * (eval (D.P x) (Cm i j) * eval (D.P x) (a j))) = _
    ring
  exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero (J_ne D β hβ hρ hβ1 hx) h1)
end
end Star
end FlatStructure
end

section
open MvPolynomial Matrix Module NCCount
open scoped RealInnerProductSpace
namespace FlatStructure
namespace Star
variable {n : ℕ}
theorem V_alg {ι : Type*} (S : Finset ι) (A B : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ)) (d : MvPolynomial (Fin n) ℂ)
    (hcomm : ∀ f, d * (A (B f) - B (A f)) = A d * B f - B d * A f) (g : MvPolynomial (Fin n) ℂ) (φ r : ι → MvPolynomial (Fin n) ℂ)
    (k : ι → ℂ) (e : ℂ) (hA : A g = C e * ∑ s ∈ S, A (φ s) * r s * C (k s)) :
    d * A (B g - C e * ∑ s ∈ S, B (φ s) * r s * C (k s)) - A d * (B g - C e * ∑ s ∈ S, B (φ s) * r s * C (k s)) =
      C e * (d * ∑ s ∈ S, (A (φ s) * B (r s) - B (φ s) * A (r s)) * C (k s)) := by
  have h1 : A (B g - C e * ∑ s ∈ S, B (φ s) * r s * C (k s)) =
      A (B g) - C e * ∑ s ∈ S, (A (B (φ s)) * r s + B (φ s) * A (r s)) * C (k s) := by
    rw [map_sub, der_C_mul, map_sum]
    congr 2
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [der_mul_C, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  have h2 : B (A g) = C e * ∑ s ∈ S, (B (A (φ s)) * r s + A (φ s) * B (r s)) * C (k s) := by
    rw [hA, der_C_mul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [der_mul_C, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  have h3 := hcomm g
  have h4 : d * ∑ s ∈ S, (A (B (φ s)) * r s + B (φ s) * A (r s)) * C (k s) - A d * ∑ s ∈ S, B (φ s) * r s * C (k s) +
      B d * ∑ s ∈ S, A (φ s) * r s * C (k s) - d * ∑ s ∈ S, (B (A (φ s)) * r s + A (φ s) * B (r s)) * C (k s) =
      -(d * ∑ s ∈ S, (A (φ s) * B (r s) - B (φ s) * A (r s)) * C (k s)) := by
    simp only [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    linear_combination (r s * C (k s)) * hcomm (φ s)
  rw [h1]
  linear_combination h3 + d * h2 - B d * hA - C e * h4
section
variable {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} [Fintype W] [Fintype (Refl W)] (D : NCL.Dat (Fin n) W) (β : Refl W → NCL.EV n)
noncomputable def Vv (c : ℂ) (a : Fin n → MvPolynomial (Fin n) ℂ) (r : Refl W → MvPolynomial (Fin n) ℂ) (j t : Fin n) : MvPolynomial (Fin n) ℂ :=
  Xj D j (FF D a t) - C (2 * c) * ∑ s, Xj D j (lf (β s)) * r s * C (NCL.cr (β s).ofLp t)
variable {a : Fin n → MvPolynomial (Fin n) ℂ} {r : Refl W → MvPolynomial (Fin n) ℂ} (hr : ∀ s, pair (β s) (FF D a) = lf (β s) * r s)
include hr in
theorem r_ev {x : Fin n → ℂ} (hx : Off β x) (s : Refl W) :
    eval x (r s) = (NCL.cr (β s).ofLp ⬝ᵥ fun t => eval x (FF D a t)) / (NCL.cr (β s).ofLp ⬝ᵥ x) := by
  have h := congrArg (eval x) (hr s)
  rw [eval_pair, map_mul, eval_lf] at h
  rw [eq_div_iff (hx s), h, mul_comm]
include hr in
theorem sum_ev (c : ℂ) (j : Fin n) {x : Fin n → ℂ} (hx : Off β x) (t : Fin n) :
    eval x (C (2 * c) * ∑ s, Xj D j (lf (β s)) * r s * C (NCL.cr (β s).ofLp t)) =
      c * st β x (Yx D j x) (fun t => eval x (FF D a t)) t := by
  rw [map_mul, eval_C, map_sum, st_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, map_mul, eval_C, eval_Xj_lf, r_ev D β hr hx]; ring
include hr in
theorem V_ev (c : ℂ) (j : Fin n) {x : Fin n → ℂ} (hx : Off β x) :
    (fun t => eval x (Vv D β c a r j t)) =
      (fun t => eval x (Xj D j (FF D a t))) - c • st β x (Yx D j x) (fun t => eval x (FF D a t)) := funext fun t => by
  rw [Vv, map_sub, sum_ev D β hr c j hx t]; rfl
variable {Γ : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (hΓ : ∀ i j, uu D i j = del D * aeval D.p (Γ i j))
variable (hβ : ∀ s, IsReflIn (β s) s.1) (hρ : D.ρ = NCL.matH W) (hβ1 : ∀ s, ‖β s‖ = 1)
variable {Cm : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
  (hCx : ∀ x, Off β x → ∀ i j, tri β x (Xx D x) (gp D i x) (gp D j x) = eval x (del D) * eval (D.P x) (Cm i j))
variable {c : ℂ} (ha : ∀ i, Lam D Γ a i = C c * ∑ j, Cm i j * a j)
include hr hΓ hβ hρ hβ1 hCx ha in
theorem G2 (t : Fin n) : Xi D (FF D a t) = C (2 * c) * ∑ s, Xi D (lf (β s)) * r s * C (NCL.cr (β s).ofLp t) :=
  eq_off β hβ fun x hx => by
    have h := congrFun (Xi_g D β hΓ hβ hρ hβ1 hCx ha hx) t
    have h1 := sum_ev D β hr c D.last hx t
    rw [← Xi_eq] at h1
    rw [h1]; exact h
include hr hΓ hβ hρ hβ1 hCx ha in
theorem V_poly (j t : Fin n) : del D * Xi D (Vv D β c a r j t) - Xi D (del D) * Vv D β c a r j t =
    C (2 * c) * (del D * ∑ s, (Xi D (lf (β s)) * Xj D j (r s) - Xj D j (lf (β s)) * Xi D (r s)) * C (NCL.cr (β s).ofLp t)) := by
  unfold Vv
  exact V_alg Finset.univ (Xi D) (Xj D j) (del D) (Xj_comm D j) (FF D a t) (fun s => lf (β s)) r (fun s => NCL.cr (β s).ofLp t) (2 * c)
    (G2 D β hr hΓ hβ hρ hβ1 hCx ha t)
variable (hass : ∀ x, Off β x → ∀ u v w : Fin n → ℂ, st β x u (st β x v w) = st β x v (st β x u w))
include hr hΓ hβ hρ hβ1 hCx ha hass in
theorem V_x (j : Fin n) {x : Fin n → ℂ} (hx : Off β x) :
    (fun t => eval x (del D * Xi D (Vv D β c a r j t) - Xi D (del D) * Vv D β c a r j t)) =
      (c * eval x (del D)) • st β x (Xx D x) (fun t => eval x (Vv D β c a r j t)) := by
  have hκ : ∀ s, eval x (Xi D (lf (β s)) * Xj D j (r s) - Xj D j (lf (β s)) * Xi D (r s)) =
      ((NCL.cr (β s).ofLp ⬝ᵥ Xx D x) * (NCL.cr (β s).ofLp ⬝ᵥ fun t => eval x (Xj D j (FF D a t))) -
        (NCL.cr (β s).ofLp ⬝ᵥ Yx D j x) * (NCL.cr (β s).ofLp ⬝ᵥ fun t => eval x (Xi D (FF D a t)))) / (NCL.cr (β s).ofLp ⬝ᵥ x) := fun s => by
    have h1 := der_pair (Xi D) (β s) (FF D a)
    have h2 := der_pair (Xj D j) (β s) (FF D a)
    rw [hr s, Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1 h2
    have h3 : (Xi D (lf (β s)) * Xj D j (r s) - Xj D j (lf (β s)) * Xi D (r s)) * lf (β s) =
        Xi D (lf (β s)) * pair (β s) (fun i => Xj D j (FF D a i)) - Xj D j (lf (β s)) * pair (β s) (fun i => Xi D (FF D a i)) := by
      rw [← h1, ← h2]; ring
    have h4 := congrArg (eval x) h3
    rw [map_mul, eval_lf, map_sub (eval x) (_ * pair _ _), map_mul (eval x) _ (pair _ _), map_mul (eval x) _ (pair _ _), eval_pair, eval_pair,
      eval_Xj_lf, Xi_eq, eval_Xj_lf] at h4
    rw [eq_div_iff (hx s)]
    exact h4
  have hV := V_ev D β hr c j hx
  have hA := Xi_g D β hΓ hβ hρ hβ1 hCx ha hx
  have hB : (fun t => eval x (Xj D j (FF D a t))) =
      (fun t => eval x (Vv D β c a r j t)) + c • st β x (Yx D j x) (fun t => eval x (FF D a t)) := by rw [hV, sub_add_cancel]
  have hE : ∀ t, eval x (del D * Xi D (Vv D β c a r j t) - Xi D (del D) * Vv D β c a r j t) =
      (c * eval x (del D)) * (st β x (Xx D x) (fun t => eval x (Xj D j (FF D a t))) t - st β x (Yx D j x) (fun t => eval x (Xi D (FF D a t))) t) := fun t => by
    have e0 : ∀ q : MvPolynomial (Fin n) ℂ, eval x (C (2 * c) * (del D * q)) = 2 * c * (eval x (del D) * eval x q) := fun q => by
      rw [eval_mul, eval_C, eval_mul]
    rw [V_poly D β hr hΓ hβ hρ hβ1 hCx ha j t, e0, map_sum, st_apply, st_apply, ← Finset.sum_sub_distrib,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, eval_C, hκ s]; ring
  funext t
  rw [hE t, hB, hA, st_add, st_smul, st_smul, hass x hx (Xx D x) (Yx D j x)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring
noncomputable def Nn (c : ℂ) (a : Fin n → MvPolynomial (Fin n) ℂ) (r : Refl W → MvPolynomial (Fin n) ℂ) (j i : Fin n) : MvPolynomial (Fin n) ℂ :=
  ∑ t, pderiv t (D.p i) * Vv D β c a r j t
theorem N_ev (c : ℂ) (j i : Fin n) (x : Fin n → ℂ) : eval x (Nn D β c a r j i) = gp D i x ⬝ᵥ fun t => eval x (Vv D β c a r j t) := by
  rw [Nn, map_sum]; exact Finset.sum_congr rfl fun t _ => by rw [map_mul]; rfl
include hr hβ hρ hβ1 in
theorem N_alt (c : ℂ) (j i : Fin n) (w : W) (x : Fin n → ℂ) :
    eval (D.act w x) (Nn D β c a r j i) = (D.R w).det * eval x (Nn D β c a r j i) := by
  have h0 : NCL.sub (D.R w) (Nn D β c a r j i) = C (D.R w).det * Nn D β c a r j i := eq_off β hβ fun x hx => by
    have hx' : Off β (D.R w *ᵥ x) := by rw [R_eq D hρ]; exact hx.act D β hβ hρ hβ1 w
    have e1 : gp D i (D.R w *ᵥ x) = D.R w *ᵥ gp D i x := by rw [R_eq D hρ]; exact gp_act D hρ i w x
    have e2 : Yx D j (D.R w *ᵥ x) = (D.R w).det • (D.R w *ᵥ Yx D j x) := Yx_act D j w x
    have e3 : (fun t => eval (D.R w *ᵥ x) (Xj D j (FF D a t))) = (D.R w).det • (D.R w *ᵥ fun t => eval x (Xj D j (FF D a t))) := XjFF_act D j a w x
    have e4 : (fun t => eval (D.R w *ᵥ x) (FF D a t)) = D.R w *ᵥ fun t => eval x (FF D a t) := by rw [R_eq D hρ]; exact FF_eq D hρ a w x
    have e5 : ∀ u v : Fin n → ℂ, (D.R w *ᵥ u) ⬝ᵥ (D.R w *ᵥ v) = u ⬝ᵥ v := fun u v => D.dot_act w u v
    have e6 : ∀ u v z : Fin n → ℂ, tri β (D.R w *ᵥ x) (D.R w *ᵥ u) (D.R w *ᵥ v) (D.R w *ᵥ z) = tri β x u v z := fun u v z => by
      rw [R_eq D hρ]; exact tri_act D β hβ hρ hβ1 w x u v z
    rw [NCL.eval_sub, map_mul, eval_C, N_ev, N_ev, V_ev D β hr c j hx, V_ev D β hr c j hx', dotProduct_sub, dotProduct_sub, dotProduct_smul,
      dotProduct_smul, dot_st, dot_st, e1, e2, e3, e4, dotProduct_smul, e5, tri_smul, e6]
    simp only [smul_eq_mul]; ring
  have h1 := congrArg (eval x) h0
  rwa [NCL.eval_sub, map_mul, eval_C] at h1
theorem FF_HX {ω : ℂ} (hw : ∀ j, WH D (a j) (ω - D.d j)) (t : Fin n) : HX (FF D a t) (ω - 1) :=
  HX.sum _ _ _ fun j _ => ((HX.of_WH D (hw j)).mul ((HX.of_hom ((D.hom j).pderiv (i := t))).congr (by
    have := D.d_ge j
    rw [Nat.cast_sub (by omega), Nat.cast_one]))).congr (by ring)
include hr hβ in
theorem V_HX {ω : ℂ} (hw : ∀ j, WH D (a j) (ω - D.d j)) (c : ℂ) (j t : Fin n) : HX (Vv D β c a r j t) (ω - 1 + (Nd D - D.d j)) := by
  have a2 : ∀ s, HX (lf (β s)) 1 := fun s => (HX.of_hom (lf_hom (β s))).congr Nat.cast_one
  have a3 : ∀ s, HX (r s) (ω - 1 - 1) := fun s => (a2 s).cancel (lf_irr (hβ s).1).ne_zero (by
    rw [← hr s]; exact HX.pair (fun t => FF_HX D hw t) (β s))
  refine ((FF_HX D hw t).Xj D j).sub (HX.C_mul (HX.sum _ _ _ fun s _ => ?_) _)
  rw [mul_comm]
  exact ((((a2 s).Xj D j).mul (a3 s)).C_mul _).congr (by ring)
include hr hΓ hβ hρ hβ1 hCx ha hass in
theorem V_zero (hC : WM D Cm (fun _ => 1)) {ω : ℂ} (hw : ∀ j, WH D (a j) (ω - D.d j)) (hc : (D.h : ℂ) * c = ω - 1) (j t : Fin n) :
    Vv D β c a r j t = 0 := by
  choose w hwN using fun i => alt_exists D β hβ hρ hβ1 (Nn D β c a r j i) (N_alt D β hr hβ hρ hβ1 c j i)
  have hww : ∀ i, WH D (w i) ((D.d i : ℂ) - 1 + (ω - 1) - D.d j) := fun i => by
    have h1 : HX (Nn D β c a r j i) ((D.d i : ℂ) - 1 + (ω - 1 + (Nd D - D.d j))) := HX.sum _ _ _ fun t _ =>
      (((HX.of_hom ((D.hom i).pderiv (i := t))).congr (by
        have := D.d_ge i
        rw [Nat.cast_sub (by omega), Nat.cast_one]))).mul (V_HX D β hr hβ hw c j t)
    rw [hwN i] at h1
    exact (WH.of_HX D ((HX.of_hom (del_hom D)).cancel (del_ne D) h1)).congr (by ring)
  have hode : ∀ i, (Bm D).det * pderiv D.last (w i) = ∑ l, (Γ l i + C c * Cm l i) * ((Bm D).adjugate *ᵥ w) l := fun i => by
    refine D.aeval_inj (eq_off β hβ fun x hx => ?_)
    have hd : eval x (del D) ≠ 0 := by rw [eval_del]; exact J_ne D β hβ hρ hβ1 hx
    obtain ⟨d, hdd⟩ : ∃ d, d = eval x (del D) := ⟨_, rfl⟩
    obtain ⟨V, hVV⟩ : ∃ V : Fin n → ℂ, V = fun t => eval x (Vv D β c a r j t) := ⟨_, rfl⟩
    obtain ⟨om, hom⟩ : ∃ om : Fin n → ℂ, om = fun m => eval (D.P x) (w m) := ⟨_, rfl⟩
    obtain ⟨Wv, hWv⟩ : ∃ Wv : Fin n → ℂ, Wv = (D.B (D.P x)).adjugate *ᵥ om := ⟨_, rfl⟩
    have hdJ : (D.J x).det = d := by rw [hdd, eval_del]
    have hd0 : d ≠ 0 := by rw [hdd]; exact hd
    have h1 : D.J x *ᵥ V = d • om := funext fun i => by
      rw [← gp_dot, hVV, ← N_ev, hwN i, map_mul, NCL.eval_aeval, hdd, hom]; rfl
    have h2 : V = (D.J x).adjugate *ᵥ om := by
      have h3 := congrArg (fun v => (D.J x).adjugate *ᵥ v) h1
      simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul, hdJ] at h3
      exact smul_right_injective _ hd0 h3
    have h4 : (D.J x)ᵀ *ᵥ Wv = d • V := by
      rw [hWv, D.B_P, adjugate_mul_distrib, mulVec_mulVec, ← Matrix.mul_assoc, mul_adjugate, det_transpose, hdJ, smul_mul_assoc, one_mul,
        smul_mulVec, ← h2]
    have h5 : d • V = ∑ l, Wv l • gp D l x := by
      rw [← h4]; funext t
      rw [Finset.sum_apply, mulVec, dotProduct]
      exact Finset.sum_congr rfl fun l _ => by rw [Pi.smul_apply, smul_eq_mul, mul_comm]; rfl
    have h6 := V_x D β hr hΓ hβ hρ hβ1 hCx ha hass j hx
    rw [← hVV, ← hdd] at h6
    have h7 : Xi D (Nn D β c a r j i) = ∑ t, (Xi D (pderiv t (D.p i)) * Vv D β c a r j t + pderiv t (D.p i) * Xi D (Vv D β c a r j t)) := by
      rw [Nn, map_sum]
      exact Finset.sum_congr rfl fun t _ => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    have h8 : Xi D (Nn D β c a r j i) = Xi D (del D) * aeval D.p (w i) + del D * (del D * aeval D.p (pderiv D.last (w i))) := by
      rw [hwN i, Derivation.leibniz, Xi_aeval, smul_eq_mul, smul_eq_mul]; ring
    have h9 : d * eval x (Xi D (Nn D β c a r j i)) =
        d * (∑ t, eval x (Xi D (pderiv t (D.p i))) * V t) + eval x (Xi D (del D)) * (d * om i) + c * d * tri β x (Xx D x) V (gp D i x) := by
      have g1 : ∀ t, d * eval x (Xi D (Vv D β c a r j t)) = eval x (Xi D (del D)) * V t + c * d * st β x (Xx D x) V t := fun t => by
        have g2 := congrFun h6 t
        simp only [Pi.smul_apply, smul_eq_mul, map_sub, map_mul] at g2
        rw [← hdd] at g2
        rw [hVV] at g2 ⊢
        linear_combination g2
      have g3 : d * om i = gp D i x ⬝ᵥ V := by
        have := congrFun h1 i
        rw [Pi.smul_apply, smul_eq_mul] at this
        rw [← this]; rfl
      rw [h7, map_sum, g3, ← dot_st, dotProduct, dotProduct, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_add, map_mul, map_mul]
      have g4 : eval x (Vv D β c a r j t) = V t := by rw [hVV]
      have g5 : eval x (pderiv t (D.p i)) = gp D i x t := rfl
      rw [g4, g5]
      linear_combination (gp D i x t) * g1 t
    have h10 : d ^ 2 * eval (D.P x) (pderiv D.last (w i)) =
        ∑ t, eval x (Xi D (pderiv t (D.p i))) * V t + c * tri β x (Xx D x) V (gp D i x) := by
      rw [h8, map_add, map_mul, map_mul, map_mul, NCL.eval_aeval, NCL.eval_aeval, ← hdd] at h9
      change d * (eval x (Xi D (del D)) * eval (D.P x) (w i) + d * (d * eval (D.P x) (pderiv D.last (w i)))) = _ at h9
      have g1 : eval (D.P x) (w i) = om i := by rw [hom]
      rw [g1] at h9
      refine mul_left_cancel₀ hd0 ?_
      linear_combination h9
    have h11 : d * ∑ t, eval x (Xi D (pderiv t (D.p i))) * V t = ∑ l, Wv l * (d * eval (D.P x) (Γ l i)) := by
      have g1 : ∀ l, d * eval (D.P x) (Γ l i) = ∑ t, gp D l x t * eval x (Xi D (pderiv t (D.p i))) := fun l => by
        have g2 := congrArg (eval x) (hΓ l i)
        rw [map_mul, NCL.eval_aeval, ← hdd, uu_def, map_sum] at g2
        refine g2.symm.trans ?_
        exact Finset.sum_congr rfl fun t _ => by rw [map_mul]; rfl
      have g3 : ∀ t, d * V t = ∑ l, Wv l * gp D l x t := fun t => by
        have := congrFun h5 t
        rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at this
        rw [this]; rfl
      simp only [g1, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [show d * (eval x (Xi D (pderiv t (D.p i))) * V t) = eval x (Xi D (pderiv t (D.p i))) * (d * V t) by ring, g3 t, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    have h12 : d * tri β x (Xx D x) V (gp D i x) = ∑ l, Wv l * (d * eval (D.P x) (Cm l i)) := by
      rw [tri_comm23, ← tri_smul3, h5, tri_sum3]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [tri_comm23, hCx x hx l i, hdd]
    have h13 : (D.B (D.P x)).det = d ^ 2 := by rw [D.B_P, det_mul, det_transpose, hdJ, pow_two]
    have h14 : ∀ l, eval (D.P x) (((Bm D).adjugate *ᵥ w) l) = Wv l := fun l => by
      rw [hWv, hom, mulVec, mulVec, dotProduct, dotProduct, map_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [map_mul, Bm_adj]
    rw [NCL.eval_aeval, NCL.eval_aeval]
    change eval (D.P x) _ = eval (D.P x) _
    rw [map_mul, Bm_det, h13, map_sum]
    refine mul_left_cancel₀ hd0 ?_
    rw [h10, mul_add, mul_left_comm d c, h11, h12, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, h14, map_add, map_mul, eval_C]; ring
  have hz := uniq_ode D (Gm_WM D hΓ) hC c ω hc j w hww hode
  refine zero_off β hβ fun x hx => ?_
  have h1 : D.J x *ᵥ (fun t => eval x (Vv D β c a r j t)) = 0 := funext fun i => by
    rw [← gp_dot, ← N_ev, hwN i, hz i, map_zero, mul_zero, map_zero, Pi.zero_apply]
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero (J_ne D β hβ hρ hβ1 hx) h1) t
include hΓ hβ hρ hβ1 hCx ha hass in
theorem dunkl_all (hC : WM D Cm (fun _ => 1)) {ω : ℂ} (hw : ∀ j, WH D (a j) (ω - D.d j)) (hc : (D.h : ℂ) * c = ω - 1)
    {x : Fin n → ℂ} (hx : Off β x) (u : Fin n → ℂ) (t : Fin n) :
    ∑ s, u s * eval x (pderiv s (FF D a t)) = c * tri β x u (fun t => eval x (FF D a t)) (Pi.single t 1) := by
  choose r hr using fun s => pair_FF_dvd D β hβ hρ a s
  have hY : ∀ j, eval x (Xj D j (FF D a t)) = c * tri β x (Yx D j x) (fun t => eval x (FF D a t)) (Pi.single t 1) := fun j => by
    have h1 := congrFun (V_ev D β hr c j hx) t
    have h2 := V_zero D β hr hΓ hβ hρ hβ1 hCx ha hass hC hw hc j t
    simp only [h2, map_zero, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1
    exact sub_eq_zero.mp h1.symm
  have hd : (D.J x).det ≠ 0 := J_ne D β hβ hρ hβ1 hx
  have hu : (D.J x).det • u = ∑ j, (D.J x *ᵥ u) j • Yx D j x := by
    have h1 : (D.J x).adjugate *ᵥ (D.J x *ᵥ u) = (D.J x).det • u := by rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
    rw [← h1]; funext s
    rw [Finset.sum_apply, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul, Yx_eq, mul_comm]
  have hL : ∀ v : Fin n → ℂ, ∑ s, v s * eval x (pderiv s (FF D a t)) = v ⬝ᵥ NCL.Dat.grad (FF D a t) x := fun v => rfl
  have hT : ∀ v : Fin n → ℂ, tri β x v (fun t => eval x (FF D a t)) (Pi.single t 1) = tri β x (fun t => eval x (FF D a t)) (Pi.single t 1) v := fun v => by
    rw [tri_comm12, tri_comm23]
  refine mul_left_cancel₀ hd ?_
  rw [hL, hT, ← smul_eq_mul, ← smul_dotProduct, hu, mul_left_comm, ← tri_smul3, hu, tri_sum3, sum_dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_dotProduct, ← eval_Xj, hY j, hT, smul_eq_mul]; ring
end
end Star
end FlatStructure
end
