/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FlatStructure.DunklEquation

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The matrix `C` of the product with the unit field is `η`

Notation. W is a finite irreducible reflection group on R^n, N the number of its reflections, h its Coxeter number, p_1, .., p_n basic invariants of the degrees d_1, .., d_n, p_n the one of degree h. J is the matrix of the gradients of the p_i, delta = det J, B the matrix of polynomials with J J^T = B(p), eta the derivative of B
along the last coordinate. For a reflection s let beta_s be a unit normal of its mirror and b_s(x) = beta_s . x. For x on no mirror, u * v = sum over s of 2 (beta_s . u)(beta_s . v)/b_s(x) beta_s. X = adj(J) e_n, and Xi = sum of X_s d/dx_s, so Xi(q(p)) = delta (dq/dy_n)(p). The weight of the coordinate y_i is d_i.

Let e = X/delta, so e . grad p_j is 1 for j = n and 0 for the other j. K is the matrix with K grad p_j = d_e grad p_j for each j, and Psi = delta^2 (delta^2 K)^(-1) scaled to a polynomial matrix.

## Hand proof

(1) J Xi(J^T) = delta Gamma(p), so K = Xi(J^T) J^(-T)/delta. Gamma has an inverse G over the polynomials. With Khat = delta^2 K and Psi = J^T G(p) J: Khat Psi = delta^2 (mul_swap). So Psi is homogeneous of degree h.
(2) Near the mirror of s the field X is b_s Y + xi beta_s, and b_s does not divide xi. So Khat = b_s^2 A + k beta_s^T, and b_s^2 divides beta_s^T Psi, and b_s divides Psi beta_s (Ps_left, Ps_right).
(3) Write beta_s^T Psi = b_s^2 r. From Psi(s x) = s Psi(x) s: b_s divides r - (r . beta_s) beta_s^T (rho_odd).
(4) Let L_l be the matrix of v -> e_l * v, and R_l = dPsi/dx_l - Psi L_l. It is a polynomial matrix by (2). By (2) and (3), b_s^2 divides beta_s^T R_l, so delta^2 divides Khat R_l. The degree of Khat R_l is 2N - 1 < 2N. So R_l = 0: dPsi/dx_l = Psi L_l (dPs).
(5) For p_1 = x . x/2 the definition of K gives K x = e, so Psi e = x. The derivative in the direction l is Psi(e_l * e) + Psi de/dx_l = e_l. So e * e_l = K e_l - de/dx_l = (K + K^T) e_l (st_X).
(6) So grad p_i . (e * grad p_j) = grad p_i . d_e grad p_j + d_e grad p_i . grad p_j = d_e (grad p_i . grad p_j) = eta_ij(p). So C = eta, and Gamma + Gamma^T = eta (Cm_eq, Gm_sym).

## Fidelity statement

Cm_eq: if grad p_i . (X * grad p_j) = delta C_ij(p) off the mirrors, then C_ij = eta_ij.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
open MvPolynomial Matrix Module NCCount
open scoped RealInnerProductSpace
namespace FlatStructure
namespace Star
variable {n : ℕ}
theorem pd_comm (s t : Fin n) (f : MvPolynomial (Fin n) ℂ) : pderiv s (pderiv t f) = pderiv t (pderiv s f) := by
  have h : ⁅(pderiv s : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ)), pderiv t⁆ = 0 := derivation_ext fun i => by
    rw [Derivation.commutator_apply, pderiv_X, pderiv_X, Derivation.zero_apply]
    simp only [Pi.single_apply]
    split_ifs <;> simp
  have h1 := DFunLike.congr_fun h f
  rw [Derivation.commutator_apply, Derivation.zero_apply] at h1
  exact sub_eq_zero.mp h1
theorem mul_swap {A B : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} {d : MvPolynomial (Fin n) ℂ} (hd : d ≠ 0) (h : A * B = d • 1) :
    A.det ≠ 0 ∧ B * A = d • 1 := by
  have h1 : A.det ≠ 0 := fun h0 => by
    have h2 := congrArg Matrix.det h
    rw [det_mul, h0, zero_mul, det_smul, det_one, mul_one] at h2
    exact pow_ne_zero _ hd h2.symm
  refine ⟨h1, sub_eq_zero.mp ?_⟩
  have h2 : A * (B * A - d • 1) = 0 := by
    rw [mul_sub, ← mul_assoc, h, Matrix.mul_smul, smul_mul_assoc, one_mul, mul_one, sub_self]
  have h3 := congrArg (fun M => A.adjugate * M) h2
  simp only [← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul, mul_zero] at h3
  exact (smul_eq_zero.mp h3).resolve_left h1
theorem HX.pd {q : MvPolynomial (Fin n) ℂ} {κ : ℂ} (h : HX q κ) (j : Fin n) : HX (pderiv j q) (κ - 1) := by
  have h0 : eux q = MvPolynomial.C κ * q := h
  have h1 := congrArg (pderiv j) h0
  have h2 : pderiv j (eux q) = pderiv j q + eux (pderiv j q) := by
    rw [eux_apply, eux_apply, map_sum]
    have h3 : ∀ s, pderiv j (X s * pderiv s q) = (if s = j then pderiv s q else 0) + X s * pderiv s (pderiv j q) := fun s => by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_X, Pi.single_apply, pd_comm j s]
      split_ifs <;> ring
    simp only [h3, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [h2, der_C_mul] at h1
  unfold HX
  rw [C_sub, C_1]
  linear_combination h1
theorem coeff_eux {n : ℕ} (q : MvPolynomial (Fin n) ℂ) (m : Fin n →₀ ℕ) : (eux q).coeff m = ((∑ k, m k : ℕ) : ℂ) * q.coeff m := by
  classical
  refine MvPolynomial.induction_on' (P := fun q => (eux q).coeff m = ((∑ k, m k : ℕ) : ℂ) * q.coeff m) q
    (fun u a => ?_) (fun p q hp hq => ?_)
  · have h1 : eux (monomial u a) = C ((∑ k, u k : ℕ) : ℂ) * monomial u a := by
      rw [eux_apply]
      have h : ∀ l, X l * pderiv l (monomial u a) = C ((u l : ℕ) : ℂ) * monomial u a := fun l => by
        rw [X_mul_pderiv_monomial, nsmul_eq_mul, map_natCast]
      rw [Finset.sum_congr rfl fun l _ => h l, ← Finset.sum_mul, ← map_sum, Nat.cast_sum]
    rw [h1, coeff_C_mul, coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [mul_zero, mul_zero]
  · have e : ∀ r r' : MvPolynomial (Fin n) ℂ, (r + r').coeff m = r.coeff m + r'.coeff m := fun r r' => by simp
    rw [map_add, e, e, hp, hq, mul_add]
theorem HX.zero {q : MvPolynomial (Fin n) ℂ} {κ : ℂ} (h : HX q κ) (hk : ∀ k : ℕ, (k : ℂ) ≠ κ) : q = 0 := by
  ext m
  by_contra hm
  have hm' : q.coeff m ≠ 0 := by simpa using hm
  have h1 := congrArg (fun r : MvPolynomial (Fin n) ℂ => r.coeff m) h
  simp only [coeff_eux, coeff_C_mul] at h1
  exact hk _ (mul_right_cancel₀ hm' h1)
theorem cr_one {b : NCL.EV n} (hb : ‖b‖ = 1) : NCL.cr b.ofLp ⬝ᵥ NCL.cr b.ofLp = 1 := by
  rw [NCL.cr_dot, ← NCL.inner_dot, real_inner_self_eq_norm_sq, hb]; norm_num
section
variable {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} [Fintype W] [Fintype (Refl W)] (D : NCL.Dat (Fin n) W)
noncomputable def Kh : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ) :=
  Matrix.of fun j i => Xv D i * pderiv j (del D) - del D * pderiv j (Xv D i)
theorem Kh_app (j i : Fin n) : Kh D j i = Xv D i * pderiv j (del D) - del D * pderiv j (Xv D i) := rfl
theorem Kh_J (l j : Fin n) : ∑ i, Kh D l i * pderiv i (D.p j) = del D * Xi D (pderiv l (D.p j)) := by
  have h1 : Xi D (D.p j) = if j = D.last then del D else 0 := Xj_p D D.last j
  have h2 : pderiv l (Xi D (D.p j)) = ∑ i, pderiv l (Xv D i) * pderiv i (D.p j) + Xi D (pderiv l (D.p j)) := by
    rw [Xi_apply, Xi_apply, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pd_comm l i]; ring
  have h3 : ∑ i, Kh D l i * pderiv i (D.p j) = pderiv l (del D) * Xi D (D.p j) - del D * ∑ i, pderiv l (Xv D i) * pderiv i (D.p j) := by
    rw [Xi_apply, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Kh_app]; ring
  have h4 : ∑ i, pderiv l (Xv D i) * pderiv i (D.p j) = pderiv l (Xi D (D.p j)) - Xi D (pderiv l (D.p j)) := by rw [h2]; ring
  rw [h3, h4, h1]
  split_ifs
  · ring
  · rw [map_zero]; ring
variable {Γ : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (hΓ : ∀ i j, uu D i j = del D * aeval D.p (Γ i j))
noncomputable def XJ : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ) := Matrix.of fun s j => Xi D (pderiv s (D.p j))
include hΓ in
theorem J_XJ : Jac D.p * XJ D = del D • Γ.map (aeval D.p) := by
  ext1 i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← hΓ i j, uu_def]; rfl
include hΓ in
theorem XJ_eq : XJ D = (Jac D.p).adjugate * Γ.map (aeval D.p) := by
  have h1 := congrArg (fun M => (Jac D.p).adjugate * M) (J_XJ D hΓ)
  simp only [← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul, Matrix.mul_smul] at h1
  exact smul_right_injective _ (del_ne D) h1
theorem Kh_Jt : Kh D * (Jac D.p)ᵀ = del D • XJ D := by
  ext1 l j
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  exact Kh_J D l j
noncomputable def Ps (G : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ) :=
  (Jac D.p)ᵀ * G.map (aeval D.p) * Jac D.p
variable {G : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (hG : Γ * G = 1)
include hΓ hG in
theorem Kh_Ps : Kh D * Ps D G = (del D ^ 2) • 1 := by
  have h1 : Γ.map (aeval D.p) * G.map (aeval D.p) = 1 := by
    rw [← Matrix.map_mul, hG]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  rw [Ps, ← mul_assoc, ← mul_assoc, Kh_Jt, XJ_eq D hΓ, smul_mul_assoc, smul_mul_assoc, mul_assoc (Jac D.p).adjugate, h1, mul_one, adjugate_mul,
    smul_smul, pow_two]; rfl
theorem P_inv' (w : W) (x : Fin n → ℂ) : D.P (D.act w x) = D.P x := funext fun j => D.inv w x j
theorem Ps_ev (x : Fin n → ℂ) : (eval x).mapMatrix (Ps D G) = (D.J x)ᵀ * (eval (D.P x)).mapMatrix G * D.J x := by
  have h1 : (eval x).mapMatrix (G.map (aeval D.p)) = (eval (D.P x)).mapMatrix G := by
    ext i j; exact NCL.eval_aeval D.p (G i j) x
  have h2 : (eval x).mapMatrix (Jac D.p)ᵀ = (D.J x)ᵀ := by rw [← J_eq]; rfl
  rw [Ps, map_mul, map_mul, h1, h2, J_eq]
theorem Ps_act (w : W) (x : Fin n → ℂ) :
    (eval (D.act w x)).mapMatrix (Ps D G) = D.R w * (eval x).mapMatrix (Ps D G) * (D.R w)ᵀ := by
  rw [Ps_ev, Ps_ev, J_act, P_inv', transpose_mul, transpose_transpose]
  simp only [mul_assoc]
variable (β : Refl W → NCL.EV n) (hβ : ∀ s, IsReflIn (β s) s.1) (hρ : D.ρ = NCL.matH W) (hβ1 : ∀ s, ‖β s‖ = 1)
noncomputable def Bc (b : NCL.EV n) (i : Fin n) : MvPolynomial (Fin n) ℂ := C (NCL.cr b.ofLp i)
theorem pd_lf (b : NCL.EV n) (j : Fin n) : pderiv j (lf b) = Bc b j := by
  rw [lf, map_sum, Finset.sum_eq_single j]
  · rw [der_C_mul, pderiv_X_self, mul_one]; rfl
  · intro i _ hi; rw [der_C_mul, pderiv_X_of_ne hi, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
theorem Bc_one {b : NCL.EV n} (hb : ‖b‖ = 1) : ∑ i, Bc b i * Bc b i = 1 := by
  have h := cr_one hb
  rw [dotProduct] at h
  simp only [Bc, ← C_mul, ← map_sum]
  rw [h, C_1]
include hβ hρ hβ1 in
theorem X_dec (s : Refl W) : ∃ Y : Fin n → MvPolynomial (Fin n) ℂ, ∀ i, Xv D i = lf (β s) * Y i + Bc (β s) i * Xi D (lf (β s)) := by
  have h : ∀ i, lf (β s) ∣ Xv D i - Bc (β s) i * Xi D (lf (β s)) := fun i => dvd_of_vanish (hβ s).1 fun x hx => by
    have h1 : NCL.cmat s.1 *ᵥ x = x := (fix_iff (hβ s) x).mpr hx
    have h2 := Xx_act D hρ ⟨s.1, s.2.1⟩ x
    have h2' : Xx D x = (NCL.cmat s.1).det • (NCL.cmat s.1 *ᵥ Xx D x) := by
      conv_lhs => rw [← h1]
      exact h2
    rw [det_refl (hβ s), NCL.creflG (hβ s), cr_one (hβ1 s), div_one] at h2'
    have h3 := congrFun h2' i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h3
    rw [map_sub, map_mul, eval_Xi_lf]
    have h4 : eval x (Bc (β s) i) = NCL.cr (β s).ofLp i := eval_C _
    rw [h4]
    change Xx D x i - NCL.cr (β s).ofLp i * (NCL.cr (β s).ofLp ⬝ᵥ Xx D x) = 0
    linear_combination h3 / 2
  choose Y hY using h
  exact ⟨Y, fun i => by rw [← hY i]; ring⟩
include hβ hρ hβ1 in
theorem del_dec (s : Refl W) : ∃ δ' : MvPolynomial (Fin n) ℂ, del D = lf (β s) * δ' ∧ ¬ lf (β s) ∣ δ' := by
  classical
  obtain ⟨c, hc, hdel⟩ := del_eq β hβ D hρ hβ1
  have hp : Prime (lf (β s)) := (lf_irr (hβ s).1).prime
  refine ⟨C c * ∏ t ∈ Finset.univ.erase s, lf (β t), ?_, fun h => ?_⟩
  · rw [hdel, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]; ring
  · rcases hp.dvd_or_dvd h with h1 | h1
    · exact hp.not_isUnit (isUnit_of_dvd_unit h1 ((isUnit_iff_ne_zero.mpr hc).map C))
    · obtain ⟨t, ht, h2⟩ := hp.exists_mem_finset_dvd h1
      exact (Finset.ne_of_mem_erase ht) (Subtype.ext (refl_eq (hβ s) (hβ t) h2)).symm
noncomputable def kap (s : Refl W) (j : Fin n) : MvPolynomial (Fin n) ℂ :=
  Xi D (lf (β s)) * pderiv j (del D) - del D * pderiv j (Xi D (lf (β s)))
include hβ hρ hβ1 in
theorem Kh_dec (s : Refl W) : ∃ (A : Fin n → Fin n → MvPolynomial (Fin n) ℂ) (κ' : Fin n → MvPolynomial (Fin n) ℂ) (θ : MvPolynomial (Fin n) ℂ),
    (∀ j i, Kh D j i = lf (β s) ^ 2 * A j i + kap D β s j * Bc (β s) i) ∧ (∀ j, kap D β s j = θ * Bc (β s) j + lf (β s) * κ' j) ∧
    ¬ lf (β s) ∣ θ ∧ ¬ lf (β s) ∣ ∑ j, Bc (β s) j * kap D β s j := by
  obtain ⟨Y, hY⟩ := X_dec D β hβ hρ hβ1 s
  obtain ⟨δ', hδ, hnδ⟩ := del_dec D β hβ hρ hβ1 s
  have hp : Prime (lf (β s)) := (lf_irr (hβ s).1).prime
  have hd : ∀ j, pderiv j (del D) = Bc (β s) j * δ' + lf (β s) * pderiv j δ' := fun j => by
    rw [hδ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, pd_lf]; ring
  have hc : ∀ j i, pderiv j (Bc (β s) i) = 0 := fun j i => by rw [Bc, pderiv_C]
  have hθ : ¬ lf (β s) ∣ Xi D (lf (β s)) * δ' := fun h => by
    rcases hp.dvd_or_dvd h with h1 | h1
    · exact not_dvd_Xi β hβ D hρ s h1
    · exact hnδ h1
  have hk : ∀ j, kap D β s j = (Xi D (lf (β s)) * δ') * Bc (β s) j + lf (β s) * (Xi D (lf (β s)) * pderiv j δ' - δ' * pderiv j (Xi D (lf (β s)))) := fun j => by
    rw [kap, hd j, hδ]; ring
  refine ⟨fun j i => Y i * pderiv j δ' - δ' * pderiv j (Y i), _, _, fun j i => ?_, hk, hθ, fun h => hθ ?_⟩
  · have h1 : pderiv j (Xv D i) = Bc (β s) j * Y i + lf (β s) * pderiv j (Y i) + Bc (β s) i * pderiv j (Xi D (lf (β s))) := by
      rw [hY i, map_add, Derivation.leibniz, Derivation.leibniz, hc, pd_lf]; simp only [smul_eq_mul]; ring
    rw [Kh_app, h1, kap, hY i, hd j, hδ]; ring
  · have h2 : ∑ j, Bc (β s) j * kap D β s j = (Xi D (lf (β s)) * δ') * ∑ j, Bc (β s) j * Bc (β s) j +
        lf (β s) * ∑ j, Bc (β s) j * (Xi D (lf (β s)) * pderiv j δ' - δ' * pderiv j (Xi D (lf (β s)))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hk j]; ring
    rw [h2, Bc_one (hβ1 s), mul_one] at h
    exact (dvd_add_left (dvd_mul_right _ _)).mp h
include hΓ hG hβ hρ hβ1 in
theorem Ps_left (s : Refl W) (i : Fin n) : lf (β s) ^ 2 ∣ ∑ k, Bc (β s) k * Ps D G k i := by
  obtain ⟨A, κ', θ, h1, h2, h3, h4⟩ := Kh_dec D β hβ hρ hβ1 s
  obtain ⟨δ', hδ, -⟩ := del_dec D β hβ hρ hβ1 s
  have hp : Prime (lf (β s)) := (lf_irr (hβ s).1).prime
  have h5 : ∀ j, lf (β s) ^ 2 ∣ kap D β s j * ∑ k, Bc (β s) k * Ps D G k i := fun j => by
    have h6 := congrFun (congrFun (Kh_Ps D hΓ hG) j) i
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h6
    have h7 : ∑ k, Kh D j k * Ps D G k i = lf (β s) ^ 2 * ∑ k, A j k * Ps D G k i + kap D β s j * ∑ k, Bc (β s) k * Ps D G k i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [h1 j k]; ring
    refine (dvd_add_right (dvd_mul_right (lf (β s) ^ 2) (∑ k, A j k * Ps D G k i))).mp ?_
    rw [← h7, h6, hδ]
    exact ⟨δ' ^ 2 * (1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) j i, by ring⟩
  refine hp.pow_dvd_of_dvd_mul_left 2 h4 ?_
  rw [Finset.sum_mul]
  exact Finset.dvd_sum fun j _ => by rw [mul_assoc]; exact (h5 j).mul_left _
include hΓ hG hβ hρ hβ1 in
theorem Ps_right (s : Refl W) (i : Fin n) : lf (β s) ∣ ∑ k, Ps D G i k * Bc (β s) k := by
  obtain ⟨A, κ', θ, h1, h2, h3, h4⟩ := Kh_dec D β hβ hρ hβ1 s
  obtain ⟨δ', hδ, -⟩ := del_dec D β hβ hρ hβ1 s
  have hp : Prime (lf (β s)) := (lf_irr (hβ s).1).prime
  have hPK := (mul_swap (pow_ne_zero 2 (del_ne D)) (Kh_Ps D hΓ hG)).2
  have h5 : lf (β s) ∣ ∑ k, Ps D G i k * kap D β s k := by
    have h6 : ∀ l, ∑ k, Ps D G i k * Kh D k l = del D ^ 2 * (1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) i l := fun l => by
      have := congrFun (congrFun hPK i) l
      rwa [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at this
    have h7 : ∑ l, (∑ k, Ps D G i k * Kh D k l) * Bc (β s) l =
        lf (β s) ^ 2 * ∑ l, ∑ k, Ps D G i k * A k l * Bc (β s) l + (∑ k, Ps D G i k * kap D β s k) * ∑ l, Bc (β s) l * Bc (β s) l := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [h1 k l]; ring
    rw [Bc_one (hβ1 s), mul_one] at h7
    have h8 : ∑ k, Ps D G i k * kap D β s k = ∑ l, (∑ k, Ps D G i k * Kh D k l) * Bc (β s) l -
        lf (β s) ^ 2 * ∑ l, ∑ k, Ps D G i k * A k l * Bc (β s) l := by rw [h7]; ring
    rw [h8]
    refine dvd_sub (Finset.dvd_sum fun l _ => ?_) ((dvd_pow_self _ two_ne_zero).mul_right _)
    rw [h6 l, hδ]
    exact ⟨lf (β s) * δ' ^ 2 * (1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) i l * Bc (β s) l, by ring⟩
  have h9 : ∑ k, Ps D G i k * kap D β s k = θ * (∑ k, Ps D G i k * Bc (β s) k) + lf (β s) * ∑ k, Ps D G i k * κ' k := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [h2 k]; ring
  rw [h9] at h5
  exact (hp.dvd_or_dvd ((dvd_add_left (dvd_mul_right _ _)).mp h5)).resolve_left h3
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
variable {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} [Fintype W] [Fintype (Refl W)] (D : NCL.Dat (Fin n) W)
variable {Γ G : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (hΓ : ∀ i j, uu D i j = del D * aeval D.p (Γ i j)) (hG : Γ * G = 1)
variable (β : Refl W → NCL.EV n) (hβ : ∀ s, IsReflIn (β s) s.1) (hρ : D.ρ = NCL.matH W) (hβ1 : ∀ s, ‖β s‖ = 1)
include hβ hρ hβ1 in
theorem rho_odd (s : Refl W) {r : Fin n → MvPolynomial (Fin n) ℂ} (hr : ∀ i, ∑ k, Bc (β s) k * Ps D G k i = lf (β s) ^ 2 * r i) (j : Fin n) :
    lf (β s) ∣ r j - Bc (β s) j * ∑ k, r k * Bc (β s) k := by
  have hB : ∀ (x : Fin n → ℂ) i, eval x (Bc (β s) i) = NCL.cr (β s).ofLp i := fun x i => eval_C _
  have hu : ∀ (x : Fin n → ℂ), NCL.cr (β s).ofLp ᵥ* (eval x).mapMatrix (Ps D G) = fun i => (NCL.cr (β s).ofLp ⬝ᵥ x) ^ 2 * eval x (r i) := fun x => funext fun i => by
    have h := congrArg (eval x) (hr i)
    rw [map_sum, map_mul, map_pow, eval_lf] at h
    rw [← h, vecMul, dotProduct]
    exact Finset.sum_congr rfl fun k _ => by rw [map_mul, hB]; rfl
  have hR : NCL.cr (β s).ofLp ᵥ* NCL.cmat s.1 = -NCL.cr (β s).ofLp := dotProduct_eq _ _ fun y => by
    rw [← dotProduct_mulVec, dot_refl (hβ s), neg_dotProduct]
  have hact : ∀ x : Fin n → ℂ, (eval (NCL.cmat s.1 *ᵥ x)).mapMatrix (Ps D G) = NCL.cmat s.1 * (eval x).mapMatrix (Ps D G) * (NCL.cmat s.1)ᵀ := fun x => by
    have h := Ps_act D (G := G) ⟨s.1, s.2.1⟩ x
    rwa [act_eq D hρ, R_eq D hρ] at h
  have hr1 : ∀ x : Fin n → ℂ, Off β x → ∀ i, eval (NCL.cmat s.1 *ᵥ x) (r i) =
      -eval x (r i) + 2 * (NCL.cr (β s).ofLp ⬝ᵥ fun k => eval x (r k)) * NCL.cr (β s).ofLp i := fun x hx i => by
    have h1 := hu (NCL.cmat s.1 *ᵥ x)
    rw [hact, ← vecMul_vecMul, ← vecMul_vecMul, hR, neg_vecMul, neg_vecMul, vecMul_transpose, hu x, NCL.creflG (hβ s), cr_one (hβ1 s), div_one,
      dot_refl (hβ s)] at h1
    have h2 := congrFun h1 i
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h2
    have h3 : (NCL.cr (β s).ofLp ⬝ᵥ fun i => (NCL.cr (β s).ofLp ⬝ᵥ x) ^ 2 * eval x (r i)) =
        (NCL.cr (β s).ofLp ⬝ᵥ x) ^ 2 * (NCL.cr (β s).ofLp ⬝ᵥ fun k => eval x (r k)) := by
      rw [show (fun i => (NCL.cr (β s).ofLp ⬝ᵥ x) ^ 2 * eval x (r i)) = ((NCL.cr (β s).ofLp ⬝ᵥ x) ^ 2) • fun k => eval x (r k) from rfl,
        dotProduct_smul, smul_eq_mul]
    rw [h3] at h2
    refine mul_left_cancel₀ (pow_ne_zero 2 (hx s)) ?_
    linear_combination -h2
  have hT : ∀ x : Fin n → ℂ, eval x (r j - Bc (β s) j * ∑ k, r k * Bc (β s) k) =
      eval x (r j) - NCL.cr (β s).ofLp j * (NCL.cr (β s).ofLp ⬝ᵥ fun k => eval x (r k)) := fun x => by
    rw [map_sub, map_mul, hB, map_sum, dotProduct]
    congr 2
    exact Finset.sum_congr rfl fun k _ => by rw [map_mul, hB]; ring
  have hodd : NCL.sub (NCL.cmat s.1) (r j - Bc (β s) j * ∑ k, r k * Bc (β s) k) = -(r j - Bc (β s) j * ∑ k, r k * Bc (β s) k) :=
    eq_off β hβ fun x hx => by
      rw [NCL.eval_sub, map_neg, hT, hT]
      have h1 : (fun k => eval (NCL.cmat s.1 *ᵥ x) (r k)) =
          (2 * (NCL.cr (β s).ofLp ⬝ᵥ fun k => eval x (r k))) • NCL.cr (β s).ofLp - fun k => eval x (r k) := funext fun i => by
        rw [hr1 x hx i, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [h1, dotProduct_sub, dotProduct_smul, cr_one (hβ1 s), hr1 x hx j, smul_eq_mul]; ring
  refine alt_dvd (hβ s) fun x => ?_
  have h1 := congrArg (eval x) hodd
  rwa [NCL.eval_sub, map_neg] at h1
noncomputable def Rl (G : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) (σ : Refl W → Fin n → MvPolynomial (Fin n) ℂ) (l i j : Fin n) : MvPolynomial (Fin n) ℂ :=
  pderiv l (Ps D G i j) - ∑ t, 2 * Bc (β t) l * σ t i * Bc (β t) j
variable {σ : Refl W → Fin n → MvPolynomial (Fin n) ℂ} (hσ : ∀ s i, ∑ k, Ps D G i k * Bc (β s) k = lf (β s) * σ s i)
include hΓ hG hβ hρ hβ1 hσ in
theorem Rl_dvd (s : Refl W) (l j : Fin n) : lf (β s) ^ 2 ∣ ∑ i, Bc (β s) i * Rl D β G σ l i j := by
  classical
  choose r hr using fun i => Ps_left D hΓ hG β hβ hρ hβ1 s i
  obtain ⟨T', hT'⟩ := rho_odd D β hβ hρ hβ1 s hr j
  have hp : Prime (lf (β s)) := (lf_irr (hβ s).1).prime
  have hm : ∀ t, lf (β t) * ∑ i, Bc (β s) i * σ t i = lf (β s) ^ 2 * ∑ k, r k * Bc (β t) k := fun t => by
    have h1 : lf (β t) * ∑ i, Bc (β s) i * σ t i = ∑ i, ∑ k, Bc (β s) i * (Ps D G i k * Bc (β t) k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, hσ t i]; ring
    rw [h1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, ← hr k, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hm1 : ∑ i, Bc (β s) i * σ s i = lf (β s) * ∑ k, r k * Bc (β s) k := mul_left_cancel₀ hp.ne_zero (by rw [hm s]; ring)
  have hm2 : ∀ t, t ≠ s → lf (β s) ^ 2 ∣ ∑ i, Bc (β s) i * σ t i := fun t ht => by
    refine hp.pow_dvd_of_dvd_mul_left 2 (fun h => ht (Subtype.ext (refl_eq (hβ s) (hβ t) h)).symm) ?_
    rw [hm t]; exact dvd_mul_right _ _
  have h1 : ∑ i, Bc (β s) i * Rl D β G σ l i j =
      pderiv l (∑ i, Bc (β s) i * Ps D G i j) - ∑ t, 2 * Bc (β t) l * (∑ i, Bc (β s) i * σ t i) * Bc (β t) j := by
    have h2 : ∑ t, 2 * Bc (β t) l * (∑ i, Bc (β s) i * σ t i) * Bc (β t) j = ∑ i, Bc (β s) i * ∑ t, 2 * Bc (β t) l * σ t i * Bc (β t) j := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring
    rw [h2, map_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Rl, Bc, der_C_mul]; ring
  rw [h1, hr j, ← Finset.add_sum_erase _ _ (Finset.mem_univ s), hm1]
  have h3 : pderiv l (lf (β s) ^ 2 * r j) = 2 * lf (β s) * Bc (β s) l * r j + lf (β s) ^ 2 * pderiv l (r j) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow, pd_lf]; simp only [smul_eq_mul, nsmul_eq_mul]; push_cast; ring
  have h4 : pderiv l (lf (β s) ^ 2 * r j) - (2 * Bc (β s) l * (lf (β s) * ∑ k, r k * Bc (β s) k) * Bc (β s) j +
      ∑ t ∈ Finset.univ.erase s, 2 * Bc (β t) l * (∑ i, Bc (β s) i * σ t i) * Bc (β t) j) =
      lf (β s) ^ 2 * (2 * Bc (β s) l * T' + pderiv l (r j)) - ∑ t ∈ Finset.univ.erase s, 2 * Bc (β t) l * (∑ i, Bc (β s) i * σ t i) * Bc (β t) j := by
    rw [h3]; linear_combination (2 * lf (β s) * Bc (β s) l) * hT'
  rw [h4]
  refine dvd_sub (dvd_mul_right _ _) (Finset.dvd_sum fun t ht => ?_)
  exact ((hm2 t (Finset.ne_of_mem_erase ht)).mul_left _).mul_right _
theorem Kh_HX (j i : Fin n) : HX (Kh D j i) (2 * Nd D - D.h) := by
  have h1 : (Nx D : ℂ) + D.h = Nd D + 1 := by exact_mod_cast Nx_eq D
  have hX : HX (Xv D i) (Nx D : ℂ) := HX.of_hom (Xv_hom D i)
  have hd : HX (del D) (Nd D : ℂ) := HX.of_hom (del_hom D)
  rw [Kh_app]
  exact ((hX.mul (hd.pd j)).congr (by linear_combination h1)).sub ((hd.mul (hX.pd j)).congr (by linear_combination h1))
include hΓ hG in
theorem Ps_HX (i j : Fin n) : HX (Ps D G i j) (D.h : ℂ) := by
  have hKP := Kh_Ps D hΓ hG
  have hdet := (mul_swap (pow_ne_zero 2 (del_ne D)) hKP).1
  have hd : HX (del D ^ 2) (2 * Nd D : ℂ) := by
    rw [pow_two]; exact ((HX.of_hom (del_hom D)).mul (HX.of_hom (del_hom D))).congr (by ring)
  have h1 : Kh D *ᵥ (fun k => eux (Ps D G k j) - C (D.h : ℂ) * Ps D G k j) = 0 := funext fun m => by
    have h2 : ∑ k, Kh D m k * Ps D G k j = del D ^ 2 * (1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) m j := by
      have := congrFun (congrFun hKP m) j
      rwa [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at this
    have h3 := congrArg eux h2
    have h4 : eux (del D ^ 2 * (1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) m j) =
        C (2 * Nd D : ℂ) * (del D ^ 2 * (1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) m j) := by
      have hd' : eux (del D ^ 2) = C (2 * Nd D : ℂ) * del D ^ 2 := hd
      rw [Matrix.one_apply]
      split_ifs
      · rw [mul_one, hd']
      · rw [mul_zero, map_zero, mul_zero]
    rw [h4, ← h2, map_sum, Finset.mul_sum] at h3
    rw [mulVec, dotProduct, Pi.zero_apply]
    have h5 : ∀ k, Kh D m k * (eux (Ps D G k j) - C (D.h : ℂ) * Ps D G k j) =
        eux (Kh D m k * Ps D G k j) - C (2 * Nd D : ℂ) * (Kh D m k * Ps D G k j) := fun k => by
      have hK : eux (Kh D m k) = C (2 * Nd D - D.h : ℂ) * Kh D m k := Kh_HX D m k
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hK, C_sub]; ring
    rw [Finset.sum_congr rfl fun k _ => h5 k, Finset.sum_sub_distrib, h3, sub_self]
  exact sub_eq_zero.mp (congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet h1) i)
theorem Bc_HX (b : NCL.EV n) (i : Fin n) : HX (Bc b i) 0 := by
  unfold HX; rw [Bc, derivation_C, C_0, zero_mul]
include hΓ hG hβ hρ hβ1 hσ in
theorem dPs (l i j : Fin n) : pderiv l (Ps D G i j) = ∑ t, 2 * Bc (β t) l * σ t i * Bc (β t) j := by
  have hKP := Kh_Ps D hΓ hG
  have hdet := (mul_swap (pow_ne_zero 2 (del_ne D)) hKP).1
  have hσH : ∀ t i, HX (σ t i) ((D.h : ℂ) - 1) := fun t i => by
    have h1 : HX (lf (β t)) 1 := (HX.of_hom (lf_hom (β t))).congr Nat.cast_one
    refine h1.cancel (lf_irr (hβ t).1).ne_zero ?_
    rw [← hσ t i]
    exact HX.sum _ _ _ fun k _ => ((Ps_HX D hΓ hG i k).mul (Bc_HX _ _)).congr (add_zero _)
  have hRH : ∀ i, HX (Rl D β G σ l i j) ((D.h : ℂ) - 1) := fun i => by
    refine ((Ps_HX D hΓ hG i j).pd l).sub (HX.sum _ _ _ fun t _ => ?_)
    have h1 : 2 * Bc (β t) l * σ t i * Bc (β t) j = C (2 * NCL.cr (β t).ofLp l * NCL.cr (β t).ofLp j) * σ t i := by
      rw [Bc, Bc, C_mul, C_mul, map_ofNat]; ring
    rw [h1]; exact (hσH t i).C_mul _
  have hZ : ∀ m, ∑ i, Kh D m i * Rl D β G σ l i j = 0 := fun m => by
    obtain ⟨c, hc, hdel⟩ := del_eq β hβ D hρ hβ1
    have h1 : ∀ s, lf (β s) ^ 2 ∣ ∑ i, Kh D m i * Rl D β G σ l i j := fun s => by
      obtain ⟨A, κ', θ, h1, -, -, -⟩ := Kh_dec D β hβ hρ hβ1 s
      have h2 : ∑ i, Kh D m i * Rl D β G σ l i j = lf (β s) ^ 2 * ∑ i, A m i * Rl D β G σ l i j +
          kap D β s m * ∑ i, Bc (β s) i * Rl D β G σ l i j := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [h1 m i]; ring
      rw [h2]
      exact dvd_add (dvd_mul_right _ _) ((Rl_dvd D hΓ hG β hβ hρ hβ1 hσ s l j).mul_left _)
    have h2 : ∏ s, lf (β s) ^ 2 ∣ ∑ i, Kh D m i * Rl D β G σ l i j := Fintype.prod_dvd_of_isRelPrime (pw_rel β hβ 2) h1
    have h3 : del D ^ 2 = C (c ^ 2) * ∏ s, lf (β s) ^ 2 := by rw [hdel, mul_pow, Finset.prod_pow, C_pow]
    have h4 : del D ^ 2 ∣ ∑ i, Kh D m i * Rl D β G σ l i j := by
      rw [h3]; exact (IsUnit.mul_left_dvd ((isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hc)).map C)).mpr h2
    obtain ⟨z, hz⟩ := h4
    have h5 : HX (del D ^ 2) (2 * Nd D : ℂ) := by
      rw [pow_two]; exact ((HX.of_hom (del_hom D)).mul (HX.of_hom (del_hom D))).congr (by ring)
    have h6 : HX (del D ^ 2 * z) (2 * Nd D - 1 : ℂ) := by
      rw [← hz]; exact HX.sum _ _ _ fun i _ => ((Kh_HX D m i).mul (hRH i)).congr (by ring)
    have h7 : HX z (-1) := (h5.cancel (pow_ne_zero 2 (del_ne D)) h6).congr (by ring)
    have h8 : z = 0 := h7.zero fun k hk => by
      have h9 : ((k + 1 : ℕ) : ℂ) = 0 := by push_cast; rw [hk]; ring
      exact absurd h9 (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
    rw [hz, h8, mul_zero]
  have h1 : Kh D *ᵥ (fun i => Rl D β G σ l i j) = 0 := funext hZ
  exact sub_eq_zero.mp (congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet h1) i)
theorem pd_one (i : Fin n) : pderiv i (D.p D.one) = X i := NCL.pext fun x => by
  rw [eval_X]; exact congrFun (D.grad_one x) i
theorem Xi_X (l : Fin n) : Xi D (X l) = Xv D l := by
  rw [Xi_apply, Finset.sum_eq_single l]
  · rw [pderiv_X_self, mul_one]
  · intro b _ hb; rw [pderiv_X_of_ne (Ne.symm hb), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
theorem Kh_x (l : Fin n) : ∑ i, Kh D l i * X i = del D * Xv D l := by
  have h := Kh_J D l D.one
  simp only [pd_one, Xi_X] at h
  exact h
include hΓ hG in
theorem Ps_Xv (i : Fin n) : ∑ k, Ps D G i k * Xv D k = del D * X i := by
  have hPK := (mul_swap (pow_ne_zero 2 (del_ne D)) (Kh_Ps D hΓ hG)).2
  have h1 : ∑ k, Ps D G i k * (∑ l, Kh D k l * X l) = del D ^ 2 * X i := by
    have h2 : ∀ l, ∑ k, Ps D G i k * Kh D k l = del D ^ 2 * (1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) i l := fun l => by
      have := congrFun (congrFun hPK i) l
      rwa [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at this
    have h3 : ∑ k, Ps D G i k * (∑ l, Kh D k l * X l) = ∑ l, (∑ k, Ps D G i k * Kh D k l) * X l := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
    rw [h3, Finset.sum_eq_single i]
    · rw [h2, Matrix.one_apply_eq, mul_one]
    · intro b _ hb; rw [h2, Matrix.one_apply_ne (Ne.symm hb), mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine mul_left_cancel₀ (del_ne D) ?_
  rw [Finset.mul_sum, ← mul_assoc, ← pow_two, ← h1]
  exact Finset.sum_congr rfl fun k _ => by rw [Kh_x]; ring
include hΓ hG hβ hρ hβ1 in
theorem st_X {x : Fin n → ℂ} (hx : Off β x) (l k : Fin n) :
    eval x (del D) * st β x (Xx D x) (Pi.single l 1) k = eval x (Kh D k l) + eval x (Kh D l k) := by
  choose σ hσ using fun s i => Ps_right D hΓ hG β hβ hρ hβ1 s i
  have hd : eval x (del D) ≠ 0 := by rw [eval_del]; exact J_ne D β hβ hρ hβ1 hx
  have hB : ∀ s i, eval x (Bc (β s) i) = NCL.cr (β s).ofLp i := fun s i => eval_C _
  have hσx : ∀ t i, eval x (σ t i) = (∑ m, eval x (Ps D G i m) * NCL.cr (β t).ofLp m) / (NCL.cr (β t).ofLp ⬝ᵥ x) := fun t i => by
    have h := congrArg (eval x) (hσ t i)
    rw [map_sum, map_mul, eval_lf] at h
    rw [eq_div_iff (hx t), mul_comm, ← h]
    exact Finset.sum_congr rfl fun m _ => by rw [map_mul, hB]
  have h1 : ∀ i, ∑ m, eval x (Ps D G i m) * (st β x (Xx D x) (Pi.single l 1) m + eval x (pderiv l (Xv D m))) =
      eval x (pderiv l (del D)) * x i + eval x (del D) * (Pi.single l 1 : Fin n → ℂ) i := fun i => by
    have h2 := congrArg (fun q => eval x (pderiv l q)) (Ps_Xv D hΓ hG i)
    have h3 : pderiv l (del D * X i) = pderiv l (del D) * X i + del D * C ((Pi.single l 1 : Fin n → ℂ) i) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_X]
      by_cases hil : i = l
      · rw [hil, Pi.single_eq_same, Pi.single_eq_same, C_1]; ring
      · rw [Pi.single_eq_of_ne hil, Pi.single_eq_of_ne hil, C_0]; ring
    have h4 : pderiv l (∑ m, Ps D G i m * Xv D m) =
        ∑ m, ((∑ t, 2 * Bc (β t) l * σ t i * Bc (β t) m) * Xv D m + Ps D G i m * pderiv l (Xv D m)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, dPs D hΓ hG β hβ hρ hβ1 hσ]; ring
    simp only [h3, h4] at h2
    rw [map_sum, map_add, map_mul, map_mul, eval_X, eval_C] at h2
    rw [← h2]
    have h5 : ∑ m, eval x ((∑ t, 2 * Bc (β t) l * σ t i * Bc (β t) m) * Xv D m + Ps D G i m * pderiv l (Xv D m)) =
        ∑ t, 2 * NCL.cr (β t).ofLp l * eval x (σ t i) * (NCL.cr (β t).ofLp ⬝ᵥ Xx D x) + ∑ m, eval x (Ps D G i m) * eval x (pderiv l (Xv D m)) := by
      simp only [map_add, map_mul, map_sum, Finset.sum_add_distrib, Finset.sum_mul, hB, map_ofNat]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [Xx]; ring
    have h6 : ∑ m, eval x (Ps D G i m) * st β x (Xx D x) (Pi.single l 1) m =
        ∑ t, 2 * NCL.cr (β t).ofLp l * eval x (σ t i) * (NCL.cr (β t).ofLp ⬝ᵥ Xx D x) := by
      simp only [st_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hσx t i, dotProduct_single_one, mul_div_assoc', div_mul_eq_mul_div, eq_div_iff (hx t), Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      have := hx t
      field_simp
    rw [h5]
    simp only [mul_add, Finset.sum_add_distrib]
    rw [h6]
  have hKP : ∀ i, ∑ m, eval x (Kh D k m) * eval x (Ps D G m i) = eval x (del D) ^ 2 * (1 : Matrix (Fin n) (Fin n) ℂ) k i := fun i => by
    have h2 := congrArg (eval x) (congrFun (congrFun (Kh_Ps D hΓ hG) k) i)
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, map_pow] at h2
    have h3 : eval x ((1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) k i) = (1 : Matrix (Fin n) (Fin n) ℂ) k i := by
      rw [Matrix.one_apply, Matrix.one_apply]; split_ifs
      · rw [map_one]
      · rw [map_zero]
    rw [← h3, ← h2]
    exact Finset.sum_congr rfl fun m _ => by rw [map_mul]
  have h7 : ∑ i, eval x (Kh D k i) * (∑ m, eval x (Ps D G i m) * (st β x (Xx D x) (Pi.single l 1) m + eval x (pderiv l (Xv D m)))) =
      eval x (del D) ^ 2 * (st β x (Xx D x) (Pi.single l 1) k + eval x (pderiv l (Xv D k))) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_eq_single k]
    · have := hKP k
      rw [Matrix.one_apply_eq, mul_one] at this
      rw [← this, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    · intro m _ hm
      have := hKP m
      rw [Matrix.one_apply_ne (Ne.symm hm), mul_zero] at this
      rw [Finset.sum_congr rfl fun i _ => show eval x (Kh D k i) * (eval x (Ps D G i m) * (st β x (Xx D x) (Pi.single l 1) m + eval x (pderiv l (Xv D m)))) =
        eval x (Kh D k i) * eval x (Ps D G i m) * (st β x (Xx D x) (Pi.single l 1) m + eval x (pderiv l (Xv D m))) by ring, ← Finset.sum_mul, this, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h8 : ∑ i, eval x (Kh D k i) * (eval x (pderiv l (del D)) * x i + eval x (del D) * (Pi.single l 1 : Fin n → ℂ) i) =
      eval x (pderiv l (del D)) * (eval x (del D) * eval x (Xv D k)) + eval x (del D) * eval x (Kh D k l) := by
    have h9 := congrArg (eval x) (Kh_x D k)
    rw [map_sum, map_mul] at h9
    rw [← h9, Finset.mul_sum]
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by rw [map_mul, eval_X]; ring
    · rw [Finset.sum_eq_single l]
      · rw [Pi.single_eq_same, mul_one]; ring
      · intro b _ hb; rw [Pi.single_eq_of_ne hb, mul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
  have h9 : eval x (del D) ^ 2 * (st β x (Xx D x) (Pi.single l 1) k + eval x (pderiv l (Xv D k))) =
      eval x (pderiv l (del D)) * (eval x (del D) * eval x (Xv D k)) + eval x (del D) * eval x (Kh D k l) := by
    rw [← h7, ← h8]; exact Finset.sum_congr rfl fun i _ => by rw [h1 i]
  have h10 : eval x (Kh D l k) = eval x (Xv D k) * eval x (pderiv l (del D)) - eval x (del D) * eval x (pderiv l (Xv D k)) := by
    rw [Kh_app, map_sub, map_mul, map_mul]
  refine mul_left_cancel₀ hd ?_
  rw [h10]
  linear_combination h9
include hΓ in
theorem Gm_sym (i j : Fin n) : Γ i j + Γ j i = D.etap i j := by
  have h1 : pderiv D.last (D.Bp i j) = D.etap i j := NCL.pext fun z => by rw [eval_etap]; exact D.grad_last z i j
  rw [← h1]
  refine D.aeval_inj ?_
  refine mul_left_cancel₀ (del_ne D) ?_
  have hB : aeval D.p (D.Bp i j) = ∑ s, pderiv s (D.p i) * pderiv s (D.p j) := (D.exists_Bp.choose_spec i j).symm
  rw [← Xi_aeval, hB, map_add, mul_add, ← hΓ i j, ← hΓ j i, uu_def, uu_def, map_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
variable {Cm : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
  (hCx : ∀ x, Off β x → ∀ i j, tri β x (Xx D x) (gp D i x) (gp D j x) = eval x (del D) * eval (D.P x) (Cm i j))
include hΓ hG hβ hρ hβ1 hCx in
theorem Cm_eq (i j : Fin n) : Cm i j = D.etap i j := by
  rw [← Gm_sym D hΓ i j]
  refine D.aeval_inj (eq_off β hβ fun x hx => ?_)
  have hd : eval x (del D) ≠ 0 := by rw [eval_del]; exact J_ne D β hβ hρ hβ1 hx
  have h1 : ∀ k, eval x (del D) * st β x (Xx D x) (gp D j x) k = ∑ l, gp D j x l * (eval x (Kh D l k) + eval x (Kh D k l)) := fun k => by
    have h2 : st β x (Xx D x) (gp D j x) k = gp D j x ⬝ᵥ st β x (Xx D x) (Pi.single k 1) := by
      rw [dot_st, tri_comm23]; rfl
    rw [h2, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [← st_X D hΓ hG β hβ hρ hβ1 hx k l]; ring
  have hKJ : ∀ l j, ∑ i, eval x (Kh D l i) * gp D j x i = eval x (del D) * eval x (Xi D (pderiv l (D.p j))) := fun l j => by
    have h := congrArg (eval x) (Kh_J D l j)
    rw [map_sum, map_mul] at h
    rw [← h]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; rfl
  have hU : ∀ i j, ∑ k, gp D i x k * eval x (Xi D (pderiv k (D.p j))) = eval x (del D) * eval (D.P x) (Γ i j) := fun i j => by
    have h := congrArg (eval x) (hΓ i j)
    rw [uu_def, map_sum, map_mul, NCL.eval_aeval] at h
    refine Eq.trans ?_ h
    exact Finset.sum_congr rfl fun k _ => by rw [map_mul]; rfl
  have h3 : eval x (del D) * (gp D i x ⬝ᵥ st β x (Xx D x) (gp D j x)) = eval x (del D) * (eval x (del D) * (eval (D.P x) (Γ i j) + eval (D.P x) (Γ j i))) := by
    have h4 : eval x (del D) * (gp D i x ⬝ᵥ st β x (Xx D x) (gp D j x)) = ∑ k, gp D i x k * ∑ l, gp D j x l * (eval x (Kh D l k) + eval x (Kh D k l)) := by
      rw [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [← h1 k]; ring
    have h5 : ∑ k, gp D i x k * ∑ l, gp D j x l * (eval x (Kh D l k) + eval x (Kh D k l)) =
        ∑ k, gp D i x k * (∑ l, eval x (Kh D k l) * gp D j x l) + ∑ l, gp D j x l * (∑ k, eval x (Kh D l k) * gp D i x k) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm (f := fun l k => gp D j x l * (eval x (Kh D l k) * gp D i x k)), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [h4, h5]
    simp only [hKJ]
    have h6 : ∀ i j, ∑ k, gp D i x k * (eval x (del D) * eval x (Xi D (pderiv k (D.p j)))) = eval x (del D) * (eval x (del D) * eval (D.P x) (Γ i j)) := fun i j => by
      rw [← hU i j, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [h6, h6]; ring
  have h7 := mul_left_cancel₀ hd h3
  rw [dot_st, tri_comm23, hCx x hx i j] at h7
  have h8 := mul_left_cancel₀ hd h7
  change eval x (aeval D.p (Cm i j)) = eval x (aeval D.p (Γ i j + Γ j i))
  rw [NCL.eval_aeval, NCL.eval_aeval, map_add]; exact h8
end Star
end FlatStructure
end
