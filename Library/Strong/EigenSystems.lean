/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Strong.Definitions

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. W is a finite irreducible real reflection group on R^n, c a Coxeter element with the order h. A choice (PARKSTRONG.Choice W c 0) is a system theta_1, ..., theta_n of homogeneous polynomials of degree h+1 over C with 0 as the only common zero, with a quotient ring of finite dimension, and with theta(wx) = w theta(x). V^theta is the set of the x with theta(x) = x (VT), and (theta - x) is the ideal of the polynomials theta_i - X_i (pideal). J(p) is the matrix of the partial derivatives of the theta_i at p.

jac_sub. The derivative of X_i with respect to X_j is 1 for i = j and 0 if not. So the Jacobian matrix of theta - x is J - 1.

fixed_singular. Let theta be homogeneous of degree D >= 2 with the only zero 0, and let theta(x) = a x and J(x) u = a u with x, u not 0. Then a is not 0, because theta(x) is not 0. Take s with s^(D-1) = 1/a. Then theta(sx) = s^D a x = s x. The entries of J are homogeneous of degree D-1, so J(sx) = s^(D-1) J(x), and J(sx) u = (1/a) a u = u. So sx is a fixed point, and u is in the kernel of J(sx) - 1.

fix_finite. Let T be homogeneous of degree D >= 2 in N variables with the only zero 0, and put F_t = T_t - X_t. The leading forms T_t have only the zero 0, so there are finitely many polynomials a_1, ..., a_r such that each polynomial f is a sum of terms c_i(F) a_i, with a bound of the degrees (the imported lemma filt). Let Z be a finite set of common zeros of the F_t. A comparison of the dimensions of the spaces of the polynomials of bounded degree (the imported lemmas upper and growth) gives |Z| <= D^N. So the set of all common zeros is finite.

not_reduced_of_singular. Let V^theta be finite, p in V^theta, and let the Jacobian matrix of theta - x at p be singular, with the kernel vector u and u_k not 0. Suppose that the quotient ring is reduced; so (theta - x) is a radical ideal. By interpolation there is a polynomial G with G(p) = 1 and G(y) = 0 at the other points y of V^theta. The polynomial (X_k - p_k) G is 0 on V^theta, so it is in (theta - x) by the Nullstellensatz. Each g in this ideal has g(p) = 0, and its derivative at p in the direction u is 0, since this holds for the generators and is preserved by sums and by products with any polynomial. But the derivative of (X_k - p_k) G at p in the direction u is u_k. This is a contradiction.

thm8_of_eigen, eigen_of_par, thm8_of_par. The hypothesis EigenHsop gives for each W of rank n >= 3 a choice theta with x, u, a as in fixed_singular. The degree h+1 is at least 2, so there is a fixed point sx with a singular Jacobian matrix. By fix_finite the set V^theta is finite, and not_reduced_of_singular shows that the quotient ring is not reduced. The hypothesis ParHsop has one more property of x, namely that each vector fixed by the stabilizer of x is a multiple of x; it is not used. The hypothesis itself is not proved in this file.

=== STATEMENTS
* jac_sub : Let theta_1, ..., theta_n be polynomials in n variables over C and p a point of C^n. The matrix with the entries (d(theta_i - X_i)/dX_j)(p) is the matrix with the entries (d theta_i/dX_j)(p) minus the identity matrix.
  Reader verdict: FAITHFUL
* fixed_singular : Let D >= 2, let theta_1, ..., theta_n be homogeneous polynomials of degree D in n variables over C whose only common zero is 0, and let x, u be nonzero vectors of C^n and a a complex number with theta(x) = a x and J(x) u = a u, where J(x) is the matrix of the partial derivatives (d theta_i/dX_j)(x). Then there is a complex number s, not 0, such that theta(sx) = sx and the determinant of the matrix of the partial derivatives of the theta_i - X_i at sx is 0.
  Reader verdict: FAITHFUL
* fix_finite : Let D >= 2, let S be a finite set of indices and let T_t (t in S) be homogeneous polynomials of degree D in the variables X_t (t in S) over C whose only common zero is 0. Then the set of the points x with T_t(x) = x_t for all t is finite.
  Reader verdict: FAITHFUL
* not_reduced_of_singular : Let theta_1, ..., theta_n be polynomials in n variables over C such that the set of the points x with theta(x) = x is finite, and let p be such a point at which the matrix of the partial derivatives of the theta_i - X_i has the determinant 0. Then the quotient of the polynomial ring by the ideal of the theta_i - X_i is not reduced. (The theta_i need not be homogeneous.)
  Reader verdict: FAITHFUL
* thm8_of_par : This is an implication from the hypothesis ParHsop. Suppose that for all n >= 3, all finite irreducible real reflection groups W on R^n and all Coxeter elements c of W there are a choice theta of degree h+1 (h the order of c; homogeneous, 0 the only common zero, finite quotient, W-equivariant), vectors x and u of C^n that are not 0 and a complex number a such that each vector y that is fixed by all w in W with wx = x is a multiple of x, theta(x) = a x, and J(x) u = a u. Then for all such n, W, c there is a choice theta of degree h+1 such that the quotient of the polynomial ring by the ideal of the theta_i - X_i is not reduced, and there is a point p with theta(p) = p at which the determinant of the matrix of the partial derivatives of the theta_i - X_i is 0.
  Reader verdict: FAITHFUL
-/

/-! # Systems of parameters on eigenspaces

-/

open MvPolynomial Matrix NCCount

open NCL (EV)

namespace NRK1

/-! ## The statements -/
/-- **Proposition B.1 for k = 1**: for every finite irreducible real reflection group `W` of rank `n ≥ 3` and each Coxeter
element `c` (`h = orderOf c`) there is a choice `Θ` as in (2.4) (`PARKSTRONG.Choice W c 0`: homogeneous of degree `h + 1`, `0` the only common
zero, finite quotient, `W`-equivariant) whose fixed-point scheme `C[V]/(Θ - x)` is not reduced, with a point of `V^Θ` at which the Jacobian
matrix of `Θ - x` is singular. This file proves it from a hypothesis (`thm8_of_eigen`); `Library/Strong/` proves the result without one. -/
def Thm8 : Prop :=
  ∀ (n : ℕ) (W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)) (c : W), 3 ≤ n → IsFinIrrRefl W → IsCoxeterElt W c →
    ∃ θ : Fin n → MvPolynomial (Fin n) ℂ, PARKSTRONG.Choice W c 0 θ ∧
      ¬ IsReduced (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal θ) ∧
      ∃ p ∈ C86.VT θ, (Matrix.of fun i j => eval p (pderiv j (θ i - X i))).det = 0

/-- **the hypothesis**: a choice `Θ` and a line `C x` with `Θ(x) = a x` on which `a` is also an eigenvalue of the
derivative `DΘ(x)`. In the hand proof: the hsop in the kernel of the linear form `ell` (one argument for `-1 ∉ W`, another one for `-1 ∈ W`). -/
def EigenHsop : Prop :=
  ∀ (n : ℕ) (W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)) (c : W), 3 ≤ n → IsFinIrrRefl W → IsCoxeterElt W c →
    ∃ θ : Fin n → MvPolynomial (Fin n) ℂ, PARKSTRONG.Choice W c 0 θ ∧
      ∃ (x u : Fin n → ℂ) (a : ℂ), x ≠ 0 ∧ u ≠ 0 ∧ (fun i => eval x (θ i)) = a • x ∧
        (Matrix.of fun i j => eval x (pderiv j (θ i))) *ᵥ u = a • u

section endgame

variable {n : ℕ}

/-- the Jacobian matrix of `Θ - x` is `JΘ - 1` -/
theorem jac_sub (θ : Fin n → MvPolynomial (Fin n) ℂ) (p : Fin n → ℂ) :
    (Matrix.of fun i j => eval p (pderiv j (θ i - X i))) = (Matrix.of fun i j => eval p (pderiv j (θ i))) - 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [pderiv_X]
  · simp [pderiv_X, Pi.single_apply, h, Matrix.one_apply]

/-- if `Θ(x) = a x`, `x ≠ 0`, and `a` is an eigenvalue of `DΘ(x)`, then a multiple `s x ≠ 0` of `x` is a fixed point
of `Θ` at which the Jacobian matrix of `Θ - x` is singular -/
theorem fixed_singular {D : ℕ} (hD : 2 ≤ D) {θ : Fin n → MvPolynomial (Fin n) ℂ}
    (hom : ∀ i, (θ i).IsHomogeneous D) (zero : ∀ x, (∀ i, eval x (θ i) = 0) → x = 0)
    {x u : Fin n → ℂ} {a : ℂ} (hx : x ≠ 0) (hu : u ≠ 0) (hfix : (fun i => eval x (θ i)) = a • x)
    (heig : (Matrix.of fun i j => eval x (pderiv j (θ i))) *ᵥ u = a • u) :
    ∃ s : ℂ, s ≠ 0 ∧ s • x ∈ C86.VT θ ∧ (Matrix.of fun i j => eval (s • x) (pderiv j (θ i - X i))).det = 0 := by
  have hval : ∀ i, eval x (θ i) = a * x i := fun i => by simpa using congrFun hfix i
  have ha : a ≠ 0 := by
    rintro rfl
    exact hx (zero x fun i => by rw [hval i, zero_mul])
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq a⁻¹ (show 0 < D - 1 by omega)
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hs
    exact inv_ne_zero ha hs.symm
  have hsD : s ^ D = s * a⁻¹ := by
    rw [← hs, ← pow_succ']; congr 1; omega
  refine ⟨s, hs0, fun i => ?_, ?_⟩
  · rw [map_sub, eval_X, NCL.Dat.hom_eval (hom i), hval i, hsD,
      show s * a⁻¹ * (a * x i) = s * x i by rw [mul_assoc, ← mul_assoc a⁻¹, inv_mul_cancel₀ ha, one_mul]]
    simp
  · rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨u, hu, ?_⟩
    have hM : (Matrix.of fun i j => eval (s • x) (pderiv j (θ i))) = s ^ (D - 1) • (Matrix.of fun i j => eval x (pderiv j (θ i))) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      exact NCL.Dat.hom_eval ((hom i).pderiv) s x
    rw [jac_sub, hM, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, heig, smul_smul, hs, inv_mul_cancel₀ ha, one_smul,
      sub_self]

/-- **finiteness**: -/
theorem fix_finite {σ : Type} [Fintype σ] [DecidableEq σ] {D : ℕ} (hD : 2 ≤ D) (T : σ → MvPolynomial σ ℂ)
    (hT : ∀ t, (T t).IsHomogeneous D) (h0 : ∀ x : σ → ℂ, (∀ t, eval x (T t) = 0) → x = 0) :
    {x : σ → ℂ | ∀ t, eval x (T t - X t) = 0}.Finite := by
  classical
  set F : σ → MvPolynomial σ ℂ := fun t => T t - X t with hF
  obtain ⟨κ, _, a, ha⟩ := NCBez.filt T (fun t => t) D hD hT h0
  have fin : ∀ f, ∃ c : κ → MvPolynomial σ ℂ, f = ∑ k, aeval F (c k) * a k := fun f => by
    obtain ⟨c, -, hc⟩ := ha _ f le_rfl; exact ⟨c, hc⟩
  have hFd : ∀ t, (F t).totalDegree ≤ D := fun t =>
    (totalDegree_sub _ _).trans (max_le (hT t).totalDegree_le (by rw [totalDegree_X]; omega))
  have hup : ∀ Z : Finset (σ → ℂ), (∀ z ∈ Z, ∀ t, eval z (F t) = 0) → Z.card ≤ D ^ Fintype.card σ := by
    intro Z hZ
    obtain ⟨m, e, h1, h2⟩ := NCBez.upper F D hFd rfl a fin Z hZ (fun k => ⟨NCBez.finrank_rtd k, NCBez.finrank_rtd k⟩)
    refine h1.trans ?_
    have := NCBez.growth (Fintype.card σ) m 1 D 1 e (fun k => by simpa using h2 k)
    simpa using NCBez.le_of_growth (Fintype.card σ) m 1 D (e + Fintype.card σ) (by simpa using this)
  by_contra hinf
  obtain ⟨Z, hZ, hc⟩ := Set.Infinite.exists_subset_card_eq hinf (D ^ Fintype.card σ + 1)
  have := hup Z fun z hz t => hZ hz t
  omega

/-- **a singular Jacobian matrix at a point of a finite `V^Θ` makes `C[x]/(Θ - x)` non-reduced** -/
theorem not_reduced_of_singular {θ : Fin n → MvPolynomial (Fin n) ℂ} (hfin : (C86.VT θ).Finite)
    {p : Fin n → ℂ} (hp : p ∈ C86.VT θ) (hdet : (Matrix.of fun i j => eval p (pderiv j (θ i - X i))).det = 0) :
    ¬ IsReduced (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal θ) := by
  classical
  intro hr
  obtain ⟨u, hu, hJu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  obtain ⟨k, hk⟩ : ∃ k, u k ≠ 0 := by
    by_contra h
    push_neg at h
    exact hu (funext h)
  obtain ⟨G, hG1, hG0⟩ := NCBez.interp hfin.toFinset p (hfin.mem_toFinset.mpr hp)
  have hrad : (X k + C (-(p k))) * G ∈ (PARKSTRONG.pideal θ).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ), MvPolynomial.mem_vanishingIdeal_iff]
    intro y hy
    have hy' : y ∈ C86.VT θ := fun j => MvPolynomial.mem_zeroLocus_iff.mp hy (θ j - X j) (Ideal.subset_span ⟨j, rfl⟩)
    change eval y ((X k + C (-(p k))) * G) = 0
    by_cases hyp : y = p
    · subst hyp; simp
    · simp [hG0 y (hfin.mem_toFinset.mpr hy') hyp]
  have hrid : (PARKSTRONG.pideal θ).IsRadical := (Ideal.isRadical_iff_quotient_reduced _).mpr hr
  have hmem : (X k + C (-(p k))) * G ∈ PARKSTRONG.pideal θ := hrid.radical ▸ hrad
  have hD : ∀ g ∈ PARKSTRONG.pideal θ, eval p g = 0 ∧ NCL.de p u g = 0 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨i, rfl⟩ := hg
      exact ⟨hp i, congrFun hJu i⟩
    | zero => exact ⟨map_zero _, by simp [NCL.de]⟩
    | add a b _ _ ha hb => exact ⟨by rw [map_add, ha.1, hb.1, add_zero], by rw [NCL.de_add, ha.2, hb.2, add_zero]⟩
    | smul a b _ hb =>
      exact ⟨by rw [smul_eq_mul, map_mul, hb.1, mul_zero], by rw [smul_eq_mul, NCL.de_mul, hb.1, hb.2, mul_zero, mul_zero, add_zero]⟩
  have h1 := (hD _ hmem).2
  have h2 : eval p (X k + C (-(p k))) = 0 := by simp
  rw [NCL.de_mul, NCL.de_add, NCL.de_X, NCL.de_C, hG1, h2, zero_mul, add_zero, add_zero, mul_one] at h1
  exact hk h1

end endgame

/-! ## The reduction of Proposition B.1 to the hypothesis -/
/-- **Proposition B.1 for k = 1, from the hypothesis `EigenHsop`** -/
theorem thm8_of_eigen (h : EigenHsop) : Thm8 := by
  intro n W c hn hW hc
  obtain ⟨θ, hθ, x, u, a, hx, hu, hfix, heig⟩ := h n W c hn hW hc
  haveI := hW.fin
  have hD : 2 ≤ (0 + 1) * orderOf c + 1 := by
    have := orderOf_pos c
    simp only [zero_add, one_mul]
    omega
  obtain ⟨s, -, hsx, hdet⟩ := fixed_singular hD hθ.hom hθ.zero hx hu hfix heig
  exact ⟨θ, hθ, not_reduced_of_singular (fix_finite hD θ hθ.hom hθ.zero) hsx hdet, s • x, hsx, hdet⟩

/-! ## The line of a parabolic  -/
/-- **the hypothesis in the form of the hand proof**: a choice `Θ`, a vector `x ≠ 0` whose stabilizer `P = W_x` fixes
only the line `C x` (in the hand proof: `x` on the line of a fundamental weight, `P` a maximal parabolic), a number `a` with `Θ(x) = a x`, and
`u ≠ 0` with `DΘ(x) u = a u` (in the hand proof: `u` in a block `U_j` of `P`, and `a = λ = σ_j`, that is `ell(Θ) = 0`). -/
def ParHsop : Prop :=
  ∀ (n : ℕ) (W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)) (c : W), 3 ≤ n → IsFinIrrRefl W → IsCoxeterElt W c →
    ∃ θ : Fin n → MvPolynomial (Fin n) ℂ, PARKSTRONG.Choice W c 0 θ ∧
      ∃ (x u : Fin n → ℂ) (a : ℂ), x ≠ 0 ∧
        (∀ y : Fin n → ℂ, (∀ w : W, C86.cM W w *ᵥ x = x → C86.cM W w *ᵥ y = y) → ∃ b : ℂ, y = b • x) ∧
        u ≠ 0 ∧ (fun i => eval x (θ i)) = a • x ∧ (Matrix.of fun i j => eval x (pderiv j (θ i))) *ᵥ u = a • u

/-- the hypothesis in the form of the hand proof gives `EigenHsop` -/
theorem eigen_of_par (h : ParHsop) : EigenHsop := by
  intro n W c hn hW hc
  obtain ⟨θ, hθ, x, u, a, hx, -, hu, hfix, heig⟩ := h n W c hn hW hc
  exact ⟨θ, hθ, x, u, a, hx, hu, hfix, heig⟩

/-- **Proposition B.1 for k = 1, from the hypothesis in the form of the hand proof** -/
theorem thm8_of_par (h : ParHsop) : Thm8 := thm8_of_eigen (eigen_of_par h)

end NRK1
