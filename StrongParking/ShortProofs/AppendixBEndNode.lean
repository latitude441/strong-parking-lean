/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Main.Trace
public import Library.Strong.Range

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The line of an end node

Printed source: the same appendix, the subsection "The line of an end node", with the fact (R1).

=== HAND PROOF
An end node a of the diagram has one neighbour t. x = v is a real vector with (x, alpha_j) = 0 for j not equal to a, and (x, alpha_a) = 1.
1. (perp_irreducible) Let S be a subspace of the orthogonal space of x that is stable under the reflections s_j, j not equal to a, and not 0. Some alpha_j with j not a
is not orthogonal to a vector z of S, and z - s_j z is a nonzero multiple of alpha_j. So alpha_j is in S, and with it the simple root of each neighbour except a. The diagram without
a is connected, so S holds all alpha_j, j not a, and S is the orthogonal space of x.
2. (line_exists) Let T be equivariant. T(x) is fixed by the s_j, j not a, so T(x) = lambda x. M = dT(x) commutes with these s_j. M alpha_t is a multiple of alpha_t with
a factor mu, since s_t(M alpha_t) = -M alpha_t. The space of the z orthogonal to x with M z = mu z is stable and not 0, so by 1 it is the whole orthogonal space.
The number of `Line x T e` is e = mu - lambda, the number Upsilon(T) of the print, and eps(p) is this number for T = grad p.
3. (Line.weight, line_prod, line_q, line_pad) The product rule: Upsilon(p' grad p) = p'(v) eps(p), eps(p' p) = p'(v) eps(p) + p(v) eps(p'), eps(f_1^m) = 0.
4. (low_inv, exists_harmonic, exists_real_harmonic) An invariant of a degree less than d is a multiple of a power of f_1. So the Laplacian of f_2 is c f_1^m, and
f_2 - c' f_1^(m+1) is harmonic for a suitable c'. It is not 0, as the gradients of f_1 and f_2 are independent at a regular vector. The real part or the imaginary
part of its coefficients gives a real harmonic invariant F, not 0.
5. (harmonic_eps) The trace of the second derivative of F at v is 0. This gives (n - 1) eps(F) = -(d + n - 2) d F(v) / (v, v).
6. (eps_sqg, eps_iff) For G_1 = (grad F, grad F): eps(G_1) = 2 (b - d A)(b + d (d - 1) A). So eps(G_1), eps(F) and F(v) are 0 together.
7. (N, lap_N, N_mem) G_j is the sum of the squares of the partial derivatives of F of the order j. As F is harmonic, 2 G_(j+1) is the Laplacian of G_j, so G_j is invariant.
8. (exists_norm) Let F(v) = 0 and let eps(G_j) = 0 for 1 <= j <= d - 2. If all derivatives of order j are 0 at v, then the second derivative of G_j in a
direction u orthogonal to v is twice the sum of the squares of the derivatives of order j of the derivative of F along u (N_second). It is eps(G_j) (u, u) = 0. So
these are 0, and by Euler's formula also those along v. So all derivatives of order j + 1 are 0 at v. So all derivatives up to the order d - 1 are 0 at v. Then the
derivative of F along v is the polynomial 0, and by invariance F is constant (not_constant), a contradiction. So eps(G_j) is not 0 for some j; if F(v) is not 0, then for j = 1.
9. (cubic_ne) For d = 3 only j = 1 is possible, so F(v) and eps(F) are not 0.

=== FIDELITY
* perp_irreducible, line_exists: the second and the third paragraph of the subsection. Line.weight and line_prod: the numbered product formulas. harmonic_eps: the numbered formula for
a harmonic invariant. eps_sqg and eps_iff: the formula for eps(G_1) and its conclusion. exists_norm: the numbered statement on eps(G_j). cubic_ne: the last paragraph.
Differences:
- The vector v has (v, alpha_a) = 1 and not the length 1, and `q` is (x, x)/2, half of the f_1 of the print. So factors (v, v) and f_1(v) stay in the formulas.
- G_j is defined by the recursion G_0(f) = f^2, G_(j+1)(f) = the sum over i of G_j(df/dx_i). This is the sum of the squares of all entries of the tensor.
- The print takes the least order m of a derivative that is not 0 at v; here this is an induction over the orders.
- cubic_ne has "harmonic" as a hypothesis; the invariant that is used is harmonic by its construction.
The proof has no case split on the type of W. No published theorem is a hypothesis.

=== STATEMENTS
This file has no numbered statement of the paper. It is one of the four files of the proof of Proposition B.1 along Appendix B; the proposition is in `AppendixBNotReduced.lean`.
The reader saw the Lean statements without their comments and without the paper; the words SAME and STRONGER are the result of a comparison of that reading with the print.
* perp_irreducible : the second paragraph of Section B.4. W is a finite irreducible real reflection group with simple roots alpha, a is a node whose only neighbour is t, and x is the vector that is orthogonal to the simple roots alpha_j with j not a. Let S be a complex subspace of the space of the vectors orthogonal to x that the reflections s_j, j not a, map to itself. If S is not 0, then S is the whole space of the vectors orthogonal to x. So the group that these s_j generate acts irreducibly on it.
  Reader: SAME
-/

noncomputable section

open Module Matrix NCCount NCL PL6 MvPolynomial NRK2 PARKRANGE
open scoped RealInnerProductSpace

namespace AppendixB

variable {n : ℕ}

abbrev Pol (n : ℕ) := MvPolynomial (Fin n) ℂ
abbrev Fields (n : ℕ) := Fin n → Pol n
/-- the gradient -/
def gr (f : Pol n) : Fields n := fun j => pderiv j f
/-- the product of a polynomial and a field -/
def wt (f : Pol n) (T : Fields n) : Fields n := fun j => f * T j

theorem gr_mul (f g : Pol n) : gr (f * g) = wt f (gr g) + wt g (gr f) := by
  funext j
  simp only [gr, wt, Pi.add_apply, Derivation.leibniz, smul_eq_mul]

/-- `Line x T e`: the field `T` has a value `λ x` at `x`, its derivative at `x` is a scalar `μ` on the orthogonal space of `x`,
and `e = μ - λ`. So `e` is the number `Υ(T)` of the print. -/
def Line (x : Fin n → ℂ) (T : Fields n) (e : ℂ) : Prop :=
  ∃ b : ℂ, (∀ j, eval x (T j) = b * x j) ∧ ∀ u, x ⬝ᵥ u = 0 → ∀ j, de x u (T j) = (e + b) * u j

variable {x : Fin n → ℂ} {T U : Fields n} {e e' : ℂ}

theorem Line.plus (h : Line x T e) (k : Line x U e') : Line x (T + U) (e + e') := by
  obtain ⟨a, ha, ha'⟩ := h
  obtain ⟨b, hb, hb'⟩ := k
  refine ⟨a+b, fun j => ?_, fun u hu j => ?_⟩
  · rw [Pi.add_apply, map_add, ha, hb, add_mul]
  · rw [Pi.add_apply, de_add, ha' u hu, hb' u hu]; ring

theorem Line.weight (h : Line x T e) {f : Pol n} (hf : ∀ u, x ⬝ᵥ u = 0 → de x u f = 0) : Line x (wt f T) (eval x f * e) := by
  obtain ⟨b, hb, hb'⟩ := h
  refine ⟨eval x f * b, fun j => ?_, fun u hu j => ?_⟩
  · rw [wt, map_mul, hb, mul_assoc]
  · rw [wt, de_mul, hf u hu, hb' u hu]; ring

theorem Line.scale (h : Line x T e) (c : ℂ) : Line x (c • T) (c * e) := by
  obtain ⟨a, ha, ha'⟩ := h
  refine ⟨c*a, fun j => ?_, fun u hu j => ?_⟩
  · rw [Pi.smul_apply, smul_eq_C_mul, map_mul, eval_C, ha, mul_assoc]
  · rw [Pi.smul_apply, smul_eq_C_mul, de_mul, de_C, eval_C, ha' u hu]; ring

section Geometry

variable {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} {α : Basis (Fin n) ℝ (EV n)} {s : Fin n → W} [Fintype W] {D : Dat (Fin n) W} {a t : Fin n}

theorem act_s (h : Sys W α s) (hρ : D.ρ = matH W) (j : Fin n) (z : Fin n → ℂ) :
    D.act (s j) z = z - (2 * (ac α j ⬝ᵥ z)) • ac α j := by rw [act_cmat hρ, h.capply]

theorem oc_ac (a j : Fin n) : oc α a ⬝ᵥ ac α j = if j = a then 1 else 0 := by rw [dotProduct_comm, ac_oc]

/-- **The group of the other nodes acts irreducibly on the orthogonal space of `v`.** -/
theorem perp_irreducible (h : Sys W α s) (hW : IsFinIrrRefl W) (hρ : D.ρ = matH W) (ha : ∀ j, j ≠ a → j ≠ t → ⟪α a, α j⟫ = 0)
    (S : Submodule ℂ (Fin n → ℂ)) (h0 : ∀ z ∈ S, oc α a ⬝ᵥ z = 0) (hS : ∀ j, j ≠ a → ∀ z ∈ S, D.act (s j) z ∈ S)
    {z0 : Fin n → ℂ} (hz0 : z0 ∈ S) (hne : z0 ≠ 0) {z : Fin n → ℂ} (hz : oc α a ⬝ᵥ z = 0) : z ∈ S := by
  classical
  have root : ∀ j, j ≠ a → ∀ z ∈ S, ac α j ⬝ᵥ z ≠ 0 → ac α j ∈ S := fun j hj z hz hd => by
    have h1 := S.sub_mem hz (hS j hj z hz)
    rw [act_s h hρ, sub_sub_cancel] at h1
    have h2 := S.smul_mem (2 * (ac α j ⬝ᵥ z))⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hd), one_smul] at h2
  obtain ⟨j0, hj0, hd0⟩ : ∃ j, j ≠ a ∧ ac α j ⬝ᵥ z0 ≠ 0 := by
    by_contra hc
    push Not at hc
    have h1 : z0 - (ac α a ⬝ᵥ z0) • oc α a = 0 := ac_sep (α := α) fun j => by
      rw [dotProduct_sub, dotProduct_smul, ac_oc]
      by_cases hj : j = a
      · subst hj; simp
      · rw [hc j hj, ite_eq_right hj]; simp
    rw [sub_eq_zero] at h1
    have h2 := h0 z0 hz0
    rw [h1, dotProduct_smul, smul_eq_mul] at h2
    exact hne (by rw [h1, (mul_eq_zero.mp h2).resolve_right (oc_ne a), zero_smul])
  have hj0S := root j0 hj0 z0 hz0 hd0
  have step : ∀ j k, k ≠ a → ac α j ∈ S → h.A j k ≠ 0 → ac α k ∈ S := fun j k hk hj hA => by
    refine root k hk _ hj ?_
    have hjk : j ≠ k := by rintro rfl; exact hA (h.A_self j)
    rw [ac_dot, real_inner_comm]
    intro h1
    exact hA (by rw [h.A_ne hjk, Complex.ofReal_eq_zero.mp h1]; simp)
  have hAa : ∀ j, j ≠ a → j ≠ t → h.A j a = 0 := fun j h1 h2 => by
    rw [h.A_ne h1, real_inner_comm, ha j h1 h2]; simp
  have ht : ac α t ∈ S := by
    by_contra ht
    have h1 := h.A_irr hW {k | k ≠ a ∧ ac α k ∈ S} ⟨j0, hj0, hj0S⟩ (by
      rintro j ⟨h1, h2⟩ k hA
      have hka : k ≠ a := by
        rintro rfl
        exact hA (hAa j h1 (by rintro rfl; exact ht h2))
      exact ⟨hka, step j k hka h2 hA⟩)
    have h2 : a ∈ {k | k ≠ a ∧ ac α k ∈ S} := h1 ▸ Set.mem_univ a
    exact h2.1 rfl
  have hall : ∀ k, k = a ∨ ac α k ∈ S := fun k => by
    have h1 := h.A_irr hW {k | k = a ∨ ac α k ∈ S} ⟨a, Or.inl rfl⟩ (by
      rintro j hj k hA
      by_cases hka : k = a
      · exact Or.inl hka
      right
      rcases hj with rfl | hj
      · by_cases hkt : k = t
        · rwa [hkt]
        · exact absurd (by rw [h.A_ne (Ne.symm hka), ha k hka hkt]; simp) hA
      · exact step j k hka hj hA)
    exact (h1 ▸ Set.mem_univ k : k ∈ {k | k = a ∨ ac α k ∈ S})
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (TT_unit α)
  have hz' : z = ∑ i, ((TT α)⁻¹ *ᵥ z) i • ac α i := by
    rw [← TT_mulVec, mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, one_mulVec]
  set c := (TT α)⁻¹ *ᵥ z
  have hca : c a = 0 := by
    rw [hz', dotProduct_sum] at hz
    simpa [dotProduct_smul, oc_ac] using hz
  rw [hz']
  refine S.sum_mem fun i _ => ?_
  rcases hall i with rfl | hi
  · rw [hca, zero_smul]; exact S.zero_mem
  · exact S.smul_mem _ hi

/-- equivariance of a polynomial map -/
def Equi (D : Dat (Fin n) W) (T : Fields n) : Prop :=
  ∀ w z, (fun j => eval (D.act w z) (T j)) = D.act w (fun j => eval z (T j))

/-- **The line of an end node.** Each equivariant map has a value `λ v` at `v`, and its derivative is a scalar `μ` on the orthogonal space. -/
theorem line_exists (h : Sys W α s) (hW : IsFinIrrRefl W) (hρ : D.ρ = matH W) (hat : a ≠ t) (ha : ∀ j, j ≠ a → j ≠ t → ⟪α a, α j⟫ = 0)
    (hT : Equi D T) : ∃ e, Line (oc α a) T e := by
  classical
  set x := oc α a with hx
  have hfix : ∀ j, j ≠ a → D.act (s j) x = x := fun j hj => refl_oc h hρ hj
  obtain ⟨b, hb⟩ := (vert_oc (D := D) h hρ a).2 (fun j => eval x (T j)) (fun w hw => by rw [← hT w x, hw])
  let M : Matrix (Fin n) (Fin n) ℂ := of fun i j => eval x (pderiv j (T i))
  have hM : ∀ u i, de x u (T i) = (M *ᵥ u) i := fun u i => rfl
  have comm : ∀ w, D.act w x = x → ∀ u, M *ᵥ D.act w u = D.act w (M *ᵥ u) := fun w hw u => by
    have e1 : D.R w * M = M * D.R w := by
      ext k i
      have h1 : NCL.sub (D.R w) (T k) = ∑ j, C (D.R w k j) * T j := MvPolynomial.funext fun z => by
        rw [NCL.eval_sub]
        have := congrFun (hT w z) k
        change eval (D.R w *ᵥ z) (T k) = _ at this
        rw [this, D.act_apply, mulVec, dotProduct, map_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [map_mul, eval_C]
      have h2 := congrFun (Dat.grad_sub (D.R w) (T k) x) i
      rw [h1, show D.R w *ᵥ x = x from hw] at h2
      rw [Matrix.mul_apply, Matrix.mul_apply]
      have h3 : Dat.grad (∑ j, C (D.R w k j) * T j) x i = ∑ j, D.R w k j * M j i := by
        rw [Dat.grad, map_sum, map_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [pderiv_C_mul, map_mul, eval_C]; rfl
      rw [← h3, h2, mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j _ => by rw [transpose_apply, mul_comm]; rfl
    rw [D.act_apply, D.act_apply, mulVec_mulVec, mulVec_mulVec, e1]
  have hta : t ≠ a := hat.symm
  have hself := ac_self h
  have ht1 : M *ᵥ ac α t = (ac α t ⬝ᵥ (M *ᵥ ac α t)) • ac α t := by
    have h1 := comm (s t) (hfix t hta) (ac α t)
    rw [act_s h hρ, act_s h hρ, hself, mul_one, two_smul, sub_add_cancel_left, mulVec_neg] at h1
    funext i
    have h2 := congrFun h1 i
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h2 ⊢
    linear_combination (-1/2 : ℂ) * h2
  set μ := ac α t ⬝ᵥ (M *ᵥ ac α t)
  let S : Submodule ℂ (Fin n → ℂ) :=
    { carrier := {z | x ⬝ᵥ z = 0 ∧ M *ᵥ z = μ • z}
      zero_mem' := by simp
      add_mem' := by
        rintro y z ⟨h1, h2⟩ ⟨h3, h4⟩
        exact ⟨by rw [dotProduct_add, h1, h3, add_zero], by rw [mulVec_add, h2, h4, smul_add]⟩
      smul_mem' := by
        rintro c z ⟨h1, h2⟩
        exact ⟨by rw [dotProduct_smul, h1, smul_zero], by rw [mulVec_smul, h2, smul_comm]⟩ }
  have hall : ∀ z, x ⬝ᵥ z = 0 → M *ᵥ z = μ • z := fun z hz =>
    (perp_irreducible h hW hρ ha S (fun z hz => hz.1) (fun j hj z hz => ⟨by
        rw [act_s h hρ, dotProduct_sub, dotProduct_smul, oc_ac, ite_eq_right hj, hz.1]; simp, by
        rw [comm _ (hfix j hj), hz.2, map_smul]⟩)
      (z0 := ac α t) ⟨by rw [oc_ac, ite_eq_right hta], ht1⟩ (fun h0 => by have := hself t; rw [h0] at this; simp at this) hz).2
  refine ⟨μ - b, b, fun j => congrFun hb j, fun u hu j => ?_⟩
  rw [hM, hall u hu, sub_add_cancel]; rfl

end Geometry

section Invariants

variable {W : Type} [Group W] [Fintype W] {D : Dat (Fin n) W} {f g : Pol n} {k m : ℕ}

theorem inv_mem (hm : f.IsHomogeneous k) (hf : ∀ w z, eval (D.act w z) f = eval z f) : f ∈ Inv D.p k := by
  obtain ⟨q, hq⟩ := D.gen f hf
  exact ⟨hm, q, hq.symm⟩

theorem perp_inv (hx : Vert D x) (hf : f ∈ Inv D.p k) (u : Fin n → ℂ) (hu : x ⬝ᵥ u = 0) : de x u f = 0 := by
  have h1 := grad_vert hx hf.1 (inv_of_range hf.2)
  change Dat.grad f x ⬝ᵥ u = 0
  rw [h1, smul_dotProduct, hu, smul_zero]

/-- the second formula of the print for products of invariants -/
theorem line_prod (hx : Vert D x) (hf : f ∈ Inv D.p k) (hg : g ∈ Inv D.p m) (h : Line x (gr f) e) (h' : Line x (gr g) e') :
    Line x (gr (f*g)) (eval x f * e' + eval x g * e) := by
  rw [gr_mul]
  exact (h'.weight (perp_inv hx hf)).plus (h.weight (perp_inv hx hg))

/-- half of the squared length -/
abbrev q (D : Dat (Fin n) W) := D.p D.one

theorem qp (D : Dat (Fin n) W) (a : ℕ) : q D ^ a ∈ Inv D.p (2*a) := by
  have h := Inv.pow (gen' D.hom D.one) a
  rwa [D.d_one] at h

theorem qx (hx : Vert D x) : eval x (q D) ≠ 0 := by
  rw [q, D.p_one]
  exact div_ne_zero hx.1 two_ne_zero

theorem dq (D : Dat (Fin n) W) (j : Fin n) : pderiv j (q D) = X j := by rw [q, NRK2.pderiv_one]

theorem line_one (x : Fin n → ℂ) (D : Dat (Fin n) W) : Line x (gr (q D)) 0 :=
  ⟨1, fun j => by simp only [gr, dq, eval_X, one_mul], fun u _ j => by
    simp only [gr, dq, zero_add, one_mul, de]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi; rw [pderiv_X_of_ne hi.symm]; simp
    · simp⟩

/-- `ε(f_1^m) = 0` -/
theorem line_q (hx : Vert D x) (a : ℕ) : Line x (gr (q D ^ a)) 0 := by
  induction a with
  | zero => exact ⟨0, by simp [gr], by simp [gr, de]⟩
  | succ a ih =>
    have h := line_prod hx (qp D a) (gen' D.hom D.one) ih (line_one x D)
    rw [mul_zero, mul_zero, add_zero] at h
    rw [pow_succ]
    exact h

/-- `ε(f_1^m p) = f_1(v)^m ε(p)` -/
theorem line_pad (hx : Vert D x) (a : ℕ) (hf : f ∈ Inv D.p k) (h : Line x (gr f) e) :
    Line x (gr (q D ^ a * f)) (eval x (q D) ^ a * e) := by
  have h := line_prod hx (qp D a) hf (line_q hx a) h
  rwa [map_pow, mul_zero, add_zero] at h

/-- the trace of the second derivative of an invariant at `v` -/
theorem trace_line (hx : Vert D x) (hf : f ∈ Inv D.p k) (hk : 1 ≤ k) (h : Line x (gr f) e) :
    (HH f x).trace = (k - 1) * (k * eval x f / (x ⬝ᵥ x)) + (n - 1) * (e + k * eval x f / (x ⬝ᵥ x)) := by
  have hgr := grad_vert hx hf.1 (inv_of_range hf.2)
  set c0 := (k * eval x f / (x ⬝ᵥ x)) with hc0
  obtain ⟨b, hb, hb'⟩ := h
  have hbb : b = c0 := by
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
      by_contra hc; push Not at hc
      exact hx.1 (by simp [dotProduct, hc])
    have h1 := hb j
    have h2 : eval x (gr f j) = c0 * x j := congrFun hgr j
    rw [h2] at h1
    exact (mul_right_cancel₀ hj h1).symm
  subst hbb
  set η := e + c0 with hη
  set H := HH f x with hH
  have hall : ∀ u, x ⬝ᵥ u = 0 → H *ᵥ u = η • u := fun u hu => by
    funext j
    exact hb' u hu j
  have hHx : H *ᵥ x = (((k:ℂ) - 1) * c0) • x := by
    funext i
    have h1 := Dat.euler_eval (hf.1.pderiv (i := i)) x
    have h2 : eval x (pderiv i f) = c0 * x i := hb i
    rw [h2, Nat.cast_sub hk, Nat.cast_one] at h1
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← h1, mulVec, dotProduct_comm]; rfl
  set c := (((k:ℂ) - 1) * c0 - η) / (x ⬝ᵥ x) with hc
  have hvm : ∀ z, vecMulVec x x *ᵥ z = (x ⬝ᵥ z) • x := fun z => by
    funext k; simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hM : H = η • (1 : Matrix (Fin n) (Fin n) ℂ) + c • vecMulVec x x := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    set z : Fin n → ℂ := Pi.single i 1
    set u := z - ((x ⬝ᵥ z) / (x ⬝ᵥ x)) • x with hu
    have hu0 : x ⬝ᵥ u = 0 := by rw [hu, dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hx.1, sub_self]
    have hz : z = u + ((x ⬝ᵥ z) / (x ⬝ᵥ x)) • x := by rw [hu, sub_add_cancel]
    rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, hvm]
    conv_lhs => rw [hz, mulVec_add, mulVec_smul, hall u hu0, hHx]
    rw [hu]
    funext j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hc]
    field_simp [hx.1]
    ring
  rw [hM, trace_add, trace_smul, trace_smul, trace_one, trace_vecMulVec, Fintype.card_fin, smul_eq_mul, smul_eq_mul, hc, div_mul_cancel₀ _ hx.1]
  ring

/-- **The formula of the print for a harmonic invariant**, for a vector `v` of any length. -/
theorem harmonic_eps (hx : Vert D x) (hf : f ∈ Inv D.p k) (hk : 1 ≤ k) (hl : lap f = 0) (h : Line x (gr f) e) :
    ((n : ℂ) - 1) * e = -((k + n - 2) * (k * eval x f / (x ⬝ᵥ x))) := by
  have h1 := trace_line hx hf hk h
  rw [← eval_lap, hl, map_zero] at h1
  linear_combination -h1

/-- the square of the gradient: the formula `ε(G_1) = 2 (b - dA)(b + d(d-1)A)` of the print -/
theorem eps_sqg (hx : Vert D x) (hf : f ∈ Inv D.p k) (hk : 2 ≤ k) (h : Line x (gr f) e) (h' : Line x (gr (sqg f)) e') {u : Fin n → ℂ}
    (hu : x ⬝ᵥ u = 0) (hu0 : u ≠ 0) :
    e' = 2 * e * (e + k * (k * eval x f / (x ⬝ᵥ x))) := by
  have hgr := grad_vert hx hf.1 (inv_of_range hf.2)
  have hG := sqg_mem (D := D) (inv_of_range hf.2) hf.1
  have hgr' := grad_vert hx hG.1 (inv_of_range hG.2)
  set b := (k * eval x f / (x ⬝ᵥ x)) with hb0
  have lam : ∀ {T : Fields n} {c b0 : ℂ}, (∀ j, eval x (T j) = c * x j) → (∀ j, eval x (T j) = b0 * x j) → c = b0 := by
    intro T c b0 h1 h2
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
      by_contra hc; push Not at hc
      exact hx.1 (by simp [dotProduct, hc])
    exact mul_right_cancel₀ hj ((h1 j).symm.trans (h2 j))
  obtain ⟨b1, h1, h2⟩ := h
  obtain ⟨b2, h3, h4⟩ := h'
  obtain rfl : b1 = b := lam h1 (fun j => congrFun hgr j)
  have e2 : b2 = _ := lam h3 (fun j => congrFun hgr' j)
  rw [eval_sqg, hgr, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, Nat.cast_add, Nat.cast_sub (by omega)] at e2
  have hη : HH f x *ᵥ u = (e + b) • u := by funext j; exact h2 u hu j
  have h5 := HH_sqg hf.1 hk hgr hη
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
    by_contra hc; push Not at hc
    exact hu0 (funext hc)
  have h6 : (e' + b2) * u j = (2 * (e + b) ^ 2 + 2 * b * (k - 2) * (e + b)) * u j := (h4 u hu j).symm.trans (congrFun h5 j)
  have h7 := mul_right_cancel₀ hj h6
  have h8 : b2 = (2 * k - 2) * (b * b) := by
    rw [e2, eq_comm, eq_div_iff hx.1]; push_cast; ring
  linear_combination h7 - h8

/-- (R1): an invariant whose degree is less than all degrees except the one of the quadratic invariant is a multiple of a power of it. -/
theorem low_inv (hf : f ∈ Inv D.p k) (hlt : ∀ i, i ≠ D.one → k < D.d i) : ∃ c, f = C c * q D ^ (k / 2) ∧ (Odd k → c = 0) := by
  classical
  obtain ⟨ψ, h1, rfl⟩ := wh_rep D hf
  have hs : ∀ e : Fin n →₀ ℕ, ψ.coeff e ≠ 0 → e = Finsupp.single D.one (k / 2) ∧ Even k := fun e he => by
    have h2 := h1 he
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h2
    have h3 : ∀ i, i ≠ D.one → e i = 0 := fun i hi => by
      by_contra h0
      have h4 : e i • D.d i ≤ ∑ i, e i • D.d i := Finset.single_le_sum (f := fun i => e i • D.d i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h5 := hlt i hi
      have h6 : D.d i ≤ e i • D.d i := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h0)
      omega
    rw [Finset.sum_eq_single D.one (fun i _ hi => by rw [h3 i hi]; simp) (by simp), D.d_one, smul_eq_mul] at h2
    refine ⟨Finsupp.ext fun i => ?_, ⟨e D.one, by omega⟩⟩
    by_cases hi : i = D.one
    · subst hi; rw [Finsupp.single_eq_same]; omega
    · rw [h3 i hi, Finsupp.single_eq_of_ne hi]
  refine ⟨ψ.coeff (Finsupp.single D.one (k / 2)), ?_, fun ho => ?_⟩
  · have h2 : ψ = monomial (Finsupp.single D.one (k / 2)) (ψ.coeff (Finsupp.single D.one (k / 2))) := by
      ext e
      rw [coeff_monomial]
      split_ifs with he
      · rw [he]
      · by_contra h0; exact he (hs e h0).1.symm
    conv_lhs => rw [h2]
    rw [aeval_monomial, Finsupp.prod_single_index (by simp)]; rfl
  · by_contra h0
    exact (Nat.not_even_iff_odd.mpr ho) (hs _ h0).2

theorem lap_add (f g : Pol n) : lap (f + g) = lap f + lap g := by simp [lap, Finset.sum_add_distrib]
theorem lap_C_mul (c : ℂ) (f : Pol n) : lap (C c * f) = C c * lap f := by simp [lap, pderiv_C_mul, Finset.mul_sum]
theorem lap_sum {ι : Type*} (S : Finset ι) (f : ι → Pol n) : lap (∑ i ∈ S, f i) = ∑ i ∈ S, lap (f i) := by
  simp only [lap, map_sum]; rw [Finset.sum_comm]
theorem lap_pderiv (i : Fin n) (f : Pol n) : lap (pderiv i f) = pderiv i (lap f) := by
  simp only [lap, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [pderiv_comm' k i f, pderiv_comm' k i]

theorem sum_X_sq (D : Dat (Fin n) W) : ∑ j, (X j : Pol n) * X j = 2 * q D := MvPolynomial.funext fun z => by
  rw [map_mul, q, D.p_one, map_sum, map_ofNat, mul_div_cancel₀ _ two_ne_zero]
  simp [dotProduct]

/-- the Laplace operator on the powers of the quadratic invariant -/
theorem lap_qpow (D : Dat (Fin n) W) (m : ℕ) : lap (q D ^ (m + 1)) = C ((m + 1) * (2 * m + n) : ℂ) * q D ^ m := by
  have h1 : ∀ j, pderiv j (pderiv j (q D ^ (m + 1))) = ((m : Pol n) + 1) * ((m : Pol n) * q D ^ (m - 1) * (X j * X j) + q D ^ m) := fun j => by
    rw [Derivation.leibniz_pow, dq]
    simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, Derivation.leibniz, Derivation.leibniz_pow, dq, pderiv_X_self, Derivation.map_natCast]
    push_cast; ring
  rw [lap, Finset.sum_congr rfl fun j _ => h1 j, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, sum_X_sq D]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, map_mul, map_add, map_one, map_natCast, map_ofNat]
  cases m with
  | zero => simp
  | succ m => rw [Nat.add_sub_cancel, pow_succ]; push_cast; ring

/-- the degree `d = d_2` of the print: the least degree of a basic invariant after the quadratic one -/
theorem exists_second (D : Dat (Fin n) W) (hn : 2 ≤ n) : ∃ o, o ≠ D.one ∧ (∀ i, i ≠ D.one → D.d o ≤ D.d i) ∧ 3 ≤ D.d o := by
  classical
  obtain ⟨o, ho, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun j => j ≠ D.one) D.d
    ⟨D.last, by simpa using (one_ne_last D hn).symm⟩
  have ho' : o ≠ D.one := by simpa using ho
  refine ⟨o, ho', fun i hi => hmin i (by simpa using hi), ?_⟩
  have h2 := D.d_ge o
  have h3 : D.d o ≠ 2 := fun h => ho' (two_uniq D h)
  omega

/-- **There is a harmonic invariant `≠ 0` of degree `d`.** -/
theorem exists_harmonic (D : Dat (Fin n) W) (hn : 2 ≤ n) {o : Fin n} (ho : o ≠ D.one) (hmin : ∀ i, i ≠ D.one → D.d o ≤ D.d i) :
    ∃ F ∈ Inv D.p (D.d o), lap F = 0 ∧ F ≠ 0 := by
  have hd := D.d_ge o
  have hl := lap_mem (D := D) (fun w z => D.inv w z o) (D.hom o)
  obtain ⟨c, hc, hodd⟩ := low_inv hl (fun i hi => by have := hmin i hi; omega)
  obtain ⟨c1, hc1, hin⟩ : ∃ c1 : ℂ, lap (D.p o - C c1 * q D ^ (D.d o / 2)) = 0 ∧ (Odd (D.d o) → c1 = 0) := by
    rcases Nat.even_or_odd (D.d o) with ⟨v, hv⟩ | hv
    · obtain ⟨m, rfl⟩ : ∃ m, v = m + 1 := ⟨v - 1, by omega⟩
      have hne : ((m + 1) * (2 * m + n) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (m + 1) * (2 * m + n) ≠ 0)
      refine ⟨c / ((m + 1) * (2 * m + n)), ?_, fun h => absurd h (Nat.not_odd_iff_even.mpr ⟨m+1, hv⟩)⟩
      rw [show D.d o / 2 = m + 1 by omega, sub_eq_add_neg, ← neg_mul, ← map_neg C, lap_add, lap_C_mul, lap_qpow, hc,
        show (D.d o - 1 - 1) / 2 = m by omega, ← mul_assoc, ← map_mul, ← add_mul, ← map_add, neg_mul, div_mul_cancel₀ _ hne]
      simp
    · refine ⟨0, ?_, fun _ => rfl⟩
      rw [map_zero, zero_mul, sub_zero, hc, hodd (by obtain ⟨v, hv⟩ := hv; exact ⟨v - 1, by omega⟩)]; simp
  refine ⟨_, (Inv D.p _).sub_mem (gen' D.hom o) ?_, hc1, fun h0 => ?_⟩
  · rcases Nat.even_or_odd (D.d o) with ⟨v, hv⟩ | hv
    · have h1 := (Inv D.p _).smul_mem c1 (qp D (D.d o / 2))
      rw [smul_eq_C_mul] at h1
      rwa [show 2 * (D.d o / 2) = D.d o by omega] at h1
    · rw [hin hv]; simp
  · rw [sub_eq_zero] at h0
    -- the gradients at the regular vector are linearly independent
    have h1 : ∃ κ : ℂ, (D.J D.v).row o = κ • D.v := by
      refine ⟨c1 * ((D.d o / 2 : ℕ) * eval D.v (q D) ^ (D.d o / 2 - 1)), funext fun j => ?_⟩
      change eval D.v (pderiv j (D.p o)) = _
      rw [h0, pderiv_C_mul, Derivation.leibniz_pow, dq]
      simp only [smul_eq_mul, nsmul_eq_mul, map_mul, eval_C, map_natCast, map_pow, eval_X, Pi.smul_apply]; ring
    obtain ⟨κ, hκ⟩ := h1
    refine D.det_J_ne_zero D.v D.v_reg (Matrix.exists_vecMul_eq_zero_iff.mp ⟨Pi.single o 1 - κ • Pi.single D.one 1, ?_, ?_⟩)
    · intro h4
      have := congrFun h4 o
      simp [Pi.single_eq_of_ne ho] at this
    · rw [sub_vecMul, smul_vecMul, single_one_vecMul, single_one_vecMul, hκ, show (D.J D.v).row D.one = D.v from D.grad_one D.v, sub_self]

end Invariants

/-! ### Real polynomials and the squared lengths of the derivatives -/

/-- a polynomial with real coefficients -/
def IsReal (f : Pol n) : Prop := MvPolynomial.map (starRingEnd ℂ) f = f

theorem eval_conj (f : Pol n) (z : Fin n → ℂ) : eval z (MvPolynomial.map (starRingEnd ℂ) f) = starRingEnd ℂ (eval (fun j => starRingEnd ℂ (z j)) f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, map_X, eval_X, Complex.conj_conj]

theorem conj_pderiv (f : Pol n) (i : Fin n) : MvPolynomial.map (starRingEnd ℂ) (pderiv i f) = pderiv i (MvPolynomial.map (starRingEnd ℂ) f) :=
  pderiv_map.symm

theorem IsReal.pderiv {f : Pol n} (h : IsReal f) (i : Fin n) : IsReal (MvPolynomial.pderiv i f) := by
  rw [IsReal, conj_pderiv, h]

theorem IsReal.add {f g : Pol n} (h : IsReal f) (h' : IsReal g) : IsReal (f + g) := by rw [IsReal, map_add, h, h']

theorem IsReal.sum {ι : Type*} {S : Finset ι} {f : ι → Pol n} (h : ∀ i ∈ S, IsReal (f i)) : IsReal (∑ i ∈ S, f i) := by
  rw [IsReal, map_sum]; exact Finset.sum_congr rfl h

theorem IsReal.eval {f : Pol n} (h : IsReal f) (hx : ∀ j, starRingEnd ℂ (x j) = x j) : ∃ r : ℝ, MvPolynomial.eval x f = r := by
  have h1 := eval_conj f x
  rw [h, funext hx] at h1
  exact ⟨_, (Complex.conj_eq_iff_re.mp h1.symm).symm⟩

/-- **There is a real harmonic invariant `≠ 0` of degree `d`.** -/
theorem exists_real_harmonic {W : Type} [Group W] [Fintype W] (D : Dat (Fin n) W) (hn : 2 ≤ n) {o : Fin n} (ho : o ≠ D.one)
    (hmin : ∀ i, i ≠ D.one → D.d o ≤ D.d i) : ∃ F ∈ Inv D.p (D.d o), lap F = 0 ∧ F ≠ 0 ∧ IsReal F := by
  obtain ⟨F, hF, hl, h0⟩ := exists_harmonic D hn ho hmin
  set F' := MvPolynomial.map (starRingEnd ℂ) F with hF'
  have hh : MvPolynomial.map (starRingEnd ℂ) F' = F := by
    rw [hF', MvPolynomial.map_map]
    have : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := by ext <;> simp
    rw [this, MvPolynomial.map_id]
  have hI : F' ∈ Inv D.p (D.d o) := inv_mem (hF.1.map _) fun w z => by
    rw [hF', eval_conj, eval_conj]
    have : (fun j => starRingEnd ℂ (D.act w z j)) = D.act w (fun j => starRingEnd ℂ (z j)) := funext fun j => by
      simp only [D.act_apply, Dat.R, mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]
      exact Finset.sum_congr rfl fun i _ => by simp
    rw [this, inv_of_range hF.2]
  have hl' : lap F' = 0 := by
    have : lap F' = MvPolynomial.map (starRingEnd ℂ) (lap F) := by simp only [lap, map_sum, conj_pderiv, hF']
    rw [this, hl, map_zero]
  by_cases h1 : F + F' = 0
  · refine ⟨C Complex.I * F, by rw [← smul_eq_C_mul]; exact (Inv D.p _).smul_mem _ hF, by rw [lap_C_mul, hl, mul_zero], ?_, ?_⟩
    · exact mul_ne_zero (by simp) h0
    · rw [IsReal, map_mul, MvPolynomial.map_C, ← hF', eq_neg_of_add_eq_zero_right h1]; simp
  · refine ⟨F + F', (Inv D.p _).add_mem hF hI, by rw [lap_add, hl, hl', add_zero], h1, ?_⟩
    rw [IsReal, map_add, hh, ← hF', add_comm]

/-- `N j f`: the sum of the squares of all partial derivatives of `f` of order `j`; it is `G_j` for `f = F` -/
def N : ℕ → Pol n → Pol n
  | 0, f => f * f
  | j + 1, f => ∑ i, N j (pderiv i f)

/-- all partial derivatives of `f` of order `j` are `0` at `x` -/
def Zr (x : Fin n → ℂ) : ℕ → Pol n → Prop
  | 0, f => eval x f = 0
  | j + 1, f => ∀ i, Zr x j (pderiv i f)

theorem N_one (f : Pol n) : N 1 f = sqg f := rfl

theorem Zr.add {j : ℕ} : ∀ {f g : Pol n}, Zr x j f → Zr x j g → Zr x j (f + g) := by
  induction j with
  | zero => intro f g h h'; change eval x _ = 0; rw [map_add, show eval x f = 0 from h, show eval x g = 0 from h', add_zero]
  | succ j ih => intro f g h h' i; rw [map_add]; exact ih (h i) (h' i)

theorem Zr.smul {j : ℕ} : ∀ {f : Pol n} (c : ℂ), Zr x j f → Zr x j (C c * f) := by
  induction j with
  | zero => intro f c h; change eval x _ = 0; rw [map_mul, show eval x f = 0 from h, mul_zero]
  | succ j ih => intro f c h i; rw [pderiv_C_mul]; exact ih c (h i)

theorem N_hom {j : ℕ} : ∀ {f : Pol n} {k : ℕ}, f.IsHomogeneous k → (N j f).IsHomogeneous (2 * (k - j)) := by
  induction j with
  | zero => intro f k h; have := h.mul h; rwa [← two_mul] at this
  | succ j ih =>
    intro f k h
    refine IsHomogeneous.sum _ _ _ fun i _ => ?_
    have := ih (h.pderiv (i := i))
    rwa [show k - 1 - j = k - (j + 1) by omega] at this

/-- for a harmonic polynomial the next squared length is half of the Laplacian -/
theorem lap_N {j : ℕ} : ∀ {f : Pol n}, lap f = 0 → lap (N j f) = 2 * N (j + 1) f := by
  induction j with
  | zero =>
    intro f h
    have h1 : ∀ i, pderiv i (pderiv i (f * f)) = 2 * (pderiv i f * pderiv i f) + 2 * f * pderiv i (pderiv i f) := fun i => by
      simp only [Derivation.leibniz, smul_eq_mul, map_add]; ring
    change ∑ i, pderiv i (pderiv i (f * f)) = 2 * ∑ i, pderiv i f * pderiv i f
    simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show ∑ i, pderiv i (pderiv i f) = 0 from h, mul_zero, add_zero]
  | succ j ih =>
    intro f h
    change lap (∑ i, N j (pderiv i f)) = 2 * ∑ i, N (j + 1) (pderiv i f)
    rw [lap_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => ih (by rw [lap_pderiv, h, map_zero])

theorem N_mem {W : Type} [Group W] [Fintype W] {D : Dat (Fin n) W} {f : Pol n} {k : ℕ} (hf : f ∈ Inv D.p k) (hl : lap f = 0) (j : ℕ) :
    N j f ∈ Inv D.p (2 * (k - j)) := by
  induction j with
  | zero => have := Inv.mul hf hf; rwa [← two_mul] at this
  | succ j ih =>
    refine inv_mem (N_hom hf.1) fun w z => ?_
    have h1 := lap_mem (D := D) (inv_of_range ih.2) ih.1
    have h2 := inv_of_range h1.2 w z
    rw [lap_N hl, map_mul, map_mul, map_ofNat, map_ofNat] at h2
    exact mul_left_cancel₀ two_ne_zero h2

theorem N_real (hx : ∀ j, starRingEnd ℂ (x j) = x j) {j : ℕ} : ∀ {f : Pol n}, IsReal f →
    ∃ r : ℝ, 0 ≤ r ∧ eval x (N j f) = r ∧ (r = 0 → Zr x j f) := by
  induction j with
  | zero =>
    intro f h
    obtain ⟨r, hr⟩ := h.eval hx
    refine ⟨r * r, mul_self_nonneg r, by change eval x (f * f) = _; rw [map_mul, hr]; push_cast; rfl, fun h0 => ?_⟩
    change eval x f = 0
    rw [hr, mul_self_eq_zero.mp h0]; simp
  | succ j ih =>
    intro f h
    choose r h1 h2 h3 using fun i => ih (h.pderiv i)
    refine ⟨∑ i, r i, Finset.sum_nonneg fun i _ => h1 i, ?_, fun h0 i => h3 i ?_⟩
    · change eval x (∑ i, N j (pderiv i f)) = _
      rw [map_sum]; push_cast; exact Finset.sum_congr rfl fun i _ => h2 i
    · exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h1 i).mp h0 i (Finset.mem_univ i)

theorem N_zero {j : ℕ} : ∀ {f : Pol n}, Zr x j f → eval x (N j f) = 0 := by
  induction j with
  | zero => intro f h; change eval x (f * f) = 0; rw [map_mul, show eval x f = 0 from h, mul_zero]
  | succ j ih => intro f h; change eval x (∑ i, N j (pderiv i f)) = 0; rw [map_sum]; exact Finset.sum_eq_zero fun i _ => ih (h i)

/-- the derivative in the direction `u`, as a polynomial -/
def dd (u : Fin n → ℂ) (f : Pol n) : Pol n := ∑ i, C (u i) * pderiv i f

theorem dd_eval (u : Fin n → ℂ) (f : Pol n) (z : Fin n → ℂ) : eval z (dd u f) = de z u f := by
  rw [dd, de, map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul, eval_C, mul_comm]
theorem dd_add (u : Fin n → ℂ) (f g : Pol n) : dd u (f + g) = dd u f + dd u g := by
  simp only [dd, map_add, mul_add, Finset.sum_add_distrib]
theorem dd_mul (u : Fin n → ℂ) (f g : Pol n) : dd u (f * g) = f * dd u g + g * dd u f := by
  simp only [dd, Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
theorem dd_sum {ι : Type*} (S : Finset ι) (u : Fin n → ℂ) (f : ι → Pol n) : dd u (∑ i ∈ S, f i) = ∑ i ∈ S, dd u (f i) := by
  simp only [dd, map_sum, Finset.mul_sum]; rw [Finset.sum_comm]
theorem dd_pderiv (u : Fin n → ℂ) (i : Fin n) (f : Pol n) : dd u (pderiv i f) = pderiv i (dd u f) := by
  simp only [dd, map_sum, pderiv_C_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [pderiv_comm']

/-- the second derivative of `G_j` at a point at which the derivatives of order `j` are `0` -/
theorem N_second (u : Fin n → ℂ) {j : ℕ} : ∀ {f : Pol n}, Zr x j f → eval x (dd u (dd u (N j f))) = 2 * eval x (N j (dd u f)) := by
  induction j with
  | zero =>
    intro f h
    change eval x (dd u (dd u (f * f))) = 2 * eval x (dd u f * dd u f)
    rw [dd_mul, dd_add, dd_mul]
    simp only [map_add, map_mul, show eval x f = 0 from h]; ring
  | succ j ih =>
    intro f h
    change eval x (dd u (dd u (∑ i, N j (pderiv i f)))) = 2 * eval x (∑ i, N j (pderiv i (dd u f)))
    rw [dd_sum, dd_sum, map_sum, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [ih (h i), dd_pderiv]

/-- Euler's formula for the derivatives of order `j` -/
theorem Zr_euler {j : ℕ} : ∀ {f : Pol n} {k : ℕ}, f.IsHomogeneous k → Zr x j f → Zr x j (dd x f) := by
  induction j with
  | zero =>
    intro f k hf h
    change eval x (dd x f) = 0
    have h1 := Dat.euler_eval hf x
    rw [show eval x f = 0 from h, mul_zero, dotProduct_comm] at h1
    rw [dd_eval]; exact h1
  | succ j ih => intro f k hf h i; rw [← dd_pderiv]; exact ih hf.pderiv (h i)

theorem Zr_top {k : ℕ} : ∀ {f : Pol n}, f.IsHomogeneous k → Zr x k f → f = 0 := by
  induction k with
  | zero =>
    intro f hf h
    have h1 : f = C (f.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hf.totalDegree_le)
    have h2 : eval x f = 0 := h
    rw [h1, eval_C] at h2
    rw [h1, h2, map_zero]
  | succ k ih =>
    intro f hf h
    have h1 := hf.sum_X_mul_pderiv
    rw [Finset.sum_eq_zero fun i _ => by rw [ih (hf.pderiv (i := i)) (h i), mul_zero]] at h1
    exact (smul_eq_zero.mp h1.symm).resolve_left (by omega)

section Norm

variable {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} {α : Basis (Fin n) ℝ (EV n)} {s : Fin n → W} [Fintype W] {D : Dat (Fin n) W} {a t : Fin n}

theorem equi_grad {f : Pol n} {k : ℕ} (hf : f ∈ Inv D.p k) : Equi D (gr f) := fun w z => D.grad_inv f w (inv_of_range hf.2 w) z

/-- a polynomial that is constant along `v`, hence along the orbit of `v`, is constant -/
theorem not_constant (h : Sys W α s) (hW : IsFinIrrRefl W) (hρ : D.ρ = matH W) {F : Pol n} {k : ℕ} (hF : F ∈ Inv D.p k) (hk : 1 ≤ k)
    (h0 : dd (oc α a) F = 0) : F = 0 := by
  have hx : ∀ z, oc α a ⬝ᵥ Dat.grad F z = 0 := fun z => by
    have := congrArg (eval z) h0
    rw [dd_eval, map_zero] at this
    rw [dotProduct_comm]; exact this
  have hg : ∀ j z, Dat.grad F (D.act (s j) z) = Dat.grad F z - (2 * (ac α j ⬝ᵥ Dat.grad F z)) • ac α j := fun j z => by
    rw [D.grad_inv F (s j) (inv_of_range hF.2 _), act_s h hρ]
  have h1 := h.A_irr hW {j | ∀ z, ac α j ⬝ᵥ Dat.grad F z = 0} ⟨a, fun z => by
      have := hx (D.act (s a) z)
      rw [hg, dotProduct_sub, hx, dotProduct_smul, oc_ac, ite_eq_left rfl, smul_eq_mul] at this
      linear_combination (-1/2 : ℂ) * this⟩ (by
    intro j hj k hA z
    have hjk : j ≠ k := by rintro rfl; exact hA (h.A_self j)
    have := hj (D.act (s k) z)
    rw [hg, dotProduct_sub, hj, dotProduct_smul, smul_eq_mul, zero_sub, neg_eq_zero] at this
    have h2 : ac α j ⬝ᵥ ac α k ≠ 0 := by
      rw [ac_dot]; intro h1
      exact hA (by rw [h.A_ne hjk, Complex.ofReal_eq_zero.mp h1]; simp)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h2)).resolve_left two_ne_zero)
  refine MvPolynomial.funext fun z => ?_
  have h2 : Dat.grad F z = 0 := ac_sep (α := α) fun j => (h1 ▸ Set.mem_univ j : j ∈ {j | ∀ z, ac α j ⬝ᵥ Dat.grad F z = 0}) z
  have h3 := Dat.euler_eval hF.1 z
  rw [h2, dotProduct_zero] at h3
  rw [map_zero]
  exact (mul_eq_zero.mp h3.symm).resolve_left (by exact_mod_cast (by omega : k ≠ 0))

/-- `ε(G_1) ≠ 0` if and only if `F(v) ≠ 0`, and the same for `ε(F)`. -/
theorem eps_iff (hn : 3 ≤ n) (hx : Vert D x) {F : Pol n} {k : ℕ} (hF : F ∈ Inv D.p k) (hk : 2 ≤ k) (hl : lap F = 0)
    {u : Fin n → ℂ} (hu : x ⬝ᵥ u = 0) (hu0 : u ≠ 0) {e e1 : ℂ} (h : Line x (gr F) e) (h1 : Line x (gr (N 1 F)) e1) :
    (e ≠ 0 ↔ eval x F ≠ 0) ∧ (e1 ≠ 0 ↔ eval x F ≠ 0) := by
  have h2 := harmonic_eps hx hF (by omega) hl h
  have h3 := eps_sqg hx hF hk h h1 hu hu0
  set b := (k * eval x F / (x ⬝ᵥ x)) with hb
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hn1 : (n : ℂ) - 1 ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast (by omega : n ≠ 1)
  have hn2 : (n : ℂ) - 2 ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast (by omega : n ≠ 2)
  have hk1 : (k : ℂ) - 1 ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast (by omega : k ≠ 1)
  have hkn : (k : ℂ) + n - 2 ≠ 0 := by
    have : (k : ℂ) + n - 2 = ((k + n - 2 : ℕ) : ℂ) := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [this]; exact_mod_cast (by omega : k + n - 2 ≠ 0)
  have hb0 : b ≠ 0 ↔ eval x F ≠ 0 := by
    rw [hb, div_ne_zero_iff, mul_ne_zero_iff]
    exact ⟨fun h => h.1.2, fun h => ⟨⟨hk0, h⟩, hx.1⟩⟩
  have he : e ≠ 0 ↔ b ≠ 0 := by
    constructor
    · intro h0 hb; rw [hb, mul_zero, neg_zero] at h2; exact (mul_ne_zero hn1 h0) h2
    · intro h0 he; rw [he, mul_zero] at h2; exact (neg_ne_zero.mpr (mul_ne_zero hkn h0)) h2.symm
  refine ⟨he.trans hb0, Iff.trans ?_ hb0⟩
  have h4' : ((n : ℂ) - 1) * (e + k * b) = ((k - 1) * (n - 2)) * b := by linear_combination h2
  constructor
  · intro h5 hb; exact h5 (by rw [h3, not_not.mp (he.not.mpr (not_not.mpr hb))]; ring)
  · intro h5 h6
    rw [h6] at h3
    rcases mul_eq_zero.mp h3.symm with h7 | h7
    · exact he.mpr h5 ((mul_eq_zero.mp h7).resolve_left two_ne_zero)
    · rw [h7, mul_zero] at h4'
      exact mul_ne_zero (mul_ne_zero hk1 hn2) h5 h4'.symm

/-- **The norms.** Some `ε(G_j)` with `1 ≤ j ≤ d - 2` is not `0`; for `F(v) ≠ 0` one can take `j = 1`. -/
theorem exists_norm (hn : 3 ≤ n) (h : Sys W α s) (hW : IsFinIrrRefl W) (hρ : D.ρ = matH W) (hat : a ≠ t)
    (ha : ∀ j, j ≠ a → j ≠ t → ⟪α a, α j⟫ = 0) {F : Pol n} {d : ℕ} (hF : F ∈ Inv D.p d) (hd : 3 ≤ d) (hl : lap F = 0) (h0 : F ≠ 0) (hr : IsReal F) :
    ∃ j, 1 ≤ j ∧ j ≤ d - 2 ∧ (∃ e, e ≠ 0 ∧ Line (oc α a) (gr (N j F)) e) ∧ (j = 1 → eval (oc α a) F ≠ 0) := by
  set x := oc α a with hxd
  have hx : Vert D x := vert_oc (D := D) h hρ a
  have hu : x ⬝ᵥ ac α t = 0 := by rw [oc_ac, ite_eq_right hat.symm]
  have hu0 : ac α t ≠ 0 := fun h0 => by have := ac_self h t; rw [h0] at this; simp at this
  have hxr : ∀ j, starRingEnd ℂ (x j) = x j := fun j => Complex.conj_ofReal _
  have hN := fun j => N_mem hF hl j
  choose ε hε using fun j => line_exists h hW hρ hat ha (equi_grad (hN j))
  obtain ⟨e, he⟩ := line_exists h hW hρ hat ha (equi_grad hF)
  have hiff := eps_iff hn hx hF (by omega) hl hu hu0 he (hε 1)
  by_cases hA : eval x F ≠ 0
  · exact ⟨1, le_rfl, by omega, ⟨_, hiff.2.mpr hA, hε 1⟩, fun _ => hA⟩
  by_contra hcon
  have hε0 : ∀ j, 1 ≤ j → j ≤ d - 2 → ε j = 0 := fun j h1 h2 => by
    by_contra h3
    refine hcon ⟨j, h1, h2, ⟨_, h3, hε j⟩, ?_⟩
    rintro rfl; exact absurd (hiff.2.mp h3) hA
  have hA0 : eval x F = 0 := not_not.mp hA
  have hZ : ∀ j, j + 1 ≤ d - 1 → Zr x (j + 1) F := by
    intro j
    induction j with
    | zero =>
      intro _ i
      have h1 := congrFun (grad_vert hx hF.1 (inv_of_range hF.2)) i
      rw [hA0] at h1
      have h2 : Dat.grad F x i = 0 := by simpa using h1
      exact h2
    | succ j ih =>
      intro hj
      have hz := ih (by omega)
      obtain ⟨b, hb, hb'⟩ := hε (j + 1)
      have hb0 : b = 0 := by
        have h1 := grad_vert hx (hN (j+1)).1 (inv_of_range (hN (j+1)).2)
        rw [N_zero hz] at h1
        obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
          by_contra hc; push Not at hc
          exact hx.1 (by simp [dotProduct, hc])
        have h2 := hb i
        rw [show eval x (gr (N (j+1) F) i) = _ from congrFun h1 i] at h2
        exact (mul_eq_zero.mp (by simpa using h2.symm)).resolve_right hi
      rw [hε0 (j + 1) (by omega) (by omega), hb0, add_zero] at hb'
      have hdir : ∀ u, x ⬝ᵥ u = 0 → (∀ i, starRingEnd ℂ (u i) = u i) → Zr x (j + 1) (dd u F) := fun u hu hur => by
        have h1 := N_second u hz
        have h2 : eval x (dd u (dd u (N (j+1) F))) = 0 := by
          rw [dd, map_sum]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [map_mul, ← dd_pderiv, dd_eval, show de x u (pderiv i (N (j+1) F)) = _ from hb' u hu i]; simp
        rw [h2] at h1
        have hre : IsReal (dd u F) := IsReal.sum fun i _ => by
          rw [IsReal, map_mul, MvPolynomial.map_C, hur, conj_pderiv, hr]
        obtain ⟨r, -, h4, h5⟩ := N_real hxr (j := j + 1) hre
        rw [h4] at h1
        exact h5 (by exact_mod_cast (mul_eq_zero.mp h1.symm).resolve_left two_ne_zero)
      intro i
      set c := x i / (x ⬝ᵥ x) with hc
      set u : Fin n → ℂ := Pi.single i 1 - c • x with hu
      have hxx : starRingEnd ℂ (x ⬝ᵥ x) = x ⬝ᵥ x := by simp only [dotProduct, map_sum, map_mul, hxr]
      have e1 : pderiv i F = C c * dd x F + dd u F := by
        have h1 : dd u F = pderiv i F - C c * dd x F := by
          simp only [dd, hu, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
          congr 1
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hk; simp [Pi.single_eq_of_ne hk]
          · simp
        rw [h1]; ring
      rw [e1]
      refine ((Zr_euler hF.1 hz).smul c).add (hdir u ?_ fun k => ?_)
      · rw [hu, dotProduct_sub, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul, hc, div_mul_cancel₀ _ hx.1, sub_self]
      · rw [hu]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, hxr, hc, map_div₀, hxx, Pi.single_apply]
        split_ifs <;> simp
  have h1 := hZ (d - 2) (by omega)
  have hdh : (dd x F).IsHomogeneous (d - 2 + 1) := by
    refine IsHomogeneous.sum _ _ _ fun i _ => ?_
    have := (isHomogeneous_C (Fin n) (x i)).mul (hF.1.pderiv (i := i))
    rwa [zero_add, show d - 1 = d - 2 + 1 by omega] at this
  have h2 := Zr_top hdh (Zr_euler hF.1 h1)
  exact h0 (not_constant h hW hρ hF (by omega) h2)

/-- **Invariants of degree three.** A real invariant `ψ ≠ 0` of degree `3` has `ψ(v) ≠ 0`, and `ε(ψ) ≠ 0`. -/
theorem cubic_ne (hn : 3 ≤ n) (h : Sys W α s) (hW : IsFinIrrRefl W) (hρ : D.ρ = matH W) (hat : a ≠ t)
    (ha : ∀ j, j ≠ a → j ≠ t → ⟪α a, α j⟫ = 0) {ψ : Pol n} (hF : ψ ∈ Inv D.p 3) (hl : lap ψ = 0) (h0 : ψ ≠ 0) (hr : IsReal ψ) :
    eval (oc α a) ψ ≠ 0 ∧ ∃ e, e ≠ 0 ∧ Line (oc α a) (gr ψ) e := by
  obtain ⟨j, h1, h2, -, h3⟩ := exists_norm hn h hW hρ hat ha hF le_rfl hl h0 hr
  have hA := h3 (by omega)
  obtain ⟨e, he⟩ := line_exists h hW hρ hat ha (equi_grad hF)
  obtain ⟨e1, he1⟩ := line_exists h hW hρ hat ha (equi_grad (N_mem hF hl 1))
  refine ⟨hA, e, (eps_iff hn (vert_oc (D := D) h hρ a) hF (by norm_num) hl (u := ac α t) (by rw [oc_ac, ite_eq_right hat.symm])
    (fun h0 => by have := ac_self h t; rw [h0] at this; simp at this) he he1).1.mpr hA, he⟩

end Norm

end AppendixB
