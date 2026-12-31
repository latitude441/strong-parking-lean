/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FlatStructure.Weights

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The product `u ⋆ v` that the mirrors define

Notation. W is a finite irreducible reflection group on R^n, N the number of its reflections, h its Coxeter number, p_1, .., p_n basic invariants of the degrees d_1, .., d_n, p_n the one of degree h. J is the matrix of the gradients of the p_i, delta = det J, B the matrix of polynomials with J J^T = B(p), eta the derivative of B
along the last coordinate. For a reflection s let beta_s be a unit normal of its mirror and b_s(x) = beta_s . x. For x on no mirror, u * v = sum over s of 2 (beta_s . u)(beta_s . v)/b_s(x) beta_s. X = adj(J) e_n, and Xi = sum of X_s d/dx_s, so Xi(q(p)) = delta (dq/dy_n)(p). The weight of the coordinate y_i is d_i.

## Hand proof

(1) By Euler, x . grad(q(p)) = (E q)(p), E = sum of d_i y_i d/dy_i. So q has the weight k if and only if q(p) is homogeneous of degree k.
(2) alt_exists: an alternating polynomial is delta times a polynomial in the p_j.
(3) pair_FF_dvd: g = J^T a(p) is equivariant, so on the mirror of s it is fixed by s, and beta_s . g = 0 there. So b_s divides beta_s . g.
(4) tri_act: w^(-1) beta_s is plus or minus the normal of w^(-1) s w, and the terms of the sum do not change if a normal changes its sign. So (u * v) . z is invariant if W acts on x, u, v, z.
(5) exists_Cm. By (3) grad p_i . (X * grad p_j) is a polynomial. It is alternating by (4), so it is delta C_ij(p). The weight of C_ij is d_i + d_j - h - 2 < h, so C_ij does not contain y_n.
(6) At v: h p_n(v) X(v) = delta(v) v. The sum over s of 2 (beta_s . a)(beta_s . b) is h (a . b). So C(P(v)) = eta(0).

## Fidelity statement

tri is (a * b) . c at the point x. Off says that x is on no mirror. exists_Cm has the identity of (6) as a hypothesis; the module Associativity proves it.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
open MvPolynomial Matrix Module NCCount
open scoped RealInnerProductSpace
namespace FlatStructure
namespace Star
variable {n : ℕ}
noncomputable def eux : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ) :=
  ∑ s, (X s : MvPolynomial (Fin n) ℂ) • pderiv s
theorem eux_apply (q : MvPolynomial (Fin n) ℂ) : eux q = ∑ s, X s * pderiv s q := by
  have h := congrArg (fun φ : MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ => φ q)
    (Derivation.coe_sum_linearMap (Finset.univ : Finset (Fin n)) fun s => (X s : MvPolynomial (Fin n) ℂ) •
      (pderiv s : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ)))
  simp only [LinearMap.sum_apply] at h
  exact h
def HX (q : MvPolynomial (Fin n) ℂ) (κ : ℂ) : Prop := eux q = C κ * q
theorem HX.congr {q : MvPolynomial (Fin n) ℂ} {κ κ' : ℂ} (h : HX q κ) (e : κ = κ') : HX q κ' := e ▸ h
theorem HX.of_hom {q : MvPolynomial (Fin n) ℂ} {m : ℕ} (h : q.IsHomogeneous m) : HX q m := NCL.pext fun x => by
  rw [map_mul, eval_C, ← NCL.Dat.euler_eval h x, eux_apply, map_sum, dotProduct]
  exact Finset.sum_congr rfl fun s _ => by rw [map_mul, eval_X]; rfl
theorem HX.mul {p q : MvPolynomial (Fin n) ℂ} {a b : ℂ} (hp : HX p a) (hq : HX q b) : HX (p * q) (a + b) := by
  have hp' : eux p = C a * p := hp
  have hq' : eux q = C b * q := hq
  show eux (p * q) = _
  rw [Derivation.leibniz, hp', hq', smul_eq_mul, smul_eq_mul, C_add]; ring
theorem HX.C_mul {q : MvPolynomial (Fin n) ℂ} {κ : ℂ} (h : HX q κ) (a : ℂ) : HX (MvPolynomial.C a * q) κ := by
  have h' : eux q = MvPolynomial.C κ * q := h
  show eux (MvPolynomial.C a * q) = _
  rw [Derivation.leibniz, h', derivation_C, smul_zero, add_zero, smul_eq_mul]; ring
theorem HX.add {p q : MvPolynomial (Fin n) ℂ} {a : ℂ} (hp : HX p a) (hq : HX q a) : HX (p + q) a := by
  have hp' : eux p = MvPolynomial.C a * p := hp
  have hq' : eux q = MvPolynomial.C a * q := hq
  show eux (p + q) = _
  rw [map_add, hp', hq', mul_add]
theorem HX.sub {p q : MvPolynomial (Fin n) ℂ} {a : ℂ} (hp : HX p a) (hq : HX q a) : HX (p - q) a := by
  have hp' : eux p = MvPolynomial.C a * p := hp
  have hq' : eux q = MvPolynomial.C a * q := hq
  show eux (p - q) = _
  rw [map_sub, hp', hq', mul_sub]
theorem HX.sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) ℂ) (κ : ℂ) (h : ∀ i ∈ s, HX (f i) κ) : HX (∑ i ∈ s, f i) κ := by
  show eux (∑ i ∈ s, f i) = _
  rw [map_sum, Finset.mul_sum]; exact Finset.sum_congr rfl h
theorem HX.cancel {p q : MvPolynomial (Fin n) ℂ} {a b : ℂ} (hp : HX p a) (h0 : p ≠ 0) (h : HX (p * q) b) : HX q (b - a) := by
  have hp' : eux p = MvPolynomial.C a * p := hp
  have h' : eux (p * q) = MvPolynomial.C b * (p * q) := h
  rw [Derivation.leibniz, hp', smul_eq_mul, smul_eq_mul] at h'
  show eux q = _
  refine mul_left_cancel₀ h0 ?_
  rw [C_sub]
  linear_combination h'
theorem HX.pair {f : Fin n → MvPolynomial (Fin n) ℂ} {κ : ℂ} (h : ∀ i, HX (f i) κ) (b : NCL.EV n) : HX (pair b f) κ :=
  HX.sum _ _ _ fun i _ => (h i).C_mul _
section
variable {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} [Fintype W] [Fintype (Refl W)] (D : NCL.Dat (Fin n) W)
theorem eux_aeval (q : MvPolynomial (Fin n) ℂ) : eux (aeval D.p q) = aeval D.p (eul D q) := by
  rw [eux_apply, eul_apply]
  simp only [NCBez.pderiv_aeval, Finset.mul_sum]
  rw [Finset.sum_comm, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h : HX (D.p t) (D.d t) := HX.of_hom (D.hom t)
  unfold HX at h
  rw [eux_apply] at h
  rw [map_mul, map_mul, aeval_X, aeval_C, algebraMap_eq, ← h, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => by ring
theorem WH.of_HX {q : MvPolynomial (Fin n) ℂ} {κ : ℂ} (h : HX (aeval D.p q) κ) : WH D q κ := by
  unfold HX at h
  unfold WH
  have h1 : aeval D.p (eul D q) = aeval D.p (MvPolynomial.C κ * q) := by rw [← eux_aeval, h, map_mul, aeval_C, algebraMap_eq]
  exact D.aeval_inj h1
theorem HX.of_WH {q : MvPolynomial (Fin n) ℂ} {κ : ℂ} (h : WH D q κ) : HX (aeval D.p q) κ := by
  unfold WH at h
  unfold HX
  rw [eux_aeval, h, map_mul, aeval_C, algebraMap_eq]
variable {D} in
theorem WH.pd {q : MvPolynomial (Fin n) ℂ} {κ : ℂ} (h : WH D q κ) : WH D (pderiv D.last q) (κ - D.h) := by
  have h' : eul D q = MvPolynomial.C κ * q := h
  have h1 := eul_pd D q
  rw [h', pderiv_C_mul] at h1
  show eul D (pderiv D.last q) = _
  rw [C_sub]; linear_combination -h1
variable {D} in
theorem WH.free {q : MvPolynomial (Fin n) ℂ} {κ : ℂ} (h : WH D q κ) (hk : ∀ k : ℕ, (k : ℂ) ≠ κ - D.h) : pderiv D.last q = 0 :=
  h.pd.zero hk
variable (β : Refl W → NCL.EV n) (hβ : ∀ s, IsReflIn (β s) s.1) (hρ : D.ρ = NCL.matH W) (hβ1 : ∀ s, ‖β s‖ = 1)
def Off (x : Fin n → ℂ) : Prop := ∀ s, NCL.cr (β s).ofLp ⬝ᵥ x ≠ 0
noncomputable def tri (x a b c : Fin n → ℂ) : ℂ :=
  ∑ s, 2 * (NCL.cr (β s).ofLp ⬝ᵥ a) * (NCL.cr (β s).ofLp ⬝ᵥ b) * (NCL.cr (β s).ofLp ⬝ᵥ c) / (NCL.cr (β s).ofLp ⬝ᵥ x)
theorem cr_neg (b : NCL.EV n) : NCL.cr (-b).ofLp = -NCL.cr b.ofLp := by funext i; simp [NCL.cr]
include hβ hβ1 in
theorem cj_sign (w : W) (s : Refl W) : w.1⁻¹ (β s) = β (cj w s) ∨ w.1⁻¹ (β s) = -β (cj w s) := by
  obtain ⟨t, ht⟩ := refl_unique (hβ (cj w s)) (conj_refl (hβ s) w.1)
  have h1 := congrArg norm ht
  rw [(w.1⁻¹).norm_map, norm_smul, hβ1, hβ1, mul_one, Real.norm_eq_abs] at h1
  rcases (abs_eq (zero_le_one' ℝ)).mp h1.symm with h | h
  · left; rw [ht, h, one_smul]
  · right; rw [ht, h, neg_smul, one_smul]
include hβ hβ1 in
theorem sum_conj (w : W) (F : NCL.EV n → ℂ) (hF : ∀ b, F (-b) = F b) : ∑ s, F (w.1⁻¹ (β s)) = ∑ s, F (β s) := by
  have hbij : Function.Bijective (cj w) := Finite.injective_iff_bijective.mp (cj_inj w)
  rw [← hbij.sum_comp (fun s => F (β s))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases cj_sign β hβ hβ1 w s with h | h
  · rw [h]
  · rw [h, hF]
include hβ hβ1 hρ in
theorem tri_act (w : W) (x a b c : Fin n → ℂ) :
    tri β (NCL.cmat w.1 *ᵥ x) (NCL.cmat w.1 *ᵥ a) (NCL.cmat w.1 *ᵥ b) (NCL.cmat w.1 *ᵥ c) = tri β x a b c := by
  unfold tri
  simp only [cr_move D hρ]
  refine sum_conj β hβ hβ1 w (fun e => 2 * (NCL.cr e.ofLp ⬝ᵥ a) * (NCL.cr e.ofLp ⬝ᵥ b) * (NCL.cr e.ofLp ⬝ᵥ c) / (NCL.cr e.ofLp ⬝ᵥ x)) fun e => ?_
  simp only [cr_neg, neg_dotProduct]
  rw [show 2 * -(NCL.cr e.ofLp ⬝ᵥ a) * -(NCL.cr e.ofLp ⬝ᵥ b) * -(NCL.cr e.ofLp ⬝ᵥ c) =
    -(2 * (NCL.cr e.ofLp ⬝ᵥ a) * (NCL.cr e.ofLp ⬝ᵥ b) * (NCL.cr e.ofLp ⬝ᵥ c)) by ring, neg_div_neg_eq]
include hβ hβ1 hρ in
theorem Off.act {x : Fin n → ℂ} (h : Off β x) (w : W) : Off β (NCL.cmat w.1 *ᵥ x) := fun s => by
  rw [cr_move D hρ]
  rcases cj_sign β hβ hβ1 w s with h1 | h1
  · rw [h1]; exact h _
  · rw [h1, cr_neg, neg_dotProduct]; exact neg_ne_zero.mpr (h _)
include hβ in
theorem zero_off {q : MvPolynomial (Fin n) ℂ} (h : ∀ x, Off β x → eval x q = 0) : q = 0 := by
  have h1 : q * ∏ s, lf (β s) = 0 := NCL.pext fun x => by
    rw [map_mul, map_zero, map_prod, mul_eq_zero]
    by_cases hx : Off β x
    · exact Or.inl (h x hx)
    · right
      unfold Off at hx
      push Not at hx
      obtain ⟨s, hs⟩ := hx
      exact Finset.prod_eq_zero (Finset.mem_univ s) (by rw [eval_lf]; exact hs)
  exact (mul_eq_zero.mp h1).resolve_right (Finset.prod_ne_zero_iff.mpr fun s _ => (lf_irr (hβ s).1).ne_zero)
include hβ in
theorem eq_off {q q' : MvPolynomial (Fin n) ℂ} (h : ∀ x, Off β x → eval x q = eval x q') : q = q' :=
  sub_eq_zero.mp (zero_off β hβ fun x hx => by rw [map_sub, h x hx, sub_self])
include hβ hρ hβ1 in
theorem alt_exists (T : MvPolynomial (Fin n) ℂ) (hT : ∀ (w : W) x, eval (D.act w x) T = (D.R w).det * eval x T) :
    ∃ G : MvPolynomial (Fin n) ℂ, T = del D * aeval D.p G := by
  obtain ⟨c, hc, hdel⟩ := del_eq β hβ D hρ hβ1
  have h1 : ∀ s, lf (β s) ∣ T := fun s => alt_dvd (hβ s) fun x => by
    have := hT ⟨s.1, s.2.1⟩ x
    rw [act_eq D hρ, R_eq D hρ, det_refl (hβ s)] at this
    rw [this]; ring
  have h2 : del D ∣ T := by
    rw [hdel]; exact (IsUnit.mul_left_dvd ((isUnit_iff_ne_zero.mpr hc).map C)).mpr (prod_dvd β hβ h1)
  obtain ⟨γ, hγ⟩ := h2
  have h3 : ∀ w x, eval (D.act w x) γ = eval x γ := by
    intro w
    have h4 : del D * (NCL.sub (D.R w) γ - γ) = 0 := NCL.pext fun x => by
      have h5 := hT w x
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
theorem FF_single (i s : Fin n) : FF D (Pi.single i 1) s = pderiv s (D.p i) := by
  rw [FF, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, map_one, one_mul]
  · intro j _ hj; rw [Pi.single_eq_of_ne hj, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
include hρ in
theorem FF_eq (a : Fin n → MvPolynomial (Fin n) ℂ) (w : W) (x : Fin n → ℂ) :
    (fun i => eval (NCL.cmat w.1 *ᵥ x) (FF D a i)) = NCL.cmat w.1 *ᵥ fun i => eval x (FF D a i) := funext fun i => by
  have h := FF_act D a w x i
  rw [act_eq D hρ, R_eq D hρ] at h; exact h
include hβ hρ in
theorem pair_FF_dvd (a : Fin n → MvPolynomial (Fin n) ℂ) (s : Refl W) : lf (β s) ∣ pair (β s) (FF D a) :=
  alt_dvd (hβ s) fun x => by
    rw [eval_pair, eval_pair, FF_eq D hρ a ⟨s.1, s.2.1⟩ x, dot_refl (hβ s)]
noncomputable def gp (i : Fin n) (x : Fin n → ℂ) : Fin n → ℂ := fun t => eval x (pderiv t (D.p i))
noncomputable def Xx (x : Fin n → ℂ) : Fin n → ℂ := fun i => eval x (Xv D i)
include hρ in
theorem gp_act (i : Fin n) (w : W) (x : Fin n → ℂ) : gp D i (NCL.cmat w.1 *ᵥ x) = NCL.cmat w.1 *ᵥ gp D i x := by
  have h := FF_eq D hρ (Pi.single i 1) w x
  simp only [FF_single] at h
  exact h
include hρ in
theorem Xx_act (w : W) (x : Fin n → ℂ) : Xx D (NCL.cmat w.1 *ᵥ x) = (NCL.cmat w.1).det • (NCL.cmat w.1 *ᵥ Xx D x) := by
  have h := X_act D w x
  rw [act_eq D hρ, R_eq D hρ] at h; exact h
theorem tri_smul (r : ℂ) (x a b c : Fin n → ℂ) : tri β x (r • a) b c = r * tri β x a b c := by
  unfold tri
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [dotProduct_smul, smul_eq_mul]; ring
include hβ hρ hβ1 in
theorem off_v : Off β D.v := fun s hs => by
  obtain ⟨c, hc, hdel⟩ := del_eq β hβ D hρ hβ1
  refine del_v D ?_
  rw [hdel, map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ s) (by rw [eval_lf]; exact hs), mul_zero]
include hβ hρ hβ1 in
theorem exists_Cm (hcas : ∀ a b : Fin n → ℂ, ∑ s, 2 * (NCL.cr (β s).ofLp ⬝ᵥ a) * (NCL.cr (β s).ofLp ⬝ᵥ b) = D.h * (a ⬝ᵥ b)) :
    ∃ Cm : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ), WM D Cm (fun _ => 1) ∧
      ∀ x, Off β x → ∀ i j, tri β x (Xx D x) (gp D i x) (gp D j x) = eval x (del D) * eval (D.P x) (Cm i j) := by
  classical
  have hq : ∀ (s : Refl W) (i : Fin n), ∃ q : MvPolynomial (Fin n) ℂ, pair (β s) (fun t => pderiv t (D.p i)) = lf (β s) * q := fun s i => by
    have h := pair_FF_dvd D β hβ hρ (Pi.single i 1) s
    have e : FF D (Pi.single i 1) = fun t => pderiv t (D.p i) := funext fun t => FF_single D i t
    rw [e] at h; exact h
  choose q hq using hq
  let T : Fin n → Fin n → MvPolynomial (Fin n) ℂ := fun i j =>
    ∑ s, C 2 * Xi D (lf (β s)) * q s i * pair (β s) (fun t => pderiv t (D.p j))
  have hT : ∀ i j x, Off β x → eval x (T i j) = tri β x (Xx D x) (gp D i x) (gp D j x) := fun i j x hx => by
    show eval x (∑ s, C 2 * Xi D (lf (β s)) * q s i * pair (β s) (fun t => pderiv t (D.p j))) = _
    rw [map_sum, tri]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h1 := congrArg (eval x) (hq s i)
    rw [eval_pair, map_mul, eval_lf] at h1
    rw [map_mul, map_mul, map_mul, eval_C, eval_Xi_lf, eval_pair, eq_div_iff (hx s)]
    change 2 * (NCL.cr (β s).ofLp ⬝ᵥ Xx D x) * eval x (q s i) * (NCL.cr (β s).ofLp ⬝ᵥ gp D j x) * (NCL.cr (β s).ofLp ⬝ᵥ x) = _
    change NCL.cr (β s).ofLp ⬝ᵥ gp D i x = _ at h1
    rw [h1]; ring
  have hTalt : ∀ i j (w : W) x, eval (D.act w x) (T i j) = (D.R w).det * eval x (T i j) := fun i j w => by
    have h0 : NCL.sub (D.R w) (T i j) = C (D.R w).det * T i j := eq_off β hβ fun x hx => by
      rw [NCL.eval_sub, map_mul, eval_C, R_eq D hρ, hT i j _ (hx.act D β hβ hρ hβ1 w), hT i j x hx, Xx_act D hρ, gp_act D hρ,
        gp_act D hρ, tri_smul, tri_act D β hβ hρ hβ1]
    intro x
    have h1 := congrArg (eval x) h0
    rwa [NCL.eval_sub, map_mul, eval_C] at h1
  choose Cm hCm using fun i j => alt_exists D β hβ hρ hβ1 (T i j) (hTalt i j)
  have key : ∀ x, Off β x → ∀ i j, tri β x (Xx D x) (gp D i x) (gp D j x) = eval x (del D) * eval (D.P x) (Cm i j) := fun x hx i j => by
    rw [← hT i j x hx, hCm, map_mul, NCL.eval_aeval]; rfl
  have hw : ∀ i j, WH D (Cm i j) ((D.d i : ℂ) + D.d j - (D.h + 2)) := fun i j => by
    have hd1 := D.d_ge i
    have hd2 := D.d_ge j
    have a1 : ∀ i t, HX (pderiv t (D.p i)) ((D.d i : ℂ) - 1) := fun i t => (HX.of_hom ((D.hom i).pderiv (i := t))).congr (by
      have := D.d_ge i
      rw [Nat.cast_sub (by omega), Nat.cast_one])
    have a2 : ∀ s, HX (lf (β s)) 1 := fun s => (HX.of_hom (lf_hom (β s))).congr Nat.cast_one
    have a3 : ∀ s, HX (q s i) ((D.d i : ℂ) - 1 - 1) := fun s => (a2 s).cancel (lf_irr (hβ s).1).ne_zero (by
      rw [← hq s i]; exact HX.pair (a1 i) (β s))
    have a4 : ∀ s, HX (Xi D (lf (β s))) (Nx D) := fun s => (HX.of_hom (Xi_hom D (m := 0) (lf_hom (β s)))).congr (by rw [Nat.add_zero])
    have a5 : HX (T i j) ((Nx D : ℂ) + (D.d i - 1 - 1) + (D.d j - 1)) := HX.sum _ _ _ fun s _ => by
      have := (((a4 s).mul (a3 s)).mul (HX.pair (a1 j) (β s))).C_mul 2
      rw [mul_assoc, mul_assoc]; rwa [mul_assoc] at this
    rw [hCm] at a5
    have a6 := (HX.of_hom (del_hom D)).cancel (del_ne D) a5
    refine (WH.of_HX D a6).congr ?_
    have a7 : (Nx D : ℂ) + D.h = Nd D + 1 := by exact_mod_cast Nx_eq D
    linear_combination a7
  refine ⟨Cm, ⟨hw, fun i j => (hw i j).free fun k hk => ?_, fun i j => ?_⟩, key⟩
  · have h1 : (k : ℂ) + 2 * D.h + 2 = D.d i + D.d j := by linear_combination hk
    have h2 : k + 2 * D.h + 2 = D.d i + D.d j := by exact_mod_cast h1
    have h3 := d_le D i
    have h4 := d_le D j
    omega
  · have h1 := key D.v (off_v D β hβ hρ hβ1) i j
    have h2 : ((D.h : ℂ) * D.P D.v D.last) • Xx D D.v = eval D.v (del D) • D.v := by
      funext t
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; exact X_v D t
    have h3 : tri β D.v D.v (gp D i D.v) (gp D j D.v) = D.h * (gp D i D.v ⬝ᵥ gp D j D.v) := by
      rw [← hcas, tri]
      refine Finset.sum_congr rfl fun s _ => ?_
      have := off_v D β hβ hρ hβ1 s
      rw [div_eq_iff this]; ring
    have h4 := tri_smul β ((D.h : ℂ) * D.P D.v D.last) D.v (Xx D D.v) (gp D i D.v) (gp D j D.v)
    rw [h2, tri_smul, h3, h1] at h4
    have h5 : gp D i D.v ⬝ᵥ gp D j D.v = D.P D.v D.last * D.eta 0 i j := by
      rw [← B_v, D.B_P, Matrix.mul_apply]; rfl
    rw [h5] at h4
    have h6 : eval D.v (del D) * (D.h * D.P D.v D.last) ≠ 0 := mul_ne_zero (del_v D) (mul_ne_zero (h_ne D) D.det_eta_ne.2)
    rw [mul_one]
    refine mul_left_cancel₀ h6 ?_
    linear_combination -h4
end
end Star
end FlatStructure
end
