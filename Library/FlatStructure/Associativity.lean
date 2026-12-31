/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FlatStructure.Coordinates
public import Library.ComplexReflection.ParkingOrbit

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The product `⋆` is associative, and the Casimir identity

Notation. W is a finite irreducible reflection group on R^n, N the number of its reflections, h its Coxeter number, p_1, .., p_n basic invariants of the degrees d_1, .., d_n, p_n the one of degree h. J is the matrix of the gradients of the p_i, delta = det J, B the matrix of polynomials with J J^T = B(p), eta the derivative of B
along the last coordinate. For a reflection s let beta_s be a unit normal of its mirror and b_s(x) = beta_s . x. For x on no mirror, u * v = sum over s of 2 (beta_s . u)(beta_s . v)/b_s(x) beta_s. X = adj(J) e_n, and Xi = sum of X_s d/dx_s, so Xi(q(p)) = delta (dq/dy_n)(p). The weight of the coordinate y_i is d_i.

## Hand proof

ass_el. The claim is u * (v * w) = v * (u * w). Fix a coordinate i, and write B_s for beta_s. The difference of the two sides is 2 times the sum over s and t of S_st/(b_s(x) b_t(x)), with
S_st = (B_s . B_t) ((B_s)_i (B_t . w) - (B_t)_i (B_s . w)) ((B_s . u)(B_t . v) - (B_s . v)(B_t . u)). S_st is symmetric in s and t, and S_ss = 0.
(1) Let z be a point with B_s . z = 0. The sum over t of S_st/(B_t . z) is 0. Replace each B_t by s B_t = B_t - 2 (B_s . B_t) B_s. This permutes the B_t up to signs, and the term does not change if B_t changes its sign, so the sum stays the same. But B_s . B_t changes its sign, and the two brackets and B_t . z do not change. So the sum is equal to its negative.
(2) B_s and B_t are not parallel for s different from t. So there is a point y with (B_t . x)(B_s . y) - (B_s . x)(B_t . y) not 0 for all s different from t (exists_off). The point z_s = (B_s . y) x - (B_s . x) y has B_s . z_s = 0. Partial fractions give
1/(b_s b_t) = (B_s . y)/(b_s (B_t . z_s)) + (B_t . y)/(b_t (B_s . z_t)), b_s = b_s(x). Multiply by S_st and take the sum: each part is 0 by (1).
casimir_el. The matrix K, the sum over s of 2 beta_s beta_s^T, commutes with W. An eigenspace of K in C^n is stable under W, so it is C^n: K = m. The trace gives m n = 2N = n h.

## Fidelity statement

ass_el: for x on no mirror and all u, v, w in C^n, u * (v * w) = v * (u * w); the product is commutative, so this is the associativity. casimir_el: the sum over s of 2 (beta_s . a)(beta_s . b) is h (a . b). W is a finite irreducible reflection group; for casimir_el a Coxeter element of W is part of the data.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open MvPolynomial Matrix Module NCCount
namespace FlatStructure
namespace Star
variable {n : ℕ}

theorem mext' {A B : Matrix (Fin n) (Fin n) ℂ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := Matrix.mulVec_injective (funext h)

theorem exists_off {ι : Type*} [Finite ι] (a : ι → Fin n → ℂ) (ha : ∀ i, a i ≠ 0) : ∃ y : Fin n → ℂ, ∀ i, a i ⬝ᵥ y ≠ 0 := by
  have := Fintype.ofFinite ι
  have h1 : ∏ i, (∑ j, C (a i j) * X j : MvPolynomial (Fin n) ℂ) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ h => ha i (funext fun j => by
    have h2 := congrArg (eval (Pi.single j 1)) h
    rw [map_sum] at h2
    simpa [Pi.single_apply] using h2)
  by_contra h2
  push Not at h2
  refine h1 (MvPolynomial.funext fun y => ?_)
  obtain ⟨i, hi⟩ := h2 y
  rw [map_prod, map_zero]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [← hi, map_sum]; simp [dotProduct]

section
variable {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} [Fintype W] [Fintype (Refl W)]
  (β : Refl W → NCL.EV n) (hβ : ∀ s, IsReflIn (β s) s.1) (hβ1 : ∀ s, ‖β s‖ = 1)

theorem cr_act (g : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n) (b : NCL.EV n) : NCL.cr (g b).ofLp = NCL.cmat g *ᵥ NCL.cr b.ofLp := by
  rw [NCL.cmat_cr, NCL.mat_ofLp]

include hβ hβ1 in
theorem cr_indep {s t : Refl W} (h : s ≠ t) (κ : ℂ) : NCL.cr (β s).ofLp ≠ κ • NCL.cr (β t).ofLp := fun e => h <| by
  have h1 := cr_one (hβ1 s)
  have h2 := cr_one (hβ1 t)
  have h3 : κ * κ = 1 := by rw [e, smul_dotProduct, dotProduct_smul, h2] at h1; simpa using h1
  have h4 : NCL.cmat s.1 = NCL.cmat t.1 := mext' fun z => by
    rw [NCL.crefl (hβ s) (hβ1 s), NCL.crefl (hβ t) (hβ1 t), e, smul_dotProduct, smul_smul, smul_eq_mul]
    congr 2; linear_combination 2 * (NCL.cr (β t).ofLp ⬝ᵥ z) * h3
  refine Subtype.ext (LinearIsometryEquiv.ext fun x => WithLp.ofLp_injective 2 (NCL.cr_inj ?_))
  rw [cr_act, cr_act, h4]

include hβ hβ1 in
/-- the product `⋆` is associative (elementary proof) -/
theorem ass_el (x : Fin n → ℂ) (hx : Off β x) (u v w : Fin n → ℂ) : st β x u (st β x v w) = st β x v (st β x u w) := by
  classical
  obtain ⟨B, hB⟩ : ∃ B : Refl W → Fin n → ℂ, ∀ s, B s = NCL.cr (β s).ofLp := ⟨_, fun _ => rfl⟩
  obtain ⟨y, hy⟩ := exists_off (n := n) (ι := {p : Refl W × Refl W // p.1 ≠ p.2}) (fun p => (B p.1.2 ⬝ᵥ x) • B p.1.1 - (B p.1.1 ⬝ᵥ x) • B p.1.2) (fun p h => by
    refine cr_indep β hβ hβ1 p.2 ((B p.1.1 ⬝ᵥ x) / (B p.1.2 ⬝ᵥ x)) ?_
    have h0 : B p.1.2 ⬝ᵥ x ≠ 0 := by rw [hB]; exact hx _
    rw [← hB, ← hB, div_eq_inv_mul, ← smul_smul, ← sub_eq_zero.mp h, smul_smul, inv_mul_cancel₀ h0, one_smul])
  funext i
  -- the double sum
  obtain ⟨S, hS⟩ : ∃ S : Refl W → Refl W → ℂ, ∀ s t, S s t = (B s ⬝ᵥ B t) * (B s i * (B t ⬝ᵥ w) - B t i * (B s ⬝ᵥ w)) * ((B s ⬝ᵥ u) * (B t ⬝ᵥ v) - (B s ⬝ᵥ v) * (B t ⬝ᵥ u)) := ⟨_, fun _ _ => rfl⟩
  have key : ∀ s, ∑ t, S s t / (B t ⬝ᵥ ((B s ⬝ᵥ y) • x - (B s ⬝ᵥ x) • y)) = 0 := fun s => by
    obtain ⟨z, hz⟩ : ∃ z, z = (B s ⬝ᵥ y) • x - (B s ⬝ᵥ x) • y := ⟨_, rfl⟩
    have hz0 : B s ⬝ᵥ z = 0 := by rw [hz, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
    have h1 : B s ⬝ᵥ B s = 1 := by rw [hB]; exact cr_one (hβ1 s)
    let F : NCL.EV n → ℂ := fun b => (B s ⬝ᵥ NCL.cr b.ofLp) * (B s i * (NCL.cr b.ofLp ⬝ᵥ w) - NCL.cr b.ofLp i * (B s ⬝ᵥ w)) * ((B s ⬝ᵥ u) * (NCL.cr b.ofLp ⬝ᵥ v) - (B s ⬝ᵥ v) * (NCL.cr b.ofLp ⬝ᵥ u)) / (NCL.cr b.ofLp ⬝ᵥ z)
    have h2 := sum_conj β hβ hβ1 (⟨s.1, s.2.1⟩ : W)⁻¹ F (fun b => by
      simp only [F, cr_neg, neg_dotProduct, dotProduct_neg, Pi.neg_apply]
      rw [div_neg, ← neg_div]; congr 1; ring)
    have h3 : ∀ t, F ((((⟨s.1, s.2.1⟩ : W)⁻¹).1)⁻¹ (β t)) = -F (β t) := fun t => by
      have h4 : (((⟨s.1, s.2.1⟩ : W)⁻¹).1)⁻¹ = s.1 := by simp
      have h5 : NCL.cr (s.1 (β t)).ofLp = NCL.cr (β t).ofLp - (2 * (B s ⬝ᵥ NCL.cr (β t).ofLp)) • B s := by rw [cr_act, NCL.crefl (hβ s) (hβ1 s), hB]
      rw [h4]
      simp only [F, h5, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, h1, hz0, smul_eq_mul, Pi.sub_apply, Pi.smul_apply, mul_zero, sub_zero]
      rw [← neg_div]; congr 1; ring
    simp only [h3, Finset.sum_neg_distrib] at h2
    have h6 : ∑ t, F (β t) = 0 := by linear_combination (-1 / 2 : ℂ) * h2
    rw [← h6]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [F, hS, ← hB, ← hz]
  have hl : ∀ s, B s ⬝ᵥ x ≠ 0 := fun s => by rw [hB]; exact hx s
  have h0 : ∑ s, ∑ t, S s t / ((B s ⬝ᵥ x) * (B t ⬝ᵥ x)) = 0 := by
    have e1 : ∀ s t, S s t / ((B s ⬝ᵥ x) * (B t ⬝ᵥ x)) = (B s ⬝ᵥ y) / (B s ⬝ᵥ x) * (S s t / (B t ⬝ᵥ ((B s ⬝ᵥ y) • x - (B s ⬝ᵥ x) • y))) +
        (B t ⬝ᵥ y) / (B t ⬝ᵥ x) * (S t s / (B s ⬝ᵥ ((B t ⬝ᵥ y) • x - (B t ⬝ᵥ x) • y))) := fun s t => by
      have e2 : S t s = S s t := by rw [hS, hS, dotProduct_comm (B t) (B s)]; ring
      rcases eq_or_ne s t with rfl | hst
      · have : S s s = 0 := by rw [hS]; ring
        rw [this]; simp
      · have h7 := hy ⟨(s, t), hst⟩
        simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul] at h7
        have e3 : B t ⬝ᵥ ((B s ⬝ᵥ y) • x - (B s ⬝ᵥ x) • y) = (B t ⬝ᵥ x) * (B s ⬝ᵥ y) - (B s ⬝ᵥ x) * (B t ⬝ᵥ y) := by
          rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
        have e4 : B s ⬝ᵥ ((B t ⬝ᵥ y) • x - (B t ⬝ᵥ x) • y) = -((B t ⬝ᵥ x) * (B s ⬝ᵥ y) - (B s ⬝ᵥ x) * (B t ⬝ᵥ y)) := by
          rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
        rw [e2, e3, e4]
        have := hl s; have := hl t
        field_simp; ring
    simp only [e1, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun s t => (B t ⬝ᵥ y) / (B t ⬝ᵥ x) * (S t s / (B s ⬝ᵥ ((B t ⬝ᵥ y) • x - (B t ⬝ᵥ x) • y))))]
    simp only [← Finset.mul_sum, key, mul_zero, Finset.sum_const_zero, add_zero]
  have hex : ∀ u v : Fin n → ℂ, st β x u (st β x v w) i = ∑ s, ∑ t, 4 * (B s ⬝ᵥ u) * (B t ⬝ᵥ v) * (B t ⬝ᵥ w) * (B s ⬝ᵥ B t) * B s i / ((B s ⬝ᵥ x) * (B t ⬝ᵥ x)) := fun u v => by
    rw [st_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [dot_st, tri, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [← hB]
    rw [dotProduct_comm (B t) (B s)]
    have := hl s; have := hl t
    field_simp; ring
  have h8 : ∀ u v : Fin n → ℂ, st β x u (st β x v w) i = ∑ s, ∑ t, 4 * (B t ⬝ᵥ u) * (B s ⬝ᵥ v) * (B s ⬝ᵥ w) * (B s ⬝ᵥ B t) * B t i / ((B s ⬝ᵥ x) * (B t ⬝ᵥ x)) := fun u v => by
    rw [hex, Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by rw [dotProduct_comm (B t) (B s), mul_comm (B t ⬝ᵥ x)]
  have h9 : (st β x u (st β x v w) i + st β x u (st β x v w) i) - (st β x v (st β x u w) i + st β x v (st β x u w) i) = 4 * ∑ s, ∑ t, S s t / ((B s ⬝ᵥ x) * (B t ⬝ᵥ x)) := by
    nth_rw 1 [hex u v]
    rw [h8 u v]
    nth_rw 1 [hex v u]
    rw [h8 v u, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hS]; ring
  rw [h0, mul_zero] at h9
  linear_combination (1 / 2 : ℂ) * h9

variable (D : NCL.Dat (Fin n) W) (hρ : D.ρ = NCL.matH W)
include hβ hβ1 hρ in
/-- the Casimir identity -/
theorem casimir_el (hW : IsFinIrrRefl W) {c : W} (hc : IsCoxeterElt W c) (a b : Fin n → ℂ) :
    ∑ s, 2 * (NCL.cr (β s).ofLp ⬝ᵥ a) * (NCL.cr (β s).ofLp ⬝ᵥ b) = D.h * (a ⬝ᵥ b) := by
  classical
  let K : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => ∑ s, 2 * NCL.cr (β s).ofLp i * NCL.cr (β s).ofLp j
  have hK : ∀ v i, (K *ᵥ v) i = ∑ s, 2 * (NCL.cr (β s).ofLp ⬝ᵥ v) * NCL.cr (β s).ofLp i := fun v i => by
    simp only [K, mulVec, dotProduct, of_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => by ring
  have : Nonempty (Fin n) := ⟨D.one⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue K.mulVecLin
  have hU : ∀ w : W, ∀ x ∈ Module.End.eigenspace K.mulVecLin μ, NCL.cmat w.1 *ᵥ x ∈ Module.End.eigenspace K.mulVecLin μ := fun w x hx => by
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at hx ⊢
    rw [← mulVec_smul, ← hx]
    funext i
    rw [hK]
    have h1 : ∀ s, NCL.cr (β s).ofLp = NCL.cmat w.1 *ᵥ NCL.cr (w.1⁻¹ (β s)).ofLp := fun s => by
      rw [← cr_act]; exact congrArg (fun e : NCL.EV n => NCL.cr e.ofLp) (w.1.apply_symm_apply (β s)).symm
    have h2 : ∀ s, 2 * (NCL.cr (β s).ofLp ⬝ᵥ NCL.cmat w.1 *ᵥ x) * NCL.cr (β s).ofLp i =
        (fun e : NCL.EV n => 2 * (NCL.cr e.ofLp ⬝ᵥ x) * (NCL.cmat w.1 *ᵥ NCL.cr e.ofLp) i) (w.1⁻¹ (β s)) := fun s => by
      rw [cr_move D hρ]; congr 1; rw [← h1]
    simp only [h2]
    refine (sum_conj β hβ hβ1 w (fun e : NCL.EV n => 2 * (NCL.cr e.ofLp ⬝ᵥ x) * (NCL.cmat w.1 *ᵥ NCL.cr e.ofLp) i) fun e => by simp only [cr_neg, neg_dotProduct, mulVec_neg, Pi.neg_apply]; ring).trans ?_
    change ∑ s, 2 * (NCL.cr (β s).ofLp ⬝ᵥ x) * ∑ j, NCL.cmat w.1 i j * NCL.cr (β s).ofLp j = ∑ j, NCL.cmat w.1 i j * (K *ᵥ x) j
    simp only [hK, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => by ring
  have hall : ∀ v, K *ᵥ v = μ • v := fun v => by
    have h1 := (HXP6R95Aux.irr hW hc _ hU).resolve_left hμ
    have h2 : v ∈ Module.End.eigenspace K.mulVecLin μ := by rw [h1]; trivial
    rwa [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at h2
  have htr1 : K.trace = 2 * Fintype.card (Refl W) := by
    simp only [Matrix.trace, Matrix.diag, K, of_apply]
    rw [Finset.sum_comm]
    have : ∀ s : Refl W, ∑ i, 2 * NCL.cr (β s).ofLp i * NCL.cr (β s).ofLp i = 2 := fun s => by
      have h := cr_one (hβ1 s)
      rw [dotProduct] at h
      simp only [mul_assoc, ← Finset.mul_sum, h, mul_one]
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have htr2 : K.trace = μ * n := by
    have : K = μ • 1 := mext' fun v => by rw [hall, smul_mulVec, one_mulVec]
    rw [this, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  have hcount : D.h * n = 2 * Fintype.card (Refl W) := by
    rw [card_refl D β hβ hρ hβ1]
    have h1 : Nd D + n = ∑ j, D.d j := by
      unfold Nd
      have h5 : ∑ i : Fin n, (D.d i - 1 + 1) = ∑ i, D.d i :=
        Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (by have := D.d_ge i; omega)
      rw [← h5, Finset.sum_add_distrib]; simp
    have h2 := D.d_sum
    rw [Fintype.card_fin, mul_add] at h2
    rw [mul_comm]; omega
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos D.one).ne'
  have hμh : μ = D.h := by
    refine mul_right_cancel₀ hn ?_
    rw [← htr2, htr1]; exact_mod_cast hcount.symm
  have h1 : a ⬝ᵥ (K *ᵥ b) = ∑ s, 2 * (NCL.cr (β s).ofLp ⬝ᵥ a) * (NCL.cr (β s).ofLp ⬝ᵥ b) := by
    rw [dotProduct]
    simp only [hK, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [dotProduct_comm _ a, show a ⬝ᵥ NCL.cr (β s).ofLp = ∑ i, a i * NCL.cr (β s).ofLp i from rfl, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [← h1, hall, hμh, dotProduct_smul, smul_eq_mul]
end
end Star
end FlatStructure
