/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FlatStructure.FrobeniusStructure

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Flat invariants exist

Notation. W is a finite irreducible reflection group on R^n, N the number of its reflections, h its Coxeter number, p_1, .., p_n basic invariants of the degrees d_1, .., d_n, p_n the one of degree h. J is the matrix of the gradients of the p_i, delta = det J, B the matrix of polynomials with J J^T = B(p), eta the derivative of B
along the last coordinate. For a reflection s let beta_s be a unit normal of its mirror and b_s(x) = beta_s . x. For x on no mirror, u * v = sum over s of 2 (beta_s . u)(beta_s . v)/b_s(x) beta_s. X = adj(J) e_n, and Xi = sum of X_s d/dx_s, so Xi(q(p)) = delta (dq/dy_n)(p). The weight of the coordinate y_i is d_i.

## Hand proof

flat_exists. The matrix C of the module StarProduct is eta (module MetricMatrix). For each k take the vector a^k of the module Weights: Gamma a^k = ((d_k - 1)/h) eta a^k, without y_n. The field g_k = J^T a^k(p) has d_u g_k = ((d_k - 1)/h) u * g_k (module DunklEquation; the associativity is in the module Associativity).
The matrix of the derivatives of g_k is symmetric, because * is symmetric. So the derivative of x . g_k in the direction j is (g_k)_j + ((d_k - 1)/h) (x * g_k)_j = d_k (g_k)_j, by the Casimir identity. So g_k is the gradient of t_k = T_k(p), T_k as in the module Coordinates.
The products g_a . g_b are Q_ab(p) with Q_ab = (a^a)^T B a^b, and dQ_ab/dy_n = (a^a)^T eta a^b is constant. T is an automorphism, dT_n/dy_n = 1 and dT_k/dy_n = 0 for k < n. So the g_a . g_b are polynomials in the t_k with constant derivative along t_n.
FlatSys.scale. All conditions stay true if t_k is multiplied by a constant that is not 0.
exists_dat_deg. The data NCL.Dat exist with the degrees of a given system of basic invariants.

## Fidelity statement

flat_exists: for each finite irreducible reflection group W with its data D there is a flat system p with the degrees of D, and p and the invariants of D are polynomials in each other. No published theorem is a hypothesis.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open MvPolynomial Matrix Module NCCount

namespace FlatStructure
namespace Star
open StrongParking.Frobenius

theorem exists_dat_deg {n : ℕ} (W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)) (c : W) [Fintype W] (hW : NCCount.IsFinIrrRefl W)
    (hc : NCCount.IsCoxeterElt W c) {p : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hp : NCL.BasicInv W p d) :
    ∃ D : NCL.Dat (Fin n) W, D.ρ = NCL.matH W ∧ D.d = d := by
  obtain ⟨⟨last, l1, l2⟩, hs, v, v1, v2, v3⟩ := NCL.coxeterThm n W c p d hW hc hp
  obtain ⟨p', one, q1, q2, q3, q4⟩ := NCL.exists_quad hc last.pos hp
  refine ⟨{ ρ := NCL.matH W, orth := fun w => ?_, inj := fun g g' h => ?_, p := p', d := d, one := one, last := last, h := orderOf c, hom := q1,
            inv := fun w x j => q2 w.1 w.2 x j, gen := fun f hf => q3 f fun g hg x => hf ⟨g, hg⟩ x, p_one := q4, d_ge := NCL.d_ge_two hc hp, d_last := l1, d_lt := l2,
            d_sum := by simpa using hs, c := c, v := v, cv := v1, v_reg := fun w hw => Subtype.ext (v2 w.1 w.2 hw), c_mult := v3, c_fix := NCL.cox_fixC hc, c_ord := rfl,
            stab := fun y g hg => ?_ }, rfl, rfl⟩
  · refine NCL.mext fun x => ?_
    refine dotProduct_eq _ _ fun y => ?_
    rw [← mulVec_mulVec, one_mulVec, mulVec_transpose, ← dotProduct_mulVec]
    change NCL.mat w.1 *ᵥ x.ofLp ⬝ᵥ NCL.mat w.1 *ᵥ y = _
    rw [show y = (WithLp.toLp 2 y).ofLp from rfl, NCL.mat_ofLp, NCL.mat_ofLp, ← NCL.inner_dot, ← NCL.inner_dot, LinearIsometryEquiv.inner_map_map]
  · refine Subtype.ext (LinearIsometryEquiv.ext fun x => WithLp.ofLp_injective 2 ?_)
    rw [← NCL.mat_ofLp, ← NCL.mat_ofLp]; exact congrArg (· *ᵥ x.ofLp) h
  · have h4 := NCL.steinbergW hW hc y g.1 g.2 hg
    have h5 : ∀ s, s ∈ Subgroup.closure {s | s ∈ W ∧ NCCount.IsRefl s ∧ NCL.cmat s *ᵥ y = y} → ∃ hs : s ∈ W, (⟨s, hs⟩ : W) ∈ Subgroup.closure {s : W | (NCL.matH W s).map (algebraMap ℝ ℂ) *ᵥ y = y ∧
        ∃ α : Fin n → ℝ, α ≠ 0 ∧ ∀ x, NCL.matH W s *ᵥ x = x - (2 * (α ⬝ᵥ x) / (α ⬝ᵥ α)) • α} := by
      intro s hs
      induction hs using Subgroup.closure_induction with
      | mem s hs => exact ⟨hs.1, Subgroup.subset_closure ⟨hs.2.2, NCL.isRefl_mat.mp hs.2.1⟩⟩
      | one => exact ⟨W.one_mem, Subgroup.one_mem _⟩
      | mul a b _ _ ha hb => obtain ⟨a1, a2⟩ := ha; obtain ⟨b1, b2⟩ := hb; exact ⟨W.mul_mem a1 b1, Subgroup.mul_mem _ a2 b2⟩
      | inv a _ ha => obtain ⟨a1, a2⟩ := ha; exact ⟨W.inv_mem a1, Subgroup.inv_mem _ a2⟩
    exact (h5 g.1 h4).2


theorem unit_normal {n : ℕ} {g : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n} (hg : IsRefl g) : ∃ b, IsReflIn b g ∧ ‖b‖ = 1 := by
  obtain ⟨a, ha, h⟩ := hg
  have h0 : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  refine ⟨‖a‖⁻¹ • a, ⟨smul_ne_zero (inv_ne_zero h0) ha, fun x => ?_⟩, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]⟩
  rw [h, inner_smul_left, inner_smul_left, inner_smul_right, smul_smul, real_inner_self_eq_norm_sq]
  congr 2
  simp only [conj_trivial]
  field_simp

section
variable {n : ℕ} {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} [Fintype W] [Fintype (Refl W)] (D : NCL.Dat (Fin n) W)
  (β : Refl W → NCL.EV n) (hβ : ∀ s, IsReflIn (β s) s.1) (hρ : D.ρ = NCL.matH W) (hβ1 : ∀ s, ‖β s‖ = 1)
include hβ hρ hβ1

/-- **Flat invariants exist** (Saito, Yano, Sekiguchi; Dubrovin) for each real irreducible reflection group -/
theorem flat_exists (hW : IsFinIrrRefl W) {c : W} (hc : IsCoxeterElt W c) :
    ∃ (p : Fin n → MvPolynomial (Fin n) ℂ) (B : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) (E : Matrix (Fin n) (Fin n) ℂ),
      FlatSys β D.last D.d D.h p B E ∧ (∀ i, ∃ r : MvPolynomial (Fin n) ℂ, D.p i = aeval p r) ∧ ∀ i, ∃ r : MvPolynomial (Fin n) ℂ, p i = aeval D.p r := by
  classical
  have hass := ass_el β hβ hβ1
  have hcas := casimir_el β hβ hβ1 D hρ hW hc
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ), ∀ i j, uu D i j = del D * aeval D.p (Γ i j) := by
    choose Γ hΓ using exists_Gm D β hβ hρ hβ1
    exact ⟨Γ, hΓ⟩
  obtain ⟨Cm, hC, hCx⟩ := exists_Cm D β hβ hρ hβ1 hcas
  have hh0 := h_ne D
  have hd0 : ∀ k, (D.d k : ℂ) ≠ 0 := fun k => Nat.cast_ne_zero.mpr (by have := D.d_ge k; omega)
  obtain ⟨g, hg, hdet⟩ := (Gm_WM D hΓ).det_C (fun j => div_ne_zero (by
    have h1 : ((D.d j : ℂ)) - 1 = ((D.d j - 1 : ℕ) : ℂ) := by rw [Nat.cast_sub (by have := D.d_ge j; omega), Nat.cast_one]
    rw [h1]; exact Nat.cast_ne_zero.mpr (by have := D.d_ge j; omega)) hh0)
  have hG : Γ * ((C g⁻¹ : MvPolynomial (Fin n) ℂ) • Γ.adjugate) = 1 := by
    rw [Matrix.mul_smul, mul_adjugate, hdet, smul_smul, ← C_mul, inv_mul_cancel₀ hg, C_1, one_smul]
  have hCe : ∀ i j, Cm i j = D.etap i j := Cm_eq D hΓ hG β hβ hρ hβ1 hCx
  choose α hfr hL hw h1 using fun k => exists_alpha0 D hΓ hC k
  have hL' : ∀ k i, Lam D Γ (α k) i = C (((D.d k : ℂ) - 1) / D.h) * ∑ j, D.etap i j * α k j := fun k i => by
    rw [hL k i]; congr 1; exact Finset.sum_congr rfl fun j _ => by rw [hCe]
  have hdu : ∀ x, Off β x → ∀ (k : Fin n) (u : Fin n → ℂ) (t : Fin n), ∑ s, u s * eval x (pderiv s (FF D (α k) t)) = (((D.d k : ℂ) - 1) / D.h) * st β x u (fun r => eval x (FF D (α k) r)) t :=
    fun x hx k u t => dunkl_all D β hΓ hβ hρ hβ1 hCx (hL k) hass hC (hw k) (by field_simp) hx u t
  have hpot : ∀ k j, pderiv j (∑ t, X t * FF D (α k) t) = C (D.d k : ℂ) * FF D (α k) j := fun k j => by
    refine eq_off β hβ fun x hx => ?_
    have e1 : ∀ t, eval x (pderiv j (X t * FF D (α k) t)) = x t * eval x (pderiv j (FF D (α k) t)) + if t = j then eval x (FF D (α k) j) else 0 := fun t => by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_X, map_add, map_mul, map_mul, eval_X]
      by_cases h : t = j
      · subst h; rw [if_pos rfl, Pi.single_eq_same, map_one, mul_one]
      · rw [if_neg h, Pi.single_eq_of_ne h, map_zero, mul_zero]
    have e2 : ∀ t, eval x (pderiv j (FF D (α k) t)) = (((D.d k : ℂ) - 1) / D.h) * st β x (Pi.single j 1) (fun r => eval x (FF D (α k) r)) t := fun t => by
      rw [← hdu x hx k (Pi.single j 1) t]; simp [Pi.single_apply]
    rw [map_sum, map_sum, map_mul, eval_C]
    simp only [e1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have e3 : ∑ t, x t * eval x (pderiv j (FF D (α k) t)) = (((D.d k : ℂ) - 1) / D.h) * (x ⬝ᵥ st β x (Pi.single j 1) (fun r => eval x (FF D (α k) r))) := by
      rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by rw [e2]; ring
    have e4 : x ⬝ᵥ st β x (Pi.single j 1) (fun r => eval x (FF D (α k) r)) = D.h * eval x (FF D (α k) j) := by
      rw [dot_st, tri_comm23, tri_comm12, show D.h * eval x (FF D (α k) j) = (D.h : ℂ) * (Pi.single j (1 : ℂ) ⬝ᵥ fun r => eval x (FF D (α k) r)) by rw [single_dotProduct, one_mul], ← hcas, tri_comm23]
      unfold tri
      refine Finset.sum_congr rfl fun s _ => ?_
      have := hx s
      field_simp
    rw [e3, e4]; field_simp; ring
  have hgr : ∀ k j, pderiv j (aeval D.p (Tk D α k)) = FF D (α k) j := fun k j => by
    rw [Tk_p, pderiv_C_mul, hpot, ← mul_assoc, ← C_mul, inv_mul_cancel₀ (hd0 k), C_1, one_mul]
  have hB : ∀ i j, aeval D.p (D.Bp i j) = ∑ s, pderiv s (D.p i) * pderiv s (D.p j) := fun i j => (D.exists_Bp.choose_spec i j).symm
  have hBn : ∀ i j, pderiv D.last (D.Bp i j) = D.etap i j := fun i j => NCL.pext fun z => by rw [eval_etap]; exact D.grad_last z i j
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin n → Fin n → MvPolynomial (Fin n) ℂ, ∀ a b, Q a b = ∑ i, α a i * ∑ j, D.Bp i j * α b j := ⟨_, fun _ _ => rfl⟩
  have hQF : ∀ a b, aeval D.p (Q a b) = ∑ s, FF D (α a) s * FF D (α b) s := fun a b => by
    calc aeval D.p (Q a b) = ∑ i, ∑ j, ∑ s, (aeval D.p (α a i) * pderiv s (D.p i)) * (aeval D.p (α b j) * pderiv s (D.p j)) := by
          rw [hQ, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, hB, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by ring
      _ = ∑ i, ∑ s, ∑ j, (aeval D.p (α a i) * pderiv s (D.p i)) * (aeval D.p (α b j) * pderiv s (D.p j)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [FF, FF, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  have hQn : ∀ a b, pderiv D.last (Q a b) = C (D.eta 0 a b) := fun a b => by
    rw [← E_const D hw h1 hfr hΓ hL' a b, hQ, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz, hfr, smul_zero, add_zero, smul_eq_mul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.leibniz, hfr, smul_zero, zero_add, smul_eq_mul, hBn, mul_comm]
  have hTk0 : ∀ t, t ≠ D.last → pderiv D.last (Tk D α t) = 0 := fun t ht => by
    have h0 : α t D.last = 0 := (hw t D.last).zero fun k hk => by
      have h3 := D.d_lt t ht
      rw [D.d_last] at hk
      have h4 : ((k + D.h : ℕ) : ℂ) = ((D.d t : ℕ) : ℂ) := by push_cast; linear_combination hk
      have h5 : k + D.h = D.d t := by exact_mod_cast h4
      omega
    rw [Tk, pderiv_C_mul, map_sum, Finset.sum_eq_zero, mul_zero]
    intro j _
    rw [Derivation.leibniz, pderiv_C_mul, hfr, mul_zero, smul_zero, add_zero, smul_eq_mul]
    by_cases hj : j = D.last
    · rw [hj, h0]; ring
    · rw [pderiv_X_of_ne hj, mul_zero]
  choose B hBQ using fun a b => Tk_surj D hw h1 (Q a b)
  have hcomp : ∀ q, aeval (fun k => aeval D.p (Tk D α k)) q = aeval D.p (aeval (Tk D α) q) := fun q => by rw [← AlgHom.comp_apply, comp_aeval]
  choose r hr using fun i => Tk_surj D hw h1 (X i)
  have hDp : ∀ i, D.p i = aeval (fun k => aeval D.p (Tk D α k)) (r i) := fun i => by rw [hcomp, hr, aeval_X]
  refine ⟨fun k => aeval D.p (Tk D α k), Matrix.of B, D.eta 0, ⟨?_, D.d_ge, fun b => ?_, fun i j => ?_, fun i j => ?_, D.det_eta_ne.1, fun i j hij => ?_, fun x hx b u t => ?_, fun x hx h0 => ?_, fun q hq => ?_, hass, hcas⟩, fun i => ⟨r i, hDp i⟩, fun i => ⟨_, rfl⟩⟩
  · exact Nat.cast_ne_zero.mp hh0
  · have h2 : HX (aeval D.p (Tk D α b)) (D.d b : ℂ) := HX.of_WH D (Tk_wh D hw b)
    rw [← eux_apply]; exact h2
  · simp only [of_apply, hgr]
    rw [hcomp, hBQ, hQF]
  · refine Tk_inj D hw h1 ?_
    have h2 := congrArg (pderiv D.last) (hBQ i j)
    rw [hQn, NCBez.pderiv_aeval, Finset.sum_eq_single D.last (fun t _ ht => by rw [hTk0 t ht, mul_zero]) (by simp), Tk_last D h1 hfr, mul_one] at h2
    rw [of_apply, h2]; simp
  · by_contra h2
    refine hij ?_
    rw [← eval_etap]
    refine ((etap_WM D).wt i j).eval_zero fun h3 => h2 ?_
    have h4 : (((D.d i + D.d j : ℕ)) : ℂ) = ((D.h + 2 : ℕ) : ℂ) := by push_cast; linear_combination h3
    exact_mod_cast h4
  · simp only [hgr]; exact hdu x hx b u t
  · refine J_ne D β hβ hρ hβ1 hx ?_
    have h2 : D.J x = (Matrix.of fun i t => eval x (aeval (fun k => aeval D.p (Tk D α k)) (pderiv t (r i)))) * (Matrix.of fun i s => eval x (pderiv s (aeval D.p (Tk D α i)))) := Matrix.ext fun i s => by
      rw [Matrix.mul_apply]
      change eval x (pderiv s (D.p i)) = _
      conv_lhs => rw [hDp i]
      rw [NCBez.pderiv_aeval, map_sum]
      exact Finset.sum_congr rfl fun t _ => by rw [map_mul]; rfl
    rw [h2, det_mul, h0, mul_zero]
  · refine Tk_inj D hw h1 (D.aeval_inj ?_)
    rw [map_zero, map_zero, ← hcomp]
    exact zero_off β hβ fun x hx => by rw [NCL.eval_aeval]; exact hq x hx
end

section
variable {n : ℕ} {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} [Fintype W] [Fintype (Refl W)] {β : Refl W → NCL.EV n} {last : Fin n} {d : Fin n → ℕ} {h : ℕ}
  {p : Fin n → MvPolynomial (Fin n) ℂ} {B : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} {E : Matrix (Fin n) (Fin n) ℂ}

/-- a flat system stays flat if each invariant is multiplied by a constant -/
theorem FlatSys.scale (S : FlatSys β last d h p B E) (μ : Fin n → ℂ) (hμ : ∀ i, μ i ≠ 0) :
    ∃ B' E', FlatSys β last d h (fun i => C (μ i) * p i) B' E' := by
  classical
  let g : Fin n → MvPolynomial (Fin n) ℂ := fun k => C (μ k)⁻¹ * X k
  have hg : ∀ q, aeval (fun i => C (μ i) * p i) (aeval g q) = aeval p q := fun q => by
    rw [← AlgHom.comp_apply, comp_aeval]
    congr 2
    funext k
    simp only [g, map_mul, aeval_X, algHom_C, algebraMap_eq]
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ (hμ k), C_1, one_mul]
  refine ⟨Matrix.of fun i j => C (μ i * μ j) * aeval g (B i j), diagonal μ * ((μ last)⁻¹ • E) * diagonal μ, S.h0, S.two, fun b => ?_, fun i j => ?_, fun i j => ?_, ?_, fun i j hij => ?_, fun x hx b u t => ?_, fun x hx h0 => ?_, fun q hq => ?_, S.ass, S.cas⟩
  · have := S.hom b
    calc ∑ s, X s * pderiv s (C (μ b) * p b) = C (μ b) * ∑ s, X s * pderiv s (p b) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by rw [pderiv_C_mul]; ring
      _ = _ := by rw [this]; ring
  · rw [of_apply, map_mul, hg, S.gram, algHom_C, algebraMap_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [pderiv_C_mul, pderiv_C_mul, C_mul]; ring
  · rw [of_apply, pderiv_C_mul, NCBez.pderiv_aeval, Finset.sum_eq_single last (fun t _ ht => by simp only [g]; rw [pderiv_C_mul, pderiv_X_of_ne ht, mul_zero, mul_zero]) (by simp), S.der, algHom_C, algebraMap_eq]
    simp only [g]
    rw [pderiv_C_mul, pderiv_X_self, mul_one, ← C_mul, ← C_mul, mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    congr 1; ring
  · rw [det_mul, det_mul, det_diagonal, det_smul]
    have h1 : ∏ i, μ i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hμ i
    exact mul_ne_zero (mul_ne_zero h1 (mul_ne_zero (pow_ne_zero _ (inv_ne_zero (hμ last))) S.det)) h1
  · refine S.wt i j fun h1 => hij ?_
    rw [mul_diagonal, diagonal_mul, Matrix.smul_apply, h1, smul_zero, mul_zero, zero_mul]
  · have h1 : (fun r => eval x (pderiv r (C (μ b) * p b))) = μ b • fun r => eval x (pderiv r (p b)) := funext fun r => by rw [pderiv_C_mul, map_mul, eval_C]; rfl
    rw [h1, st_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm, ← S.dunkl x hx b u t, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [pderiv_C_mul, pderiv_C_mul, map_mul, eval_C]; ring
  · refine S.jac x hx ?_
    have h1 : (Matrix.of fun i s => eval x (pderiv s (C (μ i) * p i))) = diagonal μ * Matrix.of fun i s => eval x (pderiv s (p i)) := Matrix.ext fun i s => by
      rw [diagonal_mul, of_apply, of_apply, pderiv_C_mul, map_mul, eval_C]
    rw [h1, det_mul, det_diagonal] at h0
    exact (mul_eq_zero.mp h0).resolve_left (Finset.prod_ne_zero_iff.mpr fun i _ => hμ i)
  · have h1 : aeval (fun k => C (μ k) * X k : Fin n → MvPolynomial (Fin n) ℂ) q = 0 := S.dense _ fun x hx => by
      rw [NCL.eval_aeval, ← hq x hx]; simp
    have h2 : aeval g (aeval (fun k => C (μ k) * X k : Fin n → MvPolynomial (Fin n) ℂ) q) = q := by
      rw [← AlgHom.comp_apply, comp_aeval]
      conv_rhs => rw [← aeval_X_left_apply q]
      congr 2
      funext k
      simp only [g, map_mul, aeval_X, algHom_C, algebraMap_eq]
      rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ (hμ k), C_1, one_mul]
    rw [← h2, h1, map_zero]
end
end Star
end FlatStructure
