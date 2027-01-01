/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.RankThree.NoRadial

/-! # The system criterion -/

@[expose] public section

namespace StrongParking.RankThree

open MvPolynomial Matrix Module NCL NCL.CRG

/-- parallel vectors -/
theorem par {x y : V3} (hx : x ≠ 0) (h : ∀ a b, x a * y b = x b * y a) : ∃ s : ℂ, y = s • x := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hx
  have ha' : x a ≠ 0 := ha
  exact ⟨y a / x a, funext fun b => by rw [Pi.smul_apply, smul_eq_mul]; field_simp; linear_combination h a b⟩

/-- a radial field can be divided by a polynomial that is not zero on the plane -/
theorem rad_div {H : Submodule ℂ V3} (hH : finrank ℂ H = 2) {Q : S3} {x0 : V3} (hx0 : x0 ∈ H) (hQ : eval x0 Q ≠ 0) {G : Fin 3 → S3}
    (h : ∀ x ∈ H, ∃ s : ℂ, eval x Q • (fun k => eval x (G k)) = s • x) : ∀ x ∈ H, x ≠ 0 → ∃ s : ℂ, (fun k => eval x (G k)) = s • x := by
  obtain ⟨ν, hν0, hν⟩ := plane_form hH
  intro x hx hx1
  refine par hx1 fun a b => ?_
  have h1 : lin ν ∣ Q * (X a * G b - X b * G a) := (lin_dvd hν0).mpr fun z hz => by
    obtain ⟨s, hs⟩ := h z ((hν z).mpr hz)
    have e1 := congrFun hs a
    have e2 := congrFun hs b
    simp only [Pi.smul_apply, smul_eq_mul] at e1 e2
    rw [map_mul, map_sub, map_mul, map_mul, eval_X, eval_X]; linear_combination z a * e2 - z b * e1
  have h2 := ((lin_prime hν0).dvd_or_dvd h1).resolve_left fun h2 => hQ ((lin_dvd hν0).mp h2 x0 ((hν x0).mp hx0))
  have h3 := (lin_dvd hν0).mp h2 x ((hν x).mp hx)
  rw [map_sub, map_mul, map_mul, eval_X, eval_X] at h3
  exact sub_eq_zero.mp h3

/-- the radial directions of a field that is not radial on a plane are finite in number -/
theorem rep2 {H : Submodule ℂ V3} (hH : finrank ℂ H = 2) {R : Fin 3 → S3} {N : ℕ} (hR : ∀ k, (R k).IsHomogeneous N)
    (h : ¬ ∀ x ∈ H, ∃ s : ℂ, (fun k => eval x (R k)) = s • x) :
    ∃ S : Set V3, S.Finite ∧ ∀ x ∈ H, x ≠ 0 → (∃ s : ℂ, (fun k => eval x (R k)) = s • x) → ∃ y ∈ S, ∃ c : ℂ, c ≠ 0 ∧ x = c • y := by
  have h0 : ∃ x0 ∈ H, ∃ a b, eval x0 (X a * R b - X b * R a) ≠ 0 := by
    by_contra hc; push Not at hc
    refine h fun x hx => ?_
    by_cases hx0 : x = 0
    · obtain ⟨z, hz, hz0⟩ : ∃ z ∈ H, z ≠ 0 := by
        obtain ⟨p, hp, u, hu, hpu⟩ := plane_basis hH; exact ⟨p, hp, (li_ne hpu).1⟩
      have h1 : ∀ z ∈ H, z ≠ 0 → ∃ s : ℂ, (fun k => eval z (R k)) = s • z := fun z hz hz0 => par hz0 fun a b => by
        have := hc z hz a b; rw [map_sub, map_mul, map_mul, eval_X, eval_X] at this; exact sub_eq_zero.mp this
      refine ⟨0, ?_⟩
      rw [zero_smul]; funext k
      have hcont : Continuous fun t : ℂ => z k * eval (t • z) (R k) := by
        refine continuous_const.mul ((MvPolynomial.continuous_eval _).comp ?_); fun_prop
      by_cases hN : N = 0
      · obtain ⟨s, hs⟩ := h1 z hz hz0
        obtain ⟨p, hp, u, hu, hpu⟩ := plane_basis hH
        have hconst : ∀ y, eval y (R k) = eval 0 (R k) := fun y => by
          have := hsc (hR k) 0 y; rw [hN, pow_zero, one_mul, zero_smul] at this; exact this.symm
        have hconst' : ∀ y m, eval y (R m) = eval 0 (R m) := fun y m => by
          have := hsc (hR m) 0 y; rw [hN, pow_zero, one_mul, zero_smul] at this; exact this.symm
        obtain ⟨s1, hs1⟩ := h1 p hp (li_ne hpu).1
        obtain ⟨s2, hs2⟩ := h1 u hu (li_ne hpu).2.1
        have e : s1 • p + (-s2) • u = 0 := by
          rw [neg_smul, ← hs1, ← hs2]; funext m; simp [hconst' p m, hconst' u m]
        have e1 := (LinearIndependent.pair_iff.mp hpu _ _ e).1
        have := congrFun hs1 k
        rw [e1, zero_smul] at this
        rw [hx0, ← hconst p]; exact this
      · rw [hx0]
        have := hsc (hR k) 0 (0 : V3)
        rw [smul_zero, zero_pow hN, zero_mul] at this; exact this
    · exact par hx0 fun a b => by
        have := hc x hx a b; rw [map_sub, map_mul, map_mul, eval_X, eval_X] at this; exact sub_eq_zero.mp this
  obtain ⟨x0, hx0, a, b, hQ⟩ := h0
  set Q : S3 := X a * R b - X b * R a with hQd
  have hQh : Q.IsHomogeneous (1 + N) := ((isHomogeneous_X _ _).mul (hR b)).sub ((isHomogeneous_X _ _).mul (hR a))
  have hrad : ∀ x, (∃ s : ℂ, (fun k => eval x (R k)) = s • x) → eval x Q = 0 := by
    rintro x ⟨s, hs⟩
    have e1 := congrFun hs a; have e2 := congrFun hs b
    simp only [Pi.smul_apply, smul_eq_mul] at e1 e2
    rw [hQd, map_sub, map_mul, map_mul, eval_X, eval_X, e1, e2]; ring
  have hx00 : x0 ≠ 0 := fun h1 => hQ (by rw [h1, hQd]; simp)
  obtain ⟨e, he, hli⟩ : ∃ e ∈ H, LinearIndependent ℂ ![x0, e] := by
    by_contra hc; push Not at hc
    have h1 : H ≤ Submodule.span ℂ {x0} := fun e he => by
      have := hc e he
      rw [LinearIndependent.pair_iff' hx00] at this; push Not at this
      obtain ⟨c, hc⟩ := this; exact Submodule.mem_span_singleton.mpr ⟨c, hc⟩
    have h2 := Submodule.finrank_mono h1
    rw [finrank_span_singleton hx00, hH] at h2; omega
  have hL : line e x0 Q ≠ 0 := fun h1 => by
    have h2 := (line_coeff hQh e x0).2; rw [h1, Polynomial.coeff_zero] at h2; exact hQ h2.symm
  refine ⟨(fun t : ℂ => e + t • x0) '' {t | (line e x0 Q).IsRoot t}, (Polynomial.finite_setOfPred_isRoot hL).image _, fun x hx hxn hs => ?_⟩
  obtain ⟨α, β, rfl⟩ := mem_plane hH hx0 he hli hx
  have h3 := hrad _ hs
  have hβ : β ≠ 0 := fun hβ => by
    rw [hβ, zero_smul, add_zero, hsc hQh] at h3
    have hα : α ≠ 0 := fun hα => hxn (by rw [hα, hβ]; simp)
    exact mul_ne_zero (pow_ne_zero _ hα) hQ h3
  have h4 : α • x0 + β • e = β • (e + (α / β) • x0) := by rw [smul_add, smul_smul, mul_div_cancel₀ _ hβ, add_comm]
  refine ⟨_, ⟨α / β, ?_, rfl⟩, β, hβ, h4⟩
  rw [h4, hsc hQh] at h3
  change Polynomial.eval _ _ = 0
  rw [eval_line]; exact (mul_eq_zero.mp h3).resolve_left (pow_ne_zero _ hβ)

variable {W : Type} [Group W] [Fintype W] (D : CDat (Fin 3) W)

/-- the trace of `U` -/
noncomputable def psi : S3 := ∑ k, D.Up k k

theorem eval_psi (z : V3) : eval z (psi D) = (D.U z).trace := by
  rw [psi, map_sum, Matrix.trace]; exact Finset.sum_congr rfl fun k _ => D.eval_Up z k k

/-- the derivative of the trace along the columns of `eta` -/
noncomputable def Kp (k : Fin 3) : S3 := ∑ l, pderiv l (psi D) * D.etap l k

theorem eval_Kp (z a : V3) : ∑ k, eval z (Kp D k) * a k = (D.Ud z (D.eta z *ᵥ a)).trace := by
  have h1 : ∀ l k, eval z (D.etap l k) = D.eta z l k := fun l k => congrFun (congrFun (D.ev_etap z) l) k
  have h2 : ∀ ξ : V3, (D.Ud z ξ).trace = ∑ l, eval z (pderiv l (psi D)) * ξ l := fun ξ => by
    simp only [Matrix.trace, Matrix.diag_apply, CDat.Ud, of_apply, psi, map_sum, Finset.sum_mul, NCL.Dat.grad, dotProduct]
    exact Finset.sum_comm
  rw [h2]
  simp only [Kp, map_sum, map_mul, h1, mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring

theorem psi_sc (z : V3) : eval (D.sc 2 z) (psi D) = 2 ^ D.h * eval z (psi D) := by
  rw [eval_psi, eval_psi, Matrix.trace, Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 := congrFun (congrFun (D.U_sc z (two_ne_zero (α := ℂ))) k) k
  rw [diagonal_mul, Matrix.smul_apply, mul_diagonal, smul_eq_mul] at h1
  have h2 : (2 : ℂ) ^ (D.h - D.d k) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [Matrix.diag_apply, Matrix.diag_apply]
  exact mul_left_cancel₀ h2 (by rw [h1]; ring)

theorem Kp_sc (z : V3) (k : Fin 3) : eval (D.sc 2 z) (Kp D k) * 2 ^ D.d k = 2 ^ D.h * eval z (Kp D k) := by
  have h1 : ∀ z l k, eval z (D.etap l k) = D.eta z l k := fun z l k => congrFun (congrFun (D.ev_etap z) l) k
  have hsub : NCL.sub (diagonal fun k => (2 : ℂ) ^ D.d k) (psi D) = C (2 ^ D.h) * psi D := MvPolynomial.funext fun x => by
    rw [NCL.eval_sub, map_mul, eval_C, ← psi_sc]; congr 2
    funext k; rw [mulVec_diagonal]; rfl
  simp only [Kp, map_sum, map_mul, h1, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h2 := congrFun (NCL.Dat.grad_sub (diagonal fun k => (2 : ℂ) ^ D.d k) (psi D) z) l
  have h4 : (diagonal fun k => (2 : ℂ) ^ D.d k) *ᵥ z = D.sc 2 z := by funext k; rw [mulVec_diagonal]; rfl
  rw [hsub, diagonal_transpose, mulVec_diagonal, h4] at h2
  simp only [NCL.Dat.grad, pderiv_C_mul, map_mul, eval_C] at h2
  have h3 := eta_entry D 2 z l k
  have h5 := D.d_le k
  have h6 : (2 : ℂ) ^ (D.h - D.d k) * 2 ^ D.d k = 2 ^ D.h := by rw [← pow_add]; congr 1; omega
  have h7 : (2 : ℂ) ^ D.d l * 2 ^ D.h ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ two_ne_zero)
  refine mul_left_cancel₀ h7 ?_
  linear_combination (-(2 : ℂ) ^ D.h * D.eta (D.sc 2 z) l k * 2 ^ D.d k) * h2 + (2 ^ D.h * eval z (pderiv l (psi D)) * 2 ^ D.d k) * h3 + (2 ^ D.h * eval z (pderiv l (psi D)) * 2 ^ D.d l * D.eta z l k) * h6

end StrongParking.RankThree
