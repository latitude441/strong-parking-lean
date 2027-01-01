/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.RankThree.Plane

/-! # No diagonal pair with two coefficients `≠ 0` is radial on a mirror, if the least degree does not divide the middle one -/

@[expose] public section

namespace StrongParking.RankThree

open MvPolynomial Matrix Module NCL NCL.CRG

variable {W : Type} [Group W] [Fintype W] (D : CDat (Fin 3) W)

section eta

variable {i j : Fin 3}

theorem eta_entry (t : ℂ) (z : V3) (k l : Fin 3) : t ^ D.h * D.eta (D.sc t z) k l = t ^ D.d k * D.eta z k l * t ^ (D.h - D.d l) := by
  have := congrFun (congrFun (D.eta_sc t z) k) l
  rwa [Matrix.smul_apply, mul_diagonal, diagonal_mul, smul_eq_mul] at this

theorem cont_eta (z : V3) (k l : Fin 3) : Continuous fun t : ℂ => D.eta (D.sc t z) k l := by
  have h1 : Continuous fun t : ℂ => D.sc t z := continuous_pi fun m => by unfold CDat.sc; fun_prop
  exact (D.continuous_eta.comp h1).matrix_elem k l

theorem sc_zero (z : V3) : D.sc 0 z = 0 := by
  funext k; have := D.d_ge k; simp [CDat.sc, show D.d k ≠ 0 by omega]

theorem eta_diag (z : V3) (k : Fin 3) : D.eta z k k = D.eta 0 k k := by
  have := lim0 (cont_eta D z k k) (c := D.eta z k k) fun t ht => by
    have h1 := eta_entry D t z k k
    have h2 := D.d_le k
    have h3 : t ^ D.h = t ^ D.d k * t ^ (D.h - D.d k) := by rw [← pow_add]; congr 1; omega
    rw [h3] at h1
    have h4 : t ^ D.d k * t ^ (D.h - D.d k) ≠ 0 := mul_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ ht)
    exact mul_left_cancel₀ h4 (by rw [h1]; ring)
  rw [sc_zero] at this; exact this.symm

theorem eta_up (hab : D.d i < D.d j) (z : V3) : D.eta z i j = 0 := by
  have h0 : Continuous fun t : ℂ => t ^ (D.d j - D.d i) * D.eta (D.sc t z) i j := (continuous_pow _).mul (cont_eta D z i j)
  have := lim0 h0 (c := D.eta z i j) fun t ht => by
    have h1 := eta_entry D t z i j
    have h2 := D.d_le j
    have h3 : t ^ D.h = t ^ D.d i * t ^ (D.h - D.d j) * t ^ (D.d j - D.d i) := by rw [← pow_add, ← pow_add]; congr 1; omega
    rw [h3] at h1
    have h4 : t ^ D.d i * t ^ (D.h - D.d j) ≠ 0 := mul_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ ht)
    exact mul_left_cancel₀ h4 (by rw [← mul_assoc, h1]; ring)
  rw [zero_pow (by omega), zero_mul] at this; exact this.symm

theorem eta_low (hij : i ≠ j) (hi : i ≠ D.last) (hj : j ≠ D.last) (hab : D.d i < D.d j) (hnd : ¬ D.d i ∣ D.d j) (z : V3) : D.eta z j i = 0 := by
  have hev : ∀ z, eval z (D.etap j i) = D.eta z j i := fun z => congrFun (congrFun (D.ev_etap z) j) i
  have h1 : ∀ m ∈ (D.etap j i).support, ∑ k, D.d k * m k = D.d j - D.d i := wt_supp D fun z => by
    rw [hev, hev]
    have h1 := eta_entry D 2 z j i
    have h2 := D.d_le i
    have h3 : (2 : ℂ) ^ D.d j * 2 ^ (D.h - D.d i) = 2 ^ D.h * 2 ^ (D.d j - D.d i) := by rw [← pow_add, ← pow_add]; congr 1; have := D.d_le j; omega
    have h4 : (2 : ℂ) ^ D.h ≠ 0 := pow_ne_zero _ two_ne_zero
    refine mul_left_cancel₀ h4 ?_
    rw [h1, ← mul_assoc, ← h3]; ring
  have h2 : D.etap j i = 0 := by
    by_contra h
    obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr fun h' => h (support_eq_empty.mp h')
    have h3 := h1 m hm
    rw [sum3 hij hi hj, D.d_last] at h3
    have h4 := D.d_lt j hj
    have h9 := D.d_ge i
    have h5 : m j = 0 := by
      by_contra h0; have := Nat.le_mul_of_pos_right (D.d j) (Nat.pos_of_ne_zero h0); omega
    have h6 : m D.last = 0 := by
      by_contra h0; have := Nat.le_mul_of_pos_right D.h (Nat.pos_of_ne_zero h0); omega
    rw [h5, h6, mul_zero, mul_zero, add_zero, add_zero] at h3
    exact hnd ⟨m i + 1, by rw [mul_add, mul_one, h3]; omega⟩
  rw [← hev, h2, map_zero]

theorem eta_i_ne (hij : i ≠ j) (hi : i ≠ D.last) (hj : j ≠ D.last) (hji : D.eta 0 j i = 0) : D.eta 0 i i ≠ 0 := by
  intro h0
  have hh : (D.h : ℂ) ≠ 0 := by exact_mod_cast D.h_pos.ne'
  have h1 := D.eta_inj 0 (a := Pi.single i 1 - (D.eta 0 D.last i / D.h) • D.e) (by
    rw [mulVec_sub, mulVec_smul, D.eta_e, mulVec_single_one, smul_smul, div_mul_cancel₀ _ hh]
    funext k
    rcases (by omega : k = i ∨ k = j ∨ k = D.last) with rfl | rfl | rfl
    · simp [CDat.e, hi, Matrix.col_apply, h0]
    · simp [CDat.e, hj, Matrix.col_apply, hji]
    · simp [CDat.e, Matrix.col_apply])
  have := congrFun h1 i; simp [CDat.e, hi] at this

end eta

/-- the entry of `B` at the point whose last coordinate is replaced by `0`, as an invariant -/
noncomputable def mm (k l : Fin 3) : S3 := aeval (fun m => if m = D.last then 0 else D.p m) (D.Bp k l)

theorem B_split (x : V3) (k l : Fin 3) : D.B (D.P x) k l = eval x (mm D k l) + eval x (D.p D.last) * D.eta 0 k l ∨ D.eta (D.P x) k l ≠ D.eta 0 k l := by
  by_cases h : D.eta (D.P x) k l = D.eta 0 k l
  · left
    have h1 := D.B_line (D.P x - eval x (D.p D.last) • D.e) (eval x (D.p D.last))
    rw [sub_add_cancel, ] at h1
    have h2 := congrFun (congrFun h1 k) l
    rw [h2, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h3 : D.eta (D.P x - eval x (D.p D.last) • D.e) = D.eta (D.P x) := by rw [sub_eq_add_neg, ← neg_smul, D.eta_line]
    rw [h3, h, mm, eval_aeval]
    congr 1
    change eval _ (D.Bp k l) = _
    congr 1
    congr 1
    funext m
    by_cases hm : m = D.last
    · subst hm; simp [CDat.P, CDat.e]
    · simp [CDat.P, CDat.e, hm]
  · exact Or.inr h

theorem B_zero (k l : Fin 3) : D.B 0 k l = 0 := by
  have h := D.B_sc 0 0 k l
  have h1 : D.sc 0 (0 : V3) = 0 := sc_zero D 0
  have := D.d_le l; have := D.d_ge k
  rw [h1, zero_pow (by omega), zero_mul] at h; exact h

theorem mm_ideal {i j : Fin 3} (hij : i ≠ j) (hi : i ≠ D.last) (hj : j ≠ D.last) (k l : Fin 3) : mm D k l ∈ Ideal.span {D.p i, D.p j} := by
  have h := mem_gen (Ideal.span {D.p i, D.p j}) (fun m => if m = D.last then 0 else D.p m) (fun _ => 0) (fun m => by
    rw [sub_zero]
    rcases (by omega : m = i ∨ m = j ∨ m = D.last) with rfl | rfl | rfl
    · rw [ite_eq_right hi]; exact Ideal.subset_span (by simp)
    · rw [ite_eq_right hj]; exact Ideal.subset_span (by simp)
    · rw [ite_eq_left rfl]; exact Ideal.zero_mem _) (D.Bp k l)
  have h2 : aeval (fun _ => (0 : S3)) (D.Bp k l) = 0 := MvPolynomial.funext fun x => by
    rw [eval_aeval, map_zero]
    have := B_zero D k l
    change eval 0 (D.Bp k l) = 0 at this
    convert this using 2
  rwa [h2, sub_zero] at h

/-- the off-diagonal entry `(k, l)` is divisible by the invariant `k`, if it vanishes at one point of the axis of `l` -/
theorem mm_dvd {k l : Fin 3} (hkl : k ≠ l) (hk : k ≠ D.last) (hl : l ≠ D.last) {c : ℂ} (hc : c ≠ 0) (h : D.B (Pi.single l c) k l = 0) : D.p k ∣ mm D k l := by
  have h1 : ∀ c' : ℂ, D.B (Pi.single l c') k l = 0 := by
    intro c'
    by_cases h0 : c' = 0
    · rw [h0, Pi.single_zero]; exact B_zero D k l
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (c' / c) (n := D.d l) (by have := D.d_ge l; omega)
    have h2 := D.B_sc t (Pi.single l c) k l
    have h3 : D.sc t (Pi.single l c) = Pi.single l c' := by
      funext m; by_cases hm : m = l
      · subst hm; simp [CDat.sc, ht]; field_simp
      · simp [CDat.sc, hm]
    rw [h3, h, mul_zero] at h2; exact h2
  have h2 := mem_gen (Ideal.span {D.p k}) (fun m => if m = D.last then 0 else D.p m) (fun m => if m = l then D.p l else 0) (fun m => by
    rcases (by omega : m = k ∨ m = l ∨ m = D.last) with rfl | rfl | rfl
    · rw [ite_eq_right hk, ite_eq_right hkl, sub_zero]; exact Ideal.subset_span (by simp)
    · rw [ite_eq_right hl, ite_eq_left rfl, sub_self]; exact Ideal.zero_mem _
    · rw [ite_eq_left rfl, ite_eq_right hl.symm, sub_self]; exact Ideal.zero_mem _) (D.Bp k l)
  have h3 : aeval (fun m => if m = l then D.p l else 0) (D.Bp k l) = 0 := MvPolynomial.funext fun x => by
    rw [eval_aeval, map_zero]
    have := h1 (eval x (D.p l))
    change eval _ (D.Bp k l) = 0 at this
    convert this using 2
    congr 1; funext m; by_cases hm : m = l
    · subst hm; simp
    · simp [hm]
  rw [h3, sub_zero] at h2
  exact Ideal.mem_span_singleton.mp h2

/-- average of a field over the group -/
noncomputable def avg (G : Fin 3 → S3) : Fin 3 → S3 := fun s => ∑ w : W, ∑ t, C (D.R w⁻¹ s t) * sub (D.R w) (G t)

theorem eval_avg (G : Fin 3 → S3) (x : V3) : (fun s => eval x (avg D G s)) = ∑ w : W, D.act w⁻¹ fun t => eval (D.act w x) (G t) := by
  funext s
  simp only [avg, map_sum, map_mul, eval_C, NCL.eval_sub, Finset.sum_apply, D.act_apply, mulVec, dotProduct]

theorem avg_gen (G : Fin 3 → S3) : ∃ a : Fin 3 → S3, ∀ x, (fun s => eval x (avg D G s)) = D.Tm x *ᵥ fun k => eval (D.P x) (a k) := by
  obtain ⟨a, ha⟩ := D.qgen (avg D G) fun u x => by
    change (fun s => eval (D.act u x) (avg D G s)) = D.act u (fun s => eval x (avg D G s))
    rw [eval_avg, eval_avg, map_sum]
    refine Fintype.sum_equiv (Equiv.mulRight u) _ _ fun w => ?_
    rw [Equiv.coe_mulRight, D.act_mul, _root_.mul_inv_rev, D.act_mul, D.act_act_inv]
  refine ⟨a, fun x => funext fun s => ?_⟩
  rw [ha, map_sum, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun k _ => by rw [map_mul, eval_aeval, mul_comm]; rfl

/-- the vector of the pair `(u f, v g)` -/
noncomputable def pv (i j : Fin 3) (u v : ℂ) (x : V3) : V3 := (u * eval x (D.p i)) • Pi.single i 1 + (v * eval x (D.p j)) • Pi.single j 1

theorem pv_act (i j : Fin 3) (u v : ℂ) (w : W) (x : V3) : pv D i j u v (D.act w x) = pv D i j u v x := by
  have h := D.P_act w x
  have h1 : ∀ k, eval (D.act w x) (D.p k) = eval x (D.p k) := fun k => congrFun h k
  rw [pv, pv, h1, h1]

theorem row {i j : Fin 3} {u v : ℂ} {x : V3} {s : ℂ} (h : D.Tm x *ᵥ pv D i j u v x = s • x) (k : Fin 3) :
    D.B (D.P x) k i * (u * eval x (D.p i)) + D.B (D.P x) k j * (v * eval x (D.p j)) = s * (D.d k * eval x (D.p k)) := by
  have h1 := congrArg (D.J x *ᵥ ·) h
  simp only [mulVec_mulVec, ← D.B_P, mulVec_smul] at h1
  have h2 : D.J x *ᵥ x = D.B (D.P x) *ᵥ D.e := by rw [D.B_P, ← mulVec_mulVec, D.Tm_e]
  rw [h2, D.B_e] at h1
  have h3 := congrFun h1 k
  rw [pv, mulVec_add, mulVec_smul, mulVec_smul, mulVec_single_one, mulVec_single_one] at h3
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply] at h3
  rw [← show s * (D.d k * D.P x k) = s * (D.d k * eval x (D.p k)) from rfl, ← h3]; ring

end StrongParking.RankThree
