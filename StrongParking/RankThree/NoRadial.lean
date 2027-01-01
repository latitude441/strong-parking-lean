/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.RankThree.Radial

/-! # The main step: an invertible diagonal pair is not radial on a mirror -/

@[expose] public section

namespace StrongParking.RankThree

open MvPolynomial Matrix Module NCL NCL.CRG

variable {W : Type} [Group W] [Fintype W] (D : CDat (Fin 3) W)

theorem mm_axis {k l : Fin 3} (hkl : k ≠ l) (hk : k ≠ D.last) (hl : l ≠ D.last) {x : V3} (hx : eval x (D.p k) = 0) :
    eval x (mm D k l) = D.B (Pi.single l (eval x (D.p l))) k l := by
  rw [mm, eval_aeval]
  change _ = eval _ (D.Bp k l)
  congr 2
  funext m
  rcases (by omega : m = k ∨ m = l ∨ m = D.last) with rfl | rfl | rfl
  · simp [hk, hx, hkl]
  · simp [hl]
  · simp [hl.symm]

theorem pv_last {i j : Fin 3} (hi : i ≠ D.last) (hj : j ≠ D.last) (u v : ℂ) (x : V3) : pv D i j u v x D.last = 0 := by simp [pv, hi.symm, hj.symm]
theorem pv_i {i j : Fin 3} (hij : i ≠ j) (u v : ℂ) (x : V3) : pv D i j u v x i = u * eval x (D.p i) := by simp [pv, hij]
theorem pv_j {i j : Fin 3} (hij : i ≠ j) (u v : ℂ) (x : V3) : pv D i j u v x j = v * eval x (D.p j) := by simp [pv, hij.symm]

/-- the exceptional pair: it is the pair of the map `Th 1`, whose only zero is `0` -/
theorem no_euler {i j : Fin 3} (hij : i ≠ j) (hi : i ≠ D.last) (hj : j ≠ D.last) (hup : ∀ z, D.eta z i j = 0) (hlow : ∀ z, D.eta z j i = 0)
    {H : Submodule ℂ V3} (hH : finrank ℂ H = 2) {u v : ℂ} (hu : u ≠ 0) (h1 : D.eta 0 i i ≠ 0) (h2 : D.eta 0 j j ≠ 0)
    (hδ : D.d i * D.eta 0 j j * v = D.d j * D.eta 0 i i * u)
    (hrad : ∀ x ∈ H, ∃ s : ℂ, D.Tm x *ᵥ pv D i j u v x = s • x) : False := by
  have ha : (D.d i : ℂ) ≠ 0 := by have := D.d_ge i; exact_mod_cast (by omega : D.d i ≠ 0)
  have hlast : ∀ z k, k ≠ D.last → D.eta z k D.last = 0 := fun z k hk => by
    have := congrFun (D.eta_e z) k
    rw [CDat.e, mulVec_single_one] at this
    simpa [hk] using this
  have hrow : ∀ z k, ∑ l, D.eta z k l * (D.U z *ᵥ D.e) l = D.d k * z k := fun z k => by
    have h3 : D.eta z *ᵥ (D.U z *ᵥ D.e) = D.B z *ᵥ D.e := by rw [mulVec_mulVec, D.eta_U]
    rw [D.B_e] at h3; exact congrFun h3 k
  have hUi : ∀ z, D.eta 0 i i * (D.U z *ᵥ D.e) i = D.d i * z i := fun z => by
    have := hrow z i
    rwa [sum3 hij hi hj, hup, hlast z i hi, zero_mul, zero_mul, add_zero, add_zero, eta_diag] at this
  have hUj : ∀ z, D.eta 0 j j * (D.U z *ᵥ D.e) j = D.d j * z j := fun z => by
    have := hrow z j
    rwa [sum3 hij hi hj, hlow, hlast z j hj, zero_mul, zero_mul, add_zero, zero_add, eta_diag] at this
  obtain ⟨x, -, hx0, hx⟩ := zero_rad (T := D.Tp 1) (N := 1 * D.h + 1) (by have := D.h_ge; omega) (fun k => D.Tp_hom 1 k) hH fun x hx => by
    obtain ⟨s, hs⟩ := hrad x hx
    set E := D.U (D.P x) *ᵥ D.e with hE
    have h3 : E = (D.d i / (u * D.eta 0 i i)) • pv D i j u v x + E D.last • D.e := by
      funext k
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      rcases (by omega : k = i ∨ k = j ∨ k = D.last) with rfl | rfl | rfl
      · rw [pv_i D hij]; have := hUi (D.P x); rw [← hE] at this
        have h4 : D.P x k = eval x (D.p k) := rfl
        rw [h4] at this
        simp only [CDat.e, Pi.single_eq_of_ne hi, mul_zero, add_zero]
        field_simp; linear_combination this
      · rw [pv_j D hij]; have := hUj (D.P x); rw [← hE] at this
        have h4 : D.P x k = eval x (D.p k) := rfl
        rw [h4] at this
        simp only [CDat.e, Pi.single_eq_of_ne hj, mul_zero, add_zero]
        field_simp
        refine mul_left_cancel₀ h2 ?_
        linear_combination (u * D.eta 0 i i) * this - eval x (D.p k) * hδ
      · rw [pv_last D hi hj]; simp [CDat.e]
    refine ⟨D.d i / (u * D.eta 0 i i) * s + E D.last, ?_⟩
    have h5 : (fun k => eval x (D.Tp 1 k)) = D.Th 1 x := rfl
    rw [h5, D.Th_eq, pow_one, ← hE, h3, mulVec_add, mulVec_smul, mulVec_smul, hs, D.Tm_e, smul_smul, add_smul]
    have h6 : ((D.d i / (u * D.eta 0 i i)) • pv D i j u v x + E D.last • D.e) D.last = E D.last := (congrFun h3 D.last).symm
    rw [h6]
  exact hx0 (D.Th_zero 1 x hx)

/-- **An invertible diagonal pair is not radial on a mirror**, if the least degree does not divide the middle one. -/
theorem not_radial {i j : Fin 3} (hij : i ≠ j) (hi : i ≠ D.last) (hj : j ≠ D.last) (hab : D.d i < D.d j) (hnd : ¬ D.d i ∣ D.d j)
    {y0 : V3} (hH : finrank ℂ (D.Fx y0) = 2) {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) : ¬ ∀ x ∈ D.Fx y0, ∃ s : ℂ, D.Tm x *ᵥ pv D i j u v x = s • x := by
  classical
  intro hrad
  have hup := eta_up D hab
  have hlow := eta_low D hij hi hj hab hnd
  have h1 := eta_i_ne D hij hi hj (hlow 0)
  have h2 := eta_i_ne D hij.symm hj hi (hup 0)
  by_cases hδ : D.d i * D.eta 0 j j * v = D.d j * D.eta 0 i i * u
  · exact no_euler D hij hi hj hup hlow hH hu h1 h2 hδ hrad
  have ha : (D.d i : ℂ) ≠ 0 := by have := D.d_ge i; exact_mod_cast (by omega : D.d i ≠ 0)
  have hnt : ∀ x ∈ D.Fx y0, x ≠ 0 → eval x (D.p i) = 0 → eval x (D.p j) = 0 → False := fun x hx hx0 e1 e2 => by
    have e3 := Fx_le D hx
    rw [cz D hij hi hj hx0 e1 e2, top_le_iff] at e3
    rw [e3, finrank_top, fin3] at hH; omega
  obtain ⟨p1, hp1H, hp1, hf1⟩ := plane_zero' hH (by have := D.d_ge i; omega) (D.hom i)
  obtain ⟨p2, hp2H, hp2, hg2⟩ := plane_zero' hH (by have := D.d_ge j; omega) (D.hom j)
  have hg1 : eval p1 (D.p j) ≠ 0 := fun h => hnt p1 hp1H hp1 hf1 h
  have hf2 : eval p2 (D.p i) ≠ 0 := fun h => hnt p2 hp2H hp2 h hg2
  have sii : ∀ x, D.B (D.P x) i i = eval x (mm D i i) + eval x (D.p D.last) * D.eta 0 i i := fun x => (B_split D x i i).resolve_right fun h => h (eta_diag D _ i)
  have sjj : ∀ x, D.B (D.P x) j j = eval x (mm D j j) + eval x (D.p D.last) * D.eta 0 j j := fun x => (B_split D x j j).resolve_right fun h => h (eta_diag D _ j)
  have sij : ∀ x, D.B (D.P x) i j = eval x (mm D i j) := fun x => by
    have := (B_split D x i j).resolve_right fun h => h (by rw [hup, hup]); rwa [hup, mul_zero, add_zero] at this
  have sji : ∀ x, D.B (D.P x) j i = eval x (mm D j i) := fun x => by
    have := (B_split D x j i).resolve_right fun h => h (by rw [hlow, hlow]); rwa [hlow, mul_zero, add_zero] at this
  obtain ⟨nij, hnij⟩ : D.p i ∣ mm D i j := by
    refine mm_dvd D hij hi hj hg1 ?_
    obtain ⟨s, hs⟩ := hrad p1 hp1H
    have := row D hs i
    rw [hf1, sij, mm_axis D hij hi hj hf1] at this
    have h3 : D.B (Pi.single j (eval p1 (D.p j))) i j * (v * eval p1 (D.p j)) = 0 := by linear_combination this
    exact (mul_eq_zero.mp h3).resolve_right (mul_ne_zero hv hg1)
  obtain ⟨nji, hnji⟩ : D.p j ∣ mm D j i := by
    refine mm_dvd D hij.symm hj hi hf2 ?_
    obtain ⟨s, hs⟩ := hrad p2 hp2H
    have := row D hs j
    rw [hg2, sji, mm_axis D hij.symm hj hi hg2] at this
    have h3 : D.B (Pi.single i (eval p2 (D.p i))) j i * (u * eval p2 (D.p i)) = 0 := by linear_combination this
    exact (mul_eq_zero.mp h3).resolve_right (mul_ne_zero hu hf2)
  set δ : ℂ := D.d i * D.eta 0 j j * v - D.d j * D.eta 0 i i * u with hδd
  have hδ0 : δ ≠ 0 := sub_ne_zero.mpr hδ
  let I : Ideal S3 := Ideal.span {D.p i, D.p j}
  have hpi : D.p i ∈ I := Ideal.subset_span (by simp)
  have hpj : D.p j ∈ I := Ideal.subset_span (by simp)
  let N1 : S3 := C u * mm D i i + C v * (nij * D.p j)
  let N2 : S3 := C v * mm D j j + C u * (nji * D.p i)
  have hN1 : N1 ∈ I := I.add_mem (I.mul_mem_left _ (mm_ideal D hij hi hj i i)) (I.mul_mem_left _ (I.mul_mem_left _ hpj))
  have hN2 : N2 ∈ I := I.add_mem (I.mul_mem_left _ (mm_ideal D hij hi hj j j)) (I.mul_mem_left _ (I.mul_mem_left _ hpi))
  let r : S3 := C δ⁻¹ * (C (D.d j : ℂ) * N1 - C (D.d i : ℂ) * N2)
  have hr : r ∈ I := I.mul_mem_left _ (I.sub_mem (I.mul_mem_left _ hN1) (I.mul_mem_left _ hN2))
  let st : S3 := C (D.d i : ℂ)⁻¹ * (C (D.eta 0 i i * u) * r + N1)
  have hst : st ∈ I := I.mul_mem_left _ (I.add_mem (I.mul_mem_left _ hr) hN1)
  have key : ∀ x s, D.Tm x *ᵥ pv D i j u v x = s • x → eval x (D.p i) ≠ 0 → eval x (D.p j) ≠ 0 → eval x (D.p D.last) = eval x r ∧ s = eval x st := by
    intro x s hs hf hg
    have e1 := row D hs i
    have e2 := row D hs j
    rw [sii, sij, hnij, map_mul] at e1
    rw [sjj, sji, hnji, map_mul] at e2
    have E1 : eval x (mm D i i) * u + eval x (D.p D.last) * D.eta 0 i i * u + eval x nij * v * eval x (D.p j) = s * D.d i :=
      mul_right_cancel₀ hf (by linear_combination e1)
    have E2 : eval x nji * u * eval x (D.p i) + eval x (mm D j j) * v + eval x (D.p D.last) * D.eta 0 j j * v = s * D.d j :=
      mul_right_cancel₀ hg (by linear_combination e2)
    have E3 : δ * eval x (D.p D.last) = D.d j * eval x N1 - D.d i * eval x N2 := by
      simp only [N1, N2, map_add, map_mul, eval_C, hδd]; linear_combination (D.d i : ℂ) * E2 - (D.d j : ℂ) * E1
    have E4 : eval x (D.p D.last) = eval x r := by
      simp only [r, map_mul, map_sub, eval_C]; rw [← E3, inv_mul_cancel_left₀ hδ0]
    refine ⟨E4, ?_⟩
    simp only [st, map_mul, map_add, eval_C]; rw [← E4]
    have : s * D.d i = D.eta 0 i i * u * eval x (D.p D.last) + eval x N1 := by
      simp only [N1, map_add, map_mul, eval_C]; linear_combination -E1
    rw [← this]; field_simp
  -- the mirrors of the orbit
  obtain ⟨ν, hν0, hν⟩ := plane_form hH
  let νw : W → V3 := fun w => ν ᵥ* D.R w
  have hνw : ∀ w x, νw w ⬝ᵥ x = 0 ↔ D.act w x ∈ D.Fx y0 := fun w x => by rw [hν, D.act_apply, dotProduct_mulVec]
  have hνw0 : ∀ w, νw w ≠ 0 := fun w h => by
    have : D.Fx y0 = ⊤ := eq_top_iff.mpr fun x _ => by
      have h3 := (hνw w (D.act w⁻¹ x)).mp (by rw [h, zero_dotProduct])
      rwa [D.act_act_inv] at h3
    rw [this, finrank_top, fin3] at hH; omega
  obtain ⟨φ, hφ⟩ := exists_lcm Finset.univ νw hνw0
  have hinv : ∀ w x k, eval (D.act w x) (D.p k) = eval x (D.p k) := fun w x k => congrFun (D.P_act w x) k
  have hvan : ∀ Q : S3, (∀ w x, D.act w x ∈ D.Fx y0 → eval x (D.p i) ≠ 0 → eval x (D.p j) ≠ 0 → eval x Q = 0) → φ ∣ Q := by
    intro Q hQ
    refine (hφ Q).mpr fun w _ => ?_
    have h3 : lin (νw w) ∣ Q * D.p i * D.p j := (lin_dvd (hνw0 w)).mpr fun x hx => by
      rw [map_mul, map_mul]
      by_cases e1 : eval x (D.p i) = 0
      · rw [e1]; ring
      by_cases e2 : eval x (D.p j) = 0
      · rw [e2]; ring
      rw [hQ w x ((hνw w x).mp hx) e1 e2]; ring
    have hpr := lin_prime (hνw0 w)
    have h4 : ∀ {p : V3} {k : Fin 3}, p ∈ D.Fx y0 → eval p (D.p k) ≠ 0 → ¬ lin (νw w) ∣ D.p k := fun {p k} hp hk h => by
      have := (lin_dvd (hνw0 w)).mp h (D.act w⁻¹ p) ((hνw w _).mpr (by rwa [D.act_act_inv]))
      rw [hinv] at this; exact hk this
    exact (hpr.dvd_or_dvd ((hpr.dvd_or_dvd h3).resolve_right (h4 hp1H hg1))).resolve_right (h4 hp2H hf2)
  have hradw : ∀ w x, D.act w x ∈ D.Fx y0 → ∃ s : ℂ, D.Tm x *ᵥ pv D i j u v x = s • x := fun w x hx => by
    obtain ⟨s, hs⟩ := hrad _ hx
    refine ⟨s, D.act_injective w ?_⟩
    rw [map_smul, ← hs, pv_act, D.Tm_act, ← mulVec_mulVec]; rfl
  obtain ⟨κ, hκ⟩ : φ ∣ D.p D.last - r := hvan _ fun w x hx hf hg => by
    obtain ⟨s, hs⟩ := hradw w x hx
    rw [map_sub, (key x s hs hf hg).1, sub_self]
  let F : Fin 3 → S3 := fun s => D.p i * (C u * D.q i s) + D.p j * (C v * D.q j s) - st * X s
  have hF : ∀ x, (fun s => eval x (F s)) = D.Tm x *ᵥ pv D i j u v x - eval x st • x := fun x => by
    funext s
    rw [pv, mulVec_add, mulVec_smul, mulVec_smul, mulVec_single_one, mulVec_single_one]
    simp only [F, map_sub, map_add, map_mul, eval_C, eval_X, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, CDat.Tm, of_apply]
    ring
  have hFd : ∀ s, φ ∣ F s := fun s => hvan _ fun w x hx hf hg => by
    obtain ⟨c, hc⟩ := hradw w x hx
    have h3 := congrFun (hF x) s
    rw [hc, (key x c hc hf hg).2, sub_self] at h3; exact h3
  choose E hE using hFd
  have hEI : ∀ s, ∃ a b, a * D.p i + b * D.p j = E s := fun s => by
    refine Ideal.mem_span_pair.mp ?_
    have h3 := reg D {i, j} D.last (by simp [hi.symm, hj.symm])
    rw [Set.image_pair] at h3
    refine h3 (E s) ?_
    have h4 : D.p D.last * E s = κ * F s + r * E s := by rw [hE s]; linear_combination (E s) * hκ
    rw [h4]
    refine I.add_mem (I.mul_mem_left _ ?_) (I.mul_mem_right _ hr)
    exact I.sub_mem (I.add_mem (I.mul_mem_right _ hpi) (I.mul_mem_right _ hpj)) (I.mul_mem_right _ hst)
  choose E1 E2 hE12 using hEI
  obtain ⟨a1, ha1⟩ := avg_gen D fun s => φ * E1 s
  obtain ⟨a2, ha2⟩ := avg_gen D fun s => φ * E2 s
  have hφ0 : ∀ x ∈ D.Fx y0, ∀ w, eval (D.act w x) φ = 0 := fun x hx w =>
    (lin_dvd (hνw0 w⁻¹)).mp ((hφ φ).mp dvd_rfl w⁻¹ (Finset.mem_univ _)) _ ((hνw _ _).mpr (by rwa [D.act_inv_act]))
  have hA2 : ∀ x ∈ D.Fx y0, (D.Tm x *ᵥ fun k => eval (D.P x) (a2 k)) = 0 := fun x hx => by
    rw [← ha2, eval_avg]
    refine Finset.sum_eq_zero fun w _ => ?_
    have : (fun t => eval (D.act w x) (φ * E2 t)) = 0 := funext fun t => by rw [map_mul, hφ0 x hx, zero_mul]; rfl
    rw [this, map_zero]
  have hid : ∀ x, (Fintype.card W : ℂ) • (D.Tm x *ᵥ pv D i j u v x) - (∑ w : W, eval (D.act w x) st) • x =
      eval x (D.p i) • (D.Tm x *ᵥ fun k => eval (D.P x) (a1 k)) + eval x (D.p j) • (D.Tm x *ᵥ fun k => eval (D.P x) (a2 k)) := by
    intro x
    rw [← ha1, ← ha2, eval_avg, eval_avg, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    have h3 : ∀ w : W, D.act w⁻¹ (fun s => eval (D.act w x) (F s)) = D.Tm x *ᵥ pv D i j u v x - eval (D.act w x) st • x := fun w => by
      have h5 : D.Tm (D.act w x) *ᵥ pv D i j u v x = D.act w (D.Tm x *ᵥ pv D i j u v x) := by rw [D.Tm_act, ← mulVec_mulVec]; rfl
      rw [hF, pv_act, h5, map_sub, map_smul, D.act_inv_act, D.act_inv_act]
    have h4 : ∀ w : W, D.act w⁻¹ (fun s => eval (D.act w x) (F s)) =
        eval x (D.p i) • D.act w⁻¹ (fun t => eval (D.act w x) (φ * E1 t)) + eval x (D.p j) • D.act w⁻¹ (fun t => eval (D.act w x) (φ * E2 t)) := fun w => by
      rw [← map_smul, ← map_smul, ← map_add]; congr 1; funext s
      rw [hE s, ← hE12 s]
      simp only [map_mul, map_add, hinv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [← Finset.sum_congr rfl fun w _ => h4 w, Finset.sum_congr rfl fun w _ => h3 w, Finset.sum_sub_distrib, ← Finset.sum_smul, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ]
  -- the coefficient of the second field
  let n : ℂ := Fintype.card W
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hpoly : C (n * v) * D.p j - D.p i * aeval D.p (a1 j) - D.p j * aeval D.p (a2 j) = 0 := by
    have hdet : D.Tmp.det ≠ 0 := fun h => by
      have h3 := D.det_Tm_ne D.v (fun w hw => D.v_reg w hw)
      have h4 : eval D.v D.Tmp.det = (D.Tm D.v).det := by rw [RingHom.map_det]; rfl
      rw [h, map_zero] at h4; exact h3 h4.symm
    refine (mul_eq_zero.mp (?_ : _ * D.Tmp.det = 0)).resolve_right hdet
    refine MvPolynomial.funext fun x => ?_
    have h4 : eval x D.Tmp.det = (D.Tm x).det := by rw [RingHom.map_det]; rfl
    rw [map_mul, h4, map_zero]
    by_cases h5 : (D.Tm x).det = 0
    · rw [h5, mul_zero]
    have h6 : D.Tm x *ᵥ (n • pv D i j u v x - (∑ w : W, eval (D.act w x) st) • D.e - eval x (D.p i) • (fun k => eval (D.P x) (a1 k)) - eval x (D.p j) • (fun k => eval (D.P x) (a2 k))) = 0 := by
      rw [mulVec_sub, mulVec_sub, mulVec_sub, mulVec_smul, mulVec_smul, mulVec_smul, mulVec_smul, D.Tm_e, hid x]; abel
    have h7 := congrFun (Matrix.eq_zero_of_mulVec_eq_zero h5 h6) j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pv_j D hij, CDat.e, Pi.single_eq_of_ne hj, mul_zero, sub_zero, Pi.zero_apply] at h7
    have h8 : eval x (C (n * v) * D.p j - D.p i * aeval D.p (a1 j) - D.p j * aeval D.p (a2 j)) = 0 := by
      simp only [map_sub, map_mul, eval_C, eval_aeval]
      change _ - _ * eval (D.P x) (a1 j) - _ * eval (D.P x) (a2 j) = 0
      linear_combination h7
    rw [h8, zero_mul]
  have hb0 : eval 0 (a2 j) = n * v := by
    have hc : Continuous fun t : ℂ => eval (Pi.single j t) (a2 j) := (MvPolynomial.continuous_eval _).comp (continuous_pi fun m => by
      by_cases hm : m = j
      · subst hm; simp only [Pi.single_eq_same]; exact continuous_id
      · simpa [hm] using continuous_const)
    have := lim0 hc (c := n * v) fun t ht => by
      obtain ⟨x, hx⟩ := D.P_surj (Pi.single j t)
      have h3 := congrArg (eval x) hpoly
      have h4 : eval x (D.p i) = 0 := by have := congrFun hx i; rwa [Pi.single_eq_of_ne hij] at this
      have h5 : eval x (D.p j) = t := by have := congrFun hx j; rwa [Pi.single_eq_same] at this
      simp only [map_sub, map_mul, eval_C, eval_aeval, h4, h5, map_zero] at h3
      change _ - _ * eval (D.P x) (a1 j) - _ * eval (D.P x) (a2 j) = 0 at h3
      rw [hx] at h3
      exact mul_left_cancel₀ ht (by linear_combination -h3)
    simpa using this
  -- a generic point of the mirror
  obtain ⟨y, hyF, hyf⟩ := generic D hp2H hf2
  have hc : Continuous fun t : ℂ => eval (D.P (t • y)) (a2 j) * (u * eval y (D.p i)) - t ^ (D.d j - D.d i) * (eval (D.P (t • y)) (a2 i) * (v * eval y (D.p j))) := by
    have h3 : Continuous fun t : ℂ => D.P (t • y) := by
      have : (fun t : ℂ => D.P (t • y)) = fun t => D.sc t (D.P y) := funext fun t => D.P_smul t y
      rw [this]; exact continuous_pi fun m => by unfold CDat.sc; fun_prop
    have h4 : ∀ k, Continuous fun t : ℂ => eval (D.P (t • y)) (a2 k) := fun k => (MvPolynomial.continuous_eval _).comp h3
    exact ((h4 j).mul continuous_const).sub ((continuous_pow _).mul ((h4 i).mul continuous_const))
  have h9 := lim0 hc (c := 0) fun t ht => by
    have hyH : y ∈ D.Fx y0 := hyF ▸ self_Fx D y
    have htH : t • y ∈ D.Fx y0 := (D.Fx y0).smul_mem t hyH
    have hFt : D.Fx (t • y) = D.Fx y0 := by
      refine le_antisymm (Fx_le D htH) ?_
      rw [← hyF]; refine Fx_le D fun w hw => ?_
      rw [map_smul] at hw; exact smul_right_injective _ ht hw
    obtain ⟨s, hs⟩ := hrad _ htH
    have hk := D.finrank_ker_Tm (t • y)
    rw [hFt, hH] at hk
    have hk1 : finrank ℂ (LinearMap.ker (D.Tm (t • y)).mulVecLin) = 1 := hk
    have hfi : eval (t • y) (D.p i) = t ^ D.d i * eval y (D.p i) := hsc (D.hom i) t y
    have hgj : eval (t • y) (D.p j) = t ^ D.d j * eval y (D.p j) := hsc (D.hom j) t y
    let R : LinearMap.ker (D.Tm (t • y)).mulVecLin := ⟨pv D i j u v (t • y) - s • D.e, by
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, mulVec_smul, D.Tm_e, hs, sub_self]⟩
    have hRi : R.1 i = u * (t ^ D.d i * eval y (D.p i)) := by
      change (pv D i j u v (t • y) - s • D.e) i = _
      rw [Pi.sub_apply, pv_i D hij, hfi]; simp [CDat.e, hi]
    have hRj : R.1 j = v * (t ^ D.d j * eval y (D.p j)) := by
      change (pv D i j u v (t • y) - s • D.e) j = _
      rw [Pi.sub_apply, pv_j D hij, hgj]; simp [CDat.e, hj]
    have hR0 : R ≠ 0 := fun h => by
      rw [h] at hRi
      exact mul_ne_zero hu (mul_ne_zero (pow_ne_zero _ ht) hyf) hRi.symm
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' R hR0).mp hk1 ⟨fun k => eval (D.P (t • y)) (a2 k), LinearMap.mem_ker.mpr (by rw [mulVecLin_apply]; exact hA2 _ htH)⟩
    have hci : c * R.1 i = eval (D.P (t • y)) (a2 i) := congrFun (congrArg Subtype.val hc) i
    have hcj : c * R.1 j = eval (D.P (t • y)) (a2 j) := congrFun (congrArg Subtype.val hc) j
    rw [← hci, ← hcj, hRi, hRj]
    have h10 : t ^ D.d j = t ^ (D.d j - D.d i) * t ^ D.d i := by rw [← pow_add]; congr 1; omega
    rw [h10]; ring
  rw [zero_smul, D.P_zero, hb0, zero_pow (by omega), zero_mul, sub_zero] at h9
  exact mul_ne_zero (mul_ne_zero hn hv) (mul_ne_zero hu hyf) h9

end StrongParking.RankThree
