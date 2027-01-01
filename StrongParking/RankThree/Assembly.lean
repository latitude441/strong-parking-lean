/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.RankThree.Main

/-! # Assembly for a datum -/

@[expose] public section

namespace StrongParking.RankThree

open MvPolynomial Matrix Module NCL NCL.CRG

variable {W : Type} [Group W] [Fintype W] (D : CDat (Fin 3) W)

/-- at a point of an intersection line every field is radial -/
theorem inter_rad {H : Submodule ℂ V3} (hH : finrank ℂ H = 2) {y0 : V3} (hy : D.Fx y0 = H) {r : W} (hr : Ref D r) (hrH : fx D r ≠ H) {x : V3} (hx : x ∈ H) (hx0 : x ≠ 0)
    (hrx : D.act r x = x) (a : V3) : ∃ s : ℂ, D.Tm x *ᵥ a = s • x := by
  have h1 : D.Fx x ≤ H := hy ▸ Fx_le D (hy ▸ hx)
  have h2 : D.Fx x ≤ fx D r := fun u hu => (mem_fx D).mpr (hu r hrx)
  have h3 : finrank ℂ (D.Fx x) ≠ 2 := fun h => hrH (by
    have e1 := Submodule.eq_of_le_of_finrank_eq h1 (h.trans hH.symm)
    have e2 := Submodule.eq_of_le_of_finrank_eq h2 (h.trans (show finrank ℂ (fx D r) = 2 from hr).symm)
    exact e2.symm.trans e1)
  have h4 := Submodule.finrank_mono h1
  have h5 : D.Fx x = Submodule.span ℂ {x} := by
    refine (Submodule.eq_of_le_of_finrank_le ?_ ?_).symm
    · rw [Submodule.span_singleton_le_iff_mem]; exact self_Fx D x
    · rw [finrank_span_singleton hx0]; rw [hH] at h4; omega
  have h6 := D.Tm_fixed x a
  rw [h5] at h6
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp h6
  exact ⟨s, hs.symm⟩

/-- three pairwise independent intersection lines -/
theorem three_lines (hirr : ∀ U : Submodule ℂ V3, (∀ r, Ref D r → ∀ x ∈ U, D.act r x ∈ U) → U = ⊥ ∨ U = ⊤) {H : Submodule ℂ V3} (hH : finrank ℂ H = 2)
    {y0 : V3} (hy : D.Fx y0 = H) : ∃ u p : V3, u ∈ H ∧ p ∈ H ∧ LinearIndependent ℂ ![p, u] ∧ ∃ c : ℂ, c ≠ 0 ∧
      (∀ a, ∃ s : ℂ, D.Tm u *ᵥ a = s • u) ∧ (∀ a, ∃ s : ℂ, D.Tm p *ᵥ a = s • p) ∧ ∀ a, ∃ s : ℂ, D.Tm (p + c • u) *ᵥ a = s • (p + c • u) := by
  obtain ⟨q, hq, q', hq', hli⟩ := plane_basis hH
  have hq0 := (li_ne hli).1
  obtain ⟨r1, hr1, hr1H, u, hu, hu0, hru, -, -⟩ := third_line hH hirr hq hq hq0 hq0
  obtain ⟨r2, hr2, hr2H, p, hp, hp0, hrp, hpu, -⟩ := third_line hH hirr hu hu hu0 hu0
  obtain ⟨r3, hr3, hr3H, x, hx, hx0, hrx, hxu, hxp⟩ := third_line hH hirr hu hp hu0 hp0
  have h1 : LinearIndependent ℂ ![p, u] := by
    rw [LinearIndependent.pair_symm_iff, LinearIndependent.pair_iff' hu0]
    intro a ha; exact hpu (Submodule.mem_span_singleton.mpr ⟨a, ha⟩)
  obtain ⟨α, β, hαβ⟩ := mem_plane hH hp hu h1 hx
  have hα : α ≠ 0 := fun h => hxu (Submodule.mem_span_singleton.mpr ⟨β, by rw [hαβ, h, zero_smul, zero_add]⟩)
  have hβ : β ≠ 0 := fun h => hxp (Submodule.mem_span_singleton.mpr ⟨α, by rw [hαβ, h, zero_smul, add_zero]⟩)
  have h2 : p + (β / α) • u = α⁻¹ • x := by rw [hαβ, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hα, one_smul]; congr 2; field_simp
  refine ⟨u, p, hu, hp, h1, β / α, div_ne_zero hβ hα, inter_rad D hH hy hr1 hr1H hu hu0 hru, inter_rad D hH hy hr2 hr2H hp hp0 hrp, ?_⟩
  rw [h2]
  exact inter_rad D hH hy hr3 hr3H (H.smul_mem _ hx) (smul_ne_zero (inv_ne_zero hα) hx0) (by rw [map_smul, hrx])

/-- the form `x ↦ ω(x, T x)` -/
noncomputable def om (l1 l2 : V3) (T : Fin 3 → S3) : S3 := lin l1 * (∑ k, C (l2 k) * T k) - lin l2 * ∑ k, C (l1 k) * T k

theorem eval_om (l1 l2 : V3) (T : Fin 3 → S3) (x : V3) : eval x (om l1 l2 T) = (l1 ⬝ᵥ x) * (l2 ⬝ᵥ fun k => eval x (T k)) - (l2 ⬝ᵥ x) * (l1 ⬝ᵥ fun k => eval x (T k)) := by
  simp [om, eval_lin, dotProduct]

theorem om_hom (l1 l2 : V3) {T : Fin 3 → S3} {N : ℕ} (hT : ∀ k, (T k).IsHomogeneous N) : (om l1 l2 T).IsHomogeneous (1 + N) := by
  have h : ∀ l : V3, (∑ k, C (l k) * T k).IsHomogeneous N := fun l => IsHomogeneous.sum _ _ _ fun k _ => by
    rw [← zero_add N]; exact (isHomogeneous_C _ _).mul (hT k)
  exact ((lin_hom l1).mul (h l2)).sub ((lin_hom l2).mul (h l1))

/-- a binary form whose restriction to one line has a degree drop of two has a double zero at infinity -/
theorem double_inf {Q : S3} {h : ℕ} (hQ : Q.IsHomogeneous (h + 2)) (p u : V3) (hc : ∀ k, h < k → (line p u Q).coeff k = 0) :
    eval u Q = 0 ∧ (line u p Q).derivative.eval 0 = 0 := by
  set a := line p u Q
  have h1 : line u p Q = Polynomial.X ^ 2 * ∑ k ∈ Finset.range (h + 1), Polynomial.C (a.coeff k) * Polynomial.X ^ (h - k) := by
    refine sub_eq_zero.mp (poly_zero fun t ht => ?_)
    have h2 : u + t • p = t • (p + t⁻¹ • u) := by rw [smul_add, smul_smul, mul_inv_cancel₀ ht, one_smul, add_comm]
    have h3 : a.eval t⁻¹ = ∑ k ∈ Finset.range (h + 1), a.coeff k * t⁻¹ ^ k :=
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_iff.mpr (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => hc k hk)) _
    rw [Polynomial.eval_sub, eval_line, h2, hsc hQ, ← eval_line, h3, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum, sub_eq_zero, pow_add, mul_comm (t ^ h), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have h4 : t ^ h = t ^ (h - k) * t ^ k := by rw [← pow_add]; congr 1; have := Finset.mem_range.mp hk; omega
    rw [h4, inv_pow]; field_simp
  constructor
  · have := eval_line u p Q 0
    rw [zero_smul, add_zero, h1] at this; rw [← this]; simp
  · rw [h1, Polynomial.derivative_mul]; simp

/-- **From a double zero to a multiple fixed direction**: `T p = s p` and `dT(p) u' = s u'` with `u' ≠ 0` -/
theorem from_double {T : Fin 3 → S3} {h : ℕ} (hh : h ≠ 0) (hT : ∀ k, (T k).IsHomogeneous (h + 1)) (h0 : ∀ x, (fun k => eval x (T k)) = 0 → x = 0)
    {H : Submodule ℂ V3} (hH : finrank ℂ H = 2) (hTH : ∀ x ∈ H, (fun k => eval x (T k)) ∈ H) {l1 l2 p0 u0 : V3} (hp0 : p0 ∈ H) (hu0 : u0 ∈ H) (hli0 : LinearIndependent ℂ ![p0, u0])
    (e1 : l1 ⬝ᵥ p0 = 1) (e2 : l1 ⬝ᵥ u0 = 0) (e3 : l2 ⬝ᵥ p0 = 0) (e4 : l2 ⬝ᵥ u0 = 1) {p d : V3} (hp : p ∈ H) (hd : d ∈ H) (hli : LinearIndependent ℂ ![p, d])
    (hz : eval p (om l1 l2 T) = 0) (hz' : (line p d (om l1 l2 T)).derivative.eval 0 = 0) :
    ∃ s : ℂ, s ≠ 0 ∧ (∀ k, eval p (T k) = s * p k) ∧ ∃ u : V3, u ≠ 0 ∧ (Matrix.of fun i j => eval p (pderiv j (T i))) *ᵥ u = s • u := by
  have hpar : ∀ x ∈ H, x ≠ 0 → ∀ y ∈ H, (l1 ⬝ᵥ x) * (l2 ⬝ᵥ y) - (l2 ⬝ᵥ x) * (l1 ⬝ᵥ y) = 0 → ∃ s : ℂ, y = s • x := by
    intro x hx hx0 y hy h
    obtain ⟨α, β, rfl⟩ := mem_plane hH hp0 hu0 hli0 hx
    obtain ⟨α', β', rfl⟩ := mem_plane hH hp0 hu0 hli0 hy
    simp only [dotProduct_add, dotProduct_smul, e1, e2, e3, e4, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at h
    refine par hx0 fun a b => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (p0 a * u0 b - p0 b * u0 a) * h
  have hp1 := (li_ne hli).1
  rw [eval_om] at hz
  obtain ⟨s, hs⟩ := hpar p hp hp1 _ (hTH p hp) hz
  have hs0 : s ≠ 0 := fun h => hp1 (h0 p (by rw [hs, h, zero_smul]))
  refine ⟨s, hs0, fun k => congrFun hs k, ?_⟩
  set M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => eval p (pderiv j (T i)) with hM
  have hder : ∀ l : V3, (line p d (∑ k, C (l k) * T k)).derivative.eval 0 = l ⬝ᵥ (M *ᵥ d) := fun l => by
    have h1 : line p d (∑ k, C (l k) * T k) = ∑ k, Polynomial.C (l k) * line p d (T k) := by
      rw [line, map_sum]; exact Finset.sum_congr rfl fun k _ => by rw [map_mul]; congr 1; exact line_C p d (l k)
    rw [h1, Polynomial.derivative_sum, Polynomial.eval_finsetSum, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C, line_der, zero_smul, add_zero]; rfl
  have hval : ∀ l : V3, (line p d (∑ k, C (l k) * T k)).eval 0 = s * (l ⬝ᵥ p) := fun l => by
    rw [eval_line, zero_smul, add_zero]
    have : eval p (∑ k, C (l k) * T k) = l ⬝ᵥ fun k => eval p (T k) := by simp [dotProduct]
    rw [this, hs, dotProduct_smul, smul_eq_mul]
  have hlin : ∀ l : V3, (line p d (lin l)).eval 0 = l ⬝ᵥ p ∧ (line p d (lin l)).derivative.eval 0 = l ⬝ᵥ d := fun l => by
    have h1 : line p d (lin l) = Polynomial.C (l ⬝ᵥ p) + Polynomial.C (l ⬝ᵥ d) * Polynomial.X := Polynomial.funext fun t => by
      rw [eval_line, eval_lin, dotProduct_add, dotProduct_smul, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_X]; ring
    rw [h1]; simp
  have hMH : M *ᵥ d ∈ H := by
    obtain ⟨ν, -, hν⟩ := plane_form hH
    have h1 : line p d (∑ k, C (ν k) * T k) = 0 := Polynomial.funext fun t => by
      rw [eval_line, Polynomial.eval_zero]
      have : eval (p + t • d) (∑ k, C (ν k) * T k) = ν ⬝ᵥ fun k => eval (p + t • d) (T k) := by simp [dotProduct]
      rw [this]; exact (hν _).mp (hTH _ (H.add_mem hp (H.smul_mem t hd)))
    have h2 := hder ν
    rw [h1] at h2; rw [hν, ← h2]; simp
  have hline : ∀ A B : S3, line p d (A - B) = line p d A - line p d B := fun A B => map_sub _ _ _
  rw [om, hline, line_mul, line_mul, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_mul] at hz'
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, hder, hval, (hlin _).1, (hlin _).2] at hz'
  obtain ⟨α, hα⟩ := hpar p hp hp1 (M *ᵥ d - s • d) (H.sub_mem hMH (H.smul_mem s hd)) (by
    rw [dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; linear_combination hz')
  have hE : M *ᵥ p = ((h + 1 : ℂ) * s) • p := by
    funext k
    have h1 := NCL.Dat.euler_eval (hT k) p
    have h2 : (M *ᵥ p) k = ((h + 1 : ℕ) : ℂ) * eval p (T k) := by rw [← h1, mulVec, dotProduct_comm]; rfl
    rw [h2, congrFun hs k]; push_cast; simp; ring
  have hhc : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  refine ⟨d - (α / (h * s)) • p, fun h1 => ?_, ?_⟩
  · have h2 : (-(α / (h * s))) • p + (1 : ℂ) • d = 0 := by rw [← h1, neg_smul, one_smul]; abel
    exact one_ne_zero (LinearIndependent.pair_iff.mp hli _ _ h2).2
  · have h3 : M *ᵥ d = s • d + α • p := by rw [← hα]; abel
    rw [mulVec_sub, mulVec_smul, hE, h3]
    funext k; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring

variable {i j : Fin 3} {w0 : ℂ} {m : ℕ}

/-- **The pencil argument** -/
theorem pencil_system (hirr : ∀ U : Submodule ℂ V3, (∀ r, Ref D r → ∀ x ∈ U, D.act r x ∈ U) → U = ⊥ ∨ U = ⊤)
    (hij : i ≠ j) (hi : i ≠ D.last) (hj : j ≠ D.last) (hm : 1 ≤ m) (hw : w0 = 0 ∨ D.d i * m = D.d j)
    (hgood : ∀ u v : ℂ, u ≠ 0 → v ≠ 0 → ∀ y, finrank ℂ (D.Fx y) = 2 → ¬ ∀ x ∈ D.Fx y, ∃ s : ℂ, D.Tm x *ᵥ qv D i j w0 m u v x = s • x)
    {y0 : V3} (hy0 : finrank ℂ (D.Fx y0) = 2) (h10 : ¬ ∀ x ∈ D.Fx y0, ∃ s : ℂ, D.Tm x *ᵥ qv D i j w0 m 1 0 x = s • x)
    (h01 : ¬ ∀ x ∈ D.Fx y0, ∃ s : ℂ, D.Tm x *ᵥ qv D i j w0 m 0 1 x = s • x) :
    ∃ T : Fin 3 → S3, (∀ k, (T k).IsHomogeneous (D.h + 1)) ∧ (∀ w x, (fun s => eval (D.act w x) (T s)) = D.act w fun s => eval x (T s)) ∧
      (∀ x, (fun k => eval x (T k)) = 0 → x = 0) ∧ ∃ p : V3, p ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ (∀ k, eval p (T k) = s * p k) ∧
        ∃ u : V3, u ≠ 0 ∧ (Matrix.of fun i j => eval p (pderiv j (T i))) *ᵥ u = s • u := by
  set H := D.Fx y0 with hHd
  obtain ⟨u0, p0, hu0, hp0, hli, c, hc, hru, hrp, hrc⟩ := three_lines D hirr hy0 rfl
  obtain ⟨l1, l2, e1, e2, e3, e4⟩ := dual2 hli
  have hTmH : ∀ x ∈ H, ∀ a, D.Tm x *ᵥ a ∈ H := fun x hx a => Fx_le D hx (D.Tm_fixed x a)
  let Q : ℂ → ℂ → S3 := fun u v => om l1 l2 (Rp D i j w0 m u v)
  have hQh : ∀ u v, (Q u v).IsHomogeneous (D.h + 2) := fun u v => by
    have := om_hom l1 l2 (Rp_hom D hw u v); rwa [show 1 + (D.h + 1) = D.h + 2 by ring] at this
  have hQe : ∀ u v x, eval x (Q u v) = (l1 ⬝ᵥ x) * (l2 ⬝ᵥ (D.Tm x *ᵥ qv D i j w0 m u v x)) - (l2 ⬝ᵥ x) * (l1 ⬝ᵥ (D.Tm x *ᵥ qv D i j w0 m u v x)) := fun u v x => by
    simp only [Q]; rw [eval_om, eval_Rp]
  have hQr : ∀ u v x, (∀ a, ∃ s : ℂ, D.Tm x *ᵥ a = s • x) → eval x (Q u v) = 0 := fun u v x h => by
    obtain ⟨s, hs⟩ := h (qv D i j w0 m u v x)
    rw [hQe, hs, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  have hQl : ∀ u v, Q u v = C u * Q 1 0 + C v * Q 0 1 := fun u v => MvPolynomial.funext fun x => by
    have hq : qv D i j w0 m u v x = u • qv D i j w0 m 1 0 x + v • qv D i j w0 m 0 1 x := by
      funext k; simp only [qv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [map_add, map_mul, map_mul, eval_C, eval_C, hQe, hQe, hQe, hq, mulVec_add, mulVec_smul, mulVec_smul, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul]; ring
  have hnz : ∀ u v, (¬ ∀ x ∈ H, ∃ s : ℂ, D.Tm x *ᵥ qv D i j w0 m u v x = s • x) → line p0 u0 (Q u v) ≠ 0 := by
    intro u v hn hL
    have hall : ∀ x ∈ H, eval x (Q u v) = 0 := fun x hx => by
      obtain ⟨α, β, rfl⟩ := mem_plane hy0 hp0 hu0 hli hx
      by_cases hα : α = 0
      · rw [hα, zero_smul, zero_add, hsc (hQh u v), hQr u v u0 hru, mul_zero]
      · have h1 : α • p0 + β • u0 = α • (p0 + (β / α) • u0) := by rw [smul_add, smul_smul, mul_div_cancel₀ _ hα]
        rw [h1, hsc (hQh u v), ← eval_line, hL, Polynomial.eval_zero, mul_zero]
    have h1 : ∀ x ∈ H, x ≠ 0 → ∃ s : ℂ, D.Tm x *ᵥ qv D i j w0 m u v x = s • x := by
      intro x hx hx0
      have h2 := hall x hx
      rw [hQe] at h2
      obtain ⟨α, β, hαβ⟩ := mem_plane hy0 hp0 hu0 hli hx
      obtain ⟨α', β', h'⟩ := mem_plane hy0 hp0 hu0 hli (hTmH x hx (qv D i j w0 m u v x))
      rw [h', hαβ] at h2
      simp only [dotProduct_add, dotProduct_smul, e1, e2, e3, e4, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at h2
      refine par hx0 fun a b => ?_
      rw [h', hαβ]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (p0 a * u0 b - p0 b * u0 a) * h2
    refine hn fun x hx => ?_
    by_cases hx0 : x = 0
    · refine ⟨0, ?_⟩
      have h3 := congrFun (eval_Rp D i j w0 m u v x)
      rw [zero_smul]; funext k
      rw [← h3, hx0]
      have := hsc (Rp_hom D hw u v k) 0 (0 : V3)
      rw [smul_zero, zero_pow (by omega), zero_mul] at this; exact this
    · exact h1 x hx hx0
  have hdeg : ∀ u v, (line p0 u0 (Q u v)).natDegree ≤ D.h + 1 := fun u v => by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have h1 := line_coeff (hQh u v) p0 u0
    rcases Nat.lt_or_ge (D.h + 2) k with h | h
    · exact h1.1 k h
    · obtain rfl : k = D.h + 2 := by omega
      rw [h1.2]; exact hQr u v u0 hru
  have hz0 : (line p0 u0 (Q 1 0) * line p0 u0 (Q 0 1)).eval 0 = 0 := by
    rw [Polynomial.eval_mul, eval_line, zero_smul, add_zero, hQr 1 0 p0 hrp, zero_mul]
  have hzc : (line p0 u0 (Q 1 0) * line p0 u0 (Q 0 1)).eval c = 0 := by
    rw [Polynomial.eval_mul, eval_line, hQr 1 0 _ hrc, zero_mul]
  obtain ⟨u, v, hu, hv, hcase⟩ := pencil (hnz 1 0 h10) (hnz 0 1 h01) hc.symm hz0 hzc (hdeg 1 0) (hdeg 0 1)
  have hcomb : Polynomial.C u * line p0 u0 (Q 1 0) + Polynomial.C v * line p0 u0 (Q 0 1) = line p0 u0 (Q u v) := by
    rw [hQl u v, line_add, line_mul, line_mul, line_C, line_C]
  rw [hcomb] at hcase
  obtain ⟨γ, hγ⟩ := exists_system D hij hi hj hm hw hu hv (hgood u v hu hv)
  let T := TT D i j w0 m u v γ
  have hom : om l1 l2 T = Q u v := MvPolynomial.funext fun x => by
    rw [eval_om, hQe, eval_TT]
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
  have hTH : ∀ x ∈ H, (fun k => eval x (T k)) ∈ H := fun x hx => by
    simp only [T]; rw [eval_TT]; exact H.add_mem (hTmH x hx _) (H.smul_mem _ hx)
  have hfinal : ∃ p d : V3, p ∈ H ∧ d ∈ H ∧ LinearIndependent ℂ ![p, d] ∧ eval p (Q u v) = 0 ∧ (line p d (Q u v)).derivative.eval 0 = 0 := by
    rcases hcase with ⟨t, ht1, ht2⟩ | hk
    · refine ⟨p0 + t • u0, u0, H.add_mem hp0 (H.smul_mem t hu0), hu0, ?_, by rw [← eval_line]; exact ht1, ?_⟩
      · rw [LinearIndependent.pair_iff]; intro a b hab
        have h1 : a • p0 + (a * t + b) • u0 = 0 := by rw [← hab]; module
        have h2 := LinearIndependent.pair_iff.mp hli _ _ h1
        refine ⟨h2.1, ?_⟩; have := h2.2; rw [h2.1, zero_mul, zero_add] at this; exact this
      · rw [line_der] at ht2 ⊢; rw [zero_smul, add_zero]; exact ht2
    · obtain ⟨h1, h2⟩ := double_inf (hQh u v) p0 u0 hk
      exact ⟨u0, p0, hu0, hp0, LinearIndependent.pair_symm_iff.mp hli, h1, h2⟩
  obtain ⟨p, d, hp, hd, hpd, hz, hz'⟩ := hfinal
  rw [← hom] at hz hz'
  exact ⟨T, TT_hom D hw u v γ, TT_act D u v γ, hγ, p, (li_ne hpd).1,
    from_double D.h_pos.ne' (TT_hom D hw u v γ) hγ hy0 hTH hp0 hu0 hli e1 e2 e3 e4 hp hd hpd hz hz'⟩

end StrongParking.RankThree
