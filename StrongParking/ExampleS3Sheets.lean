/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.ExampleS3Labels

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The three sheets and their limits

A support file for Example 6.7 (file `ExampleS3Rotation.lean`). It has no statement of the paper. It proves that the lifts of
`ExampleS3Labels.lean` have the properties of the functions x_s of Section 6 (`IsSheet`), and computes their limits for t -> 0.
The proofs are in the head of `ExampleS3Rotation.lean`.
-/

open MvPolynomial Module Matrix Topology Filter

namespace StrongParking.ExampleS3

open ComplexParking ComplexParking.Printed ComplexParking.PLP8 NCL.Dat

/-! ## The behaviour for `Re w → ∞` -/
theorem neg_top : Tendsto (fun w : ℂ => -w) (comap Complex.re atTop) (comap Complex.re atBot) := by
  rw [tendsto_comap_iff]
  exact (tendsto_neg_atTop_atBot.comp tendsto_comap).congr fun w => by simp

theorem third_top : Tendsto (fun w : ℂ => Complex.exp (-(2 / 3 * w))) (comap Complex.re atTop) (𝓝 0) := by
  refine Complex.tendsto_exp_comap_re_atBot.comp ?_
  rw [tendsto_comap_iff]
  have h : Tendsto (fun w : ℂ => 2 / 3 * w.re) (comap Complex.re atTop) atTop := tendsto_comap.const_mul_atTop (by norm_num)
  refine (tendsto_neg_atTop_atBot.comp h).congr fun w => ?_
  change -(2 / 3 * w.re) = (-(2 / 3 * w)).re
  rw [Complex.neg_re, show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]

theorem tend_exp {G : ℂ → ℂ} (hG : DifferentiableAt ℂ G 0) (h0 : G 0 = 0) : Tendsto (fun w => Complex.exp (w / 3) * G (Complex.exp (-w))) (comap Complex.re atTop) (𝓝 0) := by
  have h1 : G =O[𝓝 0] fun x => x := by simpa [h0] using hG.isBigO_sub
  have h2 := h1.comp_tendsto (Complex.tendsto_exp_comap_re_atBot.comp neg_top)
  have h3 := (Asymptotics.isBigO_refl (fun w : ℂ => Complex.exp (w / 3)) (comap Complex.re atTop)).mul h2
  refine h3.trans_tendsto (third_top.congr fun w => ?_)
  change _ = Complex.exp (w / 3) * Complex.exp (-w)
  rw [← Complex.exp_add]; congr 1; ring

theorem dif1 (α : ℂ) : DifferentiableAt ℂ (fun q : ℂ => (1 - q) ^ α) 0 :=
  (differentiableAt_const _ |>.sub differentiableAt_id).cpow (differentiableAt_const _) (by simp)

/-! ## The sheets -/
theorem st_one (j : ℤ) : st 1 j = 2 * Real.pi * j := by simp [st]

theorem x0_sheet : IsSheet (fD 3) 1 3 (cD 3) vv 1 (fun _ => 1) ![0, 0] x0 where
  per_a j := by simp
  an1 w _ := x0_an w
  an2 w _ := x0_an w
  an3 j w _ _ := by simpa [ComplexParking.mat_one] using x0_an w
  per := x0_per
  lift w _ := x0_lift w
  asym := by simpa [x0] using tendsto_const_nhds

theorem x1_sheet : IsSheet (fD 3) 1 3 (cD 3) vv 1 (fun _ => cD 3) ![0, -1] x1 where
  per_a j := by simp
  an1 w h := x1_an (slit_of (Or.inr fun j => by rw [← st_one]; exact h j))
  an2 w h := x1_an (slit_of (Or.inl h))
  an3 j w hw h := by
    rw [st_one] at hw ⊢
    have hy : Complex.exp (-w) - 1 ∈ Complex.slitPlane := Or.inl (cut_near hw h).self_of_nhds.1
    have ha : AnalyticAt ℂ (fun u => (Complex.exp (u / 3) * ((Complex.exp (-u) - 1) ^ (1 / 3 : ℂ) * Complex.exp (-(Real.pi * Complex.I) * (1 / 3)))) • vv) w :=
      ((an_exp3 w).mul ((((an_expn w).sub analyticAt_const).cpow analyticAt_const hy).mul analyticAt_const)).smul analyticAt_const
    refine ha.congr ?_
    filter_upwards [cut_near hw h] with u hu
    by_cases h1 : u.im < 2 * Real.pi * j
    · rw [ite_eq_left h1, x1, ← neg_sub (Complex.exp (-u)) 1, pow_below (hu.2.1 h1)]
    · rw [ite_eq_right h1, x1, ← neg_sub (Complex.exp (-u)) 1, pow_above (hu.2.2.1 h1) hu.1, mulVec_smul, vv_eig, smul_smul]
      congr 1
      have : Complex.exp (-(Real.pi * Complex.I) * (1 / 3)) = Complex.exp (Real.pi * Complex.I * (1 / 3)) * (ze 3)⁻¹ := by
        rw [PLP8.ze, ← Complex.exp_neg, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [this]; ring
  per := x1_per
  lift w _ := x1_lift w
  asym := by
    have h := tend_exp (G := fun q => (1 - q) ^ (1 / 3 : ℂ) - 1) ((dif1 _).sub_const _) (by simp)
    have h2 := h.smul_const vv
    rw [zero_smul] at h2
    refine h2.congr fun w => ?_
    rw [x1, ← sub_smul]; congr 1; push_cast; ring

/-- `s_l` moves the lift with one square root to the lift with the other square root -/
theorem jump {u ρ : ℂ} {j l : ℤ} (hj : |u.im - 2 * Real.pi * j| < Real.pi) (hρ : ρ ^ 2 = Complex.exp (-u) - 1) (h1 : 0 < (1 - Complex.I * ρ).re) (h2 : 0 < (1 + Complex.I * ρ).re) :
    mat (sD 3 (l + 1 - 2 * j)) *ᵥ ![zf u (Complex.I * ρ), a0 * ze 3 ^ l / zf u (Complex.I * ρ)] = ![zf u (-(Complex.I * ρ)), a0 * ze 3 ^ l / zf u (-(Complex.I * ρ))] := by
  have hm := zf_mul hj hρ h1 h2
  have h1' : 0 < (1 + -(Complex.I * ρ)).re := by rwa [← sub_eq_add_neg]
  have n1 := zf_ne (w := u) h2
  have n2 := zf_ne (w := u) h1'
  have hz := ze_ne 3
  have hz1 := zpow_ne_zero (l + 1 - 2 * j) hz
  have e : ze 3 ^ (l + 1 - 2 * j) * ze 3 ^ (2 * j - 1) = ze 3 ^ l := by rw [← zpow_add₀ hz]; congr 1; ring
  rw [sD_vec]
  congr 1
  · rw [inv_mul_eq_iff_eq_mul₀ hz1, div_eq_iff n1]
    linear_combination -(ze 3 ^ (l + 1 - 2 * j)) * hm - a0 * e
  · congr 1
    rw [eq_div_iff n2]
    linear_combination ze 3 ^ (l + 1 - 2 * j) * hm + a0 * e

theorem x2_sheet (l : ℤ) : IsSheet (fD 3) 1 3 (cD 3) vv 1 (fun j => sD 3 (l + 1 - 2 * j)) ![a0 * ze 3 ^ l, -1 / 2] (x2 l) where
  per_a j := by
    have := cs (m := 3) (l + 1 - 2 * (j + 1))
    rw [show l + 1 - 2 * (j + 1) + 2 = l + 1 - 2 * j by ring] at this
    rw [← this]; push_cast; group
  an1 w h := x2_an (slit_of (Or.inr fun j => by rw [← st_one]; exact h j))
  an2 w h := x2_an (slit_of (Or.inl h))
  an3 j w hw h := by
    rw [st_one] at hw ⊢
    have hn := (cut_near hw h).self_of_nhds
    have hy : Complex.exp (-w) - 1 ∈ Complex.slitPlane := Or.inl hn.1
    have hr : AnalyticAt ℂ (fun u => -(Complex.I * (Complex.exp (-u) - 1) ^ (1 / 2 : ℂ))) w := (analyticAt_const.mul (((an_expn w).sub analyticAt_const).cpow analyticAt_const hy)).neg
    have h0 : 0 < (1 + -(Complex.I * (Complex.exp (-w) - 1) ^ (1 / 2 : ℂ))).re := by rw [← sub_eq_add_neg]; exact hn.2.2.2.2.1
    have hd : AnalyticAt ℂ (fun u => a0 * ze 3 ^ l / zf u (-(Complex.I * (Complex.exp (-u) - 1) ^ (1 / 2 : ℂ)))) w := analyticAt_const.div (zf_an hr h0) (zf_ne h0)
    have ha := an_vec (zf_an hr h0) hd
    refine ha.congr ?_
    filter_upwards [cut_near hw h] with u hu
    by_cases h1 : u.im < 2 * Real.pi * j
    · rw [ite_eq_left h1, x2, rr_below (hu.2.1 h1)]
    · rw [ite_eq_right h1, x2, rr_above (hu.2.2.1 h1) hu.1, jump hu.2.2.2.1 (cpow_half_sq _) hu.2.2.2.2.1 hu.2.2.2.2.2]
  per := x2_per l
  lift w _ := x2_lift l w
  asym := by
    have hd : DifferentiableAt ℂ (fun q : ℂ => ((1 + (1 - q) ^ (1 / 2 : ℂ)) / 2) ^ (2 / 3 : ℂ)) 0 :=
      (((dif1 _).const_add _).div_const _).cpow (differentiableAt_const _) (by simp)
    have h := (tend_exp (G := fun q => ((1 + (1 - q) ^ (1 / 2 : ℂ)) / 2) ^ (2 / 3 : ℂ) - 1) (hd.sub_const _) (by simp)).const_mul cc
    rw [mul_zero] at h
    have h' : Tendsto (fun w => zf w (rr w) - Complex.exp (w / 3) * cc) (comap Complex.re atTop) (𝓝 0) := h.congr fun w => by rw [zf, rr]; ring
    have h3 : Tendsto (fun w => a0 * ze 3 ^ l / zf w (rr w)) (comap Complex.re atTop) (𝓝 0) := by
      have e1 : Tendsto (fun w : ℂ => Complex.exp (-(w / 3))) (comap Complex.re atTop) (𝓝 0) := by
        refine Complex.tendsto_exp_comap_re_atBot.comp ?_
        rw [tendsto_comap_iff]
        have h : Tendsto (fun w : ℂ => 1 / 3 * w.re) (comap Complex.re atTop) atTop := tendsto_comap.const_mul_atTop (by norm_num)
        refine (tendsto_neg_atTop_atBot.comp h).congr fun w => ?_
        change -(1 / 3 * w.re) = (-(w / 3)).re
        rw [Complex.neg_re, show w / 3 = ((1 / 3 : ℝ) : ℂ) * w by push_cast; ring, Complex.re_ofReal_mul]
      have e2 : Tendsto (fun w => ((1 + (1 - Complex.exp (-w)) ^ (1 / 2 : ℂ)) / 2) ^ (2 / 3 : ℂ)) (comap Complex.re atTop) (𝓝 1) := by
        have := hd.continuousAt.tendsto.comp (Complex.tendsto_exp_comap_re_atBot.comp neg_top)
        have e : ((1 + (1 - (0 : ℂ)) ^ (1 / 2 : ℂ)) / 2) ^ (2 / 3 : ℂ) = 1 := by norm_num
        rw [e] at this; exact this
      have e3 := (e1.mul (e2.inv₀ one_ne_zero)).const_mul (a0 * ze 3 ^ l * cc⁻¹)
      rw [zero_mul, mul_zero] at e3
      refine e3.congr fun w => ?_
      rw [zf, rr, Complex.exp_neg, div_eq_mul_inv (a0 * ze 3 ^ l), _root_.mul_inv, _root_.mul_inv]; ring
    rw [tendsto_pi_nhds]
    intro i; fin_cases i
    · refine h'.congr fun w => ?_
      simp [x2, vv]
    · refine h3.congr fun w => ?_
      simp [x2, vv]

/-! ## The limits `P_s` -/
theorem le_eq : le (st 1 0) (st 1 (0 + 1)) = comap Complex.re atBot ⊓ 𝓟 {u : ℂ | 0 < u.im ∧ u.im < 2 * Real.pi} := by
  rw [le, NCL.strip, st_one, st_one]; simp

theorem ev_le : ∀ᶠ w in le (st 1 0) (st 1 (0 + 1)), w.re < 0 ∧ 0 < w.im ∧ w.im < 2 * Real.pi := by
  rw [le_eq]
  have h1 : ∀ᶠ w in comap Complex.re atBot ⊓ 𝓟 {u : ℂ | 0 < u.im ∧ u.im < 2 * Real.pi}, w.re < 0 := (tendsto_comap.mono_left inf_le_left).eventually (eventually_lt_atBot 0)
  have h2 : ∀ᶠ w in comap Complex.re atBot ⊓ 𝓟 {u : ℂ | 0 < u.im ∧ u.im < 2 * Real.pi}, w ∈ {u : ℂ | 0 < u.im ∧ u.im < 2 * Real.pi} := eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)
  filter_upwards [h1, h2] with w h1 h2 using ⟨h1, h2⟩

/-- `e^(aw) → 0` for `a > 0`, `Re w → -∞` -/
theorem exp_le {a : ℝ} (ha : 0 < a) : Tendsto (fun w : ℂ => Complex.exp (a * w)) (le (st 1 0) (st 1 (0 + 1))) (𝓝 0) := by
  refine Complex.tendsto_exp_comap_re_atBot.comp ?_
  rw [tendsto_comap_iff, le_eq]
  have h : Tendsto (fun w : ℂ => a * w.re) (comap Complex.re atBot ⊓ 𝓟 {u : ℂ | 0 < u.im ∧ u.im < 2 * Real.pi}) atBot := (tendsto_comap.mono_left inf_le_left).const_mul_atBot ha
  exact h.congr fun w => by simp

theorem exp_le1 : Tendsto (fun w : ℂ => Complex.exp w) (le (st 1 0) (st 1 (0 + 1))) (𝓝 0) := by
  simpa using exp_le one_pos

/-- the argument of `1 - e^(-w)` for `0 < Im w < 2π` and `Re w < 0` -/
theorem log_low {w : ℂ} (h0 : w.re < 0) (h1 : 0 < w.im) (h2 : w.im < 2 * Real.pi) :
    Complex.log (1 - Complex.exp (-w)) = Real.pi * Complex.I - w + Complex.log (1 - Complex.exp w) := by
  have hre : 0 < (1 - Complex.exp w).re := by
    have h3 : (Complex.exp w).re ≤ ‖Complex.exp w‖ := Complex.re_le_norm _
    rw [Complex.norm_exp] at h3
    have : Real.exp w.re < 1 := Real.exp_lt_one_iff.mpr h0
    simp only [Complex.sub_re, Complex.one_re]; linarith
  have hne : 1 - Complex.exp w ≠ 0 := fun h => by rw [h] at hre; simp at hre
  have him : (1 - Complex.exp w).im = -(Real.exp w.re * Real.sin w.im) := by rw [Complex.sub_im, Complex.one_im, Complex.exp_im]; ring
  have hab := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))
  have im1 : (Real.pi * Complex.I - w).im = Real.pi - w.im := by simp
  have hl : Complex.log (Complex.exp (Real.pi * Complex.I - w)) = Real.pi * Complex.I - w := Complex.log_exp (by rw [im1]; linarith) (by rw [im1]; linarith)
  have ha : Complex.arg (Complex.exp (Real.pi * Complex.I - w)) = Real.pi - w.im := by rw [← Complex.log_im, hl, im1]
  have hE := Real.exp_pos w.re
  have e : 1 - Complex.exp (-w) = Complex.exp (Real.pi * Complex.I - w) * (1 - Complex.exp w) := by
    rw [Complex.exp_sub, Complex.exp_pi_mul_I, Complex.exp_neg]
    have := Complex.exp_ne_zero w
    field_simp; ring
  rw [e, Complex.log_mul (Complex.exp_ne_zero _) hne, hl]
  rw [ha]
  rcases lt_or_ge w.im Real.pi with h | h
  · have h4 : Complex.arg (1 - Complex.exp w) < 0 := Complex.arg_neg_iff.mpr (by rw [him]; have := mul_pos hE (Real.sin_pos_of_pos_of_lt_pi h1 h); linarith)
    constructor <;> linarith
  · have h4 : 0 ≤ Complex.arg (1 - Complex.exp w) := Complex.arg_nonneg_iff.mpr (by
      rw [him]
      have h5 : 0 ≤ Real.sin (w.im - Real.pi) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at h5
      have := mul_nonneg hE.le h5; linarith)
    constructor <;> linarith

theorem one_sub_ne {w : ℂ} (h0 : w.re < 0) : 1 - Complex.exp (-w) ≠ 0 := fun h => by
  have h1 : ‖Complex.exp (-w)‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
  rw [Complex.norm_exp, Real.exp_eq_one_iff, Complex.neg_re] at h1; linarith

theorem pow_low {w : ℂ} (h0 : w.re < 0) (h1 : 0 < w.im) (h2 : w.im < 2 * Real.pi) (α : ℂ) :
    (1 - Complex.exp (-w)) ^ α = Complex.exp ((Real.pi * Complex.I - w) * α) * (1 - Complex.exp w) ^ α := by
  have hne : 1 - Complex.exp w ≠ 0 := by have := one_sub_ne (w := w) h0; intro h; apply this; rw [Complex.exp_neg, ← sub_eq_zero.mp h]; simp
  rw [Complex.cpow_def_of_ne_zero (one_sub_ne h0), Complex.cpow_def_of_ne_zero hne, log_low h0 h1 h2, ← Complex.exp_add]; congr 1; ring

theorem pow_lim (α : ℂ) : Tendsto (fun w : ℂ => (1 - Complex.exp w) ^ α) (le (st 1 0) (st 1 (0 + 1))) (𝓝 1) := by
  have := (dif1 α).continuousAt.tendsto.comp exp_le1
  rw [sub_zero, Complex.one_cpow] at this; exact this

theorem x0_lim : Tendsto x0 (le (st 1 0) (st 1 (0 + 1))) (𝓝 0) := by
  have h := (exp_le (show (0 : ℝ) < 1 / 3 by norm_num)).smul_const vv
  rw [zero_smul] at h
  exact h.congr fun w => by rw [x0]; congr 2; push_cast; ring

theorem cc_inv : Complex.exp (Real.pi * Complex.I / 3) * cc = 1 := by rw [cc, ← Complex.exp_add]; simp

theorem x1_lim : Tendsto x1 (le (st 1 0) (st 1 (0 + 1))) (𝓝 ![1, 0]) := by
  have h := ((pow_lim (1 / 3)).const_mul (Complex.exp (Real.pi * Complex.I / 3))).smul_const vv
  have e : (Complex.exp (Real.pi * Complex.I / 3) * 1) • vv = ![1, 0] := by
    funext i; fin_cases i
    · simpa [vv] using cc_inv
    · simp [vv]
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [ev_le] with w hw
  rw [x1, pow_low hw.1 hw.2.1 hw.2.2, ← mul_assoc, ← Complex.exp_add]; congr 3; ring_nf

theorem b0_exp : b0 = Complex.exp (-(2 / 3 * Real.log 2 : ℂ)) := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [b0, Real.rpow_def_of_pos (by norm_num), Complex.ofReal_exp, h4]; congr 1; push_cast; ring

theorem b0_ne : b0 ≠ 0 := by rw [b0_exp]; exact Complex.exp_ne_zero _

theorem zf_lim : Tendsto (fun w => zf w (rr w)) (le (st 1 0) (st 1 (0 + 1))) (𝓝 b0) := by
  have hY : Tendsto (fun w : ℂ => Complex.exp (w / 2 - Real.pi / 2 * Complex.I) + (1 - Complex.exp w) ^ (1 / 2 : ℂ)) (le (st 1 0) (st 1 (0 + 1))) (𝓝 1) := by
    have h1 := (exp_le (show (0 : ℝ) < 1 / 2 by norm_num)).mul_const (Complex.exp (-(Real.pi / 2 * Complex.I)))
    rw [zero_mul] at h1
    have h2 := h1.add (pow_lim (1 / 2))
    rw [zero_add (1 : ℂ)] at h2
    refine h2.congr fun w => ?_
    rw [← Complex.exp_add]; congr 2; push_cast; ring
  have hc : ContinuousAt (fun y : ℂ => y ^ (2 / 3 : ℂ)) 1 := continuousAt_id.cpow continuousAt_const (Or.inl (by simp))
  have h := (hc.tendsto.comp hY).const_mul b0
  rw [Complex.one_cpow, mul_one] at h
  refine h.congr' ?_
  have hre : ∀ᶠ w : ℂ in le (st 1 0) (st 1 (0 + 1)), 0 < (Complex.exp (w / 2 - Real.pi / 2 * Complex.I) + (1 - Complex.exp w) ^ (1 / 2 : ℂ)).re :=
    ((Complex.continuous_re.tendsto _).comp hY).eventually (lt_mem_nhds (by simp))
  filter_upwards [ev_le, hre] with w hw hY0
  set Y := Complex.exp (w / 2 - Real.pi / 2 * Complex.I) + (1 - Complex.exp w) ^ (1 / 2 : ℂ) with hYd
  have hYn : Y ≠ 0 := fun h => by rw [h] at hY0; simp at hY0
  have hab := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hY0))
  have e : (1 + rr w) / 2 = Complex.exp (Real.pi / 2 * Complex.I - w / 2 - Real.log 2) * Y := by
    rw [rr, pow_low hw.1 hw.2.1 hw.2.2, hYd, mul_add, ← Complex.exp_add, show Real.pi / 2 * Complex.I - w / 2 - Real.log 2 + (w / 2 - Real.pi / 2 * Complex.I) = -(Real.log 2 : ℂ) by ring,
      show Real.pi / 2 * Complex.I - w / 2 - Real.log 2 = (Real.pi * Complex.I - w) * (1 / 2) + -(Real.log 2 : ℂ) by ring, Complex.exp_add, Complex.exp_neg (Real.log 2 : ℂ), ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    push_cast; ring
  have him : (Real.pi / 2 * Complex.I - w / 2 - Real.log 2 : ℂ).im = Real.pi / 2 - w.im / 2 := by
    rw [Complex.sub_im, Complex.ofReal_im, Complex.sub_im, show (Real.pi / 2 * Complex.I : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.im_ofReal_mul, Complex.I_im,
      show w / 2 = ((1 / 2 : ℝ) : ℂ) * w by push_cast; ring, Complex.im_ofReal_mul]; ring
  have hl : Complex.log (Complex.exp (Real.pi / 2 * Complex.I - w / 2 - Real.log 2)) = Real.pi / 2 * Complex.I - w / 2 - Real.log 2 :=
    Complex.log_exp (by rw [him]; linarith [hw.2.1, hw.2.2, Real.pi_pos]) (by rw [him]; linarith [hw.2.1, hw.2.2, Real.pi_pos])
  have ha : Complex.arg (Complex.exp (Real.pi / 2 * Complex.I - w / 2 - Real.log 2)) = Real.pi / 2 - w.im / 2 := by rw [← Complex.log_im, hl, him]
  change b0 * Y ^ (2 / 3 : ℂ) = _
  rw [zf, e, Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hYn), Complex.log_mul (Complex.exp_ne_zero _) hYn, hl, Complex.cpow_def_of_ne_zero hYn, b0_exp]
  · have h5 : cc * Complex.exp (Real.pi * Complex.I / 3) = 1 := by rw [mul_comm]; exact cc_inv
    have h6 : Complex.exp (w / 3) * Complex.exp ((Real.pi / 2 * Complex.I - w / 2 - Real.log 2 + Complex.log Y) * (2 / 3)) =
        Complex.exp (Real.pi * Complex.I / 3) * (Complex.exp (-(2 / 3 * Real.log 2)) * Complex.exp (Complex.log Y * (2 / 3))) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    linear_combination -(cc * h6) - Complex.exp (-(2 / 3 * Real.log 2)) * Complex.exp (Complex.log Y * (2 / 3)) * h5
  · rw [ha]; constructor <;> linarith [hw.2.1, hw.2.2, Real.pi_pos]

theorem x2_lim (l : ℤ) : Tendsto (x2 l) (le (st 1 0) (st 1 (0 + 1))) (𝓝 (b0 • ![1, ze 3 ^ l])) := by
  have h2 : Tendsto (fun w => a0 * ze 3 ^ l / zf w (rr w)) (le (st 1 0) (st 1 (0 + 1))) (𝓝 (a0 * ze 3 ^ l / b0)) := tendsto_const_nhds.div zf_lim b0_ne
  rw [tendsto_pi_nhds]
  intro i; fin_cases i
  · simpa [x2] using zf_lim
  · have e : a0 * ze 3 ^ l / b0 = b0 * ze 3 ^ l := by rw [← b0_sq, div_eq_iff b0_ne]; ring
    rw [e] at h2
    simpa [x2] using h2

end StrongParking.ExampleS3
