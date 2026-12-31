/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.ExampleS3

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The lifts for the five points of Example 5.10

A support file for Example 6.7 (file `ExampleS3Rotation.lean`). It has no statement of the paper. It defines the functions `x0`, `x1`, `x2`
of w (t = e^w) that lie over s + t e_2 for the five points s, and proves that they are lifts, that they are holomorphic off the cuts, and what
happens on the cuts. The proofs are in the head of `ExampleS3Rotation.lean`.
-/

open MvPolynomial Module Matrix Topology Filter

namespace StrongParking.ExampleS3

open ComplexParking ComplexParking.Printed ComplexParking.PLP8

/-! ## Elementary facts on square roots and powers -/
theorem log_neg_pos {y : ℂ} (h : 0 < y.im) : Complex.log (-y) = Complex.log y - Real.pi * Complex.I := by
  rw [Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_sub_pi_of_im_pos h]; push_cast; ring

theorem log_neg_le {y : ℂ} (h : y.im ≤ 0) (h' : 0 < y.re) : Complex.log (-y) = Complex.log y + Real.pi * Complex.I := by
  have : Complex.arg (-y) = Complex.arg y + Real.pi := by
    rcases h.lt_or_eq with h | h
    · exact Complex.arg_neg_eq_arg_add_pi_of_im_neg h
    · have : y = (y.re : ℂ) := Complex.ext rfl (by simp [h])
      rw [this, Complex.arg_ofReal_of_nonneg h'.le, ← Complex.ofReal_neg, Complex.arg_ofReal_of_neg (by linarith), zero_add]
  rw [Complex.log, Complex.log, norm_neg, this]; push_cast; ring

/-- the principal square root of `1 - e^(-w)` -/
noncomputable def rr (w : ℂ) : ℂ := (1 - Complex.exp (-w)) ^ (1 / 2 : ℂ)

theorem cpow_half_sq (x : ℂ) : (x ^ (1 / 2 : ℂ)) ^ 2 = x := by
  rw [← Complex.cpow_nat_mul]; norm_num

theorem rr_sq (w : ℂ) : rr w ^ 2 = 1 - Complex.exp (-w) := cpow_half_sq _

theorem half_re (x : ℂ) : 0 ≤ (x ^ (1 / 2 : ℂ)).re := by
  by_cases hx : x = 0
  · rw [hx, Complex.zero_cpow (by norm_num)]; simp
  · rw [Complex.cpow_def_of_ne_zero hx, Complex.exp_re]
    refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ?_)
    have h1 : (Complex.log x * (1 / 2)).im = Complex.arg x / 2 := by
      rw [show Complex.log x * (1 / 2) = Complex.log x * ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.im_mul_ofReal, Complex.log_im]; ring
    rw [h1]
    constructor <;> linarith [Complex.neg_pi_lt_arg x, Complex.arg_le_pi x]

theorem one_rr_re (w : ℂ) : 1 ≤ (1 + rr w).re := by
  have := half_re (1 - Complex.exp (-w)); simp only [Complex.add_re, Complex.one_re]; unfold rr; linarith

/-- `C = e^(-πi/3)` -/
noncomputable def cc : ℂ := Complex.exp (-(Real.pi * Complex.I / 3))

theorem cc_ne : cc ≠ 0 := Complex.exp_ne_zero _

theorem cc_sq : cc ^ 2 = (ze 3)⁻¹ := by
  rw [cc, ze, ← Complex.exp_neg, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem cc_cube : cc ^ 3 = -1 := by
  rw [cc, ← Complex.exp_nat_mul, show ((3 : ℕ) : ℂ) * -(Real.pi * Complex.I / 3) = -(Real.pi * Complex.I) by push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

/-- `z` as a function of `w` (`t = e^w`) and of the square root `r` of `1 - e^(-w)` -/
noncomputable def zf (w r : ℂ) : ℂ := cc * Complex.exp (w / 3) * ((1 + r) / 2) ^ (2 / 3 : ℂ)

theorem half_ne {r : ℂ} (h : 0 < (1 + r).re) : (1 + r) / 2 ≠ 0 := fun h0 => by
  have : 1 + r = 0 := by linear_combination 2 * h0
  rw [this] at h; simp at h

theorem half_slit {r : ℂ} (h : 0 < (1 + r).re) : (1 + r) / 2 ∈ Complex.slitPlane := by
  left
  rw [show (1 + r) / 2 = ((1 / 2 : ℝ) : ℂ) * (1 + r) by push_cast; ring, Complex.re_ofReal_mul]; linarith

theorem zf_ne {w r : ℂ} (h : 0 < (1 + r).re) : zf w r ≠ 0 :=
  mul_ne_zero (mul_ne_zero cc_ne (Complex.exp_ne_zero _)) (by rw [Complex.cpow_def_of_ne_zero (half_ne h)]; exact Complex.exp_ne_zero _)

theorem two_thirds_cube (x : ℂ) : (x ^ (2 / 3 : ℂ)) ^ 3 = x ^ 2 := by
  rw [← Complex.cpow_nat_mul]; norm_num

theorem zf_cube (w r : ℂ) : zf w r ^ 3 = -(Complex.exp w * ((1 + r) / 2) ^ 2) := by
  rw [zf, mul_pow, mul_pow, cc_cube, two_thirds_cube, ← Complex.exp_nat_mul, show ((3 : ℕ) : ℂ) * (w / 3) = w by push_cast; ring]; ring

/-! ## The three lifts -/
/-- the vector `v = (e^(-πi/3), 0)` -/
noncomputable def vv : Fin 2 → ℂ := ![cc, 0]

theorem vv_eig : mat (cD 3) *ᵥ vv = (ze 3)⁻¹ • vv := by rw [vv, cD_vec]; simp

theorem vv_inv : mat (cD 3)⁻¹ *ᵥ vv = ze 3 • vv := by
  have h : mat (cD 3)⁻¹ *ᵥ (mat (cD 3) *ᵥ vv) = vv := by rw [← mat_mulVec, inv_mul_cancel, ComplexParking.mat_one, one_mulVec]
  rw [vv_eig, mulVec_smul] at h
  rw [← h, smul_smul, mul_inv_cancel₀ (ze_ne 3), one_smul, h]

theorem cinv_vec (z w : ℂ) : mat (cD 3)⁻¹ *ᵥ ![z, w] = ![ze 3 * z, (ze 3)⁻¹ * w] := by
  have h : mat (cD 3)⁻¹ *ᵥ (mat (cD 3) *ᵥ ![ze 3 * z, (ze 3)⁻¹ * w]) = ![ze 3 * z, (ze 3)⁻¹ * w] := by rw [← mat_mulVec, inv_mul_cancel, ComplexParking.mat_one, one_mulVec]
  rw [cD_vec, inv_mul_cancel_left₀ (ze_ne 3), mul_inv_cancel_left₀ (ze_ne 3)] at h; exact h

theorem Pm_vv : Pm (fD 3) vv = en 1 := by
  rw [vv, Pm_eq, cc_cube]; funext i; fin_cases i <;> simp [en]

/-- the lift for `s = 0` -/
noncomputable def x0 (w : ℂ) : Fin 2 → ℂ := Complex.exp (w / 3) • vv

/-- the lift for `s = (0, -1)` -/
noncomputable def x1 (w : ℂ) : Fin 2 → ℂ := (Complex.exp (w / 3) * (1 - Complex.exp (-w)) ^ (1 / 3 : ℂ)) • vv

/-- the lift for `s = (4^(-2/3) ζ^l, -1/2)` -/
noncomputable def x2 (l : ℤ) (w : ℂ) : Fin 2 → ℂ := ![zf w (rr w), a0 * ze 3 ^ l / zf w (rr w)]

theorem exp_third (w : ℂ) : Complex.exp ((w + 2 * Real.pi * Complex.I) / 3) = ze 3 * Complex.exp (w / 3) := by
  rw [ze, ← Complex.exp_add]; congr 1; push_cast; ring

theorem exp_neg_per (w : ℂ) : Complex.exp (-(w + 2 * Real.pi * Complex.I)) = Complex.exp (-w) := by
  rw [neg_add, ← sub_eq_add_neg, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

theorem x0_per (w : ℂ) : x0 (w + 2 * Real.pi * Complex.I) = mat (cD 3)⁻¹ *ᵥ x0 w := by
  rw [x0, x0, mulVec_smul, vv_inv, exp_third, smul_smul, mul_comm]

theorem x1_per (w : ℂ) : x1 (w + 2 * Real.pi * Complex.I) = mat (cD 3)⁻¹ *ᵥ x1 w := by
  rw [x1, x1, mulVec_smul, vv_inv, exp_third, exp_neg_per, smul_smul]; congr 1; ring

theorem zf_per (w r : ℂ) : zf (w + 2 * Real.pi * Complex.I) r = ze 3 * zf w r := by rw [zf, zf, exp_third]; ring

theorem x2_per (l : ℤ) (w : ℂ) : x2 l (w + 2 * Real.pi * Complex.I) = mat (cD 3)⁻¹ *ᵥ x2 l w := by
  have : rr (w + 2 * Real.pi * Complex.I) = rr w := by rw [rr, rr, exp_neg_per]
  rw [x2, x2, cinv_vec, this, zf_per]; congr 2
  rw [mul_comm (ze 3), ← div_div, div_eq_inv_mul _ (ze 3)]

theorem x0_lift (w : ℂ) : Pm (fD 3) (x0 w) = ![0, 0] + Complex.exp w • en 1 := by
  have : x0 w = ![Complex.exp (w / 3) * cc, 0] := by rw [x0, vv]; simp
  rw [this, Pm_eq, mul_pow, cc_cube, ← Complex.exp_nat_mul, show ((3 : ℕ) : ℂ) * (w / 3) = w by push_cast; ring]
  funext i; fin_cases i <;> simp [en]

theorem x1_lift (w : ℂ) : Pm (fD 3) (x1 w) = ![0, -1] + Complex.exp w • en 1 := by
  have h : x1 w = ![Complex.exp (w / 3) * (1 - Complex.exp (-w)) ^ (1 / 3 : ℂ) * cc, 0] := by rw [x1, vv]; simp
  have h1 : ((1 - Complex.exp (-w)) ^ (1 / 3 : ℂ)) ^ 3 = 1 - Complex.exp (-w) := by rw [← Complex.cpow_nat_mul]; norm_num
  have h2 : Complex.exp w * Complex.exp (-w) = 1 := by rw [← Complex.exp_add]; simp
  rw [h, Pm_eq, mul_pow, mul_pow, cc_cube, h1, ← Complex.exp_nat_mul, show ((3 : ℕ) : ℂ) * (w / 3) = w by push_cast; ring]
  funext i; fin_cases i
  · simp [en]
  · simp [en]; linear_combination -h2

theorem a0_zl (l : ℤ) : (a0 * ze 3 ^ l) ^ 3 = 1 / 16 := by rw [mul_pow, ze_zpow, mul_one]; linear_combination a0_cube / 16

theorem x2_lift (l : ℤ) (w : ℂ) : Pm (fD 3) (x2 l w) = ![a0 * ze 3 ^ l, -1 / 2] + Complex.exp w • en 1 := by
  have hr : 0 < (1 + rr w).re := by linarith [one_rr_re w]
  have h0 := zf_ne (w := w) hr
  have h1 : 1 + rr w ≠ 0 := fun h => by rw [h] at hr; simp at hr
  have hE := Complex.exp_ne_zero w
  have h2 : Complex.exp w * Complex.exp (-w) = 1 := by rw [← Complex.exp_add]; simp
  have h3 := rr_sq w
  rw [x2, Pm_eq, div_pow, a0_zl, zf_cube]
  funext i; fin_cases i
  · simp [en, mul_div_cancel₀ _ h0]
  · have h4 : (1 / 16 : ℂ) / -(Complex.exp w * ((1 + rr w) / 2) ^ 2) = -(Complex.exp w * ((1 - rr w) / 2) ^ 2) := by
      rw [div_eq_iff (neg_ne_zero.mpr (mul_ne_zero hE (pow_ne_zero 2 (div_ne_zero h1 two_ne_zero))))]
      have h5 : Complex.exp w * (1 - rr w ^ 2) = 1 := by rw [h3]; linear_combination h2
      linear_combination (-(Complex.exp w * (1 - rr w ^ 2)) - 1) / 16 * h5
    change -(-(Complex.exp w * ((1 + rr w) / 2) ^ 2) + (1 / 16 : ℂ) / -(Complex.exp w * ((1 + rr w) / 2) ^ 2)) = -1 / 2 + Complex.exp w * (en 1 : Fin 2 → ℂ) 1
    rw [h4]; simp only [en, Pi.single_eq_same]
    linear_combination Complex.exp w / 2 * h3 - h2 / 2

/-! ## Analyticity -/
theorem slit_of {w : ℂ} (h : 0 < w.re ∨ ∀ j : ℤ, w.im ≠ 2 * Real.pi * j) : 1 - Complex.exp (-w) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases h with h | h
  · left
    have h1 : (Complex.exp (-w)).re ≤ ‖Complex.exp (-w)‖ := Complex.re_le_norm _
    rw [Complex.norm_exp] at h1
    have : Real.exp (-w).re < 1 := Real.exp_lt_one_iff.mpr (by simpa using h)
    simp only [Complex.sub_re, Complex.one_re]; linarith
  · by_cases h1 : Real.sin w.im = 0
    · left
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h1
      have hodd : Odd n := by
        rcases Int.even_or_odd n with ⟨j, hj⟩ | h2
        · exact absurd (by rw [← hn, hj]; push_cast; ring) (h j)
        · exact h2
      rw [Complex.sub_re, Complex.one_re, Complex.exp_re, Complex.neg_im, Real.cos_neg, ← hn, Real.cos_int_mul_pi, hodd.neg_one_zpow]
      have := Real.exp_pos (-w).re; linarith
    · right
      rw [Complex.sub_im, Complex.one_im, Complex.exp_im, Complex.neg_im, Real.sin_neg]
      simp [h1]

theorem an_vec {f g : ℂ → ℂ} {w : ℂ} (hf : AnalyticAt ℂ f w) (hg : AnalyticAt ℂ g w) : AnalyticAt ℂ (fun u => ![f u, g u]) w := by
  rw [analyticAt_pi_iff]; intro i; fin_cases i
  · exact hf
  · exact hg

theorem an_expn (w : ℂ) : AnalyticAt ℂ (fun u : ℂ => Complex.exp (-u)) w := (analyticAt_id.neg).cexp

theorem an_exp3 (w : ℂ) : AnalyticAt ℂ (fun u : ℂ => Complex.exp (u / 3)) w := (analyticAt_id.div_const).cexp

theorem x0_an (w : ℂ) : AnalyticAt ℂ x0 w := (an_exp3 w).smul analyticAt_const

theorem x1_an {w : ℂ} (h : 1 - Complex.exp (-w) ∈ Complex.slitPlane) : AnalyticAt ℂ x1 w :=
  ((an_exp3 w).mul ((analyticAt_const.sub (an_expn w)).cpow analyticAt_const h)).smul analyticAt_const

theorem zf_an {r : ℂ → ℂ} {w : ℂ} (hr : AnalyticAt ℂ r w) (h : 0 < (1 + r w).re) : AnalyticAt ℂ (fun u => zf u (r u)) w :=
  (analyticAt_const.mul (an_exp3 w)).mul (((analyticAt_const.add hr).div_const).cpow analyticAt_const (half_slit h))

theorem x2_an {l : ℤ} {w : ℂ} (h : 1 - Complex.exp (-w) ∈ Complex.slitPlane) : AnalyticAt ℂ (x2 l) w := by
  have hr : AnalyticAt ℂ rr w := (analyticAt_const.sub (an_expn w)).cpow analyticAt_const h
  have h1 : 0 < (1 + rr w).re := by linarith [one_rr_re w]
  have h2 := zf_an hr h1
  exact an_vec h2 (analyticAt_const.div h2 (zf_ne h1))

/-! ## The jump over the cuts -/
/-- `y = e^(-u) - 1` near a point of the cut `Im w = 2πj`, `Re w < 0` -/
theorem cut_near {w : ℂ} {j : ℤ} (hw : w.im = 2 * Real.pi * j) (h : w.re < 0) :
    ∀ᶠ u in 𝓝 w, 0 < (Complex.exp (-u) - 1).re ∧ (u.im < 2 * Real.pi * j → 0 < (Complex.exp (-u) - 1).im) ∧ (¬ u.im < 2 * Real.pi * j → (Complex.exp (-u) - 1).im ≤ 0) ∧
      |u.im - 2 * Real.pi * j| < Real.pi ∧ 0 < (1 - Complex.I * (Complex.exp (-u) - 1) ^ (1 / 2 : ℂ)).re ∧ 0 < (1 + Complex.I * (Complex.exp (-u) - 1) ^ (1 / 2 : ℂ)).re := by
  have e0 : Complex.exp (-w) = (Real.exp (-w.re) : ℂ) := by
    have : -w = ((-w.re : ℝ) : ℂ) + ((-j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      apply Complex.ext <;> simp [hw]; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.ofReal_exp]
  have hpos : 0 < Real.exp (-w.re) - 1 := by have := Real.one_lt_exp_iff.mpr (show 0 < -w.re by linarith); linarith
  have hy : Complex.exp (-w) - 1 = ((Real.exp (-w.re) - 1 : ℝ) : ℂ) := by rw [e0]; push_cast; ring
  have c1 : ContinuousAt (fun u : ℂ => Complex.exp (-u) - 1) w := by fun_prop
  have hs : Complex.exp (-w) - 1 ∈ Complex.slitPlane := by rw [hy]; exact Complex.ofReal_mem_slitPlane.mpr hpos
  have c2 : ContinuousAt (fun u : ℂ => (Complex.exp (-u) - 1) ^ (1 / 2 : ℂ)) w := c1.cpow continuousAt_const hs
  have him : ((Complex.exp (-w) - 1) ^ (1 / 2 : ℂ)).im = 0 := by
    rw [hy, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow hpos.le]; exact Complex.ofReal_im _
  have E1 : ∀ᶠ u in 𝓝 w, 0 < (Complex.exp (-u) - 1).re :=
    (Complex.continuous_re.continuousAt.comp c1).eventually (lt_mem_nhds (by change 0 < (Complex.exp (-w) - 1).re; rw [hy]; exact_mod_cast hpos))
  have E2 : ∀ᶠ u : ℂ in 𝓝 w, |u.im - 2 * Real.pi * j| < Real.pi := by
    have : ContinuousAt (fun u : ℂ => |u.im - 2 * Real.pi * j|) w := by fun_prop
    exact this.eventually (gt_mem_nhds (by change |w.im - 2 * Real.pi * j| < Real.pi; rw [hw, sub_self, abs_zero]; exact Real.pi_pos))
  have E3 : ∀ᶠ u in 𝓝 w, 0 < (1 - Complex.I * (Complex.exp (-u) - 1) ^ (1 / 2 : ℂ)).re := by
    have : ContinuousAt (fun u : ℂ => (1 - Complex.I * (Complex.exp (-u) - 1) ^ (1 / 2 : ℂ)).re) w := Complex.continuous_re.continuousAt.comp (continuousAt_const.sub (continuousAt_const.mul c2))
    exact this.eventually (lt_mem_nhds (by change 0 < (1 - Complex.I * (Complex.exp (-w) - 1) ^ (1 / 2 : ℂ)).re; rw [Complex.sub_re, Complex.one_re, Complex.I_mul_re, him]; norm_num))
  have E4 : ∀ᶠ u in 𝓝 w, 0 < (1 + Complex.I * (Complex.exp (-u) - 1) ^ (1 / 2 : ℂ)).re := by
    have : ContinuousAt (fun u : ℂ => (1 + Complex.I * (Complex.exp (-u) - 1) ^ (1 / 2 : ℂ)).re) w := Complex.continuous_re.continuousAt.comp (continuousAt_const.add (continuousAt_const.mul c2))
    exact this.eventually (lt_mem_nhds (by change 0 < (1 + Complex.I * (Complex.exp (-w) - 1) ^ (1 / 2 : ℂ)).re; rw [Complex.add_re, Complex.one_re, Complex.I_mul_re, him]; norm_num))
  filter_upwards [E1, E2, E3, E4] with u h1 h2 h3 h4
  have h5 : (Complex.exp (-u) - 1).im = -(Real.exp (-u.re) * Real.sin (u.im - 2 * Real.pi * j)) := by
    rw [Complex.sub_im, Complex.one_im, Complex.exp_im, Complex.neg_im, Real.sin_neg, Complex.neg_re, sub_zero,
      show u.im - 2 * Real.pi * j = u.im - j * (2 * Real.pi) by ring, Real.sin_sub_int_mul_two_pi]; ring
  have h6 := abs_lt.mp h2
  refine ⟨h1, fun h => ?_, fun h => ?_, h2, h3, h4⟩
  · rw [h5]
    have := mul_neg_of_pos_of_neg (Real.exp_pos (-u.re)) (Real.sin_neg_of_neg_of_neg_pi_lt (show u.im - 2 * Real.pi * j < 0 by linarith) h6.1)
    linarith
  · rw [h5]
    have := mul_nonneg (Real.exp_pos (-u.re)).le (Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ u.im - 2 * Real.pi * j by linarith) h6.2.le)
    linarith

theorem pow_below {y α : ℂ} (h : 0 < y.im) : (-y) ^ α = y ^ α * Complex.exp (-(Real.pi * Complex.I) * α) := by
  have hy : y ≠ 0 := fun h0 => by rw [h0] at h; simp at h
  rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr hy), Complex.cpow_def_of_ne_zero hy, log_neg_pos h, ← Complex.exp_add]; congr 1; ring

theorem pow_above {y α : ℂ} (h : y.im ≤ 0) (h' : 0 < y.re) : (-y) ^ α = y ^ α * Complex.exp (Real.pi * Complex.I * α) := by
  have hy : y ≠ 0 := fun h0 => by rw [h0] at h'; simp at h'
  rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr hy), Complex.cpow_def_of_ne_zero hy, log_neg_le h h', ← Complex.exp_add]; congr 1; ring

theorem rr_below {u : ℂ} (h : 0 < (Complex.exp (-u) - 1).im) : rr u = -(Complex.I * (Complex.exp (-u) - 1) ^ (1 / 2 : ℂ)) := by
  rw [rr, ← neg_sub (Complex.exp (-u)) 1, pow_below h, show -(Real.pi * Complex.I) * (1 / 2) = -(Real.pi / 2 * Complex.I) by ring, Complex.exp_neg (Real.pi / 2 * Complex.I), Complex.exp_pi_div_two_mul_I, Complex.inv_I]; ring

theorem rr_above {u : ℂ} (h : (Complex.exp (-u) - 1).im ≤ 0) (h' : 0 < (Complex.exp (-u) - 1).re) : rr u = Complex.I * (Complex.exp (-u) - 1) ^ (1 / 2 : ℂ) := by
  rw [rr, ← neg_sub (Complex.exp (-u)) 1, pow_above h h', show Real.pi * Complex.I * (1 / 2) = Real.pi / 2 * Complex.I by ring, Complex.exp_pi_div_two_mul_I]; ring

theorem a0_exp : a0 = Complex.exp (-(Real.log 4 : ℂ) * (2 / 3)) := by
  rw [a0, Real.rpow_def_of_pos (by norm_num), Complex.ofReal_exp]; congr 1; push_cast; ring

/-- the product of the two values of `z` for the two square roots -/
theorem zf_mul {u ρ : ℂ} {j : ℤ} (hj : |u.im - 2 * Real.pi * j| < Real.pi) (hρ : ρ ^ 2 = Complex.exp (-u) - 1) (h1 : 0 < (1 - Complex.I * ρ).re) (h2 : 0 < (1 + Complex.I * ρ).re) :
    zf u (Complex.I * ρ) * zf u (-(Complex.I * ρ)) = a0 * ze 3 ^ (2 * j - 1) := by
  have h1' : 0 < (1 + -(Complex.I * ρ)).re := by rwa [← sub_eq_add_neg]
  have re2 : ∀ x : ℂ, 0 < (1 + x).re → |Complex.arg ((1 + x) / 2)| < Real.pi / 2 := fun x hx => by
    rw [Complex.abs_arg_lt_pi_div_two_iff]; left
    rw [show (1 + x) / 2 = ((1 / 2 : ℝ) : ℂ) * (1 + x) by push_cast; ring, Complex.re_ofReal_mul]; linarith
  have b1 := abs_lt.mp (re2 _ h2); have b2 := abs_lt.mp (re2 _ h1')
  have hl : Complex.log ((1 + Complex.I * ρ) / 2) + Complex.log ((1 + -(Complex.I * ρ)) / 2) = -(u - 2 * Real.pi * j * Complex.I) - Real.log 4 := by
    rw [← Complex.log_mul (half_ne h2) (half_ne h1') ⟨by linarith, by linarith⟩]
    have e : (1 + Complex.I * ρ) / 2 * ((1 + -(Complex.I * ρ)) / 2) = Complex.exp (-(u - 2 * Real.pi * j * Complex.I) - Real.log 4) := by
      rw [Complex.exp_sub, ← Complex.ofReal_exp, Real.exp_log (by norm_num), neg_sub, Complex.exp_sub,
        show 2 * Real.pi * (j : ℂ) * Complex.I = j * (2 * Real.pi * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I]
      rw [Complex.exp_neg] at hρ
      have := Complex.exp_ne_zero u
      push_cast
      rw [one_div]
      linear_combination hρ / 4 - ρ ^ 2 / 4 * Complex.I_sq
    have him : (-(u - 2 * Real.pi * j * Complex.I) - Real.log 4 : ℂ).im = -(u.im - 2 * Real.pi * j) := by
      rw [Complex.sub_im, Complex.ofReal_im, Complex.neg_im, Complex.sub_im, show (2 * Real.pi * j * Complex.I : ℂ) = ((2 * Real.pi * j : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.im_ofReal_mul, Complex.I_im]; ring
    rw [e, Complex.log_exp]
    · rw [him]; have := abs_lt.mp hj; linarith
    · rw [him]; have := abs_lt.mp hj; linarith
  rw [zf, zf, Complex.cpow_def_of_ne_zero (half_ne h2), Complex.cpow_def_of_ne_zero (half_ne h1')]
  have e1 : ze 3 ^ (2 * j - 1) = (ze 3)⁻¹ * Complex.exp (j * (2 * (2 * Real.pi * Complex.I / 3))) := by
    rw [zpow_sub_one₀ (ze_ne 3), mul_comm, _root_.zpow_mul, ze, ← Complex.exp_int_mul, ← Complex.exp_int_mul]
    congr 2
  rw [e1, ← cc_sq, a0_exp]
  have e2 : Complex.exp (u / 3) * Complex.exp (u / 3) * (Complex.exp (Complex.log ((1 + Complex.I * ρ) / 2) * (2 / 3)) * Complex.exp (Complex.log ((1 + -(Complex.I * ρ)) / 2) * (2 / 3))) =
      Complex.exp (-(Real.log 4 : ℂ) * (2 / 3)) * Complex.exp (j * (2 * (2 * Real.pi * Complex.I / 3))) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1
    linear_combination (2 / 3 : ℂ) * hl
  linear_combination cc ^ 2 * e2

end StrongParking.ExampleS3
