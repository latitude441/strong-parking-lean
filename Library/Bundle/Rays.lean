/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Bundle.Sectors

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: the second statement of Lemma 6.5(2), The Strong Parking Conjecture for reflection groups (theorem circ_ray). The other statements are steps of its proof.

Objects. k >= 1 is an integer (in some lemmas k is any natural number), Sigma is the set of 0 and the k-th roots of unity, and p : Y -> C \ Sigma is a universal covering. The coordinate is w = log R + i*phi, so the covering is described by lifts of the exponential function. Put a_i = 2*pi*i/k (sa) and z_i = exp(i-th angle a_i times the imaginary unit), the root of unity on the ray i (zr). The index i is any integer. The sector S_i is the strip a_i < Im w < a_(i+1) (Sct), and the inner part I_i is the set Re w < 0, a_(i-1) < Im w < a_(i+1) (Inn). j is the lift of exp on the part R > 1 (IsEnd). L_i is the lift of exp on S_i that is equal to j for Re w > 0 (IsDel). The deck element nu belongs to the ray i (IsNu) if there is a lift g' of exp on I_i that is L_(i-1) below the ray (Im w < a_i) and nu*L_i above the ray (Im w > a_i).

The local coordinate. Points near z_i are written t = z_i + z_i*e^u with Re u small. Let W(u) = a_i*sqrt(-1) + log(1 + e^u) with the principal logarithm (Wr). Choose e with 0 < e <= 1/2 such that |log(1+x)| < 2*pi/k for |x| < e (small_ex, by continuity at 0). In the following Re u < log e, so |e^u| < e (nx).
slit, W_exp, W_im, W_re, W_cont: 1 + e^u has a positive real part, so the logarithm is continuous there; exp(W(u)) = z_i + z_i*e^u; Im W(u) = a_i + arg(1 + e^u) with |arg(1 + e^u)| < 2*pi/k; and Re W(u) = log|1 + e^u|.
W_nmem: exp(W(u)) is not in Sigma. It is not 0. If it is a root of unity, then Re W(u) = 0 and Im W(u) = a_m for an integer m; the bound gives m = i, so log(1 + e^u) = 0 and e^u = 0, which is impossible.
W_low, W_up: if sin(Im u) < 0, then arg(1 + e^u) < 0, and W(u) is in S_(i-1) and below the ray. If sin(Im u) > 0, then W(u) is in S_i.
W_out, W_in: if cos(Im u) > 0, then |1 + e^u| > 1, so Re W(u) > 0. If cos(Im u) < -1/2, then |1 + e^u|^2 = 1 + 2 e^(Re u) cos(Im u) + e^(2 Re u) < 1, because e^(Re u) < 1, so W(u) is in I_i.

ray_lift. There is a lift g of u -> z_i + z_i*e^u on the half plane Re u < log e with g(u + 2*pi*sqrt(-1)) = nu^(-1) g(u), and g(u) = L_(i-1)(W(u)) for -pi < Im u < 0. Proof: the half plane is convex, so the lift g exists with the value L_(i-1)(W(u1)) at a point u1 with Im u1 = -pi/4. Two lifts on a connected set that agree at one point are equal. This gives in turn:
(1) g = L_(i-1)(W) for -pi < Im u < 0 (W_low);
(2) g = j(W) for |Im u| < pi/2 (W_out), since L_(i-1) = j for Re w > 0;
(3) g = L_i(W) for 0 < Im u < pi (W_up), by comparison with (2) at Im u = pi/4;
(4) g = nu^(-1) g'(W) for 2*pi/3 < Im u < 4*pi/3 (W_in), by comparison with (3) at Im u = 5*pi/6, where g' = nu*L_i.
At u4 with Im u4 = 7*pi/6 the point W(u4) is below the ray, so g(u4) = nu^(-1) L_(i-1)(W(u4)) by (4). At u5 = u4 - 2*pi*sqrt(-1), W(u5) = W(u4) and g(u5) = L_(i-1)(W(u5)) by (1). So the two lifts u -> g(u + 2*pi*sqrt(-1)) and u -> nu^(-1) g(u) agree at u5, hence everywhere.

circ_ray. Let u have Re u < log e. The path phi -> g(u + phi*sqrt(-1)) lies over the positive circle around z_i through z_i + z_i*e^u. It starts at g(u) and is at nu^(-1) g(u) for phi = 2*pi.
First part. Let w0 be in S_(i-1) with Re w0 < 0, close to a_i*sqrt(-1). Put x = exp(w0 - a_i*sqrt(-1)) - 1. It is small, and Im x < 0 since Im w0 < a_i. So x is not 0, and for u0 = log x we have Re u0 < log e, -pi < Im u0 < 0 and W(u0) = w0. Then g(u0) = L_(i-1)(w0), and the path above is the wanted path.
Second part. Take the radius e/2 and u = log(e/2) - a_i*sqrt(-1), so that z_i*e^u = e/2. The path is a lift of the positive circle of radius e/2 around z_i and goes from g(u) to nu^(-1) g(u). No other point of Sigma lies in the closed disc of this radius: such a point is z_i + z_i*x with 0 < |x| < e, that is exp(W(log x)), against W_nmem. So nu^(-1) belongs to z_i.

=== STATEMENTS
* nx : Let k be a natural number and e a real number with 0 < e, e <= 1/2 and |log(1 + x)| < 2 pi/k for all complex x with |x| < e (principal logarithm). Let u be a complex number with Re u < log e. Then |exp(u)| < e. (Only 0 < e is used.)
  Reader verdict: FAITHFUL
* circ_ray : Let k >= 1, let Sigma be the set of 0 and the k-th roots of unity, let p : Y -> C \ Sigma be a universal covering and j a continuous lift of exp on Out(R_Sigma), that is, on Re w > 0. For every integer m let L_m be the lift of exp on the strip 2 pi m/k < Im w < 2 pi (m+1)/k that is equal to j for Re w > 0. Let i be any integer, a_i = 2 pi i/k and z_i = exp(a_i sqrt(-1)), and let nu be a deck element such that some lift of exp on the set Re w < 0, a_(i-1) < Im w < a_(i+1) is equal to L_(i-1)(w) for Im w < a_i and to nu L_i(w) for Im w > a_i. Then two statements hold. (1) There is a number r0 > 0 such that for every w0 with a_(i-1) < Im w0 < a_i, Re w0 < 0 and |w0 - a_i sqrt(-1)| < r0 there is a continuous map l from the real line to Y with p(l(phi)) = z_i + (exp(w0) - z_i) exp(phi sqrt(-1)) for all real phi, l(0) = L_(i-1)(w0) and l(2 pi) = nu^(-1) L_(i-1)(w0). (2) The deck element nu^(-1) belongs to z_i: there are a radius r > 0, smaller than the distance from z_i to every other point of Sigma, and a continuous map l from the real line to Y over the positive circle phi -> z_i + r exp(phi sqrt(-1)) with l(2 pi) = nu^(-1) l(0).
  Reader verdict: FAITHFUL
-/

/-! # Rays and their lifts

-/

set_option linter.unusedSectionVars false

set_option linter.style.haveILetI false

set_option linter.deprecated false

set_option autoImplicit false

open Topology Filter

namespace ComplexParking

namespace Printed

variable {k : ℕ} {Y : Type} [TopologicalSpace Y] {p : Y → Bs (Sig k)} {j : ℂ → Y}

/-- the point `e^(2πi i/k)` -/
noncomputable def zr (k : ℕ) (i : ℤ) : ℂ := Complex.exp (sa k i * Complex.I)

/-- the coordinate `w = log t` at `t = zr + zr e^u` -/
noncomputable def Wr (k : ℕ) (i : ℤ) (u : ℂ) : ℂ := sa k i * Complex.I + Complex.log (1 + Complex.exp u)

theorem small_ex (hk : 1 ≤ k) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ∀ x : ℂ, ‖x‖ < ε → ‖Complex.log (1 + x)‖ < 2 * Real.pi / k := by
  have h1 : ContinuousAt (fun x : ℂ => ‖Complex.log (1 + x)‖) 0 := by
    refine (ContinuousAt.clog (by fun_prop) ?_).norm
    rw [add_zero]; exact Complex.one_mem_slitPlane
  have h2 := h1.eventually_lt_const (u := 2 * Real.pi / k) (by beta_reduce; rw [add_zero, Complex.log_one, norm_zero]; exact wpos hk)
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff_ball.mp h2
  exact ⟨min ε (1 / 2), lt_min hε (by norm_num), min_le_right _ _, fun x hx => h3 x (by rw [mem_ball_zero_iff]; exact hx.trans_le (min_le_left _ _))⟩

theorem arg_pos' {z : ℂ} (h : 0 < z.im) : 0 < z.arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr h.le) fun h0 => by
  have := (Complex.arg_eq_zero_iff.mp h0.symm).2; linarith

theorem arg_neg' {z : ℂ} (h : z.im < 0) : z.arg < 0 := Complex.arg_neg_iff.mpr h

section ray

variable {ε : ℝ} (he : 0 < ε) (he2 : ε ≤ 1 / 2) (hε : ∀ x : ℂ, ‖x‖ < ε → ‖Complex.log (1 + x)‖ < 2 * Real.pi / k)

include he he2 hε

theorem nx {u : ℂ} (hu : u.re < Real.log ε) : ‖Complex.exp u‖ < ε := by rw [Complex.norm_exp]; exact (Real.lt_log_iff_exp_lt he).mp hu

theorem slit {u : ℂ} (hu : u.re < Real.log ε) : 1 + Complex.exp u ∈ Complex.slitPlane := by
  have h1 := nx he he2 hε hu
  have h2 := Complex.abs_re_le_norm (Complex.exp u)
  refine Or.inl ?_
  rw [Complex.add_re, Complex.one_re]; linarith [neg_abs_le (Complex.exp u).re]

theorem W_exp (i : ℤ) {u : ℂ} (hu : u.re < Real.log ε) : Complex.exp (Wr k i u) = zr k i + zr k i * Complex.exp u := by
  rw [Wr, Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (slit he he2 hε hu)), zr]; ring

theorem W_im (i : ℤ) {u : ℂ} (hu : u.re < Real.log ε) : (Wr k i u).im = sa k i + (1 + Complex.exp u).arg ∧ |(1 + Complex.exp u).arg| < 2 * Real.pi / k := by
  refine ⟨by rw [Wr, Complex.add_im, Complex.log_im]; simp, ?_⟩
  rw [← Complex.log_im]; exact (Complex.abs_im_le_norm _).trans_lt (hε _ (nx he he2 hε hu))

theorem W_re (i : ℤ) (u : ℂ) : (Wr k i u).re = Real.log ‖1 + Complex.exp u‖ := by rw [Wr, Complex.add_re, Complex.log_re]; simp

theorem W_cont (i : ℤ) : ContinuousOn (Wr k i) {u : ℂ | u.re < Real.log ε} := fun u hu => by
  unfold Wr
  exact (continuousAt_const.add (ContinuousAt.clog (f := fun u => 1 + Complex.exp u) (by fun_prop) (slit he he2 hε hu))).continuousWithinAt

theorem W_nmem (hk : 1 ≤ k) (i : ℤ) {u : ℂ} (hu : u.re < Real.log ε) : Complex.exp (Wr k i u) ∉ Sig k := fun h => by
  obtain ⟨h1, m, h2⟩ := sig_mem hk h
  obtain ⟨h3, h4⟩ := W_im he he2 hε i hu
  rw [abs_lt] at h4
  have h5 : m < i + 1 := (sa_lt hk).mp (by rw [sa_add, sa_one, ← h2, h3]; linarith)
  have h6 : i < m + 1 := (sa_lt hk).mp (by rw [sa_add, sa_one, ← h2, h3]; linarith)
  obtain rfl : m = i := by omega
  have h7 : Complex.log (1 + Complex.exp u) = 0 := by
    refine Complex.ext ?_ ?_
    · rw [Complex.log_re, ← W_re he he2 hε m u, h1]; rfl
    · rw [Complex.log_im, Complex.zero_im]; linarith
  have h8 := Complex.exp_log (Complex.slitPlane_ne_zero (slit he he2 hε hu))
  rw [h7, Complex.exp_zero] at h8
  exact Complex.exp_ne_zero u (by linear_combination -h8)

theorem W_low (hk : 1 ≤ k) (i : ℤ) {u : ℂ} (hu : u.re < Real.log ε) (h : Real.sin u.im < 0) : Wr k i u ∈ Sct k (i - 1) ∧ (Wr k i u).im < sa k i := by
  obtain ⟨h3, h4⟩ := W_im he he2 hε i hu
  rw [abs_lt] at h4
  have h5 : (1 + Complex.exp u).arg < 0 := arg_neg' (by rw [Complex.add_im, Complex.one_im, zero_add, Complex.exp_im]; exact mul_neg_of_pos_of_neg (Real.exp_pos _) h)
  have h6 : sa k i = sa k (i - 1) + 2 * Real.pi / k := by rw [← sa_one, ← sa_add, sub_add_cancel]
  exact ⟨⟨by rw [h3]; linarith, by rw [sub_add_cancel, h3]; linarith⟩, by rw [h3]; linarith⟩

theorem W_up (hk : 1 ≤ k) (i : ℤ) {u : ℂ} (hu : u.re < Real.log ε) (h : 0 < Real.sin u.im) : Wr k i u ∈ Sct k i := by
  obtain ⟨h3, h4⟩ := W_im he he2 hε i hu
  rw [abs_lt] at h4
  have h5 : 0 < (1 + Complex.exp u).arg := arg_pos' (by rw [Complex.add_im, Complex.one_im, zero_add, Complex.exp_im]; exact mul_pos (Real.exp_pos _) h)
  exact ⟨by rw [h3]; linarith, by rw [h3, sa_add, sa_one]; linarith⟩

theorem W_out (i : ℤ) {u : ℂ} (h : 0 < Real.cos u.im) : 0 < (Wr k i u).re := by
  rw [W_re he he2 hε i]
  refine Real.log_pos ?_
  refine lt_of_lt_of_le ?_ (Complex.re_le_norm _)
  rw [Complex.add_re, Complex.one_re, Complex.exp_re]
  linarith [mul_pos (Real.exp_pos u.re) h]

theorem W_in (hk : 1 ≤ k) (i : ℤ) {u : ℂ} (hu : u.re < Real.log ε) (h : Real.cos u.im < -(1 / 2)) : Wr k i u ∈ Inn k i := by
  obtain ⟨h3, h4⟩ := W_im he he2 hε i hu
  rw [abs_lt] at h4
  refine ⟨?_, ?_, ?_⟩
  · rw [W_re he he2 hε i]
    refine Real.log_neg (norm_pos_iff.mpr (Complex.slitPlane_ne_zero (slit he he2 hε hu))) ?_
    have h5 := nx he he2 hε hu
    rw [Complex.norm_exp] at h5
    have h6 : ‖1 + Complex.exp u‖ ^ 2 < 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.exp_re, Complex.exp_im]
      have h7 := Real.sin_sq_add_cos_sq u.im
      have h8 := Real.exp_pos u.re
      nlinarith [mul_pos h8 (show 0 < -(1 / 2) - Real.cos u.im by linarith), mul_pos h8 (show 0 < 1 - Real.exp u.re by linarith)]
    nlinarith [norm_nonneg (1 + Complex.exp u)]
  · rw [h3, sub_eq_add_neg, sa_add, show sa k (-1) = -(2 * Real.pi / k) by rw [sa_eq]; push_cast; ring]; linarith
  · rw [h3, sa_add, sa_one]; linarith

/-- the lift near `e^(2πi i/k)` that starts in `Δ_(i-1)` -/
theorem ray_lift (hk : 1 ≤ k) (H : IsUCov (Sig k) p) {L : ℤ → ℂ → Y} (hj : IsEnd p j) (hL : ∀ i, IsDel p j i (L i)) {i : ℤ} {ν : deck p} (hν : IsNu p L i ν) :
    ∃ g, Lft p {u : ℂ | u.re < Real.log ε} (fun u => zr k i + zr k i * Complex.exp u) g ∧ (∀ u : ℂ, u.re < Real.log ε → g (u + 2 * Real.pi * Complex.I) = ν⁻¹ • g u) ∧
      ∀ u : ℂ, u.re < Real.log ε → -Real.pi < u.im → u.im < 0 → g u = L (i - 1) (Wr k i u) := by
  have hpi := Real.pi_pos
  set c := Real.log ε with hc
  let Q : ℂ → ℂ := fun u => zr k i + zr k i * Complex.exp u
  have hQc : Continuous Q := by fun_prop
  have hX : ∀ u : ℂ, u.re < c → Complex.exp (Wr k i u) = Q u := fun u hu => W_exp he he2 hε i hu
  have hWc := W_cont (k := k) he he2 hε i
  -- composition of a lift with the coordinate
  have comp : ∀ {Ω V : Set ℂ} {l : ℂ → Y}, Lft p V Complex.exp l → Ω ⊆ {u : ℂ | u.re < c} → (∀ u ∈ Ω, Wr k i u ∈ V) → Lft p Ω Q fun u => l (Wr k i u) := fun hl h1 h2 =>
    ⟨hl.1.comp (hWc.mono h1) h2, fun u hu => (hl.2 _ (h2 u hu)).trans (hX u (h1 hu))⟩
  have cvx : ∀ a b : ℝ, IsPreconnected {u : ℂ | u.re < c ∧ a < u.im ∧ u.im < b} := fun a b => ((convex_halfSpace_re_lt c).inter ((convex_halfSpace_im_gt a).inter (convex_halfSpace_im_lt b))).isPreconnected
  have sneg : ∀ x : ℝ, -Real.pi < x → x < 0 → Real.sin x < 0 := fun x h1 h2 => Real.sin_neg_of_neg_of_neg_pi_lt h2 h1
  have spos : ∀ x : ℝ, 0 < x → x < Real.pi → 0 < Real.sin x := fun x h1 h2 => Real.sin_pos_of_pos_of_lt_pi h1 h2
  have sin2 : ∀ x : ℝ, Real.pi < x → x < 4 * Real.pi / 3 → Real.sin x < 0 := fun x h1 h2 => by
    have := spos (x - Real.pi) (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at this; linarith
  have cin : ∀ x : ℝ, 2 * Real.pi / 3 < x → x < 4 * Real.pi / 3 → Real.cos x < -(1 / 2) := fun x h1 h2 => by
    have h3 : 1 / 2 < Real.cos (x - Real.pi) := by
      rw [← Real.cos_pi_div_three, ← Real.cos_abs (x - Real.pi)]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (abs_lt.mpr ⟨by linarith, by linarith⟩)
    rw [Real.cos_sub_pi] at h3; linarith
  let u1 : ℂ := ⟨c - 1, -(Real.pi / 4)⟩
  let u2 : ℂ := ⟨c - 1, Real.pi / 4⟩
  let u3 : ℂ := ⟨c - 1, 5 * Real.pi / 6⟩
  let u4 : ℂ := ⟨c - 1, 7 * Real.pi / 6⟩
  let u5 : ℂ := ⟨c - 1, -(5 * Real.pi / 6)⟩
  have hc1 : c - 1 < c := by linarith
  have m1 := (W_low he he2 hε hk i (u := u1) hc1 (sneg _ (by change -Real.pi < -(Real.pi / 4); linarith) (by change -(Real.pi / 4) < 0; linarith))).1
  obtain ⟨g, g1, g2⟩ := Lft.exists H (convex_halfSpace_re_lt c) (isOpen_lt Complex.continuous_re continuous_const) hQc.continuousOn (fun u hu => by rw [← hX u hu]; exact W_nmem he he2 hε hk i hu) (u0 := u1) hc1 (y0 := L (i - 1) (Wr k i u1))
    (((hL (i - 1)).1.2 _ m1).trans (hX u1 hc1))
  have a1 : ∀ u ∈ {u : ℂ | u.re < c ∧ -Real.pi < u.im ∧ u.im < 0}, g u = L (i - 1) (Wr k i u) :=
    Lft.eq H (g1.mono fun u hu => hu.1) (comp (hL (i - 1)).1 (fun u hu => hu.1) fun u hu => (W_low he he2 hε hk i hu.1 (sneg _ hu.2.1 hu.2.2)).1) (cvx _ _) (u0 := u1) ⟨hc1, by change -Real.pi < -(Real.pi / 4); linarith, by change -(Real.pi / 4) < 0; linarith⟩ g2
  have a2 : ∀ u ∈ {u : ℂ | u.re < c ∧ -(Real.pi / 2) < u.im ∧ u.im < Real.pi / 2}, g u = j (Wr k i u) :=
    Lft.eq H (g1.mono fun u hu => hu.1) (comp (jl hk hj) (fun u hu => hu.1) fun u hu => W_out he he2 hε i (Real.cos_pos_of_mem_Ioo hu.2)) (cvx _ _) (u0 := u1) ⟨hc1, by change -(Real.pi / 2) < -(Real.pi / 4); linarith, by change -(Real.pi / 4) < Real.pi / 2; linarith⟩
      (g2.trans ((hL (i - 1)).2 _ m1 (W_out he he2 hε i (Real.cos_pos_of_mem_Ioo ⟨by change -(Real.pi / 2) < -(Real.pi / 4); linarith, by change -(Real.pi / 4) < Real.pi / 2; linarith⟩))))
  have a3 : ∀ u ∈ {u : ℂ | u.re < c ∧ 0 < u.im ∧ u.im < Real.pi}, g u = L i (Wr k i u) :=
    Lft.eq H (g1.mono fun u hu => hu.1) (comp (hL i).1 (fun u hu => hu.1) fun u hu => W_up he he2 hε hk i hu.1 (spos _ hu.2.1 hu.2.2)) (cvx _ _) (u0 := u2) ⟨hc1, by change 0 < Real.pi / 4; linarith, by change Real.pi / 4 < Real.pi; linarith⟩
      ((a2 u2 ⟨hc1, by change -(Real.pi / 2) < Real.pi / 4; linarith, by change Real.pi / 4 < Real.pi / 2; linarith⟩).trans ((hL i).2 _ (W_up he he2 hε hk i hc1 (spos _ (by change 0 < Real.pi / 4; linarith) (by change Real.pi / 4 < Real.pi; linarith)))
        (W_out he he2 hε i (Real.cos_pos_of_mem_Ioo ⟨by change -(Real.pi / 2) < Real.pi / 4; linarith, by change Real.pi / 4 < Real.pi / 2; linarith⟩))).symm)
  obtain ⟨g', b1, b2, b3⟩ := hν
  have a4 : ∀ u ∈ {u : ℂ | u.re < c ∧ 2 * Real.pi / 3 < u.im ∧ u.im < 4 * Real.pi / 3}, g u = ν⁻¹ • g' (Wr k i u) := by
    have m3 : u3 ∈ {u : ℂ | u.re < c ∧ 2 * Real.pi / 3 < u.im ∧ u.im < 4 * Real.pi / 3} := ⟨hc1, by change 2 * Real.pi / 3 < 5 * Real.pi / 6; linarith, by change 5 * Real.pi / 6 < 4 * Real.pi / 3; linarith⟩
    have m9 : Lft p {u : ℂ | u.re < c ∧ 2 * Real.pi / 3 < u.im ∧ u.im < 4 * Real.pi / 3} Q fun u => g' (Wr k i u) := comp b1 (fun u hu => hu.1) fun u hu => W_in he he2 hε hk i hu.1 (cin _ hu.2.1 hu.2.2)
    refine Lft.eq H (g1.mono fun u hu => hu.1) (m9.smul ν⁻¹) (cvx _ _) m3 ?_
    have m4 := W_up he he2 hε hk i (u := u3) hc1 (spos _ (by change 0 < 5 * Real.pi / 6; linarith) (by change 5 * Real.pi / 6 < Real.pi; linarith))
    rw [a3 u3 ⟨hc1, by change 0 < 5 * Real.pi / 6; linarith, by change 5 * Real.pi / 6 < Real.pi; linarith⟩, b3 _ (W_in he he2 hε hk i hc1 (cin _ m3.2.1 m3.2.2)) m4.1, inv_smul_smul]
  refine ⟨g, g1, ?_, fun u h1 h2 h3 => a1 u ⟨h1, h2, h3⟩⟩
  have hshr : ∀ u : ℂ, (u + 2 * Real.pi * Complex.I).re = u.re := fun u => (im_shift' u).2
  have hgs : Lft p {u : ℂ | u.re < c} Q fun u => g (u + 2 * Real.pi * Complex.I) := ⟨g1.1.comp (by fun_prop) fun u hu => by change _ < c; rw [hshr]; exact hu, fun u hu => by
    rw [g1.2 _ (by change _ < c; rw [hshr]; exact hu)]; change zr k i + zr k i * _ = zr k i + zr k i * _; rw [exp_shift]⟩
  refine Lft.eq H hgs (g1.smul ν⁻¹) (convex_halfSpace_re_lt c).isPreconnected (u0 := u5) hc1 ?_
  have e1 : u5 + 2 * Real.pi * Complex.I = u4 := by
    refine Complex.ext (by rw [hshr]) ?_
    rw [(im_shift' _).1]; change -(5 * Real.pi / 6) + 2 * Real.pi = 7 * Real.pi / 6; ring
  have e2 : Wr k i u4 = Wr k i u5 := by rw [← e1, Wr, exp_shift]; rfl
  have m5 : u4 ∈ {u : ℂ | u.re < c ∧ 2 * Real.pi / 3 < u.im ∧ u.im < 4 * Real.pi / 3} := ⟨hc1, by change 2 * Real.pi / 3 < 7 * Real.pi / 6; linarith, by change 7 * Real.pi / 6 < 4 * Real.pi / 3; linarith⟩
  have m6 := W_low he he2 hε hk i (u := u4) hc1 (sin2 _ (by change Real.pi < 7 * Real.pi / 6; linarith) m5.2.2)
  beta_reduce
  rw [e1, a4 u4 m5, b2 _ (W_in he he2 hε hk i hc1 (cin _ m5.2.1 m5.2.2)) m6.2, a1 u5 ⟨hc1, by change -Real.pi < -(5 * Real.pi / 6); linarith, by change -(5 * Real.pi / 6) < 0; linarith⟩, e2]

end ray

/-- **Lemma 6.5 (2), second part**: a small positive circle around `e^(2πi i/k)` that starts at a point `y ∈ Δ_(i-1)` with `R < 1` close to the ray lifts to a path from `y` to `ν_i⁻¹ y`; and `ν_i⁻¹` belongs to `e^(2πi i/k)` -/
theorem circ_ray (hk : 1 ≤ k) (H : IsUCov (Sig k) p) (hj : IsEnd p j) {L : ℤ → ℂ → Y} (hL : ∀ i, IsDel p j i (L i)) {i : ℤ} {ν : deck p} (hν : IsNu p L i ν) :
    (∃ r0 : ℝ, 0 < r0 ∧ ∀ w0 ∈ Sct k (i - 1), w0.re < 0 → ‖w0 - sa k i * Complex.I‖ < r0 →
      ∃ l : ℝ → Y, Continuous l ∧ (∀ φ : ℝ, (p (l φ) : ℂ) = zr k i + (Complex.exp w0 - zr k i) * Complex.exp (φ * Complex.I)) ∧ l 0 = L (i - 1) w0 ∧ l (2 * Real.pi) = ν⁻¹ • L (i - 1) w0) ∧
    IsLoop p (zr k i) ν⁻¹ := by
  have hpi := Real.pi_pos
  obtain ⟨ε, he, he2, hε⟩ := small_ex hk
  obtain ⟨g, g1, g2, g3⟩ := ray_lift he he2 hε hk H hj hL hν
  have hz0 : zr k i ≠ 0 := Complex.exp_ne_zero _
  have hreφ : ∀ (u : ℂ) (φ : ℝ), (u + φ * Complex.I).re = u.re := fun u φ => by simp
  have hcirc : ∀ u : ℂ, u.re < Real.log ε → ∃ l : ℝ → Y, Continuous l ∧ (∀ φ : ℝ, (p (l φ) : ℂ) = zr k i + zr k i * Complex.exp u * Complex.exp (φ * Complex.I)) ∧ l 0 = g u ∧ l (2 * Real.pi) = ν⁻¹ • g u := fun u hu =>
    ⟨fun φ => g (u + φ * Complex.I), g1.1.comp_continuous (by fun_prop) fun φ => (hreφ u φ).trans_lt hu, fun φ => by
      rw [g1.2 _ ((hreφ u φ).trans_lt hu)]; beta_reduce; rw [Complex.exp_add]; ring, by simp, by
      beta_reduce; rw [← g2 u hu]; congr 1; push_cast; ring⟩
  constructor
  · have h1 : ContinuousAt (fun w : ℂ => ‖Complex.exp (w - sa k i * Complex.I) - 1‖) (sa k i * Complex.I) := by fun_prop
    have h2 := h1.eventually_lt_const (u := ε) (by simpa using he)
    obtain ⟨r1, hr1, h3⟩ := Metric.eventually_nhds_iff_ball.mp h2
    refine ⟨min r1 Real.pi, lt_min hr1 hpi, fun w0 hw0 hre hn => ?_⟩
    set x := Complex.exp (w0 - sa k i * Complex.I) - 1 with hx
    have hxn : ‖x‖ < ε := h3 w0 (by rw [Metric.mem_ball, dist_eq_norm]; exact hn.trans_le (min_le_left _ _))
    have him := (Complex.abs_im_le_norm (w0 - sa k i * Complex.I)).trans_lt (hn.trans_le (min_le_right _ _))
    have himv : (w0 - sa k i * Complex.I).im = w0.im - sa k i := by simp
    rw [himv, abs_lt] at him
    have hup := hw0.2
    rw [sub_add_cancel] at hup
    have hxi : x.im < 0 := by
      rw [hx, Complex.sub_im, Complex.one_im, sub_zero, Complex.exp_im, himv]
      exact mul_neg_of_pos_of_neg (Real.exp_pos _) (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))
    have hx0 : x ≠ 0 := fun h => by rw [h, Complex.zero_im] at hxi; exact lt_irrefl _ hxi
    set u0 := Complex.log x with hu0
    have hex : Complex.exp u0 = x := Complex.exp_log hx0
    have hur : u0.re < Real.log ε := by rw [hu0, Complex.log_re]; exact Real.log_lt_log (norm_pos_iff.mpr hx0) hxn
    have hW : Wr k i u0 = w0 := by
      rw [Wr, hex, hx, add_sub_cancel, Complex.log_exp (by rw [himv]; linarith) (by rw [himv]; linarith)]; ring
    obtain ⟨l, l1, l2, l3, l4⟩ := hcirc u0 hur
    have hgu : g u0 = L (i - 1) w0 := by
      rw [g3 u0 hur (by rw [hu0, Complex.log_im]; exact Complex.neg_pi_lt_arg _) (by rw [hu0, Complex.log_im]; exact arg_neg' hxi), hW]
    refine ⟨l, l1, fun φ => ?_, by rw [l3, hgu], by rw [l4, hgu]⟩
    rw [l2, hex, hx, zr, mul_sub, ← Complex.exp_add, add_sub_cancel, mul_one]
  · have hr : 0 < ε / 2 := by positivity
    have hr2 : ε / 2 < ε := by linarith
    refine ⟨ε / 2, hr, fun z' hz' hne => ?_, ?_⟩
    · by_contra hcon
      push Not at hcon
      set x := z' / zr k i - 1 with hx
      have hzn : ‖zr k i‖ = 1 := by rw [zr, Complex.norm_exp_ofReal_mul_I]
      have h1 : z' = zr k i + zr k i * x := by rw [hx]; field_simp; ring
      have hx0 : x ≠ 0 := fun h => hne (by rw [h1, h, mul_zero, add_zero])
      have h2 : ‖x‖ < ε := by
        have : ‖z' - zr k i‖ = ‖x‖ := by rw [h1, add_sub_cancel_left, norm_mul, hzn, one_mul]
        rw [← this]; exact hcon.trans_lt hr2
      have hur : (Complex.log x).re < Real.log ε := by rw [Complex.log_re]; exact Real.log_lt_log (norm_pos_iff.mpr hx0) h2
      refine W_nmem he he2 hε hk i hur ?_
      rw [W_exp he he2 hε i hur, Complex.exp_log hx0, ← h1]; exact hz'
    · have hur : ((Real.log (ε / 2) : ℂ) - sa k i * Complex.I).re < Real.log ε := by
        have : ((Real.log (ε / 2) : ℂ) - sa k i * Complex.I).re = Real.log (ε / 2) := by simp
        rw [this]; exact Real.log_lt_log hr hr2
      obtain ⟨l, l1, l2, l3, l4⟩ := hcirc _ hur
      refine ⟨l, l1, fun φ => ?_, by rw [l3, l4]⟩
      rw [l2, zr, ← Complex.exp_add, add_sub_cancel, ← Complex.ofReal_exp, Real.exp_log hr]

end Printed

end ComplexParking
