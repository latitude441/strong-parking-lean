/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.ParkingSpace.ParkingMap

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Lemma 6.1 of "The Strong Parking Conjecture for reflection groups".

Objects. W is a finite irreducible complex reflection group with basic invariants f = (f_1, ..., f_n) of the degrees d_1 <= ... <= d_n = h, and d_i + d*_i = h. pi(x) = (f_1(x), ..., f_n(x)), and e = e_n. c and v satisfy c v = exp(-2 pi i/h) v and pi(v) = e. For a real R0 put Out(R0) = {w in C : R0 < exp(Re w)}. A root of s is a number t such that s + t e is in the discriminant set, that is, s + t e = pi(x) for some x with a stabilizer that is not trivial.

The regions. For R0 > 0, Out(R0) is the half-plane Re w > log R0 (out_eq). For R0 <= 0 it is C. So it is convex and open (out_convex, out_open), and each w with a large real part is in it (out_ev). There are complex numbers with an arbitrary large real part (out_ne).

lemma_lift, existence. If w is in Out(R0), then |e^w| > R0, so e^w is not a root of s, and s + e^w e is not in the discriminant set. pi is a covering over the complement of this set, and Out(R0) is convex. So the map w -> s + e^w e has a continuous lift g : Out(R0) -> V, and it is analytic, because pi is a local analytic isomorphism there.

The limit. Put y(w) = e^{-w/h} g(w). By homogeneity pi(y(w)) has the coordinates e^{-d_i w/h}(s_i + e^w e_i). The last coordinate is 1 + e^{-w} s_n and the others are e^{-d_i w/h} s_i. So pi(y(w)) -> e as Re w -> infinity, uniformly in the imaginary part of w. pi is a finite map, and e = pi(v) is not in the discriminant set, since v is regular (lemma_regular). So on a half-plane y(w) stays near one point y_0 of the fibre over e and converges to y_0. The fibre is one W-orbit, so y_0 = u v for some u in W. Replace g by x = u^{-1} g. Then x is a lift of the same map, and e^{-w/h} x(w) -> v.

Uniqueness. Let x' be a lift with the same asymptotics on Out(R'), R' >= R0. For one point w there is g in W with x'(w) = g x(w). The two lifts x' and g x are equal at one point of the connected set Out(R'), so they are equal on Out(R'). The asymptotics give g v = v, and so g = 1, since v is regular and its stabilizer is trivial. So x' = x on Out(R').

The period. Out(R0) is stable under w -> w + 2 pi i, and e^{w + 2 pi i} = e^w. So w -> c x(w + 2 pi i) is a lift of the same map. Its asymptotics: e^{-w/h} c x(w + 2 pi i) = e^{2 pi i/h} c (e^{-(w + 2 pi i)/h} x(w + 2 pi i)) -> e^{2 pi i/h} c v = v. By the uniqueness c x(w + 2 pi i) = x(w).

The case s = 0. pi(e^{w/h} v) = e^w e, because the coordinate i is e^{d_i w/h} e_i and d_n = h. So e^{w/h} v is a lift with the correct asymptotics, and x(w) = e^{w/h} v by the uniqueness.

=== STATEMENTS
* out_eq : For real R0 > 0: Out(R0) = {w in C : log R0 < Re w}, where Out(R0) = {w : R0 < exp(Re w)}.
  Reader verdict: FAITHFUL
* out_convex : For each real R0 the set Out(R0) = {w in C : R0 < exp(Re w)} is convex.
  Reader verdict: FAITHFUL
* out_open : For each real R0 the set Out(R0) is open.
  Reader verdict: FAITHFUL
* out_ev : For each real R0, w is in Out(R0) for all w with a sufficiently large real part.
  Reader verdict: FAITHFUL
* out_ne : For each real number B there is a complex number with real part at least B; that is, the filter "Re w -> infinity" on C is not trivial. (The real number R0 is an argument without a role in the statement.)
  Reader verdict: FAITHFUL
* lemma_lift : Let (W, f, d, theta, ds, last, h) be the setting of the paper (W a finite irreducible complex reflection group, not trivial, f basic invariants of the degrees d_1 <= ... <= d_n = h, theta basic equivariant fields with the codegrees ds, d_i + ds_i = h). Let c in W and v in C^n with c v = exp(2 pi i/h)^-1 v and pi(v) = e_n. Let s in C^n and R0 real with |t| <= R0 for each root t of s. Then there is a map x from C to C^n with these properties. x is continuous on Out(R0), pi(x(w)) = s + e^w e_n on Out(R0), and e^{-w/h} x(w) -> v as Re w -> infinity (this is called a lift on Out(R0)). x is analytic at each point of Out(R0). x(w + 2 pi i) = c^{-1} x(w) for w in Out(R0). For each R' >= R0, each lift x' on Out(R') is equal to x on Out(R'). If s = 0, then x(w) = e^{w/h} v on Out(R0).
  Reader verdict: FAITHFUL
-/

/-! # Lifts of outer paths

-/

set_option linter.unusedSectionVars false

set_option linter.style.haveILetI false

set_option linter.deprecated false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder

namespace ComplexParking

namespace Printed

open NCL NCL.CRG NCL.CRG.Rp ComplexParking.WellGen

open NCL.CRG.CDat

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}

/-- the part `R > R0` of the universal covering of `ℂ \ {0}`; the point `(R, φ)` is `w = log R + i φ` -/
def Out (R0 : ℝ) : Set ℂ := {w | R0 < Real.exp w.re}

/-- `x` is a continuous lift of `s + t e_n`, `t = e^w`, on `R > R0`, and `x = t^(1/h) (v + o(1))` for `R → ∞`, uniformly in `φ` -/
structure IsLiftAt (f : Fin n → MvPolynomial (Fin n) ℂ) (last : Fin n) (h : ℕ) (v s : Fin n → ℂ) (R0 : ℝ) (x : ℂ → Fin n → ℂ) : Prop where
  cont : ContinuousOn x (Out R0)
  lies : ∀ w ∈ Out R0, Pm f (x w) = s + Complex.exp w • en last
  asym : Tendsto (fun w => Complex.exp (-(w / h)) • x w) (comap Complex.re atTop) (𝓝 v)

theorem out_eq {R0 : ℝ} (h0 : 0 < R0) : Out R0 = {w : ℂ | Real.log R0 < w.re} := by
  ext w; exact (Real.log_lt_iff_lt_exp h0).symm

theorem out_univ {R0 : ℝ} (h0 : R0 ≤ 0) : Out R0 = Set.univ := Set.eq_univ_of_forall fun w => lt_of_le_of_lt h0 (Real.exp_pos _)

theorem out_convex (R0 : ℝ) : Convex ℝ (Out R0) := by
  rcases le_or_gt R0 0 with h0 | h0
  · rw [out_univ h0]; exact convex_univ
  · rw [out_eq h0]; exact convex_halfSpace_re_gt _

theorem out_open (R0 : ℝ) : IsOpen (Out R0) := isOpen_lt continuous_const (Real.continuous_exp.comp Complex.continuous_re)

theorem out_ev (R0 : ℝ) : ∀ᶠ w in comap Complex.re atTop, w ∈ Out R0 := (Real.tendsto_exp_atTop.eventually_gt_atTop R0).comap _

theorem out_ne (R0 : ℝ) : (comap Complex.re atTop).NeBot := by
  refine Filter.comap_neBot fun t ht => ?_
  obtain ⟨a, ha⟩ := (atTop_neBot : (atTop : Filter ℝ).NeBot).nonempty_of_mem ht
  exact ⟨(a : ℂ), by simpa using ha⟩

/-- **Lemma 6.1.** Let all roots of `s` have an absolute value `≤ R0`. There is exactly one continuous lift `x_s` of `s + t e_n` on `R > R0` with `x_s = t^(1/h) (v + o(1))`. It is holomorphic, `x_s(R, φ + 2π) = c⁻¹ x_s(R, φ)`,
its restriction to `R > R'` for `R' ≥ R0` is the only such function there, and for `s = 0` it is `t^(1/h) v`. -/
theorem lemma_lift (S : Setting W f d θ ds last h) {c : W} {v : Fin n → ℂ} (hcv : mat c *ᵥ v = (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ • v) (hv : Pm f v = en last)
    (s : Fin n → ℂ) {R0 : ℝ} (hR0 : ∀ t, IsRt W f last s t → ‖t‖ ≤ R0) :
    ∃ x, IsLiftAt f last h v s R0 x ∧ (∀ w ∈ Out R0, AnalyticAt ℂ x w) ∧ (∀ w ∈ Out R0, x (w + 2 * Real.pi * Complex.I) = mat c⁻¹ *ᵥ x w) ∧
      (∀ R', R0 ≤ R' → ∀ x', IsLiftAt f last h v s R' x' → Set.EqOn x' x (Out R')) ∧ (s = 0 → ∀ w ∈ Out R0, x w = Complex.exp (w / h) • v) := by
  haveI := S.fin.finite
  haveI := Fintype.ofFinite W
  have hvr : ∀ w : W, mat w *ᵥ v = v → w = 1 := (free_iff S v).mpr (lemma_regular S v hv)
  obtain ⟨D, μ, hμ, rfl, rfl, rfl, rfl, hR, h6, h7, h8⟩ := S.dat
  have hact : ∀ w x, D.act w x = mat w *ᵥ x := fun w x => by rw [act_apply, hR]
  have hh : (D.h : ℂ) ≠ 0 := by exact_mod_cast D.h_pos.ne'
  let q : ℂ → Fin n → ℂ := fun w => s + Complex.exp w • en D.last
  have hqd : Differentiable ℂ q := by
    rw [differentiable_pi]; intro i
    exact (differentiable_const _).add (Complex.differentiable_exp.mul_const _)
  have hQ : ∀ w ∈ Out R0, q w ∈ D.Q := by
    intro w hw
    have h1 : ¬ IsRt W D.p D.last s (Complex.exp w) := fun h1 => by
      have := hR0 _ h1
      rw [Complex.norm_exp] at this; exact absurd hw (not_lt.mpr this)
    rw [isRt_iff hR, not_not, ← D.mem_Q_iff_K, neg_smul, sub_neg_eq_add] at h1; exact h1
  have hne : ∃ w0 : ℂ, w0 ∈ Out R0 := by
    haveI := out_ne R0; exact (out_ev R0).exists
  -- the uniqueness
  have huniq : ∀ R', R0 ≤ R' → ∀ x x', IsLiftAt D.p D.last D.h v s R' x → IsLiftAt D.p D.last D.h v s R' x' → Set.EqOn x' x (Out R') := by
    intro R' hR' x x' H H'
    haveI := out_ne R'
    obtain ⟨g, hg⟩ := D.lift_unique (out_convex R').isPreconnected (out_ev R').exists (fun w hw => hQ w (lt_of_le_of_lt hR' hw)) (q := q) ⟨H.cont, H.lies⟩ ⟨H'.cont, H'.lies⟩
    have h1 : Tendsto (fun w => Complex.exp (-(w / D.h)) • x' w) (comap Complex.re atTop) (𝓝 (D.act g v)) := by
      refine (((D.act g).continuous_of_finiteDimensional.tendsto _).comp H.asym).congr' ?_
      filter_upwards [out_ev R'] with w hw
      rw [Function.comp, map_smul, hg w hw]
    have h2 := tendsto_nhds_unique h1 H'.asym
    rw [hact] at h2
    intro w hw
    rw [hg w hw, hvr g h2, act_one]
  -- the existence
  obtain ⟨w0, hw0⟩ := hne
  obtain ⟨y0, hy0⟩ := D.P_surj (q w0)
  obtain ⟨g, hg, -⟩ := D.exists_lift (out_convex R0) (out_open R0) hqd.continuous.continuousOn hQ hw0 hy0
  have hbas : (comap Complex.re atBot).HasBasis (fun r : ℝ => r < 0) (fun r => {u : ℂ | u.re < r - |Real.log (max R0 1)|}) := by
    have e1 : (atBot : Filter ℝ).HasBasis (fun r => r < 0) (fun r => Set.Iio (r - |Real.log (max R0 1)|)) := by
      refine atBot_basis_Iio.to_hasBasis (fun r _ => ⟨min r (-1), (min_le_right _ _).trans_lt (by norm_num), Set.Iio_subset_Iio ?_⟩) fun r _ => ⟨_, trivial, subset_rfl⟩
      have := abs_nonneg (Real.log (max R0 1)); have := min_le_left r (-1); linarith
    exact e1.comap Complex.re
  have hneg : ∀ r < (0 : ℝ), ∀ u : ℂ, u.re < r - |Real.log (max R0 1)| → -u ∈ Out R0 := by
    intro r hr u hu
    have h1 : 0 < max R0 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have h2 : Real.log (max R0 1) < (-u).re := by
      rw [Complex.neg_re]; have := le_abs_self (Real.log (max R0 1)); linarith
    exact lt_of_le_of_lt (le_max_left _ _) ((Real.log_lt_iff_lt_exp h1).mp h2)
  let q' : ℂ → Fin n → ℂ := fun u => D.sc (Complex.exp (u / D.h)) (q (-u))
  have hex : ∀ (u : ℂ) (j : Fin n), Complex.exp (u / D.h) ^ D.d j = Complex.exp ((D.d j : ℂ) / D.h * u) := fun u j => by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  have hlim0 : ∀ j : Fin n, Tendsto (fun u : ℂ => Complex.exp (u / D.h) ^ D.d j) (comap Complex.re atBot) (𝓝 0) := by
    intro j
    simp only [hex]
    refine Complex.tendsto_exp_comap_re_atBot.comp ?_
    rw [tendsto_comap_iff]
    have hpos : (0 : ℝ) < (D.d j : ℝ) / D.h := by
      have h1 : 0 < D.d j := by have := D.d_ge j; omega
      have h2 := D.h_pos
      positivity
    have h1 : (Complex.re ∘ fun u : ℂ => (D.d j : ℂ) / D.h * u) = fun u : ℂ => (D.d j : ℝ) / D.h * u.re := by
      funext u
      have : (D.d j : ℂ) / D.h = (((D.d j : ℝ) / D.h : ℝ) : ℂ) := by push_cast; rfl
      rw [Function.comp, this, Complex.re_ofReal_mul]
    rw [h1]
    exact (tendsto_id.const_mul_atBot hpos).comp tendsto_comap
  have hq' : Tendsto q' (comap Complex.re atBot) (𝓝 (en D.last)) := by
    rw [tendsto_pi_nhds]
    intro j
    have h1 : ∀ u, q' u j = Complex.exp (u / D.h) ^ D.d j * s j + en D.last j := by
      intro u
      change _ * (s j + Complex.exp (-u) * en D.last j) = _
      by_cases hj : j = D.last
      · subst hj
        have h2 : Complex.exp (u / D.h) ^ D.d D.last * Complex.exp (-u) = 1 := by
          rw [hex, D.d_last, div_self hh, one_mul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
        rw [mul_add, ← mul_assoc, h2, one_mul]
      · have : en D.last j = 0 := Pi.single_eq_of_ne hj _
        rw [this, mul_zero, add_zero, add_zero]
    simp only [h1]
    have h2 := ((hlim0 j).mul_const (s j)).add_const (en D.last j)
    rwa [zero_mul, zero_add] at h2
  obtain ⟨y, hy1, hy2⟩ := lift_limit' (D := D) (f := fun u => Complex.exp (u / D.h) • g (-u)) hbas (fun r => (convex_halfSpace_re_lt _).isPreconnected)
    (fun r => ⟨((r - |Real.log (max R0 1)| - 1 : ℝ) : ℂ), by simp⟩) hq' fun r hr => ⟨by
      have h3 : ContinuousOn (fun u : ℂ => g (-u)) {u : ℂ | u.re < r - |Real.log (max R0 1)|} := hg.1.comp continuous_neg.continuousOn fun u hu => hneg r hr u hu
      have h4 : ContinuousOn (fun u : ℂ => Complex.exp (u / D.h)) {u : ℂ | u.re < r - |Real.log (max R0 1)|} := by fun_prop
      exact h4.smul h3, fun u hu => by
      rw [D.P_smul, hg.2 _ (hneg r hr u hu)]⟩
  obtain ⟨g1, hg1⟩ := D.orbit (x := y) (x' := v) (hy1.trans hv.symm)
  have hflip : Tendsto (fun w : ℂ => -w) (comap Complex.re atTop) (comap Complex.re atBot) := by
    rw [tendsto_comap_iff]
    exact tendsto_neg_atTop_atBot.comp tendsto_comap
  have hL : IsLiftAt D.p D.last D.h v s R0 (fun w => D.act g1 (g w)) := by
    refine ⟨(hg.act g1).1, (hg.act g1).2, ?_⟩
    have h1 := ((D.act g1).continuous_of_finiteDimensional.tendsto _).comp (hy2.comp hflip)
    rw [hg1] at h1
    refine h1.congr fun w => ?_
    simp only [Function.comp, neg_neg, map_smul, neg_div]
  have hshift : ∀ w : ℂ, w ∈ Out R0 → w + 2 * Real.pi * Complex.I ∈ Out R0 := fun w hw => by
    change R0 < Real.exp (w + 2 * Real.pi * Complex.I).re
    have : (w + 2 * Real.pi * Complex.I).re = w.re := by simp
    rw [this]; exact hw
  refine ⟨_, hL, fun w hw => ?_, fun w hw => ?_, fun R' hR' x' H' => ?_, fun hs w hw => ?_⟩
  · exact D.lift_analytic (out_open R0) hqd hQ (hg.act g1) hw
  · -- `c x(w + 2πi)` is a second lift
    have H2 : IsLiftAt D.p D.last D.h v s R0 (fun w => D.act c (D.act g1 (g (w + 2 * Real.pi * Complex.I)))) := by
      refine ⟨((D.act c).continuous_of_finiteDimensional).comp_continuousOn (hL.cont.comp (by fun_prop) hshift), fun w hw => ?_, ?_⟩
      · change D.P (D.act c _) = _
        rw [D.P_act]
        have := hL.lies _ (hshift w hw)
        rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one] at this; exact this
      · have hsh : Tendsto (fun w : ℂ => w + 2 * Real.pi * Complex.I) (comap Complex.re atTop) (comap Complex.re atTop) := by
          rw [tendsto_comap_iff]
          refine tendsto_comap.congr fun w => ?_
          simp
        have h1 := (((D.act c).continuous_of_finiteDimensional.tendsto _).comp (hL.asym.comp hsh)).const_smul (Complex.exp (2 * Real.pi * Complex.I / D.h))
        rw [hact c v, hcv, smul_inv_smul₀ (Complex.exp_ne_zero _)] at h1
        refine h1.congr fun w => ?_
        simp only [Function.comp, map_smul, smul_smul, ← Complex.exp_add]
        congr 2; ring
    have h1 := huniq R0 le_rfl _ _ hL H2 hw
    have h2 := congrArg (D.act c⁻¹) h1
    beta_reduce at h2
    rw [← act_mul, inv_mul_cancel, act_one, hact c⁻¹] at h2
    exact h2
  · exact huniq R' hR' _ _ ⟨hL.cont.mono fun w hw => lt_of_le_of_lt hR' hw, fun w hw => hL.lies w (lt_of_le_of_lt hR' hw), hL.asym⟩ H'
  · subst hs
    refine (huniq R0 le_rfl _ (fun w => Complex.exp (w / D.h) • v) hL ⟨by fun_prop, fun w hw => ?_, ?_⟩ hw).symm
    · change D.P _ = _
      rw [D.P_smul, show D.P v = en D.last from hv, zero_add]
      funext j
      change Complex.exp (w / D.h) ^ D.d j * en D.last j = Complex.exp w * en D.last j
      by_cases hj : j = D.last
      · subst hj; rw [hex, D.d_last, div_self hh, one_mul]
      · have : en D.last j = 0 := Pi.single_eq_of_ne hj _
        rw [this, mul_zero, mul_zero]
    · refine tendsto_const_nhds.congr fun w => ?_
      rw [smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul]

end Printed

end ComplexParking
