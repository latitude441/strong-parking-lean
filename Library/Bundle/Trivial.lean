/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Bundle.Degrees
public import Library.Bundle.Circuits

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Proposition 7.3 of "The Strong Parking Conjecture for reflection groups".

Objects. W is a finite irreducible complex reflection group on C^n that satisfies the duality of degrees and codegrees: f_1..f_n are basic invariants of degrees d_i, theta_1..theta_n are basic equivariant maps, h is the largest degree, and d_i + d_i* = h (this is the structure Setting). pi(x) = (f_1(x), ..., f_n(x)), and e is the last unit vector. (M0, M1) is a pencil: J(x) F(x) = M0 + f_last(x) M1, with entries that do not depend on the last invariant. c in W and v in C^n satisfy c v = e^{-2 pi i / h} v and pi(v) = e. Z is a finite set of complex numbers, p : Y -> C minus Z the universal covering with end j and deck transformation d_inf at infinity, and d_z a loop transformation for z in Z. RtsIn Z s says that every t with s + t e in the discriminant is in Z. IsRho s rho says: there is a continuous x : Y -> C^n with pi(x(y)) = s + p(y) e, with e^{-w/h} x(j(w)) -> v as Re w -> infinity, and with x(delta y) = rho(delta) x(y).

First part. For s with all roots in Z the line s + t e, t not in Z, is outside the discriminant, so it lifts through pi to a map x_s on Y; the lift with the given asymptotics at infinity is unique and it is equivariant for exactly one homomorphism rho_s (xs_rho).

The image lies in the stated set. The asymptotics and c v = e^{-2 pi i/h} v give rho_s(d_inf) = c^{-1}. The rank of 1 - rho_s(d_z) is the multiplicity of z as a root of the monic polynomial of degree n in t whose roots are the roots of s, so the sum of these ranks is n (lemma_type).

R is injective: two parameters s with the same homomorphism have the same x_s, by the uniqueness statement for the bounded sections with this asymptotic behaviour, hence the same s (lemma_inj).

R is surjective. Let rho satisfy rho(d_inf) = c^{-1} and sum over Z of rank(1 - rho(d_z)) = n. Each rho(d_z) has finite order. So there are matrices Ce_z and exponents te_z(k) in [0,1) that diagonalize it, and the number of exponents that are not 0 is rank(1 - rho(d_z)); in the same way for c^{-1} with exponents b_k at infinity. The angle identity (yang_eq) gives the total sum of the exponents at the points of Z. One chooses the exponents at infinity with total equal to that sum minus (n - 1), with b_{k0} = 1/h in the direction of v and b_k < 0 for the other k. The gluing theorem yglue then gives a frame F on Y with integers e_k at infinity, and the comparison of the degree of det F (ydeg) shows that the sum of the e_k is such that at least one column m has e_m <= 0. That column f0 of F is a holomorphic equivariant map on Y that is bounded near the points of Z, and at infinity e^{-w/h} f0(j(w)) tends to a multiple a v. If a = 0, then f0 vanishes by the lemma that a bounded section which tends to 0 after this scaling is 0 (zero_two); but F is invertible, so a is not 0. Put g = f0/a. The invariants f_i(g) are invariant under the deck group, so they are functions of t in C minus Z, bounded near Z, hence entire; their growth at infinity is less than linear for i not last, and f_last(g) grows as t. Hence f_i(g) = s_i + delta_{i,last} t for one s (inv_desc, entire_affine). So g is a lift of the line s + t e with the correct asymptotics.

It remains to show that all roots of s are in Z. If t0 is a root that is not in Z, then g is a single-valued analytic lift near t0. So the loop about t0 has trivial monodromy, and the rank of 1 minus this monodromy is 0. By the local monodromy lemma (lemma_monodromy_two) this rank is the multiplicity of the root t0, which is at least 1. This is a contradiction. So s is in the domain, g = x_s, and rho_s = rho by equivariance.

HolAt.smul: a multiple of F o p is (a F) o p. HolAt.cont: g is locally F o p with F analytic, hence continuous, and p is continuous.

=== STATEMENTS
* HolAt.smul : For any map p : Y -> C minus Z (Z finite): if g : Y -> C^n is holomorphic at y (near y, g = F o p with F analytic at p(y)) and a is a complex number, then y -> a g(y) is holomorphic at y.
  Reader verdict: FAITHFUL
* HolAt.cont : Let p be the universal covering of C minus Z. If g : Y -> C^n is holomorphic at every point of Y, then g is continuous.
  Reader verdict: FAITHFUL
* proposition_triv : Let W, f, d, theta, d*, last, h be a Setting (W a finite irreducible non-trivial complex reflection group on C^n, basic invariants f with degrees d in increasing order, basic equivariant fields theta, h = d_last, d_i + d*_i = h for all i) and (M0, M1) a pencil for f, theta. Let c in W and v in C^n satisfy c v = (e^{2 pi i / h})^{-1} v and pi(v) = e_last. Let Z be a finite set of complex numbers (it may be empty), p the universal covering of C minus Z, j an end of p, d_inf its deck transformation, and d_z a loop transformation for each z in Z. Then (1) for each s in C^n with all roots in Z there is exactly one homomorphism rho from the deck group to W with IsRho s rho; (2) for every function R from C^n to such homomorphisms with IsRho s R(s) for all s with all roots in Z, R is a bijection from {s : all roots of s are in Z} onto {rho : rho(d_inf) = c^{-1} and the sum over z in Z of rank(1 - rho(d_z)) is n}.
  Reader verdict: FAITHFUL
-/

/-! # The bundle is trivial

-/

set_option linter.unusedSectionVars false

set_option linter.style.haveILetI false

set_option linter.deprecated false

set_option autoImplicit false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder

namespace ComplexParking

namespace Printed

open NCL NCL.CRG NCL.CRG.Rp ComplexParking.WellGen

open NCL.CRG.CDat

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}

variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}

variable {Z : Finset ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Bs Z} {j : ℂ → Y}

theorem HolAt.smul {g : Y → Fin n → ℂ} {y : Y} (hg : HolAt p g y) (a : ℂ) : HolAt p (fun y => a • g y) y := by
  obtain ⟨F, h1, h2⟩ := hg
  exact ⟨fun t => a • F t, ((analyticAt_const (v := a)).smul h1).congr (Eventually.of_forall fun _ => rfl), h2.mono fun y' e => by beta_reduce; rw [e]⟩

theorem HolAt.cont (H : IsUCov Z p) {g : Y → Fin n → ℂ} (hg : ∀ y, HolAt p g y) : Continuous g := continuous_iff_continuousAt.mpr fun y => by
  obtain ⟨F, h1, h2⟩ := hg y
  exact (ContinuousAt.comp (f := fun y' : Y => (p y' : ℂ)) h1.continuousAt (pcont H).continuousAt).congr (h2.mono fun y' e => e.symm)

/-- each homomorphism of the type `n` with `ρ(δ_∞) = c⁻¹` is a `ρ_s` -/
theorem rho_surj (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {c : W} {v : Fin n → ℂ} (hcv : mat c *ᵥ v = (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ • v) (hv : Pm f v = en last)
    (H : IsUCov Z p) (hj : IsEnd p j) {δi : deck p} (hδi : IsDinf p j δi) {dz : ℂ → deck p} (hdz : ∀ z ∈ Z, IsLoop p z (dz z)) {ρ : deck p →* W} (hρ : ρ δi = c⁻¹)
    (hlen : ∑ z ∈ Z, (1 - mat (ρ (dz z))).rank = n) : ∃ s, RtsIn W f last Z s ∧ IsRho f last h v p j s ρ := by
  classical
  haveI := S.fin.finite
  haveI := Fintype.ofFinite W
  haveI := H.sc
  choose Ce te hCe hte hse hce using fun z : ℂ => (rpG W).spec (ρ (dz z))
  obtain ⟨Cc, tc, hCc, htc, hsc, -⟩ := (rpG W).spec (ρ δi)
  have hh0 : (0 : ℝ) < h := by exact_mod_cast S.h_pos
  have hinv : ∀ k, 1 / (h : ℝ) ≤ tc k := inv_ang S hcv hv hCc htc (by rw [← hρ]; exact hsc)
  have hpos : ∀ k, tc k ≠ 0 := fun k => ((by positivity : (0 : ℝ) < 1 / h).trans_le (hinv k)).ne'
  have hang := yang_eq (D := rpG W) NCL.bgSplit H hj hδi hdz (fun z _ => hCe z) (fun z _ => hte z) (fun z _ => hse z) (fun z _ => hce z) hCc htc hsc hpos (by simp only [rpG_cod]; exact hlen)
  -- the exponents at infinity
  obtain ⟨b, k0, β, hsb, hb, hb0, hbn, hβ⟩ : ∃ (b : Fin n → ℝ) (k0 : Fin n) (β : ℂ), (rpG W).R (ρ δi) * Cc = Cc * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * b k)) ∧ ∑ k, b k = ∑ k, tc k - (n - 1) ∧
      b k0 = 1 / h ∧ (∀ k, k ≠ k0 → b k < 0) ∧ (fun i => Cc i k0) = β • v := by
    obtain ⟨D, μ, l, -, -, -, -, a4, a5, -, -, a8, -, -, a11⟩ := dat' S hcv hv
    obtain ⟨b, k0, β, c1, c2, c3, c4, c5⟩ := D.specInf hCc htc (by rw [a5, a8, ← hρ]; exact hsc)
    refine ⟨b, k0, β * l, by rw [a5, a8, ← hρ] at c1; exact c1, by rw [c2, Fintype.card_fin], by rw [c3, a4], c4, by rw [c5, a11, smul_smul]⟩
  obtain ⟨e, F, φ, K, R1, y1, y2, y3, y4, y5, y6⟩ := yglue NCL.bgSplit H hj hδi hdz (fun z _ => hCe z) (fun z _ => hse z) hCc hsb
  have Q : GF (rpG W) ρ j dz Ce te Cc b e F φ K R1 := ⟨y1, y2, y3, y4, y5, y6⟩
  have hdeg := ydeg H hj (fun z _ => hCe z) (fun z _ k => (hte z k).1) (fun z _ => hse z) hCc Q
  obtain ⟨m, hm⟩ : ∃ m, e m ≤ 0 := by
    by_contra hc; push Not at hc
    have h1 : (n : ℝ) ≤ ∑ k, (e k : ℝ) := by
      calc (n : ℝ) = ∑ _k : Fin n, (1 : ℝ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun k _ => by exact_mod_cast hc k
    linarith
  obtain ⟨c1, c2, c3⟩ := Q.col H (fun z _ k => (hte z k).1) m
  set f0 : Y → Fin n → ℂ := fun y i => F y i m with hf0
  let gI : ℂ → Fin n → ℂ := fun w k => Complex.exp (b k * w) * (K (Complex.exp (-w)) k m * Complex.exp (e m * w))
  have hfI : ∀ w : ℂ, R1 < w.re → f0 (j w) = Cc *ᵥ gI w := by
    intro w hw
    rw [hf0]; beta_reduce
    rw [y6 w hw, Matrix.mul_assoc, colmul]
    simp only [mul_diagonal]; rfl
  let xI : Fin n → ℂ := fun k => if k = k0 ∧ e m = 0 then K 0 k m else 0
  have hH : ∀ k, Tendsto (fun w : ℂ => K (Complex.exp (-w)) k m) (comap Complex.re atTop) (𝓝 (K 0 k m)) := fun k => ((y3 k m).continuousAt.tendsto).comp eln
  have hem : (e m : ℝ) ≤ 0 := by exact_mod_cast hm
  have hlimI : Tendsto (fun w => Complex.exp (-(w / h)) • f0 (j w)) (comap Complex.re atTop) (𝓝 (Cc *ᵥ xI)) := by
    have h1 : Tendsto (fun w => fun k => Complex.exp (((b k - 1 / h + e m : ℝ) : ℂ) * w) * K (Complex.exp (-w)) k m) (comap Complex.re atTop) (𝓝 xI) := by
      rw [tendsto_pi_nhds]; intro k
      by_cases hk : k = k0 ∧ e m = 0
      · simp only [xI, if_pos hk]
        refine (hH k).congr fun w => ?_
        rw [hk.1, hb0, hk.2]; simp
      · simp only [xI, if_neg hk]
        have hneg : b k - 1 / h + e m < 0 := by
          have hp : (0 : ℝ) < 1 / h := by positivity
          by_cases hk' : k = k0
          · have : e m ≠ 0 := fun h' => hk ⟨hk', h'⟩
            have h2 : (e m : ℝ) < 0 := lt_of_le_of_ne hem (by exact_mod_cast this)
            rw [hk', hb0]; linarith
          · linarith [hbn k hk']
        simpa using (el hneg).mul (hH k)
    have hcts : Continuous fun x : Fin n → ℂ => Cc *ᵥ x := by fun_prop
    refine ((hcts.tendsto xI).comp h1).congr' ?_
    filter_upwards [preimage_mem_comap (Ioi_mem_atTop R1)] with w hw
    rw [hfI w hw, ← mulVec_smul]
    simp only [Function.comp]
    congr 1; funext k
    simp only [gI, Pi.smul_apply, smul_eq_mul]
    rw [show ((b k - 1 / h + e m : ℝ) : ℂ) * w = -(w / h) + b k * w + e m * w by push_cast; ring, Complex.exp_add, Complex.exp_add]; ring
  obtain ⟨a, ha⟩ : ∃ a : ℂ, Cc *ᵥ xI = a • v := by
    refine ⟨(if e m = 0 then K 0 k0 m else 0) * β, ?_⟩
    have h1 : xI = Pi.single k0 (if e m = 0 then K 0 k0 m else 0) := by
      funext k; simp only [xI]
      by_cases hk : k = k0
      · subst hk; simp
      · simp [hk]
    rw [h1, mulVec_single, mul_smul, ← hβ]; funext i; simp [mul_comm]
  rw [ha] at hlimI
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hlimI
    obtain ⟨y0⟩ : Nonempty Y := inferInstance
    refine c3 y0 (zero_two (h := h) H hj hδi c1 c2 hCc hsc (fun k => ⟨hinv k, (htc k).2⟩) (fun ε hε => ?_) y0)
    obtain ⟨R2, -, hR2⟩ := ((atTop_basis_Ioi).comap Complex.re).eventually_iff.mp (Metric.tendsto_nhds.mp hlimI ε hε)
    refine ⟨R2, fun w hw _ _ => ?_⟩
    have h2 := (hR2 (x := w) hw).le
    rw [dist_zero_right, norm_smul, Complex.norm_exp] at h2
    have h3 : (-(w / h)).re = -(w.re / h) := by simp
    rw [h3, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h2
    linarith
  -- the normalized section
  let g : Y → Fin n → ℂ := fun y => a⁻¹ • f0 y
  have g1 : IsEqv (rpG W) ρ g := ⟨fun y => (c1.hol y).smul _, fun δ y => by simp only [g]; rw [c1.eqv, map_smul]⟩
  have g2 : Bdd p g := fun z hz => by
    obtain ⟨C, hC⟩ := c2 z hz
    exact ⟨‖a⁻¹‖ * C, hC.mono fun t ht y hy => by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (ht y hy) (norm_nonneg _)⟩
  have g3 : Tendsto (fun w => Complex.exp (-(w / h)) • g (j w)) (comap Complex.re atTop) (𝓝 v) := by
    have h1 := hlimI.const_smul a⁻¹
    rw [smul_smul, inv_mul_cancel₀ ha0, one_smul] at h1
    exact h1.congr fun w => smul_comm _ _ _
  have hdlt : ∀ i, i ≠ last → d i < h := by
    obtain ⟨D, μ, hμ, a1, a2, a3, a4, -⟩ := S.dat
    intro i hi; rw [← a2, ← a4]; exact D.d_lt i (by rw [a3]; exact hi)
  -- the basic invariants along the section
  have key : ∀ i, ∃ q : ℂ, ∀ y, eval (g y) (f i) = q + en last i * (p y : ℂ) := by
    intro i
    obtain ⟨Φ, h1, h2⟩ := inv_desc H g1 g2 (f i) fun w x => S.inv.inv i w x
    have h3 : Tendsto (fun w => (Complex.exp w)⁻¹ * eval (g (j w)) (f i)) (comap Complex.re atTop) (𝓝 (en last i)) := by
      have h4 : Tendsto (fun w => eval (Complex.exp (-(w / h)) • g (j w)) (f i)) (comap Complex.re atTop) (𝓝 (en last i)) := by
        have := ((MvPolynomial.continuous_eval (f i)).tendsto _).comp g3
        rwa [show eval v (f i) = en last i from congrFun hv i] at this
      have h5 : ∀ w, (Complex.exp w)⁻¹ * eval (g (j w)) (f i) = Complex.exp ((((d i : ℝ) / h - 1 : ℝ) : ℂ) * w) * eval (Complex.exp (-(w / h)) • g (j w)) (f i) := by
        intro w
        rw [NCL.Dat.hom_eval (S.inv.hom i) (Complex.exp _) (g (j w)), ← mul_assoc, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_neg]
        congr 2; push_cast; ring
      simp only [h5]
      by_cases hi : i = last
      · subst hi
        have : ((d i : ℝ) / h - 1) = 0 := by rw [← S.top, div_self hh0.ne', sub_self]
        simpa [this] using h4
      · have hneg : (d i : ℝ) / h - 1 < 0 := by
          have h6 : d i < h := hdlt i hi
          have : (d i : ℝ) < h := by exact_mod_cast h6
          rw [sub_neg, div_lt_one hh0]; exact this
        have h7 : en last i = 0 := Pi.single_eq_of_ne hi _
        rw [h7] at h4 ⊢
        simpa using (el hneg).mul h4
    refine ⟨Φ 0, fun y => ?_⟩
    rw [h2]
    refine entire_affine h1 ((h3.comp log_tendsto).congr' ?_) _
    filter_upwards [log_tendsto.eventually (out_ev (RZ Z)), tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with t ht ht0
    rw [Function.comp, h2, hj.2 _ ht, Complex.exp_log (norm_pos_iff.mp ht0)]
  choose s hs using key
  have hP : ∀ y, Pm f (g y) = s + (p y : ℂ) • en last := fun y => by
    funext i; rw [Pm, hs, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  refine ⟨s, fun t0 ht0 => ?_, g, ⟨HolAt.cont H g1.hol, hP, g3⟩, fun δ y => by rw [g1.eqv, rpG_act]⟩
  -- a root outside of `Z`: the monodromy around it is trivial
  by_contra hz
  obtain ⟨y0, hy0⟩ := H.surj ⟨t0, hz⟩
  obtain rfl : (p y0 : ℂ) = t0 := congrArg Subtype.val hy0
  obtain ⟨r, l, hr, -, hl, -, -⟩ := sect H y0
  obtain ⟨r', hr', hsep⟩ := loop_rad (Rm last M0 M1 s).toFinset (p y0 : ℂ)
  set r0 := min (r / 2) r' with hr0
  have hr00 : 0 < r0 := lt_min (by linarith) hr'
  have hsm : SmallR W f last s (p y0) r0 := ⟨hr00, fun t' ht' hne => (min_le_right _ _).trans_lt (hsep t' (Multiset.mem_toFinset.mpr ((isRt_iff_mem S hM s t').mp ht')) hne)⟩
  have hin : ∀ φ : ℝ, (p y0 : ℂ) + r0 * Complex.exp (φ * Complex.I) ∈ Metric.ball (p y0 : ℂ) r := fun φ => by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg hr00.le, mul_one]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hγ : IsCirc f last s (p y0) r0 fun φ => g (l ((p y0 : ℂ) + r0 * Complex.exp (φ * Complex.I))) := by
    refine ⟨(HolAt.cont H g1.hol).comp (hl.1.comp_continuous (by fun_prop) hin), fun φ => ?_⟩
    rw [hP, hl.2 _ (hin φ)]; rfl
  have h1 := ((lemma_monodromy_two S hM s (p y0) (g y0) (hP y0) hsm).2 _ hγ).2 1 (by rw [mat_one, one_mulVec]; simp)
  have h2 := h1.2.1
  rw [mat_one, sub_self, Matrix.rank_zero] at h2
  exact Multiset.count_eq_zero.mp h2.symm ((isRt_iff_mem S hM s _).mp ht0)

/-- **Proposition 7.3 (spine:prop:triv)** for a general finite set `Z`. The map `s ↦ ρ_s` is defined on the set of the points `s` with all roots in `Z`, and it is a bijection onto the set of the homomorphisms `ρ : Π_Z → W` with `ρ(δ_∞) = c⁻¹` and `∑ rk(1 - ρ(δ_z)) = n`. -/
theorem proposition_triv (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {c : W} {v : Fin n → ℂ} (hcv : mat c *ᵥ v = (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ • v) (hv : Pm f v = en last)
    (H : IsUCov Z p) (hj : IsEnd p j) {δi : deck p} (hδi : IsDinf p j δi) {dz : ℂ → deck p} (hdz : ∀ z ∈ Z, IsLoop p z (dz z)) :
    (∀ s, RtsIn W f last Z s → ∃! ρ : deck p →* W, IsRho f last h v p j s ρ) ∧
    ∀ R : (Fin n → ℂ) → (deck p →* W), (∀ s, RtsIn W f last Z s → IsRho f last h v p j s (R s)) →
      Set.BijOn R {s | RtsIn W f last Z s} {ρ | ρ δi = c⁻¹ ∧ ∑ z ∈ Z, (1 - mat (ρ (dz z))).rank = n} := by
  have h1 : ∀ s, RtsIn W f last Z s → ∃! ρ : deck p →* W, IsRho f last h v p j s ρ := fun s hs => by
    obtain ⟨x, hx, hu, -, ρ, r1, r2, -⟩ := xs_rho S hcv hv H hj hs
    exact ⟨ρ, ⟨x, hx, r1⟩, fun ρ' ⟨x', hx', r'⟩ => r2 ρ' (by obtain rfl := hu x' hx'; exact r')⟩
  refine ⟨h1, fun R hR => ⟨fun s hs => ?_, fun s hs s' hs' he => ?_, fun ρ hρ => ?_⟩⟩
  · exact (lemma_type S hM hcv hv H hj hδi hdz hs (hR s hs)).2
  · exact lemma_inj S hcv hv H hj hs hs' (hR s hs) (by rw [he]; exact hR s' hs')
  · obtain ⟨s, hs, hρ'⟩ := rho_surj S hM hcv hv H hj hδi hdz hρ.1 hρ.2
    exact ⟨s, hs, (h1 s hs).unique (hR s hs) hρ'⟩

end Printed

end ComplexParking
