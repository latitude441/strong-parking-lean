/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Statements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Paper: "The Strong Parking Conjecture for reflection groups".

=== PRINTED TEXT
* Section 7.2, before Proposition 7.3 (section_rank_one) :
For $n = 1$ and $Z = \{z\}$ the section is $(t-z)^{1/h}v$.

=== HAND PROOF
Existence. Let rho be a homomorphism with rho(delta_inf) = c^(-1) and rk(1 - rho(delta_z)) = 1. By Proposition 7.3 (rho_surj) there are a point s with all roots in {z} and a lift x of the line s + t e_1 with the monodromy rho and x = t^(1/h)(v + o(1)). As n = 1, x = a v with a function a, and f_1(x) = a^h f_1(v) = a^h. So a^h = s + t. The point x = 0 is fixed by rho(delta_z) != 1, so -s is a root, and s = -z. So a^h = t - z. The function a v is bounded near z, because the elements of W are roots of unity and |a|^h = |t - z|. At infinity |a|^h <= 2|t|, so |a| <= 2|t|^(1/h). So a v is a global section for beta = 1/h.
Uniqueness up to a factor. The bundle has the degree 1/h - alpha(rho(delta_z)) by Lemma 7.1, and alpha(rho(delta_z)) = alpha(c^(-1)) = 1/h by Lemma 7.2. So the bundle is O(0), and its global sections are F(y) b with b an entire function that has a limit at infinity. By the theorem of Liouville b is constant. The section a v is not 0, so each global section is a multiple of it, and each multiple is a section.

=== STATEMENTS
* section_rank_one: for a setting with n = 1, a universal covering p of C - {z}, the end j, the loops delta_inf and delta_z, a homomorphism rho into W with rho(delta_inf) = c^(-1) and rk(1 - rho(delta_z)) = 1, and the bundle of Lemma 7.1 with the exponent 1/h: there is a continuous function a on the covering with a^h = t - z and a = t^(1/h)(1 + o(1)) at infinity (this is the branch of (t - z)^(1/h)), a v is a global section, and the global sections are exactly the multiples C a v. The two conditions on rho are those of Proposition 7.3, in which the sentence is printed.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed sentence.
* section_rank_one : SAME.
-/

set_option autoImplicit false
set_option linter.all false

namespace StrongParking.TextClaims

open MvPolynomial Module Matrix Topology Filter
open ComplexParking ComplexParking.Printed
open NCL NCL.CRG NCL.CRG.Rp ComplexParking.WellGen

variable {W : Subgroup (GL (Fin 1) ℂ)} {f : Fin 1 → MvPolynomial (Fin 1) ℂ} {d : Fin 1 → ℕ} {θ : Fin 1 → Fin 1 → MvPolynomial (Fin 1) ℂ} {ds : Fin 1 → ℕ} {last : Fin 1} {h : ℕ}
variable {M0 M1 : Matrix (Fin 1) (Fin 1) (MvPolynomial (Fin 1) ℂ)}
variable {z : ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Bs {z}} {j : ℂ → Y}

theorem scal (M : Matrix (Fin 1) (Fin 1) ℂ) (x : Fin 1 → ℂ) : M *ᵥ x = M 0 0 • x := by
  funext i; fin_cases i; simp [mulVec, dotProduct]

/-- **Before Proposition 7.3**: for `n = 1` and `Z = {z}` the global section of the bundle is `(t - z)^(1/h) v`. -/
theorem section_rank_one (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {c : W} {v : Fin 1 → ℂ} (hcv : mat c *ᵥ v = (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ • v) (hv : Pm f v = en last)
    (H : IsUCov {z} p) (hj : IsEnd p j) {δi : deck p} (hδi : IsDinf p j δi) {δz : deck p} (hδz : IsLoop p z δz) {ρ : deck p →* W} (hρ : ρ δi = c⁻¹)
    (hlen : (1 - mat (ρ δz)).rank = 1) {Cc : Matrix (Fin 1) (Fin 1) ℂ} (hCc : IsUnit Cc.det) :
    ∃ a : Y → ℂ, Continuous a ∧ (∀ y, a y ^ h = p y - z) ∧ Tendsto (fun w => Complex.exp (-(w / h)) * a (j w)) (comap Complex.re atTop) (𝓝 1) ∧
      IsSec ρ j Cc (fun _ => 1 / h) Set.univ (fun y => a y • v) ∧
      ∀ g, IsSec ρ j Cc (fun _ => 1 / h) Set.univ g ↔ ∃ C : ℂ, ∀ y, g y = C • (a y • v) := by
  haveI := S.fin.finite
  haveI := Fintype.ofFinite W
  haveI := H.sc
  have hh0 := S.h_pos
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh0
  have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh0.ne'
  have hlast : last = 0 := Subsingleton.elim _ _
  -- the invariant
  have hfv : eval v (f last) = 1 := by have := congrFun hv last; simpa [Pm, en] using this
  have hfa : ∀ a : ℂ, eval (a • v) (f last) = a ^ h := fun a => by rw [NCL.Dat.hom_eval (S.inv.hom last), hfv, mul_one, ← S.top]
  have hv0 : v 0 ≠ 0 := by
    intro h0
    have h1 : v = (0 : ℂ) • v := by funext i; fin_cases i; simp [h0]
    have h2 := hfa 0
    rw [← h1, hfv, zero_pow hh0.ne'] at h2; exact one_ne_zero h2
  have hsp : ∀ x : Fin 1 → ℂ, x = (x 0 / v 0) • v := fun x => by funext i; fin_cases i; simp [hv0]
  have hent : ∀ w : W, (mat w 0 0) ^ h = 1 := fun w => by
    rw [← hfa, ← scal, S.inv.inv last w v, hfv]
  have hone : ∀ w : W, mat w 0 0 = 1 → mat w = 1 := fun w h1 => by ext i k; fin_cases i; fin_cases k; simpa using h1
  have hh1 : h ≠ 1 := by
    intro h1
    have h2 := hent (ρ δz); rw [h1, pow_one] at h2
    rw [hone _ h2, sub_self, Matrix.rank_zero] at hlen; exact zero_ne_one hlen
  set ζ := Complex.exp (2 * Real.pi * Complex.I / h) with hζ
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have hc0 : mat c 0 0 = ζ⁻¹ := by
    have h1 := congrFun ((scal _ _).symm.trans hcv) 0
    exact mul_right_cancel₀ hv0 h1
  have hci : mat (ρ δi) 0 0 = ζ := by
    rw [hρ]
    have h1 : mat c⁻¹ * mat c = 1 := by rw [← ComplexParking.mat_mul, inv_mul_cancel, ComplexParking.mat_one]
    have h2 := congrFun (congrFun h1 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_one, hc0, Matrix.one_apply_eq] at h2
    field_simp at h2; exact h2
  have hζ1 : ζ ≠ 1 := fun h1 => hh1 (by
    have h2 := Complex.isPrimitiveRoot_exp h hh0.ne'
    rw [← hζ, h1] at h2; exact h2.unique IsPrimitiveRoot.one)
  have hexp : Complex.exp (2 * Real.pi * Complex.I * ((1 / h : ℝ) : ℂ)) = ζ := by rw [hζ]; congr 1; push_cast; ring
  have hβ : mat (ρ δi) * Cc = Cc * diagonal fun k : Fin 1 => Complex.exp (2 * Real.pi * Complex.I * ((fun _ => 1 / h : Fin 1 → ℝ) k)) := by
    ext i k; fin_cases i; fin_cases k
    change (mat (ρ δi) * Cc) 0 0 = _
    rw [Matrix.mul_apply, Fin.sum_univ_one, hci]
    simp only [Fin.zero_eta, Matrix.mul_diagonal, hexp]; ring
  have hno : ∀ x : Fin 1 → ℂ, mat (ρ δi) *ᵥ x = x → x = 0 := fun x hx => by
    rw [scal, hci] at hx
    funext i; fin_cases i
    have h1 := congrFun hx 0
    have h2 : (ζ - 1) * x 0 = 0 := by simp only [Pi.smul_apply, smul_eq_mul] at h1; linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hζ1)
  -- the lift
  obtain ⟨s, hs, x, hx, hxρ⟩ := rho_surj S hM hcv hv H hj hδi (dz := fun _ => δz) (fun z' hz' => by rw [Finset.mem_singleton.mp hz']; exact hδz) hρ (by rw [Finset.sum_singleton]; exact hlen)
  obtain ⟨x', -, hu, hol, -⟩ := xs_rho S hcv hv H hj hs
  obtain rfl := hu x hx
  let a : Y → ℂ := fun y => x y 0 / v 0
  have hxa : ∀ y, x y = a y • v := fun y => hsp (x y)
  have hsz : s last = -z := by
    have h1 : IsRt W f last s (-(s last)) := by
      refine ⟨0, ⟨ρ δz, fun h1 => ?_, Matrix.mulVec_zero _⟩, ?_⟩
      · rw [h1, ComplexParking.mat_one, sub_self, Matrix.rank_zero] at hlen; exact zero_ne_one hlen
      · funext i; obtain rfl : i = last := Subsingleton.elim _ _
        have h2 := hfa 0
        rw [zero_smul, zero_pow hh0.ne'] at h2
        change eval 0 (f i) = s i + (-(s i)) * en i i
        rw [h2]; simp [en]
    have h2 := Finset.mem_singleton.mp (hs _ h1)
    rw [← h2, neg_neg]
  have hah : ∀ y, a y ^ h = p y - z := fun y => by
    have h1 := congrFun (hx.lies y) last
    rw [Pm, hxa, hfa] at h1
    rw [h1, Pi.add_apply, hsz]; simp [en]; ring
  have hcont : Continuous a := ((continuous_apply 0).comp hx.cont).div_const _
  have hnorm : ∀ y, ‖a y‖ ^ h = ‖(p y : ℂ) - z‖ := fun y => by rw [← norm_pow, hah]
  have hsec : IsSec ρ j Cc (fun _ => 1 / h) Set.univ (fun y => a y • v) := by
    have hfun : (fun y => a y • v) = x := funext fun y => (hxa y).symm
    refine ⟨⟨fun y _ => by rw [hfun]; exact hol y, fun δ y _ => by rw [← hxa, ← hxa]; exact hxρ δ y⟩, fun z' hz' _ => ?_, fun _ k => ?_⟩
    · obtain rfl := Finset.mem_singleton.mp hz'
      refine ⟨‖v‖, ?_⟩
      have h1 : ∀ᶠ t in 𝓝[≠] z', ‖t - z'‖ < 1 := by
        refine nhdsWithin_le_nhds ?_
        filter_upwards [Metric.ball_mem_nhds z' one_pos] with t ht; rwa [Metric.mem_ball, dist_eq_norm] at ht
      filter_upwards [h1] with t ht y hy w
      have h2 : ‖a y‖ ≤ 1 := by
        by_contra hc; push Not at hc
        have h3 := one_lt_pow₀ hc hh0.ne'
        rw [hnorm, hy] at h3; linarith
      have h4 : ‖mat w 0 0‖ = 1 := by
        have := congrArg norm (hent w); rw [norm_pow, norm_one] at this
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hh0.ne').mp this
      rw [scal, norm_smul, h4, one_mul, norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) h2
    · obtain ⟨R1, hR1⟩ : ∃ R1 : ℝ, ‖z‖ < Real.exp R1 := ⟨‖z‖, (lt_add_one _).trans_le (Real.add_one_le_exp _)⟩
      refine ⟨2 * ‖crd Cc v k‖, R1, fun w hw _ _ => ?_⟩
      have hzw : ‖z‖ < Real.exp w.re := hR1.trans (Real.exp_lt_exp.mpr hw)
      have hw' : w ∈ Out (RZ {z}) := by simpa [Out, RZ] using hzw
      have h2 : ‖a (j w)‖ ≤ 2 * Real.exp (1 / h * w.re) := by
        refine le_of_pow_le_pow_left₀ hh0.ne' (by positivity) ?_
        rw [hnorm, hj.2 _ hw', mul_pow, ← Real.exp_nat_mul, show (h : ℝ) * (1 / h * w.re) = w.re by field_simp]
        refine (norm_sub_le _ _).trans ?_
        rw [Complex.norm_exp]
        have h3 : (2 : ℝ) ≤ 2 ^ h := le_self_pow₀ (by norm_num) hh0.ne'
        nlinarith [Real.exp_pos w.re]
      have h3 : crd Cc (a (j w) • v) k = a (j w) * crd Cc v k := by rw [crd, mulVec_smul]; rfl
      rw [h3, norm_mul]
      calc _ ≤ (2 * Real.exp (1 / h * w.re)) * ‖crd Cc v k‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ = _ := by ring
  refine ⟨a, hcont, hah, ?_, hsec, fun g => ⟨fun hg => ?_, ?_⟩⟩
  · have h1 := (((continuous_apply (0 : Fin 1)).tendsto v).comp hx.asym).div_const (v 0)
    rw [div_self hv0] at h1
    refine h1.congr fun w => ?_
    simp only [Function.comp, Pi.smul_apply, smul_eq_mul, a]; ring
  · -- the bundle has the degree 0
    obtain ⟨-, ⟨N, ⟨m, F, hsp', hmN⟩, hN⟩, -⟩ := lemma_bundle H hj hδi (dz := fun _ => δz) (fun z' hz' => by rw [Finset.mem_singleton.mp hz']; exact hδz) ρ hno hCc hβ
    have hang := lemma_angles H hj hδi (dz := fun _ => δz) (fun z' hz' => by rw [Finset.mem_singleton.mp hz']; exact hδz) ρ hno (by rw [Finset.sum_singleton]; exact hlen)
    have hal : alph (mat (ρ δi)) = 1 / h := by
      have h1 := alph_eq (A := mat (ρ δi)) (C := Cc) hCc (t := fun _ => 1 / h) (fun _ => ⟨by positivity, by
        rw [div_lt_one hhR]; exact_mod_cast (by omega : 1 < h)⟩) hβ
      rw [h1, Fin.sum_univ_one]
    rw [hang, hal, Fin.sum_univ_one, sub_self] at hN
    have hm0 : m 0 = 0 := by rw [Fin.sum_univ_one] at hmN; rw [hmN]; exact_mod_cast hN
    have hconst : ∀ g, IsSec ρ j Cc (fun _ => 1 / h) Set.univ g → ∃ b : ℂ, ∀ y, g y = F y *ᵥ fun _ => b := fun g hg => by
      obtain ⟨A, hA, hgA⟩ := (hsp'.iff Set.univ isOpen_univ g).mp hg
      have hA0 := hA 0
      rw [hm0] at hA0
      have hd : Differentiable ℂ (A 0) := differentiableOn_univ.mp hA0.hol
      obtain ⟨Ψ, hΨ, hev⟩ := hA0.inf trivial
      have hlim : Tendsto (A 0) (Bornology.cobounded ℂ) (𝓝 (Ψ 0)) := by
        have h1 : Tendsto (fun t : ℂ => Ψ t⁻¹) (Bornology.cobounded ℂ) (𝓝 (Ψ 0)) := (hΨ.continuousAt.tendsto).comp tendsto_inv₀_cobounded
        refine h1.congr' ?_
        filter_upwards [hev] with t ht; rw [ht, zpow_zero, one_mul]
      have h2 : ∀ t, A 0 t = Ψ 0 := fun t => by
        have := hd.apply_eq_of_tendsto_cocompact t (by rw [← Metric.cobounded_eq_cocompact]; exact hlim)
        exact this
      refine ⟨Ψ 0, fun y => ?_⟩
      rw [hgA y trivial]; congr 1; funext k; fin_cases k; exact h2 _
    obtain ⟨b, hb⟩ := hconst _ hsec
    obtain ⟨b', hb'⟩ := hconst g hg
    have hb0 : b ≠ 0 := by
      rintro rfl
      obtain ⟨y⟩ : Nonempty Y := inferInstance
      have h1 := hb y
      rw [show (fun _ : Fin 1 => (0 : ℂ)) = 0 from rfl, mulVec_zero] at h1
      have h2 : a y = 0 := by have := congrFun h1 0; simpa [hv0] using this
      have h3 := hah y
      rw [h2, zero_pow hh0.ne'] at h3
      exact (p y).2 (Finset.mem_singleton.mpr (sub_eq_zero.mp h3.symm))
    refine ⟨b' / b, fun y => ?_⟩
    rw [hb' y]
    have h1 := hb y
    beta_reduce at h1
    rw [h1, ← mulVec_smul]; congr 1; funext k; simp [hb0]
  · rintro ⟨C, hC⟩
    obtain ⟨-, ⟨N, ⟨m, F, hsp', hmN⟩, hN⟩, -⟩ := lemma_bundle H hj hδi (dz := fun _ => δz) (fun z' hz' => by rw [Finset.mem_singleton.mp hz']; exact hδz) ρ hno hCc hβ
    obtain ⟨A, hA, hgA⟩ := (hsp'.iff Set.univ isOpen_univ _).mp hsec
    refine (hsp'.iff Set.univ isOpen_univ g).mpr ⟨fun k t => C * A k t, fun k => ⟨(hA k).hol.const_mul C, fun hi => ?_⟩, fun y hy => ?_⟩
    · obtain ⟨Ψ, hΨ, hev⟩ := (hA k).inf hi
      exact ⟨fun t => C * Ψ t, analyticAt_const.mul hΨ, hev.mono fun t ht => by beta_reduce; rw [ht]; ring⟩
    · rw [hC y, hgA y hy, ← mulVec_smul]; rfl

end StrongParking.TextClaims
