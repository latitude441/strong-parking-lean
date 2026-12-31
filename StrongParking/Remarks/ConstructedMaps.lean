/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.ReducedSystemsCovering
public import StrongParking.Remarks.OrbitEquationMultiplicity

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Place: "The Strong Parking Conjecture for reflection groups", Proposition 9.4, for the maps of the proof of Theorem 8.8.

=== PRINTED TEXT
Proposition 9.4: "Let W, k, ω and c be as in Theorem 3.1. Let X ∈ 𝒳_k be such that T = T_X is a system, let v ∈ V^T, and let Φ : Park_c(k) → V^T be a map constructed in the proof of Theorem 8.8. Then the multiplicity of π(v) as a zero of G_X
is the number of W_v-orbits in Φ^{-1}(v), and it is equal to (1/|W_v|) sum_{w in W_v} mult_{Fix(w)}(v)."
Proof of Theorem 8.8, the construction: "Choose a reduced T_1 and put T_t = (1-t)T + tT_1. ... the reduced parameters form a Zariski open subset of ℂ containing 1, hence containing (0,a] for some a > 0. ... This gives continuous branches v_1, ..., v_N on (0,a].
... each branch ... converges to its centre ... Consequently Φ_a : V^{T_a} → V^T, Φ_a(v_j(a)) = lim_{t↓0} v_j(t), is G-equivariant with fibre sizes mult(v) ≥ 1. Set Φ = Φ_a ∘ f^{-1} for any G-isomorphism f : V^{T_a} → Park_c(k) from Theorem 3.1(2)."

=== STATEMENTS
* IsConstructed, IsProofMap : the definition of "a map constructed in the proof of Theorem 8.8", with all the choices T_1, a, the branches and f. It does not contain the equivariance of the branches or of Φ, or the numbers of the fibres.
* construct, proof_map_exists : the construction can be carried out, for each choice of T_1, a and f.
* constructed_deform : each constructed map is a limit map (PLF1.IsDeformMap). So all theorems with that hypothesis hold for the constructed maps (Theorem 8.8, Corollary 8.9, Proposition 9.4 and the texts after them).
* constructed_props, constructed_marks : Theorem 8.8 and the first statement of Corollary 8.9 for the constructed maps.
* family_line : the deformation is in the family T_X.
* orbit_multiplicity : Proposition 9.4 for the constructed maps, and a constructed map exists. There is no hypothesis on limit maps.

The doc comment of each theorem has its printed words, its hand proof and the differences from the print.
No published theorem is a hypothesis.
-/

set_option autoImplicit false

open MvPolynomial Module Matrix
open scoped Topology
open ComplexParking
open PARKDEGEN
open Printed
open NCL NCL.CRG NCL.CRG.Rp ComplexParking.WellGen

namespace StrongParking.ConstructedMaps

open StrongParking.GapCovering StrongParking.LocalMultiplicity

/-! ## A path with finitely many possible limits has a limit -/

/-- **A path with finitely many possible limits has a limit.**
Printed (proof of Theorem 8.8): "near zero each branch stays in one ball by connectedness and converges to its centre, the only possible limit point in that compact ball".
Hand proof. The path is bounded near 0, so it has a limit z in F along some ultrafilter at 0. Let δ > 0 be smaller than the distances from z to the other points of F, and let 0 < e < δ. If |γ(t) - z| = e for t arbitrarily near 0, then a limit
along these t is a point of F at the distance e from z, a contradiction. So |γ(t) - z| is not e on some interval (0, η). It is smaller than e at some point there, so by the intermediate value theorem it is smaller than e on all of (0, η).
Fidelity. A general lemma on normed spaces; spheres and the intermediate value theorem take the place of the closed balls of the print. It is a statement on one path; that a branch is bounded near 0 and has its limit points in V^T is in `branch_limit`. -/
theorem conv_of_finite {E : Type*} [NormedAddCommGroup E] [ProperSpace E] {F : Set E} (hF : F.Finite) {a R : ℝ} (ha : 0 < a) {γ : ℝ → E}
    (hγ : ContinuousOn γ (Set.Ioc 0 a)) (hR : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖γ t‖ ≤ R)
    (hlim : ∀ (U : Ultrafilter ℝ) (z : E), (U : Filter ℝ) ≤ 𝓝[>] 0 → Filter.Tendsto γ U (𝓝 z) → z ∈ F) :
    ∃ z ∈ F, Filter.Tendsto γ (𝓝[>] 0) (𝓝 z) := by
  have lim : ∀ U : Ultrafilter ℝ, (U : Filter ℝ) ≤ 𝓝[>] 0 → ∃ z ∈ F, Filter.Tendsto γ U (𝓝 z) := fun U hU => by
    have h1 : ∀ᶠ t in (U : Filter ℝ), γ t ∈ Metric.closedBall (0 : E) R := (hR.filter_mono hU).mono fun t ht => by rwa [mem_closedBall_zero_iff]
    obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0 : E) R).ultrafilter_le_nhds (U.map γ) (Filter.le_principal_iff.mpr h1)
    exact ⟨z, hlim U z hU hz, hz⟩
  obtain ⟨z, hzF, hz⟩ := lim (Ultrafilter.of (𝓝[>] 0)) (Ultrafilter.of_le _)
  obtain ⟨δ, hδ, hsep⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ z' ∈ F, z' ≠ z → δ ≤ ‖z' - z‖ := by
    have h1 : (F \ {z}).Finite := hF.subset Set.sdiff_subset
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp h1.isClosed.isOpen_compl z (fun h => h.2 rfl)
    refine ⟨δ, hδ, fun z' hz' hne => ?_⟩
    by_contra h2
    exact hb (show z' ∈ Metric.ball z δ by rw [Metric.mem_ball, dist_eq_norm]; exact not_le.mp h2) ⟨hz', hne⟩
  refine ⟨z, hzF, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨e, he0, heε, heδ⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ ε ∧ e < δ := ⟨min ε (δ / 2), lt_min hε (by positivity), min_le_left _ _, (min_le_right _ _).trans_lt (by linarith)⟩
  -- near 0 the path does not meet the sphere of radius `e` around `z`
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖γ t - z‖ ≠ e := by
    by_contra hcon
    have hfr : ∃ᶠ t in 𝓝[>] (0 : ℝ), t ∈ {t | ‖γ t - z‖ = e} := fun h => hcon (h.mono fun t ht => ht)
    have hne : (𝓝[>] (0 : ℝ) ⊓ Filter.principal {t | ‖γ t - z‖ = e}).NeBot := Filter.frequently_mem_iff_neBot.mp hfr
    have hU := Ultrafilter.of_le (𝓝[>] (0 : ℝ) ⊓ Filter.principal {t | ‖γ t - z‖ = e})
    obtain ⟨z', hz', ht⟩ := lim _ (hU.trans inf_le_left)
    have h3 := (ht.sub_const z).norm
    have h4 := Filter.le_principal_iff.mp (hU.trans inf_le_right)
    have h5 : ‖z' - z‖ = e := tendsto_nhds_unique h3 (tendsto_const_nhds.congr' (Filter.mem_of_superset h4 fun t ht => Eq.symm ht))
    have h6 : z' ≠ z := by rintro rfl; rw [sub_self, norm_zero] at h5; exact he0.ne h5
    have h7 := hsep z' hz' h6
    linarith
  obtain ⟨η, hη, hη2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h2.and (Ioc_mem_nhdsGT ha))
  have hin : Set.Ioo 0 η ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hη
  obtain ⟨t0, ht0e, ht0⟩ : ∃ t0, ‖γ t0 - z‖ < e ∧ t0 ∈ Set.Ioo 0 η := by
    have h7 := (hz.sub_const z).norm
    rw [sub_self, norm_zero] at h7
    exact ((h7.eventually (gt_mem_nhds he0)).and (Ultrafilter.of_le _ hin)).exists
  refine Filter.mem_of_superset hin fun t ht => ?_
  change dist (γ t) z < ε
  rw [dist_eq_norm]
  refine lt_of_lt_of_le ?_ heε
  by_contra hge
  have hc : ContinuousOn (fun t => ‖γ t - z‖) (Set.Ioo 0 η) := ((hγ.mono fun t ht => (hη2 ht).2).sub continuousOn_const).norm
  obtain ⟨t1, ht1, ht1e⟩ := isPreconnected_Ioo.intermediate_value ht0 ht hc ⟨ht0e.le, not_lt.mp hge⟩
  exact (hη2 ht1).1 ht1e

/-! ## The branches of the fixed points -/

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {D : ℕ}

/-- `T_t = (1 - t) T + t T₁` -/
noncomputable def line (T T₁ : Fin n → MvPolynomial (Fin n) ℂ) (t : ℝ) : Fin n → MvPolynomial (Fin n) ℂ := (1 - (t : ℂ)) • T + (t : ℂ) • T₁

/-- `(1 - t) T + t T₁ = T + t (T₁ - T)`. Hand proof: expand. Fidelity: an auxiliary identity, not a printed statement. -/
theorem line_eq (T T₁ : Fin n → MvPolynomial (Fin n) ℂ) (t : ℝ) : line T T₁ t = T + (t : ℂ) • (T₁ - T) := by
  rw [line, sub_smul, one_smul, smul_sub]; abel

/-- `T_t` as a member of the space of the equivariant maps -/
noncomputable def seg (T T₁ : EqMaps W D) (t : ℝ) : EqMaps W D := T + (t : ℂ) • (T₁ - T)

/-- The two notations for `T_t` agree. Hand proof: `line_eq`. Fidelity: an auxiliary identity, not a printed statement. -/
theorem seg_val (T T₁ : EqMaps W D) (t : ℝ) : (seg T T₁ t).1 = line T.1 T₁.1 t := (line_eq T.1 T₁.1 t).symm

/-- `t ↦ T_t` is continuous in the topology of the coefficients. Hand proof: each coefficient of `T_t` is `u + t v` with constants `u`, `v`. Fidelity: an auxiliary statement that the print uses without words. -/
theorem seg_cont (T T₁ : EqMaps W D) : Continuous (seg T T₁) := by
  refine continuous_induced_rng.mpr (continuous_pi fun q => ?_)
  have h1 : (fun t => (coefs W D ∘ seg T T₁) t q) = fun t : ℝ => coefs W D T q + (t : ℂ) * coefs W D (T₁ - T) q := by
    funext t; simp only [seg, Function.comp_apply, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [h1]
  exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

/-- The pairs of a reduced system and a fixed point of it are a covering of the reduced systems, for each degree `D ≥ 2`.
Hand proof. The projection is a local homeomorphism by the implicit function theorem, and each fibre has `D^n` points by Bézout; a local homeomorphism with finite fibres of a constant size is a covering (GapCovering).
Fidelity. An auxiliary statement: "the implicit function theorem gives N disjoint local branches. They contain all fixed points". The number N = (kh+1)^n is not in this statement; it is in Theorem 3.1 (1) (`StrongParking.theorem_main`). -/
theorem cover (hD : 2 ≤ D) : IsCoveringMap (proj W D) := by
  have h3 : ∀ T : RedSys W D, (proj W D ⁻¹' {T}).Finite ∧ (proj W D ⁻¹' {T}).ncard = D ^ n := fun T => by
    obtain ⟨h4, h5⟩ := card_fixed hD T
    have h6 := proj_fibre T
    refine ⟨Set.Finite.of_finite_image (h6.image_eq ▸ h4) h6.injOn, ?_⟩
    rw [← h5, ← h6.image_eq, h6.injOn.ncard_image]
  exact covering_of_const (proj_local W _) _ (fun T => (h3 T).1) (fun T => (h3 T).2)

/-- Two continuous families of fixed points of the `T_t`, `0 < t ≤ a`, that agree for one `t` agree for all `t`.
Printed: "On an overlap the local branches therefore match in exactly one way."
Hand proof. Both are lifts of the path `t ↦ T_t` to the covering `cover`, and the interval is connected; lifts that agree at one point are equal.
Fidelity. The same uniqueness, on the whole interval. -/
theorem branch_unique (hD : 2 ≤ D) {T T₁ : EqMaps W D} {a : ℝ} (hred : ∀ t ∈ Set.Ioc 0 a, seg T T₁ t ∈ RedSys W D) {γ γ' : ℝ → Fin n → ℂ}
    (h1 : ContinuousOn γ (Set.Ioc 0 a)) (h2 : ContinuousOn γ' (Set.Ioc 0 a)) (h3 : ∀ t ∈ Set.Ioc 0 a, γ t ∈ VT (seg T T₁ t).1)
    (h4 : ∀ t ∈ Set.Ioc 0 a, γ' t ∈ VT (seg T T₁ t).1) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioc 0 a) (h0 : γ t₀ = γ' t₀) : ∀ t ∈ Set.Ioc 0 a, γ t = γ' t := by
  let p : Set.Ioc 0 a → RedSys W D := fun t => ⟨seg T T₁ t.1, hred t.1 t.2⟩
  have hp : Continuous p := ((seg_cont T T₁).comp continuous_subtype_val).subtype_mk _
  let G : ∀ γ : ℝ → Fin n → ℂ, (∀ t ∈ Set.Ioc 0 a, γ t ∈ VT (seg T T₁ t).1) → Set.Ioc 0 a → Family W D := fun γ h t => ⟨(p t, γ t.1), h t.1 t.2⟩
  have hG : ∀ γ h, ContinuousOn γ (Set.Ioc 0 a) → Continuous (G γ h) := fun γ h hc => (hp.prodMk (continuousOn_iff_continuous_domRestrict.mp hc)).subtype_mk _
  have : PreconnectedSpace (Set.Ioc 0 a) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioc
  have h5 := (cover hD).eq_of_comp_eq (hG γ h3 h1) (hG γ' h4 h2) rfl ⟨t₀, ht₀⟩ (Subtype.ext (Prod.ext rfl h0))
  intro t ht
  exact congrArg (fun q : Family W D => q.1.2) (congrFun h5 ⟨t, ht⟩)

/-- Each fixed point of `T_a` is the end point of a continuous family of fixed points of the `T_t`, `0 < t ≤ a`.
Printed: "We start at a and continue them along each compact subinterval [b,a], b > 0. This gives continuous branches v_1, ..., v_N on (0,a]."
Hand proof. The path `s ↦ T_{a exp(-|s|)}`, `s` real, is in the reduced systems. ℝ is simply connected, so the path has a lift to the covering `cover` that is `(T_a, x)` at `s = 0`. Put `s = log(a/t)`.
Fidelity. One branch for each end point `x`; that the branches are different and are all fixed points of `T_t` is in `construct`; their number N is the number of the fixed points of `T_a`. -/
theorem branch_exists (hD : 2 ≤ D) {T T₁ : EqMaps W D} {a : ℝ} (ha : 0 < a) (hred : ∀ t ∈ Set.Ioc 0 a, seg T T₁ t ∈ RedSys W D) {x : Fin n → ℂ}
    (hx : x ∈ VT (seg T T₁ a).1) : ∃ β : ℝ → Fin n → ℂ, ContinuousOn β (Set.Ioc 0 a) ∧ (∀ t ∈ Set.Ioc 0 a, β t ∈ VT (seg T T₁ t).1) ∧ β a = x := by
  let g : ℝ → ℝ := fun s => a * Real.exp (-|s|)
  have hg : ∀ s, g s ∈ Set.Ioc 0 a := fun s => ⟨by positivity, mul_le_of_le_one_right ha.le (Real.exp_le_one_iff.mpr (by simp))⟩
  have hgc : Continuous g := continuous_const.mul (Real.continuous_exp.comp continuous_abs.neg)
  have hg0 : g 0 = a := by simp [g]
  have hgl : ∀ t ∈ Set.Ioc 0 a, g (Real.log (a / t)) = t := fun t ht => by
    have h1 : 0 ≤ Real.log (a / t) := Real.log_nonneg ((one_le_div ht.1).mpr ht.2)
    change a * Real.exp (-|Real.log (a / t)|) = t
    rw [abs_of_nonneg h1, Real.exp_neg, Real.exp_log (div_pos ha ht.1), inv_div, mul_div_cancel₀ _ ha.ne']
  let p : C(ℝ, RedSys W D) := ⟨fun s => ⟨seg T T₁ (g s), hred _ (hg s)⟩, ((seg_cont T T₁).comp hgc).subtype_mk _⟩
  have hx0 : x ∈ VT (p 0).1.1 := by change x ∈ VT (seg T T₁ (g 0)).1; rwa [hg0]
  obtain ⟨Γ, ⟨hΓ0, hΓp⟩, -⟩ := (cover hD).existsUnique_continuousMap_lifts p 0 (⟨(p 0, x), hx0⟩ : Family W D) rfl
  refine ⟨fun t => (Γ (Real.log (a / t))).1.2, ?_, fun t ht => ?_, ?_⟩
  · have h1 : ContinuousOn (fun t : ℝ => Real.log (a / t)) (Set.Ioc 0 a) :=
      (continuousOn_const.div continuousOn_id fun (t : ℝ) (ht : t ∈ Set.Ioc 0 a) => ht.1.ne').log fun t ht => (div_pos ha ht.1).ne'
    exact (continuous_snd.comp (continuous_subtype_val.comp Γ.continuous)).comp_continuousOn h1
  · have h1 : (Γ (Real.log (a / t))).1.1 = p (Real.log (a / t)) := congrFun hΓp _
    have h2 := (Γ (Real.log (a / t))).2
    rw [h1] at h2
    change _ ∈ VT (seg T T₁ (g (Real.log (a / t)))).1 at h2
    rwa [hgl t ht] at h2
  · change (Γ (Real.log (a / a))).1.2 = x
    rw [div_self ha.ne', Real.log_one, hΓ0]

/-- Each continuous family of fixed points of the `T_t`, `0 < t ≤ a`, has a limit for `t ↓ 0`, and the limit is a fixed point of `T`.
Printed: "Hence near zero each branch ... converges to its centre" (a point of `V^T`).
Hand proof. The fixed points of the `T_t` are bounded near `t = 0`, since `T` has only the zero 0. By continuity of `(t, x) ↦ T_t(x) - x` each limit along an ultrafilter is in `V^T`, and this set is finite. Now use `conv_of_finite`.
Fidelity. The same statement. -/
theorem branch_limit (hD : 2 ≤ D) {T T₁ : EqMaps W D} (hT : IsSystem W D T.1) {a : ℝ} (ha : 0 < a) {γ : ℝ → Fin n → ℂ}
    (h1 : ContinuousOn γ (Set.Ioc 0 a)) (h3 : ∀ t ∈ Set.Ioc 0 a, γ t ∈ VT (seg T T₁ t).1) : ∃ z ∈ VT T.1, Filter.Tendsto γ (𝓝[>] 0) (𝓝 z) := by
  obtain ⟨R, hR⟩ := bounded hD T.2.1 T₁.2.1 hT.2
  have hof : Filter.Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  have hI : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioc 0 a := Ioc_mem_nhdsGT ha
  have h4 : ∀ t ∈ Set.Ioc 0 a, ∀ i, eval (γ t) (T.1 i) + (t : ℂ) * (eval (γ t) (T₁.1 i) - eval (γ t) (T.1 i)) = γ t i := fun t ht i => by
    rw [← PLF1.eval_line]; exact h3 t ht i
  refine conv_of_finite (VT_finite hD T.2.1 hT.2) ha h1 (R := R) (((hof.eventually hR).and hI).mono fun t ht => ht.1 _ (h4 t ht.2)) ?_
  intro U z hU hz i
  have e1 := ((MvPolynomial.continuous_eval (T.1 i)).tendsto _).comp hz
  have e2 := ((MvPolynomial.continuous_eval (T₁.1 i)).tendsto _).comp hz
  have h5 := e1.add ((hof.mono_left hU).mul (e2.sub e1))
  have h6 : Filter.Tendsto (fun t => γ t i) U (𝓝 (z i)) := ((continuous_apply i).tendsto _).comp hz
  have h7 := tendsto_nhds_unique (h5.congr' ((hI.filter_mono hU).mono fun t ht => h4 t ht i)) h6
  rwa [zero_mul, add_zero] at h7

/-! ## The maps that the proof of Theorem 8.8 constructs -/

/-- **a map constructed in the proof of Theorem 8.8**, with all the choices of that proof: `T₁` is a reduced system, `0 < a`, `T_t = (1 - t) T + t T₁` is a reduced system for `0 < t ≤ a`;
`b x`, for the fixed points `x` of `T_a`, are the continuous branches on `(0, a]` with `b x a = x`, and for each `t` they are the different fixed points of `T_t`, each one once;
`f` is an isomorphism from the fixed points of `T_a` to `Park_c(k)`, `k = m + 1`, that commutes with `W` and carries the multiplication by `ω` to `g`; and `Φ (f x)` is the limit of `b x t` for `t ↓ 0` -/
structure IsConstructed (c : W) (m h : ℕ) (ω : ℂ) (T T₁ : Fin n → MvPolynomial (Fin n) ℂ) (a : ℝ) (b : (Fin n → ℂ) → ℝ → Fin n → ℂ)
    (f : (Fin n → ℂ) → Set W × (Fin (m + 2) → W)) (Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ) : Prop where
  red_one : IsGoodMap W ((m + 1) * h + 1) T₁
  pos : 0 < a
  red : ∀ t ∈ Set.Ioc 0 a, IsGoodMap W ((m + 1) * h + 1) (line T T₁ t)
  cont : ∀ x ∈ VT (line T T₁ a), ContinuousOn (b x) (Set.Ioc 0 a)
  bij : ∀ t ∈ Set.Ioc 0 a, Set.BijOn (fun x => b x t) (VT (line T T₁ a)) (VT (line T T₁ t))
  start : ∀ x ∈ VT (line T T₁ a), b x a = x
  iso : Set.BijOn f (VT (line T T₁ a)) (LPark c (m + 1))
  iso_W : ∀ (w : W), ∀ x ∈ VT (line T T₁ a), f (mat w *ᵥ x) = Ract w (f x)
  iso_g : ∀ x ∈ VT (line T T₁ a), f (ω • x) = Rgen c (f x)
  lim : ∀ x ∈ VT (line T T₁ a), Filter.Tendsto (b x) (𝓝[>] 0) (𝓝 (Φ (f x)))

/-- `Φ` is a map constructed in the proof of Theorem 8.8 for the system `T`, for some choices of `T₁`, `a`, the branches and the isomorphism -/
def IsProofMap (c : W) (m h : ℕ) (ω : ℂ) (T : Fin n → MvPolynomial (Fin n) ℂ) (Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ) : Prop :=
  ∃ T₁ a b f, IsConstructed c m h ω T T₁ a b f Φ

section

variable {h m : ℕ} {ω : ℂ} {c : W} {T T₁ : Fin n → MvPolynomial (Fin n) ℂ} {Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ}

/-- The reduced parameters contain an interval `(0, a]`.
Printed: "the reduced parameters form a Zariski open subset of ℂ containing 1, hence containing (0,a] for some a > 0".
Hand proof. All `t ≠ 0` near 0 in ℂ are reduced parameters (PLF1.line_red); restrict to real `t > 0`.
Fidelity. The last part of the sentence, the existence of `a`. That a reduced `T₁` exists and that the reduced systems are a Zariski open set of systems is Theorem 8.7 (`StrongParking.theorem_generic`);
that the reduced parameters are a Zariski open subset of ℂ is not stated. -/
theorem interval_exists (hh : 1 ≤ h) (hT : IsSystem W ((m + 1) * h + 1) T) (hT₁ : IsGoodMap W ((m + 1) * h + 1) T₁) :
    ∃ a : ℝ, 0 < a ∧ ∀ t ∈ Set.Ioc 0 a, IsGoodMap W ((m + 1) * h + 1) (line T T₁ t) := by
  have h1 := PLF1.line_red (deg_two hh m) hT hT₁
  have h2 : Filter.Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.mem_of_superset self_mem_nhdsWithin fun t ht => ?_⟩
    · have := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using this
    · exact Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  obtain ⟨a, ha, h3⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (h2.eventually h1)
  exact ⟨a, ha, fun t ht => by rw [line_eq]; exact h3 ht⟩

/-- **the construction in the proof of Theorem 8.8 can be carried out**, for each reduced `T₁`, each `a > 0` such that `T_t` is reduced for `0 < t ≤ a`, and each isomorphism `f`.
Printed: "This gives continuous branches v_1, ..., v_N on (0,a]", "each branch ... converges", "Set Φ = Φ_a ∘ f^{-1} for any G-isomorphism f : V^{T_a} → Park_c(k)".
Hand proof. `branch_exists` gives the branch `b x` for each fixed point `x` of `T_a`. If `b x t = b y t` for one `t`, then `b x = b y` by `branch_unique`, and `x = y` at `t = a`. So `x ↦ b x t` is injective into the fixed points of `T_t`.
Both sets have `(kh+1)^n` points, so it is bijective. `branch_limit` gives the limits `z x`; put `Φ = z ∘ f^{-1}`.
Fidelity. The branches have their end points `x ∈ V^{T_a}` as indices in place of 1, ..., N. `f` is given; `proof_map_exists` takes it from Theorem 3.1(2). `Φ` is a function on all pairs, and only its values on `Park_c(k)` have a meaning.
That `Φ` commutes with the group and has fibres with mult(v) elements is not in this statement; it is in `constructed_props`. -/
theorem construct (hh : 1 ≤ h) (hT : IsSystem W ((m + 1) * h + 1) T) (hT₁ : IsGoodMap W ((m + 1) * h + 1) T₁) {a : ℝ} (ha : 0 < a)
    (hred : ∀ t ∈ Set.Ioc 0 a, IsGoodMap W ((m + 1) * h + 1) (line T T₁ t)) {f : (Fin n → ℂ) → Set W × (Fin (m + 2) → W)}
    (hf : Set.BijOn f (VT (line T T₁ a)) (LPark c (m + 1))) (hfW : ∀ (w : W), ∀ x ∈ VT (line T T₁ a), f (mat w *ᵥ x) = Ract w (f x))
    (hfg : ∀ x ∈ VT (line T T₁ a), f (ω • x) = Rgen c (f x)) : ∃ b Φ, IsConstructed c m h ω T T₁ a b f Φ := by
  classical
  have hD := deg_two hh m
  let TE : EqMaps W ((m + 1) * h + 1) := ⟨T, hT.1⟩
  let TE₁ : EqMaps W ((m + 1) * h + 1) := ⟨T₁, hT₁.hom, hT₁.equiv⟩
  have hv : ∀ t, (seg TE TE₁ t).1 = line T T₁ t := fun t => seg_val TE TE₁ t
  have hredE : ∀ t ∈ Set.Ioc 0 a, seg TE TE₁ t ∈ RedSys W ((m + 1) * h + 1) := fun t ht => (mem_redSys _).mpr (by rw [hv]; exact hred t ht)
  have haI : a ∈ Set.Ioc 0 a := ⟨ha, le_rfl⟩
  have hex : ∀ x ∈ VT (line T T₁ a), ∃ β : ℝ → Fin n → ℂ, ContinuousOn β (Set.Ioc 0 a) ∧ (∀ t ∈ Set.Ioc 0 a, β t ∈ VT (seg TE TE₁ t).1) ∧ β a = x :=
    fun x hx => branch_exists hD ha hredE (by rw [hv]; exact hx)
  choose! b hb1 hb2 hb3 using hex
  have hlim : ∀ x ∈ VT (line T T₁ a), ∃ z : Fin n → ℂ, Filter.Tendsto (b x) (𝓝[>] 0) (𝓝 z) := fun x hx => by
    obtain ⟨z, -, hz⟩ := branch_limit hD (T := TE) hT ha (hb1 x hx) (hb2 x hx)
    exact ⟨z, hz⟩
  choose! z hz using hlim
  refine ⟨b, fun p => z (Function.invFunOn f (VT (line T T₁ a)) p), hT₁, ha, hred, hb1, fun t ht => ?_, hb3, hf, hfW, hfg, fun x hx => ?_⟩
  · have hmaps : Set.MapsTo (fun x => b x t) (VT (line T T₁ a)) (VT (line T T₁ t)) := fun x hx => by have := hb2 x hx t ht; rwa [hv] at this
    have hinj : Set.InjOn (fun x => b x t) (VT (line T T₁ a)) := fun x hx y hy hxy => by
      have := branch_unique hD hredE (hb1 x hx) (hb1 y hy) (hb2 x hx) (hb2 y hy) ht hxy a haI
      rwa [hb3 x hx, hb3 y hy] at this
    refine ⟨hmaps, hinj, ?_⟩
    obtain ⟨-, c1⟩ := card_fixed hD ⟨_, hredE a haI⟩
    obtain ⟨f2, c2⟩ := card_fixed hD ⟨_, hredE t ht⟩
    change (VT (seg TE TE₁ a).1).ncard = _ at c1
    change (VT (seg TE TE₁ t).1).ncard = _ at c2
    change (VT (seg TE TE₁ t).1).Finite at f2
    rw [hv] at c1 c2 f2
    have h1 := Set.eq_of_subset_of_ncard_le hmaps.image_subset (by rw [hinj.ncard_image, c1, c2]) f2
    exact h1.symm.subset
  · rw [hf.injOn.leftInvOn_invFunOn hx]
    exact hz x hx

/-- **For each system `T` and each reduced `T₁` there is a map constructed in the proof of Theorem 8.8.**
Printed (Theorem 8.8): "For every system T of degree kh+1 there is a surjective map Φ : Park_c(k) → V^T ..."; the properties are in `constructed_props`.
Hand proof. `interval_exists` gives `a`. Theorem 3.1(2) (parking_prim) gives an isomorphism `f` for the reduced system `T_a`. Now use `construct`.
Fidelity. `W` is finite and irreducible with the duality of degrees and codegrees, `k = m + 1`, `ω` is a primitive root of unity of order `kh`, and `c` has an eigenvector with trivial stabilizer for `ω^(-k)`, as in Theorem 3.1.
That a reduced `T₁` exists is Theorem 8.7, and that `Φ` is onto, commutes with the group and has fibres with mult(v) elements is in `constructed_props`. No published theorem is a hypothesis. -/
theorem proof_map_exists (hW : IsFinIrr W) (hh : 1 ≤ h) (hD : IsDuality W h) (hω : IsPrimitiveRoot ω ((m + 1) * h)) (hc : IsRegFor W c (ω ^ (m + 1))⁻¹)
    (hT : IsSystem W ((m + 1) * h + 1) T) (hT₁ : IsGoodMap W ((m + 1) * h + 1) T₁) : ∃ a b f Φ, IsConstructed c m h ω T T₁ a b f Φ := by
  obtain ⟨a, ha, hred⟩ := interval_exists hh hT hT₁
  obtain ⟨f, e1, e2, e3⟩ := parking_prim hW hh hD m hω hc (hred a ⟨ha, le_rfl⟩)
  obtain ⟨b, Φ, hΦ⟩ := construct hh hT hT₁ ha hred e1 (fun w x hx => (e2 w x hx).2) (fun x hx => (e3 x hx).2)
  exact ⟨a, b, f, Φ, hΦ⟩

/-- **each map constructed in the proof of Theorem 8.8 is a limit map** of the deformation of `T` through `T₁`.
Printed: "By uniqueness G permutes the branches" and "Φ_a ... is G-equivariant".
Hand proof. Let `M` be the matrix of `w ∈ W` or of the multiplication by `ω`. `M` maps the fixed points of each `T_t` to fixed points. So `t ↦ M b_x(t)` and `t ↦ b_{Mx}(t)` are continuous families of fixed points, and both are `M x` at `t = a`. They are equal by
`branch_unique`. Put `f_t(p) = b_{f^{-1}(p)}(t)`. For `0 < t ≤ a` this is a bijection from `Park_c(k)` to the fixed points of `T_t` that commutes with `W` and carries `g` to the multiplication by `ω`, and `f_t(p)` goes to `Φ(p)` for `t ↓ 0`. The filter of
the real `t ↓ 0` is a filter of complex parameters that are not 0 and go to 0. So `Φ` is a limit map.
Fidelity. The conclusion is the hypothesis of PLF1.fibre_marks, of local_multiplicity and of the statements on Corollary 8.9. So it joins the two notions; it has no printed sentence of its own. No published theorem is a hypothesis. -/
theorem constructed_deform (hW : IsFinIrr W) (hh : 1 ≤ h) (hD : IsDuality W h) (hω : IsPrimitiveRoot ω ((m + 1) * h)) (hc : IsRegFor W c (ω ^ (m + 1))⁻¹)
    (hT : IsSystem W ((m + 1) * h + 1) T) {a : ℝ} {b : (Fin n → ℂ) → ℝ → Fin n → ℂ} {f : (Fin n → ℂ) → Set W × (Fin (m + 2) → W)}
    (H : IsConstructed c m h ω T T₁ a b f Φ) : PLF1.IsDeformMap c m ω T T₁ Φ := by
  classical
  have hD2 := deg_two hh m
  let TE : EqMaps W ((m + 1) * h + 1) := ⟨T, hT.1⟩
  let TE₁ : EqMaps W ((m + 1) * h + 1) := ⟨T₁, H.red_one.hom, H.red_one.equiv⟩
  have hv : ∀ t, (seg TE TE₁ t).1 = line T T₁ t := fun t => seg_val TE TE₁ t
  have hredE : ∀ t ∈ Set.Ioc 0 a, seg TE TE₁ t ∈ RedSys W ((m + 1) * h + 1) := fun t ht => (mem_redSys _).mpr (by rw [hv]; exact H.red t ht)
  have haI : a ∈ Set.Ioc 0 a := ⟨H.pos, le_rfl⟩
  -- the fixed points are stable under the operations
  have hst : ∀ t ∈ Set.Ioc 0 a, ∀ k, ∀ x ∈ VT (line T T₁ t), (lin ω k : Matrix (Fin n) (Fin n) ℂ) *ᵥ x ∈ VT (line T T₁ t) := fun t ht k x hx => by
    obtain ⟨Ψ, -, e2, e3⟩ := parking_prim hW hh hD m hω hc (H.red t ht)
    cases k with
    | none => simpa [lin, smul_mulVec, one_mulVec] using (e3 x hx).1
    | some w => exact (e2 w x hx).1
  -- the operations permute the branches
  have hbr : ∀ k, ∀ x ∈ VT (line T T₁ a), ∀ t ∈ Set.Ioc 0 a, b ((lin ω k : Matrix (Fin n) (Fin n) ℂ) *ᵥ x) t = (lin ω k : Matrix (Fin n) (Fin n) ℂ) *ᵥ b x t := fun k x hx => by
    have hkx := hst a haI k x hx
    refine branch_unique hD2 hredE (H.cont _ hkx) ((Continuous.matrix_mulVec continuous_const continuous_id).comp_continuousOn (H.cont x hx))
      (fun t ht => by rw [hv]; exact (H.bij t ht).1 hkx) (fun t ht => by rw [hv]; exact hst t ht k _ ((H.bij t ht).1 hx)) haI ?_
    rw [H.start _ hkx]
    rw [H.start x hx]
  have hfk : ∀ k, ∀ x ∈ VT (line T T₁ a), f ((lin ω k : Matrix (Fin n) (Fin n) ℂ) *ᵥ x) = ops c m k (f x) := fun k x hx => by
    cases k with
    | none => simpa [lin, ops, smul_mulVec, one_mulVec] using H.iso_g x hx
    | some w => exact H.iso_W w x hx
  let e : Set W × (Fin (m + 2) → W) → Fin n → ℂ := Function.invFunOn f (VT (line T T₁ a))
  have he1 : ∀ x ∈ VT (line T T₁ a), e (f x) = x := fun x hx => H.iso.injOn.leftInvOn_invFunOn hx
  have he2 : Set.BijOn e (LPark c (m + 1)) (VT (line T T₁ a)) := by
    refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_, fun x hx => ⟨f x, H.iso.mapsTo hx, he1 x hx⟩⟩
    · obtain ⟨x, hx, rfl⟩ := H.iso.surjOn hp; rwa [he1 x hx]
    · obtain ⟨x, hx, rfl⟩ := H.iso.surjOn hp; obtain ⟨y, hy, rfl⟩ := H.iso.surjOn hq
      rw [he1 x hx, he1 y hy] at hpq; rw [hpq]
  have hI : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioc 0 a := Ioc_mem_nhdsGT H.pos
  refine ⟨Filter.map (fun t : ℝ => (t : ℂ)) (𝓝[>] 0), fun t p => b (e p) t.re, inferInstance, ?_, ?_, ?_⟩
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.mem_of_superset self_mem_nhdsWithin fun t ht => ?_⟩
    · have := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using this
    · exact Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  · refine Filter.eventually_map.mpr (hI.mono fun t ht => ⟨?_, fun k p hp => ?_⟩)
    · rw [← line_eq]; exact (H.bij t ht).comp he2
    · obtain ⟨x, hx, rfl⟩ := H.iso.surjOn hp
      change b (e (ops c m k (f x))) t = lin ω k *ᵥ b (e (f x)) t
      rw [← hfk k x hx, he1 _ (hst a haI k x hx), he1 x hx]
      exact hbr k x hx t ht
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := H.iso.surjOn hp
    refine Filter.tendsto_map'_iff.mpr ?_
    change Filter.Tendsto (fun t : ℝ => b (e (f x)) t) _ _
    rw [he1 x hx]
    exact H.lim x hx

/-- **Theorem 8.8 for the maps constructed in its proof.**
Printed: "a surjective map Φ : Park_c(k) → V^T that commutes with W and carries g to multiplication by ω, such that |Φ^{-1}(v)| = mult(v) for every v ∈ V^T".
Hand proof. `constructed_deform` and the properties of the limit maps (PLF1.deform_props).
Fidelity. Stronger than the print: it holds for each constructed map; `proof_map_exists` gives the existence, for each reduced `T₁`. No published theorem is a hypothesis. -/
theorem constructed_props (hW : IsFinIrr W) (hh : 1 ≤ h) (hD : IsDuality W h) (hω : IsPrimitiveRoot ω ((m + 1) * h)) (hc : IsRegFor W c (ω ^ (m + 1))⁻¹)
    (hT : IsSystem W ((m + 1) * h + 1) T) (H : IsProofMap c m h ω T Φ) :
    Set.MapsTo Φ (LPark c (m + 1)) (VT T) ∧ Set.SurjOn Φ (LPark c (m + 1)) (VT T) ∧
      (∀ w : W, ∀ p ∈ LPark c (m + 1), Φ (Ract w p) = mat w *ᵥ Φ p) ∧ (∀ p ∈ LPark c (m + 1), Φ (Rgen c p) = ω • Φ p) ∧
      ∀ v ∈ VT T, {p | p ∈ LPark c (m + 1) ∧ Φ p = v}.ncard = mult T v := by
  obtain ⟨T₁, a, b, f, H⟩ := H
  exact PLF1.deform_props hW hh hD hω hc hT H.red_one (constructed_deform hW hh hD hω hc hT H)

/-- **Corollary 8.9, first statement, for the maps constructed in the proof of Theorem 8.8.**
Printed: "let Φ be a map constructed in the proof of Theorem 8.8 ... Then for every subgroup H of G_v exactly mult_{V^H}(v) elements of Φ^{-1}(v) are fixed by H."
Hand proof. `constructed_deform` and PLF1.fibre_marks.
Fidelity. `S` is any set of pairs `(w, j)` that fix `v`, where `(w, j)` acts as `ω^j w` on `V` and as `w g^j` on `Park_c(k)`; a subgroup is a special case. The restriction to `V^S` is written in linear coordinates `B`, `A`.
The last sentence of the corollary ("the G_v-set Φ^{-1}(v) does not depend on T_1, on a or on the isomorphism") is not in this statement: it is the last clause of `StrongParking.collision_printed`, for limit maps, and `constructed_deform` applies it to the constructed maps.
No published theorem is a hypothesis. -/
theorem constructed_marks (hW : IsFinIrr W) (hh : 1 ≤ h) (hD : IsDuality W h) (hω : IsPrimitiveRoot ω ((m + 1) * h)) (hc : IsRegFor W c (ω ^ (m + 1))⁻¹)
    (hT : IsSystem W ((m + 1) * h + 1) T) (H : IsProofMap c m h ω T Φ) {v : Fin n → ℂ} (hv : v ∈ VT T) (S : Set (W × ℕ)) (hS : ∀ g ∈ S, PLF1.pmat ω g *ᵥ v = v)
    {r : ℕ} {B : Matrix (Fin n) (Fin r) ℂ} {A : Matrix (Fin r) (Fin n) ℂ} (hBA : PLF1.IsCoord (PLF1.FixS S ω) B A) :
    {p | p ∈ LPark c (m + 1) ∧ Φ p = v ∧ ∀ g ∈ S, PLF1.pact c m g p = p}.ncard = mult (PLF1.resT B A T) (A *ᵥ v) := by
  obtain ⟨T₁, a, b, f, H⟩ := H
  exact PLF1.fibre_marks hW hh hD hω hc hT H.red_one (constructed_deform hW hh hD hω hc hT H) hv S hS hBA

end

/-! ## Proposition 9.4 -/

section

variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}

/-- **The deformation of the proof is in the family `T_X`.**
Printed (proof of Proposition 9.4): "By Theorem 9.2(1), T_1 = T_{X_1} with X_1 ∈ 𝒳_k. Put X_t := (1-t)X + tX_1. Then T_t = T_{X_t} and G_{X_t} = (1-t)G_X + tG_{X_1}."
Hand proof. `X ↦ T_X` is onto the equivariant maps of degree `kh+1` (theorem_orbit_one), which gives `X_1`. `𝒳_k` is a linear space, `X ↦ T_X` is linear and `X ↦ G_X` is affine.
Fidelity. The same statement, for each reduced `T₁` and all real `t`; `Y` is the `X` of the print, and `T`, `T₁` are lists of polynomials with the values `T_X`, `T_{X_1}`. No published theorem is a hypothesis. -/
theorem family_line (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {m : ℕ} {Y T T₁ : Fin n → MvPolynomial (Fin n) ℂ} (hY : Y ∈ XX d h (m + 1))
    (hT : ∀ x, Pm T x = TX f θ h M1 Y x) (hT₁ : IsGoodMap W ((m + 1) * h + 1) T₁) :
    ∃ Y₁ ∈ XX d h (m + 1), (∀ x, Pm T₁ x = TX f θ h M1 Y₁ x) ∧ ∀ t : ℝ, line Y Y₁ t ∈ XX d h (m + 1) ∧ (∀ x, Pm (line T T₁ t) x = TX f θ h M1 (line Y Y₁ t) x) ∧
      ∀ s, GX last M0 M1 (line Y Y₁ t) s = (1 - (t : ℂ)) • GX last M0 M1 Y s + (t : ℂ) • GX last M0 M1 Y₁ s := by
  obtain ⟨Φ1, hb, hb1, -⟩ := theorem_orbit_one S hM (k := m + 1) (by omega)
  obtain ⟨⟨Y₁, hY₁⟩, hb2⟩ := hb.2 ⟨T₁, hT₁.equiv, hT₁.hom⟩
  have hTY : ∀ x, Pm T₁ x = TX f θ h M1 Y₁ x := fun x => by rw [← hb1 ⟨Y₁, hY₁⟩ x, hb2]
  refine ⟨Y₁, hY₁, hTY, fun t => ⟨?_, fun x => ?_, fun s => ?_⟩⟩
  · rw [line_eq]; exact add_mem hY (Submodule.smul_mem _ _ (sub_mem hY₁ hY))
  · rw [line_eq, line_eq, pm_line, tx_line, hT, hTY]
  · rw [line_eq, gx_line, sub_smul, one_smul, smul_sub]; abel

/-- **Proposition 9.4, for the maps constructed in the proof of Theorem 8.8.**
Printed: "Let W, k, ω and c be as in Theorem 3.1. Let X ∈ 𝒳_k be such that T = T_X is a system, let v ∈ V^T, and let Φ : Park_c(k) → V^T be a map constructed in the proof of Theorem 8.8. Then the multiplicity of π(v) as a zero of G_X is the number of
W_v-orbits in Φ^{-1}(v), and it is equal to (1/|W_v|) sum_{w in W_v} mult_{Fix(w)}(v)."
Hand proof. A constructed map exists: there is a reduced system `T₁` (good_exists), and `proof_map_exists` applies. Let `Φ` be a constructed map. By `constructed_deform` it is a limit map, and local_multiplicity gives both equalities: the points `π(f_t(p))` for
one `p` in each `W`-orbit are the simple zeros of `G_{X_t}`, and those near `π(v)` are the ones with `Φ(p) ∈ W v`; the mean is the orbit counting lemma for `W_v` with Corollary 8.9 for each `w`.
Fidelity. `Y` is the `X` of the print, `k = m + 1`, and `T`, `G` are lists of polynomials with the values `T_Y`, `G_Y`. `Setting` and `IsPencil` are the standing choices of the paper (basic invariants `f`, `π = (f_1, .., f_n)`, basic fields, the matrices of the pencil).
"A map constructed in the proof" is `IsProofMap`. `mlt G (π v)` is the dimension of the local ring at `π(v)` of the quotient by the coordinates of `G`. An orbit is the set `{w p : w ∈ W, w v = v}`. The number `mult_{Fix(w)}(v)` is written in linear coordinates
`B w`, `A w` of `Fix(w)`, for all such coordinates. More than the print: a constructed map exists. No published theorem is a hypothesis. -/
theorem orbit_multiplicity (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {m : ℕ} {Y T G : Fin n → MvPolynomial (Fin n) ℂ} (hY : Y ∈ XX d h (m + 1))
    (hT : ∀ x, Pm T x = TX f θ h M1 Y x) (hG : IsPoly G (GX last M0 M1 Y)) (hs : IsSys W ((m + 1) * h + 1) T)
    {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * h)) {c : W} (hc : IsRegFor W c (ω ^ (m + 1))⁻¹) :
    (∃ Φ, IsProofMap c m h ω T Φ) ∧
    ∀ Φ, IsProofMap c m h ω T Φ → ∀ v ∈ FixT T,
      mlt G (Pm f v) = {O | ∃ p, (p ∈ LPark c (m + 1) ∧ Φ p = v) ∧ O = {q | ∃ w : W, mat w *ᵥ v = v ∧ q = Ract w p}}.ncard ∧
      ∀ (r : W → ℕ) (B : ∀ w, Matrix (Fin n) (Fin (r w)) ℂ) (A : ∀ w, Matrix (Fin (r w)) (Fin n) ℂ), (∀ w : W, mat w *ᵥ v = v → PLF1.IsCoord (FixW w) (B w) (A w)) →
        (mlt G (Pm f v) : ℚ) = 1 / ({w : W | mat w *ᵥ v = v}.ncard : ℚ) * ∑ᶠ w ∈ {w : W | mat w *ᵥ v = v}, (PARKDEGEN.mult (PLF1.resT (B w) (A w) T) (A w *ᵥ v) : ℚ) := by
  have hsys : IsSystem W ((m + 1) * h + 1) T := ⟨⟨hs.2.1, hs.1⟩, hs.2.2⟩
  constructor
  · obtain ⟨T₁, hT₁⟩ := good_exists S.fin S.h_pos S.isDual m hω hc
    obtain ⟨a, b, e, Φ, hΦ⟩ := proof_map_exists S.fin S.h_pos S.isDual hω hc hsys hT₁
    exact ⟨Φ, T₁, a, b, e, hΦ⟩
  · rintro Φ ⟨T₁, a, b, e, H⟩ v hv
    exact local_multiplicity S hM hY hT hG hs hω hc H.red_one (constructed_deform S.fin S.h_pos S.isDual hω hc hsys H) hv

end

end StrongParking.ConstructedMaps
