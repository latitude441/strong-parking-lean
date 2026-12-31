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

Place: Section 15.2, the question on monodromy.

=== PRINTED TEXT
"By Theorem 8.7 the reduced systems form a connected space, and their fixed points form a finite covering of it."

=== HAND PROOF
Let A be the space of the equivariant homogeneous maps of degree D = kh+1, a complex vector space of finite dimension, with the topology of the coefficients. By Theorem 8.7 the set R of the reduced systems is not empty and Zariski open in A.
Connected: let T, T' be in R. Some polynomial function f of the ones that define R has f(T) not 0. On the line T + z (T' - T) it is a non-zero polynomial in z, so all but finitely many z give a point of R. The set of these z is connected in C, and it contains 0 and 1. So its image is a connected subset of R that contains T and T'.
Covering: choose coordinates p on A and put F(p, x) = T_p(x) - x. At a fixed point x of a reduced system T_p the derivative of F in the direction x is dT(x) - 1, and it is invertible. So (p, x) -> (p, F(p, x)) is a local homeomorphism there, and the projection from E = {(T, x) : T in R, T(x) = x} to R is a local homeomorphism. Each fibre has exactly D^n points by the theorem of Bezout, since each multiplicity is 1. Let T be in R, and let C be a closed set in E with T not in its image. The D^n points over T have disjoint neighbourhoods that miss C and that are mapped homeomorphically onto neighbourhoods of T. Over the intersection of these there are already D^n points in the neighbourhoods, so there are no others, and C has no point there. So the projection is closed. A closed local homeomorphism with finite fibres from a Hausdorff space is a covering.

=== STATEMENTS
* reduced_family : hypotheses of Theorem 8.7; D = (m+1) h + 1. In the topology of the coefficients the space of the reduced systems RedSys W D is connected; the projection (T, x) -> T from the space Family W D of the pairs of a reduced system T and a fixed point x of T, with the topology of the coefficients of T and of C^n, is a covering map; and each fibre is finite with D^n elements.

The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed text.
* reduced_family : SAME.
-/

set_option autoImplicit false

open MvPolynomial Module Matrix Topology
open ComplexParking (mat IsFinIrr IsCRG IsDuality IsEquiv IsGoodMap VT IsRefl IsDegrees IsCodegrees)
open PARKDEGEN

namespace StrongParking.GapCovering

/-! ## A closed local homeomorphism -/

/-- a local homeomorphism from a Hausdorff space whose fibres have the same finite number of points is a closed map -/
theorem closed_of_const {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [T2Space E] {f : E → X} (hf : IsLocalHomeomorph f) (N : ℕ)
    (hfin : ∀ x, (f ⁻¹' {x}).Finite) (hN : ∀ x, (f ⁻¹' {x}).ncard = N) : IsClosedMap f := by
  classical
  intro C hC
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨U, hU, hd⟩ := (hfin x).t2_separation
  have h1 : ⋂ e ∈ f ⁻¹' {x}, f '' (U e ∩ Cᶜ) ∈ 𝓝 x := by
    refine (Filter.biInter_mem (hfin x)).mpr fun e he => ?_
    have he' : f e = x := he
    have h2 : U e ∩ Cᶜ ∈ 𝓝 e := Filter.inter_mem ((hU e).2.mem_nhds (hU e).1) (hC.isOpen_compl.mem_nhds fun hc => hx ⟨e, hc, he'⟩)
    rw [← he']
    exact hf.isOpenMap.image_mem_nhds h2
  refine Filter.mem_of_superset h1 fun y hy => ?_
  rintro ⟨c, hc, hcy⟩
  have h2 : ∀ e : E, e ∈ f ⁻¹' {x} → ∃ g, g ∈ U e ∩ Cᶜ ∧ f g = y := fun e he => Set.mem_iInter₂.mp hy e he
  choose! g hg1 hg2 using h2
  have h3 : Set.InjOn g (f ⁻¹' {x}) := fun e he e' he' hee => by
    by_contra hne
    exact Set.disjoint_left.mp (hd he he' hne) (hg1 e he).1 (hee ▸ (hg1 e' he').1)
  have h4 : g '' (f ⁻¹' {x}) = f ⁻¹' {y} := Set.eq_of_subset_of_ncard_le (by rintro _ ⟨e, he, rfl⟩; exact hg2 e he)
    (by rw [h3.ncard_image, hN, hN]) (hfin y)
  have h5 : c ∈ g '' (f ⁻¹' {x}) := h4 ▸ hcy
  obtain ⟨e, he, rfl⟩ := h5
  exact (hg1 e he).2 hc

theorem covering_of_const {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [T2Space E] {f : E → X} (hf : IsLocalHomeomorph f) (N : ℕ)
    (hfin : ∀ x, (f ⁻¹' {x}).Finite) (hN : ∀ x, (f ⁻¹' {x}).ncard = N) : IsCoveringMap f :=
  isCoveringMap_iff_isCoveringMapOn_univ.mpr
    ((closed_of_const hf N hfin hN).isCoveringMapOn_of_isLocalHomeomorphOn (fun x _ => hfin x) hf.isLocalHomeomorphOn)

/-! ## The space of the maps -/

variable {n : ℕ} (W : Subgroup (GL (Fin n) ℂ)) (D : ℕ)

/-- the coefficients of an equivariant map: the coefficient of the monomial `b` in the coordinate `i` -/
noncomputable def coefs : EqMaps W D →ₗ[ℂ] (Fin n × (Fin n →₀ ℕ) → ℂ) where
  toFun T := fun q => (T.1 q.1).coeff q.2
  map_add' _ _ := by funext q; simp
  map_smul' _ _ := by funext q; simp

/-- the topology of the coefficients on the space of the equivariant maps of degree `D` -/
noncomputable instance coefTop : TopologicalSpace (EqMaps W D) := TopologicalSpace.induced (coefs W D) inferInstance

/-- the pairs of a reduced system `T` and a fixed point of `T` -/
abbrev Family : Type := {q : RedSys W D × (Fin n → ℂ) // q.2 ∈ VT q.1.1.1}

/-- the projection `(T, x) ↦ T` -/
def proj (q : Family W D) : RedSys W D := q.1.1

variable {W D}

theorem coefs_inj : Function.Injective (coefs W D) := fun T T' h => by
  refine Subtype.ext (funext fun i => MvPolynomial.ext _ _ fun b => ?_)
  exact congrFun h (i, b)

instance : Module.Finite ℂ (EqMaps W D) := by
  have : Module.Finite ℂ (homogeneousSubmodule (Fin n) ℂ D) := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin n) ℂ D)
  let L : EqMaps W D →ₗ[ℂ] (Fin n → homogeneousSubmodule (Fin n) ℂ D) :=
    { toFun := fun T i => ⟨T.1 i, T.2.1 i⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective L fun T T' h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))

/-- linear coordinates on the space of the maps, which are homeomorphisms -/
theorem param : ∃ (r : ℕ) (Λ : (Fin r → ℂ) ≃ₗ[ℂ] EqMaps W D), Continuous Λ ∧ Continuous Λ.symm := by
  let Λ := (Module.finBasis ℂ (EqMaps W D)).equivFun.symm
  let g : (Fin (finrank ℂ (EqMaps W D)) → ℂ) →ₗ[ℂ] (Fin n × (Fin n →₀ ℕ) → ℂ) := (coefs W D).comp Λ.toLinearMap
  have h1 : LinearMap.ker g = ⊥ := LinearMap.ker_eq_bot.mpr (coefs_inj.comp Λ.injective)
  refine ⟨_, Λ, continuous_induced_rng.mpr g.continuous_of_finiteDimensional, ?_⟩
  rw [(LinearMap.isClosedEmbedding_of_injective h1).isInducing.continuous_iff]
  have h2 : ⇑g ∘ ⇑Λ.symm = ⇑(coefs W D) := funext fun T => congrArg (coefs W D) (Λ.apply_symm_apply T)
  rw [h2]
  exact continuous_induced_dom

theorem contDiff_proj {r : ℕ} (i : Fin r) : ContDiff ℂ 1 fun x : Fin r → ℂ => x i := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ) i).contDiff

theorem contDiff_eval (p : MvPolynomial (Fin n) ℂ) : ContDiff ℂ 1 fun x : Fin n → ℂ => eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_proj i)

/-- the derivative of a polynomial in the direction `u` -/
theorem fderiv_eval (p : MvPolynomial (Fin n) ℂ) (x u : Fin n → ℂ) : fderiv ℂ (fun x : Fin n → ℂ => eval x p) x u = ∑ j, eval x (pderiv j p) * u j := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have h1 := (contDiff_eval p).differentiable one_ne_zero x
    have h2 := (contDiff_eval q).differentiable one_ne_zero x
    simp only [map_add, add_mul, Finset.sum_add_distrib, ← hp, ← hq]
    rw [fderiv_fun_add h1 h2]; rfl
  | mul_X p i hp =>
    have h1 := (contDiff_eval p).differentiable one_ne_zero x
    have h2 : DifferentiableAt ℂ (fun x : Fin n → ℂ => x i) x := differentiableAt_apply i x
    simp only [map_mul, eval_X]
    rw [fderiv_fun_mul h1 h2]
    have h3 : fderiv ℂ (fun x : Fin n → ℂ => x i) x = ContinuousLinearMap.proj i := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).fderiv
    simp only [_root_.add_apply, _root_.smul_apply, h3, hp, Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, ContinuousLinearMap.proj_apply]
    congr 1
    · rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]; simp
    · exact Finset.sum_congr rfl fun j _ => by ring

variable (W D) in
/-- the projection from the pairs to the reduced systems is a local homeomorphism -/
theorem proj_local : IsLocalHomeomorph (proj W D) := by
  obtain ⟨r, Λ, hΛ, hΛs⟩ := param (W := W) (D := D)
  let F : (Fin r → ℂ) × (Fin n → ℂ) → (Fin n → ℂ) := fun q i => eval q.2 ((Λ q.1).1 i) - q.2 i
  have hF : ContDiff ℂ 1 F := by
    refine contDiff_pi.mpr fun i => ContDiff.sub ?_ ((contDiff_proj i).comp contDiff_snd)
    have h1 : (fun q : (Fin r → ℂ) × (Fin n → ℂ) => eval q.2 ((Λ q.1).1 i)) = fun q => ∑ j, q.1 j * eval q.2 ((Λ (Pi.single j 1)).1 i) := by
      funext q
      have h2 : q.1 = ∑ j, q.1 j • (Pi.single j (1 : ℂ) : Fin r → ℂ) := by
        funext l; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [h2, map_sum]
      simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, map_sum, smul_eval]
    rw [h1]
    exact ContDiff.sum fun j _ => ((contDiff_proj j).comp contDiff_fst).mul ((contDiff_eval _).comp contDiff_snd)
  let Ψ : (Fin r → ℂ) × (Fin n → ℂ) → (Fin r → ℂ) × (Fin n → ℂ) := fun q => (q.1, F q)
  have hΨ : ContDiff ℂ 1 Ψ := contDiff_fst.prodMk hF
  let ι : Family W D → (Fin r → ℂ) × (Fin n → ℂ) := fun z => (Λ.symm z.1.1.1, z.1.2)
  have hι : IsInducing ι := by
    have h1 : IsInducing (Λ.symm : EqMaps W D → (Fin r → ℂ)) := (Homeomorph.mk Λ.symm.toEquiv hΛs hΛ).isInducing
    have h2 : IsInducing (fun T : RedSys W D => Λ.symm T.1) := h1.comp IsInducing.subtypeVal
    have h3 : IsInducing (fun q : RedSys W D × (Fin n → ℂ) => ((Λ.symm q.1.1, q.2) : (Fin r → ℂ) × (Fin n → ℂ))) := h2.prodMap IsInducing.id
    have h4 : IsInducing (Subtype.val : Family W D → RedSys W D × (Fin n → ℂ)) := ⟨rfl⟩
    exact h3.comp h4
  have hF0 : ∀ z : Family W D, Ψ (ι z) = (Λ.symm z.1.1.1, 0) := fun z => by
    refine Prod.ext rfl (funext fun i => ?_)
    change eval z.1.2 ((Λ (Λ.symm z.1.1.1)).1 i) - z.1.2 i = 0
    rw [Λ.apply_symm_apply, sub_eq_zero]; exact z.2 i
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro z
  have hs : HasStrictFDerivAt Ψ (fderiv ℂ Ψ (ι z)) (ι z) := (hΨ.contDiffAt).hasStrictFDerivAt one_ne_zero
  have hinj : Function.Injective (fderiv ℂ Ψ (ι z)) := by
    rw [← ContinuousLinearMap.coe_coe, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨dp, dx⟩ h0
    have h1 : fderiv ℂ Ψ (ι z) = (ContinuousLinearMap.fst ℂ _ _).prod (fderiv ℂ F (ι z)) :=
      (hasFDerivAt_fst.prodMk (hF.differentiable one_ne_zero (ι z)).hasFDerivAt).fderiv
    rw [ContinuousLinearMap.coe_coe, h1, ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at h0
    obtain ⟨h2, h3⟩ := h0
    change dp = 0 at h2
    subst h2
    refine Prod.ext rfl (z.1.1.2.2 z.1.2 z.2 dx (funext fun i => ?_))
    have h4 : HasFDerivAt (fun x : Fin n → ℂ => F (Λ.symm z.1.1.1, x)) ((fderiv ℂ F (ι z)).comp (ContinuousLinearMap.inr ℂ _ _)) z.1.2 :=
      (hF.differentiable one_ne_zero (ι z)).hasFDerivAt.comp z.1.2 (hasFDerivAt_prodMk_right _ _)
    have h5 : HasFDerivAt (fun x : Fin n → ℂ => eval x (z.1.1.1.1 i) - x i) ((ContinuousLinearMap.proj i).comp ((fderiv ℂ F (ι z)).comp (ContinuousLinearMap.inr ℂ _ _))) z.1.2 := by
      have h6 := (hasFDerivAt_pi'.mp h4) i
      have h7 : (fun x : Fin n → ℂ => F (Λ.symm z.1.1.1, x) i) = fun x => eval x (z.1.1.1.1 i) - x i := funext fun x => by
        change eval x ((Λ (Λ.symm z.1.1.1)).1 i) - x i = _
        rw [Λ.apply_symm_apply]
      rwa [h7] at h6
    have h8 : fderiv ℂ (fun x : Fin n → ℂ => eval x (z.1.1.1.1 i) - x i) z.1.2 dx = 0 := by
      rw [h5.fderiv]
      exact congrFun h3 i
    rw [fderiv_fun_sub ((contDiff_eval _).differentiable one_ne_zero _) (differentiableAt_apply i _), _root_.sub_apply, fderiv_eval] at h8
    have h9 : fderiv ℂ (fun x : Fin n → ℂ => x i) z.1.2 = ContinuousLinearMap.proj i := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).fderiv
    rw [h9] at h8
    exact sub_eq_zero.mp h8
  let e : ((Fin r → ℂ) × (Fin n → ℂ)) ≃L[ℂ] ((Fin r → ℂ) × (Fin n → ℂ)) :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℂ Ψ (ι z)).toLinearMap hinj).toContinuousLinearEquiv
  have he : (e : _ →L[ℂ] _) = fderiv ℂ Ψ (ι z) := ContinuousLinearMap.ext fun _ => rfl
  rw [← he] at hs
  let φ := hs.toOpenPartialHomeomorph Ψ
  have hφ : ∀ q, φ q = Ψ q := fun q => rfl
  have hz : ι z ∈ φ.source := hs.mem_toOpenPartialHomeomorph_source
  refine ⟨ι ⁻¹' φ.source, (φ.open_source.preimage hι.continuous).mem_nhds hz, ?_⟩
  rw [isOpenEmbedding_iff_continuous_injective_isOpenMap]
  refine ⟨(continuous_fst.comp continuous_subtype_val).comp continuous_subtype_val, ?_, ?_⟩
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have h1 : a.1.1 = b.1.1 := hab
    have h2 : φ (ι a) = φ (ι b) := by rw [hφ, hφ, hF0, hF0, h1]
    have h3 := φ.injOn ha hb h2
    have h4 : (ι a).2 = (ι b).2 := congrArg Prod.snd h3
    have h5 : a = b := Subtype.ext (Prod.ext h1 h4)
    exact Subtype.ext h5
  · intro O hO
    obtain ⟨O₁, hO₁, rfl⟩ := isOpen_induced_iff.mp hO
    obtain ⟨O₂, hO₂, rfl⟩ := hι.isOpen_iff.mp hO₁
    have h1 : IsOpen (φ '' (O₂ ∩ φ.source)) := φ.isOpen_image_of_subset_source (hO₂.inter φ.open_source) Set.inter_subset_right
    have h2 : Continuous fun T : RedSys W D => ((Λ.symm T.1, 0) : (Fin r → ℂ) × (Fin n → ℂ)) := (hΛs.comp continuous_subtype_val).prodMk continuous_const
    convert h1.preimage h2 using 1
    ext T
    constructor
    · rintro ⟨⟨a, ha⟩, haO, rfl⟩
      exact ⟨ι a, ⟨haO, ha⟩, by rw [hφ, hF0]; rfl⟩
    · rintro ⟨⟨p, x⟩, ⟨hq1, hq2⟩, hq⟩
      rw [hφ] at hq
      have h3 : p = Λ.symm T.1 := congrArg Prod.fst hq
      have h4 : F (p, x) = 0 := congrArg Prod.snd hq
      subst h3
      have h5 : x ∈ VT T.1.1 := fun i => by
        have h6 : eval x ((Λ (Λ.symm T.1)).1 i) - x i = 0 := congrFun h4 i
        rw [Λ.apply_symm_apply] at h6
        exact sub_eq_zero.mp h6
      exact ⟨⟨⟨(T, x), h5⟩, hq2⟩, hq1, rfl⟩

/-- a reduced system of degree `D ≥ 2` has `D ^ n` fixed points -/
theorem card_fixed (hD : 2 ≤ D) (T : RedSys W D) : (VT T.1.1).Finite ∧ (VT T.1.1).ncard = D ^ n := by
  have h1 := T.2.1.1.1
  have h2 := T.2.1.2
  have hfin := VT_finite hD h1 h2
  refine ⟨hfin, ?_⟩
  obtain ⟨h3, -⟩ := quot_finrank hD h1 h2
  rw [← sum_mult hD h1 h2, finsum_mem_eq_finite_toFinset_sum _ hfin, Set.ncard_eq_toFinset_card _ hfin, Finset.card_eq_sum_ones]
  exact Finset.sum_congr rfl fun v hv => ((mult_eq_one_iff (hfin.mem_toFinset.mp hv)).mpr (T.2.2 v (hfin.mem_toFinset.mp hv))).symm

theorem proj_fibre (T : RedSys W D) : Set.BijOn (fun q : Family W D => q.1.2) (proj W D ⁻¹' {T}) (VT T.1.1) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro q rfl; exact q.2
  · intro q hq q' hq' h
    exact Subtype.ext (Prod.ext ((show q.1.1 = T from hq).trans (show q'.1.1 = T from hq').symm) h)
  · intro x hx; exact ⟨⟨(T, x), hx⟩, rfl, rfl⟩

instance : T2Space (EqMaps W D) := T2Space.of_injective_continuous coefs_inj continuous_induced_dom

/-- a Zariski open set of equivariant maps is connected or empty, in the topology of the coefficients -/
theorem connected_of_open {U : Set (EqMaps W D)} (hU : GSTRONG.ZOpen U) : IsPreconnected U := by
  obtain ⟨S, hS, rfl⟩ := hU
  refine isPreconnected_of_forall_pair fun v hv w hw => ?_
  obtain ⟨f, hf, hfv⟩ := hv
  obtain ⟨P, hP⟩ := polyFun_line (hS f hf) v (w - v)
  have hP0 : P ≠ 0 := by
    rintro rfl
    exact hfv (by have := hP 0; rwa [zero_smul, add_zero, Polynomial.eval_zero] at this)
  let L : ℂ → EqMaps W D := fun z => v + z • (w - v)
  have hL : Continuous L := by
    refine continuous_induced_rng.mpr (continuous_pi fun q => ?_)
    have h1 : (fun z => (coefs W D ∘ L) z q) = fun z => coefs W D v q + z * coefs W D (w - v) q := by
      funext z; simp only [L, Function.comp_apply, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [h1]
    exact continuous_const.add (continuous_id.mul continuous_const)
  let Z : Set ℂ := {z | L z ∉ {v | ∃ f ∈ S, f v ≠ 0}}
  have hZ : Z.Countable := by
    refine ((P.roots.toFinset.finite_toSet).subset fun z hz => ?_).countable
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
    by_contra h2
    exact hz ⟨f, hf, by rwa [← hP] at h2⟩
  have hc : IsPreconnected Zᶜ := (hZ.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
  refine ⟨L '' Zᶜ, ?_, ⟨0, ?_, by simp [L]⟩, ⟨1, ?_, by simp [L]⟩, hc.image L hL.continuousOn⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact not_not.mp hz
  · refine not_not.mpr ?_
    simpa [L] using (⟨f, hf, hfv⟩ : ∃ f ∈ S, f v ≠ 0)
  · refine not_not.mpr ?_
    simpa [L] using hw

/-- **the reduced systems form a connected space, and their fixed points form a finite covering of it.** -/
theorem reduced_family (hW : IsCRG W) {h : ℕ} (hh : 0 < h) {d ds : Fin n → ℕ} (hd : IsDegrees W d) (hds : IsCodegrees W ds)
    (hD : ∃ σ : Equiv.Perm (Fin n), ∀ i, d i + ds (σ i) = h) (m : ℕ) :
    ConnectedSpace (RedSys W ((m + 1) * h + 1)) ∧ IsCoveringMap (proj W ((m + 1) * h + 1)) ∧
    ∀ T : RedSys W ((m + 1) * h + 1), (proj W ((m + 1) * h + 1) ⁻¹' {T}).Finite ∧ (proj W ((m + 1) * h + 1) ⁻¹' {T}).ncard = ((m + 1) * h + 1) ^ n := by
  have hD2 : 2 ≤ (m + 1) * h + 1 := by have : 0 < (m + 1) * h := by positivity
                                       omega
  obtain ⟨h1, h2⟩ := theorem_generic hW hh hd hds hD m
  have h3 : ∀ T : RedSys W ((m + 1) * h + 1), (proj W ((m + 1) * h + 1) ⁻¹' {T}).Finite ∧ (proj W ((m + 1) * h + 1) ⁻¹' {T}).ncard = ((m + 1) * h + 1) ^ n := fun T => by
    obtain ⟨h4, h5⟩ := card_fixed hD2 T
    have h6 := proj_fibre T
    refine ⟨Set.Finite.of_finite_image (h6.image_eq ▸ h4) h6.injOn, ?_⟩
    rw [← h5, ← h6.image_eq, h6.injOn.ncard_image]
  exact ⟨isConnected_iff_connectedSpace.mp ⟨h2, connected_of_open h1⟩, covering_of_const (proj_local W _) _ (fun T => (h3 T).1) (fun T => (h3 T).2), h3⟩

end StrongParking.GapCovering
