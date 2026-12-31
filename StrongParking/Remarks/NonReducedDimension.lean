/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.NonReducedComponent

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The dimensions in the text after Proposition B.3

Place: Appendix B, the text after the proof of Proposition B.3.

=== PRINTED TEXT
"By Theorem 8.7 the nonreduced systems form a proper closed subset of S, so all its irreducible components have dimension less than dim A. By (1) to (3) the set H_v cap S consists of nonreduced systems, and it is a non-empty open subset of a hyperplane, so it is irreducible of dimension dim A - 1. It is also closed in S. Therefore H_v cap S is an irreducible component of the set of nonreduced systems."

=== DEFINITIONS
`Zar E` is the complex vector space `E` with the Zariski topology: the open sets are the sets `ZOpen` of the other modules. `zdim Z` is the dimension of the subspace `Z` of `Zar E`: the least upper bound of the lengths `l` of the chains `Z_0 < Z_1 < ... < Z_l` of irreducible closed subsets of `Z` (Mathlib: `topologicalKrullDim`; the empty set has dimension `⊥`). Irreducible and irreducible component are the notions of Mathlib for a topological space.

The theorems are `nonreduced_dim` (the first sentence) and `component_dim` (the other sentences).

No published theorem is a hypothesis.
-/

set_option autoImplicit false

open Module Matrix NCCount NCL MvPolynomial NRK2 PARKRANGE AppendixB TopologicalSpace
open GSTRONG (PolyFun ZOpen HomW RR)
open StrongParking.GapComponent
open scoped RealInnerProductSpace

namespace StrongParking.ComponentDimension

section abstract

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

theorem zopen_iff {U : Set E} : ZOpen U ↔ ∀ v ∈ U, ∃ f ∈ PolyFun E, f v ≠ 0 ∧ ∀ w, f w ≠ 0 → w ∈ U := by
  constructor
  · rintro ⟨S, hS, rfl⟩ v ⟨f, hf, hv⟩
    exact ⟨f, hS f hf, hv, fun w hw => ⟨f, hf, hw⟩⟩
  · intro h
    refine ⟨{f | f ∈ PolyFun E ∧ ∀ w, f w ≠ 0 → w ∈ U}, fun f hf => hf.1, Set.ext fun v => ⟨fun hv => ?_, ?_⟩⟩
    · obtain ⟨f, h1, h2, h3⟩ := h v hv
      exact ⟨f, ⟨h1, h3⟩, h2⟩
    · rintro ⟨f, hf, hv⟩
      exact hf.2 v hv

/-- the space `E`, with the Zariski topology -/
def Zar (E : Type*) : Type _ := E

/-- a subset of `E`, as a subset of the topological space `Zar E` -/
def zar (Z : Set E) : Set (Zar E) := Z

/-- the Zariski topology: the open sets are the sets `ZOpen` -/
instance zariski : TopologicalSpace (Zar E) where
  IsOpen U := ZOpen (E := E) U
  isOpen_univ := zopen_iff.2 fun v _ => ⟨1, (PolyFun E).one_mem, one_ne_zero, fun _ _ => trivial⟩
  isOpen_inter U V hU hV := zopen_iff.2 fun v hv => by
    obtain ⟨f, f1, f2, f3⟩ := zopen_iff.1 hU v hv.1
    obtain ⟨g, g1, g2, g3⟩ := zopen_iff.1 hV v hv.2
    exact ⟨f * g, (PolyFun E).mul_mem f1 g1, mul_ne_zero f2 g2, fun w hw => ⟨f3 w (left_ne_zero_of_mul hw), g3 w (right_ne_zero_of_mul hw)⟩⟩
  isOpen_sUnion s hs := zopen_iff.2 fun v hv => by
    obtain ⟨U, hU, hvU⟩ := hv
    obtain ⟨f, f1, f2, f3⟩ := zopen_iff.1 (hs U hU) v hvU
    exact ⟨f, f1, f2, fun w hw => ⟨U, hU, f3 w hw⟩⟩

theorem isOpen_zar {U : Set E} : IsOpen (zar U) ↔ ZOpen U := Iff.rfl

theorem zopen_univ : ZOpen (Set.univ : Set E) := isOpen_univ (X := Zar E)

/-- the dimension of a subset in the Zariski topology: the least upper bound of the lengths of the chains of irreducible closed subsets -/
noncomputable def zdim (Z : Set E) : WithBot ℕ∞ := topologicalKrullDim (zar Z)

theorem open_ne {f : E → ℂ} (hf : f ∈ PolyFun E) : IsOpen (zar {v | f v ≠ 0}) := zopen_iff.2 fun _ hv => ⟨f, hf, hv, fun _ hw => hw⟩

theorem closed_eq {f : E → ℂ} (hf : f ∈ PolyFun E) : IsClosed (zar {v | f v = 0}) := isOpen_compl_iff.1 (open_ne (E := E) hf)

theorem univ_eq : {v : E | v ∈ (Set.univ : Set E) ∧ v - 0 ∈ (⊤ : Submodule ℂ E)} = Set.univ := Set.eq_univ_of_forall fun _ => ⟨trivial, trivial⟩

/-- the irreducible sets of the Zariski topology are the sets `Irr` -/
theorem irr_iff {Z : Set E} : IsIrreducible (zar Z) ↔ Irr Z := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun f hf g hg h => ?_⟩
    by_contra hc
    push Not at hc
    obtain ⟨⟨a, ha, hfa⟩, b, hb, hgb⟩ := hc
    obtain ⟨c, hc, h3, h4⟩ := h2 _ _ (open_ne hf) (open_ne hg) ⟨a, ha, hfa⟩ ⟨b, hb, hgb⟩
    exact mul_ne_zero h3 h4 (h c hc)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro U V hU hV ⟨a, ha, haU⟩ ⟨b, hb, hbV⟩
    obtain ⟨f, f1, f2, f3⟩ := zopen_iff.1 hU a haU
    obtain ⟨g, g1, g2, g3⟩ := zopen_iff.1 hV b hbV
    by_contra hc
    rcases h2 f f1 g g1 (fun z hz => by
      by_contra h0
      exact hc ⟨z, hz, f3 z (left_ne_zero_of_mul h0), g3 z (right_ne_zero_of_mul h0)⟩) with h | h
    · exact f2 (h a ha)
    · exact g2 (h b hb)

/-- an irreducible set in a subspace -/
theorem irr_sub {X T : Set E} (hT : Irr T) (hTX : T ⊆ X) : IsIrreducible (Subtype.val ⁻¹' zar T : Set (zar X)) := by
  obtain ⟨⟨a, ha⟩, h⟩ := irr_iff.2 hT
  refine ⟨⟨⟨a, hTX ha⟩, ha⟩, ?_⟩
  rintro _ _ ⟨U, hU, rfl⟩ ⟨V, hV, rfl⟩ ⟨x, hx, hxU⟩ ⟨y, hy, hyV⟩
  obtain ⟨z, hz, h1, h2⟩ := h U V hU hV ⟨x.1, hx, hxU⟩ ⟨y.1, hy, hyV⟩
  exact ⟨⟨z, hTX hz⟩, hz, h1, h2⟩

/-- an affine subspace through a point of an open set meets the open set in an irreducible set -/
theorem irr_affine {S : Set E} (hS : ZOpen S) {a : E} (ha : a ∈ S) (M : Submodule ℂ E) : Irr {v | v ∈ S ∧ v - a ∈ M} := by
  refine ⟨⟨a, ha, by rw [sub_self]; exact M.zero_mem⟩, fun f hf g hg hfg => ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨⟨p, ⟨hpS, hpM⟩, hfp⟩, q, ⟨-, hqM⟩, hgq⟩ := hc
  obtain ⟨s, s1, s2, s3⟩ := zopen_iff.1 hS p hpS
  obtain ⟨t, h1, h2⟩ := line_ne ((PolyFun E).mul_mem s1 hf) hg (a := p) (b := q) (mul_ne_zero s2 hfp) hgq
  have h3 := mul_ne_zero_iff.mp h1
  refine mul_ne_zero h3.2 h2 (hfg _ ⟨s3 _ h3.1, ?_⟩)
  have h4 : p + t • (q - p) - a = (p - a) + t • ((q - a) - (p - a)) := by module
  rw [h4]
  exact M.add_mem hpM (M.smul_mem _ (M.sub_mem hqM hpM))

theorem closed_affine [FiniteDimensional ℂ E] (a : E) (M : Submodule ℂ E) : IsClosed (zar {v | v - a ∈ M}) := by
  refine ⟨zopen_iff.2 fun v hv => ?_⟩
  obtain ⟨φ, h1, h2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (show v - a ∉ M from hv) inferInstance
  refine ⟨fun w => φ w - φ a, (PolyFun E).sub_mem (poly_lin φ) ((PolyFun E).algebraMap_mem (φ a)), by change φ v - φ a ≠ 0; rwa [← map_sub], fun w hw hwM => hw ?_⟩
  have h3 : φ (w - a) ∈ M.map φ := Submodule.mem_map_of_mem hwM
  rw [h2, Submodule.mem_bot, map_sub] at h3
  exact h3

/-- lower bound: a flag of affine subspaces -/
theorem le_zdim [FiniteDimensional ℂ E] {S : Set E} (hS : ZOpen S) {a : E} (ha : a ∈ S) (M : Submodule ℂ E) :
    (finrank ℂ M : WithBot ℕ∞) ≤ zdim {v | v ∈ S ∧ v - a ∈ M} := by
  let b := finBasis ℂ M
  let F : Fin (finrank ℂ M + 1) → Submodule ℂ E := fun i => (b.flag i).map M.subtype
  have hF : StrictMono F := fun i j hij => Submodule.map_strictMono_of_injective M.injective_subtype (b.flag_strictMono hij)
  have hFM : ∀ i, F i ≤ M := fun i => Submodule.map_subtype_le M _
  let g : Fin (finrank ℂ M + 1) → IrreducibleCloseds (zar {v | v ∈ S ∧ v - a ∈ M}) := fun i =>
    ⟨Subtype.val ⁻¹' zar {v | v ∈ S ∧ v - a ∈ F i}, irr_sub (irr_affine hS ha (F i)) fun v hv => ⟨hv.1, hFM i hv.2⟩, by
      have h1 : (Subtype.val ⁻¹' zar {v | v ∈ S ∧ v - a ∈ F i} : Set (zar {v | v ∈ S ∧ v - a ∈ M})) = Subtype.val ⁻¹' zar {v | v - a ∈ F i} :=
        Set.ext fun x => ⟨fun hx => hx.2, fun hx => ⟨x.2.1, hx⟩⟩
      rw [h1]
      exact (closed_affine a (F i)).preimage continuous_subtype_val⟩
  have hg : StrictMono g := fun i j hij => by
    have h1 := hF hij
    refine lt_of_le_of_ne (fun x hx => ⟨hx.1, h1.le hx.2⟩) fun h2 => ?_
    obtain ⟨u, hu, hui⟩ := IsConcreteLE.exists_of_lt h1
    obtain ⟨s, s1, s2, s3⟩ := zopen_iff.1 hS a ha
    obtain ⟨P, hP⟩ := PARKDEGEN.polyFun_line s1 a u
    have hP0 : P ≠ 0 := by rintro rfl; exact s2 (by have := hP 0; rwa [zero_smul, add_zero, Polynomial.eval_zero] at this)
    obtain ⟨t, ht⟩ : ∃ t : ℂ, (P * Polynomial.X).eval t ≠ 0 := by
      by_contra hc
      push Not at hc
      exact mul_ne_zero hP0 Polynomial.X_ne_zero (Polynomial.funext fun t => by rw [hc t, Polynomial.eval_zero])
    rw [Polynomial.eval_mul, Polynomial.eval_X, ← hP] at ht
    have h3 : a + t • u ∈ S := s3 _ (left_ne_zero_of_mul ht)
    have h4 : a + t • u - a = t • u := by abel
    have h5 : t • u ∈ F j := (F j).smul_mem t hu
    have h6 : (⟨a + t • u, h3, by rw [h4]; exact hFM j h5⟩ : zar {v | v ∈ S ∧ v - a ∈ M}) ∈ g j := ⟨h3, by rw [h4]; exact h5⟩
    rw [← h2] at h6
    have h7 : a + t • u - a ∈ F i := h6.2
    rw [h4] at h7
    exact hui ((Submodule.smul_mem_iff _ (right_ne_zero_of_mul ht)).1 h7)
  exact Order.LTSeries.length_le_krullDim (LTSeries.mk (finrank ℂ M) g hg)

/-- the ring of the polynomial functions has at most the Krull dimension `dim E` -/
theorem ring_le [FiniteDimensional ℂ E] : ringKrullDim (PolyFun E) ≤ finrank ℂ E := by
  let b := finBasis ℂ E
  let x : Fin (finrank ℂ E) → PolyFun E := fun i => ⟨_, poly_lin (b.coord i)⟩
  have h : Function.Surjective (aeval x : MvPolynomial (Fin (finrank ℂ E)) ℂ →ₐ[ℂ] PolyFun E) := by
    rintro ⟨f, hf⟩
    suffices h1 : ∃ p, ((aeval x p : PolyFun E) : E → ℂ) = f from h1.imp fun p hp => Subtype.ext hp
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      obtain ⟨φ, rfl⟩ := hf
      refine ⟨∑ i, C (φ (b i)) * X i, funext fun v => ?_⟩
      have h2 : φ v = ∑ i, φ (b i) * b.coord i v := by
        conv_lhs => rw [← b.sum_repr v, map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl
      change (PolyFun E).val (aeval x (∑ i, C (φ (b i)) * X i)) v = φ v
      rw [map_sum, map_sum, Finset.sum_apply, h2]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, aeval_X, algHom_C]; rfl
    | algebraMap r => exact ⟨C r, by rw [algHom_C]; rfl⟩
    | add f g _ _ hf hg =>
      obtain ⟨p, rfl⟩ := hf; obtain ⟨q, rfl⟩ := hg
      exact ⟨p + q, by rw [map_add]; rfl⟩
    | mul f g _ _ hf hg =>
      obtain ⟨p, rfl⟩ := hf; obtain ⟨q, rfl⟩ := hg
      exact ⟨p * q, by rw [map_mul]; rfl⟩
  refine (ringKrullDim_le_of_surjective (aeval x : MvPolynomial (Fin (finrank ℂ E)) ℂ →ₐ[ℂ] PolyFun E).toRingHom h).trans (le_of_eq ?_)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- the prime ideal of the functions that vanish on an irreducible closed set -/
def van (Z : IrreducibleCloseds (Zar E)) : PrimeSpectrum (PolyFun E) where
  asIdeal :=
    { carrier := {f | ∀ z ∈ (Z : Set (Zar E)), f.1 z = 0}
      add_mem' := fun {f g} hf hg z hz => by change f.1 z + g.1 z = 0; rw [hf z hz, hg z hz, add_zero]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun f g hg z hz => by change f.1 z * g.1 z = 0; rw [hg z hz, mul_zero] }
  isPrime := by
    have h : Irr (E := E) (Z : Set (Zar E)) := irr_iff.1 Z.isIrreducible
    refine ⟨fun h1 => ?_, fun {f g} hfg => h.2 f.1 f.2 g.1 g.2 hfg⟩
    obtain ⟨z, hz⟩ := h.1
    have h2 := (Ideal.eq_top_iff_one _).1 h1 z hz
    exact one_ne_zero h2

theorem van_strict : StrictMono fun Z : IrreducibleCloseds (Zar E) => OrderDual.toDual (van Z) := fun Z Y hZY => by
  have h1 : van Y ≤ van Z := fun f hf z hz => hf z (hZY.le hz)
  refine lt_of_le_of_ne h1 fun h2 => hZY.not_ge fun y hy => ?_
  by_contra hc
  obtain ⟨f, f1, f2, f3⟩ := zopen_iff.1 Z.isClosed.isOpen_compl y hc
  have h3 : (⟨f, f1⟩ : PolyFun E) ∈ (van Z).asIdeal := fun z hz => by
    by_contra h0
    exact f3 z h0 hz
  have h4 : van Z = van Y := OrderDual.toDual.injective h2
  rw [h4] at h3
  exact f2 (h3 y hy)

/-- the space `E` has at most the dimension `dim E` -/
theorem zar_le [FiniteDimensional ℂ E] : topologicalKrullDim (Zar E) ≤ finrank ℂ E :=
  (Order.krullDim_le_of_strictMono _ van_strict).trans ((Order.krullDim_orderDual (α := PrimeSpectrum (PolyFun E))).le.trans ring_le)

theorem univ_dim [FiniteDimensional ℂ E] : zdim (Set.univ : Set E) = finrank ℂ E := by
  refine le_antisymm ((topologicalKrullDim_subspace_le (Zar E) _).trans zar_le) ?_
  have h1 := le_zdim (E := E) (S := Set.univ) zopen_univ (Set.mem_univ 0) ⊤
  rwa [finrank_top, univ_eq] at h1

/-- a chain in a set on which a function that is not `0` vanishes is not longer than `dim E - 1` -/
theorem chain_lt [FiniteDimensional ℂ E] {X : Set E} {f : E → ℂ} (hf : f ∈ PolyFun E) {p : E} (hp : f p ≠ 0) (hX : ∀ x ∈ X, f x = 0)
    (l : LTSeries (IrreducibleCloseds (zar X))) : l.length + 1 ≤ finrank ℂ E := by
  have hu : IsIrreducible (Set.univ : Set (Zar E)) := by
    have h1 := irr_iff.2 (irr_affine (E := E) (S := Set.univ) zopen_univ (Set.mem_univ 0) ⊤)
    rwa [univ_eq] at h1
  let q := l.map _ (IrreducibleCloseds.map_strictMono_of_isInducing (Topology.IsInducing.subtypeVal (t := zar X)))
  have h2 : q.last < ⟨Set.univ, hu, isClosed_univ⟩ := by
    refine lt_of_le_of_ne (fun _ _ => trivial) fun h3 => hp ?_
    have h4 : p ∈ closure (Subtype.val '' (l.last : Set (zar X))) := by
      have h5 : (p : Zar E) ∈ q.last := by rw [h3]; trivial
      exact h5
    exact closure_minimal (t := zar {v | f v = 0}) (by rintro _ ⟨x, -, rfl⟩; exact hX x.1 x.2) (closed_eq hf) h4
  have h6 := (Order.LTSeries.length_le_krullDim (q.snoc _ h2)).trans zar_le
  exact_mod_cast h6

theorem zdim_lt [FiniteDimensional ℂ E] {X : Set E} {f : E → ℂ} (hf : f ∈ PolyFun E) {p : E} (hp : f p ≠ 0) (hX : ∀ x ∈ X, f x = 0) :
    zdim X < finrank ℂ E ∧ zdim X ≤ ((finrank ℂ E - 1 : ℕ) : WithBot ℕ∞) := by
  have h1 : zdim X ≤ ((finrank ℂ E - 1 : ℕ) : WithBot ℕ∞) := iSup_le fun l => by
    have := chain_lt hf hp hX l
    exact_mod_cast (show l.length ≤ finrank ℂ E - 1 by omega)
  refine ⟨?_, h1⟩
  rcases isEmpty_or_nonempty (IrreducibleCloseds (zar X)) with h | ⟨⟨Z⟩⟩
  · have h2 : zdim X = ⊥ := Order.krullDim_eq_bot_iff.2 h
    rw [h2]; exact WithBot.bot_lt_coe _
  · have := chain_lt hf hp hX (RelSeries.singleton _ Z)
    exact h1.trans_lt (by exact_mod_cast (show finrank ℂ E - 1 < finrank ℂ E by omega))

/-- an open part of a hyperplane has the dimension `dim E - 1` -/
theorem hyper_dim [FiniteDimensional ℂ E] {L : E →ₗ[ℂ] ℂ} (hL : L ≠ 0) {S : Set E} (hS : ZOpen S) {a : E} (ha : a ∈ S) (haL : L a = 0) :
    zdim {v | v ∈ S ∧ L v = 0} + 1 = zdim (Set.univ : Set E) := by
  obtain ⟨p, hp⟩ : ∃ p, L p ≠ 0 := by
    by_contra h0; push Not at h0
    exact hL (LinearMap.ext h0)
  have h1 : finrank ℂ (LinearMap.ker L) + 1 = finrank ℂ E := by
    have h2 := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 (LinearMap.surjective hL), finrank_top, finrank_self] at h2
    omega
  have h3 : {v | v ∈ S ∧ L v = 0} = {v | v ∈ S ∧ v - a ∈ LinearMap.ker L} := by
    ext v
    simp only [Set.mem_ofPred_eq, LinearMap.mem_ker, map_sub, haL, sub_zero]
  have h4 : zdim {v | v ∈ S ∧ L v = 0} = (finrank ℂ (LinearMap.ker L) : WithBot ℕ∞) := by
    refine le_antisymm ?_ (by rw [h3]; exact le_zdim hS ha _)
    have h5 := (zdim_lt (poly_lin L) hp (X := {v | v ∈ S ∧ L v = 0}) fun x hx => hx.2).2
    rwa [show finrank ℂ E - 1 = finrank ℂ (LinearMap.ker L) by omega] at h5
  rw [h4, univ_dim, ← h1]
  norm_cast

/-- a maximal irreducible subset `T` of `X` is an irreducible component of the subspace `X` -/
theorem mem_comp {X T : Set E} (hT : Irr T) (hTX : T ⊆ X) (hmax : ∀ Z : Set E, Irr Z → Z ⊆ X → T ⊆ Z → Z = T) :
    (Subtype.val ⁻¹' zar T : Set (zar X)) ∈ irreducibleComponents (zar X) := by
  refine ⟨irr_sub hT hTX, fun Z hZ hTZ x hx => ?_⟩
  have h1 : Irr (E := E) (Subtype.val '' Z : Set (Zar E)) := irr_iff.1 (hZ.image _ continuous_subtype_val.continuousOn)
  have h2 := hmax _ h1 (by rintro _ ⟨y, -, rfl⟩; exact y.2) fun t ht => ⟨⟨t, hTX ht⟩, hTZ ht, rfl⟩
  have h3 : x.1 ∈ (Subtype.val '' Z : Set (Zar E)) := ⟨x, hx, rfl⟩
  rw [h2] at h3
  exact h3

end abstract

variable {n : ℕ} {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} {c : W}

instance homW_finite (D : ℕ) : FiniteDimensional ℂ (HomW W D) := by
  have : Module.Finite ℂ (homogeneousSubmodule (Fin n) ℂ D) := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin n) ℂ D)
  let φ : HomW W D →ₗ[ℂ] (Fin n → homogeneousSubmodule (Fin n) ℂ D) :=
    LinearMap.pi fun i => ((LinearMap.proj i).comp (HomW W D).subtype).codRestrict _ fun T => (mem_homogeneousSubmodule _ _).2 (T.2.1 i)
  exact Module.Finite.of_injective φ fun S T h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))

/-- the set of the nonreduced systems of the space `𝒜` -/
def NonRed (W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)) (D : ℕ) : Set (HomW W D) := Sy W D \ RR W D

/-- **The nonreduced systems form a proper closed subset of the set of systems, and all its irreducible components have dimension less than `dim 𝒜`.**

PRINTED WORDS: "Let S in A be the set of systems. It is Zariski open [...]. By Theorem 8.7 the nonreduced systems form a proper closed subset of S, so all its irreducible components have dimension less than dim A."

HAND PROOF. The set `R` of the reduced systems is Zariski open and not empty (Theorem 8.7), so there is a polynomial function `f` that vanishes outside `R` and is not `0` at a point `p`. Let `X` be the set of the nonreduced systems, and let `Z_0 < ... < Z_l` be a chain of irreducible closed subsets of `X`. The closures in `𝒜` form a strict chain, `f = 0` on each of them, and `𝒜` is irreducible, so `𝒜` can be added at the end: there is a chain of length `l + 1` in `𝒜`. The ideals of the functions that vanish on its members are primes, and they form a strict chain in the ring of the polynomial functions. This ring is a quotient of the polynomial ring in `d = dim 𝒜` variables, so its Krull dimension is at most `d`, and `l + 1 ≤ d`. A flag of subspaces shows that the dimension of `𝒜` is `d`. A component of `X` is a subspace of `X`, so its dimension is not larger than that of `X`.

FIDELITY. `W` is a finite irreducible real reflection group in dimension `n ≥ 1` (`NeZero n`), `c` a Coxeter element, `D = (m+1) h + 1`, `𝒜 = HomW W D`; `Sy` is the set of the systems, `NonRed` the set of the systems whose quotient ring is not reduced. Dimension is `zdim`, the greatest length of a chain of irreducible closed subsets in the Zariski topology. Differences from the print: (1) the clause that the dimension of `𝒜` in this sense is the dimension of the vector space is added; (2) the bound is also stated for the whole set `NonRed`, not only for its components; (3) the reason that the print gives for the openness of the set of systems is not a clause, only the openness is. Nothing in the quoted sentences is missing. -/
theorem nonreduced_dim [NeZero n] (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) (m : ℕ) :
    IsOpen (zar (Sy W ((m + 1) * orderOf c + 1))) ∧
    NonRed W ((m + 1) * orderOf c + 1) ⊂ Sy W ((m + 1) * orderOf c + 1) ∧
    IsClosed (Subtype.val ⁻¹' zar (NonRed W ((m + 1) * orderOf c + 1)) : Set (zar (Sy W ((m + 1) * orderOf c + 1)))) ∧
    zdim (Set.univ : Set (HomW W ((m + 1) * orderOf c + 1))) = finrank ℂ (HomW W ((m + 1) * orderOf c + 1)) ∧
    zdim (NonRed W ((m + 1) * orderOf c + 1)) < zdim (Set.univ : Set (HomW W ((m + 1) * orderOf c + 1))) ∧
    ∀ Z ∈ irreducibleComponents (zar (NonRed W ((m + 1) * orderOf c + 1))),
      topologicalKrullDim Z < zdim (Set.univ : Set (HomW W ((m + 1) * orderOf c + 1))) := by
  obtain ⟨hR, p, hp⟩ := GSTRONG.unit_RR_open W c m hW hc
  obtain ⟨f, f1, f2, f3⟩ := zopen_iff.1 hR p hp
  have h1 : zdim (NonRed W ((m + 1) * orderOf c + 1)) < zdim (Set.univ : Set (HomW W ((m + 1) * orderOf c + 1))) := by
    rw [univ_dim]
    refine (zdim_lt f1 f2 fun x hx => ?_).1
    by_contra h0
    exact hx.2 (f3 x h0)
  refine ⟨sy_open, ⟨fun T hT => hT.1, fun h => (h hp.1).2 hp⟩, ?_, univ_dim, h1, fun Z _ => (topologicalKrullDim_subspace_le _ Z).trans_lt h1⟩
  have h2 : (Subtype.val ⁻¹' zar (NonRed W ((m + 1) * orderOf c + 1)) : Set (zar (Sy W ((m + 1) * orderOf c + 1)))) = (Subtype.val ⁻¹' zar (RR W ((m + 1) * orderOf c + 1)))ᶜ :=
    Set.ext fun x => ⟨fun hx => hx.2, fun hx => ⟨x.2, hx⟩⟩
  rw [h2]
  exact ((isOpen_zar.2 hR).preimage continuous_subtype_val).isClosed_compl

/-- **The systems of the hyperplane `ℋ_v` form an irreducible component, of dimension `dim 𝒜 - 1`, of the set of the nonreduced systems.**

PRINTED WORDS: "By (1) to (3) the set H_v cap S consists of nonreduced systems, and it is a non-empty open subset of a hyperplane, so it is irreducible of dimension dim A - 1. It is also closed in S. Therefore H_v cap S is an irreducible component of the set of nonreduced systems."

HAND PROOF. All but the dimension is `GapComponent.component`: `ℋ_v` is the kernel of a linear form `L`, not `0`, on `𝒜`. Let `d = dim 𝒜`. Upper bound: `L = 0` on `ℋ_v ∩ S`, so, as in `nonreduced_dim`, a chain of irreducible closed subsets of `ℋ_v ∩ S` has at most the length `d - 1`. Lower bound: let `a` be a point of `ℋ_v ∩ S` and `0 = F_0 < ... < F_(d-1) = ker L` a flag of subspaces. The sets `S ∩ (a + F_i)` are closed in `ℋ_v ∩ S`. They are irreducible: two polynomial functions that are not `0` at two points of such a set are both not `0` at one point of the line through them that is in `S`. They are different: for `u` in `F_j` and not in `F_i` the line `a + t u` meets `S` at some `t ≠ 0`. So there is a chain of the length `d - 1`.

FIDELITY. `n ≥ 3`; `W` a finite irreducible real reflection group, `c` a Coxeter element, `D = (m+1) h + 1`, `𝒜 = HomW W D`, `a` an end node of the diagram, `v = oc α a` the vector of the dual basis at `a`: it is orthogonal to the simple roots of the other nodes. The linear form `Υ` has the property that defines `ℋ_v`: `T(v) = l v` and `dT(v) u = (l + Υ(T)) u` for `u` orthogonal to `v`; and `ℋ_v` is the set `Υ = 0`. Dimension is `zdim`, the greatest length of a chain of irreducible closed subsets in the Zariski topology; that `dim 𝒜` in this sense is the dimension of the vector space is a clause. Differences from the print: (1) "dimension dim A - 1" is written as "the dimension plus one is dim A", where `dim A` is a natural number by the clause before it; (2) "open subset of a hyperplane" is given by the clauses that `Υ` is not `0` on `𝒜` and that the set of the systems is open; (3) "irreducible component" is Mathlib's `irreducibleComponents` of the subspace `NonRed`; (4) the print takes the unit vector `v_0` on the line of `v`; for `v = r v_0` with a real `r ≠ 0` the form of `v` is `r^(D-1)` times the form of `v_0`, so the hyperplane is the same (this remark is by hand). Nothing in the quoted sentences is missing. -/
theorem component_dim (hn : 3 ≤ n) (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) (m : ℕ)
    {α : Basis (Fin n) ℝ (EV n)} {s : Fin n → W} (hs : Sys W α s) {a t : Fin n} (hat : a ≠ t) (hleaf : ∀ j, j ≠ a → j ≠ t → ⟪α a, α j⟫ = 0) :
    ∃ Υ : (Fin n → MvPolynomial (Fin n) ℂ) →ₗ[ℂ] ℂ,
      (∀ T : HomW W ((m + 1) * orderOf c + 1), ∃ l : ℂ, (∀ i, eval (oc α a) (T.1 i) = l * oc α a i) ∧ ∀ u, oc α a ⬝ᵥ u = 0 → ∀ i, de (oc α a) u (T.1 i) = (l + Υ T.1) * u i) ∧
      (∃ T : HomW W ((m + 1) * orderOf c + 1), Υ T.1 ≠ 0) ∧
      IsOpen (zar (Sy W ((m + 1) * orderOf c + 1))) ∧
      {T | T ∈ Sy W ((m + 1) * orderOf c + 1) ∧ Υ T.1 = 0} ⊆ NonRed W ((m + 1) * orderOf c + 1) ∧
      {T | T ∈ Sy W ((m + 1) * orderOf c + 1) ∧ Υ T.1 = 0}.Nonempty ∧
      IsIrreducible (zar {T | T ∈ Sy W ((m + 1) * orderOf c + 1) ∧ Υ T.1 = 0}) ∧
      zdim (Set.univ : Set (HomW W ((m + 1) * orderOf c + 1))) = finrank ℂ (HomW W ((m + 1) * orderOf c + 1)) ∧
      zdim {T | T ∈ Sy W ((m + 1) * orderOf c + 1) ∧ Υ T.1 = 0} + 1 = zdim (Set.univ : Set (HomW W ((m + 1) * orderOf c + 1))) ∧
      IsClosed (Subtype.val ⁻¹' zar {T | T ∈ Sy W ((m + 1) * orderOf c + 1) ∧ Υ T.1 = 0} : Set (zar (Sy W ((m + 1) * orderOf c + 1)))) ∧
      (Subtype.val ⁻¹' zar {T | T ∈ Sy W ((m + 1) * orderOf c + 1) ∧ Υ T.1 = 0} : Set (zar (NonRed W ((m + 1) * orderOf c + 1)))) ∈
        irreducibleComponents (zar (NonRed W ((m + 1) * orderOf c + 1))) := by
  obtain ⟨Υ, h1, h2, h3, -, -, -, h4, h5, h6⟩ := component hn hW hc m hs hat hleaf
  let L : HomW W ((m + 1) * orderOf c + 1) →ₗ[ℂ] ℂ := Υ.comp (HomW W ((m + 1) * orderOf c + 1)).subtype
  have hL : L ≠ 0 := fun h0 => by
    obtain ⟨T, hT⟩ := h2
    exact hT (LinearMap.congr_fun h0 T)
  obtain ⟨T0, hT0, hT0'⟩ := h5.1
  refine ⟨Υ, h1, h2, h3, h4, h5.1, irr_iff.2 h5, univ_dim, hyper_dim hL h3 hT0 hT0', ?_, mem_comp h5 h4 h6⟩
  have h7 : (Subtype.val ⁻¹' zar {T | T ∈ Sy W ((m + 1) * orderOf c + 1) ∧ Υ T.1 = 0} : Set (zar (Sy W ((m + 1) * orderOf c + 1)))) = Subtype.val ⁻¹' zar {T | L T = 0} :=
    Set.ext fun x => ⟨fun hx => hx.2, fun hx => ⟨x.2, hx⟩⟩
  rw [h7]
  exact (closed_eq (poly_lin L)).preimage continuous_subtype_val

end StrongParking.ComponentDimension
