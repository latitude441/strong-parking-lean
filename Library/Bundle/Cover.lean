/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.ParkingSpace.Lifts
public import Library.ThirdParty.UniversalCover.Covering
public import Library.ThirdParty.SemilocallySimplyConnected.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. Z is a finite set of complex numbers and Bs Z = C \ Z with the subspace topology. IsUCov Z p says that p : Y -> C \ Z is a covering map and that Y is simply connected (Y is a topological space in the lowest universe). deck p is the group of the homeomorphisms delta of Y with p o delta = p; it acts on Y by delta . y = delta(y). For a function q : A -> C and a set Omega in A, Lft p Omega q g says that g : A -> Y is continuous on Omega and p(g(u)) = q(u) for all u in Omega. For a real number R0, Out R0 = { w in C : R0 < e^(Re w) }; it is convex and open, it is not empty, and it is all of C for R0 <= 0. With w = log R + i phi it is the set of pairs (R, phi), R > R0. RZ Z is the maximum of the |z|, z in Z (0 if Z is empty). IsEnd p j says that j lifts e^w on Out(R_Z). IsDinf p j delta says delta . j(w) = j(w + 2 pi i) for all w in Out(R_Z). IsLoop p z delta says that there are r > 0 with r < |z' - z| for all z' in Z different from z, and a continuous l : R -> Y with p(l(phi)) = z + r e^(i phi) for all phi and l(2 pi) = delta . l(0).

1. The base (bs_open, bs_pc, bs_slsc). Z is finite, so it is closed, and C \ Z is open; hence it is locally path connected. The complement of a countable set in a real vector space of dimension larger than 1 is path connected, so C \ Z is path connected. Each x in C \ Z has a disc around x inside C \ Z; the disc is convex, so contractible, so simply connected. So C \ Z is semilocally simply connected.

2. Existence (ucov_exists). A path connected, locally path connected and semilocally simply connected space has a simply connected covering, the space of the homotopy classes of paths from a base point. By 1 this applies to C \ Z.

3. First properties. Y is locally homeomorphic to C \ Z, so it is locally path connected (IsUCov.lpc). p is surjective because the base is path connected and paths lift (IsUCov.surj).
Transitivity (IsUCov.trans): let p(y) = p(y'). Y is simply connected and locally path connected, so p itself lifts through p to a continuous F : Y -> Y with F(y) = y', and to G with G(y') = y. G o F and the identity are lifts of p that agree at y, and Y is connected, so G o F = id; in the same way F o G = id. So F is a deck transformation with F(y) = y'.
Freeness (IsUCov.free): two deck transformations that agree at one point y are lifts of p that agree at y, so they are equal, since Y is connected.
smul_cont: a deck transformation is a homeomorphism, so it is continuous.

4. Lifts. If g lifts q on Omega, then delta . g lifts q on Omega, because p o delta = p (Lft.smul); g also lifts q on each smaller set (Lft.mono). Two lifts of q on a preconnected Omega that agree at one point of Omega agree on Omega, by the uniqueness of lifts for coverings (Lft.eq). If Omega is also not empty, take u0 in Omega. By transitivity there is a delta with delta . g(u0) = g'(u0), and Lft.eq gives g' = delta . g on Omega (Lft.deck).
Existence (Lft.exists): let Omega be convex and open in a real normed space, q continuous on Omega with values outside Z, u0 in Omega and p(y0) = q(u0). Omega is contractible and locally path connected, so q restricted to Omega has a lift F with F(u0) = y0. Extend F by the constant y0 outside Omega. Without a prescribed value, choose any u0 in Omega and, by surjectivity, a y0 over q(u0) (Lft.exists').

5. The end at infinity. |z| <= R_Z for z in Z by the definition of the maximum (le_RZ). For w in Out(R_Z) we have |e^w| = e^(Re w) > R_Z, so e^w is not in Z (out_nmem). Out(R_Z) is convex, open and not empty, so e^w has a lift j on it by Lft.exists' (end_exists). Adding 2 pi i does not change the real part, so Out R0 is invariant under w -> w + 2 pi i (out_shift).
dinf_exists: w -> j(w + 2 pi i) is also a lift of e^w on Out(R_Z), since e^(2 pi i) = 1. Lft.deck gives a delta with j(w + 2 pi i) = delta . j(w) on Out(R_Z). A second such delta' agrees with delta at a point j(w), so delta' = delta by freeness.

6. Small circles. Let lam(w) = min(Re w, 0) + i Im w. It is continuous (lam_cont), it is w if Re w <= 0 (lam_eq), and lam(w + 2 pi i) = lam(w) + 2 pi i (lam_shift). Let r > 0 with r < |z' - z| for each z' in Z different from z.
disc_nmem: let t be not 0 and |t| <= 1. If z + r t were in Z, then it would differ from z, so r < |r t| = r |t| <= r, a contradiction. In particular z + r e^(lam w) is never in Z, since |e^(lam w)| = e^(min(Re w, 0)) <= 1 (lam_nmem).
loop_disc: let l lift phi -> z + r e^(i phi), with l(2 pi) = delta . l(0). The function w -> z + r e^(lam w) is continuous on C with values outside Z, and at w = 0 it is z + r = p(l(0)). So it has a lift g on C with g(0) = l(0). The functions phi -> g(i phi) and l are lifts of the same function on the line that agree at 0, so g(i phi) = l(phi). The functions w -> g(w + 2 pi i) and delta . g lift the same function on C, and at w = 0 they are l(2 pi) and delta . l(0), which are equal. So g(w + 2 pi i) = delta . g(w) for all w.
loop_rad: Z without z is finite, so its complement is a neighbourhood of z and contains a disc of some radius r' > 0 around z. Take r = r'/2.
loop_exists: take r from loop_rad. By disc_nmem the circle phi -> z + r e^(i phi) is in C \ Z, so it has a lift g on the line. g(0) and g(2 pi) lie over the same point z + r, so by transitivity there is a delta with delta . g(0) = g(2 pi). This does not use that z is in Z.

=== STATEMENTS
* bs_open : For every finite set Z of complex numbers, the set of the complex numbers t that are not in Z is open in C.
  Reader verdict: FAITHFUL
* ucov_exists : For every finite set Z of complex numbers there are a type Y (in the lowest universe), a topology on Y and a map p : Y -> C \ Z such that Y is simply connected and p is a covering map.
  Reader verdict: FAITHFUL
* IsUCov.lpc : If Y is simply connected and p : Y -> C \ Z is a covering map (Z finite), then Y is locally path connected.
  Reader verdict: FAITHFUL
* IsUCov.surj : If Y is simply connected and p : Y -> C \ Z is a covering map (Z finite), then p is surjective.
  Reader verdict: FAITHFUL
* IsUCov.trans : If Y is simply connected, p : Y -> C \ Z is a covering map (Z finite), and y, y' in Y have p(y) = p(y'), then there is a deck transformation delta of p with delta . y = y'.
  Reader verdict: FAITHFUL
* IsUCov.free : If Y is simply connected, p : Y -> C \ Z is a covering map (Z finite), and delta, delta' are deck transformations of p with delta . y = delta' . y for one point y of Y, then delta = delta'.
  Reader verdict: FAITHFUL
* smul_cont : For every map p : Y -> C \ Z from a topological space Y and every deck transformation delta of p, the map y -> delta . y from Y to Y is continuous.
  Reader verdict: FAITHFUL
* Lft.smul : If g is a lift of q on Omega (g is continuous on Omega and p(g(u)) = q(u) for all u in Omega) and delta is a deck transformation of p, then u -> delta . g(u) is a lift of q on Omega. Here A is any topological space, Omega a subset of A, q : A -> C, g : A -> Y, and p : Y -> C \ Z any map.
  Reader verdict: FAITHFUL
* Lft.mono : If g is a lift of q on Omega and Omega' is a subset of Omega, then g is a lift of q on Omega'.
  Reader verdict: FAITHFUL
* Lft.eq : Let Y be simply connected and p : Y -> C \ Z a covering map. If g and g' are lifts of q on a preconnected set Omega and g(u0) = g'(u0) for one u0 in Omega, then g(u) = g'(u) for all u in Omega.
  Reader verdict: FAITHFUL
* Lft.deck : Let Y be simply connected and p : Y -> C \ Z a covering map. If g and g' are lifts of q on a preconnected set Omega that is not empty, then there is a deck transformation delta with g'(u) = delta . g(u) for all u in Omega.
  Reader verdict: FAITHFUL
* Lft.exists : Let Y be simply connected and p : Y -> C \ Z a covering map. Let E be a real normed space, Omega a convex open subset of E, q : E -> C continuous on Omega with q(u) not in Z for all u in Omega, u0 in Omega, and y0 in Y with p(y0) = q(u0). Then there is a function g : E -> Y that is a lift of q on Omega and has g(u0) = y0.
  Reader verdict: FAITHFUL
* Lft.exists' : Let Y be simply connected and p : Y -> C \ Z a covering map. Let E be a real normed space, Omega a convex open subset of E that is not empty, and q : E -> C continuous on Omega with q(u) not in Z for all u in Omega. Then there is a function g : E -> Y that is a lift of q on Omega.
  Reader verdict: FAITHFUL
* le_RZ : If z is in the finite set Z, then |z| <= R_Z, where R_Z is the maximum of the absolute values of the elements of Z, and 0 if Z is empty.
  Reader verdict: FAITHFUL
* out_nmem : If w is in Out(R_Z), that is, R_Z < e^(Re w), then e^w is not in Z.
  Reader verdict: FAITHFUL
* end_exists : Let Y be simply connected and p : Y -> C \ Z a covering map. Then there is a function j : C -> Y that is a lift of w -> e^w on Out(R_Z) = { w : R_Z < e^(Re w) }: j is continuous on this set and p(j(w)) = e^w there.
  Reader verdict: FAITHFUL
* out_shift : For every real R0, if w is in Out R0 = { w : R0 < e^(Re w) }, then w + 2 pi i is in Out R0.
  Reader verdict: FAITHFUL
* dinf_exists : Let Y be simply connected, p : Y -> C \ Z a covering map, and j a lift of w -> e^w on Out(R_Z). Then there is exactly one deck transformation delta of p with delta . j(w) = j(w + 2 pi i) for all w in Out(R_Z).
  Reader verdict: FAITHFUL
* lam_eq : If Re w <= 0, then lam(w) = w, where lam(w) = min(Re w, 0) + i Im w.
  Reader verdict: FAITHFUL
* disc_nmem : Let Z be finite, z in C, r > 0 real with r < |z' - z| for all z' in Z different from z. If t is a complex number with t not 0 and |t| <= 1, then z + r t is not in Z. (z need not be in Z.)
  Reader verdict: FAITHFUL
* loop_disc : Let Y be simply connected and p : Y -> C \ Z a covering map. Let z in C, r > 0 with r < |z' - z| for all z' in Z different from z, delta a deck transformation, and l : R -> Y continuous with p(l(phi)) = z + r e^(i phi) for all real phi and l(2 pi) = delta . l(0). Then there is g : C -> Y that is a lift of w -> z + r e^(lam(w)) on all of C, lam(w) = min(Re w, 0) + i Im w, with g(w + 2 pi i) = delta . g(w) for all w in C and g(i phi) = l(phi) for all real phi.
  Reader verdict: FAITHFUL
* loop_rad : For every finite set Z of complex numbers and every z in C there is a real r > 0 with r < |z' - z| for all z' in Z different from z.
  Reader verdict: FAITHFUL
* loop_exists : Let Y be simply connected and p : Y -> C \ Z a covering map. For every complex number z (in Z or not) there is a deck transformation delta that belongs to z: there are r > 0 with r < |z' - z| for all z' in Z different from z, and a continuous l : R -> Y with p(l(phi)) = z + r e^(i phi) for all real phi and l(2 pi) = delta . l(0).
  Reader verdict: FAITHFUL
-/

/-! # The universal cover and its paths

-/

set_option linter.unusedSectionVars false

set_option linter.style.haveILetI false

set_option linter.deprecated false

set_option autoImplicit false

open Topology Filter

namespace ComplexParking

namespace Printed

/-- the base `ℂ \ Z` -/
abbrev Bs (Z : Finset ℂ) : Type := {t : ℂ // t ∉ Z}

/-- `p : Y → ℂ \ Z` is a universal covering -/
structure IsUCov (Z : Finset ℂ) {Y : Type} [TopologicalSpace Y] (p : Y → Bs Z) : Prop where
  sc : SimplyConnectedSpace Y
  cov : IsCoveringMap p

theorem bs_open (Z : Finset ℂ) : IsOpen {t : ℂ | t ∉ Z} := by
  have := (Z.finite_toSet).isClosed.isOpen_compl; exact this

instance (Z : Finset ℂ) : LocallyPathConnectedSpace (Bs Z) := (bs_open Z).locallyPathConnectedSpace

theorem bs_pc (Z : Finset ℂ) : PathConnectedSpace (Bs Z) := by
  have h := Z.finite_toSet.countable.isPathConnected_compl_of_one_lt_rank (E := ℂ) (by rw [Complex.rank_real_complex]; norm_num)
  exact isPathConnected_iff_pathConnectedSpace.mp h

theorem bs_slsc (Z : Finset ℂ) : TauCeti.SemilocallySimplyConnectedSpace (Bs Z) := by
  refine TauCeti.SemilocallySimplyConnectedSpace.of_forall_exists_mem_nhds_isSimplyConnected fun x => ?_
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp (bs_open Z) x.1 x.2
  refine ⟨Subtype.val ⁻¹' Metric.ball x.1 r, (Metric.isOpen_ball.preimage continuous_subtype_val).mem_nhds (Metric.mem_ball_self hr), ?_⟩
  haveI : ContractibleSpace (Metric.ball x.1 r) := (convex_ball x.1 r).contractibleSpace ⟨x.1, Metric.mem_ball_self hr⟩
  let e : Metric.ball x.1 r ≃ₜ (Subtype.val ⁻¹' Metric.ball x.1 r : Set (Bs Z)) :=
    { toFun := fun u => ⟨⟨u.1, hb u.2⟩, u.2⟩, invFun := fun u => ⟨u.1.1, u.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  haveI : ContractibleSpace (Subtype.val ⁻¹' Metric.ball x.1 r : Set (Bs Z)) := e.symm.contractibleSpace
  change SimplyConnectedSpace _
  infer_instance

/-- **Existence of the universal covering `𝒴_Z`.** -/
theorem ucov_exists (Z : Finset ℂ) : ∃ (Y : Type) (_ : TopologicalSpace Y) (p : Y → Bs Z), IsUCov Z p := by
  haveI := bs_pc Z
  haveI := bs_slsc Z
  obtain ⟨x0⟩ : Nonempty (Bs Z) := inferInstance
  exact ⟨TauCeti.UniversalCover x0, inferInstance, TauCeti.UniversalCover.proj, TauCeti.UniversalCover.simplyConnectedSpace x0, TauCeti.UniversalCover.isCoveringMap x0⟩

section cov

variable {Z : Finset ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Bs Z}

theorem IsUCov.lpc (H : IsUCov Z p) : LocallyPathConnectedSpace Y := H.cov.isLocalHomeomorph.locallyPathConnectedSpace

theorem IsUCov.surj (H : IsUCov Z p) : Function.Surjective p := by
  haveI := bs_pc Z
  haveI := H.sc
  obtain ⟨e0⟩ : Nonempty Y := inferInstance
  intro x
  obtain ⟨y, hy⟩ := H.cov.comp_subtypeVal_pathComponent_surjective e0 x
  exact ⟨y.1, hy⟩

/-- the deck group acts simply transitively on each fibre -/
theorem IsUCov.trans (H : IsUCov Z p) {y y' : Y} (h : p y = p y') : ∃ δ : deck p, δ • y = y' := by
  haveI := H.sc
  haveI := H.lpc
  have hc : Continuous p := H.cov.continuous
  obtain ⟨F, ⟨F0, F1⟩, -⟩ := H.cov.existsUnique_continuousMap_lifts ⟨p, hc⟩ y y' h.symm
  obtain ⟨G, ⟨G0, G1⟩, -⟩ := H.cov.existsUnique_continuousMap_lifts ⟨p, hc⟩ y' y h
  have e1 : ⇑G ∘ F = id := H.cov.eq_of_comp_eq (G.continuous.comp F.continuous) continuous_id (by rw [← Function.comp_assoc, G1]; exact F1) y (by simp [F0, G0])
  have e2 : ⇑F ∘ G = id := H.cov.eq_of_comp_eq (F.continuous.comp G.continuous) continuous_id (by rw [← Function.comp_assoc, F1]; exact G1) y' (by simp [F0, G0])
  exact ⟨⟨{ toFun := F, invFun := G, left_inv := congrFun e1, right_inv := congrFun e2, continuous_toFun := F.continuous, continuous_invFun := G.continuous }, F1⟩, F0⟩

theorem IsUCov.free (H : IsUCov Z p) {δ δ' : deck p} {y : Y} (h : δ • y = δ' • y) : δ = δ' := by
  haveI := H.sc
  refine Subtype.ext (Homeomorph.ext fun u => ?_)
  exact congrFun (H.cov.eq_of_comp_eq (g₁ := (δ : Y ≃ₜ Y)) (g₂ := (δ' : Y ≃ₜ Y)) (δ : Y ≃ₜ Y).continuous (δ' : Y ≃ₜ Y).continuous (δ.2.trans δ'.2.symm) y h) u

theorem smul_cont (δ : deck p) : Continuous fun y : Y => δ • y := (δ : Y ≃ₜ Y).continuous

/-- `g` is a continuous lift of `q` on `Ω` to the covering -/
def Lft {A : Type} [TopologicalSpace A] (p : Y → Bs Z) (Ω : Set A) (q : A → ℂ) (g : A → Y) : Prop := ContinuousOn g Ω ∧ ∀ u ∈ Ω, (p (g u) : ℂ) = q u

variable {A : Type} [TopologicalSpace A] {Ω : Set A} {q : A → ℂ} {g g' : A → Y}

theorem Lft.smul (h : Lft p Ω q g) (δ : deck p) : Lft p Ω q fun u => δ • g u := ⟨(smul_cont δ).comp_continuousOn h.1, fun u hu => (congrArg Subtype.val (deck.proj_smul δ (g u))).trans (h.2 u hu)⟩

theorem Lft.mono (h : Lft p Ω q g) {Ω' : Set A} (h' : Ω' ⊆ Ω) : Lft p Ω' q g := ⟨h.1.mono h', fun u hu => h.2 u (h' hu)⟩

theorem Lft.eq (H : IsUCov Z p) (h : Lft p Ω q g) (h' : Lft p Ω q g') (hc : IsPreconnected Ω) {u0 : A} (hu0 : u0 ∈ Ω) (h0 : g u0 = g' u0) : ∀ u ∈ Ω, g u = g' u := by
  haveI : PreconnectedSpace Ω := isPreconnected_iff_preconnectedSpace.mp hc
  have := H.cov.eq_of_comp_eq (g₁ := Ω.restrict g) (g₂ := Ω.restrict g') h.1.restrict h'.1.restrict (funext fun u => Subtype.ext ((h.2 u u.2).trans (h'.2 u u.2).symm)) ⟨u0, hu0⟩ h0
  exact fun u hu => congrFun this ⟨u, hu⟩

theorem Lft.deck (H : IsUCov Z p) (h : Lft p Ω q g) (h' : Lft p Ω q g') (hc : IsPreconnected Ω) (hne : Ω.Nonempty) : ∃ δ : deck p, ∀ u ∈ Ω, g' u = δ • g u := by
  obtain ⟨u0, hu0⟩ := hne
  obtain ⟨δ, hδ⟩ := H.trans (Subtype.ext ((h.2 u0 hu0).trans (h'.2 u0 hu0).symm))
  exact ⟨δ, fun u hu => (Lft.eq H (h.smul δ) h' hc hu0 hδ u hu).symm⟩

theorem Lft.exists {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set E} {q : E → ℂ} (H : IsUCov Z p) (hc : Convex ℝ Ω) (ho : IsOpen Ω) (hq : ContinuousOn q Ω) (hZ : ∀ u ∈ Ω, q u ∉ Z)
    {u0 : E} (hu : u0 ∈ Ω) {y0 : Y} (hy : (p y0 : ℂ) = q u0) : ∃ g, Lft p Ω q g ∧ g u0 = y0 := by
  classical
  haveI : ContractibleSpace Ω := hc.contractibleSpace ⟨u0, hu⟩
  haveI : LocallyPathConnectedSpace Ω := ho.locallyPathConnectedSpace
  let q' : C(Ω, Bs Z) := ⟨fun u => ⟨q u, hZ u u.2⟩, hq.restrict.subtype_mk _⟩
  obtain ⟨F, ⟨F0, F1⟩, -⟩ := H.cov.existsUnique_continuousMap_lifts q' ⟨u0, hu⟩ y0 (Subtype.ext hy)
  refine ⟨fun u => if h : u ∈ Ω then F ⟨u, h⟩ else y0, ⟨?_, fun u hu => ?_⟩, by simp [hu, F0]⟩
  · rw [continuousOn_iff_continuous_restrict]
    exact F.continuous.congr fun u => by simp
  · simp only [hu, dite_true]
    exact congrArg Subtype.val (congrFun F1 ⟨u, hu⟩)

theorem Lft.exists' {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set E} {q : E → ℂ} (H : IsUCov Z p) (hc : Convex ℝ Ω) (ho : IsOpen Ω) (hq : ContinuousOn q Ω) (hZ : ∀ u ∈ Ω, q u ∉ Z)
    (hne : Ω.Nonempty) : ∃ g, Lft p Ω q g := by
  obtain ⟨u0, hu0⟩ := hne
  obtain ⟨y0, hy0⟩ := H.surj ⟨q u0, hZ u0 hu0⟩
  obtain ⟨g, hg, -⟩ := Lft.exists H hc ho hq hZ hu0 (y0 := y0) (by rw [hy0])
  exact ⟨g, hg⟩

end cov

/-! ## The marked elements of `Π_Z` -/
/-- `R_Z`, the maximum of the numbers `|z|`, `z ∈ Z` -/
noncomputable def RZ (Z : Finset ℂ) : ℝ := (Z.sup fun z => ‖z‖₊ : NNReal)

theorem le_RZ {Z : Finset ℂ} {z : ℂ} (hz : z ∈ Z) : ‖z‖ ≤ RZ Z := by
  have : ‖z‖₊ ≤ Z.sup fun z => ‖z‖₊ := Finset.le_sup (f := fun z : ℂ => ‖z‖₊) hz
  exact_mod_cast this

theorem out_nmem {Z : Finset ℂ} {w : ℂ} (hw : w ∈ Out (RZ Z)) : Complex.exp w ∉ Z := fun h => by
  have h1 := le_RZ h
  rw [Complex.norm_exp] at h1; exact absurd hw (not_lt.mpr h1)

section marks

variable {Z : Finset ℂ} {Y : Type} [TopologicalSpace Y] (p : Y → Bs Z)

/-- `j` identifies the pairs `(R, φ)`, `R > R_Z`, `w = log R + i φ`, with a component of the part of `𝒴_Z` over `|t| > R_Z`; `ends_comp` of Library.Bundle.Infinity proves that the image is a component and that `j` is injective -/
def IsEnd (j : ℂ → Y) : Prop := Lft p (Out (RZ Z)) Complex.exp j

/-- `δ = δ_∞`: `δ (R, φ) = (R, φ + 2π)` -/
def IsDinf (j : ℂ → Y) (δ : deck p) : Prop := ∀ w ∈ Out (RZ Z), δ • j w = j (w + 2 * Real.pi * Complex.I)

/-- `δ` belongs to `z`: a lift of a small positive circle around `z` goes from a point `y` to `δ y` -/
def IsLoop (z : ℂ) (δ : deck p) : Prop := ∃ r : ℝ, 0 < r ∧ (∀ z' ∈ Z, z' ≠ z → r < ‖z' - z‖) ∧
  ∃ l : ℝ → Y, Continuous l ∧ (∀ φ, (p (l φ) : ℂ) = z + r * Complex.exp (φ * Complex.I)) ∧ l (2 * Real.pi) = δ • l 0

variable {p}

theorem end_exists (H : IsUCov Z p) : ∃ j, IsEnd p j := by
  haveI := out_ne (RZ Z)
  exact Lft.exists' H (out_convex _) (out_open _) Complex.continuous_exp.continuousOn (fun _ hu => out_nmem hu) (out_ev _).exists

theorem out_shift {R0 : ℝ} {w : ℂ} (hw : w ∈ Out R0) : w + 2 * Real.pi * Complex.I ∈ Out R0 := by
  change R0 < Real.exp (w + 2 * Real.pi * Complex.I).re
  have : (w + 2 * Real.pi * Complex.I).re = w.re := by simp
  rw [this]; exact hw

theorem dinf_exists (H : IsUCov Z p) {j : ℂ → Y} (hj : IsEnd p j) : ∃! δ : deck p, IsDinf p j δ := by
  haveI := out_ne (RZ Z)
  have h2 : Lft p (Out (RZ Z)) Complex.exp fun w => j (w + 2 * Real.pi * Complex.I) :=
    ⟨hj.1.comp (by fun_prop) fun w hw => out_shift hw, fun w hw => by rw [hj.2 _ (out_shift hw), Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]⟩
  obtain ⟨δ, hδ⟩ := Lft.deck H hj h2 (out_convex _).isPreconnected (out_ev _).exists
  refine ⟨δ, fun w hw => (hδ w hw).symm, fun δ' h' => ?_⟩
  obtain ⟨w, hw⟩ := (out_ev (RZ Z)).exists
  exact H.free ((h' w hw).trans (hδ w hw))

/-- the continuous function `min(Re w, 0) + i Im w` -/
noncomputable def lam (w : ℂ) : ℂ := (min w.re 0 : ℝ) + w.im * Complex.I

theorem lam_cont : Continuous lam := by unfold lam; fun_prop

theorem lam_eq {w : ℂ} (hw : w.re ≤ 0) : lam w = w := by rw [lam, min_eq_left hw]; exact Complex.re_add_im w

theorem lam_shift (w : ℂ) : lam (w + 2 * Real.pi * Complex.I) = lam w + 2 * Real.pi * Complex.I := by
  simp [lam]; ring

theorem disc_nmem {z : ℂ} {r : ℝ} (hr : 0 < r) (hz : ∀ z' ∈ Z, z' ≠ z → r < ‖z' - z‖) {t : ℂ} (h0 : t ≠ 0) (h1 : ‖t‖ ≤ 1) : z + r * t ∉ Z := fun h => by
  have h2 := hz _ h (by simpa using ⟨hr.ne', h0⟩)
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le] at h2
  nlinarith

theorem lam_nmem {z : ℂ} {r : ℝ} (hr : 0 < r) (hz : ∀ z' ∈ Z, z' ≠ z → r < ‖z' - z‖) (w : ℂ) : z + r * Complex.exp (lam w) ∉ Z := by
  refine disc_nmem hr hz (Complex.exp_ne_zero _) ?_
  rw [Complex.norm_exp]; simp [lam]

/-- a lift of a small circle extends to a lift of the punctured disc, in the coordinate `t = z + r e^w`, `Re w ≤ 0` -/
theorem loop_disc (H : IsUCov Z p) {z : ℂ} {r : ℝ} (hr : 0 < r) (hz : ∀ z' ∈ Z, z' ≠ z → r < ‖z' - z‖) {δ : deck p}
    {l : ℝ → Y} (hl : Continuous l) (h1 : ∀ φ, (p (l φ) : ℂ) = z + r * Complex.exp (φ * Complex.I)) (h2 : l (2 * Real.pi) = δ • l 0) :
    ∃ g : ℂ → Y, Lft p Set.univ (fun w => z + r * Complex.exp (lam w)) g ∧ (∀ w, g (w + 2 * Real.pi * Complex.I) = δ • g w) ∧ ∀ φ : ℝ, g (φ * Complex.I) = l φ := by
  have hc : Continuous fun w : ℂ => z + r * Complex.exp (lam w) := by have := lam_cont; fun_prop
  have e0 : ∀ φ : ℝ, lam (φ * Complex.I) = φ * Complex.I := fun φ => lam_eq (by simp)
  obtain ⟨g, hg, hg0⟩ := Lft.exists H convex_univ isOpen_univ hc.continuousOn (fun w _ => lam_nmem hr hz w) (Set.mem_univ (0 : ℂ)) (y0 := l 0) (by
    have := e0 0; simp only [Complex.ofReal_zero, zero_mul] at this
    rw [h1, this]; simp)
  have h3 : ∀ φ : ℝ, g (φ * Complex.I) = l φ := by
    have a1 : Lft p Set.univ (fun φ : ℝ => z + r * Complex.exp (φ * Complex.I)) fun φ : ℝ => g (φ * Complex.I) :=
      ⟨((continuousOn_univ.mp hg.1).comp (by fun_prop)).continuousOn, fun φ _ => by rw [hg.2 _ (Set.mem_univ _)]; beta_reduce; rw [e0]⟩
    have a2 : Lft p Set.univ (fun φ : ℝ => z + r * Complex.exp (φ * Complex.I)) l := ⟨hl.continuousOn, fun φ _ => h1 φ⟩
    exact fun φ => Lft.eq H a1 a2 isPreconnected_univ (Set.mem_univ 0) (by simp [hg0]) φ (Set.mem_univ _)
  refine ⟨g, hg, fun w => ?_, h3⟩
  have a1 : Lft p Set.univ (fun w => z + r * Complex.exp (lam w)) fun w => g (w + 2 * Real.pi * Complex.I) :=
    ⟨((continuousOn_univ.mp hg.1).comp (by fun_prop)).continuousOn, fun w _ => by rw [hg.2 _ (Set.mem_univ _)]; beta_reduce; rw [lam_shift, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]⟩
  refine Lft.eq H a1 (hg.smul δ) isPreconnected_univ (Set.mem_univ 0) ?_ w (Set.mem_univ _)
  have := h3 (2 * Real.pi)
  push_cast at this
  rw [zero_add, this, h2, hg0]

theorem loop_rad (Z : Finset ℂ) (z : ℂ) : ∃ r : ℝ, 0 < r ∧ ∀ z' ∈ Z, z' ≠ z → r < ‖z' - z‖ := by
  classical
  have hf : ((Z.erase z : Finset ℂ) : Set ℂ).Finite := Finset.finite_toSet _
  have h1 : ((Z.erase z : Finset ℂ) : Set ℂ)ᶜ ∈ 𝓝 z := hf.isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp h1
  refine ⟨r / 2, by linarith, fun z' hz' hne => ?_⟩
  by_contra hc
  have : z' ∈ Metric.ball z r := by rw [Metric.mem_ball, dist_eq_norm]; linarith
  exact hb this (by simp [hz', hne])

/-- each `z` has an element `δ_z`; `loop_conj` of Library.Bundle.Infinity proves that the elements that belong to `z` are one conjugacy class -/
theorem loop_exists (H : IsUCov Z p) (z : ℂ) : ∃ δ : deck p, IsLoop p z δ := by
  obtain ⟨r, hr, hz⟩ := loop_rad Z z
  have hq : Continuous fun φ : ℝ => z + r * Complex.exp (φ * Complex.I) := by fun_prop
  obtain ⟨g, hg⟩ := Lft.exists' H (convex_univ (E := ℝ)) isOpen_univ hq.continuousOn (fun φ _ => disc_nmem hr hz (Complex.exp_ne_zero _) (by rw [Complex.norm_exp_ofReal_mul_I])) Set.univ_nonempty
  obtain ⟨δ, hδ⟩ := H.trans (y := g 0) (y' := g (2 * Real.pi)) (Subtype.ext (by rw [hg.2 _ trivial, hg.2 _ trivial]; simp))
  exact ⟨δ, r, hr, hz, g, continuousOn_univ.mp hg.1, fun φ => hg.2 φ trivial, hδ.symm⟩

end marks

end Printed

end ComplexParking
