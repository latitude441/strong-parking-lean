/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Bundle.Cover
public import StrongParking.Statements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Place: Theorem 1.6 and Section 6.2 of "The Strong Parking Conjecture for reflection groups". Section 1.5 says: "Its monodromy is a homomorphism rho_s : Pi_Z -> W on the fundamental group Pi_Z of C \ Z, with the base point far out. Let delta_infinity be the class of a large positive circle, and let delta_z be a small positive circle around z in Z, joined to the base point".
Section 6.2 defines Pi_Z as the group of the deck transformations of a universal covering, with a fixed component far out in place of a base point, and says: "Equivalently, a point of Y_Z is a point of C \ Z together with the homotopy class of a path to it from a fixed base point". This file proves that the two groups are the same, with the same elements delta_infinity and delta_z, and it states Theorem 1.6 with the fundamental group.

=== HAND PROOF
Z is a finite set of complex numbers, p : Y -> C \ Z a universal covering, and j gives the fixed component far out: j(w) lies over e^w for e^(Re w) > |z| for all z in Z. Let b = e^(w0) be a base point far out and y = j(w0), a point over b.

iso. For a deck transformation delta choose a path gamma from y to delta y. Its image p o gamma is a loop at b. As Y is simply connected, the class of the loop does not depend on gamma; call it iota(delta). If gamma' goes from y to delta' y, then gamma followed by delta gamma' goes from y to delta delta' y, and its image is p o gamma followed by p o gamma'. So iota is a homomorphism for the product of loops in this order. If iota(delta) = iota(delta'), then the lifts from y of the two loops have the same end point, so delta y = delta' y and delta = delta'. A loop at b lifts to a path from y to some y' over b, and y' = delta y for some delta, because the deck group is transitive on the fibres. So iota is bijective.

The large circle. The path t -> j(w0 + 2 pi i t) goes from y to delta_infinity y, and its image is the circle t -> e^(w0 + 2 pi i t). There is only one delta_infinity, and iota is injective, so delta_infinity is the only element with this class.

The small circles. Let delta belong to z: a lift l of a small positive circle around z has l(2 pi) = delta l(0). Choose a path beta from y to l(0). The path beta, l, delta beta^(-1) goes from y to delta y. Its image goes along alpha = p o beta to the small circle, turns once and comes back along alpha. Conversely let alpha be any path from b to the small circle. Lift it from y, and lift the circle from its end point: this gives a delta that belongs to z with the given class, and as iota is injective, it is the only element with this class.

reconstruction_fundamental. A homomorphism on the fundamental group composed with iota is a homomorphism on the deck group, and this is a bijection between the two sets of homomorphisms. It carries the monodromy of x_s to the monodromy of x_s, and it keeps the values at delta_infinity and at the delta_z. So the theorem is proposition_triv, the form of Theorem 1.6 with the deck group.

=== STATEMENTS
* Pi1 Z b : the fundamental group of C \ Z with the base point b. The product of two classes is the class of the first loop followed by the second. Mathlib has the other order, so this is the opposite of its group.
* large, small, around : the circle t -> e^(w0 + 2 pi i t); the circle t -> z + r e^(2 pi i t), where the closed disc of radius r > 0 around z has no point of Z other than z; the loop along alpha, once around the small circle, and back along alpha.
* deck_fundamental : there is exactly one isomorphism iota from the deck group to Pi1 Z b that maps delta to the class of p o gamma for every path gamma from j(w0) to delta j(w0), sends delta_infinity and no other element to the class of the large circle, and for which delta belongs to z if and only if iota(delta) is the class of a loop `around` for some r and some alpha.
* reconstruction_fundamental : Theorem 1.6. W is a group with (D), f are basic invariants, c v = e^(-2 pi i/h) v and pi(v) = e_n; Z is finite, b is a base point far out, and for each z a loop delta_z around z is chosen. For each s with all roots in Z there is exactly one homomorphism rho_s from Pi1 Z b to W that is the monodromy of the lift x_s of the line s + C e_n, and s -> rho_s is a bijection from the set of these s onto the set of the homomorphisms rho with rho(delta_infinity) = c^(-1) and the sum of the ranks of 1 - rho(delta_z) equal to n.
* objects_exist : a universal covering with a fixed component over b exists, and for each z there are a small circle and a path from b to it.

Differences from the print. (1) The base point is any point b with |b| > |z| for all z in Z; the paper takes it on the positive real axis (w0 real). (2) Z may be empty. (3) The loop delta_z is chosen for every complex number z; only those for z in Z occur in the sum.

No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`. Reader verdict: MATCH for deck_fundamental, reconstruction_fundamental, objects_exist (`READERS.md`, Section 6).
-/

set_option autoImplicit false

namespace StrongParking.DeckGroup

open Topology Filter unitInterval
open ComplexParking ComplexParking.Printed

/-! ## The fundamental group of `ℂ \ Z` -/
section group
variable {Z : Finset ℂ}

/-- The fundamental group of `ℂ \ Z` with the base point `b`. The product `a * a'` is the class of a loop of `a` followed by a loop of `a'`; Mathlib's group `FundamentalGroup` has the other order, so this is its opposite group. -/
abbrev Pi1 (Z : Finset ℂ) (b : Bs Z) : Type := (FundamentalGroup (Bs Z) b)ᵐᵒᵖ

/-- the class of a loop -/
noncomputable def cls {b : Bs Z} (γ : Path b b) : Pi1 Z b := MulOpposite.op (.of (.mk γ))

theorem cls_trans {b : Bs Z} (γ γ' : Path b b) : cls (γ.trans γ') = cls γ * cls γ' := rfl

theorem cls_eq {b : Bs Z} {γ γ' : Path b b} : cls γ = cls γ' ↔ γ.Homotopic γ' := by
  constructor
  · intro h
    have h1 := congrArg (fun g : Pi1 Z b => g.unop.asHom) h
    exact Path.Homotopic.Quotient.eq.mp h1
  · intro h
    exact congrArg (fun q => (MulOpposite.op (.of q) : Pi1 Z b)) (Path.Homotopic.Quotient.eq.mpr h)

theorem cls_surj {b : Bs Z} (g : Pi1 Z b) : ∃ γ : Path b b, cls γ = g := by
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.unop.asHom
  exact ⟨γ, by rw [cls, hγ]; rfl⟩

/-- the base point `e^w` far out: `|e^w| > |z|` for all `z ∈ Z` -/
noncomputable def far (w : ℂ) (hw : w ∈ Out (RZ Z)) : Bs Z := ⟨Complex.exp w, out_nmem hw⟩

theorem shift_mem {w : ℂ} (hw : w ∈ Out (RZ Z)) (t : ℝ) : w + 2 * Real.pi * t * Complex.I ∈ Out (RZ Z) := by
  change RZ Z < Real.exp (w + 2 * Real.pi * t * Complex.I).re
  have : (w + 2 * Real.pi * t * Complex.I).re = w.re := by simp
  rw [this]; exact hw

/-- the large positive circle through the base point: `t ↦ e^(w + 2 π i t)`, `0 ≤ t ≤ 1` -/
noncomputable def large (w : ℂ) (hw : w ∈ Out (RZ Z)) : Path (far w hw) (far w hw) where
  toFun t := ⟨Complex.exp (w + 2 * Real.pi * (t : ℝ) * Complex.I), out_nmem (shift_mem hw t)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  source' := Subtype.ext (by simp [far])
  target' := Subtype.ext (by simp [far, Complex.exp_add, Complex.exp_two_pi_mul_I])

/-- the closed disc around `z` with the radius `r > 0` contains no point of `Z` other than `z` -/
def Small (Z : Finset ℂ) (z : ℂ) (r : ℝ) : Prop := 0 < r ∧ ∀ z' ∈ Z, z' ≠ z → r < ‖z' - z‖

theorem Small.nmem {z : ℂ} {r : ℝ} (hr : Small Z z r) (φ : ℝ) : z + r * Complex.exp (φ * Complex.I) ∉ Z :=
  disc_nmem hr.1 hr.2 (Complex.exp_ne_zero _) (by rw [Complex.norm_exp_ofReal_mul_I])

/-- the point `z + r` -/
noncomputable def near {z : ℂ} {r : ℝ} (hr : Small Z z r) : Bs Z := ⟨z + r, by simpa using hr.nmem 0⟩

/-- the small positive circle `t ↦ z + r e^(2 π i t)`, `0 ≤ t ≤ 1` -/
noncomputable def small {z : ℂ} {r : ℝ} (hr : Small Z z r) : Path (near hr) (near hr) where
  toFun t := ⟨z + r * Complex.exp ((2 * Real.pi * (t : ℝ) : ℝ) * Complex.I), hr.nmem _⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  source' := Subtype.ext (by simp [near])
  target' := Subtype.ext (by simp [near, Complex.exp_two_pi_mul_I])

/-- go along `α` to the small circle around `z`, turn once, and come back along `α` -/
noncomputable def around {b : Bs Z} {z : ℂ} {r : ℝ} (hr : Small Z z r) (α : Path b (near hr)) : Path b b := α.trans ((small hr).trans α.symm)

end group

/-! ## The deck group -/
section deck
variable {Z : Finset ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Bs Z}

/-- the image of a path from `y` to `δ y` is a loop -/
noncomputable def down (H : IsUCov Z p) {y : Y} {δ : deck p} (γ : Path y (δ • y)) : Path (p y) (p y) := (γ.map H.cov.continuous).cast rfl (deck.proj_smul δ y).symm

theorem down_congr (H : IsUCov Z p) {y : Y} {δ : deck p} (γ γ' : Path y (δ • y)) : cls (down H γ) = cls (down H γ') := by
  have := H.sc
  refine cls_eq.mpr ?_
  obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic γ γ'
  exact ⟨F.map ⟨p, H.cov.continuous⟩⟩

theorem down_inj (H : IsUCov Z p) {y : Y} {δ δ' : deck p} {γ : Path y (δ • y)} {γ' : Path y (δ' • y)} (h : cls (down H γ) = cls (down H γ')) : δ = δ' := by
  refine H.free (y := y) ?_
  have h1 := H.cov.liftPath_apply_one_eq_of_homotopicRel (cls_eq.mp h) y (down H γ).source (down H γ').source
  have h2 : ∀ {ε : deck p} (β : Path y (ε • y)), H.cov.liftPath (down H β).toContinuousMap y (down H β).source 1 = ε • y := fun {ε} β => by
    have h3 := (H.cov.eq_liftPath_iff' (Γ := β.toContinuousMap) (down H β).source).mpr ⟨rfl, β.source⟩
    exact (congrArg (fun g : C(I, Y) => g 1) h3).symm.trans β.target
  exact (h2 γ).symm.trans (h1.trans (h2 γ'))

theorem path_ex (H : IsUCov Z p) (y y' : Y) : Nonempty (Path y y') := by
  have := H.sc
  exact PathConnectedSpace.joined y y'

theorem down_surj (H : IsUCov Z p) (y : Y) (γ : Path (p y) (p y)) : ∃ (δ : deck p) (β : Path y (δ • y)), down H β = γ := by
  have h1 : p (H.cov.liftPath γ y γ.source 1) = p y := (congrFun (H.cov.liftPath_lifts γ y γ.source) 1).trans γ.target
  obtain ⟨δ, hδ⟩ := H.trans h1.symm
  refine ⟨δ, ⟨H.cov.liftPath γ y γ.source, H.cov.liftPath_zero γ y γ.source, hδ.symm⟩, ?_⟩
  ext1; funext t
  exact congrFun (H.cov.liftPath_lifts γ y γ.source) t

/-- the map `δ ↦ [p ∘ γ]`, where `γ` is a path from `y` to `δ y` -/
noncomputable def toPi (H : IsUCov Z p) (y : Y) (δ : deck p) : Pi1 Z (p y) := cls (down H (path_ex H y (δ • y)).some)

theorem toPi_eq (H : IsUCov Z p) {y : Y} {δ : deck p} (γ : Path y (δ • y)) : toPi H y δ = cls (down H γ) := down_congr H _ _

theorem toPi_mul (H : IsUCov Z p) (y : Y) (δ δ' : deck p) : toPi H y (δ * δ') = toPi H y δ * toPi H y δ' := by
  let γ := (path_ex H y (δ • y)).some
  let γ' := (path_ex H y (δ' • y)).some
  let β : Path y ((δ * δ') • y) := (γ.trans (γ'.map (smul_cont δ))).cast rfl (mul_smul δ δ' y)
  rw [toPi_eq H β, toPi_eq H γ, toPi_eq H γ', ← cls_trans]
  congr 1
  ext1; funext t
  change p ((γ.trans (γ'.map (smul_cont δ))) t) = ((down H γ).trans (down H γ')) t
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs with h
  · rfl
  · exact deck.proj_smul δ _

/-- **The deck group is the fundamental group.** -/
noncomputable def iso (H : IsUCov Z p) (y : Y) : deck p ≃* Pi1 Z (p y) :=
  MulEquiv.ofBijective (MonoidHom.mk' (toPi H y) (toPi_mul H y)) ⟨fun _ _ h => down_inj H h, fun g => by
    obtain ⟨γ, rfl⟩ := cls_surj g
    obtain ⟨δ, β, rfl⟩ := down_surj H y γ
    exact ⟨δ, toPi_eq H β⟩⟩

theorem iso_eq (H : IsUCov Z p) {y : Y} {δ : deck p} (γ : Path y (δ • y)) : iso H y δ = cls (down H γ) := toPi_eq H γ

/-- a loop around `z` in the covering: its class -/
theorem iso_loop (H : IsUCov Z p) {y : Y} {δ : deck p} {z : ℂ} {r : ℝ} (hr : Small Z z r) {l : ℝ → Y} (hl : Continuous l)
    (hp : ∀ φ : ℝ, (p (l φ) : ℂ) = z + r * Complex.exp (φ * Complex.I)) (h1 : l (2 * Real.pi) = δ • l 0) (β : Path y (l 0)) (h0 : p (l 0) = near hr) :
    iso H y δ = cls (around hr ((β.map H.cov.continuous).cast rfl h0.symm)) := by
  let c : Path (l 0) (δ • l 0) :=
    { toFun := fun t => l (2 * Real.pi * (t : ℝ))
      continuous_toFun := hl.comp (by fun_prop)
      source' := by simp
      target' := by simpa using h1 }
  let γ : Path y (δ • y) := β.trans (c.trans (β.symm.map (smul_cont δ)))
  rw [iso_eq H γ]
  congr 1
  ext1; funext t
  change p ((β.trans (c.trans (β.symm.map (smul_cont δ)))) t) = _
  rw [around, Path.trans_apply, Path.trans_apply]
  split_ifs with h2
  · rfl
  · rw [Path.trans_apply, Path.trans_apply]
    split_ifs with h3
    · exact Subtype.ext (hp _)
    · exact deck.proj_smul δ _

/-- every path to the small circle comes from the covering -/
theorem loop_lift (H : IsUCov Z p) (y : Y) {z : ℂ} {r : ℝ} (hr : Small Z z r) (α : Path (p y) (near hr)) :
    ∃ (δ : deck p), IsLoop p z δ ∧ iso H y δ = cls (around hr α) := by
  let β := H.cov.liftPath α y α.source
  have hβ : p (β 1) = near hr := (congrFun (H.cov.liftPath_lifts α y α.source) 1).trans α.target
  let q : C(ℝ, Bs Z) := ⟨fun φ => ⟨z + r * Complex.exp (φ * Complex.I), hr.nmem φ⟩, Continuous.subtype_mk (by fun_prop) _⟩
  have hq0 : q 0 = p (β 1) := by rw [hβ]; exact Subtype.ext (by simp [q, near])
  obtain ⟨l, ⟨l0, l1⟩, -⟩ := H.cov.existsUnique_continuousMap_lifts q 0 (β 1) hq0.symm
  have hl : ∀ φ : ℝ, p (l φ) = q φ := fun φ => congrFun l1 φ
  have hq2 : p (l 0) = p (l (2 * Real.pi)) := by
    rw [hl, hl]; exact Subtype.ext (by simp [q, Complex.exp_two_pi_mul_I])
  obtain ⟨δ, hδ⟩ := H.trans hq2
  refine ⟨δ, ⟨r, hr.1, hr.2, l, l.continuous, fun φ => congrArg Subtype.val (hl φ), hδ.symm⟩, ?_⟩
  let β' : Path y (l 0) := ⟨β, H.cov.liftPath_zero α y α.source, l0.symm⟩
  rw [iso_loop H hr l.continuous (fun φ => congrArg Subtype.val (hl φ)) hδ.symm β' (by rw [l0, hβ])]
  congr 2
  ext1; funext t
  exact congrFun (H.cov.liftPath_lifts α y α.source) t

/-- the isomorphism for a base point that is given as `b = p y` -/
theorem iso_ex (H : IsUCov Z p) (y : Y) {b : Bs Z} (hb : p y = b) :
    ∃ ι : deck p ≃* Pi1 Z b,
      (∀ (δ : deck p) (γ : Path y (δ • y)), ι δ = cls ((γ.map H.cov.continuous).cast hb.symm ((deck.proj_smul δ _).trans hb).symm)) ∧
      (∀ (z : ℂ) (δ : deck p), IsLoop p z δ → ∃ (r : ℝ) (hr : Small Z z r) (α : Path b (near hr)), ι δ = cls (around hr α)) ∧
      ∀ (z : ℂ) (r : ℝ) (hr : Small Z z r) (α : Path b (near hr)), ∃ δ : deck p, IsLoop p z δ ∧ ι δ = cls (around hr α) := by
  subst hb
  refine ⟨iso H y, fun δ γ => iso_eq H γ, ?_, fun z r hr α => loop_lift H y hr α⟩
  rintro z δ ⟨r, h0, h1, l, hl, hp, h2⟩
  have hr : Small Z z r := ⟨h0, h1⟩
  obtain ⟨β⟩ := path_ex H y (l 0)
  have h3 : p (l 0) = near hr := Subtype.ext ((hp 0).trans (by simp [near]))
  exact ⟨r, hr, _, iso_loop H hr hl hp h2 β h3⟩

/-- **The deck group with a fixed component far out is the fundamental group with a base point far out.** Let `p : Y → ℂ \ Z` be a universal covering, let `j` give the fixed component far out, and let `b = e^(w0)` be a base point far out.
There is exactly one isomorphism `ι` of the deck group with `π_1(ℂ \ Z, b)` that maps `δ` to the class of `p ∘ γ`, for every path `γ` from `j(w0)`, the point of the fixed component over `b`, to `δ j(w0)`.
It maps `δ_∞` to the class of the large positive circle through `b`; and the elements that belong to `z` are those whose classes are the loops that go to a small circle around `z`, turn once in the positive direction, and come back the same way. -/
theorem deck_fundamental (H : IsUCov Z p) {j : ℂ → Y} (hj : IsEnd p j) (w0 : ℂ) (hw : w0 ∈ Out (RZ Z)) (hb : p (j w0) = far w0 hw) :
    ∃! ι : deck p ≃* Pi1 Z (far w0 hw),
      (∀ (δ : deck p) (γ : Path (j w0) (δ • j w0)), ι δ = cls ((γ.map H.cov.continuous).cast hb.symm ((deck.proj_smul δ _).trans hb).symm)) ∧
      (∀ δ : deck p, IsDinf p j δ ↔ ι δ = cls (large w0 hw)) ∧
      ∀ (z : ℂ) (δ : deck p), IsLoop p z δ ↔ ∃ (r : ℝ) (hr : Small Z z r) (α : Path (far w0 hw) (near hr)), ι δ = cls (around hr α) := by
  obtain ⟨ι, h1, h2, h3⟩ := iso_ex H (j w0) hb
  -- the path of one turn in the fixed component
  have hlarge : ∀ δ : deck p, IsDinf p j δ → ι δ = cls (large w0 hw) := fun δ hδ => by
    let γ : Path (j w0) (δ • j w0) :=
      { toFun := fun t => j (w0 + 2 * Real.pi * (t : ℝ) * Complex.I)
        continuous_toFun := hj.1.comp_continuous (by fun_prop) fun t => shift_mem hw t
        source' := by simp
        target' := by rw [hδ w0 hw]; simp }
    rw [h1 δ γ]
    congr 1
    ext1; funext t
    exact Subtype.ext (hj.2 _ (shift_mem hw t))
  refine ⟨ι, ⟨h1, fun δ => ⟨hlarge δ, fun h => ?_⟩, fun z δ => ⟨h2 z δ, ?_⟩⟩, fun ι' h' => MulEquiv.ext fun δ => ?_⟩
  · obtain ⟨δ', hδ', -⟩ := dinf_exists H hj
    rwa [ι.injective (h.trans (hlarge δ' hδ').symm)]
  · rintro ⟨r, hr, α, h⟩
    obtain ⟨δ', hδ', h4⟩ := h3 z r hr α
    rwa [ι.injective (h.trans h4.symm)]
  · obtain ⟨γ⟩ := path_ex H (j w0) (δ • j w0)
    rw [h1 δ γ, h'.1 δ γ]

/-! ## Theorem 1.6 with the fundamental group -/
section reconstruction
open MvPolynomial Module Matrix
open NCL.CRG
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}

/-- `ρ` is the monodromy `ρ_s` on the fundamental group: with the lift `x_s` of the line `s + ℂ e_n` that behaves like `t^(1/h) v` far out, let `γ` be a path in the covering from the point `j(w0)` over the base point to `δ j(w0)`.
Then `ρ` of the class of the loop `p ∘ γ` is the element of `W` with `x_s(δ y) = ρ x_s(y)` for all `y` -/
def IsMon (H : IsUCov Z p) (f : Fin n → MvPolynomial (Fin n) ℂ) (last : Fin n) (h : ℕ) (v : Fin n → ℂ) (j : ℂ → Y) (w0 : ℂ) {b : Bs Z} (hb : p (j w0) = b) (s : Fin n → ℂ) (ρ : Pi1 Z b →* W) : Prop :=
  ∃ x, IsXs f last h v p j s x ∧ ∀ (δ : deck p) (γ : Path (j w0) (δ • j w0)) (y : Y),
    x (δ • y) = mat (ρ (cls ((γ.map H.cov.continuous).cast hb.symm ((deck.proj_smul δ _).trans hb).symm))) *ᵥ x y

/-- **Theorem 1.6 with the fundamental group.** Let `Z` be finite, `b = e^(w0)` a base point far out, `δ_∞` the class of the large positive circle through `b`, and for `z ∈ Z` let `δ_z` be the class of a loop that goes from `b` along `α_z` to a small circle around `z`,
turns once in the positive direction and comes back along `α_z`. For each `s` with all roots in `Z` there is exactly one monodromy `ρ_s : π_1(ℂ \ Z, b) → W`, and `s ↦ ρ_s` is a bijection from the set of these `s` onto the set of the homomorphisms `ρ` with `ρ(δ_∞) = c⁻¹` and `∑_z rk(1 - ρ(δ_z)) = n`. -/
theorem reconstruction_fundamental (S : Setting W f d θ ds last h) {c : W} {v : Fin n → ℂ} (hcv : mat c *ᵥ v = (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ • v) (hv : Pm f v = en last)
    (H : IsUCov Z p) {j : ℂ → Y} (hj : IsEnd p j) (w0 : ℂ) (hw : w0 ∈ Out (RZ Z)) (hb : p (j w0) = far w0 hw)
    {r : ℂ → ℝ} (hr : ∀ z, Small Z z (r z)) (α : ∀ z, Path (far w0 hw) (near (hr z))) :
    (∀ s, RtsIn W f last Z s → ∃! ρ : Pi1 Z (far w0 hw) →* W, IsMon H f last h v j w0 hb s ρ) ∧
    ∀ R : (Fin n → ℂ) → (Pi1 Z (far w0 hw) →* W), (∀ s, RtsIn W f last Z s → IsMon H f last h v j w0 hb s (R s)) →
      Set.BijOn R {s | RtsIn W f last Z s} {ρ | ρ (cls (large w0 hw)) = c⁻¹ ∧ ∑ z ∈ Z, (1 - mat (ρ (cls (around (hr z) (α z))))).rank = n} := by
  obtain ⟨⟨M0, M1⟩, hM, -⟩ := pencil_exists S
  obtain ⟨ι, ⟨h1, h2, h3⟩, -⟩ := deck_fundamental H hj w0 hw hb
  -- the homomorphisms of the two groups correspond
  let e : (Pi1 Z (far w0 hw) →* W) ≃ (deck p →* W) := ⟨fun ρ => ρ.comp ι.toMonoidHom, fun ρ => ρ.comp ι.symm.toMonoidHom,
    fun ρ => MonoidHom.ext fun g => congrArg ρ (ι.apply_symm_apply g), fun ρ => MonoidHom.ext fun g => congrArg ρ (ι.symm_apply_apply g)⟩
  have he : ∀ ρ δ, e ρ δ = ρ (ι δ) := fun _ _ => rfl
  have hmon : ∀ s ρ, IsMon H f last h v j w0 hb s ρ ↔ IsRho f last h v p j s (e ρ) := fun s ρ => by
    constructor
    · rintro ⟨x, hx, h4⟩
      refine ⟨x, hx, fun δ y => ?_⟩
      obtain ⟨γ⟩ := path_ex H (j w0) (δ • j w0)
      rw [he, h1 δ γ]; exact h4 δ γ y
    · rintro ⟨x, hx, h4⟩
      refine ⟨x, hx, fun δ γ y => ?_⟩
      rw [← h1 δ γ]; exact h4 δ y
  let δi : deck p := ι.symm (cls (large w0 hw))
  let dz : ℂ → deck p := fun z => ι.symm (cls (around (hr z) (α z)))
  have hδi : IsDinf p j δi := (h2 δi).2 (ι.apply_symm_apply _)
  have hdz : ∀ z ∈ Z, IsLoop p z (dz z) := fun z _ => (h3 z _).2 ⟨r z, hr z, α z, ι.apply_symm_apply _⟩
  obtain ⟨k1, k2⟩ := StrongParking.proposition_triv S hM hcv hv H hj hδi hdz
  refine ⟨fun s hs => ?_, fun R hR => ?_⟩
  · obtain ⟨ρ, hρ, hu⟩ := k1 s hs
    refine ⟨e.symm ρ, (hmon s _).2 (by rwa [e.apply_symm_apply]), fun ρ' h' => ?_⟩
    rw [← hu (e ρ') ((hmon s ρ').1 h'), e.symm_apply_apply]
  · have k3 := k2 (fun s => e (R s)) fun s hs => (hmon s _).1 (hR s hs)
    have k4 : ∀ ρ : Pi1 Z (far w0 hw) →* W, e ρ ∈ {ρ : deck p →* W | ρ δi = c⁻¹ ∧ ∑ z ∈ Z, (1 - mat (ρ (dz z))).rank = n} ↔
        ρ ∈ {ρ : Pi1 Z (far w0 hw) →* W | ρ (cls (large w0 hw)) = c⁻¹ ∧ ∑ z ∈ Z, (1 - mat (ρ (cls (around (hr z) (α z))))).rank = n} := fun ρ => by
      simp only [Set.mem_setOf_eq, he, δi, dz, MulEquiv.apply_symm_apply]
    refine ⟨fun s hs => (k4 _).1 (k3.1 hs), fun s hs s' hs' h4 => k3.2.1 hs hs' (congrArg e h4), fun ρ hρ => ?_⟩
    obtain ⟨s, hs, h4⟩ := k3.2.2 ((k4 ρ).2 hρ)
    exact ⟨s, hs, e.injective h4⟩

/-- the objects of `reconstruction_fundamental` exist: a universal covering, a fixed component over the given base point, and a loop around each `z` -/
theorem objects_exist (Z : Finset ℂ) (w0 : ℂ) (hw : w0 ∈ Out (RZ Z)) :
    (∃ (Y : Type) (_ : TopologicalSpace Y) (p : Y → Bs Z) (j : ℂ → Y), IsUCov Z p ∧ IsEnd p j ∧ p (j w0) = far w0 hw) ∧
    ∀ z, ∃ (r : ℝ) (hr : Small Z z r), Nonempty (Path (far w0 hw) (near hr)) := by
  constructor
  · obtain ⟨Y, tY, p, H⟩ := ucov_exists Z
    obtain ⟨j, hj⟩ := end_exists H
    exact ⟨Y, tY, p, j, H, hj, Subtype.ext (hj.2 w0 hw)⟩
  · intro z
    obtain ⟨r, h0, h1⟩ : ∃ r : ℝ, 0 < r ∧ ∀ z' ∈ Z, z' ≠ z → r < ‖z' - z‖ := by
      obtain ⟨Y, tY, p, H⟩ := ucov_exists Z
      obtain ⟨δ, r, h0, h1, -⟩ := loop_exists H z
      exact ⟨r, h0, h1⟩
    have := bs_pc Z
    exact ⟨r, ⟨h0, h1⟩, PathConnectedSpace.joined _ _⟩

end reconstruction

end deck

end StrongParking.DeckGroup
