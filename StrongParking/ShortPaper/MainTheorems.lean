/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Solution
public import StrongParking.ShortPaper.Definitions
public import StrongParking.ShortPaper.RealGroups
public import StrongParking.ExampleS4
public import StrongParking.Remarks.TextSmallest
public import StrongParking.Remarks.SecondDegree

@[expose] public section

/-!
# The main theorems of the short parking paper, proved

=== HAND PROOF
Theorem 1.1 and Theorem 1.2 are the theorems of the same numbers of `StrongParking/Solution.lean`. There the lengths of a parking function add up to the length of `c`; here they add up to `n`.
The two are the same, since `c` has the length `n` (`theorem_1_1` there), so the two sets of parking functions are equal (`parking_eq`).
The definitions of `Definitions.lean` are those of `StrongParking/Challenge.lean` under other names; they agree by unfolding, and for the records `group_of` and `lift_iff` compare the fields.

Theorem 1.3 is Theorem 1.6 of `StrongParking/Solution.lean` for the group `cx W` of the complex matrices of `W`. This group satisfies the condition on degrees and codegrees: the gradients of the basic
invariants are a basis of the equivariant fields (`setting_real`). The map `e : W → cx W` is an isomorphism, and `w` is a reflection of `W` if and only if `1 - e w` has rank one, because the
reflection length is the rank of `1 - w` (`len_eq`). So the discriminants agree, and `ρ ↦ e ∘ ρ` carries the homomorphisms to `W` to those to `cx W`, with the same ranks.

The objects of Theorem 1.3 exist. The covering, the component far out and the loops are those of `theorem_1_6_objects` of `StrongParking/Solution.lean`. Basic invariants exist, and we put them in the order of their
degrees (`sorted_invariants`). Now take any basic invariants in this order. The Coxeter number is the last degree, by the duality of the degrees and codegrees (`duality_real`). The eigenvectors of `c` for the eigenvalue
`exp(-2πi/h)` form a line on which every basic invariant of a degree that is not divisible by `h` vanishes, and only the last degree is divisible by `h`. The last invariant is not zero on this line, because the basic invariants
have only the common zero `0`. As it is homogeneous of degree `h`, some multiple `v` of an eigenvector has the value 1 under it, and then `π(v) = e_n` (`vector_exists`).

The example is `ExampleS4.example_rank_three` with `TextSmallest.smallest_group`. The set of the isometries `x ↦ (ε_i x_σ(i))` with signs of product 1 is the set of the elements of the group `W4` there,
so it generates `W4`. A fixed point has the multiplicity 1 if some coordinate is 0 and the multiplicity 4 if not.

=== FIDELITY
See `Challenge.lean`: the statements here are those statements.
-/

namespace StrongParking.ShortPaper

open MvPolynomial Module Matrix
open StrongParking.ShortPaper.Challenge
open StrongParking.Challenge (IsReflection IsBasicInvariants discriminant pointsWithRootsIn HasMonodromy SatisfiesD realPark HasRealBijection)

section real
variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}

theorem group_of (h : IsRealReflectionGroup W) : StrongParking.Challenge.IsRealReflectionGroup W := ⟨h.finite, h.generated, h.nontrivial, h.irreducible⟩

/-- The two forms of the condition on the lengths agree, as `ℓ(c) = n`. -/
theorem parking_eq (hW : IsRealReflectionGroup W) (hc : IsCoxeterElement W c) (k : ℕ) : parkingFunctions W c k = realPark W c k := by
  have h : realLength W c = n := (Solution.theorem_1_1 (group_of hW) hc 0).1
  have h2 : realPark W c k = {a | (∃ u, a.1 = realCoset W u (a.2 0)) ∧ (List.ofFn a.2).prod = c ∧ ∑ i, realLength W (a.2 i) = realLength W c} := rfl
  rw [h2, h]
  rfl

theorem bijection_iff (hW : IsRealReflectionGroup W) (hc : IsCoxeterElement W c) (m : ℕ) (T : Fin n → MvPolynomial (Fin n) ℂ) :
    HasParkingBijection c m T ↔ HasRealBijection c m T := by
  have h := parking_eq hW hc (m + 1)
  unfold HasParkingBijection
  rw [h]
  exact Iff.rfl

theorem theorem_1_1 (hW : IsRealReflectionGroup W) (hc : IsCoxeterElement W c) (m : ℕ) :
    (∃ T, IsRealSystem W ((m + 1) * orderOf c + 1) T ∧ Reduced T) ∧
    (∀ T, IsRealSystem W ((m + 1) * orderOf c + 1) T → Reduced T → HasParkingBijection c m T) ∧
    ∀ (w : W) (j : ℤ), Set.ncard {a | a ∈ parkingFunctions W c (m + 1) ∧ leftAct w ((rot c ^ j) a) = a} =
      ((m + 1) * orderOf c + 1) ^ (realMat W w).charpoly.rootMultiplicity (omega c m ^ j) := by
  obtain ⟨-, h1, h2, h3, -⟩ := Solution.theorem_1_1 (group_of hW) hc m
  refine ⟨h1, fun T hT hr => (bijection_iff hW hc m T).mpr (h2 T hT hr), ?_⟩
  rw [parking_eq hW hc]
  exact h3

theorem theorem_1_2 (hW : IsRealReflectionGroup W) (hc : IsCoxeterElement W c) (m : ℕ) :
    (ZariskiOpen {T : realMaps W ((m + 1) * orderOf c + 1) | IsRealSystem W ((m + 1) * orderOf c + 1) T.1 ∧ Reduced T.1} ∧
      {T : realMaps W ((m + 1) * orderOf c + 1) | IsRealSystem W ((m + 1) * orderOf c + 1) T.1 ∧ Reduced T.1}.Nonempty) ∧
    (∀ T, IsRealSystem W ((m + 1) * orderOf c + 1) T →
      ∃ Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ,
        Set.MapsTo Φ (parkingFunctions W c (m + 1)) (Fixed T) ∧ Set.SurjOn Φ (parkingFunctions W c (m + 1)) (Fixed T) ∧
        (∀ w : W, ∀ a ∈ parkingFunctions W c (m + 1), Φ (leftAct w a) = realMat W w *ᵥ Φ a) ∧
        (∀ a ∈ parkingFunctions W c (m + 1), Φ (rot c a) = omega c m • Φ a) ∧
        ∀ v ∈ Fixed T, {a | a ∈ parkingFunctions W c (m + 1) ∧ Φ a = v}.ncard = mult T v) ∧
    ((∀ T, IsRealSystem W ((m + 1) * orderOf c + 1) T → HasParkingBijection c m T) ↔
      n = 1 ∨ (n = 2 ∧ m + 1 = 1) ∨ (n = 2 ∧ m + 1 = 2 ∧ Odd (orderOf c))) ∧
    ((∀ T, IsRealSystem W ((m + 1) * orderOf c + 1) T → Reduced T) ↔
      n = 1 ∨ (n = 2 ∧ m + 1 = 1) ∨ (n = 2 ∧ m + 1 = 2 ∧ Odd (orderOf c))) := by
  simp only [bijection_iff hW hc m]
  rw [parking_eq hW hc]
  exact Solution.theorem_1_2 (group_of hW) hc m

/-! ## Theorem 1.3 -/

open HXP6R95Aux (e e_surj e_inj)
open P6R95 (cx)

/-- `W` as a group of complex matrices, as an isomorphism. -/
noncomputable def cxEquiv (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) : W ≃* cx W := MulEquiv.ofBijective (e W) ⟨e_inj, e_surj⟩

theorem realMat_eq (w : W) : realMat W w = StrongParking.Challenge.mat (cxEquiv W w) := rfl

theorem invariants_iff {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} : IsRealBasicInvariants W f d ↔ IsBasicInvariants (cx W) f d := by
  have key : ∀ q : MvPolynomial (Fin n) ℂ, (∀ (w : W) x, eval (realMat W w *ᵥ x) q = eval x q) ↔
      ∀ (w : cx W) x, eval (StrongParking.Challenge.mat w *ᵥ x) q = eval x q := fun q =>
    ⟨fun h w x => by obtain ⟨w, rfl⟩ := (cxEquiv W).surjective w; exact h w x, fun h w x => h (cxEquiv W w) x⟩
  exact ⟨fun H => ⟨H.1, fun i => (key _).mp (H.2 i), fun q hq => H.3 q ((key q).mpr hq)⟩, fun H => ⟨H.1, fun i => (key _).mpr (H.2 i), fun q hq => H.3 q ((key q).mp hq)⟩⟩

/-- A reflection of `W` is an element `w` such that `1 - w` has rank one. -/
theorem reflection_iff (hW : IsRealReflectionGroup W) (hc : IsCoxeterElement W c) (r : W) :
    (∃ a, IsReflectionIn a (r : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) ↔ IsReflection (cxEquiv W r) := by
  have h : NCCount.refLen W r = (1 - StrongParking.Challenge.mat (cxEquiv W r)).rank := HXP6R95Aux.len_eq (Solution.realGroup_of (group_of hW)) hc r
  unfold IsReflection
  rw [← h]
  constructor
  · intro ha
    have h1 : NCCount.refLen W r ≤ 1 := Nat.sInf_le ⟨[r], rfl, fun t ht => by rw [List.mem_singleton.mp ht]; exact ha, by simp⟩
    refine le_antisymm h1 (Nat.one_le_iff_ne_zero.mpr fun h0 => ?_)
    rw [h0] at h
    have h2 : 1 - StrongParking.Challenge.mat (cxEquiv W r) = 0 := by
      have h9 : LinearMap.range (1 - StrongParking.Challenge.mat (cxEquiv W r)).mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h.symm
      have h10 := LinearMap.range_eq_bot.mp h9
      exact Matrix.toLin'.injective (h10.trans (map_zero Matrix.toLin').symm)
    have h3 : cxEquiv W r = 1 := Subtype.ext (Units.ext (sub_eq_zero.mp h2).symm)
    have h4 : r = 1 := (cxEquiv W).injective (h3.trans (map_one _).symm)
    obtain ⟨a, ha0, ha⟩ := ha
    have h5 := ha a
    rw [h4] at h5
    have h6 : inner ℝ a a ≠ 0 := inner_self_ne_zero.mpr ha0
    have h7 : a = a - (2 * inner ℝ a a / inner ℝ a a) • a := h5
    rw [mul_div_assoc, div_self h6, mul_one] at h7
    have h8 : (2 : ℝ) • a = 0 := by
      have := congrArg (fun y => a - y) h7
      simpa using this.symm
    exact (smul_ne_zero two_ne_zero ha0) h8
  · intro h1
    have hne : {k | ∃ l : List W, l.length = k ∧ (∀ t ∈ l, NCCount.IsRefl (t : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) ∧ l.prod = r}.Nonempty :=
      Nat.nonempty_of_pos_sInf (by change 0 < NCCount.refLen W r; omega)
    obtain ⟨l, hl, hl2, hl3⟩ := Nat.sInf_mem hne
    obtain ⟨t, rfl⟩ := List.length_eq_one_iff.mp (hl.trans h1)
    have h2 : t = r := by simpa using hl3
    exact h2 ▸ hl2 t (List.mem_singleton.mpr rfl)

theorem discriminant_eq (hW : IsRealReflectionGroup W) (hc : IsCoxeterElement W c) (f : Fin n → MvPolynomial (Fin n) ℂ) :
    realDiscriminant W f = discriminant (cx W) f := by
  refine congrArg (quotientMap f '' ·) (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨r, hr, hx⟩; exact ⟨cxEquiv W r, (reflection_iff hW hc r).mp hr, hx⟩
  · rintro ⟨r, hr, hx⟩
    obtain ⟨r, rfl⟩ := (cxEquiv W).surjective r
    exact ⟨r, (reflection_iff hW hc r).mpr hr, hx⟩

theorem points_eq (hW : IsRealReflectionGroup W) (hc : IsCoxeterElement W c) (f : Fin n → MvPolynomial (Fin n) ℂ) (last : Fin n) (Z : Finset ℂ) :
    realPointsWithRootsIn W f last Z = pointsWithRootsIn (cx W) f last Z := by
  unfold realPointsWithRootsIn
  rw [discriminant_eq hW hc]
  rfl

/-- The group of the complex matrices of `W` satisfies the condition on degrees and codegrees. -/
theorem duality_real (hW : IsRealReflectionGroup W) (hc : IsCoxeterElement W c) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hf : IsBasicInvariants (cx W) f d)
    (hd : Monotone d) {last : Fin n} (hl : ∀ i, i ≤ last) : SatisfiesD (cx W) d (fun j => d (Fin.rev j) - 2) (orderOf c) ∧ orderOf c = d last := by
  have S := setting_real (Solution.realGroup_of (group_of hW)) hc (Solution.invariants_of hf) hd hl
  refine ⟨⟨⟨S.crg.finite, S.crg.irr, S.crg.nontriv, S.crg.gen⟩, ⟨f, hf⟩, ⟨f, d, _, hf, ⟨S.fields.hom, S.fields.equiv, S.fields.gen⟩⟩, S.dual⟩, S.top⟩

theorem lift_iff {f : Fin n → MvPolynomial (Fin n) ℂ} {last : Fin n} {h : ℕ} {v s : Fin n → ℂ} {Z : Finset ℂ} {Y : Type} [TopologicalSpace Y]
    {p : Y → {t : ℂ // t ∉ Z}} {j : ℂ → Y} {x : Y → Fin n → ℂ} :
    IsNormalizedLift f last h v p j s x ↔ StrongParking.Challenge.IsNormalizedLift f last h v p j s x := ⟨fun H => ⟨H.1, H.2, H.3⟩, fun H => ⟨H.1, H.2, H.3⟩⟩

theorem theorem_1_3 (hW : IsRealReflectionGroup W) (hc : IsCoxeterElement W c)
    {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hf : IsRealBasicInvariants W f d) (hd : Monotone d) {last : Fin n} (hl : ∀ i, i ≤ last)
    {v : Fin n → ℂ} (hcv : realMat W c *ᵥ v = Complex.exp (-(2 * Real.pi * Complex.I / orderOf c)) • v) (hv : quotientMap f v = lastVector last)
    {Z : Finset ℂ} (hZ : Z.Nonempty) {Y : Type} [TopologicalSpace Y] {p : Y → {t : ℂ // t ∉ Z}} {j : ℂ → Y} {δinf : deck p} {δ : ℂ → deck p}
    (hp : IsUniversalCovering p) (hj : IsEnd p j) (hinf : IsLargeCircle p j δinf) (hδ : ∀ z ∈ Z, IsSmallCircle p z (δ z)) :
    ∃ P : (Fin n → ℂ) → (deck p →* W),
      (∀ s ∈ realPointsWithRootsIn W f last Z, ∃! x : Y → Fin n → ℂ, IsNormalizedLift f last (orderOf c) v p j s x) ∧
      (∀ s ∈ realPointsWithRootsIn W f last Z, ∀ x, IsNormalizedLift f last (orderOf c) v p j s x → ∀ ρ : deck p →* W, HasRealMonodromy p x ρ ↔ ρ = P s) ∧
      Set.BijOn P (realPointsWithRootsIn W f last Z) {ρ | ρ δinf = c⁻¹ ∧ ∑ z ∈ Z, (1 - realMat W (ρ (δ z))).rank = n} := by
  have hf' := invariants_iff.mp hf
  obtain ⟨S, ht⟩ := duality_real hW hc hf' hd hl
  obtain ⟨P', h1, h2, h3⟩ := Solution.theorem_1_6 (c := cxEquiv W c) S hf' hd hl ht hcv hv hZ ⟨hp.1, hp.2⟩ hj hinf hδ
  rw [points_eq hW hc]
  simp only [lift_iff]
  have hE : ∀ ρ' : deck p →* cx W, (cxEquiv W).toMonoidHom.comp ((cxEquiv W).symm.toMonoidHom.comp ρ') = ρ' := fun ρ' => MonoidHom.ext fun x => (cxEquiv W).apply_symm_apply (ρ' x)
  have hE' : ∀ ρ : deck p →* W, (cxEquiv W).symm.toMonoidHom.comp ((cxEquiv W).toMonoidHom.comp ρ) = ρ := fun ρ => MonoidHom.ext fun x => (cxEquiv W).symm_apply_apply (ρ x)
  have hset : ∀ ρ : deck p →* W, (ρ δinf = c⁻¹ ∧ ∑ z ∈ Z, (1 - realMat W (ρ (δ z))).rank = n) ↔
      (cxEquiv W).toMonoidHom.comp ρ ∈ {ρ : deck p →* cx W | ρ δinf = (cxEquiv W c)⁻¹ ∧ ∑ z ∈ Z, (1 - StrongParking.Challenge.mat (ρ (δ z))).rank = n} := fun ρ => by
    refine and_congr ?_ Iff.rfl
    change _ ↔ cxEquiv W (ρ δinf) = _
    rw [← map_inv]
    exact (cxEquiv W).injective.eq_iff.symm
  refine ⟨fun s => (cxEquiv W).symm.toMonoidHom.comp (P' s), h1, fun s hs x hx ρ => ?_, fun s hs => ?_, fun s hs s' hs' h => ?_, fun ρ hρ => ?_⟩
  · have h4 : HasRealMonodromy p x ρ ↔ HasMonodromy p x ((cxEquiv W).toMonoidHom.comp ρ) := Iff.rfl
    rw [h4, h2 s hs x hx]
    constructor
    · intro h
      change ρ = (cxEquiv W).symm.toMonoidHom.comp (P' s)
      rw [← h, hE']
    · rintro rfl
      exact hE (P' s)
  · refine (hset _).mpr ?_
    rw [hE]
    exact h3.mapsTo hs
  · refine h3.injOn hs hs' ?_
    rw [← hE (P' s), ← hE (P' s')]
    exact congrArg _ h
  · obtain ⟨s, hs, h4⟩ := h3.surjOn ((hset ρ).mp hρ)
    refine ⟨s, hs, ?_⟩
    change (cxEquiv W).symm.toMonoidHom.comp (P' s) = ρ
    rw [h4, hE']

end real

/-- **The objects of Theorem 1.3 exist**, so its hypotheses can be satisfied. For each finite non-empty `Z` there are a universal covering of `ℂ \ Z`, a component far out and the elements `δ_∞` and `δ_z`. For each
`W` and `c` there are basic invariants with degrees in increasing order; and for each choice of them the last degree is `h` and there is a vector `v` with `c v = exp (-2 π i / h) v` and `π(v) = e_n`. -/
theorem theorem_1_3_objects :
    (∀ Z : Finset ℂ, Z.Nonempty →
      ∃ (Y : Type) (_ : TopologicalSpace Y) (p : Y → {t : ℂ // t ∉ Z}) (j : ℂ → Y) (δinf : deck p) (δ : ℂ → deck p),
        IsUniversalCovering p ∧ IsEnd p j ∧ IsLargeCircle p j δinf ∧ ∀ z ∈ Z, IsSmallCircle p z (δ z)) ∧
    ∀ {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}, IsRealReflectionGroup W → IsCoxeterElement W c →
      (∃ (f : Fin n → MvPolynomial (Fin n) ℂ) (d : Fin n → ℕ) (last : Fin n), IsRealBasicInvariants W f d ∧ Monotone d ∧ ∀ i, i ≤ last) ∧
      ∀ (f : Fin n → MvPolynomial (Fin n) ℂ) (d : Fin n → ℕ) (last : Fin n), IsRealBasicInvariants W f d → Monotone d → (∀ i, i ≤ last) →
        d last = orderOf c ∧
        ∃ v : Fin n → ℂ, realMat W c *ᵥ v = Complex.exp (-(2 * Real.pi * Complex.I / orderOf c)) • v ∧ quotientMap f v = lastVector last := by
  refine ⟨fun Z hZ => ?_, fun {n W c} hW hc => ?_⟩
  · obtain ⟨Y, tY, p, j, δi, δ, h1, h2, h3, h4⟩ := Solution.theorem_1_6_objects.1 Z hZ
    exact ⟨Y, tY, p, j, δi, δ, ⟨h1.1, h1.2⟩, h2, h3, h4⟩
  have hW' := Solution.realGroup_of (group_of hW)
  refine ⟨?_, fun f d last hf hd hl => ?_⟩
  · obtain ⟨f, d, hf, hd⟩ := SecondDegree.sorted_invariants hW' hc
    have hn := HXP6R95Aux.n_pos hW'
    have hl : ∀ i : Fin n, i ≤ ⟨n - 1, by omega⟩ := fun i => Fin.mk_le_mk.mpr (by omega)
    have hf' : IsBasicInvariants (P6R95.cx W) f d := ⟨hf.hom, hf.inv, hf.gen⟩
    exact ⟨f, d, _, invariants_iff.mpr hf', hd, hl⟩
  have hf' : IsBasicInvariants (P6R95.cx W) f d := invariants_iff.mp hf
  obtain ⟨v, h1, -, h2⟩ := vector_exists hW' hc (Solution.invariants_of hf') hd hl
  refine ⟨(duality_real hW hc hf' hd hl).2.symm, v, ?_, h2⟩
  rw [Complex.exp_neg]
  exact h1

/-! ## The example of rank three -/

section example_
open PARKSTRONG (W4)

theorem group_eq : evenSignedPermutations = W4 := by
  obtain ⟨g1, g2, -⟩ := ExampleS4.example_rank_three
  have hr : ∀ (w : W4) (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3), ((w.1 x i : ℝ) : ℂ) = (C86.cM W4 w *ᵥ fun j => ((x j : ℝ) : ℂ)) i := fun w x i =>
    (congrFun (NCL.cmat_real w x) i).symm
  have key : {g : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) | ∃ (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∏ i, ε i = 1 ∧
      ∀ x i, g x i = ε i * x (σ i)} = (W4 : Set _) := by
    ext g
    constructor
    · rintro ⟨σ, ε, h1, h2, h3⟩
      obtain ⟨w, hw, -⟩ := g2 σ (fun i => (ε i : ℂ)) (fun i => (h1 i).imp (fun h => by rw [h]; simp) fun h => by rw [h]; simp) (by rw [← Complex.ofReal_prod, h2]; simp)
      have h4 : g = w.1 := by
        ext x i
        have h5 := hr w x i
        rw [hw] at h5
        rw [h3]
        exact_mod_cast h5.symm
      rw [h4]; exact w.2
    · intro hg
      obtain ⟨σ, ε, h1, h2, h3⟩ := g1 ⟨g, hg⟩
      have h4 : ∀ i, ε i = (((ε i).re : ℝ) : ℂ) := fun i => by rcases h1 i with h | h <;> rw [h] <;> simp
      refine ⟨σ, fun i => (ε i).re, fun i => (h1 i).imp (fun h => by change (ε i).re = 1; rw [h]; simp) fun h => by change (ε i).re = -1; rw [h]; simp, ?_, fun x i => ?_⟩
      · have h5 : ((∏ i, (ε i).re : ℝ) : ℂ) = 1 := by
          rw [Complex.ofReal_prod, ← h2]
          exact Finset.prod_congr rfl fun i _ => (h4 i).symm
        exact_mod_cast h5
      · have h5 := hr ⟨g, hg⟩ x i
        rw [h3, h4 i] at h5
        exact_mod_cast h5
  unfold evenSignedPermutations
  rw [key, Subgroup.closure_eq]

theorem example_2_2 :
    IsRealReflectionGroup evenSignedPermutations ∧ Nonempty (evenSignedPermutations ≃* Equiv.Perm (Fin 4)) ∧
    (∃ c, IsCoxeterElement evenSignedPermutations c) ∧
    (∀ c, IsCoxeterElement evenSignedPermutations c → orderOf c = 4 ∧ (parkingFunctions evenSignedPermutations c 1).ncard = 125) ∧
    IsRealSystem evenSignedPermutations 5 exampleMap ∧ (Fixed exampleMap).ncard = 77 ∧
    {x | x ∈ Fixed exampleMap ∧ mult exampleMap x = 1}.ncard = 61 ∧ {x | x ∈ Fixed exampleMap ∧ mult exampleMap x = 4}.ncard = 16 := by
  rw [group_eq]
  obtain ⟨-, -, ⟨hfin, hS, -, ⟨c0, hc0⟩, h1⟩, -⟩ := TextSmallest.smallest_group
  obtain ⟨-, -, -, -, h4, -, -, -, -, -, -, -, n16, -, -, -, n77, -, -, -, -, -, -, -, n61, m1, -, -, -, m4, -⟩ := ExampleS4.example_rank_three
  have hW : IsRealReflectionGroup W4 := ⟨hfin.fin, hfin.gen, hfin.nontriv, hfin.irr⟩
  have hsys := (h1 c0 hc0).2.1
  rw [h4 c0 hc0] at hsys
  have h61 : {x | x ∈ Fixed exampleMap ∧ mult exampleMap x = 1} = {x | x ∈ ComplexParking.VT PLF1.Tex ∧ ∃ i, x i = 0} := by
    ext x
    refine and_congr_right fun hx => ⟨fun h => ?_, fun h => (m1 x hx h).2⟩
    by_contra h0
    have h2 : mult exampleMap x = 4 := m4 x hx fun i hi => h0 ⟨i, hi⟩
    omega
  have h16 : {x | x ∈ Fixed exampleMap ∧ mult exampleMap x = 4} = {x | x ∈ ComplexParking.VT PLF1.Tex ∧ ∀ i, x i ≠ 0} := by
    ext x
    refine and_congr_right fun hx => ⟨fun h i hi => ?_, fun h => m4 x hx h⟩
    have h2 : mult exampleMap x = 1 := (m1 x hx ⟨i, hi⟩).2
    omega
  refine ⟨hW, hS, ⟨c0, hc0⟩, fun c hc => ⟨h4 c hc, ?_⟩, hsys, n77, by rw [h61]; exact n61, by rw [h16]; exact n16⟩
  rw [parking_eq hW hc]
  exact (h1 c hc).2.2.2.1

end example_

end StrongParking.ShortPaper
