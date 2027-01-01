/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.ShortPaper.MainTheorems

@[expose] public section

/-! The proofs of the statements of `Challenge.lean`. -/

namespace Palomar

open MvPolynomial Module Matrix StrongParking.ShortPaper.Challenge

/-- **Theorem 1.1**, for all `k = m + 1`; `h = orderOf c`. (1) There is a reduced system of degree `k h + 1`. (2) For every reduced system the bijection exists.
(3) `w g^j` fixes exactly `(k h + 1)^e` parking functions, `e` the multiplicity of the eigenvalue `ω^j` of `w`. -/
theorem theorem_1_1 {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}
    (hW : IsRealReflectionGroup W) (hc : IsCoxeterElement W c) (m : ℕ) :
    (∃ T, IsRealSystem W ((m + 1) * orderOf c + 1) T ∧ Reduced T) ∧
    (∀ T, IsRealSystem W ((m + 1) * orderOf c + 1) T → Reduced T → HasParkingBijection c m T) ∧
    ∀ (w : W) (j : ℤ), Set.ncard {a | a ∈ parkingFunctions W c (m + 1) ∧ leftAct w ((rot c ^ j) a) = a} =
      ((m + 1) * orderOf c + 1) ^ (realMat W w).charpoly.rootMultiplicity (omega c m ^ j) :=
  StrongParking.ShortPaper.theorem_1_1 hW hc m

/-- **Theorem 1.2**, for all `k = m + 1`. (1) The reduced systems are a non-empty Zariski open subset of the equivariant maps of degree `k h + 1`. (2) For every system
there is a surjective map from the parking functions to the fixed points, and the number of elements over a point is its multiplicity. (3) The range of the two statements. -/
theorem theorem_1_2 {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}
    (hW : IsRealReflectionGroup W) (hc : IsCoxeterElement W c) (m : ℕ) :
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
      n = 1 ∨ (n = 2 ∧ m + 1 = 1) ∨ (n = 2 ∧ m + 1 = 2 ∧ Odd (orderOf c))) :=
  StrongParking.ShortPaper.theorem_1_2 hW hc m

/-- **Theorem 1.3.** `f` are basic invariants of the degrees `d_1 ≤ .. ≤ d_n`, `c v = exp (-2 π i / h) v` and `π(v) = e_n`. For each `s` with all roots in `Z` there is exactly one
lift of the line `s + ℂ e_n` with the behaviour `t^(1/h) v` far out, and `P s` is its monodromy `ρ_s`. The map `s ↦ ρ_s` is a bijection onto the homomorphisms `ρ : Π_Z → W` with
`ρ(δ_∞) = c⁻¹` and `∑ rk (1 - ρ(δ_z)) = n`. `Π_Z` is the group `deck p` of the deck transformations of a universal covering `p` of `ℂ \ Z`. -/
theorem theorem_1_3 {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}
    (hW : IsRealReflectionGroup W) (hc : IsCoxeterElement W c)
    {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hf : IsRealBasicInvariants W f d) (hd : Monotone d) {last : Fin n} (hl : ∀ i, i ≤ last)
    {v : Fin n → ℂ} (hcv : realMat W c *ᵥ v = Complex.exp (-(2 * Real.pi * Complex.I / orderOf c)) • v) (hv : quotientMap f v = lastVector last)
    {Z : Finset ℂ} (hZ : Z.Nonempty) {Y : Type} [TopologicalSpace Y] {p : Y → {t : ℂ // t ∉ Z}} {j : ℂ → Y} {δinf : deck p} {δ : ℂ → deck p}
    (hp : IsUniversalCovering p) (hj : IsEnd p j) (hinf : IsLargeCircle p j δinf) (hδ : ∀ z ∈ Z, IsSmallCircle p z (δ z)) :
    ∃ P : (Fin n → ℂ) → (deck p →* W),
      (∀ s ∈ realPointsWithRootsIn W f last Z, ∃! x : Y → Fin n → ℂ, IsNormalizedLift f last (orderOf c) v p j s x) ∧
      (∀ s ∈ realPointsWithRootsIn W f last Z, ∀ x, IsNormalizedLift f last (orderOf c) v p j s x → ∀ ρ : deck p →* W, HasRealMonodromy p x ρ ↔ ρ = P s) ∧
      Set.BijOn P (realPointsWithRootsIn W f last Z) {ρ | ρ δinf = c⁻¹ ∧ ∑ z ∈ Z, (1 - realMat W (ρ (δ z))).rank = n} :=
  StrongParking.ShortPaper.theorem_1_3 hW hc hf hd hl hcv hv hZ hp hj hinf hδ

/-- **The objects of Theorem 1.3 exist.** For each finite non-empty `Z` there are a universal covering of `ℂ \ Z`, a component far out and the elements `δ_∞` and `δ_z`; and
for each `W` and `c` there are basic invariants with degrees in increasing order, `d_n = h`, and a vector `v`. -/
theorem theorem_1_3_objects :
    (∀ Z : Finset ℂ, Z.Nonempty →
      ∃ (Y : Type) (_ : TopologicalSpace Y) (p : Y → {t : ℂ // t ∉ Z}) (j : ℂ → Y) (δinf : deck p) (δ : ℂ → deck p),
        IsUniversalCovering p ∧ IsEnd p j ∧ IsLargeCircle p j δinf ∧ ∀ z ∈ Z, IsSmallCircle p z (δ z)) ∧
    ∀ {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}, IsRealReflectionGroup W → IsCoxeterElement W c →
      ∃ (f : Fin n → MvPolynomial (Fin n) ℂ) (d : Fin n → ℕ) (last : Fin n) (v : Fin n → ℂ),
        IsRealBasicInvariants W f d ∧ Monotone d ∧ (∀ i, i ≤ last) ∧ d last = orderOf c ∧
        realMat W c *ᵥ v = Complex.exp (-(2 * Real.pi * Complex.I / orderOf c)) • v ∧ quotientMap f v = lastVector last :=
  StrongParking.ShortPaper.theorem_1_3_objects

/-- **The numbers of Example 2.2** and of the example in the introduction, `k = 1`; the other sentences of Example 2.2 are not part of this statement.
The group of the permutations and the even sign changes of three coordinates is a real reflection group, isomorphic to `S_4`, with `h = 4`. The map `T` is a system of degree `5`
with `77` fixed points, `61` of multiplicity `1` and `16` of multiplicity `4`; there are `125` parking functions. -/
theorem example_2_2 :
    IsRealReflectionGroup evenSignedPermutations ∧ Nonempty (evenSignedPermutations ≃* Equiv.Perm (Fin 4)) ∧
    (∃ c, IsCoxeterElement evenSignedPermutations c) ∧
    (∀ c, IsCoxeterElement evenSignedPermutations c → orderOf c = 4 ∧ (parkingFunctions evenSignedPermutations c 1).ncard = 125) ∧
    IsRealSystem evenSignedPermutations 5 exampleMap ∧ (Fixed exampleMap).ncard = 77 ∧
    {x | x ∈ Fixed exampleMap ∧ mult exampleMap x = 1}.ncard = 61 ∧ {x | x ∈ Fixed exampleMap ∧ mult exampleMap x = 4}.ncard = 16 :=
  StrongParking.ShortPaper.example_2_2

end Palomar
