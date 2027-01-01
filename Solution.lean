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

/-- **Theorem 1.1**, for all `k = m + 1`; `h = orderOf c` and `ω = exp(2 π i / (k h))`. (1) There is a reduced system of degree `k h + 1`. (2) For every reduced system `T` of this degree there is a
bijection from the fixed points of `T` to the `k`-noncrossing parking functions that commutes with `W` and carries the multiplication by `ω` to the rotation `g`. (3) For `w` in `W` and each integer `j`, the
element `w g^j` fixes exactly `(k h + 1)^e` parking functions, where `e` is the multiplicity of the eigenvalue `ω^j` of `w` on `V`; `e = 0` if `ω^j` is not an eigenvalue. -/
theorem theorem_1_1 {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}
    (hW : IsRealReflectionGroup W) (hc : IsCoxeterElement W c) (m : ℕ) :
    (∃ T, IsRealSystem W ((m + 1) * orderOf c + 1) T ∧ Reduced T) ∧
    (∀ T, IsRealSystem W ((m + 1) * orderOf c + 1) T → Reduced T → HasParkingBijection c m T) ∧
    ∀ (w : W) (j : ℤ), Set.ncard {a | a ∈ parkingFunctions W c (m + 1) ∧ leftAct w ((rot c ^ j) a) = a} =
      ((m + 1) * orderOf c + 1) ^ (realMat W w).charpoly.rootMultiplicity (omega c m ^ j) :=
  StrongParking.ShortPaper.theorem_1_1 hW hc m

/-- **Theorem 1.2**, for all `k = m + 1`; `h = orderOf c` and `ω = exp(2 π i / (k h))`. (1) The reduced systems are a non-empty Zariski open subset of the space of the homogeneous equivariant maps of degree
`k h + 1`. (2) For every system `T` of this degree, reduced or not, there is a surjective map from the parking functions to the fixed points of `T` that commutes with `W` and carries the rotation `g` to the
multiplication by `ω`. The number of parking functions over a fixed point is the multiplicity of the point. (3) The statement "for every system there is a bijection as in Theorem 1.1 (2)" is true if and only if
`n = 1`, or `n = 2` and `k = 1`, or `n = 2`, `k = 2` and `h` is odd. The statement "every system is reduced" is true in the same cases and in no other case. So the conjecture for every system is false for each group
of rank at least three. -/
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
        ∃ v : Fin n → ℂ, realMat W c *ᵥ v = Complex.exp (-(2 * Real.pi * Complex.I / orderOf c)) • v ∧ quotientMap f v = lastVector last :=
  StrongParking.ShortPaper.theorem_1_3_objects

/-- **The numbers of Example 2.2** and of the example in the introduction, `k = 1`; the other sentences of Example 2.2 are not part of this statement.
The group of the permutations and the even sign changes of three coordinates is a real reflection group, isomorphic to `S_4`, with `h = 4`. The map `T` is a system of degree `5`
with `77` fixed points, `61` of multiplicity `1` and `16` of multiplicity `4`; there are `125 = 61 + 16 · 4` parking functions, so no bijection exists for this `T`. -/
theorem example_2_2 :
    IsRealReflectionGroup evenSignedPermutations ∧ Nonempty (evenSignedPermutations ≃* Equiv.Perm (Fin 4)) ∧
    (∃ c, IsCoxeterElement evenSignedPermutations c) ∧
    (∀ c, IsCoxeterElement evenSignedPermutations c → orderOf c = 4 ∧ (parkingFunctions evenSignedPermutations c 1).ncard = 125) ∧
    IsRealSystem evenSignedPermutations 5 exampleMap ∧ (Fixed exampleMap).ncard = 77 ∧
    {x | x ∈ Fixed exampleMap ∧ mult exampleMap x = 1}.ncard = 61 ∧ {x | x ∈ Fixed exampleMap ∧ mult exampleMap x = 4}.ncard = 16 :=
  StrongParking.ShortPaper.example_2_2

end Palomar
