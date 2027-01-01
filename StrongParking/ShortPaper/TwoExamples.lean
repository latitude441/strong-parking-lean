/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.ShortPaper.MainTheorems
public import StrongParking.ShortPaper.SThreeBijection
public import StrongParking.Remarks.ConstructedMaps

@[expose] public section

/-!
# Two printed statements of the short parking paper: the map of Example 2.1, and the last sentence of Section 9

* `plane_example` : Example 2.1, the map: it commutes with the elements of the group, `0` is its only zero, and its 16 fixed points are the printed ones and are simple.
* `plane_system` : the same map is a reduced system of degree 4 for the group `Dih 3` of `StrongParking.ExampleS3`, which is `S_3`.
* `four_and_one` : Section 9, last sentence, for the group `S_4`: four parking functions over each of the 16 points, and exactly one over each of the other 61 points.
* `branch_exists`, `branch_count` : the maps of the proof in Section 9 exist, and the number of the parking functions over a fixed point is its multiplicity, for each finite irreducible real reflection group.

The hand proof and the fidelity statement of each theorem are in the comment before it.
The definitions `Fixed`, `Reduced`, `mult`, `IsRealSystem`, `parkingFunctions`, `leftAct`, `rot`, `omega`, `exampleMap` and `evenSignedPermutations` are those of `StrongParking/ShortPaper/Definitions.lean`, which imports Mathlib only.
No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace StrongParking.ShortPaper.TwoExamples

open MvPolynomial Module Matrix Filter
open scoped Topology
open StrongParking.ShortPaper.Challenge

/-! ## Example 2.1 -/

/-- The values of a polynomial map. -/
noncomputable def value {n : ℕ} (T : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) : Fin n → ℂ := fun i => eval x (T i)

/-- The map `(z, w) ↦ (z^4 + 3 z w^3, w^4 + 3 z^3 w)`. -/
noncomputable def planeMap : Fin 2 → MvPolynomial (Fin 2) ℂ := ![X 0 ^ 4 + 3 * X 0 * X 1 ^ 3, X 1 ^ 4 + 3 * X 0 ^ 3 * X 1]

/-- `ζ = e^(2 π i / 3)`. -/
noncomputable def zeta : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

/-- `α = 4^(-1/3)`, the positive real number. -/
noncomputable def alpha : ℂ := (((4 : ℝ) ^ (-1 / 3 : ℝ) : ℝ) : ℂ)

/-! Help lemmas. Hand proofs: `ζ^3 = 1`, so each cube root of `1` is a power of `ζ`; `α^3 = 1/4`, so each cube root of `1/4` is `α ζ^i`; the other lemmas are the steps of the hand proof of `plane_example`. -/

theorem zeta_eq : zeta = ComplexParking.PLP8.ze 3 := by rw [zeta, ComplexParking.PLP8.ze]; norm_num

theorem zeta_ne : zeta ≠ 0 := Complex.exp_ne_zero _

theorem zeta_cube : zeta ^ 3 = 1 := by rw [zeta_eq]; exact ExampleS3.ze3

theorem zeta_zpow (j : ℤ) : (zeta ^ j) ^ 3 = 1 := by
  rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, zeta_cube, _root_.one_zpow]

theorem cube_root {a : ℂ} (h : a ^ 3 = 1) : ∃ i : ℤ, a = zeta ^ i := by
  rw [zeta_eq]
  rcases ExampleS3.cube_cases h with h | h | h
  · exact ⟨0, by rw [h, _root_.zpow_zero]⟩
  · exact ⟨1, by rw [h, zpow_one]⟩
  · exact ⟨2, by rw [h]; rfl⟩

theorem alpha_cube : alpha ^ 3 = 1 / 4 := ExampleS3.b0_cube

theorem alpha_ne : alpha ≠ 0 := fun h => by have := alpha_cube; rw [h] at this; norm_num at this

theorem quarter {a : ℂ} (h : a ^ 3 = 1 / 4) : ∃ i : ℤ, a = alpha * zeta ^ i := by
  obtain ⟨i, hi⟩ := cube_root (a := a / alpha) (by rw [div_pow, h, alpha_cube]; norm_num)
  exact ⟨i, by rw [← hi, mul_div_cancel₀ _ alpha_ne]⟩

theorem planeMap_value (z w : ℂ) : value planeMap ![z, w] = ![z ^ 4 + 3 * z * w ^ 3, w ^ 4 + 3 * z ^ 3 * w] := by
  funext i; fin_cases i <;> simp [value, planeMap]

theorem planeMap_hom : ∀ i, (planeMap i).IsHomogeneous 4 := by
  have h3 : (3 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 0 := by
    have := isHomogeneous_C (Fin 2) (3 : ℂ); rwa [map_ofNat] at this
  have hX : ∀ i : Fin 2, (X i : MvPolynomial (Fin 2) ℂ).IsHomogeneous 1 := fun i => isHomogeneous_X _ _
  intro i; fin_cases i
  · exact ((hX 0).pow 4).add ((h3.mul (hX 0)).mul ((hX 1).pow 3))
  · exact ((hX 1).pow 4).add ((h3.mul ((hX 0).pow 3)).mul (hX 1))

theorem planeMap_zero (z w : ℂ) (h1 : z ^ 4 + 3 * z * w ^ 3 = 0) (h2 : w ^ 4 + 3 * z ^ 3 * w = 0) : z = 0 ∧ w = 0 := by
  by_cases hz : z = 0
  · refine ⟨hz, ?_⟩
    rw [hz] at h2
    exact pow_eq_zero_iff (n := 4) (by norm_num) |>.mp (by linear_combination h2)
  by_cases hw : w = 0
  · rw [hw] at h1
    exact ⟨pow_eq_zero_iff (n := 4) (by norm_num) |>.mp (by linear_combination h1), hw⟩
  exfalso
  have e1 : z ^ 3 + 3 * w ^ 3 = 0 := mul_left_cancel₀ hz (by linear_combination h1)
  have e2 : w ^ 3 + 3 * z ^ 3 = 0 := mul_left_cancel₀ hw (by linear_combination h2)
  exact hz (pow_eq_zero_iff (n := 3) (by norm_num) |>.mp (by linear_combination (3 * e2 - e1) / 8))

theorem planeMap_fixed_iff (z w : ℂ) : ![z, w] ∈ Fixed planeMap ↔ z ^ 4 + 3 * z * w ^ 3 = z ∧ w ^ 4 + 3 * z ^ 3 * w = w := by
  have h := planeMap_value z w
  constructor
  · intro H
    have h0 : value planeMap ![z, w] = ![z, w] := funext H
    rw [h] at h0
    exact ⟨congrFun h0 0, congrFun h0 1⟩
  · rintro ⟨h1, h2⟩ i
    change value planeMap ![z, w] i = _
    rw [h, h1, h2]

/-- The four cases of a fixed point. -/
theorem planeMap_cases (z w : ℂ) : ![z, w] ∈ Fixed planeMap ↔ (z = 0 ∧ w = 0) ∨ (z ^ 3 = 1 ∧ w = 0) ∨ (z = 0 ∧ w ^ 3 = 1) ∨ (z ^ 3 = 1 / 4 ∧ w ^ 3 = 1 / 4) := by
  rw [planeMap_fixed_iff]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hz : z = 0
    · by_cases hw : w = 0
      · exact Or.inl ⟨hz, hw⟩
      · refine Or.inr (Or.inr (Or.inl ⟨hz, mul_left_cancel₀ hw ?_⟩))
        rw [hz] at h2; linear_combination h2
    · by_cases hw : w = 0
      · refine Or.inr (Or.inl ⟨mul_left_cancel₀ hz ?_, hw⟩)
        rw [hw] at h1; linear_combination h1
      · have e1 : z ^ 3 + 3 * w ^ 3 = 1 := mul_left_cancel₀ hz (by linear_combination h1)
        have e2 : w ^ 3 + 3 * z ^ 3 = 1 := mul_left_cancel₀ hw (by linear_combination h2)
        exact Or.inr (Or.inr (Or.inr ⟨by linear_combination (3 * e2 - e1) / 8, by linear_combination (3 * e1 - e2) / 8⟩))
  · rintro (⟨rfl, rfl⟩ | ⟨h, rfl⟩ | ⟨rfl, h⟩ | ⟨h, h'⟩)
    · constructor <;> ring
    · exact ⟨by linear_combination z * h, by ring⟩
    · exact ⟨by ring, by linear_combination w * h⟩
    · exact ⟨by linear_combination z * h + 3 * z * h', by linear_combination w * h' + 3 * w * h⟩

theorem planeMap_diff (z w : ℂ) : (Matrix.of fun i j => eval ![z, w] (pderiv j (planeMap i))) =
    !![4 * z ^ 3 + 3 * w ^ 3, 9 * z * w ^ 2; 9 * z ^ 2 * w, 4 * w ^ 3 + 3 * z ^ 3] := by
  have three : (3 : MvPolynomial (Fin 2) ℂ) = C 3 := (map_ofNat C 3).symm
  have d : ∀ i j : Fin 2, pderiv i (X j : MvPolynomial (Fin 2) ℂ) = if i = j then 1 else 0 := fun i j => by
    rw [pderiv_X, Pi.single_apply]; simp only [eq_comm]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planeMap, three, Derivation.leibniz, Derivation.leibniz_pow, d] <;> ring

theorem planeMap_simple (x : Fin 2 → ℂ) (hx : x ∈ Fixed planeMap) (u : Fin 2 → ℂ)
    (hu : (Matrix.of fun i j => eval x (pderiv j (planeMap i))) *ᵥ u = u) : u = 0 := by
  obtain ⟨z, w, rfl⟩ : ∃ z w, x = ![z, w] := ⟨x 0, x 1, by funext i; fin_cases i <;> rfl⟩
  rw [planeMap_diff] at hu
  have e0 : (4 * z ^ 3 + 3 * w ^ 3) * u 0 + 9 * z * w ^ 2 * u 1 = u 0 := by
    have := congrFun hu 0; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have e1 : 9 * z ^ 2 * w * u 0 + (4 * w ^ 3 + 3 * z ^ 3) * u 1 = u 1 := by
    have := congrFun hu 1; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have key : (4 * z ^ 3 + 3 * w ^ 3 - 1) * (4 * w ^ 3 + 3 * z ^ 3 - 1) - 81 * z ^ 3 * w ^ 3 ≠ 0 := by
    rcases (planeMap_cases z w).mp hx with ⟨rfl, rfl⟩ | ⟨h, rfl⟩ | ⟨rfl, h⟩ | ⟨h, h'⟩
    · norm_num
    · rw [h]; norm_num
    · rw [h]; norm_num
    · rw [h, h']; norm_num
  have f0 : u 0 = 0 := (mul_eq_zero.mp (by linear_combination (4 * w ^ 3 + 3 * z ^ 3 - 1) * e0 - 9 * z * w ^ 2 * e1 :
    ((4 * z ^ 3 + 3 * w ^ 3 - 1) * (4 * w ^ 3 + 3 * z ^ 3 - 1) - 81 * z ^ 3 * w ^ 3) * u 0 = 0)).resolve_left key
  have f1 : u 1 = 0 := (mul_eq_zero.mp (by linear_combination (4 * z ^ 3 + 3 * w ^ 3 - 1) * e1 - 9 * z ^ 2 * w * e0 :
    ((4 * z ^ 3 + 3 * w ^ 3 - 1) * (4 * w ^ 3 + 3 * z ^ 3 - 1) - 81 * z ^ 3 * w ^ 3) * u 1 = 0)).resolve_left key
  funext i; fin_cases i
  · exact f0
  · exact f1

theorem planeMap_zeros (x : Fin 2 → ℂ) (h : ∀ i, eval x (planeMap i) = 0) : x = 0 := by
  obtain ⟨z, w, rfl⟩ : ∃ z w, x = ![z, w] := ⟨x 0, x 1, by funext i; fin_cases i <;> rfl⟩
  have h0 : value planeMap ![z, w] = 0 := funext h
  rw [planeMap_value] at h0
  obtain ⟨h1, h2⟩ := planeMap_zero z w (congrFun h0 0) (congrFun h0 1)
  rw [h1, h2]; funext i; fin_cases i <;> rfl

open ComplexParking ComplexParking.Printed ComplexParking.PLP8 in
theorem planeMap_card : (Fixed planeMap).ncard = 16 := by
  obtain ⟨M0, M1, hM⟩ : ∃ M0 M1, IsPencil (fD 3) (θD 3) 1 M0 M1 := ⟨_, _, dih_pencil le_rfl⟩
  obtain ⟨-, h1, -, -, -, -, -, -, -, -, -, -, -, h2, -⟩ := ExampleS3.example_Theta hM
  rw [← h2]
  congr 1
  ext x
  obtain ⟨z, w, rfl⟩ : ∃ z w, x = ![z, w] := ⟨x 0, x 1, by funext i; fin_cases i <;> rfl⟩
  exact ⟨fun h => (h1 z w).trans ((planeMap_value z w).symm.trans (funext h)), fun h => congrFun ((planeMap_value z w).trans ((h1 z w).symm.trans h))⟩

/-- **Example 2.1 of the short paper: the map, its zero and its fixed points.**

HAND PROOF. Let `T(z, w) = (z^4 + 3 z w^3, w^4 + 3 z^3 w)`.
Group. Let `a^3 = b^3 = 1`. Then `T(a z, b w) = (a z^4 + 3 a z w^3, b w^4 + 3 z^3 b w)`, because `(a z)^4 = a z^4` and `(b w)^3 = w^3`; so `T` commutes with the rotations `(ζ^j z, ζ^(-j) w)`.
`T` also commutes with the exchange of `z` and `w`, and `s_l` is the exchange followed by `(ζ^(-l), ζ^l)`.
Zero. Let `T(z, w) = 0`. If `z w ≠ 0`, then `z^3 = -3 w^3` and `w^3 = -3 z^3`, so `z^3 = 9 z^3` and `z = 0`, a contradiction. If one coordinate is `0`, the fourth power of the other one is `0`.
Fixed points. If `z w ≠ 0`, then `z^3 + 3 w^3 = 1 = w^3 + 3 z^3`, so `z^3 = w^3 = 1/4`, that is, `z = α ζ^i` and `w = α ζ^j`. If `w = 0 ≠ z`, then `z^3 = 1`. If `z = 0 ≠ w`, then `w^3 = 1`. These are `1 + 6 + 9 = 16` points.
Simple. `dT(z, w)` has the rows `(4 z^3 + 3 w^3, 9 z w^2)` and `(9 z^2 w, 4 w^3 + 3 z^3)`. So `det(dT - 1) = (4 A + 3 B - 1)(4 B + 3 A - 1) - 81 A B` with `A = z^3`, `B = w^3`. For `(A, B) = (0, 0), (1, 0), (0, 1), (1/4, 1/4)` it is
`1`, `6`, `6` and `9/16 - 81/16 = -9/2`. It is never `0`, so `1` is not an eigenvalue of `dT` at a fixed point, and the multiplicity is `1`.
The number 16 is taken in Lean from `ExampleS3.example_Theta`. The print gets "simple" from the number 16 and the theorem of Bezout; the determinant is a second way.

FIDELITY. The printed text: "The map `Θ(z,w) = (z^4 + 3zw^3, w^4 + 3z^3w)` commutes with these elements. If `Θ(z,w) = 0` and `zw ≠ 0`, then `z^3 = -3w^3 = 9z^3`, a contradiction; if `zw = 0`, then `z = w = 0`. So `Θ` is a system. [...] Hence with `α = 4^{-1/3}` the fixed points are
`(0,0)`, `(ζ^i,0)`, `(0,ζ^i)`, `(αζ^i, αζ^j)` (`i,j ∈ ℤ/3`). These are `1 + 6 + 9 = 16 = (h+1)^2` points, so all of them are simple by Bézout's theorem." "These elements" are the printed rotations `(z,w) ↦ (ζ^j z, ζ^{-j} w)` and reflections `s_l(z,w) = (ζ^{-l} w, ζ^l z)`.
The Lean statement in words: the coordinates of the map are homogeneous of degree 4 with the printed values; if `T(z,w) = (z',w')`, then `T(ζ^j z, ζ^(-j) w) = (ζ^j z', ζ^(-j) w')` and `T(ζ^(-l) w, ζ^l z) = (ζ^(-l) w', ζ^l z')`; `T(x) = 0` if and only if `x = 0`;
the set of the fixed points is the printed set and has 16 elements; each fixed point has the multiplicity 1, and `1` is not an eigenvalue of the differential there.
Differences: the indices are integers and not residues modulo 3 (`ζ^3 = 1`). "Simple" is stated in both forms that Section 9 gives. The parts 1, 6 and 9 are not counted one by one here; `ExampleS3.example_Theta` has the fibres with 1, 6 and 3·3 points.
That the elements form a group isomorphic to `S_3` is `ExampleS3.example_U`. The other sentences of Example 2.1 are `example_Theta`, `example_roots`, `example_labels`, `example_rotation` and `SThree.example_bijection`. -/
theorem plane_example :
    (∀ i, (planeMap i).IsHomogeneous 4) ∧
    (∀ z w : ℂ, value planeMap ![z, w] = ![z ^ 4 + 3 * z * w ^ 3, w ^ 4 + 3 * z ^ 3 * w]) ∧
    (∀ (j : ℤ) (z w z' w' : ℂ), value planeMap ![z, w] = ![z', w'] →
      value planeMap ![zeta ^ j * z, zeta ^ (-j) * w] = ![zeta ^ j * z', zeta ^ (-j) * w']) ∧
    (∀ (l : ℤ) (z w z' w' : ℂ), value planeMap ![z, w] = ![z', w'] →
      value planeMap ![zeta ^ (-l) * w, zeta ^ l * z] = ![zeta ^ (-l) * w', zeta ^ l * z']) ∧
    (∀ x : Fin 2 → ℂ, value planeMap x = 0 ↔ x = 0) ∧
    Fixed planeMap = {![0, 0]} ∪ {x | ∃ i : ℤ, x = ![zeta ^ i, 0] ∨ x = ![0, zeta ^ i]} ∪ {x | ∃ i j : ℤ, x = ![alpha * zeta ^ i, alpha * zeta ^ j]} ∧
    (Fixed planeMap).ncard = 16 ∧
    ∀ x ∈ Fixed planeMap, mult planeMap x = 1 ∧
      ∀ u : Fin 2 → ℂ, (Matrix.of fun i j => eval x (pderiv j (planeMap i))) *ᵥ u = u → u = 0 := by
  have inv : ∀ j : ℤ, zeta ^ j * zeta ^ (-j) = 1 := fun j => by rw [← zpow_add₀ zeta_ne, add_neg_cancel, _root_.zpow_zero]
  refine ⟨planeMap_hom, planeMap_value, fun j z w z' w' h => ?_, fun l z w z' w' h => ?_, fun x => ⟨fun h => planeMap_zeros x (congrFun h), ?_⟩, ?_, planeMap_card, fun x hx => ⟨?_, planeMap_simple x hx⟩⟩
  · rw [planeMap_value] at h ⊢
    have h1 : z ^ 4 + 3 * z * w ^ 3 = z' := congrFun h 0
    have h2 : w ^ 4 + 3 * z ^ 3 * w = w' := congrFun h 1
    have a := zeta_zpow j; have b := zeta_zpow (-j)
    rw [← h1, ← h2]
    funext i; fin_cases i
    · change (zeta ^ j * z) ^ 4 + 3 * (zeta ^ j * z) * (zeta ^ (-j) * w) ^ 3 = zeta ^ j * (z ^ 4 + 3 * z * w ^ 3)
      linear_combination zeta ^ j * z ^ 4 * a + 3 * zeta ^ j * z * w ^ 3 * b
    · change (zeta ^ (-j) * w) ^ 4 + 3 * (zeta ^ j * z) ^ 3 * (zeta ^ (-j) * w) = zeta ^ (-j) * (w ^ 4 + 3 * z ^ 3 * w)
      linear_combination zeta ^ (-j) * w ^ 4 * b + 3 * zeta ^ (-j) * z ^ 3 * w * a
  · rw [planeMap_value] at h ⊢
    have h1 : z ^ 4 + 3 * z * w ^ 3 = z' := congrFun h 0
    have h2 : w ^ 4 + 3 * z ^ 3 * w = w' := congrFun h 1
    have a := zeta_zpow l; have b := zeta_zpow (-l)
    rw [← h1, ← h2]
    funext i; fin_cases i
    · change (zeta ^ (-l) * w) ^ 4 + 3 * (zeta ^ (-l) * w) * (zeta ^ l * z) ^ 3 = zeta ^ (-l) * (w ^ 4 + 3 * z ^ 3 * w)
      linear_combination zeta ^ (-l) * w ^ 4 * b + 3 * zeta ^ (-l) * w * z ^ 3 * a
    · change (zeta ^ l * z) ^ 4 + 3 * (zeta ^ (-l) * w) ^ 3 * (zeta ^ l * z) = zeta ^ l * (z ^ 4 + 3 * z * w ^ 3)
      linear_combination zeta ^ l * z ^ 4 * a + 3 * zeta ^ l * z * w ^ 3 * b
  · rintro rfl
    funext i; fin_cases i <;> simp [value, planeMap]
  · ext x
    obtain ⟨z, w, rfl⟩ : ∃ z w, x = ![z, w] := ⟨x 0, x 1, by funext i; fin_cases i <;> rfl⟩
    have ext2 : ∀ a b : ℂ, ![z, w] = ![a, b] ↔ z = a ∧ w = b := fun a b => ⟨fun h => ⟨congrFun h 0, congrFun h 1⟩, fun h => by rw [h.1, h.2]⟩
    rw [planeMap_cases]
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, ext2]
    constructor
    · rintro (h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩)
      · exact Or.inl (Or.inl h)
      · obtain ⟨i, hi⟩ := cube_root h; exact Or.inl (Or.inr ⟨i, Or.inl ⟨hi, h'⟩⟩)
      · obtain ⟨i, hi⟩ := cube_root h'; exact Or.inl (Or.inr ⟨i, Or.inr ⟨h, hi⟩⟩)
      · obtain ⟨i, hi⟩ := quarter h; obtain ⟨j, hj⟩ := quarter h'
        exact Or.inr ⟨i, j, hi, hj⟩
    · rintro ((h | ⟨i, ⟨rfl, h⟩ | ⟨h, rfl⟩⟩) | ⟨i, j, rfl, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨zeta_zpow i, h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h, zeta_zpow i⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by rw [mul_pow, zeta_zpow, alpha_cube, mul_one], by rw [mul_pow, zeta_zpow, alpha_cube, mul_one]⟩))
  · have := (PARKDEGEN.quot_finrank (by norm_num) planeMap_hom planeMap_zeros).1
    exact (PARKDEGEN.mult_eq_one_iff hx).mpr (planeMap_simple x hx)

open ComplexParking ComplexParking.Printed ComplexParking.PLP8 in
/-- **"So `Θ` is a system" (Example 2.1), for the group as a group of matrices; and it is reduced.**
HAND PROOF. By `ExampleS3.example_U` the elements of `Dih 3` are the rotations and the reflections `s_l` of the print. So the map commutes with the group, by `plane_example`. The other clauses are in `plane_example`.
FIDELITY. `Dih 3` is the group of the matrices `diag(a, b)` and `antidiag(b, a)` with `a b = 1`, `a^3 = 1`. `IsSystem W D T` says: homogeneous of degree `D`, commutes with `W`, only zero `0`. Here `D = 4 = k h + 1` with `k = 1`, `h = 3`.
`Reduced` says that `1` is not an eigenvalue of the differential at a fixed point. No difference from the print. -/
theorem plane_system : StrongParking.Challenge.IsSystem (Dih 3) 4 planeMap ∧ Reduced planeMap := by
  refine ⟨⟨⟨planeMap_hom, fun g x => ?_⟩, planeMap_zeros⟩, planeMap_simple⟩
  obtain ⟨z, w, rfl⟩ : ∃ z w, x = ![z, w] := ⟨x 0, x 1, by funext i; fin_cases i <;> rfl⟩
  obtain ⟨-, -, r1, r2, -⟩ := plane_example
  change value planeMap ((g.1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![z, w]) = (g.1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ value planeMap ![z, w]
  rcases (ExampleS3.example_U.1 g.1).mp g.2 with ⟨j, h⟩ | ⟨l, h⟩
  · rw [planeMap_value, h, h, zeta_eq.symm]; exact r1 j _ _ _ _ (planeMap_value z w)
  · rw [planeMap_value, h, h, zeta_eq.symm]; exact r2 l _ _ _ _ (planeMap_value z w)

/-! ## The map of Section 9 -/
section branches
variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}

/-- `T_t = (1 - t) T + t T'`. -/
noncomputable def between (T T' : Fin n → MvPolynomial (Fin n) ℂ) (t : ℝ) : Fin n → MvPolynomial (Fin n) ℂ := (1 - (t : ℂ)) • T + (t : ℂ) • T'

/-- `Φ` is a map of the proof in Section 9, for `k = m + 1`, from the system `T` and the reduced system `T'`: `T_t` is a reduced system for `0 < t ≤ a`;
`b y` is the branch on `(0, a]` of the fixed point `y` of `T_a`; `f` is an isomorphism from the fixed points of `T_a` to the parking functions; and
`Φ (f y)` is the limit of `b y t` for `t → 0`, `t > 0`. -/
def IsBranchLimit (c : W) (m : ℕ) (T T' : Fin n → MvPolynomial (Fin n) ℂ) (Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ) : Prop :=
  (IsRealSystem W ((m + 1) * orderOf c + 1) T' ∧ Reduced T') ∧
  ∃ (a : ℝ) (b : (Fin n → ℂ) → ℝ → Fin n → ℂ) (f : (Fin n → ℂ) → Set W × (Fin (m + 2) → W)),
    0 < a ∧ (∀ t ∈ Set.Ioc 0 a, IsRealSystem W ((m + 1) * orderOf c + 1) (between T T' t) ∧ Reduced (between T T' t)) ∧
    (∀ y ∈ Fixed (between T T' a), b y a = y ∧ ContinuousOn (b y) (Set.Ioc 0 a) ∧ ∀ t ∈ Set.Ioc 0 a, b y t ∈ Fixed (between T T' t)) ∧
    Set.BijOn f (Fixed (between T T' a)) (parkingFunctions W c (m + 1)) ∧
    (∀ w : W, ∀ y ∈ Fixed (between T T' a), f (realMat W w *ᵥ y) = leftAct w (f y)) ∧
    (∀ y ∈ Fixed (between T T' a), f (omega c m • y) = rot c (f y)) ∧
    ∀ y ∈ Fixed (between T T' a), Tendsto (b y) (𝓝[>] 0) (𝓝 (Φ (f y)))

open P6R95 (cx)

/-- HAND PROOF. The matrices of `W` are the elements of `cx W`. FIDELITY. A help lemma: the two forms of "system" are the same. -/
theorem system_iff {D : ℕ} {T : Fin n → MvPolynomial (Fin n) ℂ} : IsRealSystem W D T ↔ PARKDEGEN.IsSystem (cx W) D T := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, fun w x => ?_⟩, h3⟩
    obtain ⟨w, rfl⟩ := (cxEquiv W).surjective w
    exact funext fun i => h2 w x i
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, fun w x i => congrFun (h2 (cxEquiv W w) x) i⟩, h3⟩

/-- HAND PROOF. As `system_iff`; `1` is not an eigenvalue of `dT(x)` if and only if `det(dT(x) - 1) ≠ 0`. FIDELITY. A help lemma. -/
theorem good_iff {D : ℕ} {T : Fin n → MvPolynomial (Fin n) ℂ} : ComplexParking.IsGoodMap (cx W) D T ↔ IsRealSystem W D T ∧ Reduced T := by
  constructor
  · intro H
    have h : (⟨T, H.hom, H.equiv⟩ : PARKDEGEN.EqMaps (cx W) D) ∈ PARKDEGEN.RedSys (cx W) D := (PARKDEGEN.mem_redSys _).mpr H
    exact ⟨system_iff.mpr h.1, h.2⟩
  · rintro ⟨h1, h2⟩
    exact (PARKDEGEN.mem_redSys ⟨T, (system_iff.mp h1).1⟩).mp ⟨system_iff.mp h1, h2⟩

/-- HAND PROOF. The order of `c` is at least 1. FIDELITY. A help lemma: `k h + 1 ≥ 2`. -/
theorem degree_two (hW : IsRealReflectionGroup W) (c : W) (m : ℕ) : 2 ≤ (m + 1) * orderOf c + 1 :=
  PARKDEGEN.deg_two (HXP6R95Aux.order_pos (Solution.realGroup_of (group_of hW)) c) m

/-- **The branches at the parameter `t` are the fixed points of `T_t`, each one once.**
HAND PROOF. If two branches meet at one parameter, they are equal on `(0, a]` (uniqueness of the lifts of a path to a covering, `ConstructedMaps.branch_unique`), so their end points at `a` are equal. So `y ↦ b y t` is injective into the fixed points of `T_t`.
By Bezout `T_a` and `T_t` have the same number `D^n` of fixed points, so the map is bijective.
FIDELITY. Printed: "They contain all fixed points, because their number is already the full one." The same statement, for each parameter. -/
theorem branch_bij {D : ℕ} (hD : 2 ≤ D) {T T' : Fin n → MvPolynomial (Fin n) ℂ} (hT : IsRealSystem W D T) (hT' : IsRealSystem W D T') {a : ℝ} (ha : 0 < a)
    (hred : ∀ t ∈ Set.Ioc 0 a, IsRealSystem W D (between T T' t) ∧ Reduced (between T T' t)) {b : (Fin n → ℂ) → ℝ → Fin n → ℂ}
    (hb : ∀ y ∈ Fixed (between T T' a), b y a = y ∧ ContinuousOn (b y) (Set.Ioc 0 a) ∧ ∀ t ∈ Set.Ioc 0 a, b y t ∈ Fixed (between T T' t))
    {t : ℝ} (ht : t ∈ Set.Ioc 0 a) : Set.BijOn (fun y => b y t) (Fixed (between T T' a)) (Fixed (between T T' t)) := by
  let S : PARKDEGEN.EqMaps (cx W) D := ⟨T, (system_iff.mp hT).1⟩
  let S' : PARKDEGEN.EqMaps (cx W) D := ⟨T', (system_iff.mp hT').1⟩
  have hv : ∀ t, (ConstructedMaps.seg S S' t).1 = between T T' t := fun t => ConstructedMaps.seg_val S S' t
  have hr : ∀ t ∈ Set.Ioc 0 a, ConstructedMaps.seg S S' t ∈ PARKDEGEN.RedSys (cx W) D := fun t ht =>
    (PARKDEGEN.mem_redSys _).mpr (by rw [hv]; exact good_iff.mpr (hred t ht))
  have haI : a ∈ Set.Ioc 0 a := ⟨ha, le_rfl⟩
  have hmaps : Set.MapsTo (fun y => b y t) (Fixed (between T T' a)) (Fixed (between T T' t)) := fun y hy => (hb y hy).2.2 t ht
  have hinj : Set.InjOn (fun y => b y t) (Fixed (between T T' a)) := fun x hx y hy hxy => by
    have := ConstructedMaps.branch_unique hD hr (hb x hx).2.1 (hb y hy).2.1 (fun t ht => by rw [hv]; exact (hb x hx).2.2 t ht)
      (fun t ht => by rw [hv]; exact (hb y hy).2.2 t ht) ht hxy a haI
    rwa [(hb x hx).1, (hb y hy).1] at this
  refine ⟨hmaps, hinj, ?_⟩
  obtain ⟨-, c1⟩ := GapCovering.card_fixed hD ⟨_, hr a haI⟩
  obtain ⟨f2, c2⟩ := GapCovering.card_fixed hD ⟨_, hr t ht⟩
  change (Fixed (ConstructedMaps.seg S S' a).1).ncard = _ at c1
  change (Fixed (ConstructedMaps.seg S S' t).1).ncard = _ at c2
  change (Fixed (ConstructedMaps.seg S S' t).1).Finite at f2
  rw [hv] at c1 c2 f2
  exact (Set.eq_of_subset_of_ncard_le hmaps.image_subset (by rw [hinj.ncard_image, c1, c2]) f2).symm.subset

/-- **Theorem 1.2 (2), the numbers of the fibres, for each map of the proof in Section 9.**
HAND PROOF. For `0 < t ≤ a` the rule `f(y) ↦ b y t` is a bijection from the parking functions to the fixed points of `T_t` (`branch_bij`), and for `t → 0` the values go to `Φ(f(y))`. So the number of the parking functions `p` with `Φ(p) = v` is the number of the simple fixed points of
`T_t` that go to `v`, and this is the multiplicity of `v` for `T` (conservation of the number, `PLF1.marks_general` for the empty set of operations).
FIDELITY. Printed: "`Φ_0` is `G`-equivariant with fibre sizes `mult(x) ≥ 1`. Set `Φ = Φ_0 ∘ f^{-1}`". Here `f` goes from the fixed points to the parking functions, as in the print. Only the sizes of the fibres are stated; `theorem_1_2` has the other properties for some map `Φ`. -/
theorem branch_count (hW : IsRealReflectionGroup W) (m : ℕ) {T T' : Fin n → MvPolynomial (Fin n) ℂ} (hT : IsRealSystem W ((m + 1) * orderOf c + 1) T)
    {Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ} (H : IsBranchLimit c m T T' Φ) {v : Fin n → ℂ} (hv : v ∈ Fixed T) :
    {p | p ∈ parkingFunctions W c (m + 1) ∧ Φ p = v}.ncard = mult T v := by
  classical
  obtain ⟨hT', a, b, f, ha, hred, hb, hf, -, -, hlim⟩ := H
  have hD := degree_two hW c m
  let e : Set W × (Fin (m + 2) → W) → Fin n → ℂ := Function.invFunOn f (Fixed (between T T' a))
  have he1 : ∀ x ∈ Fixed (between T T' a), e (f x) = x := fun x hx => hf.injOn.leftInvOn_invFunOn hx
  have he2 : Set.BijOn e (parkingFunctions W c (m + 1)) (Fixed (between T T' a)) := by
    refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_, fun x hx => ⟨f x, hf.mapsTo hx, he1 x hx⟩⟩
    · obtain ⟨x, hx, rfl⟩ := hf.surjOn hp; rwa [he1 x hx]
    · obtain ⟨x, hx, rfl⟩ := hf.surjOn hp; obtain ⟨y, hy, rfl⟩ := hf.surjOn hq
      rw [he1 x hx, he1 y hy] at hpq; rw [hpq]
  have hI : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioc 0 a := Ioc_mem_nhdsGT ha
  have hΦ : PLF1.IsLimitMap (parkingFunctions W c (m + 1)) (fun (_ : Empty) p => p) (fun _ => 1) T T' Φ := by
    refine ⟨Filter.map (fun t : ℝ => (t : ℂ)) (𝓝[>] 0), fun t p => b (e p) t.re, inferInstance, ?_, ?_, ?_⟩
    · refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.mem_of_superset self_mem_nhdsWithin fun t ht => ?_⟩
      · have := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        simpa using this
      · exact Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
    · refine Filter.eventually_map.mpr (hI.mono fun t ht => ⟨?_, fun k => k.elim⟩)
      rw [← ConstructedMaps.line_eq]
      exact (branch_bij hD hT hT'.1 ha hred hb ht).comp he2
    · intro p hp
      obtain ⟨x, hx, rfl⟩ := hf.surjOn hp
      refine Filter.tendsto_map'_iff.mpr ?_
      change Filter.Tendsto (fun t : ℝ => b (e (f x)) t) _ _
      rw [he1 x hx]
      exact hlim x hx
  have hBA : PLF1.IsCoord (⊤ : Submodule ℂ (Fin n → ℂ)) (1 : Matrix (Fin n) (Fin n) ℂ) 1 :=
    ⟨by rw [one_mul], fun x => ⟨fun _ => ⟨x, one_mulVec x⟩, fun _ => trivial⟩⟩
  have h := PLF1.marks_general hD (system_iff.mp hT).1.1 (system_iff.mp hT'.1).1.1 hT.2 (fun k => k.elim)
    ((PLF1.line_red hD (system_iff.mp hT) (good_iff.mpr hT')).mono fun t ht => ⟨ht.zero, ht.simple⟩) hΦ ∅ (E := ⊤)
    (fun x => ⟨fun _ k => k.elim, fun _ => trivial⟩) (fun _ _ => trivial) (fun _ _ => trivial) hBA hv trivial
  rw [PLF1.resT_one, one_mulVec] at h
  refine Eq.trans (congrArg Set.ncard (Set.ext fun p => ?_)) h
  exact ⟨fun h => ⟨h.1, h.2, fun k => k.elim⟩, fun h => ⟨h.1, h.2.1⟩⟩

/-- **The construction in the proof of Section 9 can be carried out for each reduced system `T'`.**
HAND PROOF. All complex `t ≠ 0` near `0` give reduced systems `T_t`, so there is an interval `(0, a]`. Theorem 1.1 (2) for the reduced system `T_a` gives the isomorphism `f`. Each fixed point of `T_a` has a branch on `(0, a]` (lift of a path to a covering), and each branch has a limit for `t → 0`,
because the fixed points stay bounded and all limit points are in the finite set of the fixed points of `T`. Let `Φ(f(y))` be the limit of the branch of `y`.
FIDELITY. Printed: "This gives continuous branches [...] each branch stays in one ball by connectedness and converges to its centre". It shows that the hypothesis `IsBranchLimit` of the other theorems can be satisfied. -/
theorem branch_exists (hW : IsRealReflectionGroup W) (hc : IsCoxeterElement W c) (m : ℕ) {T T' : Fin n → MvPolynomial (Fin n) ℂ}
    (hT : IsRealSystem W ((m + 1) * orderOf c + 1) T) (hT' : IsRealSystem W ((m + 1) * orderOf c + 1) T') (hr : Reduced T') :
    ∃ Φ, IsBranchLimit c m T T' Φ := by
  classical
  have hD := degree_two hW c m
  obtain ⟨a, ha, h⟩ := ConstructedMaps.interval_exists (HXP6R95Aux.order_pos (Solution.realGroup_of (group_of hW)) c) (system_iff.mp hT) (good_iff.mpr ⟨hT', hr⟩)
  have hred : ∀ t ∈ Set.Ioc 0 a, IsRealSystem W ((m + 1) * orderOf c + 1) (between T T' t) ∧ Reduced (between T T' t) := fun t ht => good_iff.mp (h t ht)
  have haI : a ∈ Set.Ioc 0 a := ⟨ha, le_rfl⟩
  obtain ⟨f, f1, f2, f3⟩ := (theorem_1_1 hW hc m).2.1 _ (hred a haI).1 (hred a haI).2
  let S : PARKDEGEN.EqMaps (cx W) ((m + 1) * orderOf c + 1) := ⟨T, (system_iff.mp hT).1⟩
  let S' : PARKDEGEN.EqMaps (cx W) ((m + 1) * orderOf c + 1) := ⟨T', (system_iff.mp hT').1⟩
  have hv : ∀ t, (ConstructedMaps.seg S S' t).1 = between T T' t := fun t => ConstructedMaps.seg_val S S' t
  have hrS : ∀ t ∈ Set.Ioc 0 a, ConstructedMaps.seg S S' t ∈ PARKDEGEN.RedSys (cx W) ((m + 1) * orderOf c + 1) := fun t ht =>
    (PARKDEGEN.mem_redSys _).mpr (by rw [hv]; exact h t ht)
  have hex : ∀ y ∈ Fixed (between T T' a), ∃ β : ℝ → Fin n → ℂ, ContinuousOn β (Set.Ioc 0 a) ∧
      (∀ t ∈ Set.Ioc 0 a, β t ∈ ComplexParking.VT (ConstructedMaps.seg S S' t).1) ∧ β a = y := fun y hy =>
    ConstructedMaps.branch_exists hD ha hrS (by rw [hv]; exact hy)
  choose! b hb1 hb2 hb3 using hex
  have hl : ∀ y ∈ Fixed (between T T' a), ∃ z : Fin n → ℂ, Tendsto (b y) (𝓝[>] 0) (𝓝 z) := fun y hy => by
    obtain ⟨z, -, hz⟩ := ConstructedMaps.branch_limit hD (T := S) (system_iff.mp hT) ha (hb1 y hy) (hb2 y hy)
    exact ⟨z, hz⟩
  choose! z hz using hl
  refine ⟨fun p => z (Function.invFunOn f (Fixed (between T T' a)) p), ⟨hT', hr⟩, a, b, f, ha, hred, fun y hy => ⟨hb3 y hy, hb1 y hy, fun t ht => ?_⟩, f1,
    fun w y hy => (f2 w y hy).2, fun y hy => (f3 y hy).2, fun y hy => ?_⟩
  · have := hb2 y hy t ht; rw [hv] at this; exact this
  · have h9 : Function.invFunOn f (Fixed (between T T' a)) (f y) = y := f1.injOn.leftInvOn_invFunOn hy
    change Tendsto (b y) _ (𝓝 (z (Function.invFunOn f (Fixed (between T T' a)) (f y))))
    rw [h9]; exact hz y hy

end branches

/-- The points `(±s, ±s, ±s)` with `3 s^4 = 1`. -/
def signPoints : Set (Fin 3 → ℂ) := {v | ∃ s : ℂ, 3 * s ^ 4 = 1 ∧ ∀ i, v i = s ∨ v i = -s}

/-- HAND PROOF. Put `X = x^2`, `Y = y^2`, `Z = z^2`. A fixed point with `x y z ≠ 0` has `X = Y = Z` and `3 X^2 = 1` (Example 2.2), so with `s = x` the coordinates are `±s` and `3 s^4 = 1`. The converse is a substitution.
FIDELITY. The 16 points are the fixed points with no coordinate `0`. -/
theorem signPoints_iff (v : Fin 3 → ℂ) : v ∈ signPoints ↔ v ∈ Fixed exampleMap ∧ ∀ i, v i ≠ 0 := by
  constructor
  · rintro ⟨s, hs, h⟩
    have s0 : s ≠ 0 := by rintro rfl; norm_num at hs
    have h0 : ∀ i, v i ≠ 0 := fun i => by rcases h i with h | h <;> rw [h]; exacts [s0, neg_ne_zero.mpr s0]
    have h2 : ∀ i, v i ^ 2 = s ^ 2 := fun i => by rcases h i with h | h <;> rw [h]; ring
    refine ⟨(ExampleS4.fixed_ne h0).mpr ⟨?_, by rw [h2, h2], by rw [h2, h2]⟩, h0⟩
    linear_combination hs + 3 * (v 0 ^ 2 + s ^ 2) * h2 0
  · rintro ⟨h1, h0⟩
    obtain ⟨a, b, c⟩ := (ExampleS4.fixed_ne h0).mp h1
    refine ⟨v 0, a, fun i => ?_⟩
    fin_cases i
    · exact Or.inl rfl
    · exact sq_eq_sq_iff_eq_or_eq_neg.mp b
    · exact sq_eq_sq_iff_eq_or_eq_neg.mp c

/-- **The last sentence of Section 9.** For `S_4` and `T(x,y,z) = (x^5 + 2xy^2z^2, y^5 + 2yx^2z^2, z^5 + 2zx^2y^2)` each map `Φ` of the proof in Section 9 sends four parking functions to each of the 16 points `(±s, ±s, ±s)`, `3 s^4 = 1`, and it is one to one over the other 61 fixed points.

HAND PROOF. By `branch_count` the number of the parking functions over a fixed point is its multiplicity. By Example 2.2 the 16 points `(±s, ±s, ±s)` are the fixed points with no coordinate `0`, and they have the multiplicity 4. The other fixed points have a coordinate `0`.
There `dT` is diagonal with entries in `{0, 2, -2, 5}`, so they are simple. There are `48 + 12 + 1 = 61` of them. Over a point of multiplicity 1 there is exactly one parking function. Check of the sum: `16 · 4 + 61 = 125 = 5^3`, the number of all parking functions.
A map `Φ` exists by `branch_exists` and Theorem 1.1 (1).

FIDELITY. The printed text: "The map `Φ` depends on the choice of `T^red`, of `t_0` and of the isomorphism `f`. For `W = S_4` and the system (1.3) it sends four parking functions to each of the `16` points `(±s, ±s, ±s)` with `3s^4 = 1`, and it is one to one over the other `61` points."
The Lean statement in words: let `W` be the group of the permutations and the even sign changes of the coordinates of `ℝ^3`, `c` a Coxeter element, `k = 1`. There are a reduced system `T'` and a map `Φ` of the construction. For every such `T'` and `Φ`, with every choice of `t_0` (here `a`), of the branches and of `f`:
the points `(±s, ±s, ±s)` with `3 s^4 = 1` are fixed points of `T`, there are 16 of them, and exactly four parking functions `p` have `Φ(p) = v` for each of them; there are 61 other fixed points, and for each of them there is exactly one parking function `p` with `Φ(p) = v`.
Differences: "one to one over the other points" is stated as "exactly one parking function over each of them", which contains that each of them is a value of `Φ`. That `W` is `S_4` is in `example_2_2`. No other difference. -/
theorem four_and_one {c : evenSignedPermutations} (hc : IsCoxeterElement evenSignedPermutations c) :
    (∃ T' Φ, IsBranchLimit c 0 exampleMap T' Φ) ∧
    ∀ T' Φ, IsBranchLimit c 0 exampleMap T' Φ →
      signPoints ⊆ Fixed exampleMap ∧ signPoints.ncard = 16 ∧
      (∀ v ∈ signPoints, {p | p ∈ parkingFunctions evenSignedPermutations c 1 ∧ Φ p = v}.ncard = 4) ∧
      (Fixed exampleMap \ signPoints).ncard = 61 ∧
      ∀ v ∈ Fixed exampleMap \ signPoints, ∃! p, p ∈ parkingFunctions evenSignedPermutations c 1 ∧ Φ p = v := by
  obtain ⟨hW, -, -, hcox, hsys, -⟩ := example_2_2
  have hT : IsRealSystem evenSignedPermutations ((0 + 1) * orderOf c + 1) exampleMap := by rw [(hcox c hc).1]; exact hsys
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, n16, -, -, -, -, -, -, -, -, -, -, -, n61, -⟩ := ExampleS4.example_rank_three
  refine ⟨?_, fun T' Φ H => ⟨fun v hv => ((signPoints_iff v).mp hv).1, ?_, fun v hv => ?_, ?_, fun v hv => ?_⟩⟩
  · obtain ⟨T', h1, h2⟩ := (theorem_1_1 hW hc 0).1
    obtain ⟨Φ, hΦ⟩ := branch_exists hW hc 0 hT h1 h2
    exact ⟨T', Φ, hΦ⟩
  · rw [← n16]; exact congrArg Set.ncard (Set.ext signPoints_iff)
  · obtain ⟨h1, h2⟩ := (signPoints_iff v).mp hv
    exact (branch_count hW 0 hT H h1).trans ((ExampleS4.mults h1).2 h2)
  · rw [← n61]
    refine congrArg Set.ncard (Set.ext fun v => ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, fun h1 => ?_⟩⟩)
    · by_contra h0; exact h.2 ((signPoints_iff v).mpr ⟨h.1, fun i hi => h0 ⟨i, hi⟩⟩)
    · obtain ⟨i, hi⟩ := h.2; exact ((signPoints_iff v).mp h1).2 i hi
  · have h0 : ∃ i, v i = 0 := by
      by_contra h0; exact hv.2 ((signPoints_iff v).mpr ⟨hv.1, fun i hi => h0 ⟨i, hi⟩⟩)
    obtain ⟨p, hp⟩ := Set.ncard_eq_one.mp ((branch_count hW 0 hT H hv.1).trans ((ExampleS4.mults hv.1).1 h0))
    have hm : p ∈ {p | p ∈ parkingFunctions evenSignedPermutations c 1 ∧ Φ p = v} := by
      rw [show {p | p ∈ parkingFunctions evenSignedPermutations c 1 ∧ Φ p = v} = {p} from hp]; rfl
    refine ⟨p, hm, fun q hq => ?_⟩
    have : q ∈ ({p} : Set _) := by rw [← hp]; exact hq
    exact this

end StrongParking.ShortPaper.TwoExamples
