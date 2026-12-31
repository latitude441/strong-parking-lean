/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.GramGroups

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Degrees and the condition (D) for three groups that are given by one matrix each

## Hand proof

Let w be a primitive third root of unity, r a primitive h-th root of unity with r^(h/3) = w (module GramDegree), s = 1/r. Then s^(h/2) = -1 and s^(2h/3) = w. C is the product of the generators, and its characteristic polynomial p has coefficients in Z[w].

1. h = 30. (X + w) p = X^5 + w^2. The numbers s^11, s^17, s^23, s^29 have the fifth power s^55 = -w^2 and are not -w = s^5. So they are the four zeros of p.
2. h = 42. (X - (1 + w)) p = X^7 - (1 + w). The numbers s^5, s^11, s^17, s^23, s^29, s^41 have the seventh power s^35 = 1 + w and are not s^35. So they are the six zeros of p.
3. h = 18. p = (X^3 - (1 + w)) (X + 1) (X + w). The cubes of s^5, s^11, s^17 are s^15 = 1 + w, and s^9 = -1, s^3 = -w.
So the zeros are the s^(e - 1) for the degrees e, and s^(h - 1) = r.
4. No mirror. phi(30) = 8 = 2 * 4 and phi(42) = 12 = 2 * 6, so orth_of_degree applies for h = 30 and h = 42. For h = 18 we have phi(18) = 6 = 2 * 3 and r^3 = 1 + w, so v = K T (1, r, r^2), and orth_of_extra applies with d = 3.
The checks of the module GramGroups give the other hypotheses of of_checks.

## Fidelity statement

* M32 w, M33 w, M34 w are explicit matrices A of size 4, 5, 6. grp A is the group that the n matrices of the maps x -> x - (A_i x) e_i generate, A_i the row i of A. The entries are A_ij = (1 - z) H_ij / H_ii, H the Gram matrix of the module GramGroups, z = w for M32 (reflections of order 3) and z = -1 for M33 and M34 (order 2).
* duality32 : for each primitive third root of unity w the group grp (M32 w) is a finite irreducible group that its reflections generate (IsCRG), it satisfies (D) for h = 30 (IsDuality: basic invariants of degrees d_i and basic fields of codegrees d*_i with d_i + d*_i = 30), and its degrees are 12, 18, 24, 30 (IsDegrees).
* duality33 : the same for grp (M33 w), h = 18, degrees 4, 6, 10, 12, 18. duality34 : the same for grp (M34 w), h = 42, degrees 6, 12, 18, 24, 30, 42.
* There is no other hypothesis, and no published theorem is used.
* The link with the printed table is not a statement of this file. The printed G_32, G_33, G_34 are entries of the table of Shephard and Todd. To identify them with these groups one of two facts is enough: an invertible matrix that carries the generators of the table to reflections that generate this group;
or the classification of the finite irreducible reflection groups, with the table of their degrees: in rank 4, 5, 6 only G_32, G_33, G_34 have these degrees.
-/

set_option autoImplicit false

namespace StrongParking.GramDuality

open Matrix
open StrongParking.GramCheck StrongParking.GramDegree StrongParking.GramGroups
open StrongParking.GramGroup (grp)
open ComplexParking (IsCRG IsDuality IsDegrees)

theorem half {s : ℂ} {j : ℕ} (hj : 0 < j) (h : IsPrimitiveRoot s (2 * j)) : s ^ j = -1 := by
  have h1 : (s ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm j 2]; exact h.pow_eq_one
  rcases eq_or_eq_neg_of_sq_eq_sq (s ^ j) 1 (by rw [h1, one_pow]) with h2 | h2
  · exact absurd h2 (h.pow_ne_one_of_pos_of_lt hj.ne' (by omega))
  · exact h2

theorem sum_zero {ω : ℂ} (hω : IsPrimitiveRoot ω 3) : 1 + ω + ω ^ 2 = 0 := by
  have := hω.geom_sum_eq_zero (by norm_num); simpa [Finset.sum_range_succ] using this

/-- The matrix `A` of the generators `x ↦ x - (A_i x) e_i` for the case with the name G_32. -/
def M32 (ω : ℂ) : Matrix (Fin 4) (Fin 4) ℂ := !![1 - ω, -1 - ω, 0, 0; 1 + ω, 1 - ω, 1 + ω, 0; 0, -1 - ω, 1 - ω, -1 - ω; 0, 0, 1 + ω, 1 - ω]

theorem M32_eq {ω : ℂ} (hs : 1 + ω + ω ^ 2 = 0) : cm hs A32 = M32 ω := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cm, A32, M32, emb_apply, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat] <;> ring1

/-- The matrix `A` of the generators `x ↦ x - (A_i x) e_i` for the case with the name G_33. -/
def M33 (ω : ℂ) : Matrix (Fin 5) (Fin 5) ℂ := !![2, -1, 0, 0, 0; -1, 2, -1, -1, 0; 0, -1, 2, 1 + ω, -1 - ω; 0, -1, -ω, 2, 0; 0, 0, ω, 0, 2]

theorem M33_eq {ω : ℂ} (hs : 1 + ω + ω ^ 2 = 0) : cm hs A33 = M33 ω := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cm, A33, M33, emb_apply, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat] <;> ring1

/-- The matrix `A` of the generators `x ↦ x - (A_i x) e_i` for the case with the name G_34. -/
def M34 (ω : ℂ) : Matrix (Fin 6) (Fin 6) ℂ := !![2, -1, 0, 0, 0, 0; -1, 2, -1, -1, 0, 0; 0, -1, 2, 1 + ω, -1 - ω, 0; 0, -1, -ω, 2, 0, 0; 0, 0, ω, 0, 2, 1 + ω; 0, 0, 0, 0, -ω, 2]

theorem M34_eq {ω : ℂ} (hs : 1 + ω + ω ^ 2 = 0) : cm hs A34 = M34 ω := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cm, A34, M34, emb_apply, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat] <;> ring1

/-- **The case G_32.** The group of the matrix `M32 ω` is a finite irreducible reflection group, satisfies (D) for `h = 30`, and has the degrees 12, 18, 24, 30. Hand proof and fidelity: see the head of this module. -/
theorem duality32 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) : IsCRG (grp (M32 ω)) ∧ IsDuality (grp (M32 ω)) 30 ∧ IsDegrees (grp (M32 ω)) ![12, 18, 24, 30] := by
  have hs := sum_zero hω
  obtain ⟨ρ, hρ, hρω⟩ := exists_rho hω (k := 10) (by norm_num)
  norm_num at hρ
  rw [← M32_eq hs]
  obtain ⟨s, hsd⟩ : ∃ s, s = ρ⁻¹ := ⟨_, rfl⟩
  have hsp : IsPrimitiveRoot s 30 := hsd ▸ hρ.inv
  have h1 : s ^ 30 = 1 := hsp.pow_eq_one
  have h2 : s ^ 15 = -1 := half (by norm_num) (by norm_num; exact hsp)
  have h3 : s ^ 29 = ρ := by
    have h4 : s * ρ = 1 := by rw [hsd]; exact inv_mul_cancel₀ (hρ.ne_zero (by norm_num))
    linear_combination (-(s ^ 29)) * h4 + ρ * h1
  have h4 : s ^ 20 = ω := by
    have h5 : s ^ 10 * ω = 1 := by rw [← hρω, hsd, ← mul_pow, inv_mul_cancel₀ (hρ.ne_zero (by norm_num)), one_pow]
    linear_combination (-(s ^ 20)) * h5 + ω * h1
  have key : ∀ j : ℕ, j < 30 → j ≠ 5 → (∃ m, 5 * j = 55 + 30 * m) → (s ^ j) ^ 4 - ω * (s ^ j) ^ 3 - (1 + ω) * (s ^ j) ^ 2 - s ^ j + ω = 0 := by
    rintro j hj hj5 ⟨m, hm⟩
    have h5 : (s ^ j) ^ 5 = -ω ^ 2 := by
      rw [← pow_mul, mul_comm j 5, hm, pow_add, pow_mul, h1, one_pow, mul_one, ← h4]; linear_combination (s ^ 40) * h2
    have h6 : s ^ j + ω ≠ 0 := fun h => hj5 (hsp.pow_inj hj (by norm_num) (by
      have h7 : s ^ 5 = -ω := by rw [← h4]; linear_combination (-(s ^ 5)) * h1 + s ^ 20 * h2
      rw [h7]; linear_combination h))
    refine (mul_eq_zero.mp (?_ : (s ^ j + ω) * _ = 0)).resolve_left h6
    linear_combination h5 - ((s ^ j) ^ 3 + (s ^ j) ^ 2) * hs
  refine of_checks hω hs checks32 good32 hρ (w := w32 ω) (w32_ne ω) (fun i => ?_) ?_ fun hv0 hv a ha _ => orth_of_degree hω hs (good_posDef hω hs good32) (by norm_num) hρ (by decide) hv0 hv a ha
  · rw [← hsd]
    fin_cases i
    · exact w32_eig hs (key 11 (by norm_num) (by norm_num) ⟨0, rfl⟩)
    · exact w32_eig hs (key 17 (by norm_num) (by norm_num) ⟨1, rfl⟩)
    · exact w32_eig hs (key 23 (by norm_num) (by norm_num) ⟨2, rfl⟩)
    · exact w32_eig hs (key 29 (by norm_num) (by norm_num) ⟨3, rfl⟩)
  · rw [← h3]; exact w32_eig hs (key 29 (by norm_num) (by norm_num) ⟨3, rfl⟩)

/-- **The case G_33.** The group of the matrix `M33 ω` is a finite irreducible reflection group, satisfies (D) for `h = 18`, and has the degrees 4, 6, 10, 12, 18. Hand proof and fidelity: see the head of this module. -/
theorem duality33 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) : IsCRG (grp (M33 ω)) ∧ IsDuality (grp (M33 ω)) 18 ∧ IsDegrees (grp (M33 ω)) ![4, 6, 10, 12, 18] := by
  have hs := sum_zero hω
  obtain ⟨ρ, hρ, hρω⟩ := exists_rho hω (k := 6) (by norm_num)
  norm_num at hρ
  rw [← M33_eq hs]
  obtain ⟨s, hsd⟩ : ∃ s, s = ρ⁻¹ := ⟨_, rfl⟩
  have hsp : IsPrimitiveRoot s 18 := hsd ▸ hρ.inv
  have h1 : s ^ 18 = 1 := hsp.pow_eq_one
  have h2 : s ^ 9 = -1 := half (by norm_num) (by norm_num; exact hsp)
  have h3 : s ^ 17 = ρ := by
    have h4 : s * ρ = 1 := by rw [hsd]; exact inv_mul_cancel₀ (hρ.ne_zero (by norm_num))
    linear_combination (-(s ^ 17)) * h4 + ρ * h1
  have h4 : s ^ 12 = ω := by
    have h5 : s ^ 6 * ω = 1 := by rw [← hρω, hsd, ← mul_pow, inv_mul_cancel₀ (hρ.ne_zero (by norm_num)), one_pow]
    linear_combination (-(s ^ 12)) * h5 + ω * h1
  have h15 : s ^ 15 = 1 + ω := by
    have h5 : ω ^ 2 = -(1 + ω) := by linear_combination hs
    have h6 : s ^ 15 = -ω ^ 2 := by rw [← h4]; linear_combination (-(s ^ 15)) * h1 + s ^ 24 * h2
    rw [h6, h5, neg_neg]
  have k0 : ∀ l : ℂ, (l ^ 3 - (1 + ω)) * (l + 1) * (l + ω) = 0 → l ^ 5 + (1 + ω) * l ^ 4 + ω * l ^ 3 - (1 + ω) * l ^ 2 - ω * l + 1 = 0 := fun l hl => by
    linear_combination hl + (l + 1) * hs
  have k1 : ∀ j : ℕ, (∃ m, 3 * j = 15 + 18 * m) → (s ^ j) ^ 3 = 1 + ω := by
    rintro j ⟨m, hm⟩
    rw [← pow_mul, mul_comm j 3, hm, pow_add, pow_mul, h1, one_pow, mul_one, h15]
  have key : ∀ j : ℕ, (∃ m, 3 * j = 15 + 18 * m) → (s ^ j) ^ 5 + (1 + ω) * (s ^ j) ^ 4 + ω * (s ^ j) ^ 3 - (1 + ω) * (s ^ j) ^ 2 - ω * s ^ j + 1 = 0 := fun j hj =>
    k0 _ (by rw [k1 j hj, sub_self, zero_mul, zero_mul])
  have hρ3 : ρ ^ 3 = 1 + ω := by rw [← h3]; exact k1 17 ⟨2, rfl⟩
  have hwT : w33 ω ρ = cm hs T33 *ᵥ fun k : Fin 3 => ρ ^ (k : ℕ) := by
    funext i
    fin_cases i <;> simp [cm, T33, w33, mulVec, dotProduct, Fin.sum_univ_succ, emb_apply, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] <;>
      first | ring1 | linear_combination hρ3 | linear_combination (ρ + (1 + ω)) * hρ3 + hs
  refine of_checks hω hs checks33 good33 hρ (w := w33 ω) (w33_ne ω) (fun i => ?_) ?_ fun _ _ a ha hN =>
    orth_of_extra hω hs (T := K33 * T33) (R := S33) (G' := G33') (by decide +kernel) (by decide +kernel) good33' (by norm_num) hρ (by decide) (by rw [hwT, cm_mul, mulVec_mulVec]) a ha hN
  · rw [← hsd]
    fin_cases i
    · exact w33_eig hs (k0 _ (by
        change (_ : ℂ) * (s ^ 3 + ω) = 0
        have h5 : s ^ 3 + ω = 0 := by rw [← h4]; linear_combination (-(s ^ 3)) * h1 + s ^ 12 * h2
        rw [h5, mul_zero]))
    · exact w33_eig hs (key 5 ⟨0, rfl⟩)
    · exact w33_eig hs (k0 _ (by
        change (_ * (s ^ 9 + 1) : ℂ) * _ = 0
        rw [h2, neg_add_cancel, mul_zero, zero_mul]))
    · exact w33_eig hs (key 11 ⟨1, rfl⟩)
    · exact w33_eig hs (key 17 ⟨2, rfl⟩)
  · rw [← h3]; exact w33_eig hs (key 17 ⟨2, rfl⟩)

/-- **The case G_34.** The group of the matrix `M34 ω` is a finite irreducible reflection group, satisfies (D) for `h = 42`, and has the degrees 6, 12, 18, 24, 30, 42. Hand proof and fidelity: see the head of this module. -/
theorem duality34 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) : IsCRG (grp (M34 ω)) ∧ IsDuality (grp (M34 ω)) 42 ∧ IsDegrees (grp (M34 ω)) ![6, 12, 18, 24, 30, 42] := by
  have hs := sum_zero hω
  obtain ⟨ρ, hρ, hρω⟩ := exists_rho hω (k := 14) (by norm_num)
  norm_num at hρ
  rw [← M34_eq hs]
  obtain ⟨s, hsd⟩ : ∃ s, s = ρ⁻¹ := ⟨_, rfl⟩
  have hsp : IsPrimitiveRoot s 42 := hsd ▸ hρ.inv
  have h1 : s ^ 42 = 1 := hsp.pow_eq_one
  have h2 : s ^ 21 = -1 := half (by norm_num) (by norm_num; exact hsp)
  have h3 : s ^ 41 = ρ := by
    have h4 : s * ρ = 1 := by rw [hsd]; exact inv_mul_cancel₀ (hρ.ne_zero (by norm_num))
    linear_combination (-(s ^ 41)) * h4 + ρ * h1
  have h4 : s ^ 28 = ω := by
    have h5 : s ^ 14 * ω = 1 := by rw [← hρω, hsd, ← mul_pow, inv_mul_cancel₀ (hρ.ne_zero (by norm_num)), one_pow]
    linear_combination (-(s ^ 28)) * h5 + ω * h1
  have h35 : s ^ 35 = 1 + ω := by
    have h5 : ω ^ 2 = -(1 + ω) := by linear_combination hs
    have h6 : s ^ 35 = -ω ^ 2 := by rw [← h4]; linear_combination (-(s ^ 35)) * h1 + s ^ 56 * h2
    rw [h6, h5, neg_neg]
  have key : ∀ j : ℕ, j < 42 → j ≠ 35 → (∃ m, 7 * j = 35 + 42 * m) → (s ^ j) ^ 6 + (1 + ω) * (s ^ j) ^ 5 + ω * (s ^ j) ^ 4 - (s ^ j) ^ 3 - (1 + ω) * (s ^ j) ^ 2 - ω * s ^ j + 1 = 0 := by
    rintro j hj hj5 ⟨m, hm⟩
    have h5 : (s ^ j) ^ 7 = 1 + ω := by
      rw [← pow_mul, mul_comm j 7, hm, pow_add, pow_mul, h1, one_pow, mul_one, h35]
    have h6 : s ^ j - (1 + ω) ≠ 0 := fun h => hj5 (hsp.pow_inj hj (by norm_num) (by rw [h35]; linear_combination h))
    refine (mul_eq_zero.mp (?_ : (s ^ j - (1 + ω)) * _ = 0)).resolve_left h6
    linear_combination h5 + (-(s ^ j) ^ 5 - (s ^ j) ^ 4 + (s ^ j) ^ 2 + s ^ j) * hs
  refine of_checks hω hs checks34 good34 hρ (w := w34 ω) (w34_ne ω) (fun i => ?_) ?_ fun hv0 hv a ha _ => orth_of_degree hω hs (good_posDef hω hs good34) (by norm_num) hρ (by decide) hv0 hv a ha
  · rw [← hsd]
    fin_cases i
    · exact w34_eig hs (key 5 (by norm_num) (by norm_num) ⟨0, rfl⟩)
    · exact w34_eig hs (key 11 (by norm_num) (by norm_num) ⟨1, rfl⟩)
    · exact w34_eig hs (key 17 (by norm_num) (by norm_num) ⟨2, rfl⟩)
    · exact w34_eig hs (key 23 (by norm_num) (by norm_num) ⟨3, rfl⟩)
    · exact w34_eig hs (key 29 (by norm_num) (by norm_num) ⟨4, rfl⟩)
    · exact w34_eig hs (key 41 (by norm_num) (by norm_num) ⟨6, rfl⟩)
  · rw [← h3]; exact w34_eig hs (key 41 (by norm_num) (by norm_num) ⟨6, rfl⟩)

end StrongParking.GramDuality
