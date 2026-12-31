/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ComplexReflection.Groups

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Regular eigenvectors from the degree of the eigenvalue, and minimal vectors modulo a prime

## Hand proof

1. Independent coordinates (coord_indep). Let c have entries in a field K, c v = r v, v not 0. The K-space S that the coordinates of v span is closed under the multiplication by r, because r v_i = sum c_ij v_j. Let v_j be not 0. If r has the degree m over K, then 1, r, .., r^(m-1) are independent over K, so the numbers r^k v_j in S are independent.
So dim S >= m >= n. S has n generators, so they are independent.

2. Regular (regular_of_degree). If w has entries in K and w v = v, then each row of w - 1 is a relation over K between the coordinates of v. By step 1 the row is 0. So w = 1.

3. Minimal vectors (minimal_mod_three). Let o be a primitive third root of unity, |1 - o|^2 = 3. Let x and y have the norm N, x - y = (1 - o) z, z in L. For k = 0, 1, 2 we have x - o^k y = (1 - o) z_k with z_k in L.
If no z_k is 0, then 3 N <= |x - o^k y|^2 = 2 N - 2 Re(o^k <x, y>) for each k. The sum over k gives 9 N <= 6 N, because 1 + o + o^2 = 0. This is false for N > 0.

## Fidelity statement

* regular_of_degree : W a group of complex matrices with entries in a subfield K of C, c in W, c v = r v, v not 0, and the minimal polynomial of r over K of degree at least n. Then w v = v only for w = 1. (If r is transcendental, the minimal polynomial is 0 in Lean, so the hypothesis forces n = 0.)
* minimal_mod_three : as in step 3, for an additive subgroup L of a complex inner product space, closed under o, with |x|^2 >= N for each x in L that is not 0. Conclusion: x = y or x = o y or x = o^2 y. No published theorem is a hypothesis. The statements name no single group.
-/

set_option autoImplicit false

namespace StrongParking.RegularFromField

open Matrix Module
open ComplexParking (mat)

variable {n : ℕ}

/-- **Independent coordinates.** Let `c` be a matrix with entries in a field `K`, `c v = ρ v` with `v ≠ 0`, and let `ρ` have a degree of at least `n` over `K`. Then the coordinates of `v` are linearly independent over `K`. -/
theorem coord_indep {K : Subfield ℂ} {c : Matrix (Fin n) (Fin n) ℂ} (hcK : ∀ i j, c i j ∈ K) {v : Fin n → ℂ} (hv : v ≠ 0) {ρ : ℂ} (hc : c *ᵥ v = ρ • v)
    (hdeg : n ≤ (minpoly K ρ).natDegree) : LinearIndependent K v := by
  obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hv
  have hj0 : v j0 ≠ 0 := hj0
  let S : Submodule K ℂ := Submodule.span K (Set.range v)
  have hS : ∀ x ∈ S, ρ * x ∈ S := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      have h1 := congrFun hc i
      rw [Pi.smul_apply, smul_eq_mul] at h1
      rw [← h1, mulVec, dotProduct]
      exact S.sum_mem fun j _ => S.smul_mem (⟨c i j, hcK i j⟩ : K) (Submodule.subset_span ⟨j, rfl⟩)
    | zero => rw [mul_zero]; exact S.zero_mem
    | add x y _ _ hx hy => rw [mul_add]; exact S.add_mem hx hy
    | smul a x _ hx => rw [mul_smul_comm]; exact S.smul_mem a hx
  have hpow : ∀ k : ℕ, ρ ^ k * v j0 ∈ S := by
    intro k
    induction k with
    | zero => rw [pow_zero, one_mul]; exact Submodule.subset_span ⟨j0, rfl⟩
    | succ k ih => rw [pow_succ', mul_assoc]; exact hS _ ih
  have h1 : LinearIndependent K fun k : Fin (minpoly K ρ).natDegree => ρ ^ (k : ℕ) := linearIndependent_pow ρ
  have h2 : LinearIndependent K fun k : Fin (minpoly K ρ).natDegree => ρ ^ (k : ℕ) * v j0 := by
    have h3 := h1.map' (LinearMap.mulRight K (v j0)) (LinearMap.ker_eq_bot.mpr (mul_left_injective₀ hj0))
    exact h3
  have h3 : LinearIndependent K fun k : Fin (minpoly K ρ).natDegree => (⟨ρ ^ (k : ℕ) * v j0, hpow k⟩ : S) :=
    LinearIndependent.of_comp S.subtype h2
  have : FiniteDimensional K S := FiniteDimensional.span_of_finite K (Set.finite_range v)
  have h4 := h3.fintype_card_le_finrank
  rw [Fintype.card_fin] at h4
  rw [linearIndependent_iff_card_le_finrank_span, Fintype.card_fin]
  exact hdeg.trans h4

/-- **Regular from the degree of the eigenvalue.** Let the entries of the elements of `W` be in a field `K`, let `c` in `W` have the eigenvector `v` for `ρ`, and let `ρ` have a degree of at least `n` over `K`. Then only `1` fixes `v`; so `v` is on no mirror. -/
theorem regular_of_degree {W : Subgroup (GL (Fin n) ℂ)} {K : Subfield ℂ} (hK : ∀ w : W, ∀ i j, mat w i j ∈ K) {v : Fin n → ℂ} (hv : v ≠ 0) {ρ : ℂ} {c : W} (hc : mat c *ᵥ v = ρ • v)
    (hdeg : n ≤ (minpoly K ρ).natDegree) (w : W) (hw : mat w *ᵥ v = v) : w = 1 := by
  have h1 := coord_indep (hK c) hv hc hdeg
  refine Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))
  change mat w i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j
  have hone : ∀ i j, (1 : Matrix (Fin n) (Fin n) ℂ) i j ∈ K := fun i j => by rw [Matrix.one_apply]; split_ifs; exacts [K.one_mem, K.zero_mem]
  have h2 := (Fintype.linearIndependent_iff.mp h1) (fun j => ⟨mat w i j - (1 : Matrix (Fin n) (Fin n) ℂ) i j, K.sub_mem (hK w i j) (hone i j)⟩) (by
    have h3 := congrFun hw i
    have h4 : ∑ j, (mat w i j - (1 : Matrix (Fin n) (Fin n) ℂ) i j) * v j = 0 := by
      have h5 : ((mat w - 1) *ᵥ v) i = 0 := by rw [sub_mulVec, one_mulVec, Pi.sub_apply, h3, sub_self]
      exact h5
    exact h4) j
  exact sub_eq_zero.mp (congrArg Subtype.val h2)

/-- **Minimal vectors modulo a prime, order three.** `B` is a positive form on a complex vector space, `L` an additive subgroup that is closed under a primitive third root of unity `ω`, and each vector of `L` that is not `0` has a norm of at least `N`, `N > 0`.
Two vectors of `L` of the norm `N` that are congruent modulo `(1 - ω) L` differ by a power of `ω`. -/
theorem minimal_mod_three {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {L : AddSubgroup V} {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (hL : ∀ x ∈ L, ω • x ∈ L)
    {N : ℝ} (hN : 0 < N) (hmin : ∀ x ∈ L, x ≠ 0 → N ≤ ‖x‖ ^ 2) {x y : V} (hy : y ∈ L) (hx1 : ‖x‖ ^ 2 = N) (hy1 : ‖y‖ ^ 2 = N)
    {z : V} (hz : z ∈ L) (hxy : x - y = (1 - ω) • z) : x = y ∨ x = ω • y ∨ x = ω ^ 2 • y := by
  have hs : 1 + ω + ω ^ 2 = 0 := by
    have := hω.geom_sum_eq_zero (by norm_num); simpa [Finset.sum_range_succ] using this
  have hnω : ‖ω‖ = 1 := hω.norm'_eq_one (by norm_num)
  have h3 : ‖1 - ω‖ ^ 2 = 3 := by
    have hre : ω.re = -1 / 2 := by
      have a1 : ω * starRingEnd ℂ ω = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnω]; norm_num
      have a2 : starRingEnd ℂ ω = ω ^ 2 := by
        have a3 : ω ^ 3 = 1 := hω.pow_eq_one
        have a4 : ω ≠ 0 := hω.ne_zero (by norm_num)
        exact mul_left_cancel₀ a4 (by rw [a1]; linear_combination -a3)
      have a5 := congrArg Complex.re hs
      have a6 := congrArg Complex.re a2
      simp only [Complex.add_re, Complex.one_re, Complex.zero_re, Complex.conj_re] at a5 a6
      linarith
    have a7 : Complex.normSq ω = 1 := by rw [Complex.normSq_eq_norm_sq, hnω]; norm_num
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, a7]; simp [hre]; norm_num
  by_contra hcon
  push Not at hcon
  obtain ⟨c0, c1, c2⟩ := hcon
  -- each difference is `(1 - ω)` times a vector of `L` that is not zero
  have key : ∀ (a : ℂ) (z' : V), z' ∈ L → x - a • y = (1 - ω) • z' → x ≠ a • y → 3 * N ≤ ‖x - a • y‖ ^ 2 := fun a z' hz' h hne => by
    have h1 : z' ≠ 0 := fun h0 => hne (sub_eq_zero.mp (by rw [h, h0, smul_zero]))
    rw [h, norm_smul, mul_pow, h3]
    exact mul_le_mul_of_nonneg_left (hmin z' hz' h1) (by norm_num)
  have k0 := key 1 z hz (by rw [one_smul, hxy]) (by rwa [one_smul])
  have k1 := key ω (z + y) (L.add_mem hz hy) (by rw [smul_add, ← hxy, sub_smul, one_smul]; abel) c1
  have k2 := key (ω ^ 2) (z + y + ω • y) (L.add_mem (L.add_mem hz hy) (hL y hy)) (by
    rw [smul_add, smul_add, ← hxy, smul_smul, sub_smul, one_smul, show (1 - ω) * ω = ω - ω ^ 2 by ring, sub_smul]; abel) c2
  have hexp : ∀ a : ℂ, ‖a‖ = 1 → ‖x - a • y‖ ^ 2 = 2 * N - 2 * (a * inner ℂ x y).re := fun a ha => by
    rw [@norm_sub_sq ℂ, norm_smul, ha, one_mul, hx1, hy1, inner_smul_right]
    change N - 2 * (a * inner ℂ x y).re + N = _; ring
  rw [hexp 1 norm_one] at k0
  rw [hexp ω hnω] at k1
  rw [hexp (ω ^ 2) (by rw [norm_pow, hnω, one_pow])] at k2
  have hsum : (1 * inner ℂ x y : ℂ).re + (ω * inner ℂ x y).re + (ω ^ 2 * inner ℂ x y).re = 0 := by
    rw [← Complex.add_re, ← Complex.add_re, ← add_mul, ← add_mul, hs, zero_mul, Complex.zero_re]
  linarith

end StrongParking.RegularFromField
