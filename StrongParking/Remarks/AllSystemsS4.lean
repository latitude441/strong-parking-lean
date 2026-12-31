/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.SecondSystemS4
public import StrongParking.Remarks.NonReducedComponent

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# All systems for `S_4` and `k = 1`: the fixed points, their multiplicities, and the components of the set of the systems that are not reduced

Place: the end of Section 2, after the system with the coefficient 1.

=== PRINTED TEXT
Let W = S_4 be the group of Example 2.1, and let k = 1. The equivariant maps of degree 5 are the maps T = (T_1, T_2, T_3) with
T_1 = x (α x^4 + β x^2 (y^2 + z^2) + γ (y^4 + z^4) + δ y^2 z^2), where T_2 and T_3 come from T_1 by exchanging x with y and x with z.
Let T be a system, and put p = α - γ and q = β - δ. Then p ≠ 0, and: (1) if (p + q)(2p + q) ≠ 0, then T is reduced and has 125 fixed points;
(2) if p + q = 0, then T has 77 fixed points: 53 are simple, and 24 have multiplicity three; (3) if 2p + q = 0, then T has 77 fixed points: 61 are simple, and 16 have multiplicity four.
The set of the systems that are not reduced has exactly two irreducible components. They are the sets of the systems in the hyperplanes p + q = 0 and 2p + q = 0, and they are disjoint. For v = (1,1,1) every T in A satisfies T(v) = λv with a number λ, and the second hyperplane is the set of all T in A for which dT(v) is multiplication by λ on the plane orthogonal to v.

=== HAND PROOF
Write X, Y, Z for the squares of x, y, z, and T_i = x_i A_i with quadratic forms A_i in X, Y, Z.
The space. The even sign changes are in W, so each monomial of T_1 has an odd exponent of x and even exponents of y and z, or an even exponent of x and odd exponents of y and z; as the degree is 5, the second case does not occur. So T_1 is
a combination of x^5, x^3y^2, x^3z^2, xy^4, xz^4, xy^2z^2. The exchange of y and z is in W, so the coefficients of x^3y^2 and x^3z^2 agree, and those of xy^4 and xz^4. T_2 and T_3 come from T_1 by permutations. Conversely these maps commute with all permutations and sign changes.
A system. T(1,0,0) = (α, 0, 0) gives α ≠ 0. T(1,1,0), T(1,i,0) and T(1,1,1) give α + β + γ ≠ 0, α - β + γ ≠ 0 and α + 2β + 2γ + δ ≠ 0. The identity (*) is A_1 - A_2 = (X - Y)(p(X + Y) + qZ), and the same after a permutation. If p = 0, take z = 0, Y = 1
and a root X of αX^2 + βX + γ: a zero of T. If p = q, take for X, Y, Z the three cube roots of unity: A_1 = A_2 = A_3 = 0. So p ≠ 0 and p ≠ q.
Fixed points with a coordinate 0. The origin; 12 points with one coordinate different from 0 and αx^4 = 1; if exactly x, y are not 0, then A_1 = A_2 = 1, so Y = X or Y = -X by (*), and (α + γ ± β) X^2 = 1: 3·(8 + 8) = 48 points. In all 61. (In Lean: a scaling of each
line gives a bijection with the 61 points whose coordinates are 0 or fourth roots of unity.)
Fixed points without a coordinate 0. If X = Y = Z, then (α + 2β + 2γ + δ) X^2 = 1: 16 points. If X, Y, Z are distinct, (*) gives p(X + Y) + qZ = p(Y + Z) + qX = 0, so (p - q)(X - Z) = 0, a contradiction. If exactly two are equal, say X = Y ≠ Z, then pZ = -(p + q)X. For
p + q = 0 this gives Z = 0, and for 2p + q = 0 it gives Z = X. So in these two cases there are 61 + 16 = 77 fixed points.
Simple points. Let x be a fixed point, dT(x)u = u and U_j = 2 x_j u_j. If x_i = 0, the row i is (A_i - 1) u_i = 0. If x_i ≠ 0, then A_i = 1 and the row i is dA_i(U) = 0. Let (p + q)(2p + q) ≠ 0.
Origin: A_i - 1 = -1. One coordinate x: A_2 - 1 = A_3 - 1 = -pX^2 ≠ 0 and 2αXU_1 = 0. Two coordinates, Y = ±X: A_3 - 1 = -(p ± q)X^2 ≠ 0; the sum and the difference of the two other rows give U = 0 by the values that are not 0. X = Y = Z: the differences of the rows give (2p + q)(U_i - U_j) = 0
and the sum gives U_1 + U_2 + U_3 = 0. X = Y ≠ Z: the derivatives of (*) give U_1 = U_2 and pU_3 = -(p + q)U_1, so U is a multiple of (X, X, Z), and dA_1(X, X, Z) = 2A_1 = 2 by Euler, so U = 0. So all fixed points are simple, and by Bezout there are 5^3 = 125.

Multiplicities. Let (p + q)(2p + q) = 0. The same rows show that the 53 points that are not `Bad` (p + q = 0), or the 61 points with a coordinate 0 (2p + q = 0), are simple. `Bad` means: one coordinate is 0 and the squares of the two others are equal; there are 24. If x and y are two of the 24 points, then
there are a permutation and factors with one common square t, t^2 = 1, that carry x to y, because the nonzero squares are X with (α + β + γ) X^2 = 1. This map commutes with T, so all 24 points have one multiplicity m, and the multiplicities add up to 125: 53 + 24m = 125 and m = 3. In the same way the 16
points without a coordinate 0 have one multiplicity m, and 61 + 16m = 125 gives m = 4.
Components. S is the set of the systems and R the set of the reduced ones; both are Zariski open, and R is not empty (Theorem 8.7). S minus R is the union of C_1 (p + q = 0) and C_2 (2p + q = 0): with 77 points T is not reduced, because the sum of the multiplicities is 125. C_1 contains the second system of Section 2,
(α, β, γ, δ) = (1, 0, 0, 1), and C_2 the system of Example 2.1, (1, 0, 0, 2). p ≠ 0 for a system, so C_1 and C_2 are disjoint. By `GapComponent.maximal` each C_i is irreducible, and no larger irreducible set of systems that are not reduced contains it. If Z is irreducible and lies in the union, then the product of the two linear
forms is 0 on Z, so one of them is 0 on Z, and Z lies in C_1 or in C_2. So the maximal ones are C_1 and C_2.
The hyperplane H_v. For v = (1,1,1) we have T(v) = λv with λ = α + 2β + 2γ + δ, and for u orthogonal to v the row formula gives dT(v)u = (λ + 2(2p + q))u. So the linear form of Appendix B for v is 2(2p + q).

=== STATEMENTS
`W4` is the reflection group S_4 of Example 2.1, `P6R95.cx W4` its group of complex matrices, `EqMaps` the space of the equivariant maps, homogeneous of degree 5, `IsSystem` says in addition that 0 is the only zero, `VT T` is the set of the fixed points, and `mult T x` is the multiplicity.
* equivariant_maps : T is an equivariant map of degree 5 if and only if T = T4 α β γ δ for some α, β, γ, δ; and the three coordinates of T4 α β γ δ are the printed ones.
* fixed_points : for a system T4 α β γ δ, with p = α - γ and q = β - δ: p ≠ 0; if (p + q)(2p + q) ≠ 0, then T is reduced, each fixed point has multiplicity 1, and there are 125; if p + q = 0 there are 77; if 2p + q = 0 there are 77; the number is 77 if and only if p + q = 0 or 2p + q = 0.
* least_number : every system of degree 5 has 125 or 77 fixed points, and both numbers occur. So 77 is the least number.
* multiplicities : for a system: if p + q = 0, then 53 fixed points have multiplicity 1 and 24 have multiplicity 3, each fixed point is of one of these kinds, and the ones of multiplicity 3 are those with one coordinate 0 and equal squares of the two others; if 2p + q = 0, then 61 have multiplicity 1 and 16 have
  multiplicity 4, and the ones of multiplicity 4 are those without a coordinate 0.
* components : in the space `HomW W4 5` of the equivariant maps let S be the set of the systems, N the set of the systems that are not reduced, and C1, C2 the sets of the systems with L1 T = p + q = 0 and with L2 T = 2p + q = 0. S is Zariski open; N is the union of C1 and C2; L1 and L2 are not 0 and have different kernels; C1 and
  C2 are disjoint; a set Z is a maximal irreducible subset of N if and only if Z = C1 or Z = C2; the second system of Section 2 is in C1 and the system of Example 2.1 is in C2; and for v = (1,1,1) and each T there is l with T(v) = l v and dT(v) u = (l + 2 L2 T) u for all u orthogonal to v.

=== FIDELITY
(1) "Equivariant map of degree 5" includes the map 0, as in the paper's space A. (2) "Reduced" is stated as: 1 is not an eigenvalue of dT(x) at a fixed point x; and also as multiplicity 1. (3) h = 4 and k = 1 are written as the degree 5 = kh + 1. (4) "Irreducible component" is stated as: a maximal irreducible
subset, with `GapComponent.Irr` (not empty, and if a product of two polynomial functions vanishes on the set, then one of them does). (5) "The component of H_v" is stated by the property that defines the linear form of Appendix B for v; that v lies on the line of an end node is said in the paper after Proposition B.3 and is not
stated here. No other difference. No published theorem is a hypothesis.
Reader. A separate AI reader compared each Lean statement, without its proof, with the printed text; SAME, STRONGER, WEAKER are the words of the result. `equivariant_maps`, `fixed_points`, `components`: SAME.
`multiplicities`: STRONGER, because it also says which points are the multiple ones. `least_number`: STRONGER than the sentence after the proposition, because it also says that 125 and 77 are the only numbers.
-/

set_option autoImplicit false

open MvPolynomial Module Matrix

namespace StrongParking.LevelOneS4

open PARKDEGEN ComplexParking PARKSTRONG PLF1

/-! ## The space of the equivariant maps -/

/-- the map with the coordinates `T_i = x_i (α x_i⁴ + β x_i² (x_j² + x_k²) + γ (x_j⁴ + x_k⁴) + δ x_j² x_k²)`, `{i, j, k} = {0, 1, 2}` -/
noncomputable def T4 (α β γ δ : ℂ) : Fin 3 → MvPolynomial (Fin 3) ℂ := fun i =>
  X i * (C α * X i ^ 4 + C β * X i ^ 2 * (X (i + 1) ^ 2 + X (i + 2) ^ 2) + C γ * (X (i + 1) ^ 4 + X (i + 2) ^ 4) + C δ * X (i + 1) ^ 2 * X (i + 2) ^ 2)

variable {α β γ δ : ℂ}

theorem ev (x : Fin 3 → ℂ) (i : Fin 3) : eval x (T4 α β γ δ i) =
    x i * (α * x i ^ 4 + β * x i ^ 2 * (x (i + 1) ^ 2 + x (i + 2) ^ 2) + γ * (x (i + 1) ^ 4 + x (i + 2) ^ 4) + δ * x (i + 1) ^ 2 * x (i + 2) ^ 2) := by
  simp [T4]

theorem hom : ∀ i, (T4 α β γ δ i).IsHomogeneous 5 := fun i => by
  have x : ∀ i : Fin 3, ∀ k : ℕ, ((X i : MvPolynomial (Fin 3) ℂ) ^ k).IsHomogeneous k := fun i k => by simpa using (isHomogeneous_X ℂ i).pow k
  have c : ∀ a : ℂ, (C a : MvPolynomial (Fin 3) ℂ).IsHomogeneous 0 := fun a => isHomogeneous_C _ a
  have h1 : (C α * X i ^ 4 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 4 := by simpa using (c α).mul (x i 4)
  have h2 : (C β * X i ^ 2 * (X (i + 1) ^ 2 + X (i + 2) ^ 2) : MvPolynomial (Fin 3) ℂ).IsHomogeneous 4 := by
    simpa using ((c β).mul (x i 2)).mul ((x (i + 1) 2).add (x (i + 2) 2))
  have h3 : (C γ * (X (i + 1) ^ 4 + X (i + 2) ^ 4) : MvPolynomial (Fin 3) ℂ).IsHomogeneous 4 := by
    simpa using (c γ).mul ((x (i + 1) 4).add (x (i + 2) 4))
  have h4 : (C δ * X (i + 1) ^ 2 * X (i + 2) ^ 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 4 := by
    simpa using ((c δ).mul (x (i + 1) 2)).mul (x (i + 2) 2)
  exact (isHomogeneous_X ℂ i).mul (((h1.add h2).add h3).add h4)

/-- the map commutes with a permutation followed by a diagonal matrix whose entries have one common square of square `1` -/
theorem comm (σ : Equiv.Perm (Fin 3)) (η : Fin 3 → ℂ) {t : ℂ} (h2 : ∀ i, η i ^ 2 = t) (ht : t ^ 2 = 1) (x : Fin 3 → ℂ) (i : Fin 3) :
    eval (fun i => η i * x (σ i)) (T4 α β γ δ i) = η i * eval x (T4 α β γ δ (σ i)) := by
  have h4 : ∀ i, η i ^ 4 = 1 := fun i => by linear_combination (η i ^ 2 + t) * h2 i + ht
  have hs : ∀ (σ : Equiv.Perm (Fin 3)) (i : Fin 3), (σ (i + 1) = σ i + 1 ∧ σ (i + 2) = σ i + 2) ∨ (σ (i + 1) = σ i + 2 ∧ σ (i + 2) = σ i + 1) := by decide
  rw [ev, ev]
  simp only [mul_pow, h2, h4]
  rcases hs σ i with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;>
    linear_combination (η i * x (σ i) * (β * x (σ i) ^ 2 * (x (σ i + 1) ^ 2 + x (σ i + 2) ^ 2) + δ * x (σ i + 1) ^ 2 * x (σ i + 2) ^ 2)) * ht

theorem mem_eq : T4 α β γ δ ∈ EqMaps (P6R95.cx W4) 5 := by
  refine ⟨hom, fun w x => ?_⟩
  obtain ⟨w, rfl⟩ := HXP6R95Aux.e_surj w
  rw [mat_eq]
  obtain ⟨σ, ε, h1, -, h3⟩ := shape w
  have h4 : C86.cM W4 w *ᵥ x = fun i => ε i * x (σ i) := funext (h3 x)
  funext i
  rw [h3, h4]
  exact comm σ ε (t := 1) (fun i => by rcases h1 i with h | h <;> rw [h] <;> norm_num) (by norm_num) x i

theorem coeff_scale (ε : Fin 3 → ℂ) (p : MvPolynomial (Fin 3) ℂ) (m : Fin 3 →₀ ℕ) :
    (aeval (fun i => C (ε i) * X i) p : MvPolynomial (Fin 3) ℂ).coeff m = (∏ i, ε i ^ m i) * p.coeff m := by
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    have h : (aeval (fun i => C (ε i) * X i) (monomial u a) : MvPolynomial (Fin 3) ℂ) = monomial u ((∏ i, ε i ^ u i) * a) := by
      rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
      simp only [mul_pow, Finset.prod_mul_distrib, map_mul, map_prod, map_pow, algebraMap_eq]
      ring
    rw [h, coeff_monomial, coeff_monomial]
    split_ifs with h1
    · rw [h1]
    · rw [mul_zero]
  | add p q hp hq => rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply, hp, hq, mul_add]

theorem exps {a b c : ℕ} (h : a + b + c = 5) (h1 : (b + c) % 2 = 0) (h2 : ¬ (a + c) % 2 = 0) :
    (a = 5 ∧ b = 0 ∧ c = 0) ∨ (a = 3 ∧ b = 2 ∧ c = 0) ∨ (a = 3 ∧ b = 0 ∧ c = 2) ∨ (a = 1 ∧ b = 4 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 4) ∨ (a = 1 ∧ b = 2 ∧ c = 2) := by
  obtain rfl : a = 5 - b - c := by omega
  have hb : b ≤ 5 := by omega
  have hc : c ≤ 5 := by omega
  interval_cases b <;> interval_cases c <;> simp_all

/-- the exponents that occur in the first coordinate -/
def g : Fin 6 → Fin 3 → ℕ := ![![5, 0, 0], ![3, 2, 0], ![3, 0, 2], ![1, 4, 0], ![1, 0, 4], ![1, 2, 2]]

theorem act {T : Fin 3 → MvPolynomial (Fin 3) ℂ} (hT : T ∈ EqMaps (P6R95.cx W4) 5) {σ : Equiv.Perm (Fin 3)} {ε : Fin 3 → ℂ} (h1 : ∀ i, ε i = 1 ∨ ε i = -1)
    (h2 : ∏ i, ε i = 1) (x : Fin 3 → ℂ) (i : Fin 3) : eval (fun i => ε i * x (σ i)) (T i) = ε i * eval x (T (σ i)) := by
  obtain ⟨w, hw⟩ := ExampleS4.sign_perm (σ := σ) h1 h2
  have h := congrFun (hT.2 (HXP6R95Aux.e W4 w) x) i
  rw [mat_eq, hw, show C86.cM W4 w *ᵥ x = fun i => ε i * x (σ i) from funext (hw x)] at h
  exact h

/-- **the equivariant maps of degree 5**: `T = T4 α β γ δ` for some `α, β, γ, δ` -/
theorem normal {T : Fin 3 → MvPolynomial (Fin 3) ℂ} (hT : T ∈ EqMaps (P6R95.cx W4) 5) : ∃ α β γ δ, T = T4 α β γ δ := by
  classical
  have par : ∀ (ε : Fin 3 → ℂ), (∀ i, ε i = 1 ∨ ε i = -1) → ∏ i, ε i = 1 → ∀ m, (T 0).coeff m ≠ 0 → ∏ i, ε i ^ m i = ε 0 := fun ε h1 h2 m hm => by
    have h : (aeval (fun i => C (ε i) * X i) (T 0) : MvPolynomial (Fin 3) ℂ) = C (ε 0) * T 0 := MvPolynomial.funext fun x => by
      rw [NCL.eval_aeval, map_mul, eval_C]
      have := act hT (σ := 1) h1 h2 x 0
      simpa using this
    have h3 : (aeval (fun i => C (ε i) * X i) (T 0) : MvPolynomial (Fin 3) ℂ).coeff m = (C (ε 0) * T 0).coeff m := by rw [h]
    rw [coeff_scale, coeff_C_mul] at h3
    exact mul_right_cancel₀ hm h3
  let G : Fin 6 → Fin 3 →₀ ℕ := fun j => Finsupp.equivFunOnFinite.symm (g j)
  have hG : Function.Injective G := Finsupp.equivFunOnFinite.symm.injective.comp (by decide)
  have hsup : (T 0).support ⊆ Finset.univ.image G := fun m hm => by
    have hm := mem_support_iff.mp hm
    have h5 : m 0 + m 1 + m 2 = 5 := by
      have := hT.1 0 hm
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun i => by simp), Fin.sum_univ_three] at this
      simpa using this
    have e1 := par ![1, -1, -1] (all3 (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)) (by simp [Fin.prod_univ_three]) m hm
    have e2 := par ![-1, 1, -1] (all3 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)) (by simp [Fin.prod_univ_three]) m hm
    rw [Fin.prod_univ_three] at e1 e2
    simp at e1 e2
    rw [← pow_add] at e1 e2
    have k1 : Even (m 1 + m 2) := by
      by_contra h; rw [(Nat.not_even_iff_odd.mp h).neg_one_pow] at e1; norm_num at e1
    have k2 : ¬ Even (m 0 + m 2) := fun h => by rw [h.neg_one_pow] at e2; norm_num at e2
    rw [Nat.even_iff] at k1 k2
    have hd := exps h5 k1 k2
    have fin : ∀ j, m 0 = g j 0 ∧ m 1 = g j 1 ∧ m 2 = g j 2 → m ∈ Finset.univ.image G := fun j ⟨a, b, c⟩ =>
      Finset.mem_image.mpr ⟨j, Finset.mem_univ _, Finsupp.ext fun i => by
        have : ∀ i, g j i = m i := all3 a.symm b.symm c.symm
        exact this i⟩
    rcases hd with h | h | h | h | h | h
    exacts [fin 0 h, fin 1 h, fin 2 h, fin 3 h, fin 4 h, fin 5 h]
  have h0 : ∀ x : Fin 3 → ℂ, eval x (T 0) = ∑ j, (T 0).coeff (G j) * ∏ i, x i ^ g j i := fun x => by
    rw [eval_eq', Finset.sum_subset hsup fun m _ hm => by rw [notMem_support_iff.mp hm, zero_mul], Finset.sum_image hG.injOn]
    rfl
  have h0 : ∀ x : Fin 3 → ℂ, eval x (T 0) = (T 0).coeff (G 0) * x 0 ^ 5 + (T 0).coeff (G 1) * (x 0 ^ 3 * x 1 ^ 2) + (T 0).coeff (G 2) * (x 0 ^ 3 * x 2 ^ 2) +
      (T 0).coeff (G 3) * (x 0 * x 1 ^ 4) + (T 0).coeff (G 4) * (x 0 * x 2 ^ 4) + (T 0).coeff (G 5) * (x 0 * x 1 ^ 2 * x 2 ^ 2) := fun x => by
    rw [h0, Fin.sum_univ_six]; simp [Fin.prod_univ_three, g]
  generalize (T 0).coeff (G 0) = a at h0
  generalize (T 0).coeff (G 1) = b at h0
  generalize (T 0).coeff (G 2) = b' at h0
  generalize (T 0).coeff (G 3) = c at h0
  generalize (T 0).coeff (G 4) = c' at h0
  generalize (T 0).coeff (G 5) = d at h0
  have perm : ∀ (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℂ) (i : Fin 3), eval x (T (σ i)) = eval (fun i => x (σ i)) (T i) := fun σ x i => by
    have := act hT (σ := σ) (ε := fun _ => 1) (fun _ => Or.inl rfl) (by simp) x i
    simpa using this.symm
  have s1 : ∀ x : Fin 3 → ℂ, eval x (T 0) = eval ![x 0, x 2, x 1] (T 0) := fun x => by
    have h := perm (Equiv.swap 1 2) x 0
    rw [show (Equiv.swap (1 : Fin 3) 2) 0 = 0 by decide] at h
    rw [h]; congr 2; exact funext (all3 rfl rfl rfl)
  have e1 := s1 ![1, 1, 0]
  have e2 := s1 ![1, 2, 0]
  rw [h0, h0] at e1 e2
  simp at e1 e2
  have hc : c' = c := by linear_combination (e2 - 4 * e1) / 12 * (-1)
  have hb : b' = b := by linear_combination -e1 - hc
  rw [hc, hb] at h0
  refine ⟨a, b, c, d, funext (all3 ?_ ?_ ?_)⟩ <;> refine MvPolynomial.funext fun x => ?_ <;> rw [ev]
  · rw [h0]; simp only [zero_add]; ring
  · have h := perm (Equiv.swap 0 1) x 0
    rw [show (Equiv.swap (0 : Fin 3) 1) 0 = 1 by decide] at h
    rw [h, h0, show (Equiv.swap (0 : Fin 3) 1) 0 = 1 by decide, show (Equiv.swap (0 : Fin 3) 1) 1 = 0 by decide, show (Equiv.swap (0 : Fin 3) 1) 2 = 2 by decide,
      show (1 + 1 : Fin 3) = 2 by decide, show (1 + 2 : Fin 3) = 0 by decide]; ring
  · have h := perm (Equiv.swap 0 2) x 0
    rw [show (Equiv.swap (0 : Fin 3) 2) 0 = 2 by decide] at h
    rw [h, h0, show (Equiv.swap (0 : Fin 3) 2) 0 = 2 by decide, show (Equiv.swap (0 : Fin 3) 2) 1 = 1 by decide, show (Equiv.swap (0 : Fin 3) 2) 2 = 0 by decide,
      show (2 + 1 : Fin 3) = 0 by decide, show (2 + 2 : Fin 3) = 1 by decide]; ring

/-! ## What a system satisfies -/
theorem sqrt_ex (a : ℂ) : ∃ r : ℂ, r ^ 2 = a := IsAlgClosed.exists_pow_nat_eq a two_pos

/-- the numbers that are not `0` for a system -/
structure Ok (α β γ δ : ℂ) : Prop where
  a : α ≠ 0
  p : α - γ ≠ 0
  pq : α - γ ≠ β - δ
  s : α + β + γ ≠ 0
  d : α - β + γ ≠ 0
  k : α + 2 * β + 2 * γ + δ ≠ 0

theorem ok (h : ∀ x, (∀ i, eval x (T4 α β γ δ i) = 0) → x = 0) : Ok α β γ δ := by
  have key : ∀ x y z : ℂ, x * (α * x ^ 4 + β * x ^ 2 * (y ^ 2 + z ^ 2) + γ * (y ^ 4 + z ^ 4) + δ * y ^ 2 * z ^ 2) = 0 →
      y * (α * y ^ 4 + β * y ^ 2 * (z ^ 2 + x ^ 2) + γ * (z ^ 4 + x ^ 4) + δ * z ^ 2 * x ^ 2) = 0 →
      z * (α * z ^ 4 + β * z ^ 2 * (x ^ 2 + y ^ 2) + γ * (x ^ 4 + y ^ 4) + δ * x ^ 2 * y ^ 2) = 0 → x = 0 ∧ y = 0 ∧ z = 0 := fun x y z a b c => by
    have := h ![x, y, z] (all3 (by rw [ev]; exact a) (by rw [ev]; exact b) (by rw [ev]; exact c))
    exact ⟨congrFun this 0, congrFun this 1, congrFun this 2⟩
  have ha : α ≠ 0 := fun h => one_ne_zero (key 1 0 0 (by rw [h]; ring) (by ring) (by ring)).1
  have hs : α + β + γ ≠ 0 := fun h => one_ne_zero (key 1 1 0 (by linear_combination h) (by linear_combination h) (by ring)).1
  have hd : α - β + γ ≠ 0 := fun h => by
    have hI := Complex.I_sq
    have h4 := Complex.I_pow_four
    exact one_ne_zero (key 1 Complex.I 0 (by linear_combination h + β * hI + γ * h4) (by linear_combination Complex.I * h + Complex.I * β * hI + Complex.I * α * h4) (by ring)).1
  refine ⟨ha, fun h => ?_, fun h => ?_, hs, hd, fun h => one_ne_zero (key 1 1 1 (by linear_combination h) (by linear_combination h) (by linear_combination h)).1⟩
  · obtain ⟨r, hr⟩ := sqrt_ex (β ^ 2 - 4 * α * γ)
    obtain ⟨x, hx⟩ := sqrt_ex ((-β + r) / (2 * α))
    have hq : α * x ^ 4 + β * x ^ 2 + γ = 0 := by
      have e : x ^ 4 = ((-β + r) / (2 * α)) ^ 2 := by rw [← hx]; ring
      rw [e, hx]; field_simp; linear_combination hr
    exact one_ne_zero (key x 1 0 (by linear_combination x * hq) (by linear_combination hq + (1 - x ^ 4) * h) (by ring)).2.1
  · obtain ⟨r, hr⟩ := sqrt_ex (-3)
    have hw : ((-1 + r) / 2) ^ 2 + (-1 + r) / 2 + 1 = 0 := by linear_combination hr / 4
    generalize (-1 + r) / 2 = w at hw
    have h3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
    have e4 : w ^ 4 = w := by linear_combination w * h3
    have e8 : w ^ 8 = w ^ 2 := by linear_combination (w ^ 5 + w ^ 2) * h3
    refine one_ne_zero (key (w ^ 2) 1 w ?_ ?_ ?_).2.1
    · have : α * (w ^ 2) ^ 4 + β * (w ^ 2) ^ 2 * (1 ^ 2 + w ^ 2) + γ * (1 ^ 4 + w ^ 4) + δ * 1 ^ 2 * w ^ 2 = 0 := by
        linear_combination α * e8 + (β + γ + β * w ^ 2) * e4 + w ^ 2 * h + β * h3 + (β + γ) * hw
      rw [this, mul_zero]
    · have : α * 1 ^ 4 + β * 1 ^ 2 * (w ^ 2 + (w ^ 2) ^ 2) + γ * (w ^ 4 + (w ^ 2) ^ 4) + δ * w ^ 2 * (w ^ 2) ^ 2 = 0 := by
        linear_combination (β + γ) * e4 + γ * e8 + δ * (w ^ 3 + 1) * h3 + h + (β + γ) * hw
      rw [this, mul_zero]
    · have : α * w ^ 4 + β * w ^ 2 * ((w ^ 2) ^ 2 + 1 ^ 2) + γ * ((w ^ 2) ^ 4 + 1 ^ 4) + δ * (w ^ 2) ^ 2 * 1 ^ 2 = 0 := by
        linear_combination (α + β * w ^ 2 + δ) * e4 + γ * e8 + w * h + β * h3 + (β + γ) * hw
      rw [this, mul_zero]


/-! ## The fixed points with a coordinate 0 -/
theorem cov (i k : Fin 3) : k = i ∨ k = i + 1 ∨ k = i + 2 := by revert i k; decide

theorem a11 (i : Fin 3) : i + 1 + 1 = i + 2 := by revert i; decide
theorem a12 (i : Fin 3) : i + 1 + 2 = i := by revert i; decide
theorem a21 (i : Fin 3) : i + 2 + 1 = i := by revert i; decide
theorem a22 (i : Fin 3) : i + 2 + 2 = i + 1 := by revert i; decide

theorem all_cov {P : Fin 3 → Prop} (i : Fin 3) : (∀ j, P j) ↔ P i ∧ P (i + 1) ∧ P (i + 2) :=
  ⟨fun h => ⟨h _, h _, h _⟩, fun ⟨a, b, c⟩ j => by rcases cov i j with rfl | rfl | rfl <;> assumption⟩

theorem mem3 (x : Fin 3 → ℂ) (i : Fin 3) : x ∈ VT (T4 α β γ δ) ↔
    x i * (α * x i ^ 4 + β * x i ^ 2 * (x (i + 1) ^ 2 + x (i + 2) ^ 2) + γ * (x (i + 1) ^ 4 + x (i + 2) ^ 4) + δ * x (i + 1) ^ 2 * x (i + 2) ^ 2) = x i ∧
    x (i + 1) * (α * x (i + 1) ^ 4 + β * x (i + 1) ^ 2 * (x (i + 2) ^ 2 + x i ^ 2) + γ * (x (i + 2) ^ 4 + x i ^ 4) + δ * x (i + 2) ^ 2 * x i ^ 2) = x (i + 1) ∧
    x (i + 2) * (α * x (i + 2) ^ 4 + β * x (i + 2) ^ 2 * (x i ^ 2 + x (i + 1) ^ 2) + γ * (x i ^ 4 + x (i + 1) ^ 4) + δ * x i ^ 2 * x (i + 1) ^ 2) = x (i + 2) := by
  change (∀ j, eval x (T4 α β γ δ j) = x j) ↔ _
  rw [all_cov i, ev, ev, ev, a11, a12, a21, a22]

open Classical in
/-- the factor of the scaling to the points whose coordinates are `0` or fourth roots of unity -/
noncomputable def sc (a u v : ℂ) (x : Fin 3 → ℂ) : ℂ := if ∀ i, x i * x (i + 1) = 0 then a else if ∑ i, x i ^ 2 = 0 then v else u

open Classical in
theorem sc_at (a u v : ℂ) {x : Fin 3 → ℂ} {i : Fin 3} (h : x i = 0) :
    sc a u v x = if x (i + 1) * x (i + 2) = 0 then a else if x (i + 1) ^ 2 + x (i + 2) ^ 2 = 0 then v else u := by
  have h1 : (∀ j, x j * x (j + 1) = 0) ↔ x (i + 1) * x (i + 2) = 0 := by
    rw [all_cov i, a11, a21, h]; simp
  have h2 : ∑ j, x j ^ 2 = x (i + 1) ^ 2 + x (i + 2) ^ 2 := by
    have k : ∀ i, x i = 0 → ∑ j, x j ^ 2 = x (i + 1) ^ 2 + x (i + 2) ^ 2 := by
      rw [Fin.sum_univ_three]
      refine all3 (fun h => ?_) (fun h => ?_) (fun h => ?_) <;> rw [h]
      · change _ = x 1 ^ 2 + x 2 ^ 2; ring
      · change _ = x 2 ^ 2 + x 0 ^ 2; ring
      · change _ = x 0 ^ 2 + x 1 ^ 2; ring
    exact k i h
  unfold sc
  rw [h2]; simp only [h1]

theorem sc_smul (a u v : ℂ) {r : ℂ} (hr : r ≠ 0) (x : Fin 3 → ℂ) : sc a u v (r • x) = sc a u v x := by
  unfold sc
  have h1 : (∀ i, (r • x) i * (r • x) (i + 1) = 0) ↔ ∀ i, x i * x (i + 1) = 0 := forall_congr' fun i => by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show r * x i * (r * x (i + 1)) = r ^ 2 * (x i * x (i + 1)) by ring, mul_eq_zero, or_iff_right (pow_ne_zero 2 hr)]
  have h2 : ∑ i, (r • x) i ^ 2 = 0 ↔ ∑ i, x i ^ 2 = 0 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [← Finset.mul_sum, mul_eq_zero, or_iff_right (pow_ne_zero 2 hr)]
  simp only [h1, h2]

theorem sc_ne {a u v : ℂ} (ha : a ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (x : Fin 3 → ℂ) : sc a u v x ≠ 0 := by
  unfold sc; split_ifs <;> assumption

/-- the factors for the coefficients `α, β, γ, δ` -/
structure Fac (α β γ : ℂ) (a u v : ℂ) : Prop where
  a : α * a ^ 4 = 1
  u : (α + β + γ) * u ^ 4 = 1
  v : (α - β + γ) * v ^ 4 = 1

theorem Fac.ne {a u v : ℂ} (h : Fac α β γ a u v) : a ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · have := h.a; norm_num at this
  · have := h.u; norm_num at this
  · have := h.v; norm_num at this

theorem fac_ex (o : Ok α β γ δ) : ∃ a u v, Fac α β γ a u v := by
  have h : ∀ t : ℂ, t ≠ 0 → ∃ r : ℂ, t * r ^ 4 = 1 := fun t ht => by
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (1 / t) (n := 4) (by norm_num)
    exact ⟨r, by rw [hr]; field_simp⟩
  obtain ⟨a, ha⟩ := h _ o.a
  obtain ⟨u, hu⟩ := h _ o.s
  obtain ⟨v, hv⟩ := h _ o.d
  exact ⟨a, u, v, ha, hu, hv⟩

theorem zero_iff (o : Ok α β γ δ) {a u v : ℂ} (f : Fac α β γ a u v) {x : Fin 3 → ℂ} (h : ∃ i, x i = 0) :
    x ∈ VT (T4 α β γ δ) ↔ ∀ j, x j = 0 ∨ x j ^ 4 = sc a u v x ^ 4 := by
  classical
  obtain ⟨i, hi⟩ := h
  rw [mem3 x i, all_cov i, sc_at a u v hi, hi]
  generalize x (i + 1) = b
  generalize x (i + 2) = c
  simp only [zero_mul, true_and, true_or]
  by_cases hb : b = 0
  · by_cases hc : c = 0
    · simp [hb, hc]
    · rw [hb]; simp [hc]
      constructor
      · intro h
        refine mul_left_cancel₀ o.a ?_
        linear_combination h - f.a
      · intro h; linear_combination α * h + f.a
  · by_cases hc : c = 0
    · rw [hc]; simp [hb]
      constructor
      · intro h
        refine mul_left_cancel₀ o.a ?_
        linear_combination h - f.a
      · intro h; linear_combination α * h + f.a
    · rw [ite_eq_right (mul_ne_zero hb hc)]
      simp only [hb, hc, false_or]
      constructor
      · rintro ⟨e1, e2⟩
        have q1 : α * b ^ 4 + β * b ^ 2 * c ^ 2 + γ * c ^ 4 = 1 := mul_left_cancel₀ hb (by linear_combination e1)
        have q2 : α * c ^ 4 + β * c ^ 2 * b ^ 2 + γ * b ^ 4 = 1 := mul_left_cancel₀ hc (by linear_combination e2)
        split_ifs with h
        · have h4 : c ^ 4 = b ^ 4 := by linear_combination (c ^ 2 - b ^ 2) * h
          have hv : b ^ 4 = v ^ 4 := mul_left_cancel₀ o.d (by linear_combination q1 - f.v - β * b ^ 2 * h - γ * h4)
          exact ⟨hv, h4.trans hv⟩
        · have h2 : b ^ 2 - c ^ 2 = 0 := by
            have h3 : (α - γ) * ((b ^ 2 + c ^ 2) * (b ^ 2 - c ^ 2)) = 0 := by linear_combination q1 - q2
            exact ((mul_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left o.p))).resolve_left h
          have h4 : c ^ 4 = b ^ 4 := by linear_combination -(c ^ 2 + b ^ 2) * h2
          have hu : b ^ 4 = u ^ 4 := mul_left_cancel₀ o.s (by linear_combination q1 - f.u + β * b ^ 2 * h2 - γ * h4)
          exact ⟨hu, h4.trans hu⟩
      · split_ifs with h
        · rintro ⟨e1, e2⟩
          have h4 : c ^ 4 = b ^ 4 := e2.trans e1.symm
          exact ⟨by linear_combination b * (β * b ^ 2 * h + γ * h4 + (α - β + γ) * e1 + f.v), by linear_combination c * (β * b ^ 2 * h + α * h4 + (α - β + γ) * e1 + f.v)⟩
        · rintro ⟨e1, e2⟩
          have h4 : c ^ 4 = b ^ 4 := e2.trans e1.symm
          have h2 : b ^ 2 - c ^ 2 = 0 := (mul_eq_zero.mp (by linear_combination -h4 : (b ^ 2 + c ^ 2) * (b ^ 2 - c ^ 2) = 0)).resolve_left h
          exact ⟨by linear_combination b * (-β * b ^ 2 * h2 + γ * h4 + (α + β + γ) * e1 + f.u), by linear_combination c * (-β * b ^ 2 * h2 + α * h4 + (α + β + γ) * e1 + f.u)⟩

/-- the fixed points with a coordinate `0` are the images of the 61 points of `F1` under a bijection that keeps the line of each point -/
theorem zero_count (o : Ok α β γ δ) (P : (Fin 3 → ℂ) → Prop) (hP : ∀ (r : ℂ) x, r ≠ 0 → (P (r • x) ↔ P x)) :
    {x | x ∈ VT (T4 α β γ δ) ∧ (∃ i, x i = 0) ∧ P x}.ncard = {x | x ∈ F1 ∧ P x}.ncard := by
  obtain ⟨a, u, v, f⟩ := fac_ex o
  obtain ⟨ha, hu, hv⟩ := f.ne
  have hs := sc_ne ha hu hv
  have e : {x | x ∈ VT (T4 α β γ δ) ∧ (∃ i, x i = 0) ∧ P x} = (fun x => sc a u v x • x) '' {x | x ∈ F1 ∧ P x} := by
    ext y; constructor
    · rintro ⟨h1, h2, h3⟩
      have h4 := (zero_iff o f h2).mp h1
      refine ⟨(sc a u v y)⁻¹ • y, ⟨(mem_F1 _).mpr ⟨?_, fun j => ?_⟩, (hP _ _ (inv_ne_zero (hs y))).mpr h3⟩, ?_⟩
      · obtain ⟨i, hi⟩ := h2; exact ⟨i, by simp [hi]⟩
      · rcases h4 j with h | h
        · left; simp [h]
        · right; simp only [Pi.smul_apply, smul_eq_mul, mul_pow, h, inv_pow]; exact inv_mul_cancel₀ (pow_ne_zero 4 (hs y))
      · change sc a u v ((sc a u v y)⁻¹ • y) • (sc a u v y)⁻¹ • y = y
        rw [sc_smul _ _ _ (inv_ne_zero (hs y)), smul_inv_smul₀ (hs y)]
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      obtain ⟨⟨i, hi⟩, h3⟩ := (mem_F1 x).mp h1
      have h5 : ∃ i, (sc a u v x • x) i = 0 := ⟨i, by simp [hi]⟩
      refine ⟨(zero_iff o f h5).mpr fun j => ?_, h5, (hP _ _ (hs x)).mpr h2⟩
      rw [sc_smul _ _ _ (hs x)]
      rcases h3 j with h | h
      · left; simp [h]
      · right; simp only [Pi.smul_apply, smul_eq_mul, mul_pow, h, mul_one]
  rw [e, Set.InjOn.ncard_image]
  intro x _ y _ h
  have h : sc a u v x • x = sc a u v y • y := h
  have h1 := congrArg (sc a u v) h
  rw [sc_smul _ _ _ (hs x), sc_smul _ _ _ (hs y)] at h1
  rw [h1] at h
  exact smul_right_injective _ (hs y) h

theorem n61 (o : Ok α β γ δ) : {x | x ∈ VT (T4 α β γ δ) ∧ ∃ i, x i = 0}.ncard = 61 := by
  have h := zero_count o (fun _ => True) fun _ _ _ => Iff.rfl
  simp only [and_true] at h
  rw [h, show {x | x ∈ F1} = (F1 : Set (Fin 3 → ℂ)) from rfl, Set.ncard_coe_finset, F1, Finset.card_map, card_I1]

/-- exactly one coordinate is `0` and the squares of the two others are equal -/
abbrev Bad := NewSecond.Bad

theorem Bad.zero {x : Fin 3 → ℂ} (h : Bad x) : ∃ i, x i = 0 := by obtain ⟨i, hi, -⟩ := h; exact ⟨i, hi⟩

theorem n24 (o : Ok α β γ δ) : {x | x ∈ VT (T4 α β γ δ) ∧ Bad x}.ncard = 24 := by
  have h := zero_count o Bad fun r x hr => exists_congr fun i => by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ne_eq, mul_eq_zero, hr, false_or, mul_right_inj' (pow_ne_zero 2 hr)]
  have e : {x | x ∈ VT (T4 α β γ δ) ∧ (∃ i, x i = 0) ∧ Bad x} = {x | x ∈ VT (T4 α β γ δ) ∧ Bad x} := by
    ext x; exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, Bad.zero h.2, h.2⟩⟩
  rw [e] at h
  rw [h, ← NewSecond.card_bad]
  congr 1; ext x
  refine and_congr_left fun hb => ?_
  rw [mem_F1, NewSecond.fixed_zero (Bad.zero hb)]
  exact and_iff_right (Bad.zero hb)

/-! ## The fixed points without a coordinate 0 -/
theorem exists_E (o : Ok α β γ δ) : ∃ D : Finset (Fin 3 → ℂ), D.card = 16 ∧
    ∀ x, x ∈ D ↔ (α + 2 * β + 2 * γ + δ) * x 0 ^ 4 = 1 ∧ x 1 ^ 2 = x 0 ^ 2 ∧ x 2 ^ 2 = x 0 ^ 2 := by
  have hk := o.k
  generalize α + 2 * β + 2 * γ + δ = k at hk ⊢
  obtain ⟨F2, c2, m2⟩ := exists_F2
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (2 / k : ℂ) (n := 4) (by norm_num)
  have r0 : r ≠ 0 := by rintro rfl; have : 2 / k ≠ 0 := div_ne_zero two_ne_zero hk; exact this (by rw [← hr]; norm_num)
  have hr' : k * r ^ 4 = 2 := by rw [hr]; field_simp
  refine ⟨F2.map ⟨fun x => r • x, smul_right_injective _ r0⟩, by rw [Finset.card_map, c2], fun x => ?_⟩
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨a, b, c⟩ := (m2 y).mp hy
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
    · rw [a]; linear_combination hr' / 2
    · rw [b]
    · rw [c]
  · rintro ⟨a, b, c⟩
    refine ⟨r⁻¹ • x, (m2 _).mpr ⟨?_, ?_, ?_⟩, smul_inv_smul₀ r0 x⟩ <;> simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
    · refine mul_left_cancel₀ (mul_ne_zero hk (pow_ne_zero 4 r0)) ?_
      have h1 : r ^ 4 * r⁻¹ ^ 4 = 1 := by rw [← mul_pow, mul_inv_cancel₀ r0, one_pow]
      linear_combination k * x 0 ^ 4 * h1 + a - hr' / 2
    · rw [b]
    · rw [c]

theorem E_ne {k : ℂ} {x : Fin 3 → ℂ} (h : k * x 0 ^ 4 = 1 ∧ x 1 ^ 2 = x 0 ^ 2 ∧ x 2 ^ 2 = x 0 ^ 2) : ∀ i, x i ≠ 0 := by
  obtain ⟨a, b, c⟩ := h
  have h0 : x 0 ≠ 0 := fun h => by rw [h] at a; norm_num at a
  exact all3 h0 (fun h => h0 (by rw [h] at b; exact pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination -b)))
    (fun h => h0 (by rw [h] at c; exact pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination -c)))

theorem E_mem {x : Fin 3 → ℂ} (h : (α + 2 * β + 2 * γ + δ) * x 0 ^ 4 = 1 ∧ x 1 ^ 2 = x 0 ^ 2 ∧ x 2 ^ 2 = x 0 ^ 2) : x ∈ VT (T4 α β γ δ) := by
  obtain ⟨a, b, c⟩ := h
  have b4 : x 1 ^ 4 = x 0 ^ 4 := by linear_combination (x 1 ^ 2 + x 0 ^ 2) * b
  have c4 : x 2 ^ 4 = x 0 ^ 4 := by linear_combination (x 2 ^ 2 + x 0 ^ 2) * c
  rw [mem3 x 0]
  simp only [zero_add, b4, c4, b, c]
  exact ⟨by linear_combination x 0 * a, by linear_combination x 1 * a, by linear_combination x 2 * a⟩

/-- a fixed point without a coordinate `0`: the three squares are equal, or exactly two are equal and the third one is `-(p + q)/p` times as large -/
theorem fixed_ne (o : Ok α β γ δ) {x : Fin 3 → ℂ} (h : ∀ i, x i ≠ 0) (hx : x ∈ VT (T4 α β γ δ)) :
    ((α + 2 * β + 2 * γ + δ) * x 0 ^ 4 = 1 ∧ x 1 ^ 2 = x 0 ^ 2 ∧ x 2 ^ 2 = x 0 ^ 2) ∨
    ∃ i, x (i + 2) ^ 2 = x (i + 1) ^ 2 ∧ (α - γ) * x i ^ 2 = -(α - γ + (β - δ)) * x (i + 1) ^ 2 ∧ x i ^ 2 ≠ x (i + 1) ^ 2 := by
  obtain ⟨e0, e1, e2⟩ := (mem3 x 0).mp hx
  have q0 := mul_left_cancel₀ (h 0) (e0.trans (mul_one _).symm)
  have q1 := mul_left_cancel₀ (h (0 + 1)) (e1.trans (mul_one _).symm)
  have q2 := mul_left_cancel₀ (h (0 + 2)) (e2.trans (mul_one _).symm)
  simp only [zero_add] at q0 q1 q2
  have d01 : (x 0 ^ 2 - x 1 ^ 2) * ((α - γ) * (x 0 ^ 2 + x 1 ^ 2) + (β - δ) * x 2 ^ 2) = 0 := by linear_combination q0 - q1
  have d12 : (x 1 ^ 2 - x 2 ^ 2) * ((α - γ) * (x 1 ^ 2 + x 2 ^ 2) + (β - δ) * x 0 ^ 2) = 0 := by linear_combination q1 - q2
  by_cases h01 : x 0 ^ 2 = x 1 ^ 2
  · by_cases h12 : x 1 ^ 2 = x 2 ^ 2
    · refine Or.inl ⟨?_, h01.symm, (h01.trans h12).symm⟩
      have e4 : ∀ z : ℂ, z ^ 4 = (z ^ 2) ^ 2 := fun z => by ring
      rw [e4, e4 (x 1), e4 (x 2), ← h12, ← h01] at q0
      linear_combination q0
    · have h3 := (mul_eq_zero.mp d12).resolve_left (sub_ne_zero.mpr h12)
      exact Or.inr ⟨2, h01.symm, by change (α - γ) * x 2 ^ 2 = -(α - γ + (β - δ)) * x 0 ^ 2; linear_combination h3 + (α - γ) * h01, fun h => h12 (h01.symm.trans h.symm)⟩
  · have h3 := (mul_eq_zero.mp d01).resolve_left (sub_ne_zero.mpr h01)
    by_cases h12 : x 1 ^ 2 = x 2 ^ 2
    · exact Or.inr ⟨0, h12.symm, by change (α - γ) * x 0 ^ 2 = -(α - γ + (β - δ)) * x 1 ^ 2; linear_combination h3 + (β - δ) * h12, h01⟩
    · by_cases h20 : x 2 ^ 2 = x 0 ^ 2
      · exact Or.inr ⟨1, h20.symm, by change (α - γ) * x 1 ^ 2 = -(α - γ + (β - δ)) * x 2 ^ 2; linear_combination h3 + (α - γ) * h20, h12⟩
      · have h4 := (mul_eq_zero.mp d12).resolve_left (sub_ne_zero.mpr h12)
        have h5 : (α - γ - (β - δ)) * (x 2 ^ 2 - x 0 ^ 2) = 0 := by linear_combination h4 - h3
        exact absurd ((mul_eq_zero.mp h5).resolve_left (sub_ne_zero.mpr o.pq)) (sub_ne_zero.mpr h20)

/-! ## The differential -/
theorem J_row (x u : Fin 3 → ℂ) (i : Fin 3) : ((Matrix.of fun i j => eval x (pderiv j (T4 α β γ δ i))) *ᵥ u) i =
    u i * (α * x i ^ 4 + β * x i ^ 2 * (x (i + 1) ^ 2 + x (i + 2) ^ 2) + γ * (x (i + 1) ^ 4 + x (i + 2) ^ 4) + δ * x (i + 1) ^ 2 * x (i + 2) ^ 2) +
    x i * (2 * α * x i ^ 2 * (2 * x i * u i) + β * (2 * x i * u i) * (x (i + 1) ^ 2 + x (i + 2) ^ 2) + β * x i ^ 2 * (2 * x (i + 1) * u (i + 1) + 2 * x (i + 2) * u (i + 2)) +
      2 * γ * (x (i + 1) ^ 2 * (2 * x (i + 1) * u (i + 1)) + x (i + 2) ^ 2 * (2 * x (i + 2) * u (i + 2))) +
      δ * (2 * x (i + 1) * u (i + 1) * x (i + 2) ^ 2 + x (i + 1) ^ 2 * (2 * x (i + 2) * u (i + 2)))) := by
  have d : ∀ i j : Fin 3, pderiv i (X j : MvPolynomial (Fin 3) ℂ) = if i = j then 1 else 0 := fun i j => by rw [pderiv_X, Pi.single_apply]; simp only [eq_comm]
  rw [mv3]
  revert i
  refine all3 ?_ ?_ ?_
  · simp [T4, Derivation.leibniz, Derivation.leibniz_pow, d]; ring
  · simp [T4, Derivation.leibniz, Derivation.leibniz_pow, d, show (1 + 1 : Fin 3) = 2 by decide, show (1 + 2 : Fin 3) = 0 by decide]; ring
  · simp [T4, Derivation.leibniz, Derivation.leibniz_pow, d, show (2 + 1 : Fin 3) = 0 by decide, show (2 + 2 : Fin 3) = 1 by decide]; ring

/-- a fixed point with a coordinate `0` is simple if `p + q ≠ 0`, and also if it is not one of the points `Bad` -/
theorem simple_zero (o : Ok α β γ δ) {x : Fin 3 → ℂ} (hx : x ∈ VT (T4 α β γ δ)) (h : ∃ i, x i = 0) (hb : α - γ + (β - δ) ≠ 0 ∨ ¬ Bad x) (u : Fin 3 → ℂ)
    (hu : (Matrix.of fun i j => eval x (pderiv j (T4 α β γ δ i))) *ᵥ u = u) : u = 0 := by
  obtain ⟨i, hi⟩ := h
  have r0 := congrFun hu i; have r1 := congrFun hu (i + 1); have r2 := congrFun hu (i + 2)
  have hB : x (i + 1) ≠ 0 → x (i + 2) ^ 2 = x (i + 1) ^ 2 → Bad x := fun a b => ⟨i, hi, a, b⟩
  obtain ⟨-, e1, e2⟩ := (mem3 x i).mp hx
  rw [J_row] at r0 r1 r2
  rw [a11, a12] at r1; rw [a21, a22] at r2
  rw [hi] at r0 r1 r2 e1 e2
  suffices h : u i = 0 ∧ u (i + 1) = 0 ∧ u (i + 2) = 0 from funext ((all_cov (P := fun j => u j = 0) i).mpr h)
  generalize x (i + 1) = b at *
  generalize x (i + 2) = c at *
  generalize u i = w at *
  generalize u (i + 1) = s at *
  generalize u (i + 2) = t at *
  by_cases b0 : b = 0
  · by_cases c0 : c = 0
    · rw [b0, c0] at r0 r1 r2
      exact ⟨by linear_combination -r0, by linear_combination -r1, by linear_combination -r2⟩
    · rw [b0] at r0 r1 r2 e2
      have q : α * c ^ 4 = 1 := mul_left_cancel₀ c0 (by linear_combination e2)
      have g : (γ - α) * c ^ 4 ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (sub_ne_zero.mp o.p).symm) (pow_ne_zero 4 c0)
      exact ⟨(mul_eq_zero.mp (by linear_combination r0 - w * q : w * ((γ - α) * c ^ 4) = 0)).resolve_right g,
        (mul_eq_zero.mp (by linear_combination r1 - s * q : s * ((γ - α) * c ^ 4) = 0)).resolve_right g, by linear_combination r2 / 4 - 5 / 4 * t * q⟩
  · by_cases c0 : c = 0
    · rw [c0] at r0 r1 r2 e1
      have q : α * b ^ 4 = 1 := mul_left_cancel₀ b0 (by linear_combination e1)
      have g : (γ - α) * b ^ 4 ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (sub_ne_zero.mp o.p).symm) (pow_ne_zero 4 b0)
      exact ⟨(mul_eq_zero.mp (by linear_combination r0 - w * q : w * ((γ - α) * b ^ 4) = 0)).resolve_right g, by linear_combination r1 / 4 - 5 / 4 * s * q,
        (mul_eq_zero.mp (by linear_combination r2 - t * q : t * ((γ - α) * b ^ 4) = 0)).resolve_right g⟩
    · have q1 : α * b ^ 4 + β * b ^ 2 * c ^ 2 + γ * c ^ 4 = 1 := mul_left_cancel₀ b0 (by linear_combination e1)
      have q2 : α * c ^ 4 + β * c ^ 2 * b ^ 2 + γ * b ^ 4 = 1 := mul_left_cancel₀ c0 (by linear_combination e2)
      have p1 : 2 * α * b ^ 2 * (2 * b * s) + β * (2 * b * s) * c ^ 2 + β * b ^ 2 * (2 * c * t) + 2 * γ * (c ^ 2 * (2 * c * t)) = 0 :=
        mul_left_cancel₀ b0 (by linear_combination r1 - s * q1)
      have p2 : 2 * α * c ^ 2 * (2 * c * t) + β * (2 * c * t) * b ^ 2 + β * c ^ 2 * (2 * b * s) + 2 * γ * (b ^ 2 * (2 * b * s)) = 0 :=
        mul_left_cancel₀ c0 (by linear_combination r2 - t * q2)
      have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 b0
      have fin : ∀ U V : ℂ, U + V = 0 → U - V = 0 → U = 0 ∧ V = 0 := fun U V a b => ⟨by linear_combination (a + b) / 2, by linear_combination (a - b) / 2⟩
      have h3 : (α - γ) * ((b ^ 2 - c ^ 2) * (b ^ 2 + c ^ 2)) = 0 := by linear_combination q1 - q2
      rcases mul_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left o.p) with h4 | h4
      · have hc : c ^ 2 = b ^ 2 := by linear_combination -h4
        rw [hc] at p1 p2
        have hs := (mul_eq_zero.mp (by linear_combination (p1 + p2) / 2 : (α + β + γ) * b ^ 2 * (2 * b * s + 2 * c * t) = 0)).resolve_left (mul_ne_zero o.s hb2)
        have hd := (mul_eq_zero.mp (by linear_combination (p1 - p2) / 2 : (α - γ) * b ^ 2 * (2 * b * s - 2 * c * t) = 0)).resolve_left (mul_ne_zero o.p hb2)
        obtain ⟨f1, f2⟩ := fin _ _ hs hd
        have hpq : α - γ + (β - δ) ≠ 0 := hb.resolve_right (not_not.mpr (hB b0 hc))
        have h0 : w * ((α - γ + (β - δ)) * b ^ 4) = 0 := by linear_combination -r0 + w * q1 + (w * (δ - β) * b ^ 2) * hc
        exact ⟨(mul_eq_zero.mp h0).resolve_right (mul_ne_zero hpq (pow_ne_zero 4 b0)), (mul_eq_zero.mp f1).resolve_left (mul_ne_zero two_ne_zero b0),
          (mul_eq_zero.mp f2).resolve_left (mul_ne_zero two_ne_zero c0)⟩
      · have hc : c ^ 2 = -b ^ 2 := by linear_combination h4
        rw [hc] at p1 p2
        have hs := (mul_eq_zero.mp (by linear_combination (p1 - p2) / 2 : (α - γ) * b ^ 2 * (2 * b * s + 2 * c * t) = 0)).resolve_left (mul_ne_zero o.p hb2)
        have hd := (mul_eq_zero.mp (by linear_combination (p1 + p2) / 2 : (α - β + γ) * b ^ 2 * (2 * b * s - 2 * c * t) = 0)).resolve_left (mul_ne_zero o.d hb2)
        obtain ⟨f1, f2⟩ := fin _ _ hs hd
        have h0 : w * ((α - γ - (β - δ)) * b ^ 4) = 0 := by linear_combination -r0 + w * q1 + (w * (δ - β) * b ^ 2) * hc
        exact ⟨(mul_eq_zero.mp h0).resolve_right (mul_ne_zero (sub_ne_zero.mpr o.pq) (pow_ne_zero 4 b0)), (mul_eq_zero.mp f1).resolve_left (mul_ne_zero two_ne_zero b0),
          (mul_eq_zero.mp f2).resolve_left (mul_ne_zero two_ne_zero c0)⟩

/-- the equations of the kernel at a fixed point without a coordinate `0`, for the vector `U_i = 2 x_i u_i` -/
theorem rows {x : Fin 3 → ℂ} (hx : x ∈ VT (T4 α β γ δ)) (h : ∀ i, x i ≠ 0) {u : Fin 3 → ℂ} (hu : (Matrix.of fun i j => eval x (pderiv j (T4 α β γ δ i))) *ᵥ u = u) (i : Fin 3) :
    2 * α * x i ^ 2 * (2 * x i * u i) + β * (2 * x i * u i) * (x (i + 1) ^ 2 + x (i + 2) ^ 2) + β * x i ^ 2 * (2 * x (i + 1) * u (i + 1) + 2 * x (i + 2) * u (i + 2)) +
      2 * γ * (x (i + 1) ^ 2 * (2 * x (i + 1) * u (i + 1)) + x (i + 2) ^ 2 * (2 * x (i + 2) * u (i + 2))) +
      δ * (2 * x (i + 1) * u (i + 1) * x (i + 2) ^ 2 + x (i + 1) ^ 2 * (2 * x (i + 2) * u (i + 2))) = 0 := by
  have r := congrFun hu i
  rw [J_row] at r
  have q := mul_left_cancel₀ (h i) (((mem3 x i).mp hx).1.trans (mul_one _).symm)
  rw [q] at r
  exact (mul_eq_zero.mp (by linear_combination r)).resolve_left (h i)

theorem of_U {x u : Fin 3 → ℂ} (h : ∀ i, x i ≠ 0) (i : Fin 3) (h0 : 2 * x i * u i = 0) (h1 : 2 * x (i + 1) * u (i + 1) = 0) (h2 : 2 * x (i + 2) * u (i + 2) = 0) : u = 0 := by
  have k : ∀ j, 2 * x j * u j = 0 → u j = 0 := fun j hj => (mul_eq_zero.mp hj).resolve_left (mul_ne_zero two_ne_zero (h j))
  exact funext ((all_cov (P := fun j => u j = 0) i).mpr ⟨k _ h0, k _ h1, k _ h2⟩)

theorem simple_eq (o : Ok α β γ δ) (h2 : 2 * (α - γ) + (β - δ) ≠ 0) {x : Fin 3 → ℂ} (hE : (α + 2 * β + 2 * γ + δ) * x 0 ^ 4 = 1 ∧ x 1 ^ 2 = x 0 ^ 2 ∧ x 2 ^ 2 = x 0 ^ 2)
    (u : Fin 3 → ℂ) (hu : (Matrix.of fun i j => eval x (pderiv j (T4 α β γ δ i))) *ᵥ u = u) : u = 0 := by
  have h := E_ne hE
  have r := rows (E_mem hE) h hu
  have r0 := r 0; have r1 := r 1; have r2 := r 2
  simp only [zero_add, show (1 + 1 : Fin 3) = 2 by decide, show (1 + 2 : Fin 3) = 0 by decide, show (2 + 1 : Fin 3) = 0 by decide, show (2 + 2 : Fin 3) = 1 by decide, hE.2.1, hE.2.2] at r0 r1 r2
  have hB : x 0 ^ 2 ≠ 0 := pow_ne_zero 2 (h 0)
  suffices hh : 2 * x 0 * u 0 = 0 ∧ 2 * x 1 * u 1 = 0 ∧ 2 * x 2 * u 2 = 0 from of_U h 0 hh.1 hh.2.1 hh.2.2
  generalize 2 * x 0 * u 0 = U at *
  generalize 2 * x 1 * u 1 = V at *
  generalize 2 * x 2 * u 2 = W at *
  have s1 := (mul_eq_zero.mp (by linear_combination r0 - r1 : (2 * (α - γ) + (β - δ)) * x 0 ^ 2 * (U - V) = 0)).resolve_left (mul_ne_zero h2 hB)
  have s2 := (mul_eq_zero.mp (by linear_combination r1 - r2 : (2 * (α - γ) + (β - δ)) * x 0 ^ 2 * (V - W) = 0)).resolve_left (mul_ne_zero h2 hB)
  have s3 := (mul_eq_zero.mp (by linear_combination (r0 + r1 + r2) / 2 : (α + 2 * β + 2 * γ + δ) * x 0 ^ 2 * (U + V + W) = 0)).resolve_left (mul_ne_zero o.k hB)
  exact ⟨by linear_combination (s3 + 2 * s1 + s2) / 3, by linear_combination (s3 - s1 + s2) / 3, by linear_combination (s3 - s1 - 2 * s2) / 3⟩

theorem simple_move (o : Ok α β γ δ) {x : Fin 3 → ℂ} (hx : x ∈ VT (T4 α β γ δ)) (h : ∀ i, x i ≠ 0) {i : Fin 3} (h1 : x (i + 2) ^ 2 = x (i + 1) ^ 2)
    (h2 : (α - γ) * x i ^ 2 = -(α - γ + (β - δ)) * x (i + 1) ^ 2) (h3 : x i ^ 2 ≠ x (i + 1) ^ 2)
    (u : Fin 3 → ℂ) (hu : (Matrix.of fun i j => eval x (pderiv j (T4 α β γ δ i))) *ᵥ u = u) : u = 0 := by
  have r0 := rows hx h hu i; have r1 := rows hx h hu (i + 1); have r2 := rows hx h hu (i + 2)
  rw [a11, a12] at r1; rw [a21, a22] at r2
  have q := mul_left_cancel₀ (h (i + 1)) (((mem3 x i).mp hx).2.1.trans (mul_one _).symm)
  have q4 : ∀ z : ℂ, z ^ 4 = (z ^ 2) ^ 2 := fun z => by ring
  simp only [q4] at q
  have hY : x (i + 1) ^ 2 ≠ 0 := pow_ne_zero 2 (h (i + 1))
  have hp := o.p
  have hpq := sub_ne_zero.mpr o.pq
  rw [h1] at r0 r1 r2 q
  suffices hh : 2 * x i * u i = 0 ∧ 2 * x (i + 1) * u (i + 1) = 0 ∧ 2 * x (i + 2) * u (i + 2) = 0 from of_U h i hh.1 hh.2.1 hh.2.2
  clear hx hu h
  generalize 2 * x i * u i = U at *
  generalize 2 * x (i + 1) * u (i + 1) = V at *
  generalize 2 * x (i + 2) * u (i + 2) = W at *
  generalize x i ^ 2 = Z at *
  generalize x (i + 1) ^ 2 = Y at *
  have h5 : 2 * (α - γ) + (β - δ) ≠ 0 := fun h => h3 (mul_left_cancel₀ hp (by linear_combination h2 - Y * h))
  have s1 : W = V := by
    have : (Y * ((2 * (α - γ) + (β - δ)) * (α - γ - (β - δ)))) * (V - W) = 0 := by
      linear_combination (α - γ) * (r1 - r2) - (β - δ) * (V - W) * h2
    linear_combination -((mul_eq_zero.mp this).resolve_left (mul_ne_zero hY (mul_ne_zero h5 hpq)))
  rw [s1] at r0 r1
  have s2 : (α - γ) * U = -(α - γ + (β - δ)) * V := by
    have : (Y - Z) * ((α - γ) * (V + U) + (β - δ) * V) = 0 := by linear_combination r1 - r0 - (V - U) * h2
    linear_combination (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h3.symm)
  have s3 : Y * U = Z * V := mul_left_cancel₀ hp (by linear_combination Y * s2 - V * h2)
  have s4 : V = 0 := by linear_combination -V * q + Y * r1 / 2 - (β * Y + 2 * γ * Z + δ * Y) * s3 / 2
  refine ⟨?_, s4, s1.trans s4⟩
  rw [s4, mul_zero] at s3
  exact (mul_eq_zero.mp s3).resolve_left hY


/-! ## The number of the fixed points -/

/-- a fixed point without a coordinate `0` and with three equal squares, if `p + q = 0` or `2 p + q = 0` -/
theorem only_E (o : Ok α β γ δ) (h0 : (α - γ + (β - δ)) * (2 * (α - γ) + (β - δ)) = 0) {x : Fin 3 → ℂ} (h : ∀ i, x i ≠ 0) (hx : x ∈ VT (T4 α β γ δ)) :
    (α + 2 * β + 2 * γ + δ) * x 0 ^ 4 = 1 ∧ x 1 ^ 2 = x 0 ^ 2 ∧ x 2 ^ 2 = x 0 ^ 2 := by
  refine (fixed_ne o h hx).resolve_right ?_
  rintro ⟨i, -, h2, h3⟩
  rcases mul_eq_zero.mp h0 with h4 | h4
  · exact mul_ne_zero o.p (pow_ne_zero 2 (h i)) (by linear_combination h2 - x (i + 1) ^ 2 * h4)
  · exact h3 (mul_left_cancel₀ o.p (by linear_combination h2 - x (i + 1) ^ 2 * h4))

theorem n77 (o : Ok α β γ δ) (h0 : (α - γ + (β - δ)) * (2 * (α - γ) + (β - δ)) = 0) : (VT (T4 α β γ δ)).ncard = 77 := by
  obtain ⟨D, cD, mD⟩ := exists_E o
  have e : VT (T4 α β γ δ) = {x | x ∈ VT (T4 α β γ δ) ∧ ∃ i, x i = 0} ∪ (D : Set (Fin 3 → ℂ)) := by
    ext x; constructor
    · intro hx
      by_cases h : ∃ i, x i = 0
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ((mD x).mpr (only_E o h0 (not_exists.mp h) hx))
    · rintro (h | h)
      · exact h.1
      · exact E_mem ((mD x).mp h)
  rw [e, Set.ncard_union_eq _ (Set.finite_of_ncard_pos (by rw [n61 o]; norm_num)) D.finite_toSet, n61 o, Set.ncard_coe_finset, cD]
  rw [Set.disjoint_left]; rintro x ⟨-, i, hi⟩ h
  exact E_ne ((mD x).mp h) i hi

theorem all_simple (o : Ok α β γ δ) (h0 : (α - γ + (β - δ)) * (2 * (α - γ) + (β - δ)) ≠ 0) : ∀ x ∈ VT (T4 α β γ δ), ∀ u : Fin 3 → ℂ,
    (Matrix.of fun i j => eval x (pderiv j (T4 α β γ δ i))) *ᵥ u = u → u = 0 := fun x hx u hu => by
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp h0
  by_cases h : ∃ i, x i = 0
  · exact simple_zero o hx h (Or.inl h1) u hu
  · rcases fixed_ne o (not_exists.mp h) hx with hE | ⟨i, a, b, c⟩
    · exact simple_eq o h2 hE u hu
    · exact simple_move o hx (not_exists.mp h) a b c u hu

theorem n125 (hz : ∀ x, (∀ i, eval x (T4 α β γ δ i) = 0) → x = 0) (h0 : (α - γ + (β - δ)) * (2 * (α - γ) + (β - δ)) ≠ 0) :
    (∀ x ∈ VT (T4 α β γ δ), mult (T4 α β γ δ) x = 1) ∧ (VT (T4 α β γ δ)).ncard = 125 := by
  have := (quot_finrank (by norm_num) hom hz).1
  have hfin := VT_finite (by norm_num) hom hz
  have hsum := sum_mult (by norm_num) hom hz
  have h1 : ∀ x ∈ VT (T4 α β γ δ), mult (T4 α β γ δ) x = 1 := fun x hx => (mult_eq_one_iff hx).mpr (all_simple (ok hz) h0 x hx)
  refine ⟨h1, ?_⟩
  rw [finsum_mem_congr rfl h1, finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_const, ← Set.ncard_eq_toFinset_card _ hfin] at hsum
  simpa using hsum

/-- **The equivariant maps of degree 5** for the group `S_4` of Example 2.1 are the maps `T4 α β γ δ`, with the printed coordinates. Hand proof, fidelity: the head of this file. -/
theorem equivariant_maps :
    (∀ T : Fin 3 → MvPolynomial (Fin 3) ℂ, T ∈ EqMaps (P6R95.cx W4) 5 ↔ ∃ α β γ δ, T = T4 α β γ δ) ∧
    ∀ α β γ δ x y z : ℂ, (fun i => eval ![x, y, z] (T4 α β γ δ i)) =
      ![x * (α * x ^ 4 + β * x ^ 2 * (y ^ 2 + z ^ 2) + γ * (y ^ 4 + z ^ 4) + δ * y ^ 2 * z ^ 2),
        y * (α * y ^ 4 + β * y ^ 2 * (x ^ 2 + z ^ 2) + γ * (x ^ 4 + z ^ 4) + δ * x ^ 2 * z ^ 2),
        z * (α * z ^ 4 + β * z ^ 2 * (y ^ 2 + x ^ 2) + γ * (y ^ 4 + x ^ 4) + δ * y ^ 2 * x ^ 2)] := by
  refine ⟨fun T => ⟨normal, fun ⟨a, b, c, d, h⟩ => by rw [h]; exact mem_eq⟩, fun a b c d x y z => funext (all3 ?_ ?_ ?_)⟩ <;> rw [ev]
  · simp
  · rw [show (1 + 1 : Fin 3) = 2 by decide, show (1 + 2 : Fin 3) = 0 by decide]; simp; ring_nf; simp
  · rw [show (2 + 1 : Fin 3) = 0 by decide, show (2 + 2 : Fin 3) = 1 by decide]; simp; ring_nf; simp

/-- **The number of the fixed points of a system**: 125 (and then the system is reduced) if `(p + q)(2p + q) ≠ 0`, and 77 if `p + q = 0` or `2p + q = 0`; `p = α - γ` is not 0, `q = β - δ`. Hand proof, fidelity: the head of this file. -/
theorem fixed_points {α β γ δ : ℂ} (hT : IsSystem (P6R95.cx W4) 5 (T4 α β γ δ)) :
    let p := α - γ
    let q := β - δ
    p ≠ 0 ∧
    ((p + q) * (2 * p + q) ≠ 0 → PaperP.Reduced (T4 α β γ δ) ∧ (∀ x ∈ VT (T4 α β γ δ), mult (T4 α β γ δ) x = 1) ∧ (VT (T4 α β γ δ)).ncard = 125) ∧
    (p + q = 0 → (VT (T4 α β γ δ)).ncard = 77) ∧ (2 * p + q = 0 → (VT (T4 α β γ δ)).ncard = 77) ∧
    ((VT (T4 α β γ δ)).ncard = 77 ↔ p + q = 0 ∨ 2 * p + q = 0) := by
  intro p q
  have o := ok hT.2
  refine ⟨o.p, fun h => ⟨all_simple o h, n125 hT.2 h⟩, fun h => n77 o (mul_eq_zero.mpr (Or.inl h)), fun h => n77 o (mul_eq_zero.mpr (Or.inr h)), fun h => ?_, fun h => n77 o (mul_eq_zero.mpr h)⟩
  by_contra hc
  have := (n125 hT.2 (fun h0 => hc (mul_eq_zero.mp h0))).2
  omega

/-- **For `S_4` and `k = 1` the least number of fixed points is 77**: every system of degree 5 has 125 or 77 fixed points, and both numbers occur (77 for the second system of Section 2, 125 for `(x^5, y^5, z^5)`). Hand proof, fidelity: the head of this file. -/
theorem least_number :
    (∀ T, IsSystem (P6R95.cx W4) 5 T → (VT T).ncard = 125 ∨ (VT T).ncard = 77) ∧ (∃ T, IsSystem (P6R95.cx W4) 5 T ∧ (VT T).ncard = 77) ∧
    ∃ T, IsSystem (P6R95.cx W4) 5 T ∧ (VT T).ncard = 125 := by
  refine ⟨fun T hT => ?_, ⟨_, NewSecond.system, NewSecond.second.2.2.1⟩, ?_⟩
  · obtain ⟨a, b, c, d, rfl⟩ := normal hT.1
    by_cases h : (a - c + (b - d)) * (2 * (a - c) + (b - d)) = 0
    · exact Or.inr (n77 (ok hT.2) h)
    · exact Or.inl (n125 hT.2 h).2
  · have hz : ∀ x : Fin 3 → ℂ, (∀ i, eval x (T4 1 0 0 0 i) = 0) → x = 0 := fun x h => funext fun i => by
      have := h i
      rw [ev] at this
      exact (pow_eq_zero_iff (n := 5) (by norm_num)).mp (by linear_combination this)
    exact ⟨_, ⟨mem_eq, hz⟩, (n125 hz (by norm_num)).2⟩

/-! ## The multiplicities of the points that are not simple -/

/-- a permutation followed by a diagonal matrix whose entries have one common square of square `1` does not lower the multiplicity -/
theorem mult_le (hz : ∀ x, (∀ i, eval x (T4 α β γ δ i) = 0) → x = 0) (σ : Equiv.Perm (Fin 3)) (η : Fin 3 → ℂ) {t : ℂ} (h2 : ∀ i, η i ^ 2 = t) (ht : t ^ 2 = 1) {x y : Fin 3 → ℂ}
    (h : ∀ k, y k = η k * x (σ k)) : mult (T4 α β γ δ) x ≤ mult (T4 α β γ δ) y := by
  have := (quot_finrank (by norm_num) hom hz).1
  have h0 : ∀ i, η i ≠ 0 := fun i hi => by
    have h3 := h2 i
    rw [hi] at h3
    rw [← h3] at ht; norm_num at ht
  have h5 := NewSecond.transport (T := T4 α β γ δ) σ η h0 (comm σ η h2 ht) x
  rwa [← funext h] at h5

/-- the points `Bad`: one coordinate `0`, and the two other squares are one number `X` with `(α + β + γ) X² = 1` -/
theorem bad_form {x : Fin 3 → ℂ} (hx : x ∈ VT (T4 α β γ δ)) (hb : Bad x) : ∃ (i : Fin 3) (A : ℂ), x i = 0 ∧ (∀ k, k ≠ i → x k ^ 2 = A) ∧ (α + β + γ) * A ^ 2 = 1 := by
  obtain ⟨i, h0, h1, h2⟩ := hb
  refine ⟨i, x (i + 1) ^ 2, h0, fun k hk => ?_, ?_⟩
  · rcases cov i k with rfl | rfl | rfl
    · exact absurd rfl hk
    · rfl
    · exact h2
  · have h3 := ((mem3 x i).mp hx).2.1
    have h4 : x (i + 2) ^ 4 = x (i + 1) ^ 4 := by linear_combination (x (i + 2) ^ 2 + x (i + 1) ^ 2) * h2
    rw [h0, h4, h2] at h3
    exact mul_left_cancel₀ h1 (by linear_combination h3)

theorem bad_le (hz : ∀ x, (∀ i, eval x (T4 α β γ δ i) = 0) → x = 0) {x y : Fin 3 → ℂ} (hx : x ∈ VT (T4 α β γ δ)) (hy : y ∈ VT (T4 α β γ δ)) (bx : Bad x) (bY : Bad y) :
    mult (T4 α β γ δ) x ≤ mult (T4 α β γ δ) y := by
  obtain ⟨i, A, i0, iA, sA⟩ := bad_form hx bx
  obtain ⟨j, B, j0, jB, sB⟩ := bad_form hy bY
  have A0 : A ≠ 0 := by rintro rfl; norm_num at sA
  have s0 : α + β + γ ≠ 0 := fun h => by rw [h, zero_mul] at sA; exact zero_ne_one sA
  have hσ : ∀ k, k ≠ j → Equiv.swap j i k ≠ i := fun k hk h => hk ((Equiv.swap j i).injective (h.trans (Equiv.swap_apply_left j i).symm))
  have xk : ∀ k, k ≠ j → x (Equiv.swap j i k) ≠ 0 := fun k hk h => A0 (by rw [← iA _ (hσ k hk), h]; norm_num)
  obtain ⟨r, hr⟩ := sqrt_ex (B / A)
  refine mult_le hz (Equiv.swap j i) (fun k => if k = j then r else y k / x (Equiv.swap j i k)) (t := B / A) (fun k => ?_) ?_ fun k => ?_
  · by_cases hk : k = j
    · simp only [hk, ite_true]; exact hr
    · simp only [hk, ite_false]; rw [div_pow, jB k hk, iA _ (hσ k hk)]
  · rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 2 A0)]
    exact mul_left_cancel₀ s0 (by rw [sA, sB])
  · by_cases hk : k = j
    · subst hk; simp [i0, j0]
    · simp only [hk, ite_false]; rw [div_mul_cancel₀ _ (xk k hk)]

theorem E_le (hz : ∀ x, (∀ i, eval x (T4 α β γ δ i) = 0) → x = 0) {x y : Fin 3 → ℂ} (hx : (α + 2 * β + 2 * γ + δ) * x 0 ^ 4 = 1 ∧ x 1 ^ 2 = x 0 ^ 2 ∧ x 2 ^ 2 = x 0 ^ 2)
    (hy : (α + 2 * β + 2 * γ + δ) * y 0 ^ 4 = 1 ∧ y 1 ^ 2 = y 0 ^ 2 ∧ y 2 ^ 2 = y 0 ^ 2) : mult (T4 α β γ δ) x ≤ mult (T4 α β γ δ) y := by
  have x0 := E_ne hx
  have xs : ∀ k, x k ^ 2 = x 0 ^ 2 := all3 rfl hx.2.1 hx.2.2
  have ys : ∀ k, y k ^ 2 = y 0 ^ 2 := all3 rfl hy.2.1 hy.2.2
  refine mult_le hz (Equiv.refl _) (fun k => y k / x k) (t := y 0 ^ 2 / x 0 ^ 2) (fun k => by rw [div_pow, xs, ys]) ?_ fun k => (div_mul_cancel₀ _ (x0 k)).symm
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 2 (pow_ne_zero 2 (x0 0)))]
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hx.1) (by linear_combination hy.1 - hx.1)

/-- if there are 77 fixed points, `a` of them have one multiplicity `m`, and the others are simple, then `77 - a + a m = 125` -/
theorem weigh (hz : ∀ x, (∀ i, eval x (T4 α β γ δ i) = 0) → x = 0) (P : (Fin 3 → ℂ) → Prop) (h77 : (VT (T4 α β γ δ)).ncard = 77) {a : ℕ}
    (ha : {x | x ∈ VT (T4 α β γ δ) ∧ P x}.ncard = a) (h1 : ∀ x ∈ VT (T4 α β γ δ), ¬ P x → mult (T4 α β γ δ) x = 1)
    (h2 : ∀ x ∈ VT (T4 α β γ δ), ∀ y ∈ VT (T4 α β γ δ), P x → P y → mult (T4 α β γ δ) x ≤ mult (T4 α β γ δ) y) :
    {x | x ∈ VT (T4 α β γ δ) ∧ ¬ P x}.ncard + a = 77 ∧ ∀ x ∈ VT (T4 α β γ δ), P x → {x | x ∈ VT (T4 α β γ δ) ∧ ¬ P x}.ncard + a * mult (T4 α β γ δ) x = 125 := by
  classical
  have hfin := VT_finite (by norm_num) hom hz
  have hsum := sum_mult (by norm_num) hom hz
  have ca : (hfin.toFinset.filter P).card = a := by rw [← ha, ← Set.ncard_coe_finset]; congr 1; ext x; simp
  have cb : (hfin.toFinset.filter fun x => ¬ P x).card = {x | x ∈ VT (T4 α β γ δ) ∧ ¬ P x}.ncard := by rw [← Set.ncard_coe_finset]; congr 1; ext x; simp
  have ct : hfin.toFinset.card = 77 := by rw [← h77, Set.ncard_eq_toFinset_card _ hfin]
  have cs := Finset.card_filter_add_card_filter_not (s := hfin.toFinset) P
  refine ⟨by omega, fun x hx px => ?_⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, ← Finset.sum_filter_add_sum_filter_not _ P] at hsum
  rw [Finset.sum_congr rfl fun y hy => (le_antisymm (h2 y (hfin.mem_toFinset.mp (Finset.mem_filter.mp hy).1) x hx (Finset.mem_filter.mp hy).2 px)
        (h2 x hx y (hfin.mem_toFinset.mp (Finset.mem_filter.mp hy).1) px (Finset.mem_filter.mp hy).2) : mult (T4 α β γ δ) y = mult (T4 α β γ δ) x),
      Finset.sum_congr rfl fun y hy => h1 y (hfin.mem_toFinset.mp (Finset.mem_filter.mp hy).1) (Finset.mem_filter.mp hy).2, Finset.sum_const, Finset.sum_const, ca, cb] at hsum
  simp only [smul_eq_mul, mul_one] at hsum
  norm_num at hsum
  omega

/-- **The multiplicities.** If `p + q = 0`, then 53 fixed points are simple and 24 have multiplicity three; if `2p + q = 0`, then 61 are simple and 16 have multiplicity four. Hand proof, fidelity: the head of this file. -/
theorem multiplicities {α β γ δ : ℂ} (hT : IsSystem (P6R95.cx W4) 5 (T4 α β γ δ)) :
    let p := α - γ
    let q := β - δ
    let T := T4 α β γ δ
    (p + q = 0 → {x | x ∈ VT T ∧ mult T x = 1}.ncard = 53 ∧ {x | x ∈ VT T ∧ mult T x = 3}.ncard = 24 ∧ ∀ x ∈ VT T, (mult T x = 1 ∨ mult T x = 3) ∧ (mult T x = 3 ↔ Bad x)) ∧
    (2 * p + q = 0 → {x | x ∈ VT T ∧ mult T x = 1}.ncard = 61 ∧ {x | x ∈ VT T ∧ mult T x = 4}.ncard = 16 ∧ ∀ x ∈ VT T, (mult T x = 1 ∨ mult T x = 4) ∧ (mult T x = 4 ↔ ∀ i, x i ≠ 0)) := by
  intro p q T
  have hz := hT.2
  have o := ok hz
  have : Module.Finite ℂ (MvPolynomial (Fin 3) ℂ ⧸ PARKSTRONG.pideal T) := (quot_finrank (by norm_num) hom hz).1
  -- the last step, for both cases
  have fin : ∀ (P : (Fin 3 → ℂ) → Prop) (m b a : ℕ), 1 < m → {x | x ∈ VT T ∧ P x}.ncard = a → {x | x ∈ VT T ∧ ¬ P x}.ncard = b → (∀ x ∈ VT T, ¬ P x → mult T x = 1) → (∀ x ∈ VT T, P x → mult T x = m) →
      {x | x ∈ VT T ∧ mult T x = 1}.ncard = b ∧ {x | x ∈ VT T ∧ mult T x = m}.ncard = a ∧ ∀ x ∈ VT T, (mult T x = 1 ∨ mult T x = m) ∧ (mult T x = m ↔ P x) := by
    intro P m b a hm ha hb h1 h2
    have key : ∀ x ∈ VT T, (mult T x = 1 ↔ ¬ P x) ∧ (mult T x = m ↔ P x) := fun x hx => by
      by_cases hP : P x
      · have := h2 x hx hP
        exact ⟨iff_of_false (by omega) (not_not.mpr hP), iff_of_true this hP⟩
      · have := h1 x hx hP
        exact ⟨iff_of_true this hP, iff_of_false (by omega) hP⟩
    refine ⟨?_, ?_, fun x hx => ⟨?_, (key x hx).2⟩⟩
    · rw [← hb]; congr 1; ext x; exact and_congr_right fun hx => (key x hx).1
    · rw [← ha]; congr 1; ext x; exact and_congr_right fun hx => (key x hx).2
    · by_cases hP : P x
      · exact Or.inr (h2 x hx hP)
      · exact Or.inl (h1 x hx hP)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h0 : (α - γ + (β - δ)) * (2 * (α - γ) + (β - δ)) = 0 := mul_eq_zero.mpr (Or.inl h)
    have h2 : 2 * (α - γ) + (β - δ) ≠ 0 := fun h' => o.p (by have h : α - γ + (β - δ) = 0 := h; linear_combination h' - h)
    have s1 : ∀ x ∈ VT T, ¬ Bad x → mult T x = 1 := fun x hx hb => (mult_eq_one_iff hx).mpr fun u hu => by
      by_cases hc : ∃ i, x i = 0
      · exact simple_zero o hx hc (Or.inr hb) u hu
      · exact simple_eq o h2 (only_E o h0 (not_exists.mp hc) hx) u hu
    obtain ⟨w1, w2⟩ := weigh hz Bad (n77 o h0) (n24 o) s1 fun x hx y hy bx bY => bad_le hz hx hy bx bY
    have w1 : {x | x ∈ VT T ∧ ¬ Bad x}.ncard + 24 = 77 := w1
    refine fin Bad 3 53 24 (by norm_num) (n24 o) (by omega) s1 fun x hx hb => ?_
    have w3 : {x | x ∈ VT T ∧ ¬ Bad x}.ncard + 24 * mult T x = 125 := w2 x hx hb
    omega
  · have h0 : (α - γ + (β - δ)) * (2 * (α - γ) + (β - δ)) = 0 := mul_eq_zero.mpr (Or.inr h)
    have h1 : α - γ + (β - δ) ≠ 0 := fun h' => o.p (by have h : 2 * (α - γ) + (β - δ) = 0 := h; linear_combination h - h')
    have s1 : ∀ x ∈ VT T, ¬ (∀ i, x i ≠ 0) → mult T x = 1 := fun x hx hb => (mult_eq_one_iff hx).mpr fun u hu =>
      simple_zero o hx (by simpa using hb) (Or.inl h1) u hu
    obtain ⟨D, cD, mD⟩ := exists_E o
    have c16 : {x | x ∈ VT T ∧ ∀ i, x i ≠ 0}.ncard = 16 := by
      rw [← cD, ← Set.ncard_coe_finset]; congr 1; ext x
      exact ⟨fun hx => (mD x).mpr (only_E o h0 hx.2 hx.1), fun hx => ⟨E_mem ((mD x).mp hx), E_ne ((mD x).mp hx)⟩⟩
    obtain ⟨w1, w2⟩ := weigh hz (fun x => ∀ i, x i ≠ 0) (n77 o h0) c16 s1 fun x hx y hy bx bY => E_le hz (only_E o h0 bx hx) (only_E o h0 bY hy)
    have w1 : {x | x ∈ VT T ∧ ¬ ∀ i, x i ≠ 0}.ncard + 16 = 77 := w1
    refine fin (fun x => ∀ i, x i ≠ 0) 4 61 16 (by norm_num) c16 (by omega) s1 fun x hx hb => ?_
    have w3 : {x | x ∈ VT T ∧ ¬ ∀ i, x i ≠ 0}.ncard + 16 * mult T x = 125 := w2 x hx hb
    omega

/-! ## The two components -/
open GSTRONG (HomW RR ZOpen)
open GapComponent (Irr Sy)
open PaperP (IsSys Reduced)

theorem mem_hom {T : Fin 3 → MvPolynomial (Fin 3) ℂ} : T ∈ HomW W4 5 ↔ T ∈ EqMaps (P6R95.cx W4) 5 := by
  constructor
  · intro hT
    refine ⟨hT.1, fun w x => ?_⟩
    obtain ⟨w, rfl⟩ := HXP6R95Aux.e_surj w
    exact funext fun i => hT.2 w x i
  · intro hT
    exact ⟨hT.1, fun w x i => congrFun (hT.2 (HXP6R95Aux.e W4 w) x) i⟩

theorem isSys_iff {T : Fin 3 → MvPolynomial (Fin 3) ℂ} : IsSys W4 5 T ↔ IsSystem (P6R95.cx W4) 5 T := and_congr_left fun _ => mem_hom

/-- the value of the first coordinate at a point, as a linear form on the maps -/
noncomputable def ev0 (x : Fin 3 → ℂ) : HomW W4 5 →ₗ[ℂ] ℂ := (aeval x).toLinearMap ∘ₗ LinearMap.proj 0 ∘ₗ (HomW W4 5).subtype

theorem ev0_apply (x : Fin 3 → ℂ) (T : HomW W4 5) : ev0 x T = eval x (T.1 0) := by
  change aeval x (T.1 0) = _
  rw [aeval_def, eval, Algebra.algebraMap_self]; rfl

/-- the linear form `p + q` -/
noncomputable def L1 : HomW W4 5 →ₗ[ℂ] ℂ := ev0 ![1, 0, 0] + (2 : ℂ) • ev0 ![1, 1, 0] - ev0 ![1, Complex.I, 0] - ev0 ![1, 1, 1]

/-- the linear form `2 p + q` -/
noncomputable def L2 : HomW W4 5 →ₗ[ℂ] ℂ := (3 : ℂ) • ev0 ![1, 0, 0] + (3 / 2 : ℂ) • ev0 ![1, 1, 0] - (3 / 2 : ℂ) • ev0 ![1, Complex.I, 0] - ev0 ![1, 1, 1]

theorem L_val (T : HomW W4 5) {α β γ δ : ℂ} (h : T.1 = T4 α β γ δ) : L1 T = (α - γ) + (β - δ) ∧ L2 T = 2 * (α - γ) + (β - δ) := by
  have i4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  have i2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have e1 : ev0 ![1, 0, 0] T = α := by rw [ev0_apply, h, ev]; simp
  have e2 : ev0 ![1, 1, 0] T = α + β + γ := by rw [ev0_apply, h, ev]; simp
  have e3 : ev0 ![1, Complex.I, 0] T = α - β + γ := by rw [ev0_apply, h, ev]; simp [i4]; ring
  have e4 : ev0 ![1, 1, 1] T = α + 2 * β + 2 * γ + δ := by rw [ev0_apply, h, ev]; simp; ring
  constructor
  · simp only [L1, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, e1, e2, e3, e4]; ring
  · simp only [L2, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, e1, e2, e3, e4]; ring

theorem T1_eq : NewSecond.T1 = T4 1 0 0 1 := by
  refine funext (all3 ?_ ?_ ?_) <;> simp [T4, NewSecond.T1, show (1 + 1 : Fin 3) = 2 by decide, show (1 + 2 : Fin 3) = 0 by decide, show (2 + 1 : Fin 3) = 0 by decide, show (2 + 2 : Fin 3) = 1 by decide] <;> ring

theorem Tex_eq : Tex = T4 1 0 0 2 := by
  have c2 : (C 2 : MvPolynomial (Fin 3) ℂ) = 2 := map_ofNat C 2
  refine funext (all3 ?_ ?_ ?_) <;> simp [T4, Tex, c2, show (1 + 1 : Fin 3) = 2 by decide, show (1 + 2 : Fin 3) = 0 by decide, show (2 + 1 : Fin 3) = 0 by decide, show (2 + 2 : Fin 3) = 1 by decide] <;> ring

theorem Tex_sys : IsSys W4 5 Tex := ⟨⟨PLF1.Tex_hom, fun w x i => congrFun (PLF1.eqvT w x) i⟩, PLF1.Tex_zero⟩

/-- **The components.** The set of the systems that are not reduced has exactly two irreducible components, the systems with `p + q = 0` and the systems with `2p + q = 0`; the second one belongs to the hyperplane `H_v` for `v = (1,1,1)`. Hand proof, fidelity: the head of this file. -/
theorem components :
    let S : Set (HomW W4 5) := {T | IsSys W4 5 T.1}
    let N : Set (HomW W4 5) := {T | IsSys W4 5 T.1 ∧ ¬ Reduced T.1}
    let C1 : Set (HomW W4 5) := {T | T ∈ S ∧ L1 T = 0}
    let C2 : Set (HomW W4 5) := {T | T ∈ S ∧ L2 T = 0}
    (∀ (T : HomW W4 5) (α β γ δ : ℂ), T.1 = T4 α β γ δ → L1 T = (α - γ) + (β - δ) ∧ L2 T = 2 * (α - γ) + (β - δ)) ∧
    ZOpen S ∧ N = C1 ∪ C2 ∧ L1 ≠ 0 ∧ L2 ≠ 0 ∧ LinearMap.ker L1 ≠ LinearMap.ker L2 ∧ Disjoint C1 C2 ∧
    (∀ Z : Set (HomW W4 5), (Irr Z ∧ Z ⊆ N ∧ ∀ Z', Irr Z' → Z' ⊆ N → Z ⊆ Z' → Z' = Z) ↔ Z = C1 ∨ Z = C2) ∧
    (∃ T ∈ C1, T.1 = NewSecond.T1) ∧ (∃ T ∈ C2, T.1 = Tex) ∧
    ∀ T : HomW W4 5, ∃ l : ℂ, (∀ i, eval ![1, 1, 1] (T.1 i) = l * (![1, 1, 1] : Fin 3 → ℂ) i) ∧
      ∀ u : Fin 3 → ℂ, ![1, 1, 1] ⬝ᵥ u = 0 → (Matrix.of fun i j => eval ![1, 1, 1] (pderiv j (T.1 i))) *ᵥ u = (l + 2 * L2 T) • u := by
  intro S N C1 C2
  have nf : ∀ T : HomW W4 5, ∃ α β γ δ, T.1 = T4 α β γ δ := fun T => normal (mem_hom.mp T.2)
  -- the reduced systems
  have rr : ZOpen (RR W4 5) ∧ (RR W4 5).Nonempty ∧ ∀ T : HomW W4 5, T ∈ RR W4 5 ↔ IsSys W4 5 T.1 ∧ Reduced T.1 := by
    have h1 := GSTRONG.unit_RR_open W4 c4 0 finIrr isCox
    have h2 := PaperP.mem_RR_iff (c := c4) finIrr 0
    rw [ord_cox isCox] at h1 h2
    exact ⟨h1.1, h1.2, h2⟩
  obtain ⟨r1, r2, r3⟩ := rr
  have hS : S = Sy W4 5 := by ext T; exact and_iff_right T.2
  have oS : ZOpen S := by rw [hS]; exact GapComponent.sy_open
  have hN : N = S \ RR W4 5 := by
    ext T
    exact ⟨fun h => ⟨h.1, fun h' => h.2 ((r3 T).mp h').2⟩, fun h => ⟨h.1, fun h' => h.2 ((r3 T).mpr ⟨h.1, h'⟩)⟩⟩
  -- a system is not reduced on the two hyperplanes only
  have hU : N = C1 ∪ C2 := by
    ext T
    obtain ⟨α, β, γ, δ, hT⟩ := nf T
    obtain ⟨v1, v2⟩ := L_val T hT
    have key : ∀ hs : IsSys W4 5 T.1, Reduced T.1 ↔ (α - γ + (β - δ)) * (2 * (α - γ) + (β - δ)) ≠ 0 := fun hs => by
      rw [hT] at hs ⊢
      have hs' := isSys_iff.mp hs
      refine ⟨fun hr h0 => ?_, fun h0 => all_simple (ok hs'.2) h0⟩
      have := (quot_finrank (by norm_num) hom hs'.2).1
      have h77 := n77 (ok hs'.2) h0
      have hfin := VT_finite (by norm_num) hom hs'.2
      have hsum := sum_mult (by norm_num) hom hs'.2
      rw [finsum_mem_congr rfl fun x hx => (mult_eq_one_iff hx).mpr (hr x hx), finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_const, ← Set.ncard_eq_toFinset_card _ hfin, h77] at hsum
      norm_num at hsum
    constructor
    · rintro ⟨h1, h2⟩
      rw [key h1, not_not, mul_eq_zero, ← v1, ← v2] at h2
      exact h2.imp (fun h => ⟨h1, h⟩) fun h => ⟨h1, h⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> refine ⟨h1, fun hr => (key h1).mp hr ?_⟩
      · rw [← v1, h2, zero_mul]
      · rw [← v2, h2, mul_zero]
  -- the two examples
  have m1 : ∃ T ∈ C1, T.1 = NewSecond.T1 := by
    have h := isSys_iff.mpr NewSecond.system
    exact ⟨⟨_, h.1⟩, ⟨h, by rw [(L_val ⟨_, h.1⟩ T1_eq).1]; norm_num⟩, rfl⟩
  have m2 : ∃ T ∈ C2, T.1 = Tex := ⟨⟨_, Tex_sys.1⟩, ⟨Tex_sys, by rw [(L_val ⟨_, Tex_sys.1⟩ Tex_eq).2]; norm_num⟩, rfl⟩
  have dj : Disjoint C1 C2 := by
    rw [Set.disjoint_left]
    rintro T ⟨h1, h2⟩ ⟨-, h3⟩
    obtain ⟨α, β, γ, δ, hT⟩ := nf T
    obtain ⟨v1, v2⟩ := L_val T hT
    have h1 : IsSys W4 5 T.1 := h1
    rw [hT] at h1
    exact (ok (isSys_iff.mp h1).2).p (by linear_combination h3 - h2 - v2 + v1)
  obtain ⟨A, hA, eA⟩ := m1
  obtain ⟨B, hB, eB⟩ := m2
  have a2 : L2 A ≠ 0 := fun h => Set.disjoint_left.mp dj hA ⟨hA.1, h⟩
  have b1 : L1 B ≠ 0 := fun h => Set.disjoint_left.mp dj ⟨hB.1, h⟩ hB
  have n1 : L1 ≠ 0 := fun h => b1 (by rw [h]; rfl)
  have n2 : L2 ≠ 0 := fun h => a2 (by rw [h]; rfl)
  have x1 := GapComponent.maximal L1 n1 oS r1 r2 ⟨A, hA⟩ fun T h1 h2 h3 => by
    have h4 : T ∈ N := by rw [hU]; exact Or.inl ⟨h1, h2⟩
    exact h4.2 ((r3 T).mp h3).2
  have x2 := GapComponent.maximal L2 n2 oS r1 r2 ⟨B, hB⟩ fun T h1 h2 h3 => by
    have h4 : T ∈ N := by rw [hU]; exact Or.inr ⟨h1, h2⟩
    exact h4.2 ((r3 T).mp h3).2
  refine ⟨fun T _ _ _ _ h => L_val T h, oS, hU, n1, n2, fun h => a2 ?_, dj, fun Z => ⟨?_, ?_⟩, ⟨A, hA, eA⟩, ⟨B, hB, eB⟩, fun T => ?_⟩
  · have : A ∈ LinearMap.ker L1 := hA.2
    rw [h] at this; exact this
  · rintro ⟨h1, h2, h3⟩
    have h4 := h1.2 _ (GapComponent.poly_lin L1) _ (GapComponent.poly_lin L2) fun z hz => by
      have h5 := h2 hz
      rw [hU] at h5
      rcases h5 with h5 | h5
      · rw [h5.2, zero_mul]
      · rw [h5.2, mul_zero]
    rcases h4 with h4 | h4
    · exact Or.inl (h3 C1 x1.1 (by rw [hU]; exact Set.subset_union_left) fun z hz => ⟨(h2 hz).1, h4 z hz⟩).symm
    · exact Or.inr (h3 C2 x2.1 (by rw [hU]; exact Set.subset_union_right) fun z hz => ⟨(h2 hz).1, h4 z hz⟩).symm
  · rintro (rfl | rfl)
    · exact ⟨x1.1, by rw [hU]; exact Set.subset_union_left, fun Z' h1 h2 h3 => x1.2 Z' h1 (by rw [← hN]; exact h2) h3⟩
    · exact ⟨x2.1, by rw [hU]; exact Set.subset_union_right, fun Z' h1 h2 h3 => x2.2 Z' h1 (by rw [← hN]; exact h2) h3⟩
  · obtain ⟨α, β, γ, δ, hT⟩ := nf T
    obtain ⟨-, v2⟩ := L_val T hT
    have one : ∀ i, (![1, 1, 1] : Fin 3 → ℂ) i = 1 := all3 rfl rfl rfl
    refine ⟨α + 2 * β + 2 * γ + δ, fun i => by rw [hT, ev]; simp only [one]; ring, fun u hu => funext fun i => ?_⟩
    have hs : u i + u (i + 1) + u (i + 2) = 0 := by
      have h0 : u 0 + u 1 + u 2 = 0 := by rw [← hu]; simp [dotProduct, Fin.sum_univ_three]
      revert i; refine all3 ?_ ?_ ?_
      · exact h0
      · rw [show (1 + 1 : Fin 3) = 2 by decide, show (1 + 2 : Fin 3) = 0 by decide]; linear_combination h0
      · rw [show (2 + 1 : Fin 3) = 0 by decide, show (2 + 2 : Fin 3) = 1 by decide]; linear_combination h0
    rw [hT, J_row, v2]
    simp only [one, Pi.smul_apply, smul_eq_mul]
    linear_combination (2 * β + 4 * γ + 2 * δ) * hs

end StrongParking.LevelOneS4
