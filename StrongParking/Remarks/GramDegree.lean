/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.GramCheck

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The eigenvector of the product of the generators is on no mirror

## Hand proof

Let w be a primitive third root of unity, F = Q(w), r a primitive h-th root of unity.

1. (degree_ge) Q(r) is in F(r), so phi(h) <= [F(r) : Q] = 2 [F(r) : F]. So r has a degree of at least phi(h)/2 over F.

2. (orth_of_degree) Let 2 n <= phi(h), C v = r v, v not 0, C over F. The coordinates of v are independent over F (coord_indep, module RegularFromField). If a in Z[w]^n is orthogonal to v, then a^* G v = 0 is a relation over F, so a^* G = 0 and a = 0.

3. (orth_of_extra) Let v = T (1, r, .., r^(d-1)) with T over Z[w] and 2 d <= phi(h), and R = G T. If G(a, v) = 0, then a^* R (1, r, .., r^(d-1)) = 0, so a^* R = 0 by step 1. Then G' = G + R R^* has G'(a, a) = G(a, a). If G' has no vector of a norm at most N0 except 0, then no a with G(a, a) = N0 is orthogonal to v.

4. (exists_rho) For h = 3 k let s be a primitive h-th root of unity. Then s^k is w or w^2; in the second case take the inverse of s.

## Fidelity statement

* degree_ge, orth_of_degree, orth_of_extra, exists_rho say steps 1 to 4 for each n and h. emb hs (a i) is the complex number of the pair a i, ip G x y = x^* G y. No published theorem is a hypothesis.
-/

set_option autoImplicit false

namespace StrongParking.GramDegree

open Matrix Polynomial
open StrongParking.GramCheck
open MirrorBound (ip)
open scoped ComplexOrder

/-- For `h = 3 k` there is a primitive `h`-th root of unity with the `k`-th power `ω`. -/
theorem exists_rho {ω : ℂ} (hω : IsPrimitiveRoot ω 3) {k : ℕ} (hk : 0 < k) : ∃ ρ : ℂ, IsPrimitiveRoot ρ (3 * k) ∧ ρ ^ k = ω := by
  have h1 := Complex.isPrimitiveRoot_exp (3 * k) (by omega)
  set r := Complex.exp (2 * Real.pi * Complex.I / ((3 * k : ℕ) : ℂ))
  have h2 : IsPrimitiveRoot (r ^ k) 3 := h1.pow (by omega) (by ring)
  obtain ⟨i, hi, h3⟩ := h2.eq_pow_of_pow_eq_one hω.pow_eq_one
  interval_cases i
  · exact absurd (by simpa using h3.symm) (hω.ne_one (by norm_num))
  · exact ⟨r, h1, by simpa using h3⟩
  · refine ⟨r⁻¹, h1.inv, ?_⟩
    rw [inv_pow, ← h3]
    exact (eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact h2.pow_eq_one)).symm

/-- the field of the numbers `a + b ω` with rational `a, b` -/
noncomputable def Kf (ω : ℂ) : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {ω}

theorem finrank_adjoin {ρ : ℂ} {h : ℕ} (hh : 0 < h) (hρ : IsPrimitiveRoot ρ h) : Module.finrank ℚ (IntermediateField.adjoin ℚ {ρ}) = h.totient := by
  have h1 : IsIntegral ℚ ρ := (hρ.isIntegral hh).tower_top
  rw [IntermediateField.adjoin.finrank h1, ← Polynomial.cyclotomic_eq_minpoly_rat hρ hh, Polynomial.natDegree_cyclotomic]

/-- **The degree of a root of unity over the field of `ω`.** -/
theorem degree_ge {ω ρ : ℂ} (hω : IsPrimitiveRoot ω 3) {h : ℕ} (hh : 0 < h) (hρ : IsPrimitiveRoot ρ h) : h.totient ≤ 2 * (minpoly (Kf ω) ρ).natDegree := by
  have h1 : IsIntegral (Kf ω) ρ := (hρ.isIntegral hh).tower_top
  have h2 : Module.finrank ℚ (Kf ω) = 2 := by
    rw [Kf, finrank_adjoin (by norm_num) hω]; decide
  have h3 := IntermediateField.adjoin.finrank h1
  have : Module.Free (Kf ω) (IntermediateField.adjoin (Kf ω) {ρ}) := Module.Free.of_divisionRing _ _
  have h4 := Module.finrank_mul_finrank ℚ (Kf ω) (IntermediateField.adjoin (Kf ω) {ρ})
  have : FiniteDimensional ℚ (Kf ω) := Module.finite_of_finrank_pos (by rw [h2]; norm_num)
  have : FiniteDimensional (Kf ω) (IntermediateField.adjoin (Kf ω) {ρ}) := IntermediateField.adjoin.finiteDimensional h1
  have : FiniteDimensional ℚ (IntermediateField.adjoin (Kf ω) {ρ}) := FiniteDimensional.trans ℚ (Kf ω) _
  have h5 : IntermediateField.adjoin ℚ {ρ} ≤ (IntermediateField.adjoin (Kf ω) {ρ}).restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self (Kf ω) ρ))
  have h6 : Module.finrank ℚ (IntermediateField.adjoin ℚ {ρ}) ≤ Module.finrank ℚ (IntermediateField.adjoin (Kf ω) {ρ}) :=
    LinearMap.finrank_le_finrank_of_injective (f := (IntermediateField.inclusion h5).toLinearMap) (IntermediateField.inclusion h5).injective
  rw [finrank_adjoin hh hρ, ← h4, h2, h3] at h6
  exact h6

section
variable {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (hs : 1 + ω + ω ^ 2 = 0) {n : ℕ}

theorem emb_mem (x : Q) : emb hs x ∈ Kf ω := by
  rw [emb_apply]
  exact (Kf ω).add_mem (intCast_mem _ _) ((Kf ω).mul_mem (intCast_mem _ _) (IntermediateField.mem_adjoin_simple_self ℚ ω))

include hω in
/-- **No lattice vector is orthogonal to the eigenvector**, if the eigenvalue has a degree of at least `n` over the field of `ω`. -/
theorem orth_of_degree {G C : Matrix (Fin n) (Fin n) Q} (hH : (cm hs G).PosDef) {ρ : ℂ} {h : ℕ} (hh : 0 < h) (hρ : IsPrimitiveRoot ρ h) (hn : 2 * n ≤ h.totient)
    {v : Fin n → ℂ} (hv : v ≠ 0) (hc : cm hs C *ᵥ v = ρ • v) (a : Fin n → Q) (ha : a ≠ 0) : ip (cm hs G) (fun i => emb hs (a i)) v ≠ 0 := by
  intro h0
  have hdeg : n ≤ (minpoly (Kf ω).toSubfield ρ).natDegree := by
    have h1 := degree_ge hω hh hρ
    change n ≤ (minpoly (Kf ω) ρ).natDegree
    omega
  have h1 := RegularFromField.coord_indep (K := (Kf ω).toSubfield) (c := cm hs C) (fun i j => emb_mem hs _) hv hc hdeg
  have h2 : star (fun i => emb hs (a i)) ᵥ* cm hs G = fun j => emb hs (∑ i, cj (a i) * G i j) := by
    funext j; rw [vecMul, dotProduct, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, ← emb_cj hs hω]; rfl
  have h3 : ∑ j, emb hs (∑ i, cj (a i) * G i j) * v j = 0 := by
    rw [ip, dotProduct_mulVec] at h0
    rw [h2] at h0; exact h0
  have h4 := Fintype.linearIndependent_iff.mp h1 (fun j => ⟨emb hs (∑ i, cj (a i) * G i j), emb_mem hs _⟩) h3
  have h5 : ip (cm hs G) (fun i => emb hs (a i)) (fun i => emb hs (a i)) = 0 := by
    rw [ip, dotProduct_mulVec, h2, dotProduct]
    exact Finset.sum_eq_zero fun j _ => by rw [show emb hs (∑ i, cj (a i) * G i j) = 0 from congrArg Subtype.val (h4 j), zero_mul]
  have h6 := MirrorBound.ip_self hH h5
  exact ha (funext fun i => emb_inj hω hs (congrFun h6 i))

include hω in
/-- **The same with an extra form.** The eigenvector is `T (1, ρ, .., ρ^(d-1))`, where `ρ` has a degree of at least `d` over the field of `ω`, and the form `G' = G + R R^*`, `R = G T`, has no vector of the norm `N0` except `0`. -/
theorem orth_of_extra {G G' : Matrix (Fin n) (Fin n) Q} {d : ℕ} {T R : Matrix (Fin n) (Fin d) Q} (hR : G * T = R) (hG' : G' = G + R * cjT R)
    {q N0 : ℕ} {rows : Fin n → Row} (hgood : Good G' q N0 rows)
    {ρ : ℂ} {h : ℕ} (hh : 0 < h) (hρ : IsPrimitiveRoot ρ h) (hd : 2 * d ≤ h.totient)
    {v : Fin n → ℂ} (hv : v = cm hs T *ᵥ fun k => ρ ^ (k : ℕ)) (a : Fin n → Q) (ha : a ≠ 0)
    (hN : ip (cm hs G) (fun i => emb hs (a i)) (fun i => emb hs (a i)) = N0) : ip (cm hs G) (fun i => emb hs (a i)) v ≠ 0 := by
  intro h0
  set x : Fin n → ℂ := fun i => emb hs (a i) with hx
  have hdeg : d ≤ (minpoly (Kf ω) ρ).natDegree := by have h1 := degree_ge hω hh hρ; omega
  have h1 : LinearIndependent (Kf ω) fun k : Fin d => ρ ^ (k : ℕ) :=
    (linearIndependent_pow (K := Kf ω) ρ).comp (Fin.castLE hdeg) (Fin.castLE_injective hdeg)
  have h2 : star x ᵥ* cm hs R = fun k => emb hs (∑ i, cj (a i) * R i k) := by
    funext j; rw [vecMul, dotProduct, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, ← emb_cj hs hω]; rfl
  have h3 : ∑ k : Fin d, emb hs (∑ i, cj (a i) * R i k) * ρ ^ (k : ℕ) = 0 := by
    rw [ip, hv, mulVec_mulVec, ← cm_mul, hR, dotProduct_mulVec, h2] at h0; exact h0
  have h4 := Fintype.linearIndependent_iff.mp h1 (fun k => ⟨emb hs (∑ i, cj (a i) * R i k), emb_mem hs _⟩) h3
  have h5 : star x ᵥ* cm hs R = 0 := by rw [h2]; funext k; exact congrArg Subtype.val (h4 k)
  have h6 : cm hs G' = cm hs G + cm hs R * (cm hs R)ᴴ := by
    rw [hG', ← cm_cjT hω hs, ← cm_mul]; ext i j; simp only [cm, Matrix.map_apply, Matrix.add_apply, map_add]
  have h7 := good_min hω hs hgood a ha
  rw [← hx, h6, add_mulVec, dotProduct_add, ← mulVec_mulVec, dotProduct_mulVec (star x) (cm hs R), h5, zero_dotProduct, add_zero] at h7
  rw [ip] at hN
  rw [hN, Complex.natCast_re] at h7
  linarith

end

end StrongParking.GramDegree
