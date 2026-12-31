/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.ExampleH3H4
public import StrongParking.ExampleExponents

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Example 10.8: the condition on the root of unity for I_2(m), H_3, H_4 and G(3,1,2)

* `example_I2`, `example_H3`, `example_H4`, `example_G312` : the four parts of Example 10.8.

=== NOTATION
The numbers of statements and formulas are the numbers of the paper "The Strong Parking Conjecture for reflection groups".
ω_0 = `om k h` = e^(2πi/(kh)), and in Lean k is written k + 1 with a natural number k. ζ = `ze h` = e^(2πi/h). The six conditions of Theorem 10.1 for ω_0^u are, in this order: (1) `BijAll`, (2) `InjSome`, (3) `IsEig`, (4) `IsConj`, (5) `FixesQW`, (6) the congruence
with a codegree. `Dih m` is the group I_2(m) in the coordinates in which its rotations are diagonal. `Fam.G 3` is G(3,1,2), the group of the monomial 2×2 matrices with cube roots of unity. For a real reflection group W `P6R95.cx W` is W as a group of complex
matrices, and `HXP6R95Aux.e W c` is the matrix of c. `NCL.Sys W α s` says that α is a basis of simple roots of length 1 with the simple reflections s_i, which generate W, and that (α_i, α_j) = -cos(π/m_ij), m_ij the order of s_i s_j.

=== HAND PROOF (the computation of the example; completed from the Lean proof, after it)
The exponents. Let c = s_1 .. s_n. In the basis of the simple roots the matrix of s_i is 1 with the row i replaced; its entries are given by the Gram matrix. So the characteristic polynomial of c is a determinant.
I_2(m), p = 2cos(π/m): x^2 - (p^2 - 2) x + 1 = (x - ζ_m)(x - ζ_m^(m-1)), as p^2 - 2 = 2cos(2π/m).
H_3, φ = 2cos(π/5): (x + 1)(x^2 - φ x + 1) = (x - ζ_10)(x - ζ_10^5)(x - ζ_10^9).
H_4: x^4 - (φ-1)x^3 - (φ-1)x^2 - (φ-1)x + 1. Let a = 2cos(2π/30) and b = 2cos(22π/30). Then a + b = 4 cos(2π/5) cos(π/3) = φ - 1 and a b = 2cos(4π/5) + 2cos(2π/3) = -φ - 1. So the polynomial is (x^2 - a x + 1)(x^2 - b x + 1), and its
zeros are ζ_30^e with e = 1, 11, 19, 29.
Let N = m, 10, 30. The element c is regular with the eigenvalue ζ_h^(-1), and its eigenvalues are the numbers ζ_h^(d_i - 1) (Lemma 4.4, for ζ^(-1)). So ζ_N is a power of ζ_h and ζ_h is a power of ζ_N, and h = N. As 0 ≤ d_i - 1 < h, the
exponents d_i - 1 are the exponents e of the list. The degrees do not depend on c, so each Coxeter element has the order N.
The codegrees. The basic equivariant fields exist for each finite irreducible reflection group, so the codegrees exist. By (D) they are h - d_i = h - 1 - e. This gives m - 2, 0 for I_2(m), 8, 4, 0 for H_3 and 28, 18, 10, 0 for H_4.
The condition. By Theorem 10.1 the conditions hold if and only if u is congruent to d*_i + 1 = h - (d_i - 1) for some i, that is, -u is congruent to an exponent modulo h. For I_2(m) this is u ≡ ±1. For H_3 it is u ≡ ±1 or u ≡ 5 modulo 10, and u ≡ 5 is not prime to 10. For
H_4 it is u ≡ ±1 or u ≡ ±11 modulo 30.
H_3, k = 1, u = 3. By Theorem 3.1 (3) for ω_0 the number of the fixed points of c g is 11^d, d the dimension of the kernel of c - ω_0^(-1). The eigenvalue ζ_10^9 of c is simple, so the number is 11. If ω_0^3 c x = x, then c x = ζ_10^7 x. As ζ_10^7 is not an eigenvalue of c, x = 0,
and 0 is a fixed point of each T. For c^3 the bijection is Corollary 10.5 with u = 3.
G(3,1,2). The degrees are 3, 6. By (D) with h = 6 the codegrees are 3, 0. d* + 1 is 4 or 1, and 4 is not prime to 6. So U_W = {1}, and -1 is not congruent to 4 or 1 modulo 6, so no condition holds for u = -1. The traces are a + b and 0 with cube roots of unity a, b, so they are
in Q(ζ_3), and the trace of diag(ζ_3, 1) is ζ_3 + 1. So Q_W = Q(ζ_3). The complex conjugate of ζ_3 is ζ_3^(-1) ≠ ζ_3.

=== FIDELITY
The printed text:
\begin{example}\label{roots:examples}
The exponents of $I_2(m)$ are $1$ and $m-1$. So $\omega_0^u$ satisfies the conditions if and only if $u \equiv \pm1$ modulo $m$. The exponents of $H_3$ are $1, 5, 9$ and $h = 10$, so the condition is $u \equiv \pm1$ modulo $10$. The exponents of $H_4$ are $1, 11, 19, 29$ and $h = 30$, so the condition is $u \equiv \pm1$ or $u \equiv \pm11$ modulo $30$. For $H_3$, $k = 1$ and $u = 3$, the element $cg$ has $11$ fixed points in $\Park_c(1)$, and $\omega_0^3c$ has one fixed point in $V^T$ for every system $T$. With $c^3$ in the place of $c$ the bijection exists for every reduced system.

The group $G(3,1,2)$ has the degrees $3, 6$ and the codegrees $3, 0$. So $U_W = \{1\}$, and $\omega_0^{-1}$ does not satisfy the conditions: complex conjugation does not fix $\Q_W = \Q(e^{2\pi i/3})$.
\end{example}

The Lean statements in words:
* example_I2 : let m ≥ 3. (a) The group `Dih m` is an irreducible complex reflection group with (D) for h = m; it has degrees, and for each list d of its degrees the multiset of the d_i - 1 is {1, m-1}; it has codegrees, and the multiset of the codegrees is {m-2, 0}; there is a regular element c with the eigenvalue e^(-2πi/m); for
  each such c, each list of codegrees, each k ≥ 1 and each integer u prime to km the six conditions of Theorem 10.1 for ω_0^u and the condition u ≡ 1 or u ≡ -1 modulo m are equivalent. (b) The same for each finite irreducible real reflection group in the
  plane with simple reflections s_0, s_1 such that s_0 s_1 has the order m, and for each Coxeter element c, which has the order m.
* example_H3 : there is a finite irreducible real reflection group in R^3 with three simple reflections such that the products have the orders 5, 3, 2. For each such group: it has degrees, and the multiset of the numbers d_i - 1 is {1, 5, 9}; it has codegrees, and their multiset is {8, 4, 0}; it has a Coxeter element; each Coxeter element
  c has the order 10; for each k ≥ 1 and u prime to 10k the six conditions for ω_0^u and the condition u ≡ ±1 modulo 10 are equivalent; for k = 1 the element c g has 11 fixed points in Park_c(1); for each system T of degree 11 exactly one x in V^T has ω_0^3 c x = x;
  with c^3 in the place of c and ω_0^3 the bijection of condition (1) exists for each reduced system.
* example_H4 : the same for H_4, orders 5, 3, 3 along the diagram and 2 for the other pairs: the exponents are 1, 11, 19, 29, the codegrees exist and are 28, 18, 10, 0, each Coxeter element has the order 30, and the condition is u ≡ ±1 or u ≡ ±11 modulo 30.
* example_G312 : the elements of the group G(3,1,2); it is an irreducible complex reflection group with (D) for h = 6; the multiset of the degrees is {3, 6}, that of the codegrees is {3, 0}; the set U_W of the units of Z/6 that are d*_i + 1 is {1}; there is a regular element c with the
  eigenvalue e^(-2πi/6), and for each such c and each k ≥ 1 none of the six conditions holds for ω_0^(-1); Q_W = Q(e^(2πi/3)); there is x in Q_W that is not equal to its complex conjugate.

Differences between the Lean statements and the printed text:
- "satisfies the conditions" is stated as the equivalence of the six conditions of Theorem 10.1 with the congruence. u is prime to kh, as in Theorem 10.1.
- The types H_3, H_4 and I_2(m) are stated by the orders of the products of the simple reflections. That a group of type H_3 and of type H_4 exists is proved; the group I_2(m) is also given by its matrices.
- The codegrees of I_2(m), H_3 and H_4 are not printed in the example. Their existence and values are added, because condition (6) uses them.
- "one fixed point in V^T for every system T": the systems of degree kh + 1 = 11, reduced or not.
- "complex conjugation does not fix Q_W" is stated as: it does not fix each element of Q_W.

No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.

=== STATEMENTS
* example_I2 : the sentences of Example 10.8 on I_2(m).
  Reader verdict: SAME as the printed sentences
* example_H3 : the sentences on H_3.
  Reader verdict: SAME as the printed sentences
* example_H4 : the sentences on H_4.
  Reader verdict: SAME as the printed sentences
* example_G312 : the sentences on G(3,1,2).
  Reader verdict: SAME as the printed sentences
-/

open Module Matrix MvPolynomial

namespace StrongParking.ExampleGalois

open ComplexParking ComplexParking.Galois
open ComplexParking.WellGen (IsRegEl regFor)
open ExampleExponents

/-! ## Congruences -/
theorem cop5 {u : ℤ} {m : ℕ} (hu : IsCoprime u (((m + 1) * 10 : ℕ) : ℤ)) : u % 5 ≠ 0 := fun h => by
  have h1 : IsUnit (5 : ℤ) := hu.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero h) (by push_cast; exact Dvd.intro_left ((m + 1) * 2 : ℤ) (by ring))
  rcases Int.isUnit_iff.mp h1 with h | h <;> norm_num at h

theorem cond_H3 {u : ℤ} (h5 : u % 5 ≠ 0) : (∃ i, -u ≡ ((![1, 5, 9] : Fin 3 → ℕ) i : ℤ) [ZMOD ((10 : ℕ) : ℤ)]) ↔ u ≡ 1 [ZMOD 10] ∨ u ≡ -1 [ZMOD 10] := by
  simp only [Fin.exists_fin_succ, Int.ModEq]
  simp
  omega

theorem cond_H4 {u : ℤ} : (∃ i, -u ≡ ((![1, 11, 19, 29] : Fin 4 → ℕ) i : ℤ) [ZMOD ((30 : ℕ) : ℤ)]) ↔
    (u ≡ 1 [ZMOD 30] ∨ u ≡ -1 [ZMOD 30]) ∨ u ≡ 11 [ZMOD 30] ∨ u ≡ -11 [ZMOD 30] := by
  simp only [Fin.exists_fin_succ, Int.ModEq]
  simp
  omega

theorem cond_I2 {m : ℕ} (hm : 3 ≤ m) {u : ℤ} : (∃ i, -u ≡ ((![1, m - 1] : Fin 2 → ℕ) i : ℤ) [ZMOD (m : ℤ)]) ↔ u ≡ 1 [ZMOD m] ∨ u ≡ -1 [ZMOD m] := by
  have e : ((m - 1 : ℕ) : ℤ) = m - 1 := by omega
  rw [Fin.exists_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, e, Int.modEq_iff_dvd]
  push_cast
  rw [or_comm]
  refine or_congr ?_ ?_
  · constructor
    · rintro ⟨k, hk⟩; exact ⟨1 - k, by linear_combination -hk⟩
    · rintro ⟨k, hk⟩; exact ⟨1 - k, by linear_combination -hk⟩
  · constructor
    · rintro ⟨k, hk⟩; exact ⟨-k, by linear_combination -hk⟩
    · rintro ⟨k, hk⟩; exact ⟨-k, by linear_combination -hk⟩

/-! ## Real groups -/
section real
variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {α : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {s : Fin n → W}

/-- From the characteristic polynomial of one Coxeter element: each Coxeter element has the order `N`, and the exponents are the numbers `e_i`. -/
theorem real_all (hW : NCCount.IsFinIrrRefl W) (hs : NCL.Sys W α s) {N : ℕ} {e : Fin n → ℕ} (hN : 0 < N) (he : ∀ i, e i < N) {i0 : Fin n} (h1 : e i0 = 1)
    (hp : (NCL.cmat (List.ofFn s).prod.1).charpoly = ∏ i, (Polynomial.X - Polynomial.C (Galois.ze N ^ e i))) :
    IsCRG (P6R95.cx W) ∧ IsDuality (P6R95.cx W) N ∧
    (∀ d, IsDegrees (P6R95.cx W) d → (∀ i, 0 < d i ∧ d i ≤ N) ∧ Finset.univ.val.map (fun i => d i - 1) = Finset.univ.val.map e) ∧
    ∀ c : W, NCCount.IsCoxeterElt W c → orderOf c = N ∧ IsRegEl (HXP6R95Aux.e W c) (Galois.ze N)⁻¹ := by
  have hc := isCoxeter hs
  have hC := HXP6R95Aux.crg hW hc
  have key : ∀ c : W, NCCount.IsCoxeterElt W c → ∀ N', orderOf c = N' → IsDuality (P6R95.cx W) N' ∧ IsRegEl (HXP6R95Aux.e W c) (Galois.ze N')⁻¹ := by
    rintro c hc _ rfl
    exact ⟨HXP6R95Aux.dual hW hc, HXP6R95Aux.regular hW hc⟩
  obtain ⟨hD, hr⟩ := key _ hc _ rfl
  obtain ⟨h2, h3⟩ := exps hC hD hr hN he h1 hp
  rw [h2] at hD
  refine ⟨hC, hD, h3, fun c hc => ?_⟩
  obtain ⟨hD', hr'⟩ := key c hc _ rfl
  have h4 : orderOf c = N := by
    obtain ⟨⟨d, hd⟩, ds, hds⟩ := exists_degrees hC
    obtain ⟨σ, h5⟩ := (duality_iff_lists hC hd hds).mp hD
    obtain ⟨τ, h6⟩ := (duality_iff_lists hC hd hds).mp hD'
    have h7 : ∑ i, (d i + ds (σ i)) = ∑ i, (d i + ds (τ i)) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp σ ds, Equiv.sum_comp τ ds]
    simp only [h5, h6, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h7
    exact (Nat.eq_of_mul_eq_mul_left (HXP6R95Aux.n_pos hW) h7).symm
  exact ⟨h4, (key c hc N h4).2⟩
end real

/-- the exponents `d_i - 1` as integers -/
theorem exps_int {n : ℕ} {d e : Fin n → ℕ} (hd : ∀ i, 0 < d i) (h : Finset.univ.val.map (fun i => d i - 1) = Finset.univ.val.map e) :
    Finset.univ.val.map (fun i => (d i : ℤ) - 1) = Finset.univ.val.map fun i => (e i : ℤ) := by
  have := congrArg (Multiset.map (Nat.cast : ℕ → ℤ)) h
  rw [Multiset.map_map, Multiset.map_map] at this
  refine Eq.trans (Multiset.map_congr rfl fun i _ => ?_) this
  have := hd i
  simp only [Function.comp_apply]; omega

/-- the codegrees `d*_i = h - 1 - e_i` for the exponents `e_i` -/
theorem cods {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} (hW : IsCRG W) {N : ℕ} (hD : IsDuality W N) {e : Fin n → ℕ}
    (H : ∀ d, IsDegrees W d → (∀ i, 0 < d i ∧ d i ≤ N) ∧ Finset.univ.val.map (fun i => d i - 1) = Finset.univ.val.map e) {ds : Fin n → ℕ} (hds : IsCodegrees W ds) :
    Finset.univ.val.map ds = Finset.univ.val.map fun i => N - 1 - e i := by
  obtain ⟨⟨d, hd⟩, -⟩ := exists_degrees hW
  obtain ⟨σ, hσ⟩ := (duality_iff_lists hW hd hds).mp hD
  obtain ⟨hp, hm⟩ := H d hd
  have h1 := congrArg (Multiset.map fun a => N - 1 - a) hm
  rw [Multiset.map_map, Multiset.map_map] at h1
  calc Finset.univ.val.map ds = (Finset.univ.val.map σ).map ds := by rw [Multiset.map_univ_val_equiv]
    _ = Finset.univ.val.map ((fun a => N - 1 - a) ∘ fun i => d i - 1) := by
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun i _ => ?_
      have := hσ i; have := hp i
      simp only [Function.comp_apply]; omega
    _ = _ := h1

/-- the multiplicity of an eigenvalue of a regular element -/
theorem eig_dim {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {c : W} (hc : IsRegEl c (Galois.ze h)⁻¹) {e : Fin n → ℕ}
    (H : ∀ d, IsDegrees W d → (∀ i, 0 < d i ∧ d i ≤ h) ∧ Finset.univ.val.map (fun i => d i - 1) = Finset.univ.val.map e) (μ : ℂ) :
    finrank ℂ (LinearMap.ker (mat c - μ • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin) = (Finset.univ.val.map fun i => Galois.ze h ^ e i).count μ := by
  classical
  have hI := hW.toIsFinIrr
  have hh := duality_pos hI hD
  obtain ⟨f, d0, θ, ds, hf, hθ, h0⟩ := id hD
  obtain ⟨J, hJ⟩ := diag_form hI.finite hf hθ ((ze_prim hh).ne_zero hh.ne') ((regFor hW c _).mpr hc)
  have h1 : mat c - μ • (1 : Matrix (Fin n) (Fin n) ℂ) = (J⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).val * diagonal (fun i => Galois.ze h ^ (d0 i - 1) - μ) * J.val := by
    have : diagonal (fun i => Galois.ze h ^ (d0 i - 1) - μ) = diagonal (fun i => Galois.ze h ^ (d0 i - 1)) - μ • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [smul_one_eq_diagonal, diagonal_sub]
    rw [this, mul_sub, sub_mul, ← hJ, Matrix.mul_smul, Matrix.smul_mul, mul_one, Units.inv_mul]
  have h2 : (mat c - μ • (1 : Matrix (Fin n) (Fin n) ℂ)).rank = Fintype.card {i // Galois.ze h ^ (d0 i - 1) - μ ≠ 0} := by
    rw [h1, rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp J.isUnit), rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp J⁻¹.isUnit), rank_diagonal]
  have h3 := LinearMap.finrank_range_add_finrank_ker (mat c - μ • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin
  rw [show finrank ℂ (LinearMap.range (mat c - μ • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin) = _ from h2, finrank_fin_fun] at h3
  have h4 := Fintype.card_subtype_compl fun i => Galois.ze h ^ (d0 i - 1) = μ
  have h5 : Fintype.card {i // Galois.ze h ^ (d0 i - 1) - μ ≠ 0} = Fintype.card {i // ¬ Galois.ze h ^ (d0 i - 1) = μ} := Fintype.card_congr (Equiv.subtypeEquivRight fun i => by rw [sub_ne_zero])
  have h6 := Fintype.card_subtype_le fun i => Galois.ze h ^ (d0 i - 1) = μ
  rw [Fintype.card_fin] at h4 h6
  have h7 : (Finset.univ.val.map fun i => Galois.ze h ^ e i) = Finset.univ.val.map fun i => Galois.ze h ^ (d0 i - 1) := by
    have := congrArg (Multiset.map fun a => Galois.ze h ^ a) (H d0 ⟨f, hf⟩).2
    rw [Multiset.map_map, Multiset.map_map] at this
    exact this.symm
  rw [h7, Multiset.count_map]
  have h8 : (Finset.univ.val.filter fun i => μ = Galois.ze h ^ (d0 i - 1)).card = Fintype.card {i // Galois.ze h ^ (d0 i - 1) = μ} := by
    rw [Fintype.card_subtype]
    change (Finset.univ.filter fun i => μ = Galois.ze h ^ (d0 i - 1)).card = _
    simp only [eq_comm]
  rw [h8]; omega

theorem ze10_ne {a b : ℕ} (ha : a < 10) (hb : b < 10) (h : a ≠ b) : Galois.ze 10 ^ a ≠ Galois.ze 10 ^ b := fun H => h ((ze_prim (by norm_num)).pow_inj ha hb H)

theorem om_one (h : ℕ) : om 1 h = Galois.ze h := by rw [om, Galois.ze]; norm_num

/-- **Example 10.8**, the group `I_2(m)`. -/
theorem example_I2 {m : ℕ} (hm : 3 ≤ m) :
    -- the group of the rotations and the reflections `(z, w) ↦ (a⁻¹ w, a z)`, `a^m = 1`
    (IsCRG (Printed.Dih m) ∧ IsDuality (Printed.Dih m) m ∧ (∃ d, IsDegrees (Printed.Dih m) d) ∧ (∀ d, IsDegrees (Printed.Dih m) d → Finset.univ.val.map (fun i => (d i : ℤ) - 1) = {1, (m : ℤ) - 1}) ∧
      ((∃ ds, IsCodegrees (Printed.Dih m) ds) ∧ ∀ ds, IsCodegrees (Printed.Dih m) ds → Finset.univ.val.map ds = {m - 2, 0}) ∧
      (∃ c, IsRegEl (W := Printed.Dih m) c (Galois.ze m)⁻¹) ∧
      ∀ c, IsRegEl (W := Printed.Dih m) c (Galois.ze m)⁻¹ → ∀ ds, IsCodegrees (Printed.Dih m) ds → ∀ (k : ℕ) (u : ℤ), IsCoprime u (((k + 1) * m : ℕ) : ℤ) →
        List.TFAE [BijAll m k c (om (k + 1) m ^ u), InjSome m k c (om (k + 1) m ^ u), IsEig c ((om (k + 1) m ^ u) ^ (k + 1))⁻¹, IsConj (c ^ u) c, FixesQW (Printed.Dih m) m u,
          ∃ i, u ≡ (ds i : ℤ) + 1 [ZMOD (m : ℤ)], u ≡ 1 [ZMOD m] ∨ u ≡ -1 [ZMOD m]]) ∧
    -- each real reflection group with two simple reflections whose product has the order `m`
    ∀ (W : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))) (α : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) (s : Fin 2 → W), NCCount.IsFinIrrRefl W → NCL.Sys W α s →
      orderOf (s 0 * s 1) = m →
      (∃ d, IsDegrees (P6R95.cx W) d) ∧ (∀ d, IsDegrees (P6R95.cx W) d → Finset.univ.val.map (fun i => (d i : ℤ) - 1) = {1, (m : ℤ) - 1}) ∧
      ((∃ ds, IsCodegrees (P6R95.cx W) ds) ∧ ∀ ds, IsCodegrees (P6R95.cx W) ds → Finset.univ.val.map ds = {m - 2, 0}) ∧
      ∀ c : W, NCCount.IsCoxeterElt W c → orderOf c = m ∧ IsRegEl (HXP6R95Aux.e W c) (Galois.ze m)⁻¹ ∧
        ∀ ds, IsCodegrees (P6R95.cx W) ds → ∀ (k : ℕ) (u : ℤ), IsCoprime u (((k + 1) * m : ℕ) : ℤ) →
        List.TFAE [BijAll m k (HXP6R95Aux.e W c) (om (k + 1) m ^ u), InjSome m k (HXP6R95Aux.e W c) (om (k + 1) m ^ u), IsEig (HXP6R95Aux.e W c) ((om (k + 1) m ^ u) ^ (k + 1))⁻¹,
          IsConj (HXP6R95Aux.e W c ^ u) (HXP6R95Aux.e W c), FixesQW (P6R95.cx W) m u, ∃ i, u ≡ (ds i : ℤ) + 1 [ZMOD (m : ℤ)], u ≡ 1 [ZMOD m] ∨ u ≡ -1 [ZMOD m]] := by
  have em : ((m - 1 : ℕ) : ℤ) = m - 1 := by omega
  have he : Finset.univ.val.map (fun i => ((![1, m - 1] : Fin 2 → ℕ) i : ℤ)) = {1, (m : ℤ) - 1} := by
    rw [← em]; simp [Fin.univ_succ]
  have hq : (Finset.univ.val.map fun i => m - 1 - (![1, m - 1] : Fin 2 → ℕ) i) = {m - 2, 0} := by
    rw [show m - 2 = m - 1 - 1 by omega]; simp [Fin.univ_succ]
  constructor
  · have S := Printed.dih_setting hm
    have hd0 : IsDegrees (Printed.Dih m) ![2, m] := ⟨_, S.inv⟩
    have H : ∀ d, IsDegrees (Printed.Dih m) d → (∀ i, 0 < d i ∧ d i ≤ m) ∧ Finset.univ.val.map (fun i => d i - 1) = Finset.univ.val.map (![1, m - 1] : Fin 2 → ℕ) := fun d hd => by
      obtain ⟨σ, hσ⟩ := degrees_perm S.crg hd0 hd
      have hv : ∀ i, 0 < (![2, m] : Fin 2 → ℕ) i ∧ (![2, m] : Fin 2 → ℕ) i ≤ m := by
        intro i; fin_cases i
        · exact ⟨by norm_num, by change 2 ≤ m; omega⟩
        · exact ⟨by change 0 < m; omega, le_rfl⟩
      refine ⟨fun i => by rw [hσ]; exact hv _, ?_⟩
      calc Finset.univ.val.map (fun i => d i - 1) = Finset.univ.val.map ((fun i => (![2, m] : Fin 2 → ℕ) i - 1) ∘ σ) := Multiset.map_congr rfl fun i _ => by simp [hσ]
        _ = (Finset.univ.val.map σ).map (fun i => (![2, m] : Fin 2 → ℕ) i - 1) := (Multiset.map_map _ _ _).symm
        _ = _ := by
          rw [Multiset.map_univ_val_equiv]
          exact Multiset.map_congr rfl fun i _ => by fin_cases i <;> simp
    exact ⟨S.crg, S.isDual, ⟨_, hd0⟩, fun d hd => (exps_int (fun i => ((H d hd).1 i).1) (H d hd).2).trans he, ⟨(exists_degrees S.crg).2, fun ds hds => (cods S.crg S.isDual H hds).trans hq⟩, (Galois.reg_exists S.fin S.isDual).imp fun c hc => (regFor S.crg c _).mp hc,
      fun c hc ds hds k u hu => seven S.crg S.isDual hds hc k hu ((six S.crg S.isDual H hds u).trans (cond_I2 hm))⟩
  · intro W α s hW hs h01
    obtain ⟨hC, hD, H, hx⟩ := real_all hW hs (e := ![1, m - 1]) (i0 := 0) (by omega) (fun i => by fin_cases i <;> simp <;> omega) rfl (poly_I2 hs hm h01)
    exact ⟨(exists_degrees hC).1, fun d hd => (exps_int (fun i => ((H d hd).1 i).1) (H d hd).2).trans he, ⟨(exists_degrees hC).2, fun ds hds => (cods hC hD H hds).trans hq⟩, fun c hc => ⟨(hx c hc).1, (hx c hc).2,
      fun ds hds k u hu => seven hC hD hds (hx c hc).2 k hu ((six hC hD H hds u).trans (cond_I2 hm))⟩⟩

/-- **Example 10.8**, the group `H_3`. -/
theorem example_H3 :
    (∃ (W : Subgroup (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))) (α : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (s : Fin 3 → W),
      NCCount.IsFinIrrRefl W ∧ NCL.Sys W α s ∧ orderOf (s 0 * s 1) = 5 ∧ orderOf (s 1 * s 2) = 3 ∧ orderOf (s 0 * s 2) = 2) ∧
    ∀ (W : Subgroup (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))) (α : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (s : Fin 3 → W), NCCount.IsFinIrrRefl W → NCL.Sys W α s →
      orderOf (s 0 * s 1) = 5 → orderOf (s 1 * s 2) = 3 → orderOf (s 0 * s 2) = 2 →
      -- the exponents
      (∃ d, IsDegrees (P6R95.cx W) d) ∧ (∀ d, IsDegrees (P6R95.cx W) d → Finset.univ.val.map (fun i => (d i : ℤ) - 1) = {1, 5, 9}) ∧
      ((∃ ds, IsCodegrees (P6R95.cx W) ds) ∧ ∀ ds, IsCodegrees (P6R95.cx W) ds → Finset.univ.val.map ds = {8, 4, 0}) ∧
      (∃ c : W, NCCount.IsCoxeterElt W c) ∧
      ∀ c : W, NCCount.IsCoxeterElt W c → orderOf c = 10 ∧ IsRegEl (HXP6R95Aux.e W c) (Galois.ze 10)⁻¹ ∧
        -- the condition
        (∀ ds, IsCodegrees (P6R95.cx W) ds → ∀ (k : ℕ) (u : ℤ), IsCoprime u (((k + 1) * 10 : ℕ) : ℤ) →
          List.TFAE [BijAll 10 k (HXP6R95Aux.e W c) (om (k + 1) 10 ^ u), InjSome 10 k (HXP6R95Aux.e W c) (om (k + 1) 10 ^ u), IsEig (HXP6R95Aux.e W c) ((om (k + 1) 10 ^ u) ^ (k + 1))⁻¹,
            IsConj (HXP6R95Aux.e W c ^ u) (HXP6R95Aux.e W c), FixesQW (P6R95.cx W) 10 u, ∃ i, u ≡ (ds i : ℤ) + 1 [ZMOD ((10 : ℕ) : ℤ)], u ≡ 1 [ZMOD 10] ∨ u ≡ -1 [ZMOD 10]]) ∧
        -- `k = 1` and `u = 3`: the fixed points of `c g`
        {a | a ∈ LPark (HXP6R95Aux.e W c) (0 + 1) ∧ Ract (HXP6R95Aux.e W c) (Rgen (HXP6R95Aux.e W c) a) = a}.ncard = 11 ∧
        (∀ T, IsSystem (P6R95.cx W) 11 T → {x | x ∈ VT T ∧ om 1 10 ^ 3 • (mat (HXP6R95Aux.e W c) *ᵥ x) = x}.ncard = 1) ∧
        -- `c³` in the place of `c`
        BijAll 10 0 (HXP6R95Aux.e W c ^ 3) (om 1 10 ^ 3) := by
  refine ⟨ExampleH3H4.exists_H3, fun W α s hW hs h01 h12 h02 => ?_⟩
  obtain ⟨hC, hD, H, hx⟩ := real_all hW hs (e := ![1, 5, 9]) (i0 := 0) (by norm_num) (by decide) rfl (poly_H3 hs h01 h12 h02)
  refine ⟨(exists_degrees hC).1, fun d hd => (exps_int (fun i => ((H d hd).1 i).1) (H d hd).2).trans (by decide), ⟨(exists_degrees hC).2, fun ds hds => (cods hC hD H hds).trans (by decide)⟩, ⟨_, isCoxeter hs⟩, fun c hc => ?_⟩
  obtain ⟨ho, hr⟩ := hx c hc
  have hz := ze_prim (show 0 < 10 by norm_num)
  have i1 : (Galois.ze 10)⁻¹ = Galois.ze 10 ^ 9 := by rw [inv_pow_of (b := 1) (by norm_num) (by norm_num), pow_one]
  have i3 : (Galois.ze 10 ^ 3)⁻¹ = Galois.ze 10 ^ 7 := (inv_pow_of (by norm_num) (by norm_num)).symm
  have hw : (Finset.univ.val.map fun i => Galois.ze 10 ^ (![1, 5, 9] : Fin 3 → ℕ) i) = Galois.ze 10 ^ 1 ::ₘ Galois.ze 10 ^ 5 ::ₘ {Galois.ze 10 ^ 9} := by
    simp [Fin.univ_succ]
  refine ⟨ho, hr, fun ds hds k u hu => seven hC hD hds hr k hu ((six hC hD H hds u).trans (cond_H3 (cop5 hu))), ?_, fun T hT => ?_, ?_⟩
  · have hω : IsPrimitiveRoot (om 1 10) ((0 + 1) * 10) := om_prim (by norm_num) 0
    obtain ⟨-, -, -, -, -, h6⟩ := StrongParking.theorem_main hC hD 0 hω (c := HXP6R95Aux.e W c) (by rw [zero_add, pow_one, om_one]; exact hr)
    have h7 := h6 (HXP6R95Aux.e W c) 1
    rw [show (((1 : ℤ) : ZMod ((0 + 1) * 10))).val = 1 from rfl, om_one, _root_.zpow_neg_one, eig_dim hC hD hr H, hw, i1] at h7
    rw [Multiset.count_cons_of_ne (ze10_ne (by norm_num) (by norm_num) (by norm_num)), Multiset.count_cons_of_ne (ze10_ne (by norm_num) (by norm_num) (by norm_num)), Multiset.count_singleton_self] at h7
    rw [show (11 : ℕ) = ((0 + 1) * 10 + 1) ^ 1 by norm_num, ← h7]
    congr 1
    ext a
    refine and_congr_right fun ha => ?_
    rw [Function.iterate_one, Printed.rotG_eq _ ha.2.1]
  · have h0 : (0 : Fin 3 → ℂ) ∈ VT T := fun i => by
      rw [show (eval (0 : Fin 3 → ℂ)) (T i) = constantCoeff (T i) by rw [← eval_zero], constantCoeff_eq]
      exact (hT.hom i).coeff_eq_zero (by simp)
    rw [Set.ncard_eq_one]
    refine ⟨0, Set.ext fun x => ⟨fun hx => ?_, ?_⟩⟩
    · have h2 := hx.2
      rw [om_one] at h2
      have h3 : mat (HXP6R95Aux.e W c) *ᵥ x = Galois.ze 10 ^ 7 • x := by
        rw [← i3]; conv_rhs => rw [← h2, smul_smul, inv_mul_cancel₀ (pow_ne_zero 3 ze_ne), one_smul]
      have h4 := eig_dim hC hD hr H (Galois.ze 10 ^ 7)
      rw [hw, Multiset.count_cons_of_ne (ze10_ne (by norm_num) (by norm_num) (by norm_num)), Multiset.count_cons_of_ne (ze10_ne (by norm_num) (by norm_num) (by norm_num)),
        Multiset.count_singleton, ite_eq_right (ze10_ne (by norm_num) (by norm_num) (by norm_num)), Submodule.finrank_eq_zero] at h4
      have h5 : x ∈ LinearMap.ker (mat (HXP6R95Aux.e W c) - Galois.ze 10 ^ 7 • (1 : Matrix (Fin 3) (Fin 3) ℂ)).mulVecLin := by
        rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, h3, smul_mulVec, one_mulVec, sub_self]
      rwa [h4] at h5
    · rintro rfl
      exact ⟨h0, by rw [mulVec_zero, smul_zero]⟩
  · have := (StrongParking.roots_allroots hC hD hr 0).1 3 (by norm_num)
    exact_mod_cast this

/-- **Example 10.8**, the group `H_4`. -/
theorem example_H4 :
    (∃ (W : Subgroup (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))) (α : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4))) (s : Fin 4 → W),
      NCCount.IsFinIrrRefl W ∧ NCL.Sys W α s ∧ orderOf (s 0 * s 1) = 5 ∧ orderOf (s 1 * s 2) = 3 ∧ orderOf (s 2 * s 3) = 3 ∧
        orderOf (s 0 * s 2) = 2 ∧ orderOf (s 0 * s 3) = 2 ∧ orderOf (s 1 * s 3) = 2) ∧
    ∀ (W : Subgroup (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))) (α : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4))) (s : Fin 4 → W), NCCount.IsFinIrrRefl W → NCL.Sys W α s →
      orderOf (s 0 * s 1) = 5 → orderOf (s 1 * s 2) = 3 → orderOf (s 2 * s 3) = 3 → orderOf (s 0 * s 2) = 2 → orderOf (s 0 * s 3) = 2 → orderOf (s 1 * s 3) = 2 →
      (∃ d, IsDegrees (P6R95.cx W) d) ∧ (∀ d, IsDegrees (P6R95.cx W) d → Finset.univ.val.map (fun i => (d i : ℤ) - 1) = {1, 11, 19, 29}) ∧
      ((∃ ds, IsCodegrees (P6R95.cx W) ds) ∧ ∀ ds, IsCodegrees (P6R95.cx W) ds → Finset.univ.val.map ds = {28, 18, 10, 0}) ∧
      (∃ c : W, NCCount.IsCoxeterElt W c) ∧
      ∀ c : W, NCCount.IsCoxeterElt W c → orderOf c = 30 ∧ IsRegEl (HXP6R95Aux.e W c) (Galois.ze 30)⁻¹ ∧
        ∀ ds, IsCodegrees (P6R95.cx W) ds → ∀ (k : ℕ) (u : ℤ), IsCoprime u (((k + 1) * 30 : ℕ) : ℤ) →
          List.TFAE [BijAll 30 k (HXP6R95Aux.e W c) (om (k + 1) 30 ^ u), InjSome 30 k (HXP6R95Aux.e W c) (om (k + 1) 30 ^ u), IsEig (HXP6R95Aux.e W c) ((om (k + 1) 30 ^ u) ^ (k + 1))⁻¹,
            IsConj (HXP6R95Aux.e W c ^ u) (HXP6R95Aux.e W c), FixesQW (P6R95.cx W) 30 u, ∃ i, u ≡ (ds i : ℤ) + 1 [ZMOD ((30 : ℕ) : ℤ)],
            (u ≡ 1 [ZMOD 30] ∨ u ≡ -1 [ZMOD 30]) ∨ u ≡ 11 [ZMOD 30] ∨ u ≡ -11 [ZMOD 30]] := by
  refine ⟨ExampleH3H4.exists_H4, fun W α s hW hs h01 h12 h23 h02 h03 h13 => ?_⟩
  obtain ⟨hC, hD, H, hx⟩ := real_all hW hs (e := ![1, 11, 19, 29]) (i0 := 0) (by norm_num) (by decide) rfl (poly_H4 hs h01 h12 h23 h02 h03 h13)
  exact ⟨(exists_degrees hC).1, fun d hd => (exps_int (fun i => ((H d hd).1 i).1) (H d hd).2).trans (by decide), ⟨(exists_degrees hC).2, fun ds hds => (cods hC hD H hds).trans (by decide)⟩, ⟨_, isCoxeter hs⟩, fun c hc => ⟨(hx c hc).1, (hx c hc).2,
    fun ds hds k u hu => seven hC hD hds (hx c hc).2 k hu ((six hC hD H hds u).trans cond_H4)⟩⟩

/-- **Example 10.8**, the group `G(3,1,2)`. -/
theorem example_G312 :
    -- the group of the monomial matrices with cube roots of unity
    (∀ g : GL (Fin 2) ℂ, g ∈ Fam.G 3 ↔ ∃ a b : ℂ, a ^ 3 = 1 ∧ b ^ 3 = 1 ∧ ((g : Matrix (Fin 2) (Fin 2) ℂ) = !![a, 0; 0, b] ∨ (g : Matrix (Fin 2) (Fin 2) ℂ) = !![0, a; b, 0])) ∧
    IsCRG (Fam.G 3) ∧ IsDuality (Fam.G 3) 6 ∧
    -- the degrees and the codegrees
    ((∃ d, IsDegrees (Fam.G 3) d) ∧ ∀ d, IsDegrees (Fam.G 3) d → Finset.univ.val.map d = {3, 6}) ∧
    ((∃ ds, IsCodegrees (Fam.G 3) ds) ∧ ∀ ds, IsCodegrees (Fam.G 3) ds → Finset.univ.val.map ds = {3, 0} ∧
      -- `U_W = {1}`
      {u : (ZMod 6)ˣ | ∃ i, (u : ZMod 6) = (ds i : ZMod 6) + 1} = {1}) ∧
    -- `ω_0⁻¹` satisfies none of the conditions
    (∃ c, IsRegEl (W := Fam.G 3) c (Galois.ze 6)⁻¹) ∧
    (∀ c, IsRegEl (W := Fam.G 3) c (Galois.ze 6)⁻¹ → ∀ ds, IsCodegrees (Fam.G 3) ds → ∀ k : ℕ,
      ∀ P ∈ [BijAll 6 k c (om (k + 1) 6 ^ (-1 : ℤ)), InjSome 6 k c (om (k + 1) 6 ^ (-1 : ℤ)), IsEig c ((om (k + 1) 6 ^ (-1 : ℤ)) ^ (k + 1))⁻¹, IsConj (c ^ (-1 : ℤ)) c, FixesQW (Fam.G 3) 6 (-1),
        ∃ i, (-1 : ℤ) ≡ (ds i : ℤ) + 1 [ZMOD ((6 : ℕ) : ℤ)]], ¬ P) ∧
    -- the field, and the complex conjugation
    QW (Fam.G 3) = IntermediateField.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / 3)} ∧
    ∃ x ∈ QW (Fam.G 3), (starRingEnd ℂ) x ≠ x := by
  obtain ⟨hC, hD, hd0, -⟩ := Sieve.fam_ok (m := 3) (by norm_num)
  have hD : IsDuality (Fam.G 3) 6 := hD
  have hdeg : ∀ d, IsDegrees (Fam.G 3) d → ∃ σ : Equiv.Perm (Fin 2), ∀ j, d j = (![3, 6] : Fin 2 → ℕ) (σ j) := fun d hd => by
    simpa using degrees_perm hC hd0 hd
  have hcod : ∀ ds, IsCodegrees (Fam.G 3) ds → ∃ σ : Equiv.Perm (Fin 2), ∀ j, ds (σ j) = (![3, 0] : Fin 2 → ℕ) j := fun ds hds => by
    obtain ⟨σ, hσ⟩ := (duality_iff_lists hC hd0 hds).mp hD
    refine ⟨σ, fun j => ?_⟩
    have := hσ j
    fin_cases j <;> simp at this ⊢ <;> omega
  have hz := ze_prim (show 0 < 3 by norm_num)
  have hz3 : Galois.ze 3 = Complex.exp (2 * Real.pi * Complex.I / 3) := by rw [Galois.ze]; norm_num
  have hin : Galois.ze 3 ∈ QW (Fam.G 3) := by
    have h1 : (mat (Fam.dg (m := 3) (by norm_num) (Galois.ze 3) 1 hz.pow_eq_one (one_pow 3))).trace ∈ QW (Fam.G 3) := IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
    rw [Fam.dg_mat, trace_fin_two] at h1
    simpa using sub_mem h1 (one_mem (QW (Fam.G 3)))
  refine ⟨fun g => Iff.rfl, hC, hD, ⟨⟨_, hd0⟩, fun d hd => ?_⟩, ⟨(exists_degrees hC).2, fun ds hds => ⟨?_, ?_⟩⟩, (Galois.reg_exists hC.toIsFinIrr hD).imp fun c hc => (regFor hC c _).mp hc,
    fun c hc ds hds k => ?_, ?_, _, hin, ?_⟩
  · obtain ⟨σ, hσ⟩ := hdeg d hd
    calc Finset.univ.val.map d = Finset.univ.val.map ((![3, 6] : Fin 2 → ℕ) ∘ σ) := Multiset.map_congr rfl fun i _ => hσ i
      _ = (Finset.univ.val.map σ).map (![3, 6] : Fin 2 → ℕ) := (Multiset.map_map _ _ _).symm
      _ = _ := by rw [Multiset.map_univ_val_equiv]; decide
  · obtain ⟨σ, hσ⟩ := hcod ds hds
    calc Finset.univ.val.map ds = (Finset.univ.val.map σ).map ds := by rw [Multiset.map_univ_val_equiv]
      _ = Finset.univ.val.map (![3, 0] : Fin 2 → ℕ) := by rw [Multiset.map_map]; exact Multiset.map_congr rfl fun i _ => hσ i
      _ = _ := by decide
  · obtain ⟨σ, hσ⟩ := hcod ds hds
    ext u
    have h1 : (∃ i, (u : ZMod 6) = (ds i : ZMod 6) + 1) ↔ ∃ i, (u : ZMod 6) = ((![3, 0] : Fin 2 → ℕ) i : ZMod 6) + 1 :=
      ⟨fun ⟨i, hi⟩ => ⟨σ.symm i, by rw [← hσ, σ.apply_symm_apply]; exact hi⟩, fun ⟨i, hi⟩ => ⟨σ i, by rw [hσ]; exact hi⟩⟩
    rw [Set.mem_ofPred_eq, h1, Set.mem_singleton_iff]
    clear h1; revert u; decide
  · have T := StrongParking.roots_main hC hD hds hc k (u := -1) isCoprime_one_left.neg_left
    obtain ⟨σ, hσ⟩ := hcod ds hds
    have h6 : ¬ ∃ i, (-1 : ℤ) ≡ (ds i : ℤ) + 1 [ZMOD ((6 : ℕ) : ℤ)] := by
      rintro ⟨i, hi⟩
      obtain ⟨j, rfl⟩ := σ.surjective i
      rw [hσ] at hi
      revert hi; revert j; decide
    intro P hP hp
    exact h6 ((T _ hP _ (by simp)).mp hp)
  · refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_) (IntermediateField.adjoin_le_iff.mpr ?_)
    · rintro _ ⟨w, rfl⟩
      have hr : ∀ a : ℂ, a ^ 3 = 1 → a ∈ IntermediateField.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / 3)} := fun a ha => by
        obtain ⟨i, -, rfl⟩ := hz.eq_pow_of_pow_eq_one ha
        rw [hz3]; exact pow_mem (IntermediateField.mem_adjoin_simple_self _ _) i
      obtain ⟨a, b, ha, hb, rfl | rfl⟩ := Fam.el (by norm_num) w
      · simp only [Fam.dg_mat, trace_fin_two_of]; exact add_mem (hr a ha) (hr b hb)
      · simp only [Fam.ad_mat, trace_fin_two_of, add_zero]; exact zero_mem _
    · rw [Set.singleton_subset_iff, ← hz3]; exact hin
  · intro h
    have h0 : (starRingEnd ℂ) (Galois.ze 3) = (Galois.ze 3)⁻¹ := by
      rw [Galois.ze, ← Complex.exp_conj, ← Complex.exp_neg]
      congr 1; simp [neg_div, Complex.conj_ofNat]
    have h1 : (Galois.ze 3)⁻¹ = Galois.ze 3 := h0.symm.trans h
    have h2 : Galois.ze 3 ^ 2 = 1 := by rw [sq]; nth_rewrite 1 [← h1]; exact inv_mul_cancel₀ ze_ne
    have := (hz.pow_eq_one_iff_dvd 2).mp h2
    omega

end StrongParking.ExampleGalois
