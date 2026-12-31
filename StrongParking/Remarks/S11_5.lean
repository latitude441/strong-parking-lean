/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Statements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Remark 11.6 of "The Strong Parking Conjecture for reflection groups". The proof is the printed one; the counting argument that the paper cites is written out, and the step on the coefficients is replaced by a stronger one.

Let W be a finite irreducible complex reflection group with (D), k = m + 1, D = kh + 1, and let T be a system of degree D with the coordinates theta_1, .., theta_n. Let K be a subgroup of W.

trPoly_mul. The quotient A = C[V]/(theta) has finite dimension, and theta is a regular sequence. Let w in W. The group element acts on C[V] by (w^(-1) p)(x) = p(w x), and it maps the span of the theta_i to itself by the matrix of w, because T commutes with W. The graded trace on C[V] is 1/det(1 - q w), and the Koszul argument gives the graded trace det(1 - q^D w)/det(1 - q w) on A. As A has finite dimension, this is a polynomial in q.

The polynomial P. The average over K of the graded traces is the generating function of the dimensions of the K-invariants in the graded parts of A. So P_K is a polynomial whose coefficients are natural numbers.

value. Let w have the eigenvalues mu_i, and let l be a number with l^D = l != 0. The polynomial S with S prod (1 - mu_i q) = prod (1 - mu_i q^D) has at q = l the value D^a, where a is the number of the i with mu_i l = 1: a factor with mu_i l != 1 gives (1 - mu_i l^D)/(1 - mu_i l) = 1, and a factor with mu_i l = 1 gives 1 + l mu_i + ... + (l mu_i)^(D-1) = D at q = l, where we use l^D = l.

The count for one root. Let omega_0 be a primitive root of unity of order kh such that c has a regular eigenvector for omega_0^(-k). By Theorem 3.1(3), w g^j has D^a fixed points in Park_c(k), where a is the dimension of the space of the x with w x = omega_0^(-j) x. By `value` this is the value of the summand of w at omega_0^j. The number of the pairs (w, s) with w in K and w g^j(s) = s is |K| times the number of the K-orbits that g^j maps to themselves (burnside, kept_count). So this number of orbits is P(omega_0^j).

same_value. P has integral coefficients. The number P(omega_0^j) is an integer, and a field automorphism maps omega_0 to any other primitive root omega of unity of order kh. So P(omega^j) is the same integer.

The bijection. If u is prime to |W|, then u is prime to |K|, and w -> w^u is a bijection of K.

remark_11_5_solomon. For K = W the formula of Solomon with t = -q^(kh+1) gives P_W(q) = prod (1 - q^(kh + d_i))/(1 - q^(d_i)), which is the polynomial Cat^(k)(q). A W-orbit in Park_c(k) is a tuple (v_0, .., v_k) of NC^(k)(c), and g acts on the tuples by the rotation (kept_top). So the count of the first theorem for K = W is part (3) of Theorem 11.1.

=== STATEMENTS
* remark_11_5 : Let W be a finite irreducible complex reflection group with (D) for h, let zeta be a primitive root of unity of order h, let c have a regular eigenvector for zeta^(-1), let k = m + 1, and let K be a subgroup of W. (1) For each system T of degree kh + 1 and each w in W, the graded trace of w^(-1) on C[V]/(theta_1, .., theta_n) is a polynomial, and it is equal to det(1 - q^(kh+1) w)/det(1 - q w). (2) There is a polynomial P with natural numbers as coefficients that is equal to P_K(q), the average over K of these quotients, and for each primitive root of unity omega of order kh and each natural number j the number of the K-orbits in Park_c(k) that g^j maps to themselves is P(omega^j). (3) For each u prime to |W| the map w -> w^u is a bijection of K.
  Reader verdict: WEAKER. Missing: "this space has finite dimension". The trace identity has the degrees 0 to nkh and does not say that the higher parts are 0. The missing part is remark_11_5_finite in S11_5b. The theorems of the two files together: STRONGER than the whole remark, with the formula of Solomon as a hypothesis.
* remark_11_5_solomon : Let W, h, zeta, c, k be as before, let d_1, .., d_n be the degrees of W, and suppose the formula of Solomon for W. Then there is a polynomial P with natural numbers as coefficients that is equal to P_W(q) and to Cat^(k)(q), and for each primitive root of unity omega of order kh and each j the number of the tuples in NC^(k)(c) that the j-th power of the rotation fixes is P(omega^j).
  Reader verdict: SAME (compared with this clause of the remark only), with the formula of Solomon as a hypothesis; the paper cites it too.

Published theorem that enters as a hypothesis, in remark_11_5_solomon only. `SolomonFormula.lean` proves it for the groups with (D) (`solomon_formula`) and gives the same conclusion without the hypothesis (`remark_11_6_top`).
* SolomonFormula : L. Solomon, Invariants of finite reflection groups, Nagoya Math. J. 22 (1963), 57-64, formula (5), DOI 10.1017/S0027763000011028. The average over w in W of det(1 + t w)/det(1 - q w) is the product of the (1 + t q^(d_i - 1))/(1 - q^(d_i)). Here t is any element of the field C(q). The formula is taken in the form in which the remark uses it. It was not compared with the article. remark_11_5 does not use it.

Differences from the printed text. (1) The remark says that the coefficients of P_K are rational and concludes from the bijection w -> w^u. Here the coefficients are natural numbers, because they are dimensions; this is stronger. The bijection is stated as (3), but it is not used. (2) The remark assumes first that c has a regular eigenvector for omega^(-k) and then removes this. Here c is regular for one primitive root of unity of order h, and the count is stated for every primitive omega at once. (3) j is a natural number; as g has finite order on Park_c(k), this covers the negative j. (4) The formula of Solomon is a hypothesis.
-/

set_option autoImplicit false

namespace StrongParking.Remark115

open Module Matrix
open ComplexParking
open Printed (IsSys theorem_main rotG)

/-! ## The value of a summand -/
section Value
open Polynomial

/-- Let `S ∏ (1 - μ_i q) = ∏ (1 - μ_i q^D)`. If `λ^D = λ ≠ 0`, then `S(λ) = D^a`, where `a` is the number of the `i` with `μ_i λ = 1`. -/
theorem value {n D : ℕ} (μ : Fin n → ℂ) (S : ℂ[X]) (hS : S * ∏ i, (1 - C (μ i) * X) = ∏ i, (1 - C (μ i) * X ^ D)) {l : ℂ} (hl : l ^ D = l) (hl0 : l ≠ 0) :
    S.eval l = (D : ℂ) ^ (Finset.univ.filter fun i => μ i = l⁻¹).card := by
  classical
  let G : Fin n → ℂ[X] := fun i => if μ i = l⁻¹ then ∑ e ∈ Finset.range D, (C (μ i) * X) ^ e else 1 - C (μ i) * X ^ D
  let H : Fin n → ℂ[X] := fun i => if μ i = l⁻¹ then 1 else 1 - C (μ i) * X
  let B : Fin n → ℂ[X] := fun i => if μ i = l⁻¹ then 1 - C (μ i) * X else 1
  have h1 : ∀ i, 1 - C (μ i) * X = B i * H i := fun i => by
    by_cases h : μ i = l⁻¹ <;> simp [B, H, h]
  have h2 : ∀ i, 1 - C (μ i) * X ^ D = B i * G i := fun i => by
    by_cases h : μ i = l⁻¹
    · simp only [B, G, h, ite_true]
      rw [mul_neg_geom_sum, mul_pow, ← C_pow, inv_pow, hl]
    · simp only [B, G, h, ite_false, one_mul]
  have hB : ∏ i, B i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by
    by_cases h : μ i = l⁻¹
    · simp only [B, h, ite_true]
      intro h0
      have := congrArg (Polynomial.eval 0) h0
      simp at this
    · simp only [B, h, ite_false]; exact one_ne_zero
  have h3 : S * ∏ i, H i = ∏ i, G i := by
    refine mul_left_cancel₀ hB ?_
    rw [mul_left_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_congr rfl fun i _ => h1 i, ← Finset.prod_congr rfl fun i _ => h2 i, hS]
  have h4 : ∀ i, (H i).eval l ≠ 0 := fun i => by
    by_cases h : μ i = l⁻¹
    · simp [H, h]
    · simp only [H, h, ite_false, eval_sub, eval_one, eval_mul, eval_C, eval_X]
      exact fun h0 => h (eq_inv_of_mul_eq_one_left (sub_eq_zero.1 h0).symm)
  have h5 : ∀ i, (G i).eval l = (if μ i = l⁻¹ then (D : ℂ) else 1) * (H i).eval l := fun i => by
    by_cases h : μ i = l⁻¹
    · simp [G, H, h, eval_finsetSum, hl0]
    · simp [G, H, h, hl]
  have h6 := congrArg (Polynomial.eval l) h3
  rw [eval_mul, eval_prod, eval_prod, Finset.prod_congr rfl fun i _ => h5 i, Finset.prod_mul_distrib] at h6
  rw [mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun i _ => h4 i) h6, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

/-- The eigenvalues of a matrix of finite order. -/
theorem eigen {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (N : ℕ) (hN : 0 < N) (hM : M ^ N = 1) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℂ), IsUnit Q.det ∧ Q * M = diagonal μ * Q := by
  have h1 : (Matrix.toLin' M) ^ N = 1 := by rw [← Matrix.toLin'_pow, hM, Matrix.toLin'_one]; rfl
  obtain ⟨b, μ, h2, -⟩ := FCKOSZ.exists_eigenbasis (Matrix.toLin' M) N hN h1
  let P : Matrix (Fin n) (Fin n) ℂ := (Pi.basisFun ℂ (Fin n)).toMatrix b
  let Q : Matrix (Fin n) (Fin n) ℂ := b.toMatrix (Pi.basisFun ℂ (Fin n))
  have hPQ : P * Q = 1 := Module.Basis.toMatrix_mul_toMatrix_flip _ _
  have hQP : Q * P = 1 := Module.Basis.toMatrix_mul_toMatrix_flip _ _
  have h3 : M * P = P * diagonal μ := by
    ext i j
    have h4 := congrFun (h2 j) i
    rw [Matrix.toLin'_apply] at h4
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simpa [P, Module.Basis.toMatrix_apply, Matrix.mulVec, dotProduct, mul_comm] using h4
  refine ⟨Q, μ, (Matrix.isUnit_iff_isUnit_det _).1 ⟨⟨Q, P, hQP, hPQ⟩, rfl⟩, ?_⟩
  calc Q * M = Q * M * (P * Q) := by rw [hPQ, mul_one]
    _ = Q * (M * P) * Q := by simp only [mul_assoc]
    _ = _ := by rw [h3, ← mul_assoc, hQP, one_mul]

/-- `det(1 - p M)` in the eigenvalues of `M`. -/
theorem det_eigen {n : ℕ} {M Q : Matrix (Fin n) (Fin n) ℂ} {μ : Fin n → ℂ} (hQ : IsUnit Q.det) (h : Q * M = diagonal μ * Q) (p : ℂ[X]) :
    det (1 - p • M.map C) = ∏ i, (1 - C (μ i) * p) := by
  have h1 : Q.map C * (1 - p • M.map C) = diagonal (fun i => 1 - C (μ i) * p) * Q.map C := by
    have h2 : Q.map C * M.map C = (diagonal fun i => C (μ i)) * Q.map C := by
      rw [← Matrix.map_mul, h, Matrix.map_mul, Matrix.diagonal_map (map_zero _)]
    have h3 : (diagonal fun i => 1 - C (μ i) * p) = 1 - p • diagonal fun i => C (μ i) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [mul_comm]
      · simp [hij]
    rw [h3, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, h2, Matrix.mul_one, Matrix.one_mul]
  have h2 := congrArg det h1
  have h3 : (Q.map C).det ≠ 0 := by
    have : (Q.map C).det = C Q.det := (RingHom.map_det C Q).symm
    rw [this, Ne, C_eq_zero]; exact hQ.ne_zero
  rw [det_mul, det_mul, det_diagonal, mul_comm] at h2
  exact mul_right_cancel₀ h3 h2

end Value

/-! ## The orbits that a commuting map keeps -/
section Burnside

variable {G S : Type} [Group G] [Fintype G] [MulAction G S] [Finite S]

/-- `|G|` times the number of the orbits `O` with `f(O) = O` is the number of the pairs `(w, s)` with `w f(s) = s`. -/
theorem burnside (f : S → S) (hf : ∀ (w : G) s, f (w • s) = w • f s) :
    ∑ w : G, {s : S | w • f s = s}.ncard = {O | ∃ s, O = MulAction.orbit G s ∧ f '' O = O}.ncard * Fintype.card G := by
  classical
  have := Fintype.ofFinite S
  let T : Finset S := Finset.univ.filter fun s => ∃ w : G, w • f s = s
  have hT : ∀ s, s ∈ T ↔ f '' MulAction.orbit G s = MulAction.orbit G s := fun s => by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : f '' MulAction.orbit G s = MulAction.orbit G (f s) := by
      ext t; constructor
      · rintro ⟨_, ⟨w, rfl⟩, rfl⟩; exact ⟨w, (hf w s).symm⟩
      · rintro ⟨w, rfl⟩; exact ⟨w • s, ⟨w, rfl⟩, hf w s⟩
    rw [h1, MulAction.orbit_eq_iff, ← MulAction.orbit_eq_iff, eq_comm, MulAction.orbit_eq_iff]
    rfl
  have h1 : ∀ s, (Finset.univ.filter fun w : G => w • f s = s).card = if s ∈ T then Nat.card (MulAction.stabilizer G s) else 0 := fun s => by
    split_ifs with h
    · obtain ⟨w0, hw0⟩ := (Finset.mem_filter.1 h).2
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      refine Nat.card_congr ⟨fun w => ⟨w.1 * w0⁻¹, ?_⟩, fun w => ⟨w.1 * w0, ?_⟩, fun w => Subtype.ext (by simp), fun w => Subtype.ext (by simp)⟩
      · have h2 : w0⁻¹ • s = f s := by rw [inv_smul_eq_iff]; exact hw0.symm
        rw [MulAction.mem_stabilizer_iff, mul_smul, h2]
        exact w.2
      · change (w.1 * w0) • f s = s
        rw [mul_smul, hw0]; exact w.2
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _ hw
      exact h (Finset.mem_filter.2 ⟨Finset.mem_univ _, w, hw⟩)
  have h2 : ∑ w : G, {s : S | w • f s = s}.ncard = ∑ s ∈ T, Nat.card (MulAction.stabilizer G s) := by
    have h3 : ∀ w : G, {s : S | w • f s = s}.ncard = ∑ s : S, if w • f s = s then 1 else 0 := fun w => by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter]
    rw [Finset.sum_congr rfl fun w _ => h3 w, Finset.sum_comm]
    simp_rw [← Finset.card_filter, h1]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have h3 : {O | ∃ s, O = MulAction.orbit G s ∧ f '' O = O} = ((T.image fun s => MulAction.orbit G s : Finset (Set S)) : Set (Set S)) := by
    ext O
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨s, rfl, h⟩; exact ⟨s, (hT s).2 h, rfl⟩
    · rintro ⟨s, h, rfl⟩; exact ⟨s, rfl, (hT s).1 h⟩
  rw [h2, h3, Set.ncard_coe_finset, ← Finset.sum_fiberwise_of_maps_to (t := T.image fun s => MulAction.orbit G s) (g := fun s => MulAction.orbit G s)
    fun s hs => Finset.mem_image_of_mem _ hs, Finset.sum_const_nat (m := Fintype.card G)]
  intro O hO
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hO
  have h4 : ∀ t ∈ T.filter (fun t => MulAction.orbit G t = MulAction.orbit G s), Nat.card (MulAction.stabilizer G t) = Nat.card (MulAction.stabilizer G s) := fun t ht => by
    have h5 := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G t
    have h6 := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G s
    simp only [← Nat.card_eq_fintype_card] at h5 h6
    rw [(Finset.mem_filter.1 ht).2, ← h6] at h5
    exact Nat.eq_of_mul_eq_mul_left (Nat.card_pos_iff.2 ⟨⟨⟨s, MulAction.mem_orbit_self s⟩⟩, inferInstance⟩) h5
  rw [Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul, ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group G s, Nat.card_eq_fintype_card]
  congr 1
  rw [← Set.toFinset_card]
  congr 1
  ext t
  rw [Finset.mem_filter, Set.mem_toFinset]
  constructor
  · rintro ⟨-, h⟩; rw [← h]; exact MulAction.mem_orbit_self t
  · intro h
    have h7 := MulAction.orbit_eq_iff.2 h
    exact ⟨(hT t).2 (by rw [h7]; exact (hT s).1 hs), h7⟩

end Burnside

/-! ## The graded trace on the quotient by a system -/
section Trace

open MvPolynomial
open FCKOSZ (piece gtr gser act act_piece Graded sub sub_graded mem_piece comb)

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {D : ℕ} {T : Fin n → MvPolynomial (Fin n) ℂ}

/-- The ideal of the coordinates of the system. -/
noncomputable abbrev idl (T : Fin n → MvPolynomial (Fin n) ℂ) : Ideal (MvPolynomial (Fin n) ℂ) := Ideal.span (Set.range T)

/-- The action of `w⁻¹` on the polynomials: `(w⁻¹ p)(x) = p(w x)`. -/
noncomputable abbrev phi (w : W) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ := sub (mat w)

theorem eval_comb (A : Matrix (Fin n) (Fin n) ℂ) (f : Fin n → MvPolynomial (Fin n) ℂ) (i : Fin n) (x : Fin n → ℂ) :
    eval x (comb A f i) = (A *ᵥ fun j => eval x (f j)) i := by
  simp [comb, Matrix.mulVec, dotProduct]

theorem eval_phi (w : W) (p : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) : eval x (phi w p) = eval (mat w *ᵥ x) p := by
  have h : (aeval x).comp (phi w) = (aeval (mat w *ᵥ x) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    change aeval x (aeval (comb (mat w) X) (X i)) = aeval (mat w *ᵥ x) (X i)
    rw [aeval_X, aeval_X]
    have := eval_comb (mat w) (X : Fin n → MvPolynomial (Fin n) ℂ) i x
    simpa [MvPolynomial.aeval_eq_eval] using this
  have := AlgHom.congr_fun h p
  simpa [MvPolynomial.aeval_eq_eval] using this

theorem phi_T (hT : IsSys W D T) (w : W) (i : Fin n) : phi w (T i) = comb (mat w) T i := by
  refine MvPolynomial.funext fun x => ?_
  rw [eval_phi, eval_comb]
  exact congrFun (hT.1 w x) i

theorem stable (hT : IsSys W D T) (w : W) : idl T ≤ (idl T).comap (phi w) := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap, phi_T hT]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

/-- The trace of `w⁻¹` on the part of degree `e` of `ℂ[V]/(θ_1, .., θ_n)`. -/
noncomputable def tr (hT : IsSys W D T) (w : W) (e : ℕ) : ℂ := gtr (sub_graded (mat w)) (idl T) (stable hT w) e

theorem piece_zero (hD : 1 ≤ D) (hT : IsSys W D T) {e : ℕ} (he : n * (D - 1) < e) : piece (idl T) e = ⊥ :=
  FCKOSZ.piece_high hD hT.2.1 (N3LAST.hsop_reg hD T hT.2.1 hT.2.2) e he

/-- The graded trace of `w⁻¹`, a polynomial. -/
noncomputable def trPoly (hT : IsSys W D T) (w : W) : Polynomial ℂ := ∑ e ∈ Finset.range (n * (D - 1) + 1), Polynomial.C (tr hT w e) * Polynomial.X ^ e

theorem trPoly_coeff (hD : 1 ≤ D) (hT : IsSys W D T) (w : W) (e : ℕ) : (trPoly hT w).coeff e = tr hT w e := by
  rw [trPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · have h2 := piece_zero hD hT (e := e) (by simpa using h)
    have h3 : Subsingleton (piece (idl T) e) := by rw [h2]; infer_instance
    rw [tr, gtr, Subsingleton.elim (LinearMap.restrict _ _) 0, map_zero]

/-- **The summand of `w` is the graded trace of `w⁻¹`.** -/
theorem trPoly_mul [Finite W] (hD : 1 ≤ D) (hT : IsSys W D T) (w : W) :
    trPoly hT w * det (1 - (Polynomial.X : Polynomial ℂ) • (mat w).map Polynomial.C) = det (1 - (Polynomial.X : Polynomial ℂ) ^ D • (mat w).map Polynomial.C) := by
  have hM : mat w ^ orderOf w = 1 := by
    have h1 : ∀ j : ℕ, mat w ^ j = mat (w ^ j) := fun j => by
      induction j with
      | zero => rw [pow_zero, pow_zero, mat_one]
      | succ j ih => rw [pow_succ, pow_succ, mat_mul, ih]
    rw [h1, pow_orderOf_eq_one, mat_one]
  obtain ⟨Q, μ, hQ, h⟩ := eigen (mat w) (orderOf w) (orderOf_pos w) hM
  rw [det_eigen hQ h, det_eigen hQ h]
  have h1 := FCKOSZ.molien hD (phi w) (sub_graded (mat w)) (mat w) 1 Q μ (fun i => aeval_X _ i) hQ h (by simp) hT.2.1 (N3LAST.hsop_reg hD T hT.2.1 hT.2.2)
    (fun i => by rw [FCKOSZ.comb_one]; exact phi_T hT w i) (stable hT w)
  have h2 : ((trPoly hT w : Polynomial ℂ) : PowerSeries ℂ) = gser (sub_graded (mat w)) (idl T) (stable hT w) := by
    ext e
    rw [Polynomial.coeff_coe, trPoly_coeff hD hT, gser, PowerSeries.coeff_mk]; rfl
  apply Polynomial.coe_injective ℂ
  rw [Polynomial.coe_mul, h2, mul_comm]
  have h3 : ∀ e : ℕ, ((∏ i, (1 - Polynomial.C (μ i) * Polynomial.X ^ e) : Polynomial ℂ) : PowerSeries ℂ) = ∏ i, (1 - PowerSeries.C (μ i) * PowerSeries.X ^ e) := fun e => by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp
  have h4 := h3 1
  simp only [pow_one] at h4
  rw [h3, h4]; exact h1

/-- The action of `W` on the part of degree `e` of the quotient. -/
noncomputable def pfun (hT : IsSys W D T) (e : ℕ) (w : W) : Module.End ℂ (piece (idl T) e) :=
  (act (phi w⁻¹) (idl T) (stable hT w⁻¹)).toLinearMap.restrict (act_piece (sub_graded (mat w⁻¹)) (idl T) (stable hT w⁻¹) e)

theorem pfun_val (hT : IsSys W D T) (e : ℕ) (w : W) (x : piece (idl T) e) : (pfun hT e w x : MvPolynomial (Fin n) ℂ ⧸ idl T) = act (phi w⁻¹) (idl T) (stable hT w⁻¹) x.1 := rfl

theorem act_mk {φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ} {I : Ideal (MvPolynomial (Fin n) ℂ)} (h : I ≤ I.comap φ) (p : MvPolynomial (Fin n) ℂ) :
    act φ I h (Ideal.Quotient.mk I p) = Ideal.Quotient.mk I (φ p) := rfl

/-- The action of `W` on the part of degree `e` of the quotient. -/
noncomputable def pieceRep (hT : IsSys W D T) (e : ℕ) : Representation ℂ W (piece (idl T) e) where
  toFun := pfun hT e
  map_one' := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    rw [pfun_val, Module.End.one_apply]
    obtain ⟨p, hp, hx⟩ := mem_piece.1 x.2
    rw [← hx, act_mk]
    refine congrArg (Ideal.Quotient.mk (idl T)) (MvPolynomial.funext fun x => ?_)
    rw [eval_phi, inv_one, mat_one, one_mulVec]
  map_mul' u w := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    rw [Module.End.mul_apply, pfun_val, pfun_val, pfun_val]
    obtain ⟨p, hp, hx⟩ := mem_piece.1 x.2
    rw [← hx, act_mk, act_mk, act_mk]
    refine congrArg (Ideal.Quotient.mk (idl T)) (MvPolynomial.funext fun x => ?_)
    rw [eval_phi, eval_phi, eval_phi, _root_.mul_inv_rev, mat_mulVec]

theorem pieceRep_char (hT : IsSys W D T) (e : ℕ) (w : W) : (pieceRep hT e).character w = tr hT w⁻¹ e := rfl

instance piece_finite (I : Ideal (MvPolynomial (Fin n) ℂ)) (e : ℕ) : FiniteDimensional ℂ (piece I e) := by
  have : FiniteDimensional ℂ (homogeneousSubmodule (Fin n) ℂ e) := by
    have h : homogeneousSubmodule (Fin n) ℂ e ≤ MvPolynomial.restrictTotalDegree (Fin n) ℂ e := fun p hp => by
      rw [MvPolynomial.mem_restrictTotalDegree]
      exact MvPolynomial.IsHomogeneous.totalDegree_le hp
    have : FiniteDimensional ℂ (MvPolynomial.restrictTotalDegree (Fin n) ℂ e) := by infer_instance
    exact Submodule.finiteDimensional_of_le h
  unfold piece; infer_instance

/-- The number of the invariants of `K` in the part of degree `e`. -/
noncomputable def invDim (hT : IsSys W D T) (K : Subgroup W) (e : ℕ) : ℕ := finrank ℂ (Representation.invariants ((pieceRep hT e).comp K.subtype))

theorem invDim_eq [Finite W] (hT : IsSys W D T) (K : Subgroup W) [Fintype K] (e : ℕ) : (Nat.card K : ℂ) * invDim hT K e = ∑ w : K, tr hT w.1 e := by
  have h0 : (Nat.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have : Invertible (Nat.card K : ℂ) := invertibleOfNonzero h0
  rw [invDim, ← Representation.card_inv_mul_sum_char_eq_finrank, mul_inv_cancel_left₀ h0, ← Equiv.sum_comp (Equiv.inv K)]
  refine Finset.sum_congr rfl fun w _ => ?_
  have : Representation.character ((pieceRep hT e).comp K.subtype) (Equiv.inv K w) = (pieceRep hT e).character (w.1)⁻¹ := rfl
  rw [this, pieceRep_char, inv_inv]

end Trace

/-! ## The remark -/
section Main

open MvPolynomial (mem_ideal_span_monomial_image)
open Polynomial

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

/-- `det(1 - q^e w)`, a polynomial in `q`. -/
noncomputable def dt (w : W) (e : ℕ) : ℂ[X] := det (1 - (X : ℂ[X]) ^ e • (mat w).map C)

/-- `𝒫_K(q) = (1/|K|) ∑_(w ∈ K) det(1 - q^D w)/det(1 - q w)`, a rational function; the remark has `D = k h + 1`. -/
noncomputable def PK (K : Subgroup W) [Fintype K] (D : ℕ) : RatFunc ℂ :=
  1 / (Nat.card K : RatFunc ℂ) * ∑ w : K, algebraMap ℂ[X] (RatFunc ℂ) (dt w.1 D) / algebraMap ℂ[X] (RatFunc ℂ) (dt w.1 1)

theorem dt_ne (w : W) (e : ℕ) (he : 1 ≤ e) : dt w e ≠ 0 := fun h => by
  have h1 := congrArg (Polynomial.eval 0) h
  have h2 : (dt w e).eval 0 = 1 := by
    rw [dt, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    have : (Polynomial.evalRingHom (0 : ℂ)).mapMatrix (1 - (X : ℂ[X]) ^ e • (mat w).map C) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [show e ≠ 0 by omega]
      · simp [hij, show e ≠ 0 by omega]
    rw [this, det_one]
  rw [h2, Polynomial.eval_zero] at h1
  exact one_ne_zero h1

theorem PK_poly [Finite W] (K : Subgroup W) [Fintype K] {D : ℕ} (hD : 1 ≤ D) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : IsSys W D T) :
    (Nat.card K : ℂ[X]) * (∑ e ∈ Finset.range (n * (D - 1) + 1), (invDim hT K e : ℕ[X]) * X ^ e).map (Nat.castRingHom ℂ) = ∑ w : K, trPoly hT w.1 ∧
    algebraMap ℂ[X] (RatFunc ℂ) ((∑ e ∈ Finset.range (n * (D - 1) + 1), (invDim hT K e : ℕ[X]) * X ^ e).map (Nat.castRingHom ℂ)) = PK K D := by
  have h1 : (Nat.card K : ℂ[X]) * (∑ e ∈ Finset.range (n * (D - 1) + 1), (invDim hT K e : ℕ[X]) * X ^ e).map (Nat.castRingHom ℂ) = ∑ w : K, trPoly hT w.1 := by
    simp only [trPoly]
    rw [Finset.sum_comm, Polynomial.map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_mul, ← map_sum, ← invDim_eq hT K e]
    simp [mul_assoc]
  refine ⟨h1, ?_⟩
  have h2 : ∀ w : K, algebraMap ℂ[X] (RatFunc ℂ) (dt w.1 D) / algebraMap ℂ[X] (RatFunc ℂ) (dt w.1 1) = algebraMap ℂ[X] (RatFunc ℂ) (trPoly hT w.1) := fun w => by
    have h3 : algebraMap ℂ[X] (RatFunc ℂ) (dt w.1 1) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).2 (dt_ne w.1 1 le_rfl)
    rw [div_eq_iff h3, ← map_mul, dt, dt, pow_one, trPoly_mul hD hT]
  rw [PK, Finset.sum_congr rfl fun w _ => h2 w, ← map_sum, ← h1, map_mul, map_natCast, one_div, inv_mul_cancel_left₀]
  exact Nat.cast_ne_zero.2 Nat.card_pos.ne'

theorem Ract_mul' {k : ℕ} (u w : W) (a : Set W × (Fin k → W)) : Ract (u * w) a = Ract u (Ract w a) := by
  refine Prod.ext (Set.ext fun g => ?_) rfl
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨w * t, ⟨t, ht, rfl⟩, mul_assoc _ _ _⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, (mul_assoc _ _ _).symm⟩

theorem Ract_one' {k : ℕ} (a : Set W × (Fin k → W)) : Ract (1 : W) a = a := by
  refine Prod.ext (Set.ext fun g => ?_) rfl
  constructor
  · rintro ⟨t, ht, rfl⟩; rwa [one_mul]
  · intro h; exact ⟨g, h, (one_mul g).symm⟩

/-- The `K`-orbits in `Park_c(m + 1)` that `g^j` maps to themselves. -/
def Kept (K : Subgroup W) (c : W) (m j : ℕ) : Set (Set (Set W × (Fin (m + 2) → W))) :=
  {O | ∃ a ∈ LPark c (m + 1), O = {b | ∃ w ∈ K, b = Ract w a} ∧ (rotG c)^[j] '' O = O}

/-- The count of the kept orbits with the fixed points of the elements of `K`. -/
theorem kept_count (K : Subgroup W) [Fintype K] {c : W} {m : ℕ} (j : ℕ) (hfin : (LPark c (m + 1)).Finite)
    (h1 : ∀ (w : W), ∀ a ∈ LPark c (m + 1), Ract w a ∈ LPark c (m + 1)) (h2 : ∀ a ∈ LPark c (m + 1), rotG c a ∈ LPark c (m + 1))
    (h3 : ∀ (w : W) (a : Set W × (Fin (m + 2) → W)), rotG c (Ract w a) = Ract w (rotG c a)) :
    ∑ w : K, {a | a ∈ LPark c (m + 1) ∧ Ract w.1 ((rotG c)^[j] a) = a}.ncard = (Kept K c m j).ncard * Fintype.card K := by
  classical
  let _ : MulAction K (LPark c (m + 1)) :=
    { smul := fun w a => ⟨Ract w.1 a, h1 w a a.2⟩
      one_smul := fun a => Subtype.ext (Ract_one' _)
      mul_smul := fun u w a => Subtype.ext (Ract_mul' u.1 w.1 _) }
  have hs : ∀ (w : K) (a : LPark c (m + 1)), ((w • a : LPark c (m + 1)) : Set W × (Fin (m + 2) → W)) = Ract w.1 a := fun _ _ => rfl
  have := hfin.fintype
  have h4 : ∀ i : ℕ, ∀ a ∈ LPark c (m + 1), (rotG c)^[i] a ∈ LPark c (m + 1) := fun i => by
    induction i with
    | zero => exact fun a ha => ha
    | succ i ih => exact fun a ha => by rw [Function.iterate_succ_apply]; exact ih _ (h2 a ha)
  have h5 : ∀ (i : ℕ) (w : W) (a : Set W × (Fin (m + 2) → W)), (rotG c)^[i] (Ract w a) = Ract w ((rotG c)^[i] a) := fun i => by
    induction i with
    | zero => exact fun w a => rfl
    | succ i ih => exact fun w a => by rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h3, ih]
  let f : LPark c (m + 1) → LPark c (m + 1) := fun a => ⟨(rotG c)^[j] a, h4 j a a.2⟩
  have hf : ∀ (w : K) a, f (w • a) = w • f a := fun w a => Subtype.ext (h5 j w.1 a)
  have h6 := burnside (G := K) f hf
  have horb : ∀ a : LPark c (m + 1), Subtype.val '' MulAction.orbit K a = {b | ∃ w ∈ K, b = Ract w (a : Set W × (Fin (m + 2) → W))} := fun a => by
    ext b; constructor
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩; exact ⟨w.1, w.2, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨(⟨w, hw⟩ : K) • a, ⟨_, rfl⟩, rfl⟩
  have him : ∀ O : Set (LPark c (m + 1)), (rotG c)^[j] '' (Subtype.val '' O) = Subtype.val '' (f '' O) := fun O => by
    rw [Set.image_image, Set.image_image]
  have h7 : Kept K c m j = (fun O => Subtype.val '' O) '' {O | ∃ s, O = MulAction.orbit K s ∧ f '' O = O} := by
    ext O; constructor
    · rintro ⟨a, ha, rfl, h⟩
      refine ⟨_, ⟨⟨a, ha⟩, rfl, ?_⟩, horb ⟨a, ha⟩⟩
      rw [← horb ⟨a, ha⟩, him] at h
      exact Subtype.val_injective.image_injective h
    · rintro ⟨_, ⟨a, rfl, h⟩, rfl⟩
      refine ⟨a, a.2, horb a, ?_⟩
      change (rotG c)^[j] '' (Subtype.val '' _) = Subtype.val '' _
      rw [him, h]
  rw [h7, Set.ncard_image_of_injective _ Subtype.val_injective.image_injective, ← h6]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr ⟨fun a => ⟨⟨a.1, a.2.1⟩, Subtype.ext a.2.2⟩, fun a => ⟨a.1.1, a.1.2, congrArg Subtype.val a.2⟩, fun _ => rfl, fun _ => rfl⟩

/-- A primitive root of unity of order `h` is the power `ω₀^(m+1)` of a primitive root of unity of order `(m+1) h`. -/
theorem lift_root {h : ℕ} (hh : 0 < h) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ h) (m : ℕ) : ∃ ω₀ : ℂ, IsPrimitiveRoot ω₀ ((m + 1) * h) ∧ ω₀ ^ (m + 1) = ζ := by
  have h1 := Galois.om_prim hh m
  have h2 : IsPrimitiveRoot (om (m + 1) h ^ (m + 1)) h := h1.pow (by positivity) rfl
  obtain ⟨u, hu, hu1⟩ := ComplexParking.Types.lift_exp hh (Nat.succ_pos m) h2 hζ
  refine ⟨om (m + 1) h ^ u, h1.pow_of_coprime u (by rwa [mul_comm]), ?_⟩
  rw [hu1, ← pow_mul, ← pow_mul, mul_comm]

/-- An integral polynomial has one value at all primitive roots of unity of an order, if one value is an integer. -/
theorem same_value (P : ℕ[X]) {N : ℕ} (hN : 0 < N) {ω₀ ω : ℂ} (h0 : IsPrimitiveRoot ω₀ N) (h : IsPrimitiveRoot ω N) (j M : ℕ)
    (hv : P.eval₂ (Nat.castRingHom ℂ) (ω₀ ^ j) = M) : P.eval₂ (Nat.castRingHom ℂ) (ω ^ j) = M := by
  obtain ⟨v, hv1, rfl⟩ := ComplexParking.Types.lift_exp hN one_pos h0 h
  rw [mul_one] at hv1
  let Q : ℤ[X] := (P.map (Nat.castRingHom ℤ)).comp (X ^ j) - C (M : ℤ)
  have hQ : ∀ z : ℂ, aeval z Q = P.eval₂ (Nat.castRingHom ℂ) (z ^ j) - M := fun z => by
    simp only [Q, map_sub, aeval_def, eval₂_comp, eval₂_map, eval₂_C, eval₂_pow, eval₂_X]
    congr 2
  have h1 : minpoly ℤ ω₀ ∣ Q := minpoly.isIntegrallyClosed_dvd (h0.isIntegral hN) (by rw [hQ, hv, sub_self])
  have h2 := h0.pow_isRoot_minpoly hv1
  obtain ⟨R, hR⟩ := h1
  have h3 : aeval (ω₀ ^ v) Q = 0 := by
    rw [hR, map_mul, aeval_def, ← eval_map]
    have h4 : (minpoly ℤ ω₀).map (algebraMap ℤ ℂ) = (minpoly ℤ ω₀).map (Int.castRingHom ℂ) := rfl
    rw [h4, h2.eq_zero, zero_mul]
  rw [hQ] at h3
  exact sub_eq_zero.1 h3

/-- **Solomon's formula** [Solomon 1963, (5)], the two variables `q` and `t`: `(1/|W|) ∑_w det(1 + t w)/det(1 - q w) = ∏_i (1 + t q^(d_i - 1))/(1 - q^(d_i))`.
Here `t` is an arbitrary element of the field `ℂ(q)`. -/
def SolomonFormula (W : Subgroup (GL (Fin n) ℂ)) [Fintype W] (d : Fin n → ℕ) : Prop :=
  ∀ t : RatFunc ℂ, 1 / (Nat.card W : RatFunc ℂ) * ∑ w : W, det (1 + t • (mat w).map (algebraMap ℂ (RatFunc ℂ))) / det (1 - (RatFunc.X : RatFunc ℂ) • (mat w).map (algebraMap ℂ (RatFunc ℂ))) =
    ∏ i, (1 + t * RatFunc.X ^ (d i - 1)) / (1 - RatFunc.X ^ d i)

theorem dt_ratFunc (w : W) (e : ℕ) : algebraMap ℂ[X] (RatFunc ℂ) (dt w e) = det (1 - (RatFunc.X : RatFunc ℂ) ^ e • (mat w).map (algebraMap ℂ (RatFunc ℂ))) := by
  rw [dt, RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.one_apply, apply_ite (algebraMap ℂ[X] (RatFunc ℂ)), RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  exact mul_comm _ _

/-- **Remark 11.6** (orbits of subgroups). Let `W` be a finite irreducible reflection group with (D), `c` a Coxeter element, `k ≥ 1`, `K` a subgroup of `W`.
(1) `𝒫_K(q)` is a polynomial `P` whose coefficients are integers `≥ 0`: the numbers of the invariants of `K` in the parts of the graded representation `ℂ[V]/(θ)`; the summand of `w` is the graded trace of `w⁻¹`.
(2) For every primitive root of unity `ω` of order `k h` and every `j`, the number of the `K`-orbits in `Park_c(k)` that `g^j` maps to themselves is `𝒫_K(ω^j)`.
(3) For `u` prime to `|W|` the map `w ↦ w^u` is a bijection of `K`. -/
theorem remark_11_5 [Fintype W] (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ h) {c : W} (hc : Printed.HasReg W ζ⁻¹ c) (m : ℕ)
    (K : Subgroup W) [Fintype K] :
    (∀ (T : Fin n → MvPolynomial (Fin n) ℂ) (hT : IsSys W ((m + 1) * h + 1) T) (w : W),
      algebraMap ℂ[X] (RatFunc ℂ) (dt w ((m + 1) * h + 1)) / algebraMap ℂ[X] (RatFunc ℂ) (dt w 1) = algebraMap ℂ[X] (RatFunc ℂ) (trPoly hT w)) ∧
    (∃ P : ℕ[X], algebraMap ℂ[X] (RatFunc ℂ) (P.map (Nat.castRingHom ℂ)) = PK K ((m + 1) * h + 1) ∧
      ∀ (ω : ℂ), IsPrimitiveRoot ω ((m + 1) * h) → ∀ j : ℕ, ((Kept K c m j).ncard : ℂ) = P.eval₂ (Nat.castRingHom ℂ) (ω ^ j)) ∧
    ∀ u : ℕ, u.Coprime (Nat.card W) → Set.BijOn (fun w : W => w ^ u) K K := by
  classical
  have hh := duality_pos hW.toIsFinIrr hD
  have hN : 0 < (m + 1) * h := by positivity
  set D := (m + 1) * h + 1 with hDD
  have hD1 : 1 ≤ D := by omega
  refine ⟨fun T hT w => ?_, ?_, fun u hu => ?_⟩
  · have h3 : algebraMap ℂ[X] (RatFunc ℂ) (dt w 1) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).2 (dt_ne w 1 le_rfl)
    rw [div_eq_iff h3, ← map_mul, dt, dt, pow_one, trPoly_mul hD1 hT]
  · -- a primitive root `ω₀` with `ω₀^(m+1) = ζ`
    obtain ⟨ω₀, h0, h01⟩ := lift_root hh hζ m
    have hc' : Printed.HasReg W (ω₀ ^ (m + 1))⁻¹ c := by rw [h01]; exact hc
    obtain ⟨-, ⟨T, hT, -⟩, -, h4, -, h6⟩ := theorem_main hW hD m h0 hc'
    obtain ⟨h7, h8⟩ := PK_poly K hD1 hT
    refine ⟨_, h8, fun ω hω j => ?_⟩
    set P : ℕ[X] := ∑ e ∈ Finset.range (n * (D - 1) + 1), (invDim hT K e : ℕ[X]) * X ^ e with hP
    refine (same_value P hN h0 hω j _ ?_).symm
    have hfin : (LPark c (m + 1)).Finite := by
      have h1 := h6 1 0
      simp only [Int.cast_zero, ZMod.val_zero, Function.iterate_zero, id_eq, Ract_one', and_true, Set.ofPred_mem_eq] at h1
      exact Set.finite_of_ncard_ne_zero (by rw [h1]; positivity)
    have hiter : ∀ (i : ℕ) (a), a ∈ LPark c (m + 1) → (rotG c)^[(((i : ℤ) : ZMod ((m + 1) * h))).val] a = (rotG c)^[i] a := fun i a ha => by
      have h9 : Function.IsPeriodicPt (rotG c) ((m + 1) * h) a := (h4 a ha).2.1
      rw [Int.cast_natCast, ZMod.val_natCast]
      exact h9.iterate_mod_apply i
    have hcount := kept_count K (m := m) (c := c) j hfin (fun w a ha => ((h4 a ha).2.2 w).1) (fun a ha => (h4 a ha).1) (fun w a => Printed.rotG_Ract c w a)
    have hl0 : ω₀ ^ j ≠ 0 := pow_ne_zero _ (h0.ne_zero hN.ne')
    have hl : (ω₀ ^ j) ^ D = ω₀ ^ j := by rw [hDD, pow_succ, ← pow_mul, mul_comm j, pow_mul, h0.pow_eq_one, one_pow, one_mul]
    have hval : ∀ w : W, (trPoly hT w).eval (ω₀ ^ j) = ({a | a ∈ LPark c (m + 1) ∧ Ract w ((rotG c)^[j] a) = a}.ncard : ℂ) := fun w => by
      have hM : mat w ^ orderOf w = 1 := by
        have h1 : ∀ j : ℕ, mat w ^ j = mat (w ^ j) := fun j => by
          induction j with
          | zero => rw [pow_zero, pow_zero, mat_one]
          | succ j ih => rw [pow_succ, pow_succ, mat_mul, ih]
        rw [h1, pow_orderOf_eq_one, mat_one]
      obtain ⟨Q, μ, hQ, h10⟩ := eigen (mat w) (orderOf w) (orderOf_pos w) hM
      have h11 := trPoly_mul hD1 hT w
      rw [det_eigen hQ h10, det_eigen hQ h10] at h11
      rw [value μ _ h11 hl hl0]
      have h12 := h6 w j
      have h13 : {a | a ∈ LPark c (m + 1) ∧ Ract w ((rotG c)^[((j : ℤ) : ZMod ((m + 1) * h)).val] a) = a} = {a | a ∈ LPark c (m + 1) ∧ Ract w ((rotG c)^[j] a) = a} :=
        Set.ext fun a => and_congr_right fun ha => by rw [hiter j a ha]
      have h14 := FCKOSZ.ker_dim (mat w) Q μ hQ h10 (ω₀ ^ j)⁻¹
      rw [h13, _root_.zpow_neg, zpow_natCast, show Module.finrank ℂ (LinearMap.ker (mat w - (ω₀ ^ j)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin) = _ from h14] at h12
      rw [h12, hDD]; push_cast; rfl
    have h15 := congrArg (Polynomial.eval (ω₀ ^ j)) h7
    rw [eval_mul, eval_natCast, eval_finsetSum, Finset.sum_congr rfl fun w _ => hval w.1, ← Nat.cast_sum, hcount, eval_map, Nat.cast_mul, mul_comm, Nat.card_eq_fintype_card] at h15
    exact mul_right_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero) h15
  · refine ⟨fun w hw => K.pow_mem hw u, ((powCoprime hu.symm).injective).injOn, fun w hw => ?_⟩
    have h1 : u.Coprime (Nat.card K) := Nat.Coprime.coprime_dvd_right (Subgroup.card_subgroup_dvd_card K) hu
    obtain ⟨v, hv⟩ := (powCoprime (G := K) h1.symm).surjective ⟨w, hw⟩
    exact ⟨v.1, v.2, congrArg Subtype.val hv⟩

/-- A `W`-orbit in `Park_c(m + 1)` is a tuple `(v_0, .., v_(m+1))` of `NC^(m+1)(c)`, and `g` acts on the tuples by the rotation. -/
theorem kept_top {c : W} {m : ℕ} (h2 : ∀ a ∈ LPark c (m + 1), rotG c a ∈ LPark c (m + 1)) (h3 : ∀ (w : W) (a : Set W × (Fin (m + 2) → W)), rotG c (Ract w a) = Ract w (rotG c a)) (j : ℕ) :
    (Kept ⊤ c m j).ncard = {v | v ∈ ComplexParking.Sieve.NC c (m + 1) ∧ (ComplexParking.Sieve.rotG c ^ j) v = v}.ncard := by
  have horb : ∀ {a b : Set W × (Fin (m + 2) → W)}, a ∈ LPark c (m + 1) → b ∈ LPark c (m + 1) → ((∃ w : W, b = Ract w a) ↔ b.2 = a.2) := by
    intro a b ha hb
    constructor
    · rintro ⟨w, rfl⟩; rfl
    · intro h
      obtain ⟨⟨u, hu⟩, -⟩ := ha
      obtain ⟨⟨u', hu'⟩, -⟩ := hb
      refine ⟨u' * u⁻¹, Prod.ext ?_ h⟩
      change b.1 = {g | ∃ t ∈ a.1, g = u' * u⁻¹ * t}
      rw [hu, hu', h]
      ext g; constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨u * t, ⟨t, ht, rfl⟩, by group⟩
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, by group⟩
  have h4 : ∀ i : ℕ, ∀ a ∈ LPark c (m + 1), (rotG c)^[i] a ∈ LPark c (m + 1) := fun i => by
    induction i with
    | zero => exact fun a ha => ha
    | succ i ih => exact fun a ha => by rw [Function.iterate_succ_apply]; exact ih _ (h2 a ha)
  have h5 : ∀ (i : ℕ) (w : W) (a : Set W × (Fin (m + 2) → W)), (rotG c)^[i] (Ract w a) = Ract w ((rotG c)^[i] a) := fun i => by
    induction i with
    | zero => exact fun w a => rfl
    | succ i ih => exact fun w a => by rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h3, ih]
  have h6 : ∀ (i : ℕ) (a : Set W × (Fin (m + 2) → W)), ((rotG c)^[i] a).2 = (ComplexParking.Sieve.rotG c ^ i) a.2 := fun i => by
    induction i with
    | zero => exact fun a => rfl
    | succ i ih => exact fun a => by rw [Function.iterate_succ_apply', pow_succ', Equiv.Perm.mul_apply, ← ih]; rfl
  symm
  refine Set.ncard_congr (fun v _ => {b | ∃ w ∈ (⊤ : Subgroup W), b = Ract w (cosetFix 1 (v 0), v)}) ?_ ?_ ?_
  · rintro v ⟨hv, hj⟩
    have hv' : ((cosetFix 1 (v 0), v) : Set W × (Fin (m + 2) → W)) ∈ LPark c (m + 1) := ⟨⟨1, rfl⟩, hv⟩
    refine ⟨_, hv', rfl, ?_⟩
    obtain ⟨u, hu⟩ := (horb hv' (h4 j _ hv')).2 (by rw [h6]; exact hj)
    ext b; constructor
    · rintro ⟨_, ⟨w, -, rfl⟩, rfl⟩
      exact ⟨w * u, trivial, by rw [h5, hu, Ract_mul']⟩
    · rintro ⟨w, -, rfl⟩
      exact ⟨Ract (w * u⁻¹) (cosetFix 1 (v 0), v), ⟨_, trivial, rfl⟩, by rw [h5, hu, ← Ract_mul', inv_mul_cancel_right]⟩
  · rintro v v' ⟨hv, -⟩ ⟨hv', -⟩ h
    have h1 : ((cosetFix 1 (v 0), v) : Set W × (Fin (m + 2) → W)) ∈ {b | ∃ w ∈ (⊤ : Subgroup W), b = Ract w (cosetFix 1 (v' 0), v')} := by
      rw [← h]; exact ⟨1, trivial, (Ract_one' _).symm⟩
    obtain ⟨w, -, hw⟩ := h1
    exact congrArg Prod.snd hw
  · rintro _ ⟨a, ha, rfl, h⟩
    have hv : ((cosetFix 1 (a.2 0), a.2) : Set W × (Fin (m + 2) → W)) ∈ LPark c (m + 1) := ⟨⟨1, rfl⟩, ha.2⟩
    have h7 : (rotG c)^[j] a ∈ {b | ∃ w ∈ (⊤ : Subgroup W), b = Ract w a} := by
      rw [← h]; exact ⟨a, ⟨1, trivial, (Ract_one' _).symm⟩, rfl⟩
    obtain ⟨w, -, hw⟩ := h7
    refine ⟨a.2, ⟨ha.2, by rw [← h6, hw]; rfl⟩, ?_⟩
    obtain ⟨u, hu⟩ := (horb hv ha).2 rfl
    obtain ⟨u', hu'⟩ := (horb ha hv).2 rfl
    ext b; constructor
    · rintro ⟨w, -, rfl⟩; exact ⟨w * u', trivial, by rw [Ract_mul', ← hu']⟩
    · rintro ⟨w, -, rfl⟩; exact ⟨w * u, trivial, by rw [Ract_mul', ← hu]⟩

/-- **Remark 11.6, the case `K = W`.** Solomon's formula gives `𝒫_W(q) = Cat^(k)(q)`, and then (2) of `remark_11_5` gives the count of the fixed points of the rotation on `NC^(k)(c)`
(the third part of the theorem on the sieving), a second proof. -/
theorem remark_11_5_solomon [Fintype W] [Fintype (⊤ : Subgroup W)] (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {d : Fin n → ℕ} (hd : IsDegrees W d) (solomon1963_formula5 : SolomonFormula W d)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ h) {c : W} (hc : Printed.HasReg W ζ⁻¹ c) (m : ℕ) :
    ∃ P : ℕ[X], algebraMap ℂ[X] (RatFunc ℂ) (P.map (Nat.castRingHom ℂ)) = PK (⊤ : Subgroup W) ((m + 1) * h + 1) ∧ ComplexParking.Sieve.IsCat d h (m + 1) P ∧
      ∀ (ω : ℂ), IsPrimitiveRoot ω ((m + 1) * h) → ∀ j : ℕ,
        ({v | v ∈ ComplexParking.Sieve.NC c (m + 1) ∧ (ComplexParking.Sieve.rotG c ^ j) v = v}.ncard : ℂ) = P.eval₂ (Nat.castRingHom ℂ) (ω ^ j) := by
  classical
  obtain ⟨-, ⟨P, h1, h2⟩, -⟩ := remark_11_5 hW hD hζ hc m (⊤ : Subgroup W)
  have hh := duality_pos hW.toIsFinIrr hD
  have hd1 : ∀ i, 1 ≤ d i := by
    obtain ⟨f, d0, θ, ds, hf, hθ⟩ := exists_basic hW.toIsFinIrr hW.gen
    obtain ⟨σ, hσ⟩ := degrees_perm hW ⟨f, hf⟩ hd
    exact fun i => by rw [hσ]; exact deg_pos hW.toIsFinIrr.finite hf hθ _
  have hX : ∀ e : ℕ, 1 ≤ e → (1 : RatFunc ℂ) - RatFunc.X ^ e ≠ 0 := fun e he h0 => by
    have h3 : algebraMap ℂ[X] (RatFunc ℂ) (1 - X ^ e) = 0 := by rw [map_sub, map_one, map_pow, RatFunc.algebraMap_X, h0]
    have h4 := (map_eq_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).1 h3
    have := congrArg (Polynomial.eval 0) h4
    simp [show e ≠ 0 by omega] at this
  have h3 : PK (⊤ : Subgroup W) ((m + 1) * h + 1) = ∏ i, (1 - RatFunc.X ^ ((m + 1) * h + d i)) / (1 - RatFunc.X ^ d i) := by
    have h4 := solomon1963_formula5 (-RatFunc.X ^ ((m + 1) * h + 1))
    rw [PK, Subgroup.card_top, ← (Subgroup.topEquiv (G := W)).symm.sum_comp]
    refine Eq.trans (congrArg _ (Finset.sum_congr rfl fun w _ => ?_)) (h4.trans (Finset.prod_congr rfl fun i _ => ?_))
    · rw [dt_ratFunc, dt_ratFunc, pow_one, neg_smul, ← sub_eq_add_neg]; rfl
    · rw [neg_mul, ← sub_eq_add_neg, ← pow_add, show (m + 1) * h + 1 + (d i - 1) = (m + 1) * h + d i by have := hd1 i; omega]
  refine ⟨P, h1, ?_, fun ω hω j => ?_⟩
  · apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
    apply IsFractionRing.injective ℂ[X] (RatFunc ℂ)
    rw [Polynomial.map_mul, Polynomial.map_map, map_mul, show (Int.castRingHom ℂ).comp (Nat.castRingHom ℤ) = Nat.castRingHom ℂ from Subsingleton.elim _ _, h1, h3, Finset.prod_div_distrib]
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X, map_prod, map_sub, map_one, map_pow, RatFunc.algebraMap_X]
    exact div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun i _ => hX _ (hd1 i))
  · rw [← h2 ω hω j, kept_top]
    · obtain ⟨ω₀, h0, h01⟩ := lift_root hh hζ m
      exact fun a ha => ((theorem_main hW hD m h0 (by rw [h01]; exact hc)).2.2.2.1 a ha).1
    · exact fun w a => Printed.rotG_Ract c w a

end Main

end StrongParking.Remark115
