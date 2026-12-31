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
# Corollary 9.7

This file proves Corollary 9.7 by the proof that the paper prints. The statement is the one of `Statements.lean`. The file does not use the other proof of
Corollary 9.7 in the library; it uses library theorems for other statements.

=== NOTATION
V = ℂ^n. W ⊂ GL_n(ℂ) is a finite irreducible reflection group with the degrees d_1 <= .. <= d_n and the codegrees d*_i. (D) says that
d_i + d*_i = h for all i, h = d_n. f_1, .., f_n are basic invariants, π = (f_1, .., f_n) is the orbit map, J its Jacobian matrix, and
ξ_i are the basic equivariant fields. s is a point of ℂ^n and e_n the last unit vector. U(s) and E(x) are the matrices of Lemma 4.6 with
J(x) E(x) = U(π(x)). The roots of s are the zeros t of det(U(s) + t), with the multiplicity m_t. λ*s = (λ^{d_i} s_i)_i. ℓ is the
reflection length. A system of degree D is an equivariant map T : V -> V whose coordinates are homogeneous of degree D and which has
only the zero 0; V^T is the set of its fixed points, and T is reduced if all fixed points are simple. Park_c(k) is the set of the pairs
(u W_{Fix(v_0)}; v_0, .., v_k) with v_0 .. v_k = c and Σ ℓ(v_i) = ℓ(c), and g is its rotation. All numbers of statements and formulas
are the numbers of the paper "The Strong Parking Conjecture for reflection groups".

=== HAND PROOF
The proof is Etingof's argument (Armstrong, Reiner, Rhoades, Parking spaces, Theorem A.1) in the form of operators. Put
T = T_ϑ, p = kh + 1, and P_r = 1 - r for a reflection r. For a root α_r of r with (α_r, α_r) = 2,
P_r y = (α_r, y) α_r.

The sum of all P_r. It commutes with W, so it is a scalar by Schur's lemma. Its trace is 2 times the number of reflections,
that is 2 Σ (d_i - 1) = n h. So Σ_r P_r = h.

The equation of T. T is equivariant, so T maps each mirror into itself, and q_r(y) = (α_r, T(y))/(α_r, y) is a polynomial.
The equations (9.4) of the Dunkl operators then read
    h dT(y) = p Σ_r q_r(y) P_r        for all y.

A fixed point x. Put D = dT(x), and let S be the sum of the P_r over the reflections r that fix x. If r does not fix x,
then (α_r, T(x)) = (α_r, x) is not 0 and q_r(x) = 1. If r fixes x, differentiate P_r T(y) = q_r(y) P_r y at x; as P_r x = 0,
this gives P_r D = q_r(x) P_r. So Σ_{r fixes x} q_r(x) P_r = S D, and
    h D = p (h - S + S D),   that is   (h - p S)(D - 1) = h (p - 1).
The right side is a nonzero scalar, so D - 1 is injective, hence invertible. (More exactly, S is 0 on the fixed space of
W_x and is the Coxeter number h' on each irreducible summand of W_x, which gives the eigenvalues of D.)

So each fixed point is simple. The ideal of the values of ϑ has finite codimension, so T has only the zero 0. Hence T is a
reduced system of degree kh + 1. Theorem 3.1(2) gives the bijection.

The example. Let W be the complexification of a real reflection group and c a Coxeter element. By the classical theorem of
Coxeter c^{-1}, which is a Coxeter element too, has a regular eigenvector with the eigenvalue e^{2πi/h}, where h is its
order and the largest degree. So c has a regular eigenvector with the eigenvalue e^{-2πi/h} = ω^{-k} for
ω = e^{2πi/(kh)}, and ω is a primitive root of unity of order kh. So c and ω are as in Theorem 3.1, and the corollary
applies to them.

=== THE LEAN PROOF
`reflection_number`, `exponent_total`, `reflection_sum` give Σ P_r = h; `mirror_derivative`, `fixed_operator`,
`left_factor` treat a fixed point. The number of the reflections is found by a comparison of two coefficients in the orbit
count of the system Θ, for all k. The example is `example_coxeter_short`; its proof goes to the real form of W with
`real_refl`, `real_cox` and `real_invariants`.

=== FIDELITY
The printed statement:
The system $T_\vartheta$ is reduced. Let $c$ and $\omega$ be as in Theorem 3.1, for example a Coxeter element and $\omega = e^{2\pi i/(kh)}$. Then there is a bijection $V^{T_\vartheta} \to \mathrm{Park}_c(k)$ that commutes with $W$ and carries the multiplication by $\omega$ to $g$.

The Lean statements in words (these are the words of the list in `Statements.lean`, and names of lemmas in them refer to that list):
* corollary_cherednik_short : In the setting of the paper with W a group of real orthogonal matrices and vectors alpha_r as in lemma_dunkl, let k = m + 1 and vt a good linear map (lemma_dunkl) for the parameter (kh+1)/h and the degree kh + 1, such that the quotient of the polynomial ring by the ideal that the image of vt generates has a finite dimension. Then T_vt = (vt(e_1)..vt(e_n)) is a reduced system of degree kh + 1; and for each primitive root of unity w0 of order kh and each c in W with an eigenvector for w0^{-k} that no reflection fixes there is a function Phi that maps the fixed points of T_vt bijectively onto LPark(c, k), with w x a fixed point, Phi(w x) = w Phi(x), w0 x a fixed point and Phi(w0 x) = g Phi(x) for each fixed point x and w in W.
  It has the type of the theorem corollary_cherednik of the file `Statements.lean`; the last lines of this file check this.

* example_coxeter_short : Let W be a subgroup of GL_n(C) with basic invariants f of degrees d, basic equivariant fields theta of codegrees ds, d non-decreasing in the index, h the degree of the last index, and d_i + ds_i = h for all i, where W is a finite irreducible group, not 1, generated by complex reflections. Suppose that every matrix of W is real and orthogonal. Let c be a Coxeter element of W: there are linearly independent real vectors a_1, .., a_n of length 1 and elements s_i of W that act as x -> x - 2 (a_i, x) a_i, with (a_i, a_j) = -cos(pi / order(s_i s_j)) for i not equal to j, the s_i generate W, and c = s_1 s_2 .. s_n in the order of the index. Let m be a natural number and w = exp(2 pi i / ((m + 1) h)). Then w is a primitive root of unity of order (m + 1) h, and c has an eigenvector with the eigenvalue w^(-(m + 1)) that no reflection of W fixes. The number k >= 1 of the paper is m + 1. Every simple system and every order of the product is allowed, because a and s are arbitrary.
  It has the type of the theorem example_coxeter of the file `Separate.lean`.
* corollary_cherednik_coxeter_short : Let W, f, d, theta, ds, h be as in example_coxeter, with all matrices of W real and orthogonal. For each reflection r of W let a_r be a vector with (a_r, a_r) = 2 (bilinear form, sum of the products of the coordinates) that is orthogonal to every vector fixed by r. Let m be a natural number, and let vt be a linear map from C^n to the polynomials in n variables such that: vt is injective; each value is homogeneous of degree (m + 1) h + 1; vt(w b)(x) = vt(b)(w^(-1) x) for w in W; and the Dunkl operators for the vectors a_r with the parameter ((m + 1) h + 1)/h kill every value. Suppose that the ideal generated by the values of vt has finite codimension. Let c be a Coxeter element of W in the sense of example_coxeter and w = exp(2 pi i / ((m + 1) h)). Then there is a map Phi that is a bijection from the set of the x with T(x) = x, where T has the coordinates vt(e_1), .., vt(e_n), onto the set of the pairs (C; v_0, .., v_(m+1)) with C = u W_X for some u in W, X the fixed space of v_0 and W_X its pointwise stabilizer, v_0 .. v_(m+1) = c, and the sum of the reflection lengths equal to n. For g in W and a fixed point x, the point g x is a fixed point and Phi(g x) is Phi(x) with the coset multiplied by g from the left. For a fixed point x, the point w x is a fixed point and Phi(w x) = (C b^(-1); b v_0 b^(-1), b, v_1, .., v_m), where Phi(x) = (C; v_0, .., v_(m+1)) and b = c v_(m+1) c^(-1); the factor of the coset is written v_0 .. v_m c^(-1), which is b^(-1) because the product of the v_i is c. The existence of vt is a hypothesis, not a conclusion.
  It has the type of the theorem corollary_cherednik_coxeter of the file `Separate.lean`.

Differences between the Lean statements and the printed statement:
- `W` is given in orthonormal coordinates of its real form (`RealW`).
- `IsVt` and `hfin` are the properties of `ϑ` that the paper lists before Lemma 9.6.
- The printed example, a Coxeter element `c` with `ω = e^(2πi/(kh))`, is `example_coxeter`, and `corollary_cherednik_coxeter` is the corollary for it. The two theorems are in `Separate.lean`.
- The text says also that the set V^T with its two actions does not depend on ϑ up to isomorphism; this follows from the bijection and is not a clause of the Lean statement.
- The clause for a Coxeter element is `example_coxeter_short` and `corollary_cherednik_coxeter_short`. The theorems with their proofs from the library are in `Separate.lean`. That file cannot be imported together with `Statements.lean`, because two modules of the library use the same name for two auxiliary definitions. So this file repeats the definition `IsCoxEl` word for word, and the types of these two theorems were compared with the types in `Separate.lean` as terms: they are equal.
No published theorem is a hypothesis, except the existence of ϑ, which is a hypothesis of the printed text too. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ShortProofs.S9_5

open MvPolynomial Module Matrix
open ComplexParking ComplexParking.Printed
open NCL.CRG NCL.CRG.Rp ComplexParking.WellGen

section
variable {n : ℕ}

/-- `c` is a Coxeter element of the real group `W`: the product, in some order, of the simple reflections `s_i` of a simple system
`a_1, .., a_n`. This is word for word the definition `ComplexParking.Printed.IsCoxEl` of the module
`Library.ParkingSpace.CherednikCoxeter`. -/
def IsCoxEl (W : Subgroup (GL (Fin n) ℂ)) (c : W) : Prop :=
  ∃ (a : Fin n → Fin n → ℝ) (s : Fin n → W), LinearIndependent ℝ a ∧ (∀ i, a i ⬝ᵥ a i = 1) ∧
    (∀ i x, mat (s i) *ᵥ x = x - (2 * (NCL.cr (a i) ⬝ᵥ x)) • NCL.cr (a i)) ∧
    (∀ i j, i ≠ j → a i ⬝ᵥ a j = -Real.cos (Real.pi / orderOf (s i * s j))) ∧
    Subgroup.closure (Set.range s) = ⊤ ∧ c = (List.ofFn s).prod

end

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ}
variable {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ}
variable {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}

set_option maxHeartbeats 1000000

section Count

private lemma rank_and_fixed (w : W) :
    (1 - mat w).rank + finrank ℂ (FixW w) = n := by
  have he : LinearMap.ker (1 - mat w).mulVecLin = FixW w := by
    ext x
    rw [mem_FixW, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec,
      sub_eq_zero, eq_comm]
  have hr := LinearMap.finrank_range_add_finrank_ker (1 - mat w).mulVecLin
  rw [he, finrank_fintype_fun_eq_card, Fintype.card_fin] at hr
  exact hr

private lemma full_fixed (w : W) : finrank ℂ (FixW w) = n ↔ w = 1 := by
  have hr := rank_and_fixed w
  constructor
  · intro hw
    have hz : (1 - mat w).rank = 0 := by omega
    have hb : LinearMap.range (1 - mat w).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp hz
    have ha : mat w = 1 := by
      refine Matrix.mulVec_injective (funext fun x => ?_)
      have hx : (1 - mat w) *ᵥ x = 0 := (Submodule.mem_bot ℂ).mp (hb ▸ ⟨_, rfl⟩)
      rw [sub_mulVec, sub_eq_zero] at hx
      exact hx.symm
    exact Subtype.ext (Units.ext ha)
  · rintro rfl
    rw [mat_one, sub_self, Matrix.rank_zero, zero_add] at hr
    exact hr

variable [Fintype W]

-- Evaluate the fixed-space polynomial using the reduced system Θ of §4.
private lemma orbit_value (S : Setting W f d θ ds last h) {k : ℕ} (hk : 1 ≤ k) :
    (∑ w : W, (((k * h + 1 : ℕ) : ℚ) ^ finrank ℂ (FixW w))) =
      (∏ i, ((k * h + d i : ℚ) / d i)) * Fintype.card W := by
  obtain ⟨M, hM, -⟩ := pencil_exists S
  obtain ⟨X', hX, -⟩ := Xk_ex S hM k
  obtain ⟨G, hG, -⟩ := GX_poly S hM X'
  obtain ⟨T, hT, hs, -, hr⟩ := proposition_map S hM hk
  have ho := theorem_orbit_three S hM hk hX hG
  have hp : 0 < k * h := Nat.mul_pos hk S.h_pos
  have he := (orbits_iff S.inv (by omega) hs).mp hr
  have him : Pm f '' FixT T = {s | Pm G s = 0} := by
    rw [zeros_img S hM (X := X') (fun x => (hT x).trans (ho.2.1 x).symm)]
    ext s
    exact Eq.congr_left (hG s).symm
  rw [him] at he
  rw [← ho.2.2.2.2.2]
  exact_mod_cast he.symm

private lemma reflection_number (S : Setting W f d θ ds last h) :
    (Rs W).card = ∑ i, (d i - 1) := by
  classical
  let e : Fin n → ℚ := fun i => -((d i - 1 : ℕ) : ℚ)
  let P : Polynomial ℚ := ∑ w : W, Polynomial.X ^ finrank ℂ (FixW w)
  let Q : Polynomial ℚ := ∏ i, (Polynomial.X - Polynomial.C (e i))
  let b : ℚ := ∏ i, (d i : ℚ)
  let a : ℚ := Fintype.card W
  have hd := (basicInv_free S.crg S.inv).2.2
  have hb : b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (hd i).ne'
  have poly : Polynomial.C b * P = Polynomial.C a * Q := by
    let t : ℕ → ℚ := fun j => (((j + 1) * h + 1 : ℕ) : ℚ)
    have inj : Function.Injective t := by
      intro i j hij
      unfold t at hij
      have hij' : (i + 1) * h + 1 = (j + 1) * h + 1 := by exact_mod_cast hij
      exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_right S.h_pos (Nat.add_right_cancel hij'))
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.infinite_range_of_injective inj).mono ?_)
    rintro _ ⟨j, rfl⟩
    let k := j + 1
    have hp : P.eval (t j) = (∏ i, ((k * h + d i : ℚ) / d i)) * a := by
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
      exact orbit_value S (k := k) (Nat.succ_pos j)
    have hq : Q.eval (t j) = ∏ i, (k * h + d i : ℚ) := by
      rw [show Q = ∏ i, (Polynomial.X - Polynomial.C (e i)) from rfl, Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      change ((k * h + 1 : ℕ) : ℚ) - -((d i - 1 : ℕ) : ℚ) = _
      rw [Nat.cast_sub (hd i)]
      push_cast
      ring
    change (Polynomial.C b * P).eval (t j) = (Polynomial.C a * Q).eval (t j)
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
      hp, hq, Finset.prod_div_distrib]
    change b * ((_ / b) * a) = _
    rw [← mul_assoc, mul_div_cancel₀ _ hb, mul_comm]
  have hPn : P.coeff n = 1 := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single (1 : W)]
    · simp [(full_fixed (1 : W)).mpr rfl]
    · intro w _ hw
      have hn := mt (full_fixed w).mp hw
      simp [Ne.symm hn]
    · simp
  have hQn : Q.coeff n = 1 := by
    have hm : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
    have hn : Q.natDegree = n := by
      simp only [Q, Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ,
        Fintype.card_fin]
    have hc := hm.coeff_natDegree
    rwa [hn] at hc
  have hba := congrArg (fun R : Polynomial ℚ => R.coeff n) poly
  simp only [Polynomial.coeff_C_mul, hPn, hQn, mul_one] at hba
  have hc := congrArg (fun R : Polynomial ℚ => R.coeff (n - 1)) poly
  simp only [Polynomial.coeff_C_mul, ← hba] at hc
  have hpred := mul_left_cancel₀ hb hc
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) last.isLt
  have hP : P.coeff (n - 1) = ((Rs W).card : ℚ) := by
    calc
      _ = ∑ w ∈ Rs W, (1 : ℚ) := by
        rw [Rs, Finset.sum_filter]
        simp only [P, Polynomial.finsetSum_coeff]
        refine Finset.sum_congr rfl fun w _ => ?_
        have hr := rank_and_fixed w
        rw [Polynomial.coeff_X_pow]
        by_cases hw : IsRefl w
        · rw [ite_eq_left hw]
          have h1 : (1 - mat w).rank = 1 := hw
          simp [show finrank ℂ (FixW w) = n - 1 by omega]
        · rw [ite_eq_right hw]
          have h1 : (1 - mat w).rank ≠ 1 := hw
          have hne : finrank ℂ (FixW w) ≠ n - 1 := by omega
          simp [Ne.symm hne]
      _ = _ := by simp
  have hQ : Q.coeff (n - 1) = ((∑ i, (d i - 1) : ℕ) : ℚ) := by
    have : Nonempty (Fin n) := ⟨last⟩
    have hp := Polynomial.prod_X_sub_C_coeff_card_pred Finset.univ e (by simp [hn])
    simpa [Q, e, Finset.sum_neg_distrib] using hp
  rw [hP, hQ] at hpred
  exact_mod_cast hpred

end Count

-- The invariant bilinear form in an eigenbasis has a nonzero permutation
-- term. Each entry of that term pairs two reciprocal eigenvalues.
private lemma exponent_total (S : Setting W f d θ ds last h) (hW : RealW W) :
    2 * ∑ i, (d i - 1) = n * h := by
  classical
  obtain ⟨c, hc⟩ := Galois.reg_exists S.fin S.isDual
  have hz := Galois.ze_prim S.h_pos
  obtain ⟨J, hJ⟩ := Galois.diag_form S.fin.finite S.inv S.fields
    (hz.ne_zero S.h_pos.ne') hc
  obtain ⟨v, hv, -⟩ := hc
  have hd := degree_ge_two S.fin S.inv S.fields hv
  let e := fun i => d i - 1
  let L := diagonal (fun i => Galois.ze h ^ e i)
  let B := J.val * J.valᵀ
  have hj : L * J.val = J.val * mat c := by
    rw [hJ, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
  have hB : L * B * L = B := by
    have ht : Lᵀ = L := by unfold L; rw [diagonal_transpose]
    calc
      L * B * L = (L * J.val) * (L * J.val)ᵀ := by
        simp only [B, transpose_mul, ht, mul_assoc]
      _ = B := by
        rw [hj, transpose_mul, mul_assoc, ← mul_assoc (mat c), orth' hW, one_mul]
  have hu : IsUnit J.val.det := (Matrix.isUnit_iff_isUnit_det _).mp ⟨J, rfl⟩
  have hb : B.det ≠ 0 := by
    rw [show B = J.val * J.valᵀ from rfl, det_mul, det_transpose]
    exact mul_ne_zero hu.ne_zero hu.ne_zero
  rw [det_apply'] at hb
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  have pair : ∀ i, e (σ i) + e i = h := by
    intro i
    have hn : B (σ i) i ≠ 0 :=
      Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hσ) i (Finset.mem_univ i)
    have hp := congrFun (congrFun hB (σ i)) i
    simp only [L, mul_diagonal, diagonal_mul] at hp
    have he : Galois.ze h ^ (e (σ i) + e i) = 1 := by
      apply mul_right_cancel₀ hn
      rw [pow_add, one_mul, mul_right_comm]
      exact hp
    have bounds : ∀ j, 0 < e j ∧ e j < h := by
      intro j
      have := hd j
      have := S.dual j
      unfold e
      omega
    obtain ⟨l, hl⟩ := (hz.pow_eq_one_iff_dvd _).mp he
    have hi := bounds i
    have hj' := bounds (σ i)
    by_cases hl' : l = 0
    · rw [hl', mul_zero] at hl
      omega
    by_cases hl'' : l = 1
    · rwa [hl'', mul_one] at hl
    have hle := Nat.mul_le_mul_left h (show 2 ≤ l by omega)
    omega
  calc
    2 * ∑ i, (d i - 1) = (∑ i, e (σ i)) + ∑ i, e i := by
      rw [Equiv.sum_comp σ e, two_mul]
    _ = ∑ _i : Fin n, h := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => pair i
    _ = n * h := by simp

section Operators

variable [Fintype W] {α : W → Fin n → ℂ}

private lemma reflection_sum (S : Setting W f d θ ds last h) (hW : RealW W)
    (hα : IsRoots α) :
    ∑ r ∈ Rs W, (1 - mat r) = (h : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  obtain ⟨a, ha⟩ := sum_scalar S.fin
  have hcount : (Rs W).card * 2 = h * n := by
    rw [reflection_number S, mul_comm, exponent_total S hW, mul_comm]
  have htr : (∑ r ∈ Rs W, (1 - mat r)).trace = (h : ℂ) * n := by
    rw [Matrix.trace_sum]
    calc
      _ = ∑ _r ∈ Rs W, (2 : ℂ) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hR := mem_Rs.mp hr
        rw [refl_mat hW hα hR]
        exact (hα r hR).1
      _ = (h : ℂ) * n := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact_mod_cast hcount
  rw [ha, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at htr
  have hn : (n : ℂ) ≠ 0 := by
    have := last.isLt
    exact_mod_cast (show n ≠ 0 by omega)
  rw [ha, mul_right_cancel₀ hn htr]

-- Differentiate the normal component before multiplying by the column α.
-- No symmetry assumption on the derivative is needed.
private lemma mirror_derivative {T : Fin n → MvPolynomial (Fin n) ℂ}
    {a x : Fin n → ℂ} {q : MvPolynomial (Fin n) ℂ}
    (hq : ∑ s, C (a s) * T s = lf1 a * q) (hx : a ⬝ᵥ x = 0) :
    vecMulVec a a * dT T x = eval x q • vecMulVec a a := by
  have hd : a ᵥ* dT T x = eval x q • a := by
    funext j
    have hlin : eval x (pderiv j (lf1 a)) = a j := by
      rw [lf1, map_sum, map_sum, Finset.sum_eq_single j]
      · simp [Derivation.leibniz]
      · intro i _ hi
        rw [Derivation.leibniz, pderiv_X_of_ne hi]
        simp
      · simp
    have he := congrArg (fun F => eval x (pderiv j F)) hq
    simp only [map_sum, Derivation.leibniz, map_add, smul_eq_mul, map_mul, eval_C,
      lf1_eval, hx, zero_mul, pderiv_C, mul_zero, add_zero, zero_add, hlin] at he
    exact he
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  simp only [vecMulVec_apply, mul_assoc, ← Finset.mul_sum]
  change a i * (a ᵥ* dT T x) j = _
  rw [hd, Pi.smul_apply, smul_eq_mul]
  ring

open Classical in
private lemma fixed_operator {T : Fin n → MvPolynomial (Fin n) ℂ}
    {q : W → MvPolynomial (Fin n) ℂ} {x : Fin n → ℂ}
    (hW : RealW W) (hα : IsRoots α)
    (hq : ∀ r, IsRefl r → ∑ s, C (α r s) * T s = lf1 (α r) * q r)
    (hx : Pm T x = x) :
    ∑ r ∈ Rs W, eval x (q r) • (1 - mat r) =
      (∑ r ∈ Rs W, (1 - mat r)) +
        (∑ r ∈ (Rs W).filter (fun r => α r ⬝ᵥ x = 0), (1 - mat r)) * (dT T x - 1) := by
  classical
  rw [Finset.sum_mul, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' := mem_Rs.mp hr
  by_cases hm : α r ⬝ᵥ x = 0
  · rw [ite_eq_left hm, mul_sub, mul_one, refl_mat hW hα hr',
      mirror_derivative (hq r hr') hm]
    abel
  · have hv : α r ⬝ᵥ Pm T x = (α r ⬝ᵥ x) * eval x (q r) := by
      rw [← lf1_eval (α r) x, ← map_mul, ← hq r hr', map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, eval_C]; rfl
    rw [hx] at hv
    have hone : eval x (q r) = 1 := mul_left_cancel₀ hm (hv.symm.trans (mul_one _).symm)
    rw [ite_eq_right hm, add_zero, hone, one_smul]

end Operators

private lemma left_factor {D A : Matrix (Fin n) (Fin n) ℂ} {b p : ℂ}
    (he : b • D = p • (b • (1 : Matrix (Fin n) (Fin n) ℂ) + A * (D - 1))) :
    (b • (1 : Matrix (Fin n) (Fin n) ℂ) - p • A) * (D - 1) =
      (b * (p - 1)) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rw [sub_mul, Matrix.smul_mul, one_mul, Matrix.smul_mul, smul_sub, he,
    smul_add, smul_smul, mul_sub b p 1, mul_one, sub_smul, mul_comm p b]
  abel

section Cherednik

variable [Fintype W] {α : W → Fin n → ℂ}
variable {vt : (Fin n → ℂ) →ₗ[ℂ] MvPolynomial (Fin n) ℂ}

theorem corollary_cherednik_short (S : Setting W f d θ ds last h) (hW : RealW W) (hα : IsRoots α) (m : ℕ)
    (H : IsVt α ((((m + 1 : ℕ) : ℂ) * h + 1) / h) ((m + 1) * h + 1) vt) (hfin : FiniteDimensional ℂ (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range vt))) :
    IsSys W ((m + 1) * h + 1) (Tv vt) ∧ IsRed (Tv vt) ∧
      ∀ ω : ℂ, IsPrimitiveRoot ω ((m + 1) * h) → ∀ c : W, HasReg W (ω ^ (m + 1))⁻¹ c →
        ∃ Φ : (Fin n → ℂ) → Set W × (Fin (m + 2) → W), Set.BijOn Φ (FixT (Tv vt)) (LPark c (m + 1)) ∧
          (∀ w : W, ∀ x ∈ FixT (Tv vt), mat w *ᵥ x ∈ FixT (Tv vt) ∧ Φ (mat w *ᵥ x) = Ract w (Φ x)) ∧
          (∀ x ∈ FixT (Tv vt), ω • x ∈ FixT (Tv vt) ∧ Φ (ω • x) = Rgen c (Φ x)) := by
  classical
  have heq := Tv_equiv hW H
  have hsys : IsSys W ((m + 1) * h + 1) (Tv vt) :=
    ⟨heq, fun i => H.hom _, Tv_zero H.hom hfin⟩
  let p : ℂ := ((m + 1 : ℕ) : ℂ) * h + 1
  have hh : (h : ℂ) ≠ 0 := by exact_mod_cast S.h_pos.ne'
  have hp : p - 1 ≠ 0 := by
    have hk : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    unfold p
    rw [add_sub_cancel_right]
    exact mul_ne_zero hk hh
  obtain ⟨q, hq⟩ := quot_ex hW hα heq
  have hd : ∀ s, DunklZero α (p / h) (Tv vt s) := fun s => H.dunkl (Pi.single s 1)
  have hred : IsRed (Tv vt) := by
    intro x hx u hu
    let D := dT (Tv vt) x
    let A := ∑ r ∈ (Rs W).filter (fun r => α r ⬝ᵥ x = 0), (1 - mat r)
    have he : (h : ℂ) • D =
        p • ((h : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + A * (D - 1)) := by
      have hkz := dT_eq hW hα heq hd hq x
      rw [fixed_operator hW hα hq (x := x) hx, reflection_sum S hW hα] at hkz
      calc
        (h : ℂ) • D = (h : ℂ) • ((p / h) •
            ((h : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + A * (D - 1))) :=
          congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => (h : ℂ) • M) hkz
        _ = _ := by rw [smul_smul, mul_div_cancel₀ _ hh]
    have hker : (D - 1) *ᵥ u = 0 := by
      rw [sub_mulVec, one_mulVec, show D *ᵥ u = u from hu, sub_self]
    have hz := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M *ᵥ u) (left_factor he)
    simp only [← mulVec_mulVec, hker, mulVec_zero, smul_mulVec, one_mulVec] at hz
    exact (smul_eq_zero.mp hz.symm).resolve_left (mul_ne_zero hh hp)
  refine ⟨hsys, hred, fun ω hω c hc => ?_⟩
  obtain ⟨-, -, Φ, hΦ, hw, hg⟩ :=
    (theorem_main S.crg S.isDual m hω hc).2.2.1 (Tv vt) hsys hred
  refine ⟨Φ, hΦ, hw, fun x hx => ⟨(hg x hx).1, ?_⟩⟩
  exact (hg x hx).2.trans (rotG_eq c (hΦ.mapsTo hx).2.1)

end Cherednik

namespace RealForm

open scoped InnerProductSpace

/-- the real matrix of `w` -/
def realMatrix (w : W) : Matrix (Fin n) (Fin n) ℝ := (mat w).map Complex.re

theorem realMatrix_map (hW : RealW W) (w : W) : (realMatrix w).map (algebraMap ℝ ℂ) = mat w := by
  ext i j; exact Complex.ext rfl (by simpa using (hW.real w i j).symm)

theorem realMatrix_ext {A B : Matrix (Fin n) (Fin n) ℝ} (h : A.map (algebraMap ℝ ℂ) = B.map (algebraMap ℝ ℂ)) : A = B := by
  ext i j
  have := congrFun (congrFun h i) j
  simpa using this

theorem realMatrix_mul (hW : RealW W) (w u : W) : realMatrix (w * u) = realMatrix w * realMatrix u :=
  realMatrix_ext (by rw [Matrix.map_mul, realMatrix_map hW, realMatrix_map hW, realMatrix_map hW, mat_mul])

theorem realMatrix_one (hW : RealW W) : realMatrix (1 : W) = 1 := realMatrix_ext (by rw [realMatrix_map hW, mat_one]; simp)

theorem realMatrix_orth (hW : RealW W) (w : W) : (realMatrix w)ᵀ * realMatrix w = 1 :=
  realMatrix_ext (by rw [Matrix.map_mul, transpose_map, realMatrix_map hW, hW.orth]; simp)

/-- `w` as an isometry of `ℝ^n` -/
noncomputable def isoW (hW : RealW W) (w : W) : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun := fun x => WithLp.toLp 2 (realMatrix w *ᵥ x.ofLp)
  invFun := fun x => WithLp.toLp 2 (realMatrix w⁻¹ *ᵥ x.ofLp)
  map_add' := fun x y => by rw [WithLp.ofLp_add, mulVec_add]; rfl
  map_smul' := fun r x => by rw [WithLp.ofLp_smul, mulVec_smul]; rfl
  left_inv := fun x => by
    apply WithLp.ofLp_injective 2
    change realMatrix w⁻¹ *ᵥ (realMatrix w *ᵥ x.ofLp) = x.ofLp
    rw [mulVec_mulVec, ← realMatrix_mul hW, inv_mul_cancel, realMatrix_one hW, one_mulVec]
  right_inv := fun x => by
    apply WithLp.ofLp_injective 2
    change realMatrix w *ᵥ (realMatrix w⁻¹ *ᵥ x.ofLp) = x.ofLp
    rw [mulVec_mulVec, ← realMatrix_mul hW, mul_inv_cancel, realMatrix_one hW, one_mulVec]
  norm_map' := fun x => by
    have h : ⟪(WithLp.toLp 2 (realMatrix w *ᵥ x.ofLp) : EuclideanSpace ℝ (Fin n)), WithLp.toLp 2 (realMatrix w *ᵥ x.ofLp)⟫_ℝ = ⟪x, x⟫_ℝ := by
      rw [NCL.inner_dot, NCL.inner_dot]
      change (realMatrix w *ᵥ x.ofLp) ⬝ᵥ (realMatrix w *ᵥ x.ofLp) = _
      rw [dotProduct_mulVec, vecMul_mulVec, realMatrix_orth hW, vecMul_one]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem isoW_apply (hW : RealW W) (w : W) (x : EuclideanSpace ℝ (Fin n)) : isoW hW w x = WithLp.toLp 2 (realMatrix w *ᵥ x.ofLp) := rfl

theorem isoW_mat (hW : RealW W) (w : W) : NCL.mat (isoW hW w) = realMatrix w := NCL.mext fun x => by rw [NCL.mat_ofLp, isoW_apply]

theorem isoW_cmat (hW : RealW W) (w : W) : NCL.cmat (isoW hW w) = mat w := by rw [NCL.cmat, isoW_mat, realMatrix_map hW]

/-- the homomorphism to the isometries -/
noncomputable def isoH (hW : RealW W) : W →* (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) where
  toFun := isoW hW
  map_one' := LinearIsometryEquiv.ext fun x => by rw [isoW_apply, realMatrix_one hW, one_mulVec]; rfl
  map_mul' := fun u w => LinearIsometryEquiv.ext fun x => by
    change isoW hW (u * w) x = isoW hW u (isoW hW w x)
    rw [isoW_apply, isoW_apply, isoW_apply, realMatrix_mul hW, ← mulVec_mulVec]

theorem isoH_inj (hW : RealW W) : Function.Injective (isoH hW) := fun u w h => by
  have h1 : mat u = mat w := by rw [← isoW_cmat hW u, ← isoW_cmat hW w]; exact congrArg NCL.cmat h
  exact Subtype.ext (Units.ext h1)

/-- the real form of `W` -/
noncomputable def eW (hW : RealW W) : W ≃* (isoH hW).range := MonoidHom.ofInjective (isoH_inj hW)

theorem eW_cmat (hW : RealW W) (w : W) : NCL.cmat (eW hW w).1 = mat w := isoW_cmat hW w

theorem refl_iso (hW : RealW W) {a : Fin n → ℝ} (ha : a ⬝ᵥ a = 1) {r : W} (hr : ∀ x, mat r *ᵥ x = x - (2 * (NCL.cr a ⬝ᵥ x)) • NCL.cr a) :
    NCCount.IsReflIn (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin n)) (eW hW r).1 := by
  refine ⟨fun h => ?_, fun x => ?_⟩
  · have : a = 0 := congrArg WithLp.ofLp h
    rw [this, dotProduct_zero] at ha; exact zero_ne_one ha
  · apply WithLp.ofLp_injective 2
    rw [NCL.inner_dot, NCL.inner_dot]
    change realMatrix r *ᵥ x.ofLp = x.ofLp - (2 * (a ⬝ᵥ x.ofLp) / (a ⬝ᵥ a)) • a
    rw [ha, div_one]
    have h1 := hr (NCL.cr x.ofLp)
    rw [← isoW_cmat hW, NCL.cmat_cr, isoW_mat, NCL.cr_dot] at h1
    funext i
    have h2 := congrFun h1 i
    simp only [NCL.cr, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h2 ⊢
    exact_mod_cast h2

/-- the real form is a finite irreducible reflection group -/
theorem real_refl (hW : RealW W) {c : W} (hc : IsCoxEl W c) : NCCount.IsFinIrrRefl (isoH hW).range where
  fin := by
    have := hW.crg.finite
    exact Finite.of_equiv W (eW hW).toEquiv
  gen := by
    obtain ⟨a, s, -, h1, h2, -, h4, -⟩ := hc
    refine le_antisymm ((Subgroup.closure_le _).mpr fun g hg => hg.1) ?_
    have h5 : (isoH hW).range = Subgroup.closure (isoH hW '' Set.range s) := by
      rw [← MonoidHom.map_closure, h4, MonoidHom.range_eq_map]
    conv_lhs => rw [h5]
    refine Subgroup.closure_mono ?_
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨⟨s i, rfl⟩, _, refl_iso hW (h1 i) (h2 i)⟩
  nontriv := by
    have := nontriv_vec hW.crg.toIsFinIrr
    obtain ⟨x, hx⟩ := exists_ne (0 : Fin n → ℂ)
    obtain ⟨i, -⟩ := Function.ne_iff.mp hx
    exact ⟨⟨WithLp.toLp 2 (Pi.single i 1), 0, fun h => by simpa using congrFun (congrArg WithLp.ofLp h) i⟩⟩
  irr := fun E hE => by
    let U : Submodule ℂ (Fin n → ℂ) :=
      { carrier := {z | WithLp.toLp 2 (fun i => (z i).re) ∈ E ∧ WithLp.toLp 2 (fun i => (z i).im) ∈ E}
        add_mem' := fun {a b} ha hb => ⟨by simpa using! E.add_mem ha.1 hb.1, by simpa using! E.add_mem ha.2 hb.2⟩
        zero_mem' := ⟨by exact E.zero_mem, by exact E.zero_mem⟩
        smul_mem' := fun t z hz => ⟨by simpa using! E.sub_mem (E.smul_mem t.re hz.1) (E.smul_mem t.im hz.2),
          by simpa using! E.add_mem (E.smul_mem t.re hz.2) (E.smul_mem t.im hz.1)⟩ }
    have key : ∀ (w : W) (z : Fin n → ℂ), (fun i => ((mat w *ᵥ z) i).re) = realMatrix w *ᵥ (fun i => (z i).re) ∧ (fun i => ((mat w *ᵥ z) i).im) = realMatrix w *ᵥ (fun i => (z i).im) := fun w z => by
      constructor <;> funext i <;> simp only [mulVec, dotProduct, Complex.re_sum, Complex.im_sum] <;> refine Finset.sum_congr rfl fun j _ => ?_
      · rw [Complex.mul_re, hW.real w i j, zero_mul, sub_zero]; rfl
      · rw [Complex.mul_im, hW.real w i j, zero_mul, add_zero]; rfl
    rcases hW.crg.irr U fun w z hz => ⟨by rw [(key w z).1]; exact hE _ ⟨w, rfl⟩ _ hz.1, by rw [(key w z).2]; exact hE _ ⟨w, rfl⟩ _ hz.2⟩ with h | h
    · left
      refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
      have h1 : NCL.cr x.ofLp ∈ U := ⟨hx, by exact E.zero_mem⟩
      rw [h, Submodule.mem_bot] at h1
      apply WithLp.ofLp_injective 2
      funext i
      have h2 := congrFun h1 i
      simpa [NCL.cr] using h2
    · right
      refine eq_top_iff.mpr fun x _ => ?_
      have h1 : NCL.cr x.ofLp ∈ U := by rw [h]; trivial
      exact h1.1

/-- the image of a Coxeter element is a Coxeter element in the sense of the file Library.Noncrossing.ReflectionLength -/
theorem real_cox (hW : RealW W) {c : W} (hc : IsCoxEl W c) : NCCount.IsCoxeterElt (isoH hW).range (eW hW c) := by
  obtain ⟨a, s, h0, h1, h2, h3, h4, h5⟩ := hc
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hli : LinearIndependent ℝ fun i => (WithLp.toLp 2 (a i) : EuclideanSpace ℝ (Fin n)) :=
    h0.map' (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap (LinearEquiv.ker _)
  let b : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := basisOfLinearIndependentOfCardEqFinrank' _ hli (by rw [hn, Fintype.card_fin])
  have hb : ∀ i, b i = WithLp.toLp 2 (a i) := fun i => by simp [b]
  have hin : ∀ i j, ⟪b i, b j⟫_ℝ = a i ⬝ᵥ a j := fun i j => by rw [NCL.inner_dot, hb, hb]
  refine ⟨b.reindex (finCongr hn.symm), fun i => eW hW (s (Fin.cast hn i)), fun i => ?_, fun i => ?_, fun i j hij => ?_, ?_, ?_⟩
  · rw [Basis.reindex_apply]
    have h := hin (Fin.cast hn i) (Fin.cast hn i)
    rw [h1, real_inner_self_eq_norm_sq] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
  · rw [Basis.reindex_apply]
    change NCCount.IsReflIn (b (Fin.cast hn i)) _
    rw [hb]; exact refl_iso hW (h1 _) (h2 _)
  · rw [Basis.reindex_apply, Basis.reindex_apply]
    change ⟪b (Fin.cast hn i), b (Fin.cast hn j)⟫_ℝ = _
    rw [hin, h3 _ _ (fun h => hij (Fin.cast_injective hn h)), ← map_mul, MulEquiv.orderOf_eq]
  · have h6 : Set.range (fun i => eW hW (s (Fin.cast hn i))) = (eW hW).toMonoidHom '' Set.range s := by
      ext x; constructor
      · rintro ⟨i, rfl⟩; exact ⟨_, ⟨_, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨Fin.cast hn.symm i, rfl⟩
    rw [h6, ← MonoidHom.map_closure, h4, ← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.mpr (eW hW).surjective
  · rw [h5, map_list_prod, List.map_ofFn]
    congr 1
    refine List.ext_getElem (by simp [hn]) fun i h h' => ?_
    simp

end RealForm

open RealForm

-- Transfer the given invariants themselves, so that their degrees still
-- have the specified last index after passage to the real form.
private lemma real_invariants (S : Setting W f d θ ds last h) (hW : RealW W) :
    NCL.BasicInv (isoH hW).range f d := by
  have hf := basicInv_free S.crg S.inv
  refine ⟨S.inv.hom, hf.2.2, ?_, hf.1, ?_⟩
  · intro g hg x i
    obtain ⟨w, hw⟩ := (eW hW).surjective ⟨g, hg⟩
    have he : NCL.cmat g = mat w := by
      rw [← eW_cmat hW w, hw]
    rw [he]
    exact S.inv.inv i w x
  · intro F hF
    refine S.inv.gen F fun w x => ?_
    rw [← eW_cmat hW w]
    exact hF _ (eW hW w).property x

theorem example_coxeter_short (S : Setting W f d θ ds last h) (hW : RealW W) {c : W} (hc : IsCoxEl W c) (m : ℕ) {ω : ℂ}
    (hω : ω = Complex.exp (2 * Real.pi * Complex.I / (((m + 1 : ℕ) : ℂ) * h))) :
    IsPrimitiveRoot ω ((m + 1) * h) ∧ HasReg W (ω ^ (m + 1))⁻¹ c := by
  change ω = om (m + 1) h at hω
  rw [hω, Galois.om_pow_eq S.h_pos m]
  refine ⟨Galois.om_prim S.h_pos m, ?_⟩
  have hc' := C86.cox_inv (real_cox hW hc)
  obtain ⟨⟨j, hj, hlt⟩, -, v, hv, hfree, -⟩ :=
    NCL.coxeterThm n _ _ f d (real_refl hW hc) hc' (real_invariants S hW)
  have ho : orderOf ((eW hW c)⁻¹) = h := by
    apply le_antisymm
    · rw [← hj, S.top]
      exact S.mono (S.le_last j)
    · rw [S.top]
      by_cases he : last = j
      · rw [he]
        exact hj.le
      · exact (hlt last he).le
  rw [ho, ← map_inv, eW_cmat] at hv
  apply (hasReg_iff S _ c).mpr
  refine ⟨v, ?_, ?_⟩
  · intro w hw
    have hw' : (eW hW w).val = 1 :=
      hfree _ (eW hW w).property (by rw [eW_cmat]; exact hw)
    exact (eW hW).injective (by rw [map_one]; exact Subtype.ext hw')
  · have hc1 : mat c * mat c⁻¹ = 1 := by rw [← mat_mul, mul_inv_cancel, mat_one]
    have he := congrArg (fun x => mat c *ᵥ x) hv
    simp only [mulVec_mulVec, hc1, one_mulVec, mulVec_smul] at he
    rw [Galois.ze, eq_inv_smul_iff₀ (Complex.exp_ne_zero _)]
    exact he.symm

theorem corollary_cherednik_coxeter_short [Fintype W] {α : W → Fin n → ℂ} {vt : (Fin n → ℂ) →ₗ[ℂ] MvPolynomial (Fin n) ℂ} (S : Setting W f d θ ds last h) (hW : RealW W) (hα : IsRoots α) (m : ℕ)
    (H : IsVt α ((((m + 1 : ℕ) : ℂ) * h + 1) / h) ((m + 1) * h + 1) vt) (hfin : FiniteDimensional ℂ (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range vt)))
    {c : W} (hc : IsCoxEl W c) {ω : ℂ} (hω : ω = Complex.exp (2 * Real.pi * Complex.I / (((m + 1 : ℕ) : ℂ) * h))) :
    ∃ Φ : (Fin n → ℂ) → Set W × (Fin (m + 2) → W), Set.BijOn Φ (FixT (Tv vt)) (LPark c (m + 1)) ∧
      (∀ w : W, ∀ x ∈ FixT (Tv vt), mat w *ᵥ x ∈ FixT (Tv vt) ∧ Φ (mat w *ᵥ x) = Ract w (Φ x)) ∧
      (∀ x ∈ FixT (Tv vt), ω • x ∈ FixT (Tv vt) ∧ Φ (ω • x) = Rgen c (Φ x)) := by
  obtain ⟨hprim, hreg⟩ := example_coxeter_short S hW hc m hω
  exact (corollary_cherednik_short S hW hα m H hfin).2.2 ω hprim c hreg

end ShortProofs.S9_5

/-! The statements are the statements of the paper: each theorem has the same type as the theorem for this statement in `Statements.lean` or `Separate.lean`. -/

example : type_of% @StrongParking.corollary_cherednik := @ShortProofs.S9_5.corollary_cherednik_short
