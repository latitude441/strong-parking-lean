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
# Proposition 13.1

This file proves Proposition 13.1 by the proof that the paper prints. The statement is the one of `Statements.lean`. The file does not use the other proof of
Proposition 13.1 in the library; it uses library theorems for other statements.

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
Put f_1 = z w and f_2 = -(z^m + w^m); the degrees are 2 and m = h. By definition (5.9), Θ(x) = h E(x)(-U(π(x)))^k e_2 (Θ = Θ_k).
The basis of the equivariant fields from the gradients gives M_1 = 1 and
    E = ( -w^{m-1}   z/m )        U = J E = ( f_2            2 f_1/m )
        ( -z^{m-1}   w/m ),                 ( 2m f_1^{m-1}   f_2     ).
Choose numbers r, q with r² = z^m and q² = w^m. The matrix -U has the trace 2(r² + q²) and the determinant
f_2² - 4 f_1^m = (r² + q²)² - 4 r² q² = (r² - q²)². So its eigenvalues, the roots of π(z, w), are t_1 = (r + q)² and t_2 = (r - q)².

Let z w be nonzero. Then t_1 - t_2 = 4 r q is not 0. By linear interpolation of t^k at t_1 and t_2 and the theorem of
Cayley and Hamilton,
    (-U)^k = (t_1^k + t_2^k)/2 · 1 + (t_1^k - t_2^k)/(4 r q) · (f_2 - U).
Here f_2 - U has the entries 0 on the diagonal, since (t_1 + t_2)/2 = r² + q² = -f_2. Apply this to e_2: (f_2 - U) e_2 =
(-2 f_1/m, 0). So the first coordinate of m E (-U)^k e_2 is
    z ((t_1^k + t_2^k)/2 + (q/(2r))(t_1^k - t_2^k)) = (z/(2r)) ((r + q)^{2k+1} + (r - q)^{2k+1}),
because w^{m-1} · z w = z q² gives the factor q²/(2 r q) = q/(2r). In the binomial expansion only the even powers of q remain:
    (z/r) Σ_j C(2k+1, 2j) r^{2k+1-2j} q^{2j} = Σ_{j=0}^{k} C(2k+1, 2j) z^{m(k-j)+1} w^{mj}.
This is Θ_1(z, w). The exchange of z and w is an element of W and Θ commutes with it, so the second coordinate is Θ_1(w, z).
Both sides are polynomials in z and w, and they agree where z w is not 0. So they agree everywhere.

=== THE LEAN PROOF
`pencil_eq`, `one_value`, `frame_value`, `pencil_value` give E and U; `root_pair`, `hamilton`, `interpolate` the power of
-U; `even_terms` and `expand_odd` the binomial expansion; `first_value`, `exchanged` the two coordinates; `generic_value`
and `extend_pair` the passage to all z, w.
- The pencil of the statement is any pencil for the given invariants and fields; `pencil_eq` shows that it is the one above.

=== FIDELITY
The printed statement:
The map $\Theta$ of $I_2(m)$ for the invariants $zw$ and $-(z^m+w^m)$ is $\Theta(z,w) = (\Theta_1(z,w), \Theta_1(w,z))$ with

$$\Theta_1(z,w) = \sum_{j=0}^{k} \binom{2k+1}{2j}\, z^{m(k-j)+1}\,w^{mj} .$$

The Lean statements in words (these are the words of the list in `Statements.lean`, and names of lemmas in them refer to that list):
* proposition_dihedral_short : Let m >= 3, W the dihedral group of order 2m on C^2 in the coordinates (z, w) in which its rotations are diagonal, f = (zw, -(z^m + w^m)) and theta = (-(w^{m-1}, z^{m-1}), (z, w)/m) its basic invariants and fields, last the second index, h = m, and M_0, M_1 any pencil for f and theta. Then for each natural number k and all complex z, w, Theta(z, w) = (-1)^k h E U^k e_2 at (z, w) has the coordinates sum_{j=0}^{k} binom(2k+1, 2j) z^{m(k-j)+1} w^{mj} and sum_{j=0}^{k} binom(2k+1, 2j) w^{m(k-j)+1} z^{mj}. (k = 0 is allowed; W is only used through its invariants and fields.)
  It has the type of the theorem proposition_dihedral of the file `Statements.lean`; the last lines of this file check this.

Differences between the Lean statements and the printed statement:
- No difference in content.
No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ShortProofs.S13_1

open MvPolynomial Module Matrix
open ComplexParking
open Printed
open NCL NCL.CRG NCL.CRG.Rp ComplexParking.WellGen

set_option maxHeartbeats 1600000

private abbrev Poly := MvPolynomial (Fin 2) ℂ
private abbrev Point := Fin 2 → ℂ
private abbrev Mat := Matrix (Fin 2) (Fin 2) Poly

-- A polynomial identity can be tested away from a single hypersurface.
private lemma off_zero {D F G : Poly} {x₀ : Point} (hD : eval x₀ D ≠ 0)
    (h : ∀ x, eval x D ≠ 0 → eval x F = eval x G) : F = G := by
  have hn : D ≠ 0 := by
    intro e
    apply hD
    rw [e, map_zero]
  apply mul_left_cancel₀ hn
  apply NCL.pext
  intro x
  rw [map_mul, map_mul]
  by_cases hx : eval x D = 0
  · rw [hx, zero_mul, zero_mul]
  · rw [h x hx]

variable {m : ℕ} {M0 M1 : Mat}
-- Extract the even terms of an expansion by pairing the two signs.
private lemma even_terms (F : ℕ → ℂ) (n : ℕ) :
    (∑ i ∈ Finset.range (2 * n), F i) +
    (∑ i ∈ Finset.range (2 * n), (-1 : ℂ) ^ i * F i) =
    2 * ∑ j ∈ Finset.range n, F (2 * j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    simp only [Finset.sum_range_succ, pow_succ (-1 : ℂ) (2 * n),
      pow_mul (-1 : ℂ) 2 n, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow]
    linear_combination ih

private noncomputable def series (k : ℕ) (x y : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (k + 1), ((2 * k + 1).choose (2 * j) : ℂ) * x ^ (k - j) * y ^ j

private lemma expand_odd (k : ℕ) (a b : ℂ) :
    (a + b) ^ (2 * k + 1) + (a - b) ^ (2 * k + 1) =
      2 * a * series k (a ^ 2) (b ^ 2) := by
  let F : ℕ → ℂ := fun i =>
    b ^ i * a ^ (2 * k + 1 - i) * ((2 * k + 1).choose i : ℂ)
  have plus : (a + b) ^ (2 * k + 1) = ∑ i ∈ Finset.range (2 * (k + 1)), F i := by
    rw [add_comm a b, add_pow, show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
  have minus : (a - b) ^ (2 * k + 1) =
      ∑ i ∈ Finset.range (2 * (k + 1)), (-1 : ℂ) ^ i * F i := by
    rw [sub_eq_neg_add, add_pow, show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
    exact Finset.sum_congr rfl fun i _ => by unfold F; rw [neg_pow b i]; ring
  rw [plus, minus, even_terms, series, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := Finset.mem_range.mp hj
  unfold F
  rw [show 2 * k + 1 - 2 * j = 2 * (k - j) + 1 by omega,
    pow_succ a (2 * (k - j)), pow_mul a 2, pow_mul b 2]
  ring


/-- The Chevalley matrices of the dihedral group: the pencil is unique, so `M₁ = 1`. -/
private lemma pencil_eq (hm : 3 ≤ m) (hM : IsPencil (fD m) (θD m) 1 M0 M1) :
    M0 = !![0, C (2 * (m : ℂ)⁻¹) * X 0; C (2 * (m : ℂ)) * X 0 ^ (m - 1), 0] ∧ M1 = 1 := by
  obtain ⟨M, -, huniq⟩ := pencil_exists (dih_setting hm)
  have e := (huniq (M0, M1) hM).trans (huniq (_, _) (dih_pencil hm)).symm
  exact Prod.mk.inj e

private lemma one_value (s : Point) : evm (1 : Mat) s = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [evm]

/-- The matrix `E` of the rescaled gradients. -/
private lemma frame_value (hm : 3 ≤ m) (hM : IsPencil (fD m) (θD m) 1 M0 M1) (z w : ℂ) :
    Em (fD m) (θD m) M1 ![z, w] =
      !![-(w ^ (m - 1)), (m : ℂ)⁻¹ * z; -(z ^ (m - 1)), (m : ℂ)⁻¹ * w] := by
  rw [(pencil_eq hm hM).2, Em, one_value, inv_one, mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Fm, θD]

/-- The matrix `U` in the two invariants. -/
private lemma pencil_value (hm : 3 ≤ m) (hM : IsPencil (fD m) (θD m) 1 M0 M1) (s : Point) :
    Um 1 M0 M1 s = !![s 1, 2 * (m : ℂ)⁻¹ * s 0; 2 * (m : ℂ) * s 0 ^ (m - 1), s 1] := by
  rw [(pencil_eq hm hM).1, (pencil_eq hm hM).2, Um, one_value, inv_one, mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [evm]

/-- The characteristic polynomial of `-U`: its zeros are `(r + q)^2` and `(r - q)^2`. -/
private lemma root_pair (hm : 3 ≤ m) (hM : IsPencil (fD m) (θD m) 1 M0 M1) {s : Point} {r q : ℂ}
    (h₀ : s 0 ^ m = (r * q) ^ 2) (h₁ : s 1 = -(r ^ 2 + q ^ 2)) (t : ℂ) :
    (Um 1 M0 M1 s + t • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      (t - (r + q) ^ 2) * (t - (r - q) ^ 2) := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have e : s 0 * s 0 ^ (m - 1) = (r * q) ^ 2 := by
    rw [← h₀, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
  have f : 2 * (m : ℂ)⁻¹ * s 0 * (2 * (m : ℂ) * s 0 ^ (m - 1)) = 4 * (r * q) ^ 2 := by
    rw [← e]
    field_simp
    ring
  rw [pencil_value hm hM, det_fin_two]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq, smul_eq_mul, mul_one, ne_eq,
    zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.one_apply_ne, mul_zero, add_zero]
  rw [f, h₁]
  ring

/-- A two by two matrix is a zero of its characteristic polynomial. -/
private lemma hamilton (A : Matrix (Fin 2) (Fin 2) ℂ) {a b : ℂ}
    (h : ∀ t : ℂ, (A + t • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = (t - a) * (t - b)) :
    (-A) * (-A) = (a + b) • (-A) - (a * b) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h₀ := h 0
  have h₁ := h 1
  rw [det_fin_two] at h₀ h₁
  simp at h₀ h₁
  have tr : A 0 0 + A 1 1 = -(a + b) := by linear_combination h₁ - h₀
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination A 0 0 * tr - h₀
  · linear_combination A 0 1 * tr
  · linear_combination A 1 0 * tr
  · linear_combination A 1 1 * tr - h₀

/-- Linear interpolation of `t ^ k` at the two eigenvalues. -/
private lemma interpolate (B : Matrix (Fin 2) (Fin 2) ℂ) {a b : ℂ}
    (h : B * B = (a + b) • B - (a * b) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (k : ℕ) :
    (a - b) • B ^ k = (a ^ k - b ^ k) • B - (a ^ k * b - b ^ k * a) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  induction k with
  | zero => simp [sub_smul, neg_sub]
  | succ k ih =>
    rw [pow_succ, ← Matrix.smul_mul, ih, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, h, Matrix.one_mul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring

/-- The first coordinate of the system in terms of square roots of `z ^ m` and `w ^ m`. -/
private lemma first_value (hm : 3 ≤ m) (hM : IsPencil (fD m) (θD m) 1 M0 M1) (k : ℕ)
    {z w r q : ℂ} (hr : r ^ 2 = z ^ m) (hq : q ^ 2 = w ^ m) (hq0 : q ≠ 0) :
    2 * r * Theta (fD m) (θD m) 1 m M0 M1 k ![z, w] 0 =
      z * ((r + q) ^ (2 * k + 1) + (r - q) ^ (2 * k + 1)) := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  set s := Pm (fD m) ![z, w] with hs
  have s0 : s 0 = z * w := by simp [hs, Pm, fD]
  have s1 : s 1 = -(r ^ 2 + q ^ 2) := by simp [hs, Pm, fD, hr, hq]
  have h₀ : s 0 ^ m = (r * q) ^ 2 := by rw [s0, mul_pow, mul_pow, hr, hq]
  set B := -Um 1 M0 M1 s with hB
  have key := interpolate B (hamilton _ (root_pair hm hM h₀ s1)) k
  have gap : (r + q) ^ 2 - (r - q) ^ 2 = 4 * r * q := by ring
  rw [gap] at key
  have cw : w * w ^ (m - 1) = q ^ 2 := by
    rw [hq, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
  -- the second column of the interpolated matrix
  have col (i : Fin 2) : 4 * r * q * (B ^ k) i 1 =
      (((r + q) ^ 2) ^ k - ((r - q) ^ 2) ^ k) * B i 1 -
        (((r + q) ^ 2) ^ k * (r - q) ^ 2 - ((r - q) ^ 2) ^ k * (r + q) ^ 2) *
          (1 : Matrix (Fin 2) (Fin 2) ℂ) i 1 := by
    have e := congrFun (congrFun key i) 1
    simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using e
  have b0 : B 0 1 = -(2 * (m : ℂ)⁻¹ * (z * w)) := by
    rw [hB, pencil_value hm hM, ← s0]
    simp
  have b1 : B 1 1 = r ^ 2 + q ^ 2 := by
    rw [hB, pencil_value hm hM, Matrix.neg_apply]
    simp [s1]
  have c0 := col 0
  have c1 := col 1
  rw [b0, Matrix.one_apply_ne (by decide)] at c0
  rw [b1, Matrix.one_apply_eq] at c1
  have th : Theta (fD m) (θD m) 1 m M0 M1 k ![z, w] 0 =
      (m : ℂ) * (-(w ^ (m - 1)) * (B ^ k) 0 1 + (m : ℂ)⁻¹ * z * (B ^ k) 1 1) := by
    have pw : ((-1 : ℂ) ^ k) • Um 1 M0 M1 s ^ k = B ^ k := by
      rw [hB, neg_pow' (Um 1 M0 M1 s) k, ← neg_one_smul ℂ (1 : Matrix (Fin 2) (Fin 2) ℂ), smul_pow, one_pow,
        Matrix.mul_smul, mul_one]
    rw [Theta, ← hs, mul_comm ((-1 : ℂ) ^ k), mul_smul, ← smul_mulVec, ← Matrix.mul_smul, pw,
      frame_value hm hM, en, mulVec_single_one]
    simp [vecMul, dotProduct, Fin.sum_univ_two]
  rw [th]
  have nz : (2 * q : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hq0
  apply mul_left_cancel₀ nz
  have e : 2 * q * (2 * r * ((m : ℂ) * (-(w ^ (m - 1)) * (B ^ k) 0 1 + (m : ℂ)⁻¹ * z * (B ^ k) 1 1))) =
      (m : ℂ) * (-(w ^ (m - 1))) * (4 * r * q * (B ^ k) 0 1) +
        (m : ℂ) * (m : ℂ)⁻¹ * z * (4 * r * q * (B ^ k) 1 1) := by ring
  rw [e, c0, c1, mul_inv_cancel₀ hm0, pow_succ (r + q) (2 * k), pow_succ (r - q) (2 * k), pow_mul, pow_mul]
  have g : (m : ℂ) * (-(w ^ (m - 1))) * ((((r + q) ^ 2) ^ k - ((r - q) ^ 2) ^ k) * -(2 * (m : ℂ)⁻¹ * (z * w)) -
      (((r + q) ^ 2) ^ k * (r - q) ^ 2 - ((r - q) ^ 2) ^ k * (r + q) ^ 2) * 0) =
      ((m : ℂ) * (m : ℂ)⁻¹) * (2 * z * (w * w ^ (m - 1)) * (((r + q) ^ 2) ^ k - ((r - q) ^ 2) ^ k)) := by ring
  rw [g, mul_inv_cancel₀ hm0, cw]
  ring

/-- Equivariance under the reflection that exchanges the coordinates. -/
private lemma exchanged (hm : 3 ≤ m) (hM : IsPencil (fD m) (θD m) 1 M0 M1) (k : ℕ) (z w : ℂ) :
    Theta (fD m) (θD m) 1 m M0 M1 k ![w, z] 0 = Theta (fD m) (θD m) 1 m M0 M1 k ![z, w] 1 := by
  obtain ⟨g, hg⟩ := ref_ex (m := m) (a := 1) (b := 1) (by norm_num) (by simp)
  have sw : mat g *ᵥ ![z, w] = ![w, z] := by
    rw [hg, mv2]
    simp
  have inv : Pm (fD m) ![w, z] = Pm (fD m) ![z, w] := by
    funext i
    fin_cases i <;> simp [Pm, fD] <;> ring
  have eq := (lemma_linear (dih_setting hm) hM).2.2.2.2.2.1 g ![z, w]
  rw [sw] at eq
  have e : Theta (fD m) (θD m) 1 m M0 M1 k ![w, z] =
      mat g *ᵥ Theta (fD m) (θD m) 1 m M0 M1 k ![z, w] := by
    rw [Theta, Theta, eq, inv, mulVec_smul, mulVec_mulVec, Matrix.mul_assoc]
  rw [e, hg, v2 (Theta (fD m) (θD m) 1 m M0 M1 k ![z, w]), mv2]
  simp

private lemma off_axes (hm : 3 ≤ m) (hM : IsPencil (fD m) (θD m) 1 M0 M1) (k : ℕ) {z w : ℂ}
    (hz : z ≠ 0) (hw : w ≠ 0) :
    Theta (fD m) (θD m) 1 m M0 M1 k ![z, w] 0 = z * series k (z ^ m) (w ^ m) := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (z ^ m) (n := 2) (by norm_num)
  obtain ⟨q, hq⟩ := IsAlgClosed.exists_pow_nat_eq (w ^ m) (n := 2) (by norm_num)
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact pow_ne_zero m hz (by simpa using hr.symm)
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact pow_ne_zero m hw (by simpa using hq.symm)
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hr0)
  rw [first_value hm hM k hr hq hq0, expand_odd, hr, hq]
  ring

private lemma generic_value (hm : 3 ≤ m) (hM : IsPencil (fD m) (θD m) 1 M0 M1)
    (k : ℕ) {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    Theta (fD m) (θD m) 1 m M0 M1 k ![z, w] =
      ![z * series k (z ^ m) (w ^ m), w * series k (w ^ m) (z ^ m)] := by
  funext i
  fin_cases i
  · exact off_axes hm hM k hz hw
  · exact (exchanged hm hM k z w).symm.trans (off_axes hm hM k hw hz)

private lemma theta_polynomial (hm : 3 ≤ m) (hM : IsPencil (fD m) (θD m) 1 M0 M1)
    (k : ℕ) : ∃ T : Fin 2 → Poly, ∀ x, Pm T x = Theta (fD m) (θD m) 1 m M0 M1 k x := by
  cases k with
  | zero =>
    refine ⟨fun i => X i, fun x => ?_⟩
    have h := (lemma_linear (dih_setting hm) hM).2.2.2.2.2.2.2.2.1 x
    rw [Theta, pow_zero, one_mul, pow_zero, mul_one]
    exact (show Pm (fun i => X i) x = x by funext i; simp [Pm]).trans h
  | succ k =>
    obtain ⟨T, hT, -⟩ := proposition_map (dih_setting hm) hM (k := k + 1) (by omega)
    exact ⟨T, hT⟩

private noncomputable def coordinate (m k : ℕ) (i j : Fin 2) : Poly :=
  X i * ∑ l ∈ Finset.range (k + 1),
    C ((2 * k + 1).choose (2 * l) : ℂ) * (X i ^ m) ^ (k - l) * (X j ^ m) ^ l

private lemma eval_coordinate (m k : ℕ) (i j : Fin 2) (x : Point) :
    eval x (coordinate m k i j) = x i * series k (x i ^ m) (x j ^ m) := by
  simp [coordinate, series, map_sum]

private lemma extend_pair {F G : Poly}
    (h : ∀ z w : ℂ, z ≠ 0 → w ≠ 0 → eval ![z, w] F = eval ![z, w] G) : F = G := by
  apply off_zero (D := X 0 * X 1) (x₀ := ![1, 1]) (by simp)
  intro x hx
  rw [map_mul, eval_X, eval_X] at hx
  rw [v2 x]
  exact h (x 0) (x 1) (left_ne_zero_of_mul hx) (right_ne_zero_of_mul hx)

/-- **Proposition 13.1.** -/
theorem proposition_dihedral_short {m : ℕ} (hm : 3 ≤ m) {M0 M1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℂ)} (hM : IsPencil (fD m) (θD m) 1 M0 M1) (k : ℕ) (z w : ℂ) :
    Theta (fD m) (θD m) 1 m M0 M1 k ![z, w] = ![∑ j ∈ Finset.range (k + 1), ((2 * k + 1).choose (2 * j) : ℂ) * z ^ (m * (k - j) + 1) * w ^ (m * j),
      ∑ j ∈ Finset.range (k + 1), ((2 * k + 1).choose (2 * j) : ℂ) * w ^ (m * (k - j) + 1) * z ^ (m * j)] := by
  obtain ⟨T, hT⟩ := theta_polynomial hm hM k
  have ev (u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) :=
    (hT ![u, v]).trans (generic_value hm hM k hu hv)
  have e₀ : T 0 = coordinate m k 0 1 := by
    apply extend_pair
    intro u v hu hv
    rw [eval_coordinate]
    exact congrFun (ev u v hu hv) 0
  have e₁ : T 1 = coordinate m k 1 0 := by
    apply extend_pair
    intro u v hu hv
    rw [eval_coordinate]
    exact congrFun (ev u v hu hv) 1
  have expand (u v : ℂ) :
      ∑ j ∈ Finset.range (k + 1), ((2 * k + 1).choose (2 * j) : ℂ) *
        u ^ (m * (k - j) + 1) * v ^ (m * j) = u * series k (u ^ m) (v ^ m) := by
    rw [series, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ, pow_mul, pow_mul]
    ring
  rw [← hT, expand, expand]
  funext i
  fin_cases i <;> simp [Pm, e₀, e₁, eval_coordinate]

end ShortProofs.S13_1

/-! The statements are the statements of the paper: each theorem has the same type as the theorem for this statement in `Statements.lean` or `Separate.lean`. -/

example : type_of% @StrongParking.proposition_dihedral := @ShortProofs.S13_1.proposition_dihedral_short
