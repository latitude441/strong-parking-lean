/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Strong.EverySystem
public import Library.Sieving.CyclicSieving

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Proposition 12.5 of "The Strong Parking Conjecture for reflection groups", for the monomial groups G(d,1,n) and G(d,d,n) only. The proof here is direct, with an explicit polynomial map. It is not the printed proof.

Objects. d != 0, e and n are natural numbers. Mon d e n is the group of the monomial n x n matrices over C whose nonzero entries are d-th roots of unity and whose product t of the nonzero entries has t^e = 1. So Mon d d n is G(d,1,n) and Mon d 1 n is G(d,d,n). For natural numbers M and q let T be the map with the coordinates
T_i(x) = x_i^((M-1)d + 1) (M S(x) - q (M-1) x_i^d), S(x) = x_1^d + ... + x_n^d.
Each T_i is homogeneous of degree Md + 1. T commutes with Mon d e n for each e, because S is invariant and T_i(x) = x_i times a function of x_i^d and S (famT_equiv). de(x, u, f) is the derivative of the polynomial f at x in the direction u. NotRed W D says that there is a system of degree D for W that is not reduced: at some fixed point x some vector u != 0 has dT(x) u = u.

famT_zero. Let T(x) = 0 and suppose that some coordinate is not 0. Let p be the number of the coordinates that are not 0. For each of them q (M-1) x_i^d = M S. The sum over these p coordinates is q (M-1) S = p M S. Here S != 0, because M S = q(M-1) x_i^d and q(M-1) != 0. So q (M-1) = p M. As M and M - 1 are coprime, M divides q, which is excluded.

de_pow, de_X, jac_de. These are the product rule, the derivative of a coordinate, and the fact that the Jacobian matrix of T at x applied to u gives the derivatives of the T_i in the direction u.

famT_mult. Take s with s^(Md) = 1/q, and let x have q coordinates s and n - q coordinates 0. Then S = q s^d, and for a coordinate s: T_i(x) = s^((M-1)d+1) (M q s^d - q (M-1) s^d) = s q s^(Md) = s. So T(x) = x. Take u = e_1 - e_2, for two of the q coordinates; this is possible because q >= 2. The derivative of S in the direction u is d s^(d-1) - d s^(d-1) = 0. For a coordinate i among the q ones, the derivative of T_i in the direction u is
((M-1)d + 1) s^((M-1)d) u_i q s^d - s^((M-1)d+1) q (M-1) d s^(d-1) u_i = q s^(Md) u_i = u_i.
For the other coordinates both sides are 0. So dT(x) u = u, with u != 0.

fam_notRed. Combine the equivariance, the degree, famT_zero and famT_mult.

Gd1n_notRed. Take M = kn. By the hypothesis M >= 3, so M does not divide q = 2. The degree is Md + 1 = k(nd) + 1.
Gddn_notRed. Take M = k(n-1). By the hypothesis M >= 2. If M >= 3, take q = 2. If M = 2, then n >= 3 by the hypothesis, and q = 3 is possible. The degree is k((n-1)d) + 1.

=== STATEMENTS
* famT_zero : Let d != 0 and M >= 2 be natural numbers, and let q be a natural number that M does not divide. If x in C^n and T_i(x) = 0 for each i, then x = 0.
  Reader verdict: FAITHFUL
* de_pow : For x, u in C^n, a polynomial f in n variables and a natural number k: the derivative of f^(k+1) at x in the direction u is (k+1) f(x)^k times the derivative of f at x in the direction u.
  Reader verdict: FAITHFUL
* de_X : For x, u in C^n and each i, the derivative of the coordinate function X_i at x in the direction u is u_i.
  Reader verdict: FAITHFUL
* jac_de : For a family T of n polynomials and x, u in C^n: the Jacobian matrix of T at x applied to u is the vector whose coordinate i is the derivative of T_i at x in the direction u.
  Reader verdict: FAITHFUL
* famT_mult : Let d != 0, M >= 2 and 2 <= q <= n. Then there are x in C^n with T(x) = x and u != 0 in C^n such that the Jacobian matrix of T at x sends u to u. (Here M may divide q.)
  Reader verdict: FAITHFUL
* fam_notRed : Let d != 0, M >= 2, 2 <= q <= n, let M not divide q, and let e be any natural number. Then the group Mon d e n has a system of degree Md + 1 that is not reduced.
  Reader verdict: FAITHFUL
* Gd1n_notRed : Let d != 0 and k >= 1, and let n >= 3, or n = 2 and k >= 2. Then the group Mon d d n, that is G(d,1,n), has a system of degree k(nd) + 1 that is not reduced. The statement does not say that nd is the Coxeter number or that the group is irreducible.
  Reader verdict: FAITHFUL
* Gddn_notRed : Let d != 0 and k >= 1, and let n >= 3, or n = 2 and k >= 3. Then the group Mon d 1 n, that is G(d,d,n), has a system of degree k((n-1)d) + 1 that is not reduced. The statement does not say that (n-1)d is the Coxeter number or that the group is irreducible.
  Reader verdict: FAITHFUL
-/

/-! # Systems that are not reduced for the groups G(d,1,n) and G(d,d,n)

-/

set_option linter.unusedSectionVars false

open MvPolynomial Matrix

namespace NONREAL

open ComplexParking (mat IsFinIrr IsCRG IsDuality IsDegrees IsEquiv VT)

open PARKDEGEN (EqMaps IsSystem RedSys)

open NCL (de)

variable {n : ℕ}

/-- the matrix with the entry `a i` in the place `(i, σ i)` and `0` elsewhere -/
def mono (σ : Equiv.Perm (Fin n)) (a : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => if j = σ i then a i else 0

theorem mono_mulVec (σ : Equiv.Perm (Fin n)) (a x : Fin n → ℂ) (i : Fin n) : (mono σ a *ᵥ x) i = a i * x (σ i) := by
  simp [mono, mulVec, dotProduct]

theorem mono_mul (σ τ : Equiv.Perm (Fin n)) (a b : Fin n → ℂ) : mono σ a * mono τ b = mono (τ * σ) fun i => a i * b (σ i) := by
  ext i j
  simp only [mono, Matrix.mul_apply, of_apply, Equiv.Perm.mul_apply]
  rw [Finset.sum_eq_single (σ i)]
  · rw [ite_eq_left rfl]; exact mul_ite_zero _ _ _
  · intro l _ hl; simp [hl]
  · simp

theorem mono_one : mono (1 : Equiv.Perm (Fin n)) (fun _ => 1) = 1 := by
  ext i j; simp [mono, Matrix.one_apply, eq_comm]

/-- the monomial `n x n` matrices whose entries that are not `0` are `d`-th roots of unity with a product `t`, `t ^ e = 1`.
So `Mon d d n = G(d,1,n)` and `Mon d 1 n = G(d,d,n)`. -/
def Mon (d e n : ℕ) [NeZero d] : Subgroup (GL (Fin n) ℂ) where
  carrier := {g | ∃ (σ : Equiv.Perm (Fin n)) (a : Fin n → ℂ), (∀ i, a i ^ d = 1) ∧ (∏ i, a i) ^ e = 1 ∧ (g : Matrix (Fin n) (Fin n) ℂ) = mono σ a}
  one_mem' := ⟨1, fun _ => 1, fun _ => one_pow _, by simp, mono_one.symm⟩
  mul_mem' := by
    rintro g g' ⟨σ, a, ha, ha', h⟩ ⟨τ, b, hb, hb', h'⟩
    refine ⟨τ * σ, fun i => a i * b (σ i), fun i => by rw [mul_pow, ha, hb, one_mul], ?_, by rw [Units.val_mul, h, h', mono_mul]⟩
    rw [Finset.prod_mul_distrib, Equiv.prod_comp σ b, mul_pow, ha', hb', one_mul]
  inv_mem' := by
    rintro g ⟨σ, a, ha, ha', h⟩
    have h0 : ∀ i, a i ≠ 0 := fun i h0 => by
      have := ha i; rw [h0, zero_pow (NeZero.ne d)] at this; exact zero_ne_one this
    refine ⟨σ⁻¹, fun i => (a (σ⁻¹ i))⁻¹, fun i => by rw [inv_pow, ha, inv_one], ?_, ?_⟩
    · rw [Equiv.prod_comp σ⁻¹ fun i => (a i)⁻¹, Finset.prod_inv_distrib, inv_pow, ha', inv_one]
    · rw [Matrix.coe_units_inv]; refine Matrix.inv_eq_left_inv ?_
      rw [h, mono_mul, mul_inv_cancel, ← mono_one]
      congr 1; funext i; exact inv_mul_cancel₀ (h0 _)

/-- the map `T_i = x_i^((M-1)d+1) (M (x_1^d + ... + x_n^d) - q (M-1) x_i^d)` -/
noncomputable def famT (n d M q : ℕ) (i : Fin n) : MvPolynomial (Fin n) ℂ :=
  X i ^ ((M - 1) * d + 1) * (C (M : ℂ) * ∑ j, X j ^ d - C ((q : ℂ) * ((M : ℂ) - 1)) * X i ^ d)

theorem famT_eval (d M q : ℕ) (i : Fin n) (x : Fin n → ℂ) :
    eval x (famT n d M q i) = x i ^ ((M - 1) * d + 1) * ((M : ℂ) * ∑ j, x j ^ d - (q : ℂ) * ((M : ℂ) - 1) * x i ^ d) := by
  simp [famT]

theorem famT_hom {d M : ℕ} (hM : 1 ≤ M) (q : ℕ) (i : Fin n) : (famT n d M q i).IsHomogeneous (M * d + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  have h1 : (X i ^ ((m + 1 - 1) * d + 1) : MvPolynomial (Fin n) ℂ).IsHomogeneous (m * d + 1) := by simpa using isHomogeneous_X_pow (R := ℂ) i (m * d + 1)
  have h2 : (∑ j, X j ^ d : MvPolynomial (Fin n) ℂ).IsHomogeneous d := IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_X_pow j d
  have h3 := ((isHomogeneous_C (Fin n) (((m + 1 : ℕ) : ℂ))).mul h2).sub ((isHomogeneous_C (Fin n) ((q : ℂ) * (((m + 1 : ℕ) : ℂ) - 1))).mul (isHomogeneous_X_pow (R := ℂ) i d))
  have h4 := h1.mul h3
  rw [zero_add] at h4
  rwa [show m * d + 1 + d = (m + 1) * d + 1 by ring] at h4

/-- the map commutes with each group of monomial matrices whose entries are `d`-th roots of unity -/
theorem famT_equiv {d e : ℕ} [NeZero d] (M q : ℕ) : IsEquiv (Mon d e n) (famT n d M q) := by
  rintro ⟨g, σ, a, ha, -, h⟩ x
  have hm : mat (⟨g, σ, a, ha, by assumption, h⟩ : Mon d e n) = mono σ a := h
  rw [hm]
  funext i
  have h1 : ∑ j, (a j * x (σ j)) ^ d = ∑ j, x j ^ d := by
    rw [← Equiv.sum_comp σ fun j => x j ^ d]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_pow, ha, one_mul]
  have h2 : a i ^ ((M - 1) * d + 1) = a i := by rw [pow_succ, mul_comm (M - 1) d, pow_mul, ha, one_pow, one_mul]
  rw [mono_mulVec, famT_eval, famT_eval]
  simp only [mono_mulVec]
  rw [h1, mul_pow, mul_pow, ha, h2]; ring

/-- the only zero is `0` if `M` does not divide `q` -/
theorem famT_zero {d M q : ℕ} (hd : d ≠ 0) (hM : 2 ≤ M) (hq : ¬ M ∣ q) (x : Fin n → ℂ) (h : ∀ i, eval x (famT n d M q i) = 0) : x = 0 := by
  classical
  have hq0 : q ≠ 0 := fun h0 => hq (h0 ▸ dvd_zero _)
  set S := ∑ j, x j ^ d with hS
  have hc : ((q : ℂ) * ((M : ℂ) - 1)) ≠ 0 := by
    have : ((M : ℂ) - 1) = ((M - 1 : ℕ) : ℂ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [this]; exact_mod_cast Nat.mul_ne_zero hq0 (by omega)
  have h1 : ∀ i, x i ≠ 0 → (q : ℂ) * ((M : ℂ) - 1) * x i ^ d = M * S := fun i hi => by
    have := h i; rw [famT_eval] at this
    exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hi))).symm
  by_contra hx
  obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hx
  have hMS : (M : ℂ) * S ≠ 0 := by rw [← h1 i0 hi0]; exact mul_ne_zero hc (pow_ne_zero _ hi0)
  have hS0 : S ≠ 0 := right_ne_zero_of_mul hMS
  have h2 : (q : ℂ) * ((M : ℂ) - 1) * S = ((Finset.univ.filter fun i => x i ≠ 0).card : ℂ) * (M * S) := by
    rw [← nsmul_eq_mul _ ((M : ℂ) * S), ← Finset.sum_const, Finset.sum_filter]
    conv_lhs => rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · exact h1 i hi
    · rw [not_not.mp hi, zero_pow hd, mul_zero]
  set m := (Finset.univ.filter fun i => x i ≠ 0).card
  have h3 : (q : ℂ) * ((M : ℂ) - 1) = m * M := mul_right_cancel₀ hS0 (by rw [h2]; ring)
  have h4 : q * (M - 1) = m * M := by
    have : ((q * (M - 1) : ℕ) : ℂ) = ((m * M : ℕ) : ℂ) := by rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_mul]; exact h3
    exact_mod_cast this
  have h5 : Nat.Coprime M (M - 1) := by
    have := Nat.coprime_self_add_right (m := M - 1) (n := 1)
    obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
    simp
  exact hq (h5.dvd_of_dvd_mul_right (h4 ▸ dvd_mul_left _ _))

theorem de_pow (x u : Fin n → ℂ) (f : MvPolynomial (Fin n) ℂ) (k : ℕ) : de x u (f ^ (k + 1)) = (k + 1) * eval x f ^ k * de x u f := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, NCL.de_mul, ih, map_pow]; push_cast; ring

theorem de_X (x u : Fin n → ℂ) (i : Fin n) : de x u (X i) = u i := by
  classical
  simp [de, pderiv_X, Pi.single_apply, apply_ite (eval x)]

theorem de_neg (x u : Fin n → ℂ) (f : MvPolynomial (Fin n) ℂ) : de x u (-f) = - de x u f := by simp [de]

theorem jac_de (T : Fin n → MvPolynomial (Fin n) ℂ) (x u : Fin n → ℂ) : (Matrix.of fun i j => eval x (pderiv j (T i))) *ᵥ u = fun i => de x u (T i) := by
  funext i; simp [mulVec, dotProduct, de]

theorem de_famT {d M : ℕ} (hd : d ≠ 0) (q : ℕ) (x u : Fin n → ℂ) (i : Fin n) : de x u (famT n d M q i) =
    (((M - 1) * d : ℕ) + 1) * x i ^ ((M - 1) * d) * u i * ((M : ℂ) * ∑ j, x j ^ d - (q : ℂ) * ((M : ℂ) - 1) * x i ^ d) +
    x i ^ ((M - 1) * d + 1) * ((M : ℂ) * ∑ j, d * x j ^ (d - 1) * u j - (q : ℂ) * ((M : ℂ) - 1) * (d * x i ^ (d - 1) * u i)) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  rw [famT, NCL.de_mul, de_pow, de_X, sub_eq_add_neg, NCL.de_add, de_neg, NCL.de_mul, NCL.de_mul, NCL.de_C, NCL.de_C, NCL.de_sum, de_pow, de_X]
  simp only [de_pow, de_X]
  simp
  ring

/-- **a fixed point that is not simple**: `1` is an eigenvalue of the differential at a fixed point `s (1, ..., 1, 0, ..., 0)` with `q` entries `s` -/
theorem famT_mult {d M q : ℕ} (hd : d ≠ 0) (hM : 2 ≤ M) (hq : 2 ≤ q) (hqn : q ≤ n) :
    ∃ x ∈ VT (famT n d M q), ∃ u : Fin n → ℂ, u ≠ 0 ∧ (Matrix.of fun i j => eval x (pderiv j (famT n d M q i))) *ᵥ u = u := by
  classical
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((q : ℂ)⁻¹) (n := (m + 1) * d) (by positivity)
  have hs1 : s ^ (m * d) * s ^ d * q = 1 := by rw [← pow_add, show m * d + d = (m + 1) * d by ring, hs, inv_mul_cancel₀ hq0]
  let x : Fin n → ℂ := fun i => if (i : ℕ) < q then s else 0
  have hsum : ∀ c : ℂ, ∑ j : Fin n, (if (j : ℕ) < q then c else 0) = q * c := fun c => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 2
    have : (Finset.univ.filter fun j : Fin n => (j : ℕ) < q) = Finset.univ.image (Fin.castLE hqn) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun h => ⟨⟨j, h⟩, rfl⟩, by rintro ⟨i, rfl⟩; exact i.2⟩
    rw [this, Finset.card_image_of_injective _ (Fin.castLE_injective hqn), Finset.card_univ, Fintype.card_fin]
  have hS : ∑ j, x j ^ d = q * s ^ d := by
    rw [← hsum]; exact Finset.sum_congr rfl fun j _ => by simp only [x]; split_ifs <;> simp [hd]
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h => by simpa [i0, i1] using congrArg Fin.val h
  let u : Fin n → ℂ := Pi.single i0 1 - Pi.single i1 1
  have hu0 : ∀ i : Fin n, ¬ (i : ℕ) < q → u i = 0 := fun i hi => by
    have h0 : i ≠ i0 := fun h => hi (by rw [h]; show 0 < q; omega)
    have h1 : i ≠ i1 := fun h => hi (by rw [h]; show 1 < q; omega)
    simp [u, h0, h1]
  have hU : ∑ j, (d : ℂ) * x j ^ (d - 1) * u j = 0 := by
    have e : ∀ j, (d : ℂ) * x j ^ (d - 1) * u j = d * s ^ (d - 1) * u j := fun j => by
      by_cases hj : (j : ℕ) < q
      · simp only [x, ite_eq_left hj]
      · rw [hu0 j hj, mul_zero, mul_zero]
    simp only [e]
    rw [← Finset.mul_sum]
    simp [u, Finset.sum_sub_distrib]
  refine ⟨x, fun i => ?_, u, fun h => ?_, ?_⟩
  · rw [famT_eval, hS]
    by_cases hi : (i : ℕ) < q
    · have hx : x i = s := ite_eq_left hi
      rw [hx, Nat.add_sub_cancel, pow_succ]; push_cast
      linear_combination s * hs1
    · have hx : x i = 0 := ite_eq_right hi
      rw [hx, zero_pow (Nat.succ_ne_zero _), zero_mul]
  · have := congrFun h i0
    simp [u, h01] at this
  · rw [jac_de]; funext i
    rw [de_famT hd, hS, hU, Nat.add_sub_cancel]
    by_cases hi : (i : ℕ) < q
    · have hx : x i = s := ite_eq_left hi
      have hsd : s ^ (m * d + 1) * (d * s ^ (d - 1) * u i) = d * (s ^ (m * d) * s ^ d) * u i := by
        have : s ^ d = s ^ (d - 1) * s := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        rw [this, pow_succ]; ring
      rw [hx]; push_cast
      linear_combination u i * hs1 - (q : ℂ) * m * hsd
    · rw [hu0 i hi]; simp

/-- a system that is not reduced -/
def NotRed (W : Subgroup (GL (Fin n) ℂ)) (D : ℕ) : Prop := ∃ T : EqMaps W D, IsSystem W D T.1 ∧ T ∉ RedSys W D

theorem fam_notRed (d e : ℕ) [NeZero d] {M q : ℕ} (hM : 2 ≤ M) (hq : 2 ≤ q) (hqn : q ≤ n) (hMq : ¬ M ∣ q) : NotRed (Mon d e n) (M * d + 1) := by
  have h1 : famT n d M q ∈ EqMaps (Mon d e n) (M * d + 1) := ⟨famT_hom (by omega) q, famT_equiv M q⟩
  refine ⟨⟨_, h1⟩, ⟨h1, famT_zero (NeZero.ne d) hM hMq⟩, fun h => ?_⟩
  obtain ⟨x, hx, u, hu, hu1⟩ := famT_mult (NeZero.ne d) hM hq hqn
  exact hu (h.2 x hx u hu1)

/-- some `q` with `2 ≤ q ≤ n` is not a multiple of `M`, if `M ≥ 2`, `n ≥ 2` and not both are `2` -/
theorem exists_q {n M : ℕ} (hn : 2 ≤ n) (hM : 2 ≤ M) (h : ¬ (n = 2 ∧ M = 2)) : ∃ q, 2 ≤ q ∧ q ≤ n ∧ ¬ M ∣ q := by
  by_cases h2 : M = 2
  · subst h2; exact ⟨3, by omega, by omega, by decide⟩
  · exact ⟨2, le_rfl, hn, fun hd => by have := Nat.le_of_dvd (by omega) hd; omega⟩

/-- **G(d,1,n)**, `h = nd`: for `n ≥ 3` and `k ≥ 1`, and for `n = 2` and `k ≥ 2`, there is a system of degree `kh + 1` that is not reduced -/
theorem Gd1n_notRed (d n k : ℕ) [NeZero d] (hk : 1 ≤ k) (hn : 3 ≤ n ∨ n = 2 ∧ 2 ≤ k) : NotRed (Mon d d n) (k * (n * d) + 1) := by
  have hM : 3 ≤ k * n := by
    rcases hn with h | ⟨rfl, h⟩
    · exact h.trans (Nat.le_mul_of_pos_left n hk)
    · omega
  obtain ⟨q, h1, h2, h3⟩ := exists_q (n := n) (M := k * n) (by omega) (by omega) (by omega)
  rw [← mul_assoc]; exact fam_notRed d d (by omega) h1 h2 h3

/-- **G(d,d,n)**, `h = (n-1)d`: for `n ≥ 3` and `k ≥ 1`, and for `n = 2` and `k ≥ 3`, there is a system of degree `kh + 1` that is not reduced -/
theorem Gddn_notRed (d n k : ℕ) [NeZero d] (hk : 1 ≤ k) (hn : 3 ≤ n ∨ n = 2 ∧ 3 ≤ k) : NotRed (Mon d 1 n) (k * ((n - 1) * d) + 1) := by
  have hM : 2 ≤ k * (n - 1) := by
    rcases hn with h | ⟨rfl, h⟩
    · exact (by omega : 2 ≤ n - 1).trans (Nat.le_mul_of_pos_left _ hk)
    · omega
  obtain ⟨q, h1, h2, h3⟩ := exists_q (n := n) (M := k * (n - 1)) (by omega) hM (by rintro ⟨rfl, h⟩; omega)
  rw [← mul_assoc]; exact fam_notRed d 1 hM h1 h2 h3

end NONREAL
