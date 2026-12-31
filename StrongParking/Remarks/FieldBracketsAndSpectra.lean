/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.TextOnlyMap
public import StrongParking.Remarks.TextSection45

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Place: the paper "The Strong Parking Conjecture for reflection groups".

=== PRINTED TEXT
Proposition 5.3:
For $\psi, \varphi \in \mathbb C[t]$ we have $[A[\psi], A[\varphi]] = A[\psi\varphi' - \varphi\psi']$. In particular $[A_m, A_l] = (l-m)A_{m+l-1}$ for $m, l \ge 0$ with $m + l \ge 1$.

Proposition 9.8:
(1) Let $W$ satisfy (D), let $a^k = 1$, and let $\pi(x) = -ae_n$. Then $x$ is a regular fixed point of $\Theta$, and the eigenvalues of $d\Theta(x)$ are $1 + kd_1, \ldots, 1 + kd_n$.
(2) Let $W$ be real. At every regular fixed point $x$ of $T_\vartheta$ we have $dT_\vartheta(x) = (kh+1)\operatorname{id}$.
(3) Let $W$ be real and $n \ge 2$. Then $T_\vartheta$ is not a multiple of $\Theta$.

=== HAND PROOF
(a) For D_psi = sum_j psi(t_j) d/dt_j we have [D_psi, D_phi] = D_{psi phi' - phi psi'}. So the same holds for the restrictions B_psi to the symmetric polynomials. The field A[psi] is Lambda-related to B_psi, so both sides are Lambda-related to the same field. The differential of Lambda is invertible on a dense open set.
(b) U(-a e_n) = -a. So all roots are a, and x is a regular fixed point. J(y)(Theta(y) - y) = P(pi(y)) R(pi(y)) with P = (-U)^k - 1 and R = h U e_n = (d_i s_i). At s = -a e_n we have P(s) = 0, and the derivative of P R in the direction sigma is k a^k h dU_s(sigma) e_n = k diag(d_i) sigma. So J(x) dTheta(x) = diag(1 + k d_i) J(x).
(c) The equation h dT(x) = p (sum over the reflections r of q_r(x) (1 - r)) with q_r(x) = 1 for all r and sum_r (1 - r) = h.

=== STATEMENTS
* bracket : in a Setting with a pencil, if P, Q, R are polynomial maps with the values A[psi], A[phi], A[psi phi' - phi psi'] at each s, then brk P Q = R, where brk A B has the coordinates sum_j (A_j dB_i/ds_j - B_j dA_i/ds_j).
* witt : for m + l >= 1 and polynomial maps P, Q, R with the values A_m, A_l, A_{m+l-1}, each coordinate of brk P Q is (l - m) times the coordinate of R.
* theta_special : k >= 1, T is a polynomial map with the values Theta_k, a^k = 1, pi(x) = -a e_n. Then T(x) = x, det J(x) is not 0, J(x) dT(x) = diag(1 + k d_i) J(x), and the characteristic polynomial of dT(x) is the product of the X - (1 + k d_i).
* dunkl_regular : W real, alpha the system of the root vectors, vt an injective equivariant linear map to the homogeneous polynomials of degree kh+1, k = m+1, whose image is killed by the Dunkl operators with the parameter (kh+1)/h. If x is a fixed point of T_vt that no reflection of W fixes, then dT_vt(x) = (kh+1) times the identity matrix.

Differences. (1) The regularity in (b) is det J(x) not 0; by the lemma on the values of the invariants this is the same. (2) The existence of vt is a hypothesis, as in the paper.

No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed statement.
* bracket : SAME, for the first formula. That the fields A[psi] are polynomial maps is a hypothesis; the paper has it from Lemma 4.6.
* witt : SAME, for the second formula, with the same hypothesis.
* theta_special : SAME, for part (1). "Regular" is stated as det J(x) not 0; this is the same, because J(x)w = J(x) if w fixes x.
* dunkl_regular : SAME, for part (2). The map vartheta is given in both.
-/

set_option autoImplicit false

namespace StrongParking.NewFields

open MvPolynomial Module Matrix
open ComplexParking
open Printed
open NCL NCL.CRG NCL.CRG.Rp ComplexParking.WellGen

variable {n : ℕ}

/-- the Lie bracket `[A, B]` of two polynomial vector fields on `ℂ^n`: the field with the coordinates `A(B_i) - B(A_i)` -/
noncomputable def brk (A B : Fin n → MvPolynomial (Fin n) ℂ) (i : Fin n) : MvPolynomial (Fin n) ℂ :=
  ∑ j, (A j * pderiv j (B i) - B j * pderiv j (A i))

theorem mkD (A : Fin n → MvPolynomial (Fin n) ℂ) (p : MvPolynomial (Fin n) ℂ) : mkDerivation ℂ A p = ∑ j, A j * pderiv j p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [show mkDerivation ℂ A (C a) = 0 from (mkDerivation ℂ A).map_algebraMap a]; simp
  | add p q hp hq => rw [map_add, hp, hq, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by rw [map_add, mul_add]
  | mul_X p i hp =>
    have e : ∀ j, A j * pderiv j (p * X i) = p * (if j = i then A j else 0) + X i * (A j * pderiv j p) := fun j => by
      rw [Derivation.leibniz, pderiv_X]
      by_cases h : j = i
      · subst h; simp; ring
      · simp [Pi.single_apply, h, Ne.symm h]; ring
    rw [Derivation.leibniz, hp, mkDerivation_X, Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp

theorem brk_eq (A B : Fin n → MvPolynomial (Fin n) ℂ) (i : Fin n) : brk A B i = mkDerivation ℂ A (B i) - mkDerivation ℂ B (A i) := by
  rw [mkD, mkD, brk, Finset.sum_sub_distrib]

theorem brk_all (A B : Fin n → MvPolynomial (Fin n) ℂ) (p : MvPolynomial (Fin n) ℂ) :
    mkDerivation ℂ (brk A B) p = mkDerivation ℂ A (mkDerivation ℂ B p) - mkDerivation ℂ B (mkDerivation ℂ A p) := by
  have h : mkDerivation ℂ (brk A B) = ⁅mkDerivation ℂ A, mkDerivation ℂ B⁆ := by
    refine MvPolynomial.derivation_ext fun i => ?_
    rw [mkDerivation_X, Derivation.commutator_apply, mkDerivation_X, mkDerivation_X, brk_eq]
  rw [h, Derivation.commutator_apply]

/-- the field `A` lies over `B` under `G`, as an identity of polynomials -/
def Over (G A B : Fin n → MvPolynomial (Fin n) ℂ) : Prop := ∀ i, mkDerivation ℂ A (G i) = aeval G (B i)

theorem Over.all {G A B : Fin n → MvPolynomial (Fin n) ℂ} (H : Over G A B) (p : MvPolynomial (Fin n) ℂ) : mkDerivation ℂ A (aeval G p) = aeval G (mkDerivation ℂ B p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, (mkDerivation ℂ A).map_algebraMap, show (C a : MvPolynomial (Fin n) ℂ) = algebraMap ℂ _ a from rfl, (mkDerivation ℂ B).map_algebraMap, map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, Derivation.leibniz, Derivation.leibniz, hp, aeval_X, H i, mkDerivation_X, map_add, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul, aeval_X]

theorem Over.brk {G A B A' B' : Fin n → MvPolynomial (Fin n) ℂ} (H : Over G A B) (H' : Over G A' B') : Over G (brk A A') (brk B B') := fun i => by
  rw [brk_all, H' i, H i, H.all, H'.all, brk_eq, map_sub]

theorem over_iff {G A B : Fin n → MvPolynomial (Fin n) ℂ} : Over G A B ↔ Lies G A B := by
  refine ⟨fun H x i => ?_, fun H i => MvPolynomial.funext fun x => ?_⟩
  · have h := congrArg (eval x) (H i)
    rw [mkD, map_sum, NCL.eval_aeval] at h
    rw [show Pm G x = fun i => eval x (G i) from rfl, ← h]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul, mul_comm]
  · rw [mkD, map_sum, NCL.eval_aeval]
    refine Eq.trans ?_ (H x i)
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul, mul_comm]

/-- the field `∑ ψ(t_j) ∂/∂t_j` on the space of the roots -/
noncomputable def fld (n : ℕ) (ψ : Polynomial ℂ) (j : Fin n) : MvPolynomial (Fin n) ℂ := Polynomial.aeval (X j : MvPolynomial (Fin n) ℂ) ψ

theorem bf_over {ψ : Polynomial ℂ} {B : Fin n → MvPolynomial (Fin n) ℂ} : IsBf ψ B ↔ Over (fun i : Fin n => esymm (Fin n) ℂ (i + 1)) (fld n ψ) B := by
  have h1 : ∀ i t, eval t (mkDerivation ℂ (fld n ψ) (esymm (Fin n) ℂ ((i : Fin n) + 1))) = ∑ j, ψ.eval (t j) * eval t (pderiv j (esymm (Fin n) ℂ (i + 1))) := fun i t => by
    rw [mkD, map_sum]; exact Finset.sum_congr rfl fun j _ => by rw [map_mul, fld, eval_aevalX]
  constructor
  · exact fun H i => MvPolynomial.funext fun t => by rw [h1, ← H t i, NCL.eval_aeval]; rfl
  · intro H t i
    rw [← h1, H i, NCL.eval_aeval]; rfl

theorem fld_brk (ψ φ : Polynomial ℂ) : brk (fld n ψ) (fld n φ) = fld n (ψ * Polynomial.derivative φ - φ * Polynomial.derivative ψ) := by
  have h1 : ∀ (χ ξ : Polynomial ℂ) (i : Fin n), mkDerivation ℂ (fld n χ) (fld n ξ i) = Polynomial.aeval (X i : MvPolynomial (Fin n) ℂ) (χ * Polynomial.derivative ξ) := fun χ ξ i => by
    rw [fld, Derivation.map_aeval, mkDerivation_X, smul_eq_mul, fld, map_mul, mul_comm]
  funext i
  rw [brk_eq, h1, h1, fld, map_sub]

section main

variable {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}

/-- the bracket of the fields `A[ψ]` and `A[φ]` is `A[ψ φ' - φ ψ']` -/
theorem bracket (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) (ψ φ : Polynomial ℂ) {P Q R : Fin n → MvPolynomial (Fin n) ℂ}
    (hP : ∀ s, Pm P s = Apsi last M0 M1 ψ s) (hQ : ∀ s, Pm Q s = Apsi last M0 M1 φ s)
    (hR : ∀ s, Pm R s = Apsi last M0 M1 (ψ * Polynomial.derivative φ - φ * Polynomial.derivative ψ) s) : brk P Q = R := by
  obtain ⟨Λ, hΛ, -⟩ := ll_exists S hM
  obtain ⟨B, hB, -⟩ := bf_exists (n := n) ψ
  obtain ⟨B', hB', -⟩ := bf_exists (n := n) φ
  have hBB : IsBf (ψ * Polynomial.derivative φ - φ * Polynomial.derivative ψ) (brk B B') := by
    have h1 := (bf_over.mp hB).brk (bf_over.mp hB')
    rw [fld_brk] at h1
    exact bf_over.mpr h1
  have h1 := over_iff.mpr (lies_psi S hM hΛ hP hB)
  have h2 := over_iff.mpr (lies_psi S hM hΛ hQ hB')
  have h3 := over_iff.mpr (lies_psi S hM hΛ hR hBB)
  have h4 := h1.brk h2
  have hfin : IsFinMap Λ := (lemma_finite S hM hΛ).1.1
  funext i
  refine sub_eq_zero.mp (TextClaims.fin_kill hfin (fun j => brk P Q j - R j) (fun i => ?_) i)
  have h5 : mkDerivation ℂ (brk P Q) (Λ i) = mkDerivation ℂ R (Λ i) := (h4 i).trans (h3 i).symm
  rw [mkD, mkD] at h5
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h5
  rw [← h5]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- the fields `A_m`, `m ≥ 0`, span a Witt algebra: `[A_m, A_l] = (l - m) A_(m+l-1)` -/
theorem witt (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {m l : ℕ} (hml : 1 ≤ m + l) {P Q R : Fin n → MvPolynomial (Fin n) ℂ}
    (hP : ∀ s, Pm P s = Am last M0 M1 m s) (hQ : ∀ s, Pm Q s = Am last M0 M1 l s) (hR : ∀ s, Pm R s = Am last M0 M1 (m + l - 1) s) (i : Fin n) :
    brk P Q i = C ((l : ℂ) - m) * R i := by
  have key : ∀ (c : ℂ) (k : ℕ) (s : Fin n → ℂ), Apsi last M0 M1 (Polynomial.C c * Polynomial.X ^ k) s = c • Am last M0 M1 k s := fun c k s => by
    rw [Apsi_sum, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.sum_monomial_index _ _ (by rw [zero_smul])]
  have key1 : ∀ (k : ℕ) (s : Fin n → ℂ), Apsi last M0 M1 (Polynomial.X ^ k) s = Am last M0 M1 k s := fun k s => by
    have := key 1 k s; rwa [map_one, one_mul, one_smul] at this
  have e : (Polynomial.X ^ m * Polynomial.derivative (Polynomial.X ^ l) - Polynomial.X ^ l * Polynomial.derivative (Polynomial.X ^ m) : Polynomial ℂ) = Polynomial.C ((l : ℂ) - m) * Polynomial.X ^ (m + l - 1) := by
    rw [Polynomial.derivative_X_pow, Polynomial.derivative_X_pow]
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp; ring
    · obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        simp only [Nat.add_sub_cancel, map_sub, map_natCast]
        rw [show m + 1 + (l + 1) - 1 = m + l + 1 by omega]
        push_cast; ring
  have h1 := bracket S hM (Polynomial.X ^ m) (Polynomial.X ^ l) (P := P) (Q := Q) (R := fun i => C ((l : ℂ) - m) * R i) (fun s => by rw [hP, key1]) (fun s => by rw [hQ, key1])
    fun s => by rw [e, key, ← hR]; funext i; simp [Pm]
  exact congrFun h1 i

/-- the derivative of a product `M v` at a zero of `v` -/
theorem dT_mul {P v : Fin n → MvPolynomial (Fin n) ℂ} {M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (hP : ∀ y, Pm P y = evm M y *ᵥ Pm v y) {x : Fin n → ℂ} (hx : Pm v x = 0) :
    dT P x = evm M x * dT v x := by
  have h1 : ∀ i, P i = ∑ j, M i j * v j := fun i => MvPolynomial.funext fun y => by
    rw [map_sum]; refine (congrFun (hP y) i).trans ?_
    change ∑ j, evm M y i j * Pm v y j = _
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul]; rfl
  ext i l
  change eval x (pderiv l (P i)) = _
  rw [h1, map_sum, map_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 : eval x (v j) = 0 := congrFun hx j
  rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, h2, zero_mul, add_zero]; rfl

/-- the point `-a e_n` has the matrix `U = -a` -/
theorem U_special (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) (a : ℂ) : Um last M0 M1 ((-a) • en last) = (-a) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have h0 : Um last M0 M1 0 = 0 := by
    obtain ⟨t, H⟩ := hasT_ex S hM 0
    have h1 := H.isRts
    rw [IsRts, TextSection45.rm_zero S hM] at h1
    have h2 : ∀ i, t i = 0 := fun i => Multiset.eq_of_mem_replicate (h1 ▸ Multiset.mem_map_of_mem t (Finset.mem_univ_val i))
    obtain ⟨Q, hQ, h3⟩ := H
    have h4 : Um last M0 M1 0 * Q = 0 := by
      rw [h3, show (fun i => -(t i)) = fun _ => (0 : ℂ) from funext fun i => by rw [h2, neg_zero]]; simp
    calc Um last M0 M1 0 = Um last M0 M1 0 * Q * Q⁻¹ := by rw [mul_assoc, Matrix.mul_nonsing_inv _ hQ, mul_one]
      _ = 0 := by rw [h4, zero_mul]
  have h1 := (lemma_linear S hM).2.2.2.2.1 0 (-a)
  rwa [zero_add, h0, zero_add] at h1

set_option maxHeartbeats 2000000 in
/-- the derivative of `Θ_k` at the fixed points over `-a e_n`, `a^k = 1`: they are regular, and the eigenvalues of `dΘ_k(x)` are the numbers `1 + k d_i` -/
theorem theta_special (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {k : ℕ} (hk : 1 ≤ k) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : ∀ x, Pm T x = Theta f θ last h M0 M1 k x)
    {a : ℂ} (ha : a ^ k = 1) {x : Fin n → ℂ} (hx : Pm f x = (-a) • en last) :
    x ∈ FixT T ∧ IsUnit (Jac f x).det ∧ Jac f x * dT T x = diagonal (fun i => 1 + (k : ℂ) * d i) * Jac f x ∧ (dT T x).charpoly = ∏ i, (Polynomial.X - Polynomial.C (1 + (k : ℂ) * d i)) := by
  have hh : (h : ℂ) ≠ 0 := by exact_mod_cast S.h_pos.ne'
  have ha0 : a ≠ 0 := fun h0 => by rw [h0, zero_pow (by omega)] at ha; exact zero_ne_one ha
  have hL := lemma_linear S hM
  have hU := U_special S hM a
  have hdet : IsUnit (Jac f x).det := by
    have h1 := congrArg Matrix.det (hL.2.2.2.1 x)
    rw [hx, hU, det_mul, det_smul, det_one, mul_one] at h1
    exact isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, zero_mul] at h1; exact (pow_ne_zero _ (neg_ne_zero.mpr ha0)) h1.symm
  let ψ : Polynomial ℂ := Polynomial.X ^ (k + 1) - Polynomial.X
  obtain ⟨q, hq⟩ : ∃ q : Polynomial ℂ, ψ = q * (Polynomial.X - Polynomial.C a) := by
    have h1 : (Polynomial.X - Polynomial.C a) ∣ ψ := Polynomial.dvd_iff_isRoot.mpr (by simp [ψ, Polynomial.IsRoot, pow_succ, ha])
    obtain ⟨q, hq⟩ := h1
    exact ⟨q, by rw [hq, mul_comm]⟩
  have hqa : q.eval a = k := by
    have h1 := congrArg (fun p => (Polynomial.derivative p).eval a) hq
    simp only [ψ, Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_natCast, sub_self, mul_zero, zero_add, sub_zero, mul_one, Nat.add_sub_cancel, ha] at h1
    rw [← h1]; push_cast; ring
  obtain ⟨A, hA, -⟩ := apsi_ex S hM ψ
  obtain ⟨Qp, hQp⟩ := apsi_poly S hM
  -- the derivative of the field at the point
  let v : Fin n → MvPolynomial (Fin n) ℂ := fun j => C ((h : ℂ)⁻¹ * d j) * X j + C (a * (en last j))
  have hA1 : dT A ((-a) • en last) = (k : ℂ) • diagonal fun i => (h : ℂ)⁻¹ * d i := by
    have h1 : ∀ s, Pm A s = evm (Qp q) s *ᵥ Pm v s := fun s => by
      rw [hA s, Apsi, hq, map_mul, hQp, ← mulVec_mulVec, ← mulVec_neg]
      congr 1
      have h2 := TextSection45.euler_field S hM s
      rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, sub_mulVec, neg_mulVec, smul_mulVec, one_mulVec, h2]
      funext i
      simp [v, Pm]; ring
    have h2 : Pm v ((-a) • en last) = 0 := funext fun i => by
      by_cases hi : i = last
      · subst hi
        have : (h : ℂ) = d i := by exact_mod_cast S.top
        simp [v, Pm, en, ← this, hh]
      · simp [v, Pm, en, hi]
    have h3 : dT v ((-a) • en last) = diagonal fun i => (h : ℂ)⁻¹ * d i := by
      ext i j
      change eval _ (pderiv j (v i)) = _
      by_cases hij : i = j
      · subst hij; simp [v, Derivation.leibniz]
      · simp [v, Derivation.leibniz, hij, pderiv_X_of_ne hij]
    rw [dT_mul h1 h2, h3, hQp, hU, neg_smul, neg_neg, ← Algebra.algebraMap_eq_smul_one, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval, hqa, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  -- the two sides of `J (T - id) = h A[ψ](π)`
  have hJ1 : ∀ y, Jac f y *ᵥ (Pm T y - y) = (h : ℂ) • Apsi last M0 M1 ψ (Pm f y) := fun y => by
    have e1 := TextClaims.jac_Theta S hM k y
    obtain ⟨Λ, hΛ, -⟩ := ll_exists S hM
    have e2 := (TextSection45.field_L S hM hΛ).2.2.2.2.2.1 y
    have key1 : ∀ (m : ℕ) (s : Fin n → ℂ), Apsi last M0 M1 (Polynomial.X ^ m) s = Am last M0 M1 m s := fun m s => by
      rw [Apsi_sum, ← Polynomial.monomial_one_right_eq_X_pow, Polynomial.sum_monomial_index _ _ (by rw [zero_smul]), one_smul]
    have e3 : Apsi last M0 M1 ψ (Pm f y) = Am last M0 M1 (k + 1) (Pm f y) - Am last M0 M1 1 (Pm f y) := by
      rw [← key1, ← key1, pow_one, Apsi, Apsi, Apsi, map_sub, sub_mulVec]; abel
    rw [hT, mulVec_sub, e1, e2, e3, smul_sub, Am, Am]
    simp
  have hfix : x ∈ FixT T := by
    have h1 := hJ1 x
    rw [hx, ← hA, show Pm A ((-a) • en last) = 0 from ?_, smul_zero] at h1
    · have h2 := congrArg ((Jac f x)⁻¹ *ᵥ ·) h1
      simp only [mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec, mulVec_zero] at h2
      exact sub_eq_zero.mp h2
    · rw [hA, Apsi, hU, neg_smul, neg_neg, ← Algebra.algebraMap_eq_smul_one, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval, show ψ.eval a = 0 by simp [ψ, pow_succ, ha], map_zero, zero_mulVec, neg_zero]
  have hmain : Jac f x * dT T x = diagonal (fun i => 1 + (k : ℂ) * d i) * Jac f x := by
    let Jp : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ) := Matrix.of fun i s => pderiv s (f i)
    let w : Fin n → MvPolynomial (Fin n) ℂ := fun i => T i - X i
    let P : Fin n → MvPolynomial (Fin n) ℂ := fun i => aeval f (C (h : ℂ) * A i)
    have h1 : ∀ y, Pm P y = evm Jp y *ᵥ Pm w y := fun y => by
      have h2 : Pm w y = Pm T y - y := funext fun i => by simp [w, Pm]
      rw [h2, show evm Jp y = Jac f y from rfl, hJ1, ← hA]
      funext i
      change eval y (aeval f _) = _
      rw [NCL.eval_aeval, map_mul, eval_C]; rfl
    have h2 : Pm w x = 0 := funext fun i => by
      have := congrFun hfix i
      simp only [w, Pm, map_sub, eval_X]; exact sub_eq_zero.mpr this
    have h3 := dT_mul h1 h2
    have h4 : dT w x = dT T x - 1 := by
      ext i j
      change eval x (pderiv j (T i - X i)) = _
      by_cases hij : i = j
      · subst hij; simp [dT]
      · simp [dT, hij, pderiv_X_of_ne hij]
    have h5 : dT P x = ((h : ℂ) • dT A ((-a) • en last)) * Jac f x := by
      have h6 := TextClaims.jac_comp f (fun i => C (h : ℂ) * A i) x
      rw [hx] at h6
      refine (show dT P x = _ from h6).trans ?_
      congr 1
      ext i j
      change eval _ (pderiv j (C (h : ℂ) * A i)) = (h : ℂ) * eval _ (pderiv j (A i))
      rw [Derivation.leibniz]; simp
    rw [h5, h4, hA1, show evm Jp x = Jac f x from rfl, mul_sub, mul_one] at h3
    rw [eq_sub_iff_add_eq] at h3
    rw [← h3]
    have h7 : (diagonal (fun i => 1 + (k : ℂ) * d i) : Matrix (Fin n) (Fin n) ℂ) = (h : ℂ) • (k : ℂ) • (diagonal fun i => (h : ℂ)⁻¹ * d i) + 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp; field_simp; ring
      · simp [hij]
    rw [h7, add_mul, one_mul]
  refine ⟨hfix, hdet, hmain, ?_⟩
  let Ju : (Matrix (Fin n) (Fin n) ℂ)ˣ := Matrix.nonsingInvUnit _ hdet
  have h8 : dT T x = Ju⁻¹.val * diagonal (fun i => 1 + (k : ℂ) * d i) * Ju.val := by
    rw [mul_assoc]
    change _ = Ju⁻¹.val * (_ * Jac f x)
    rw [← hmain, ← mul_assoc, show Ju⁻¹.val * Jac f x = 1 from Ju.inv_mul, one_mul]
  rw [h8]
  exact (Matrix.charpoly_units_conj' Ju _).trans (Matrix.charpoly_diagonal _)

/-- the derivative of the system of the Dunkl operators at a fixed point on no mirror is `kh + 1` times the identity, `k = m + 1` -/
theorem dunkl_regular [Fintype W] {α : W → Fin n → ℂ} {vt : (Fin n → ℂ) →ₗ[ℂ] MvPolynomial (Fin n) ℂ} (S : Setting W f d θ ds last h) (hW : RealW W) (hα : IsRoots α) (m : ℕ)
    (H : IsVt α ((((m + 1 : ℕ) : ℂ) * h + 1) / h) ((m + 1) * h + 1) vt) {x : Fin n → ℂ} (hx : x ∈ FixT (Tv vt)) (hreg : ∀ r : W, IsRefl r → mat r *ᵥ x ≠ x) :
    dT (Tv vt) x = ((((m + 1 : ℕ) : ℂ) * h + 1)) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  classical
  have hh : (h : ℂ) ≠ 0 := by exact_mod_cast S.h_pos.ne'
  have heq := Tv_equiv hW H
  have h0 : Tv vt last ≠ 0 := fun h0 => by
    have e2 : (Pi.single last 1 : Fin n → ℂ) = 0 := H.inj (by rw [map_zero]; exact h0)
    have := congrFun e2 last
    simp at this
  have hD : ∀ s, DunklZero α (((m + 1) * h + 1 : ℕ) / h) (Tv vt s) := fun s => by
    have := H.dunkl (Pi.single s 1)
    rw [show (((m + 1) * h + 1 : ℕ) : ℂ) = ((m + 1 : ℕ) : ℂ) * h + 1 by push_cast; ring]; exact this
  obtain ⟨g, hg⟩ := quot_ex hW hα heq
  have hS := sum_h hW hα heq hh (N := (m + 1) * h + 1) (by omega) (fun s => H.hom _) hD h0
  rw [dT_eq hW hα heq hD hg x]
  have h2 : ∑ r ∈ Rs W, eval x (g r) • (1 - mat r) = ∑ r ∈ Rs W, (1 - mat r) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr1 := mem_Rs.mp hr
    have h4 : α r ⬝ᵥ Pm (Tv vt) x = (α r ⬝ᵥ x) * eval x (g r) := by
      rw [← lf1_eval (α r) x, ← map_mul, ← hg r hr1, map_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [map_mul, eval_C]; rfl
    rw [show Pm (Tv vt) x = x from hx] at h4
    rw [mul_left_cancel₀ (root_ne hα hr1 (hreg r hr1)) ((mul_one _).trans h4 : _ * 1 = _ * eval x (g r)).symm, one_smul]
  rw [h2, hS, smul_smul]
  congr 1
  push_cast; field_simp

end main

end StrongParking.NewFields
