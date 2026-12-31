/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.ParkingSpace.Discriminant
public import Library.Sieving.CyclicSieving

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Lemma 5.1 and Lemma 5.2 (the second part) of "The Strong Parking Conjecture for reflection groups".

Objects. The setting is that of the paper: W, basic invariants f of the degrees d_1 <= ... <= d_n = h, pi = (f_1, ..., f_n), and U(s) = M(s) M_1(s)^{-1}. The roots of s with multiplicity (Rm) are the zeros of the monic polynomial det(U(s) + X) of X. IsRts(s, t) says that t = (t_1, ..., t_n) is the list of the roots. IsLL(Lambda) says that Lambda_i(s) is the elementary symmetric function of degree i of the roots of s, for i = 1, ..., n. HasT(s, t) says that there is an invertible matrix Q with U(s) Q = Q diag(-t_1, ..., -t_n), so -U(s) is diagonalizable with the eigenvalues t_i. esv(t) is the vector of the elementary symmetric functions e_1(t), ..., e_n(t). l * s is the vector (l^{d_i} s_i).

rm_char. det(U(s) + X) = det(X - (-U(s))).
HasT.isRts. -U(s) is conjugate to diag(t), so its characteristic polynomial is prod (X - t_i), and its roots are the t_i.
HasT.esv_eq. Both sides are the elementary symmetric functions of the roots of s.
hasT_ex. In the internal data of the group (Setting.dat) U(s) is conjugate to a matrix that is diagonalizable at each point s (CDat.eigC).
HasT.shift. U(s + a e_n) = U(s) + a, so the same Q diagonalizes it, with the eigenvalues -(t_i - a).
HasT.scale. U(l * s) = l^h S_l U(s) S_l^{-1} with S_l = diag(l^{d_i}), so S_l Q diagonalizes it, with the eigenvalues -l^h t_i.
ll_exists. The entries of U are polynomials in s. By Vieta's formulas the elementary symmetric function of degree i of the roots is (-1)^i times the coefficient of X^{n-i} in the characteristic polynomial of -U(s), so it is a polynomial in s. Two polynomials with the same values are equal.
wh_of_scale. Take l = 2. The coefficient of the monomial s^m in p(2 * s) is 2^{wt(m)} p_m, and in 2^N p it is 2^N p_m. So wt(m) = N if p_m is not 0.
esymm_scale. Each product of k variables is multiplied by a^k.
esv_zero_imp. If all e_i(t) are 0, then prod (X - t_i) = X^n; put X = t_i to get t_i^n = 0.
inv_facts. These are standard properties of basic invariants: C[x] is integral over C[f] (each x_i is a zero of prod over w in W of (X - x_i(w x))) and finitely generated, so finite; the map pi is surjective; pi(0) = 0; and the degrees are positive.

ll_fin and ll_finmap. ll_weight: by HasT.scale the roots of l * s are l^h t_i, so Lambda_i(l * s) = l^{ih} Lambda_i(s) by esymm_scale, and Lambda_i is weighted homogeneous of the weight ih by wh_of_scale. ll_zero: if Lambda(pi(x)) = 0, then all roots of pi(x) are 0 by esv_zero_imp, and U(pi(x)) = 0 by hasT_ex. By the formula of the paper the map Theta_1(x) = -h E(x) U(pi(x)) e_n is then 0 at x, and 0 is the only zero of this map (CDat.Th_zero). So x = 0. Since pi is surjective, Lambda(s) = 0 implies s = 0. Conversely Lambda(0) = 0, because the weights are positive. A polynomial map with weighted homogeneous components of positive weights and with 0 as the only common zero is finite (fin_of_weighted): the polynomials of bounded weight are generated over C[Lambda] by finitely many polynomials.
lemma_finite. Lambda is finite by ll_finmap, pi is finite by inv_facts, and a composition of finite maps is finite. The weights and the zeros are above.

Apsi_sum and Apsi_add. A_psi(s) = -psi(-U(s)) e_n is linear in psi, and for psi = X^m it is -(-1)^m U(s)^m e_n = A_m(s).
deriv_curve. This is the chain rule for the polynomial p and the curve gamma.

lemma_speed_two. B is the field with B_i(e_1(t), ..., e_n(t)) = sum_j t_j^m d e_i/d t_j: the speed of the elementary symmetric functions if each t_j has the speed t_j^m. We must show dLambda_s A_m(s) = B(Lambda(s)). For a polynomial phi let P_phi be the polynomial with P_phi(esv(t)) = sum_j phi(t_j).

Step 1 (newton_kill): if the derivative of each P_phi at the point y in the direction v is 0, then v = 0. By Newton's identities k e_k = sum over a < k of (-1)^{k+1+a} e_a p_{k-a}, with p_i the power sums. By induction on k the derivative of e_k, which is the coordinate v_k, is 0.

Step 2 (de_ps): the derivative of the function s -> sum_j phi(t_j(s)) at s in the direction A_m(s) is sum_j phi'(t_j) t_j^m. For m = 0: A_0 = -e_n, and by HasT.shift the roots of s + a e_n are t_j - a, so the derivative in the direction e_n is -sum_j phi'(t_j). For m >= 1: by HasT.scale the roots of l * s are l^h t_j. The derivative at l = 1 is the derivative in the direction of the Euler field E = (d_i s_i), and it is h sum_j phi'(t_j) t_j. The function is also the trace of phi(-U(s)). The formula for the derivatives of the traces of the powers of U (CDat.tz_field) gives, for m = M + 1, the derivative in the direction (-1)^M h A_{M+1}(s) - E(s): it is h ((-1)^M sum_j phi'(t_j) t_j^{M+1} - sum_j phi'(t_j) t_j). Add the derivative in the direction E and divide by (-1)^M h. This is the claim.

Step 3: put y = Lambda(s). By the chain rule the derivative of P_phi at y in the direction dLambda_s A_m(s) is the derivative of Step 2, sum_j phi'(t_j) t_j^m. The derivative of P_phi at y in the direction B(y) is the same number, by the definition of B. So P_phi has the derivative 0 in the direction dLambda_s A_m(s) - B(y), for each phi, and this vector is 0 by Step 1.

=== STATEMENTS
* rm_char : For each s in C^n: det(U(s) + X) = the characteristic polynomial of -U(s), as polynomials in X.
  Reader verdict: FAITHFUL
* HasT.isRts : If -U(s) is diagonalizable with the eigenvalues t_1, ..., t_n (there is an invertible Q with U(s) Q = Q diag(-t_i)), then t_1, ..., t_n are the roots of s with multiplicity.
  Reader verdict: FAITHFUL
* HasT.esv_eq : Let Lambda be polynomials such that Lambda_i(s) is the elementary symmetric function of degree i of the roots of s for all s and i = 1, ..., n. If t_1, ..., t_n are the roots of s with multiplicity, then (e_1(t), ..., e_n(t)) = Lambda(s).
  Reader verdict: FAITHFUL
* hasT_ex : In the setting of the paper with its pencil: for each s in C^n there is t in C^n such that -U(s) is diagonalizable with the eigenvalues t_1, ..., t_n.
  Reader verdict: FAITHFUL
* HasT.shift : In the setting of the paper with its pencil: if -U(s) is diagonalizable with the eigenvalues t_i, then for each complex a the matrix -U(s + a e_n) is diagonalizable with the eigenvalues t_i - a.
  Reader verdict: FAITHFUL
* HasT.scale : In the setting of the paper with its pencil: if -U(s) is diagonalizable with the eigenvalues t_i and l is a complex number that is not 0, then -U(l * s) is diagonalizable with the eigenvalues l^h t_i, where l * s = (l^{d_i} s_i).
  Reader verdict: FAITHFUL
* ll_exists : In the setting of the paper with its pencil there is exactly one family Lambda = (Lambda_1, ..., Lambda_n) of polynomials such that Lambda_i(s) is the elementary symmetric function of degree i of the roots of s, for all s and i.
  Reader verdict: FAITHFUL
* wh_of_scale : Let d be natural numbers (d_1, ..., d_n), N a natural number and p a polynomial with p(l * s) = l^N p(s) for all complex l not 0 and all s, where l * s = (l^{d_i} s_i). Then p is weighted homogeneous of the weight N for the weights d_i.
  Reader verdict: FAITHFUL
* esymm_scale : For t in C^n, a complex number a and a natural number k: e_k(a t_1, ..., a t_n) = a^k e_k(t_1, ..., t_n).
  Reader verdict: FAITHFUL
* esv_zero_imp : If t in C^n and e_1(t) = ... = e_n(t) = 0, then t = 0.
  Reader verdict: FAITHFUL
* inv_facts : In the setting of the paper: the ring C[x_1, ..., x_n] is a finite module over C[f_1, ..., f_n]; for each s in C^n there is x with pi(x) = s; pi(0) = 0; and all degrees d_i are positive.
  Reader verdict: FAITHFUL
* ll_finmap : In the setting of the paper with its pencil, let Lambda be the polynomials of ll_exists. Then C[s] is a finite module over the ring C[Lambda_1, ..., Lambda_n].
  Reader verdict: FAITHFUL
* ll_fin : In the setting of the paper with its pencil, let Lambda be the polynomials of ll_exists. Then Lambda(s) = 0 if and only if s = 0, and C[s] is a finite module over C[Lambda_1, ..., Lambda_n].
  Reader verdict: FAITHFUL
* lemma_finite : In the setting of the paper with its pencil, let Lambda be the polynomials of ll_exists and F_i = Lambda_i(f_1, ..., f_n). Then Lambda and F are finite polynomial maps; Lambda_i is weighted homogeneous of the weight i h for the weights d_1, ..., d_n (i = 1, ..., n); Lambda(s) = 0 if and only if s = 0; and F(x) = 0 if and only if x = 0.
  Reader verdict: FAITHFUL
* Apsi_sum : For a polynomial psi = sum a_m X^m and s in C^n: A_psi(s) = sum a_m A_m(s), where A_psi(s) = -psi(-U(s)) e_n and A_m(s) = (-1)^(m+1) U(s)^m e_n. (No hypothesis on the matrices M_0, M_1 is needed.)
  Reader verdict: FAITHFUL
* Apsi_add : For polynomials phi, psi and s in C^n: A_(phi + psi)(s) = A_phi(s) + A_psi(s).
  Reader verdict: FAITHFUL
* deriv_curve : Let p be a polynomial on C^n and gamma : C -> C^n a map with the derivative gamma' at the point a. Then l -> p(gamma(l)) has at a the derivative of p at gamma(a) in the direction gamma'.
  Reader verdict: FAITHFUL
* lemma_speed_two : In the setting of the paper with its pencil, let Lambda be the polynomials of ll_exists, m a natural number (0 is allowed), and B polynomials with B_i(e_1(t), ..., e_n(t)) = sum over j of t_j^m times the derivative of e_i with respect to t_j, for all t in C^n and i. Then for each s in C^n the Jacobian matrix of Lambda at s maps the vector A_m(s) = (-1)^(m+1) U(s)^m e_n to B(Lambda(s)).
  Reader verdict: FAITHFUL
-/

/-! # The speed of the roots along a line

-/

set_option linter.unusedSectionVars false

set_option linter.style.haveILetI false

set_option linter.deprecated false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder

namespace ComplexParking

namespace Printed

open NCL NCL.CRG NCL.CRG.Rp ComplexParking.WellGen

open ComplexParking.WBez (Fl mem_Fl wt Fl_ex)

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}

variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}

/-- the roots of the point `s` with multiplicity: the zeros of the monic polynomial `det(U(s) + t)` of `t` -/
noncomputable def Rm (last : Fin n) (M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) (s : Fin n → ℂ) : Multiset ℂ :=
  ((Um last M0 M1 s).map Polynomial.C + (Polynomial.X : Polynomial ℂ) • 1).det.roots

/-- `t_1, ..., t_n` are the roots of `s` with multiplicity -/
def IsRts (last : Fin n) (M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) (s t : Fin n → ℂ) : Prop := (Finset.univ.val.map t : Multiset ℂ) = Rm last M0 M1 s

/-- `Λ_i(s)` is the elementary symmetric function of the degree `i` in the roots of `s` -/
def IsLL (last : Fin n) (M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) (Λ : Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ s i, eval s (Λ i) = (Rm last M0 M1 s).esymm (i + 1)

/-- `-U(s)` is diagonal with the entries `t_i` in some basis -/
def HasT (last : Fin n) (M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) (s t : Fin n → ℂ) : Prop :=
  ∃ Q : Matrix (Fin n) (Fin n) ℂ, IsUnit Q.det ∧ Um last M0 M1 s * Q = Q * diagonal fun i => -(t i)

theorem rm_char (s : Fin n → ℂ) : ((Um last M0 M1 s).map Polynomial.C + (Polynomial.X : Polynomial ℂ) • 1).det = (-(Um last M0 M1 s)).charpoly := by
  rw [Matrix.charpoly, Matrix.charmatrix]
  congr 1
  ext i j : 2
  simp [Matrix.scalar_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, add_comm]

theorem HasT.charp {s t : Fin n → ℂ} (H : HasT last M0 M1 s t) : (-(Um last M0 M1 s)).charpoly = ∏ i, (Polynomial.X - Polynomial.C (t i)) := by
  obtain ⟨Q, hQ, h1⟩ := H
  let Qu : (Matrix (Fin n) (Fin n) ℂ)ˣ := Matrix.nonsingInvUnit Q hQ
  have h2 : -(Um last M0 M1 s) = Qu.val * diagonal t * Qu⁻¹.val := by
    rw [Units.eq_mul_inv_iff_mul_eq]
    change -(Um last M0 M1 s) * Q = Q * diagonal t
    rw [neg_mul, h1, ← mul_neg]
    congr 1
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [h2, Matrix.coe_units_inv, Matrix.charpoly_units_conj, Matrix.charpoly_diagonal]

theorem HasT.isRts {s t : Fin n → ℂ} (H : HasT last M0 M1 s t) : IsRts last M0 M1 s t := by
  rw [IsRts, Rm, rm_char, H.charp]
  have := Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map t : Multiset ℂ)
  rw [Multiset.map_map] at this
  exact this.symm

theorem HasT.esv_eq {Λ : Fin n → MvPolynomial (Fin n) ℂ} (hΛ : IsLL last M0 M1 Λ) {s t : Fin n → ℂ} (H : IsRts last M0 M1 s t) : esv t = Pm Λ s := by
  funext i
  rw [Pm, hΛ s i, ← H]
  exact MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin n) ℂ (i + 1) t

/-- `-U(s)` is diagonalizable for every point `s` -/
theorem hasT_ex (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) (s : Fin n → ℂ) : ∃ t, HasT last M0 M1 s t := by
  haveI := S.fin.finite
  haveI := Fintype.ofFinite W
  obtain ⟨D, μ, hμ, rfl, rfl, rfl, rfl, hR, h6, h7, h8⟩ := S.dat
  obtain ⟨Q, m, hQ, h1⟩ := D.eigC s
  refine ⟨fun i => -(m i), D.eta s * Q, by rw [det_mul]; exact (D.det_eta_unit s).mul hQ, ?_⟩
  simp only [neg_neg]
  rw [Um_eq hμ h6 h7 hM, Um_conj, mul_assoc, ← mul_assoc _ (D.eta s) Q, Matrix.nonsing_inv_mul _ (D.det_eta_unit s), one_mul, mul_assoc, h1, mul_assoc]

theorem HasT.shift (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {s t : Fin n → ℂ} (H : HasT last M0 M1 s t) (a : ℂ) : HasT last M0 M1 (s + a • en last) (fun i => t i - a) := by
  obtain ⟨Q, hQ, h1⟩ := H
  refine ⟨Q, hQ, ?_⟩
  have h2 := (lemma_linear S hM).2.2.2.2.1 s a
  rw [h2, add_mul, h1, smul_mul_assoc, one_mul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, mul_diagonal, smul_eq_mul]; ring

theorem HasT.scale (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {s t : Fin n → ℂ} (H : HasT last M0 M1 s t) {l : ℂ} (hl : l ≠ 0) :
    HasT last M0 M1 (wsc d l s) (fun i => l ^ h * t i) := by
  obtain ⟨Q, hQ, h1⟩ := H
  have hSl : IsUnit (Sl d l).det := by
    rw [Sl, det_diagonal]; exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ hl)
  refine ⟨Sl d l * Q, by rw [det_mul]; exact hSl.mul hQ, ?_⟩
  rw [(lemma_linear S hM).2.2.2.2.2.2.2.1 l hl s, smul_mul_assoc, mul_assoc, ← mul_assoc _ (Sl d l) Q, Matrix.nonsing_inv_mul _ hSl, one_mul, mul_assoc, h1, ← mul_assoc, ← mul_smul_comm]
  congr 1
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- the functions `Λ_i` are polynomials -/
theorem ll_exists (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) : ∃! Λ : Fin n → MvPolynomial (Fin n) ℂ, IsLL last M0 M1 Λ := by
  obtain ⟨Up, hUp⟩ := (lemma_linear S hM).2.2.1
  have h1 : ∀ (s : Fin n → ℂ) (i : Fin n), eval s (C ((-1) ^ ((i : ℕ) + 1)) * (-Up).charpoly.coeff (n - (i + 1))) = (Rm last M0 M1 s).esymm (i + 1) := by
    intro s i
    obtain ⟨t, H⟩ := hasT_ex S hM s
    have h2 : (-(Um last M0 M1 s)).charpoly.coeff (n - (i + 1)) = eval s ((-Up).charpoly.coeff (n - (i + 1))) := by
      have h3 : -(Um last M0 M1 s) = (eval s).mapMatrix (-Up) := by rw [map_neg, hUp]; rfl
      rw [h3, RingHom.mapMatrix_apply, Matrix.charpoly_map, Polynomial.coeff_map]
    have hc : Multiset.card (Finset.univ.val.map t : Multiset ℂ) = n := by simp
    have hi := i.2
    have h4 := Multiset.prod_X_sub_C_coeff (Finset.univ.val.map t : Multiset ℂ) (k := n - (i + 1)) (by rw [hc]; omega)
    rw [hc, show n - (n - ((i : ℕ) + 1)) = i + 1 by omega, Multiset.map_map] at h4
    have h5 : (-(Um last M0 M1 s)).charpoly.coeff (n - (i + 1)) = (-1) ^ ((i : ℕ) + 1) * (Finset.univ.val.map t : Multiset ℂ).esymm (i + 1) := by rw [H.charp]; exact h4
    rw [map_mul, eval_C, ← h2, h5, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    rw [show (Finset.univ.val.map t : Multiset ℂ) = Rm last M0 M1 s from H.isRts]
  exact ⟨fun i => C ((-1) ^ ((i : ℕ) + 1)) * (-Up).charpoly.coeff (n - (i + 1)), h1, fun Λ hΛ => funext fun i => pext fun s => by rw [hΛ s i, h1 s i]⟩

/-! ## Weights -/
/-- a polynomial that scales with the exponent `N` is weighted homogeneous of the weight `N` -/
theorem wh_of_scale {d : Fin n → ℕ} {N : ℕ} {p : MvPolynomial (Fin n) ℂ} (H : ∀ l : ℂ, l ≠ 0 → ∀ s, eval (wsc d l s) p = l ^ N * eval s p) : p.IsWeightedHomogeneous d N := by
  classical
  intro m hm
  let p' : MvPolynomial (Fin n) ℂ := ∑ k ∈ p.support, monomial k ((2 : ℂ) ^ wt d k * p.coeff k)
  have h1 : p' = C ((2 : ℂ) ^ N) * p := pext fun s => by
    rw [map_mul, eval_C, ← H 2 two_ne_zero s, map_sum, eval_eq' (wsc d 2 s)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _]
    simp only [wsc, mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
    rw [wt]; ring
  have h2 := congrArg (fun q : MvPolynomial (Fin n) ℂ => q.coeff m) h1
  simp only [p'] at h2
  rw [coeff_C_mul, coeff_sum, Finset.sum_eq_single m] at h2
  · rw [coeff_monomial, if_pos rfl] at h2
    have h3 := mul_right_cancel₀ hm h2
    rw [ComplexParking.WBez.wt_eq]
    have h4 : (2 : ℝ) ^ wt d m = 2 ^ N := by exact_mod_cast h3
    exact pow_right_injective₀ (a := (2 : ℝ)) (by norm_num) (by norm_num) h4
  · intro b _ hb; rw [coeff_monomial, if_neg hb]
  · intro hb; exact absurd (mem_support_iff.mpr hm) hb

theorem esymm_scale (t : Fin n → ℂ) (a : ℂ) (k : ℕ) : eval (fun i => a * t i) (esymm (Fin n) ℂ k) = a ^ k * eval t (esymm (Fin n) ℂ k) := by
  simp only [esymm, map_sum, map_prod, eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hs).2]

theorem esv_zero_imp {t : Fin n → ℂ} (h : esv t = 0) : t = 0 := by
  have h1 : ∏ i, (Polynomial.X - Polynomial.C (t i)) = Polynomial.X ^ n := by
    have h2 : (Finset.univ.val.map t : Multiset ℂ).map (fun a => Polynomial.X - Polynomial.C a) = Finset.univ.val.map fun i => Polynomial.X - Polynomial.C (t i) := by rw [Multiset.map_map]; rfl
    have h3 : (∏ i, (Polynomial.X - Polynomial.C (t i))) = ((Finset.univ.val.map t : Multiset ℂ).map (fun a => Polynomial.X - Polynomial.C a)).prod := by rw [h2]; rfl
    have hc : Multiset.card (Finset.univ.val.map t : Multiset ℂ) = n := by simp
    rw [h3, Multiset.prod_X_sub_X_eq_sum_esymm, hc, Finset.sum_range_succ', Finset.sum_eq_zero]
    · simp
    · intro k hk
      have h4 := congrFun h ⟨k, Finset.mem_range.mp hk⟩
      have h5 : (Finset.univ.val.map t : Multiset ℂ).esymm (k + 1) = 0 := by
        rw [← MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin n) ℂ (k + 1) t]; exact h4
      rw [h5]; simp
  funext i
  have h2 := congrArg (Polynomial.eval (t i)) h1
  rw [Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp), Polynomial.eval_pow, Polynomial.eval_X] at h2
  exact eq_zero_of_pow_eq_zero h2.symm

/-- weighted homogeneous polynomials of positive weights with the only common zero 0 give a finite map -/
theorem fin_of_weighted {d e : Fin n → ℕ} (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i) {G : Fin n → MvPolynomial (Fin n) ℂ} (hG : ∀ i, (G i).IsWeightedHomogeneous d (e i))
    (h0 : ∀ s, Pm G s = 0 → s = 0) : IsFinMap G := by
  obtain ⟨κ, _, a, ha⟩ := ComplexParking.WBez.filt (d := d) (e := e) hd he G (fun _ => 0)
    (fun t m hm => by rw [← ComplexParking.WBez.wt_eq]; exact hG t (mem_support_iff.mp hm)) (fun t => Submodule.zero_mem _) (fun x hx => h0 x (funext hx))
  have h1 : ∀ g, ∃ c : κ → MvPolynomial (Fin n) ℂ, g = ∑ k, (aeval G) (c k) * a k := by
    intro g
    obtain ⟨N, hN⟩ := Fl_ex d g
    obtain ⟨c, -, hc⟩ := ha N g hN
    simp only [sub_zero] at hc; exact ⟨c, hc⟩
  exact NCBez.finite_of_filt (aeval G) a h1

theorem fin_of_inv [Fintype W] (D : CDat (Fin n) W) : (aeval D.p : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom.Finite := by
  refine RingHom.IsIntegral.to_finite D.integral ?_
  have h1 : ((aeval D.p : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom.comp (algebraMap ℂ _)).FiniteType := by
    have : (aeval D.p : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom.comp (algebraMap ℂ _) = algebraMap ℂ (MvPolynomial (Fin n) ℂ) := by ext; simp
    rw [this]; exact RingHom.finiteType_algebraMap.mpr inferInstance
  exact RingHom.FiniteType.of_comp_finiteType h1

theorem fin_comp {G H : Fin n → MvPolynomial (Fin n) ℂ} (hG : IsFinMap G) (hH : IsFinMap H) : IsFinMap (fun i => aeval H (G i)) := by
  have h1 : (aeval (fun i => aeval H (G i)) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ) = (aeval H).comp (aeval G) := by
    ext i : 1; simp
  rw [IsFinMap, h1]
  exact RingHom.Finite.comp hH hG

theorem ll_weight (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {Λ : Fin n → MvPolynomial (Fin n) ℂ} (hΛ : IsLL last M0 M1 Λ) (i : Fin n) :
    (Λ i).IsWeightedHomogeneous d ((i + 1) * h) := by
  refine wh_of_scale fun l hl s => ?_
  obtain ⟨t, H⟩ := hasT_ex S hM s
  have h1 := congrFun (HasT.esv_eq hΛ (H.scale S hM hl).isRts) i
  have h2 := congrFun (HasT.esv_eq hΛ H.isRts) i
  have h3 : esv (fun i => l ^ h * t i) i = l ^ ((i + 1) * h) * esv t i := by
    simp only [esv]; rw [esymm_scale, ← pow_mul, mul_comm h]
  rw [h1, h2] at h3
  exact h3

theorem ll_zero (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {Λ : Fin n → MvPolynomial (Fin n) ℂ} (hΛ : IsLL last M0 M1 Λ) (x : Fin n → ℂ) (hx : Pm Λ (Pm f x) = 0) : x = 0 := by
  obtain ⟨t, H⟩ := hasT_ex S hM (Pm f x)
  have h1 := HasT.esv_eq hΛ H.isRts
  rw [hx] at h1
  have h2 := esv_zero_imp h1
  obtain ⟨Q, hQ, h3⟩ := H
  have h4 : (diagonal fun i => -(t i)) = 0 := by rw [h2]; ext i j; simp [diagonal_apply]
  rw [h4, mul_zero] at h3
  have h5 : Um last M0 M1 (Pm f x) = 0 := by
    have := congrArg (· * Q⁻¹) h3
    simpa only [mul_assoc, Matrix.mul_nonsing_inv _ hQ, mul_one, zero_mul] using this
  haveI := S.fin.finite
  haveI := Fintype.ofFinite W
  obtain ⟨D, μ, hμ, rfl, rfl, rfl, rfl, hR, h6, h7, h8⟩ := S.dat
  have h6' := Theta_eq hμ h6 h7 hM 1 x
  rw [Theta, h5, zero_pow one_ne_zero, mul_zero, zero_mulVec, smul_zero] at h6'
  exact D.Th_zero 1 x ((smul_eq_zero.mp h6'.symm).resolve_left (by norm_num))

theorem wh_zero {d : Fin n → ℕ} {p : MvPolynomial (Fin n) ℂ} {N : ℕ} (hp : p.IsWeightedHomogeneous d N) (hN : 0 < N) : eval 0 p = 0 := by
  have h1 : eval 0 p = p.coeff 0 := by rw [← constantCoeff_eq, ← eval_zero]
  rw [h1]; by_contra h9
  have := hp h9
  simp at this; omega

theorem inv_facts (S : Setting W f d θ ds last h) : IsFinMap f ∧ (∀ s, ∃ x, Pm f x = s) ∧ Pm f 0 = 0 ∧ ∀ i, 0 < d i := by
  haveI := S.fin.finite
  haveI := Fintype.ofFinite W
  obtain ⟨D, μ, hμ, rfl, rfl, rfl, rfl, hR, h6, h7, h8⟩ := S.dat
  exact ⟨fin_of_inv D, D.P_surj, D.P_zero, fun i => by have := D.d_ge i; omega⟩

/-- the map `F = Λ ∘ π` -/
noncomputable def Ff (f Λ : Fin n → MvPolynomial (Fin n) ℂ) : Fin n → MvPolynomial (Fin n) ℂ := fun i => aeval f (Λ i)

theorem Ff_eval (f Λ : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) : Pm (Ff f Λ) x = Pm Λ (Pm f x) := funext fun i => NCL.eval_aeval f (Λ i) x

theorem ll_zero' (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {Λ : Fin n → MvPolynomial (Fin n) ℂ} (hΛ : IsLL last M0 M1 Λ) (s : Fin n → ℂ) (h1 : Pm Λ s = 0) : s = 0 := by
  obtain ⟨hf, hs, hf0, hd⟩ := inv_facts S
  obtain ⟨x, rfl⟩ := hs s
  rw [ll_zero S hM hΛ x h1, hf0]

theorem ll_at_zero (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {Λ : Fin n → MvPolynomial (Fin n) ℂ} (hΛ : IsLL last M0 M1 Λ) : Pm Λ 0 = 0 := by
  funext i
  have h1 : 0 < ((i : ℕ) + 1) * h := Nat.mul_pos (Nat.succ_pos _) S.h_pos
  have h2 := wh_zero (ll_weight S hM hΛ i) h1
  exact h2

theorem ll_finmap (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {Λ : Fin n → MvPolynomial (Fin n) ℂ} (hΛ : IsLL last M0 M1 Λ) : IsFinMap Λ := by
  have hd := (inv_facts S).2.2.2
  let e : Fin n → ℕ := fun i => ((i : ℕ) + 1) * h
  have he : ∀ i, 0 < e i := fun i => Nat.mul_pos (Nat.succ_pos _) S.h_pos
  have hwt : ∀ i, (Λ i).IsWeightedHomogeneous d (e i) := ll_weight S hM hΛ
  exact fin_of_weighted hd he hwt (ll_zero' S hM hΛ)

theorem ll_fin (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {Λ : Fin n → MvPolynomial (Fin n) ℂ} (hΛ : IsLL last M0 M1 Λ) : (∀ s, Pm Λ s = 0 ↔ s = 0) ∧ IsFinMap Λ :=
  ⟨fun s => ⟨ll_zero' S hM hΛ s, fun h2 => by rw [h2]; exact ll_at_zero S hM hΛ⟩, ll_finmap S hM hΛ⟩

/-- **Lemma 5.1.** `Λ` and `F = Λ ∘ π` are finite polynomial maps, `Λ_i` is weighted homogeneous of the weight `i h`, and 0 is the only zero of `Λ` and of `F`. -/
theorem lemma_finite (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {Λ : Fin n → MvPolynomial (Fin n) ℂ} (hΛ : IsLL last M0 M1 Λ) :
    (IsFinMap Λ ∧ IsFinMap (Ff f Λ)) ∧ (∀ i : Fin n, (Λ i).IsWeightedHomogeneous d (((i : ℕ) + 1) * h)) ∧ (∀ s, Pm Λ s = 0 ↔ s = 0) ∧ ∀ x, Pm (Ff f Λ) x = 0 ↔ x = 0 := by
  have h1 := ll_fin S hM hΛ
  have h2 := inv_facts S
  refine ⟨⟨h1.2, fin_comp h1.2 h2.1⟩, ll_weight S hM hΛ, h1.1, fun x => ?_⟩
  rw [Ff_eval]
  exact ⟨ll_zero S hM hΛ x, fun h3 => by rw [h3, h2.2.2.1]; exact (h1.1 0).mpr rfl⟩

/-! ## Lemma 5.2 (2) -/
/-- the field `A_m(s) = (-1)^(m+1) U(s)^m e_n` -/
noncomputable def Am (last : Fin n) (M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) (m : ℕ) (s : Fin n → ℂ) : Fin n → ℂ := (-1 : ℂ) ^ (m + 1) • (Um last M0 M1 s ^ m *ᵥ en last)

/-- the field `A_ψ(s) = -ψ(-U(s)) e_n` -/
noncomputable def Apsi (last : Fin n) (M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) (ψ : Polynomial ℂ) (s : Fin n → ℂ) : Fin n → ℂ :=
  -(Polynomial.aeval (-(Um last M0 M1 s)) ψ *ᵥ en last)

theorem Apsi_sum (ψ : Polynomial ℂ) (s : Fin n → ℂ) : Apsi last M0 M1 ψ s = ψ.sum fun m a => a • Am last M0 M1 m s := by
  rw [Apsi, Polynomial.aeval_eq_sum_range, Polynomial.sum_over_range ψ (f := fun m a => a • Am last M0 M1 m s) (fun k => zero_smul _ _), Matrix.sum_mulVec, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Am, neg_pow, smul_mulVec, ← smul_neg]
  congr 1
  rw [pow_succ, mul_neg_one, neg_smul, neg_inj]
  rw [show ((-1 : Matrix (Fin n) (Fin n) ℂ) ^ k) = ((-1 : ℂ) ^ k) • 1 by rw [← neg_one_smul ℂ (1 : Matrix (Fin n) (Fin n) ℂ), smul_pow, one_pow], smul_mul_assoc, one_mul, smul_mulVec]

theorem Apsi_add (φ ψ : Polynomial ℂ) (s : Fin n → ℂ) : Apsi last M0 M1 (φ + ψ) s = Apsi last M0 M1 φ s + Apsi last M0 M1 ψ s := by
  rw [Apsi, map_add, add_mulVec, neg_add]; rfl

theorem deriv_curve (p : MvPolynomial (Fin n) ℂ) {γ : ℂ → Fin n → ℂ} {γ' : Fin n → ℂ} {a : ℂ} (H : HasDerivAt γ γ' a) : HasDerivAt (fun l => eval (γ l) p) (de (γ a) γ' p) a := by
  have h1 := (NCL.hasStrictFDerivAt_eval p (γ a)).hasFDerivAt.comp_hasDerivAt a H
  refine h1.congr_deriv ?_
  simp [de, NCL.Dat.grad]

theorem de_add' (z ξ ξ' : Fin n → ℂ) (p : MvPolynomial (Fin n) ℂ) : de z (ξ + ξ') p = de z ξ p + de z ξ' p := by
  simp only [de, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem de_smul' (z ξ : Fin n → ℂ) (a : ℂ) (p : MvPolynomial (Fin n) ℂ) : de z (a • ξ) p = a * de z ξ p := by
  simp only [de, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- a vector that is killed by the differentials of all power sums is 0 (Newton's identities) -/
theorem newton_kill (y v : Fin n → ℂ) (H : ∀ φ : Polynomial ℂ, de y v (PS n φ) = 0) : v = 0 := by
  choose E hE using fun k => sym_ex (esymm_isSymmetric (Fin n) ℂ k)
  have hEv : ∀ k t, eval (esv t) (E k) = eval t (esymm (Fin n) ℂ k) := fun k t => by rw [← eval_sym, hE]
  have hX : ∀ i : Fin n, E (i + 1) = X i := fun i => pext_esv fun t => by rw [hEv, eval_X]; rfl
  have hPS : ∀ k t, eval (esv t) (PS n (Polynomial.X ^ k)) = eval t (MvPolynomial.psum (Fin n) ℂ k) := fun k t => by rw [eval_PS]; simp [MvPolynomial.psum]
  have hN : ∀ k : ℕ, C (k : ℂ) * E k = C ((-1) ^ (k + 1)) * ∑ a ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun a => a.1 < k), C ((-1) ^ a.1) * (E a.1 * PS n (Polynomial.X ^ a.2)) := fun k => pext_esv fun t => by
    have h1 := congrArg (eval t) (mul_esymm_eq_sum (Fin n) ℂ k)
    simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum] at h1
    simp only [map_mul, eval_C, map_sum, hEv, hPS, h1, mul_assoc]
  have dadd : ∀ {ι : Type} (S : Finset ι) (g : ι → MvPolynomial (Fin n) ℂ), de y v (∑ i ∈ S, g i) = ∑ i ∈ S, de y v (g i) := by
    intro ι S g; simp only [de, map_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  have dC : ∀ (a : ℂ) g, de y v (C a * g) = a * de y v g := by
    intro a g; simp only [de, pderiv_C_mul, map_mul, eval_C, Finset.mul_sum, mul_assoc]
  have dmul : ∀ g g', de y v (g * g') = de y v g * eval y g' + eval y g * de y v g' := by
    intro g g'
    simp only [de, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hk : ∀ k, de y v (E k) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0
        have : E 0 = C 1 := pext_esv fun t => by rw [hEv]; simp
        rw [this]; simp [de]
      · have h1 := congrArg (de y v) (hN k)
        rw [dC, dC, dadd, Finset.sum_eq_zero, mul_zero] at h1
        · exact (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast h0.ne')
        · intro a ha
          rw [dC, dmul, ih a.1 (Finset.mem_filter.mp ha).2, H, zero_mul, mul_zero, add_zero, mul_zero]
  funext i
  have h1 := hk (i + 1)
  rw [hX, de, Finset.sum_eq_single i] at h1
  · simpa using h1
  · intro j _ hj; rw [pderiv_X_of_ne (Ne.symm hj)]; simp
  · exact fun h => absurd (Finset.mem_univ i) h

/-- the power sums of the roots -/
theorem eval_ps_ll {Λ : Fin n → MvPolynomial (Fin n) ℂ} (hΛ : IsLL last M0 M1 Λ) {s t : Fin n → ℂ} (H : HasT last M0 M1 s t) (φ : Polynomial ℂ) : eval s (aeval Λ (PS n φ)) = ∑ j, φ.eval (t j) := by
  rw [NCL.eval_aeval, ← eval_PS, HasT.esv_eq hΛ H.isRts]; rfl

theorem de_ps (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {Λ : Fin n → MvPolynomial (Fin n) ℂ} (hΛ : IsLL last M0 M1 Λ) (m : ℕ) {s t : Fin n → ℂ} (H : HasT last M0 M1 s t)
    (φ : Polynomial ℂ) : de s (Am last M0 M1 m s) (aeval Λ (PS n φ)) = ∑ j, (Polynomial.derivative φ).eval (t j) * t j ^ m := by
  have hφ : ∀ z, HasDerivAt (fun z => φ.eval z) ((Polynomial.derivative φ).eval z) z := fun z => φ.hasDerivAt z
  cases m with
  | zero =>
    have h1 : HasDerivAt (fun a : ℂ => s + a • en last) (en last) 0 := by
      have := ((hasDerivAt_id (0 : ℂ)).smul_const (en last)).const_add s
      simpa using this
    have h2 := deriv_curve (aeval Λ (PS n φ)) h1
    have h3 : (fun a : ℂ => eval (s + a • en last) (aeval Λ (PS n φ))) = fun a => ∑ j, φ.eval (t j - a) := by
      funext a; exact eval_ps_ll hΛ (H.shift S hM a) φ
    rw [h3] at h2
    have h4 : HasDerivAt (fun a : ℂ => ∑ j, φ.eval (t j - a)) (∑ j, (Polynomial.derivative φ).eval (t j) * (-1)) 0 := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have h5 : HasDerivAt (fun a : ℂ => t j - a) (-1) 0 := by simpa using (hasDerivAt_id (0 : ℂ)).const_sub (t j)
      have h6 := hφ (t j - 0)
      have := h6.comp (0 : ℂ) h5
      rwa [sub_zero] at this
    have h5 := h2.unique h4
    simp only [zero_smul, add_zero] at h5
    rw [Am, pow_zero, one_mulVec, zero_add, pow_one, de_smul', h5, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  | succ M =>
    -- the Euler field
    have hE : de s (fun i => (d i : ℂ) * s i) (aeval Λ (PS n φ)) = h * ∑ j, (Polynomial.derivative φ).eval (t j) * t j := by
      have h1 : HasDerivAt (fun l : ℂ => wsc d l s) (fun i => (d i : ℂ) * s i) 1 := by
        refine hasDerivAt_pi.mpr fun i => ?_
        have := (hasDerivAt_pow (d i) (1 : ℂ)).mul_const (s i)
        simpa [wsc] using this
      have h2 := deriv_curve (aeval Λ (PS n φ)) h1
      have h3 : (fun l : ℂ => eval (wsc d l s) (aeval Λ (PS n φ))) =ᶠ[𝓝 1] fun l => ∑ j, φ.eval (l ^ h * t j) := by
        filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1 : ℂ) ≠ 0)] with l hl
        exact eval_ps_ll hΛ (H.scale S hM hl) φ
      have h4 : HasDerivAt (fun l : ℂ => ∑ j, φ.eval (l ^ h * t j)) (∑ j, (Polynomial.derivative φ).eval (t j) * (h * t j)) 1 := by
        refine HasDerivAt.fun_sum fun j _ => ?_
        have h5 : HasDerivAt (fun l : ℂ => l ^ h * t j) (h * t j) 1 := by simpa using (hasDerivAt_pow h (1 : ℂ)).mul_const (t j)
        have h6 := hφ (1 ^ h * t j)
        have := h6.comp (1 : ℂ) h5
        rwa [one_pow, one_mul] at this
      have h5 := h2.unique (h4.congr_of_eventuallyEq h3)
      have h6 : wsc d 1 s = s := by funext i; simp [wsc]
      rw [h6] at h5
      rw [h5, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    haveI := S.fin.finite
    haveI := Fintype.ofFinite W
    obtain ⟨D, μ, hμ, rfl, rfl, rfl, rfl, hR, h6, h7, h8⟩ := S.dat
    have hh : (D.h : ℂ) ≠ 0 := by exact_mod_cast D.h_pos.ne'
    let χ : Polynomial ℂ := φ.comp (-Polynomial.X)
    have hU : ∀ z, D.U z = -((D.eta z)⁻¹ * (-(Um D.last M0 M1 z)) * D.eta z) := by
      intro z
      rw [Um_eq hμ h6 h7 hM, Um_conj, mul_neg, neg_mul, neg_neg, ← mul_assoc, ← mul_assoc, Matrix.nonsing_inv_mul _ (D.det_eta_unit z), one_mul, mul_assoc, Matrix.nonsing_inv_mul _ (D.det_eta_unit z), mul_one]
    -- the traces of the internal datum
    have htr : ∀ {z u : Fin n → ℂ}, HasT D.last M0 M1 z u → ∀ ρ : Polynomial ℂ, eval z (D.tz ρ) = ∑ j, ρ.eval (-(u j)) := by
      intro z u Hz ρ
      obtain ⟨Q, hQ, h1⟩ := Hz
      have h2 : D.U z * ((D.eta z)⁻¹ * Q) = ((D.eta z)⁻¹ * Q) * diagonal fun i => -(u i) := by
        rw [Um_eq hμ h6 h7 hM, Um_conj] at h1
        have h3 := congrArg ((D.eta z)⁻¹ * ·) h1
        simp only [← mul_assoc] at h3
        rw [Matrix.nonsing_inv_mul _ (D.det_eta_unit z), one_mul] at h3
        rw [← mul_assoc]; exact h3
      have h3 := CDat.eig_poly h2 ρ
      have hQ' : IsUnit ((D.eta z)⁻¹ * Q).det := by
        rw [det_mul]; exact ((Matrix.isUnit_nonsing_inv_det _ (D.det_eta_unit z))).mul hQ
      have h4 : Polynomial.aeval (D.U z) ρ = ((D.eta z)⁻¹ * Q) * (diagonal (fun i => ρ.eval (-(u i))) * ((D.eta z)⁻¹ * Q)⁻¹) := by
        rw [← mul_assoc, ← h3, mul_assoc, Matrix.mul_nonsing_inv _ hQ', mul_one]
      rw [D.eval_tz, h4, Matrix.trace_mul_comm, mul_assoc, Matrix.nonsing_inv_mul _ hQ', mul_one, Matrix.trace_diagonal]
    have hpoly : aeval Λ (PS n φ) = D.tz χ := pext fun z => by
      obtain ⟨u, Hu⟩ := hasT_ex S hM z
      rw [eval_ps_ll hΛ Hu, htr Hu]
      exact Finset.sum_congr rfl fun j _ => by simp [χ, Polynomial.eval_comp]
    have h1 := D.tz_field M s χ
    rw [htr H, ← hpoly] at h1
    have h2 : (fun i => eval s (D.Gp M i - D.Gp 0 i)) = ((-1 : ℂ) ^ M * D.h) • Am D.last M0 M1 (M + 1) s + (-1 : ℂ) • fun i => (D.d i : ℂ) * s i := by
      have h3 := D.eval_Gp M s
      have h4 : Am D.last M0 M1 (M + 1) s = ((-1 : ℂ) ^ M * (D.h : ℂ)⁻¹) • (D.B s *ᵥ (D.U s ^ M *ᵥ D.e)) := by
        rw [Am, Um_eq hμ h6 h7 hM, Um_pow, ← mulVec_mulVec]
        change _ • _ *ᵥ ((D.eta s)⁻¹ *ᵥ D.e) = _
        rw [eta_inv_e, mulVec_smul, smul_smul, pow_succ (D.U s), ← mul_assoc, mulVec_mulVec]
        congr 1
        · rw [pow_succ, pow_succ]; ring
        · rw [← D.eta_U, mul_assoc, mul_assoc, (Commute.refl (D.U s)).pow_left M |>.eq]
      funext i
      have h5 := congrFun h3 i
      rw [map_sub, D.Gp_nil, h4, Pi.add_apply, smul_smul, Pi.smul_apply, Pi.smul_apply, ← h5, smul_eq_mul, smul_eq_mul]
      have h6 : (-1 : ℂ) ^ M * D.h * ((-1) ^ M * (D.h : ℂ)⁻¹) = 1 := by
        rw [mul_mul_mul_comm, ← mul_pow, mul_inv_cancel₀ hh]; norm_num
      rw [h6]; ring
    rw [h2, de_add', de_smul', de_smul', hE] at h1
    have h3 : ∑ j, (Polynomial.derivative χ * NCL.CRG.ff M).eval (-(t j)) = (-1) ^ M * ∑ j, (Polynomial.derivative φ).eval (t j) * t j ^ (M + 1) - ∑ j, (Polynomial.derivative φ).eval (t j) * t j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h4 : (Polynomial.derivative χ).eval (-(t j)) = -(Polynomial.derivative φ).eval (t j) := by
        simp [χ, Polynomial.derivative_comp, Polynomial.eval_comp]
      rw [Polynomial.eval_mul, h4, NCL.CRG.ff_eval, neg_pow (t j) M]; ring
    rw [h3] at h1
    have h4 : (-1 : ℂ) ^ M * D.h ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hh
    refine mul_left_cancel₀ h4 ?_
    linear_combination h1

/-- **Lemma 5.2 (2).** The field `A_m` moves each root `t` with the speed `t^m`: `dΛ_s A_m(s) = B_(t^m)(Λ(s))` for every `s`. -/
theorem lemma_speed_two (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {Λ : Fin n → MvPolynomial (Fin n) ℂ} (hΛ : IsLL last M0 M1 Λ) (m : ℕ)
    {B : Fin n → MvPolynomial (Fin n) ℂ} (hB : IsBf (Polynomial.X ^ m) B) (s : Fin n → ℂ) : dT Λ s *ᵥ Am last M0 M1 m s = fun i => eval (Pm Λ s) (B i) := by
  rw [← sub_eq_zero]
  refine newton_kill (Pm Λ s) _ fun φ => ?_
  obtain ⟨t, H⟩ := hasT_ex S hM s
  have h1 := de_ps S hM hΛ m H φ
  have h2 := bf_PS hB φ (Pm Λ s)
  have h3 : eval (Pm Λ s) (PS n (Polynomial.derivative φ * Polynomial.X ^ m)) = ∑ j, (Polynomial.derivative φ).eval (t j) * t j ^ m := by
    rw [← HasT.esv_eq hΛ H.isRts, eval_PS]; exact Finset.sum_congr rfl fun j _ => by simp
  have h4 : de (Pm Λ s) (dT Λ s *ᵥ Am last M0 M1 m s) (PS n φ) = de s (Am last M0 M1 m s) (aeval Λ (PS n φ)) := by
    simp only [de, NCBez.pderiv_aeval, map_sum, map_mul, NCL.eval_aeval, mulVec, dotProduct, dT, of_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by change _ * (_ * _) = (eval (Pm Λ s) _ * _) * _; ring
  rw [sub_eq_add_neg, ← neg_one_smul ℂ, de_add', de_smul', h4, h1, ← h3, ← h2, de]
  rw [neg_one_mul, ← sub_eq_add_neg, sub_eq_zero]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end Printed

end ComplexParking
