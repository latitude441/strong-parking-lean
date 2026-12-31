/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.ParkingSpace.RootSpeed
public import Library.ParkingSpace.ParkingMap

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Proposition 13.3, The Strong Parking Conjecture for reflection groups.

Objects. W is a finite irreducible complex reflection group on C^n in the setting of the paper (Setting): basic invariants f_1, ..., f_n with increasing degrees and d_n = h, basic fields, and d_i + d*_i = h. J(x) is the matrix of the partial derivatives of the f_i. M_0 + s_n*M_1 is the pencil (IsPencil), and U(s) = (M_0(s) + s_n*M_1(s))*M_1(s)^{-1}. Theta is the system of the paper of the degree k*h+1; it satisfies J(x)*Theta(x) = (-1)^k*h*U(s)^{k+1} e_n at s = (f_1(x), ..., f_n(x)). For a polynomial p, de x v p is the derivative of p at x in the direction v.
Let chi(z) be the product of the z - y_i, i = 1, ..., N. The divisor is z^eps*chi' - kappa*chi with (eps, kappa) = (0,0) in case (A), (1,0) in case (B), (1,1) in case (C). Its leading coefficient is lc = N - kappa, its degree is n, and dv is the monic polynomial (1/lc)*(z^eps*chi' - kappa*chi). Fam8 is the list of the common data of the three cases: the zeros of chi are polynomials Y_i in x, the coefficient of z^{sigma(j)} in chi is a_j*f_j^{b_j} for a permutation sigma, and the last invariant f_n is the coefficient of z^kappa. For kappa = 0 put u = chi, and for kappa = 1 put u = chi'. In case (C) a point s is good if its coordinate for x_1*...*x_n is not 0; in the other cases all points are good.

vec_zero. If some q_i is not 0, take one of the largest degree m. In the equation for i the coefficient of t^{m+1} is the coefficient of t^m in q_i, since all other terms have a degree at most m. The right side is a constant. So this coefficient is 0, a contradiction.
line_poly. Put x = s + t*e into p and expand in t.
dv_mul. This is the definition, multiplied by lc.
chi_sum. The polynomial chi is monic of the degree N.
de_pow. This is the rule for the derivative of a power.

Step 1 (lag, motion). For each polynomial p the sum over i of p(y_i)*(the product of the z - y_l, l not i) is p*chi' modulo chi. Let chi divide N_0 and N_0 = q*dv + r. Let the zeros move with the speeds (c/lc)*y_i^eps*q(y_i). Then the derivative of chi is c*r: both sides have a degree less than N and agree modulo chi.
Step 2 (expand, jac_motion). At a good point s each polynomial modulo the divisor is a unique combination of the n polynomials mu_j*z^{sigma(j)}, where mu_j is the derivative of the coefficient a_j*s_j^{b_j} in s_j. Let L(p) be the vector of its coordinates (Lc). If the Y_i move as in step 1, the invariants move with the velocity c*L(N_0). The divisor and L do not depend on s_n, and chi changes by t*z^kappa if s_n changes by t. Also u*z^kappa = chi modulo the divisor (u_chi).
Step 3 (mat_ident, Um_ident). For j = 1, ..., n the field with the speeds from N_0 = chi*mu_j*z^{sigma(j)} is a polynomial field (qhat and the hypothesis on liftings). It is equivariant, because J is injective off a hypersurface (field_zero). Its image under J is the column j of B*K, where B is the matrix of the multiplication by u modulo the divisor in the coordinates L, and K is the matrix of the multiplication by c*z^kappa. K is invertible, because z^kappa is prime to the divisor at a good point (cop), and K is constant on the lines s + t*e_n. B(s + t*e_n) = B(s) + t. On the other side these fields are combinations of the basic fields with polynomials in the invariants as coefficients. So U(s)*R(s) = B(s)*K(s) at good points s, with a matrix R of polynomials. On the line s + t*e_n this says (U + t)*A(t) = (B + t)*K for all t, where the entries of A are polynomials in t (line_poly). Put Q(t) = A(t)*K^{-1} - 1. Then (U + t)*Q(t) = B - U is constant, so Q = 0 by vec_zero, and U = B at good points.
Step 4 (core). Since e_n = L(z^kappa), J*Theta = (-1)^k*h*B^{k+1} e_n = (-1)^k*h*L(u^{k+1}*z^kappa) = (-1)^k*h*L(chi*u^k). By step 2 this is the image under J of ((-1)^k*h/c)*G, where G is a polynomial field for which the zeros move with the speeds (c/lc)*Y_i^eps*q(Y_i), with q the quotient of chi*u^k by dv. As J is injective off a hypersurface and both fields are polynomial, they are equal.
Step 5 (explicit_A, explicit_B, explicit_C). In case (A) the zeros are the coordinates of the point, and the sum of the q(x_i) is 0 because deg r < h - 1; so the field stays in the space of the sum 0. In (B) and (C) Y_i = x_i^e, and the speed of Y_i is e*x_i^{e-1} times the speed of x_i (de_pow). This gives the printed formulas. The number h is the largest degree, and the weights give h = n+1, e*n and e*(n-1) (h_eq).
Step 6: the data exist (exists_A, exists_B, exists_C). A matrix acts by (tau, z) (Acts) if it permutes the coordinates by tau and multiplies them by the numbers z_i. Acts.mul, Acts.one and Acts.inv are the rules for the product, the identity and the inverse; Acts.uniq says that the matrix is determined by (tau, z), because the coordinate map is injective. So these matrices with z_i^e = 1 (and with the product of the z_i equal to 1 in case (C)) form a finite group. It is generated by its reflections (Wg_gen): these are the swaps of two coordinates with factors a and 1/a, a^e = 1, and in case (B) also the diagonal matrices with one entry not 1. It is irreducible (irr_A, irr_BC): a stable subspace that is not 0 contains a difference of two unit vectors in case (A) and a unit vector in cases (B) and (C), and then all their permutations. Its invariants are the polynomials in the printed coefficients: in case (A) an invariant is extended to a symmetric polynomial on C^{n+1}, and the theorem on symmetric polynomials applies (sym_range); in cases (B) and (C) each monomial of an invariant is invariant under the diagonal matrices, so the invariant is a polynomial in the x_i^e, in case (C) with powers of x_1*...*x_n as factors (gen_BC).
The Coxeter element c is a product of n reflections. In case (A) it is the product of the n swaps of neighbours, a cycle of n+1 coordinates. In case (B) it is the diagonal reflection with the entry exp(2*pi*i/e) at the first place times the n-1 swaps of neighbours. In case (C) it is a product of two reflections that swap the first and the last coordinate, one with the factors zeta and 1/zeta, zeta = exp(2*pi*i/e), and of the n-2 swaps of neighbours among the first n-1 coordinates. Let eta = exp(2*pi*i/h). The vector with the coordinates eta^m, eta^{m-1}, ..., 1 on the cycle of c (m+1 is its length), and 0 at the last place in case (C), is an eigenvector of c for eta (cyc_vec), and only the identity fixes it (reg_vec). An element with a regular eigenvector for exp(2*pi*i/h) that is a product of n reflections gives d_i + d*_i = h (duality_of_length). The pencil exists by pencil_exists.
The proof in the paper uses the speed of the roots of the point s; this proof is a different one.

=== STATEMENTS
* vec_zero : Let U be a complex n x n matrix, q_1, ..., q_n polynomials in t, and c_1, ..., c_n complex numbers with t*q_i + sum_j U_ij*q_j = c_i for all i. Then q_i = 0 for all i.
  Reader verdict: FAITHFUL
* line_poly : For each complex polynomial p in n variables and all s, e in C^n there is a polynomial P in one variable with P(t) = p(s + t*e) for all complex t.
  Reader verdict: FAITHFUL
* dv_mul : Let kappa and eps be natural numbers, lc a complex number not 0, and p a complex polynomial in z. Let dv(p) = (1/lc)*(z^eps*p' - kappa*p). Then lc*dv(p) = z^eps*p' - kappa*p.
  Reader verdict: FAITHFUL
* expand : Let F be the data of one of the three families (Fam8). At a good point s, for each polynomial p in z, the remainder of p modulo the monic divisor of s is the sum over j of L(p)_j*mu_j*z^{sigma(j)}, where mu_j = a_j*b_j*s_j^{b_j - 1} and L(p)_j is the coefficient of z^{sigma(j)} in this remainder divided by mu_j.
  Reader verdict: FAITHFUL
* core : Let W be in the setting of the paper with the pencil M_0 + s_n*M_1, let F be data of one family (Fam8) with the numbers c, lc, eps, kappa and the zeros Y_i, and let k >= 1. Suppose that for each polynomial q in z with coefficients that are polynomials in x (with sum_i q(Y_i) = 0 at each x if eps = 0) there is a polynomial field whose derivative of Y_i is c*Y_i^eps*q(Y_i) for all i. Let G be a polynomial field whose derivative of Y_i at each x is c*Y_i^eps*(1/lc)*q(Y_i), where q is the quotient of chi*u^k by the monic divisor dv, with u = chi if kappa = 0 and u = chi' if kappa = 1. Then for all x the system Theta of the degree k*h+1 is Theta(x) = (-1)^k*(h/c)*G(x).
  Reader verdict: FAITHFUL
* chi_sum : For complex numbers y_1, ..., y_N the polynomial chi(z) = prod_i (z - y_i) is z^N plus the sum over m = 0, ..., N-1 of (the coefficient of z^m in chi)*z^m.
  Reader verdict: FAITHFUL
* de_pow : For x, v in C^n, i in {1, ..., n} and a natural number e: the derivative of x_i^e at x in the direction v is e*x_i^{e-1}*v_i.
  Reader verdict: FAITHFUL
* Acts.mul : Let phi: C^n -> C^N be linear, and let the invertible matrices g, g' act in the coordinates phi by (tau, z) and (tau', z'), that is, phi(g x)_i = z_i*phi(x)_{tau^{-1}(i)} for all x and i, and the same for g'. Then g*g' acts by (tau*tau', (z_i*z'_{tau^{-1}(i)})_i).
  Reader verdict: FAITHFUL
* Acts.one : For each linear map phi: C^n -> C^N the identity matrix acts by the identity permutation and the factors 1.
  Reader verdict: FAITHFUL
* Acts.inv : If the invertible matrix g acts in the coordinates phi by (tau, z), then g^{-1} acts by (tau^{-1}, (1/z_{tau(i)})_i).
  Reader verdict: FAITHFUL
* Acts.uniq : Let phi: C^n -> C^N be linear and injective. If two invertible matrices g, g' act in the coordinates phi by the same permutation and the same factors, then g = g'.
  Reader verdict: FAITHFUL
* proposition_explicit_A : Let n >= 1, and let phi: C^n -> C^{n+1} be linear and injective with the image {y : y_1 + ... + y_{n+1} = 0}. Let W be the group of all matrices that act on phi(x) by permutations of the coordinates, and let chi_x(z) = prod_i (z - phi(x)_i). (1) There are basic invariants, basic fields and a pencil in the setting of the paper for W with h = n+1, such that the invariants are the coefficients of z^0, ..., z^{n-1} in chi_x, in some order, with the last one equal to chi_x(0). (2) For each choice of such data (with any h in the setting), each k >= 1, each x in C^n and all complex polynomials q, r with chi_x^{k+1} = q*chi_x' + r and deg r < n: h = n+1, and phi(Theta(x))_i = (-1)^k*(n+1)*q(phi(x)_i) for all i, where Theta is the system of the degree k*h+1 for these data.
  Reader verdict: FAITHFUL
* proposition_explicit_B : Let n >= 1 and e >= 2 (e is the number d of the paper). Let W be the group of the n x n monomial matrices whose non-zero entries are e-th roots of 1, and let chi_x(z) = prod_i (z - x_i^e). (1) There are basic invariants, basic fields and a pencil in the setting of the paper for W with h = e*n, such that the invariants are the coefficients of z^0, ..., z^{n-1} in chi_x, in some order, with the last one equal to chi_x(0). (2) For each choice of such data (with any h in the setting), each k >= 1, each x in C^n and all complex polynomials q, r with chi_x^{k+1} = q*z*chi_x' + r and deg r < n: h = e*n, and Theta(x)_i = (-1)^k*n*x_i*q(x_i^e) for all i, where Theta is the system of the degree k*h+1 for these data.
  Reader verdict: FAITHFUL
* proposition_explicit_C : Let n >= 2 and e >= 2 with (e, n) not equal to (2, 2) (e is the number d of the paper). Let W be the group of the n x n monomial matrices whose non-zero entries are e-th roots of 1 with the product 1, and let chi_x(z) = prod_i (z - x_i^e). (1) There are basic invariants, basic fields and a pencil in the setting of the paper for W with h = e*(n-1), such that the invariants are, in some order, x_1*...*x_n and the coefficients of z^1, ..., z^{n-1} in chi_x, with the last one equal to the coefficient of z. (2) For each choice of such data (with any h in the setting), each k >= 1, each x in C^n and all complex polynomials q, r with chi_x*(chi_x')^k = q*(z*chi_x' - chi_x) + r and deg r < n: h = e*(n-1), and Theta(x)_i = (-1)^k*(n-1)*x_i*q(x_i^e) for all i, where Theta is the system of the degree k*h+1 for these data.
  Reader verdict: FAITHFUL
-/

/-! # Explicit systems for the types A, B, C

-/

set_option linter.unusedSectionVars false

set_option linter.style.haveILetI false

set_option linter.unusedVariables false

open MvPolynomial Module Matrix

namespace ComplexParking

namespace PLP8

open NCL NCL.CRG NCL.CRG.Rp ComplexParking.WellGen ComplexParking.Printed

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}

/-! ## Part 1: the matrix `U` is determined by one system of fields -/
/-- a polynomial vector `q(t)` with `(t + U) q(t)` constant is 0 -/
theorem vec_zero (U : Matrix (Fin n) (Fin n) ℂ) (q : Fin n → Polynomial ℂ) (c : Fin n → ℂ) (H : ∀ i, Polynomial.X * q i + ∑ j, Polynomial.C (U i j) * q j = Polynomial.C (c i)) : ∀ i, q i = 0 := by
  by_contra h; push Not at h
  obtain ⟨i0, hi0⟩ := h
  obtain ⟨i, hi, hm⟩ := Finset.exists_max_image (Finset.univ.filter fun i => q i ≠ 0) (fun i => (q i).natDegree) ⟨i0, by simp [hi0]⟩
  have hi := (Finset.mem_filter.mp hi).2
  have h1 := congrArg (fun p => Polynomial.coeff p ((q i).natDegree + 1)) (H i)
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_C_succ] at h1
  rw [Finset.sum_eq_zero, add_zero] at h1
  · exact hi (Polynomial.leadingCoeff_eq_zero.mp h1)
  · intro j _
    by_cases hj : q j = 0
    · rw [hj, Polynomial.coeff_zero, mul_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))), mul_zero]

theorem mat_ident {U B K : Matrix (Fin n) (Fin n) ℂ} (hK : IsUnit K) (A : Matrix (Fin n) (Fin n) (Polynomial ℂ)) (hA : ∀ t : ℂ, (U + t • 1) * A.map (Polynomial.eval t) = (B + t • 1) * K) : U = B := by
  have hK' : K * K⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hK)
  let Q : Matrix (Fin n) (Fin n) (Polynomial ℂ) := A * (K⁻¹).map Polynomial.C - 1
  have hQ : ∀ t, Q.map (Polynomial.eval t) = A.map (Polynomial.eval t) * K⁻¹ - 1 := by
    intro t
    ext i j
    simp only [Q, Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Matrix.one_apply]
    congr 1; split_ifs <;> simp
  have h1 : ∀ t, (U + t • 1) * Q.map (Polynomial.eval t) = B - U := fun t => by
    rw [hQ, mul_sub, ← Matrix.mul_assoc, hA, Matrix.mul_assoc, hK', mul_one, mul_one]; abel
  have h2 : ∀ j i, Q i j = 0 := fun j => vec_zero U (fun i => Q i j) (fun i => (B - U) i j) fun i => Polynomial.funext fun t => by
    rw [← h1 t, Matrix.add_mul, Matrix.add_apply, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, Matrix.mul_apply]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_C, Matrix.map_apply, smul_eq_mul]
    rw [add_comm]
  have h3 : Q.map (Polynomial.eval 0) = 0 := by ext i j; rw [Matrix.map_apply, h2]; simp
  have h4 := h1 0
  rw [h3, mul_zero] at h4
  exact (sub_eq_zero.mp h4.symm).symm

theorem line_poly (p : MvPolynomial (Fin n) ℂ) (s e : Fin n → ℂ) : ∃ P : Polynomial ℂ, ∀ t, P.eval t = eval (s + t • e) p := by
  refine ⟨aeval (fun i => Polynomial.C (s i) + Polynomial.C (e i) * Polynomial.X) p, fun t => ?_⟩
  have h1 : (Polynomial.evalRingHom t).comp (aeval (R := ℂ) fun i => Polynomial.C (s i) + Polynomial.C (e i) * Polynomial.X).toRingHom = eval (s + t • e) := by
    refine MvPolynomial.ringHom_ext (fun a => by simp) fun i => ?_
    simp; ring
  exact congrArg (fun φ => φ p) h1

/-- a polynomial field that the Jacobian matrix kills off a hypersurface is 0 -/
theorem field_zero (S : Setting W f d θ ds last h) {g : MvPolynomial (Fin n) ℂ} (hg : g ≠ 0) (v : Fin n → MvPolynomial (Fin n) ℂ) (H : ∀ x, eval x g ≠ 0 → (Jac f x *ᵥ fun s => eval x (v s)) = 0) : ∀ s, v s = 0 := by
  intro s
  obtain ⟨F, hF⟩ := Jac_poly f
  have hF0 : F ≠ 0 := by
    obtain ⟨x, hx⟩ := exists_reg (W := W) S.fin.finite
    intro h0
    refine (Jac_ne S.fin.finite S.inv S.fields hx).1 ?_
    rw [← hF, h0, map_zero]
  have h1 : g * F * v s = 0 := pext fun x => by
    rw [map_mul, map_mul, map_zero, hF]
    by_cases hx : eval x g = 0
    · rw [hx, zero_mul, zero_mul]
    · by_cases hd : (Jac f x).det = 0
      · rw [hd, mul_zero, zero_mul]
      · rw [congrFun (Matrix.eq_zero_of_mulVec_eq_zero hd (H x hx)) s, Pi.zero_apply, mul_zero]
  exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hg hF0)

theorem jac_act (S : Setting W f d θ ds last h) (w : W) (x v : Fin n → ℂ) : Jac f (mat w *ᵥ x) *ᵥ (mat w *ᵥ v) = Jac f x *ᵥ v := by
  funext i
  have hl : ∀ y u : Fin n → ℂ, HasDerivAt (fun t : ℂ => y + t • u) u 0 := fun y u => by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const u).const_add y
  have h1 := deriv_curve (f i) (hl x v)
  have h2 := deriv_curve (f i) (hl (mat w *ᵥ x) (mat w *ᵥ v))
  have h3 : (fun t : ℂ => eval (mat w *ᵥ x + t • (mat w *ᵥ v)) (f i)) = fun t : ℂ => eval (x + t • v) (f i) := by
    funext t; rw [← S.inv.inv i w (x + t • v), mulVec_add, mulVec_smul]
  rw [h3] at h2
  have h4 := h2.unique h1
  simp only [zero_smul, add_zero] at h4
  have e : ∀ y u : Fin n → ℂ, (Jac f y *ᵥ u) i = de y u (f i) := fun y u => by
    simp only [Jac, de, mulVec, dotProduct, Matrix.of_apply]
  rw [e, e]; exact h4

theorem Um_ident (S : Setting W f d θ ds last h) {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (hM : IsPencil f θ last M0 M1) (G : Fin n → Fin n → MvPolynomial (Fin n) ℂ)
    (B K : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ) (P : (Fin n → ℂ) → Prop) (h1 : ∀ x, P (Pm f x) → Jac f x * Fm G x = B (Pm f x) * K (Pm f x))
    (h2 : ∀ s, P s → ∀ t : ℂ, P (s + t • en last) ∧ B (s + t • en last) = B s + t • 1 ∧ K (s + t • en last) = K s) (h3 : ∀ s, P s → IsUnit (K s))
    {g : MvPolynomial (Fin n) ℂ} (hg : g ≠ 0) (h4 : ∀ x, eval x g ≠ 0 → P (Pm f x)) (s : Fin n → ℂ) (hs : P s) : Um last M0 M1 s = B s := by
  have hcol : ∀ (N : Matrix (Fin n) (Fin n) ℂ) (N' : Matrix (Fin n) (Fin n) ℂ) j, (N * N') *ᵥ Pi.single j 1 = N *ᵥ fun s => N' s j := fun N N' j => by
    rw [← mulVec_mulVec]; congr 1; funext s; simp
  have hG : ∀ j, IsEquiv W (G j) := by
    intro j w
    let v : Fin n → MvPolynomial (Fin n) ℂ := fun s => ∑ r, C (mat w⁻¹ s r) * aeval (fun i => ∑ l, C (mat w i l) * X l) (G j r) - G j s
    have hsub : ∀ x (p : MvPolynomial (Fin n) ℂ), eval x (aeval (fun i => ∑ l, C (mat w i l) * X l) p) = eval (mat w *ᵥ x) p := fun x p => by
      rw [NCL.eval_aeval]; congr 2; funext i; simp [mulVec, dotProduct]
    have hv : ∀ x, (fun s => eval x (v s)) = mat w⁻¹ *ᵥ (fun s => eval (mat w *ᵥ x) (G j s)) - fun s => eval x (G j s) := fun x => by
      funext s
      simp only [v, map_sub, map_sum, map_mul, eval_C, Pi.sub_apply, mulVec, dotProduct]
      congr 1; exact Finset.sum_congr rfl fun r _ => by rw [hsub]
    have hπ : ∀ x, Pm f (mat w *ᵥ x) = Pm f x := fun x => funext fun i => S.inv.inv i w x
    have hz := field_zero S hg v fun x hx => by
      have hp := h4 x hx
      have e1 := congrArg (fun N => N *ᵥ Pi.single j 1) (h1 x hp)
      have e2 := congrArg (fun N => N *ᵥ Pi.single j 1) (h1 (mat w *ᵥ x) (by rw [hπ]; exact hp))
      rw [hπ] at e2
      simp only [hcol] at e1 e2
      have e3 := jac_act S w x (mat w⁻¹ *ᵥ fun s => eval (mat w *ᵥ x) (G j s))
      rw [← mat_mulVec, mul_inv_cancel, ComplexParking.mat_one, one_mulVec] at e3
      rw [hv, mulVec_sub, ← e3, sub_eq_zero]
      exact e2.trans e1.symm
    intro x
    have h5 := hv x
    rw [show (fun s => eval x (v s)) = 0 from funext fun s => by rw [hz s, map_zero]; rfl] at h5
    have h6 := sub_eq_zero.mp h5.symm
    rw [← h6, ← mat_mulVec, mul_inv_cancel, ComplexParking.mat_one, one_mulVec]
  choose a ha using fun j => S.fields.gen (G j) (hG j)
  obtain ⟨⟨c, hc, hdet⟩, -, -, -, hU, -⟩ := lemma_linear S hM
  have hM1 : ∀ s, IsUnit (evm M1 s) := fun s => by
    have : (evm M1 s).det = eval s M1.det := by rw [RingHom.map_det]; rfl
    rw [Matrix.isUnit_iff_isUnit_det, this, hdet, eval_C]; exact isUnit_iff_ne_zero.mpr hc
  let R : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ) := M1 * Matrix.of fun i j => a j i
  have hR : ∀ s, P s → Um last M0 M1 s * evm R s = B s * K s := by
    intro s hs
    obtain ⟨x, rfl⟩ := (inv_facts S).2.1 s
    rw [← h1 x hs]
    have e1 : Fm G x = Fm θ x * evm (Matrix.of fun i j => a j i) (Pm f x) := by
      ext r j
      simp only [Fm, evm, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply]
      rw [ha j r, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, NCL.eval_aeval, mul_comm]; rfl
    have e2 : evm R (Pm f x) = evm M1 (Pm f x) * evm (Matrix.of fun i j => a j i) (Pm f x) := by
      simp only [R, evm]; exact Matrix.map_mul
    rw [e1, e2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hM.eq x, Um, Matrix.mul_assoc _ _⁻¹, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hM1 _)), Matrix.mul_one]
  choose L hL using fun i j => line_poly (R i j) s (en last)
  refine mat_ident (h3 s hs) (Matrix.of L) fun t => ?_
  obtain ⟨p1, p2, p3⟩ := h2 s hs t
  have e : (Matrix.of L).map (Polynomial.eval t) = evm R (s + t • en last) := by ext i j; exact hL i j t
  rw [e, ← hU, hR _ p1, p2, p3]

section poly

variable {N : ℕ}

/-- `χ = ∏ (z - y_i)` -/
noncomputable def chi {R : Type*} [CommRing R] (y : Fin N → R) : Polynomial R := ∏ i, (Polynomial.X - Polynomial.C (y i))

/-- the monic multiple of the divisor `z^ε χ' - κ χ` -/
noncomputable def dv {R : Type*} [CommRing R] [Algebra ℂ R] (κ ε : ℕ) (lc : ℂ) (p : Polynomial R) : Polynomial R :=
  Polynomial.C (algebraMap ℂ R lc⁻¹) * (Polynomial.X ^ ε * Polynomial.derivative p - (κ : Polynomial R) * p)

theorem chi_monic {R : Type*} [CommRing R] (y : Fin N → R) : (chi y).Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _

theorem chi_deg {R : Type*} [CommRing R] [Nontrivial R] (y : Fin N → R) : (chi y).natDegree = N := by
  rw [chi, Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]; simp

theorem chi_map {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') (y : Fin N → R) : (chi y).map φ = chi fun i => φ (y i) := by
  rw [chi, chi, Polynomial.map_prod]; simp

theorem dv_map {R : Type*} [CommRing R] [Algebra ℂ R] (φ : R →ₐ[ℂ] ℂ) (κ ε : ℕ) (lc : ℂ) (p : Polynomial R) : (dv κ ε lc p).map φ.toRingHom = dv κ ε lc (p.map φ.toRingHom) := by
  simp only [dv, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_natCast, Polynomial.derivative_map]
  congr 2; exact φ.commutes _

theorem dv_mul (κ ε : ℕ) {lc : ℂ} (hlc : lc ≠ 0) (p : Polynomial ℂ) : Polynomial.C lc * dv κ ε lc p = Polynomial.X ^ ε * Polynomial.derivative p - (κ : Polynomial ℂ) * p := by
  rw [dv, ← mul_assoc, ← Polynomial.C_mul]; simp [hlc]

/-- the divisor is monic of degree `n` -/
theorem dv_coeff {R : Type*} [CommRing R] [Algebra ℂ R] {κ ε n : ℕ} (hκ : κ ≤ ε) (hε : ε ≤ 1) (hN : N + ε = n + 1) (hn : 0 < n) {lc : ℂ} (hlc : lc = N - κ) (hlc0 : lc ≠ 0) {p : Polynomial R}
    (hp : p.coeff N = 1) (hp' : ∀ m, N < m → p.coeff m = 0) : (dv κ ε lc p).coeff n = 1 ∧ ∀ m, n < m → (dv κ ε lc p).coeff m = 0 := by
  have e1 : ∀ m, n ≤ m → (Polynomial.X ^ ε * Polynomial.derivative p).coeff m = p.coeff (m + 1 - ε) * ((m + 1 - ε : ℕ) : R) := by
    intro m hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + ε := ⟨m - ε, by omega⟩
    rw [mul_comm, Polynomial.coeff_mul_X_pow, Polynomial.coeff_derivative, show m' + ε + 1 - ε = m' + 1 by omega]; push_cast; ring
  have e2 : ∀ m, (dv κ ε lc p).coeff m = algebraMap ℂ R lc⁻¹ * ((Polynomial.X ^ ε * Polynomial.derivative p).coeff m - (κ : R) * p.coeff m) := by
    intro m
    rw [dv, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_natCast_mul]
  constructor
  · rw [e2, e1 n le_rfl, show n + 1 - ε = N by omega, hp, one_mul]
    have h3 : (κ : R) * p.coeff n = κ := by
      rcases Nat.eq_zero_or_pos κ with h | h
      · rw [h]; simp
      · rw [show n = N by omega, hp, mul_one]
    rw [h3]
    have h4 : (N : R) - κ = algebraMap ℂ R lc := by rw [hlc]; simp
    rw [h4, ← map_mul, inv_mul_cancel₀ hlc0, map_one]
  · intro m hm
    rw [e2, e1 m hm.le, hp' _ (by omega), zero_mul]
    rcases Nat.eq_zero_or_pos κ with h | h
    · rw [h]; simp
    · rw [hp' m (by omega)]; simp

theorem dv_monic {R : Type*} [CommRing R] [Algebra ℂ R] {κ ε n : ℕ} (hκ : κ ≤ ε) (hε : ε ≤ 1) (hN : N + ε = n + 1) (hn : 0 < n) {lc : ℂ} (hlc : lc = N - κ) (hlc0 : lc ≠ 0) {p : Polynomial R}
    (hp : p.coeff N = 1) (hp' : ∀ m, N < m → p.coeff m = 0) : (dv κ ε lc p).Monic ∧ (dv κ ε lc p).natDegree ≤ n := by
  obtain ⟨h1, h2⟩ := dv_coeff hκ hε hN hn hlc hlc0 hp hp'
  have h3 : (dv κ ε lc p).natDegree ≤ n := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => h2 m hm
  exact ⟨Polynomial.monic_of_natDegree_le_of_coeff_eq_one n h3 h1, h3⟩

theorem chi_coeff {R : Type*} [CommRing R] [Nontrivial R] (y : Fin N → R) : (chi y).coeff N = 1 ∧ ∀ m, N < m → (chi y).coeff m = 0 := by
  constructor
  · have := (chi_monic y).coeff_natDegree; rwa [chi_deg] at this
  · intro m hm; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [chi_deg]; exact hm)

/-- `∑ p(y_i) ∏_(l ≠ i) (z - y_l) ≡ p χ'` modulo `χ` -/
theorem lag (y : Fin N → ℂ) (p : Polynomial ℂ) : chi y ∣ p * Polynomial.derivative (chi y) - ∑ i, Polynomial.C (p.eval (y i)) * ∏ l ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (y l)) := by
  have h1 : Polynomial.derivative (chi y) = ∑ i, ∏ l ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (y l)) := by
    rw [chi, Polynomial.derivative_prod_finset]; simp
  rw [h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ => ?_
  rw [← sub_mul, chi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact mul_dvd_mul_right (Polynomial.X_sub_C_dvd_sub_C_eval) _

theorem lag_deg (y : Fin N → ℂ) (a : Fin N → ℂ) (hN : 0 < N) : (∑ i, Polynomial.C (a i) * ∏ l ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (y l))).degree < N ∧
    (∑ i, Polynomial.C (a i) * ∏ l ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (y l))).coeff (N - 1) = ∑ i, a i := by
  have hd : ∀ i, (∏ l ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (y l))).natDegree = N - 1 := fun i => by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]; simp
  constructor
  · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_coe N)).mpr fun i _ => ?_)
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    have h2 := Polynomial.natDegree_C_mul_le (a i) (∏ l ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (y l)))
    rw [hd] at h2
    exact Nat.cast_lt.mpr (lt_of_le_of_lt h2 (by omega))
  · rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : (∏ l ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (y l))).Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
    have h3 := h2.coeff_natDegree
    rw [hd] at h3
    rw [Polynomial.coeff_C_mul, h3, mul_one]

/-- **the motion of the zeros**: if `χ ∣ N₀` and `N₀ = q D + r`, then the speeds `c y_i^ε q(y_i)/lc` of the zeros give `-∑ (speed)_i ∏_(l ≠ i)(z - y_l) = c r` -/
theorem motion {κ ε n : ℕ} (hκ : κ ≤ ε) (hε : ε ≤ 1) (hN : N + ε = n + 1) (hn : 0 < n) {lc : ℂ} (hlc : lc = N - κ) (hlc0 : lc ≠ 0) (y : Fin N → ℂ) {N0 : Polynomial ℂ} (h0 : chi y ∣ N0) :
    ∑ i, Polynomial.C ((Polynomial.C lc⁻¹ * Polynomial.X ^ ε * (N0 /ₘ dv κ ε lc (chi y))).eval (y i)) * ∏ l ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (y l)) = -(N0 %ₘ dv κ ε lc (chi y)) := by
  obtain ⟨hm, hd⟩ := dv_monic hκ hε hN hn hlc hlc0 (chi_coeff y).1 (chi_coeff y).2
  have hN0 : 0 < N := by omega
  set D := dv κ ε lc (chi y) with hD
  have hr : (N0 %ₘ D).degree < N := by
    refine lt_of_lt_of_le (Polynomial.degree_modByMonic_lt _ hm) (le_trans Polynomial.degree_le_natDegree ?_)
    exact_mod_cast (by omega : D.natDegree ≤ N)
  rw [eq_neg_iff_add_eq_zero]
  have h1 := lag y (Polynomial.C lc⁻¹ * Polynomial.X ^ ε * (N0 /ₘ D))
  have h2 := dv_mul κ ε hlc0 (chi y)
  rw [← hD] at h2
  have h3 := Polynomial.modByMonic_add_div N0 D
  have h4 : Polynomial.C lc⁻¹ * Polynomial.C lc = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hlc0, Polynomial.C_1]
  refine Polynomial.eq_zero_of_dvd_of_degree_lt (p := chi y) ?_ ?_
  · have h5 : chi y ∣ Polynomial.C lc⁻¹ * (κ : Polynomial ℂ) * (N0 /ₘ D) * chi y + N0 := dvd_add (dvd_mul_left _ _) h0
    have h6 := dvd_sub h5 h1
    refine h6.trans (dvd_of_eq ?_)
    linear_combination (Polynomial.C lc⁻¹ * (N0 /ₘ D)) * h2 - (N0 /ₘ D) * D * h4 - h3
  · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · rw [Polynomial.degree_eq_natDegree (chi_monic y).ne_zero, chi_deg]; exact (lag_deg y _ hN0).1
    · rw [Polynomial.degree_eq_natDegree (chi_monic y).ne_zero, chi_deg]; exact hr

end poly

/-! ## Part 3: the general formula -/
/-- the data of one family: `N` zeros `Y_i`; the invariants are the coefficients of `χ`: the coefficient of `z^(σ j)` is `a_j f_j^(b_j)`; the divisor is `z^ε χ' - κ χ` -/
structure Fam8 (f : Fin n → MvPolynomial (Fin n) ℂ) (last : Fin n) (N κ ε : ℕ) (lc c : ℂ) (Y : Fin N → MvPolynomial (Fin n) ℂ) (σ : Equiv.Perm (Fin n)) (a : Fin n → ℂ) (b : Fin n → ℕ) : Prop where
  hκ : κ ≤ ε
  hε : ε ≤ 1
  hN : N + ε = n + 1
  hn : 0 < n
  hlc : lc = N - κ
  hlc0 : lc ≠ 0
  hc : c ≠ 0
  ha : ∀ j, a j ≠ 0
  hb0 : ∀ j, b j ≠ 0
  hb : ∀ j, b j ≠ 1 → κ = 1 ∧ (σ j : ℕ) = 0
  al : a last = 1
  bl : b last = 1
  sl : (σ last : ℕ) = κ
  coef : ∀ x, chi (fun i => eval x (Y i)) = Polynomial.X ^ N + ∑ j, Polynomial.C (a j * eval x (f j) ^ b j) * Polynomial.X ^ (σ j : ℕ)

namespace Fam8

variable {N κ ε : ℕ} {lc c : ℂ} {Y : Fin N → MvPolynomial (Fin n) ℂ} {σ : Equiv.Perm (Fin n)} {a : Fin n → ℂ} {b : Fin n → ℕ}

/-- `χ` as a function of the invariants -/
noncomputable def cs (N : ℕ) (σ : Equiv.Perm (Fin n)) (a : Fin n → ℂ) (b : Fin n → ℕ) (s : Fin n → ℂ) : Polynomial ℂ := Polynomial.X ^ N + ∑ j, Polynomial.C (a j * s j ^ b j) * Polynomial.X ^ (σ j : ℕ)

/-- the derivative of the coefficient `a_j s_j^(b_j)` -/
noncomputable def mu (a : Fin n → ℂ) (b : Fin n → ℕ) (s : Fin n → ℂ) (j : Fin n) : ℂ := a j * (b j * s j ^ (b j - 1))

/-- the divisor as a function of the invariants -/
noncomputable def Ds (N κ ε : ℕ) (lc : ℂ) (σ : Equiv.Perm (Fin n)) (a : Fin n → ℂ) (b : Fin n → ℕ) (s : Fin n → ℂ) : Polynomial ℂ := dv κ ε lc (cs N σ a b s)

/-- the coordinates of a polynomial modulo the divisor -/
noncomputable def Lc (N κ ε : ℕ) (lc : ℂ) (σ : Equiv.Perm (Fin n)) (a : Fin n → ℂ) (b : Fin n → ℕ) (s : Fin n → ℂ) (p : Polynomial ℂ) : Fin n → ℂ :=
  fun j => (mu a b s j)⁻¹ * (p %ₘ Ds N κ ε lc σ a b s).coeff (σ j)

/-- the factor `u`: `χ` or `χ'` -/
noncomputable def us (N κ : ℕ) (σ : Equiv.Perm (Fin n)) (a : Fin n → ℂ) (b : Fin n → ℕ) (s : Fin n → ℂ) : Polynomial ℂ := if κ = 0 then cs N σ a b s else Polynomial.derivative (cs N σ a b s)

/-- the good points -/
def Pg (κ : ℕ) (σ : Equiv.Perm (Fin n)) (s : Fin n → ℂ) : Prop := κ = 1 → ∀ j, (σ j : ℕ) = 0 → s j ≠ 0

section

variable (F : Fam8 f last N κ ε lc c Y σ a b)

include F

theorem cs_eq (x : Fin n → ℂ) : chi (fun i => eval x (Y i)) = cs N σ a b (Pm f x) := F.coef x

theorem cs_coeff (s : Fin n → ℂ) : (cs N σ a b s).coeff N = 1 ∧ ∀ m, N < m → (cs N σ a b s).coeff m = 0 := by
  have h1 := F.hN
  have h2 := F.hε
  have e : ∀ m, n ≤ m → (cs N σ a b s).coeff m = if m = N then 1 else 0 := by
    intro m hm
    rw [cs, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff, Finset.sum_eq_zero, add_zero]
    intro j _
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by have := (σ j).2; omega)]
  exact ⟨by rw [e N (by omega), ite_eq_left rfl], fun m hm => by rw [e m (by omega), ite_eq_right (by omega)]⟩

theorem Ds_monic (s : Fin n → ℂ) : (Ds N κ ε lc σ a b s).Monic ∧ (Ds N κ ε lc σ a b s).natDegree ≤ n :=
  dv_monic F.hκ F.hε F.hN F.hn F.hlc F.hlc0 (F.cs_coeff s).1 (F.cs_coeff s).2

theorem Ds_deg (s : Fin n → ℂ) : (Ds N κ ε lc σ a b s).natDegree = n := by
  refine le_antisymm (F.Ds_monic s).2 (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [Ds, (dv_coeff F.hκ F.hε F.hN F.hn F.hlc F.hlc0 (F.cs_coeff s).1 (F.cs_coeff s).2).1]; exact one_ne_zero

theorem mu_ne {s : Fin n → ℂ} (hs : Pg κ σ s) (j : Fin n) : mu a b s j ≠ 0 := by
  refine mul_ne_zero (F.ha j) (mul_ne_zero (by exact_mod_cast F.hb0 j) ?_)
  by_cases h : b j = 1
  · rw [h]; simp
  · obtain ⟨h1, h2⟩ := F.hb j h
    exact pow_ne_zero _ (hs h1 j h2)

theorem Lc_add (s : Fin n → ℂ) (p q : Polynomial ℂ) : Lc N κ ε lc σ a b s (p + q) = Lc N κ ε lc σ a b s p + Lc N κ ε lc σ a b s q := by
  funext j; simp only [Lc, Pi.add_apply, Polynomial.add_modByMonic, Polynomial.coeff_add]; ring

theorem Lc_smul (s : Fin n → ℂ) (t : ℂ) (p : Polynomial ℂ) : Lc N κ ε lc σ a b s (Polynomial.C t * p) = t • Lc N κ ε lc σ a b s p := by
  funext j; simp only [Lc, Pi.smul_apply, ← Polynomial.smul_eq_C_mul, Polynomial.smul_modByMonic, Polynomial.coeff_smul, smul_eq_mul]; ring

theorem Lc_sum (s : Fin n → ℂ) (p : Fin n → Polynomial ℂ) : Lc N κ ε lc σ a b s (∑ j, p j) = ∑ j, Lc N κ ε lc σ a b s (p j) :=
  map_sum (AddMonoidHom.mk' (Lc N κ ε lc σ a b s) (F.Lc_add s)) p Finset.univ

theorem Lc_congr (s : Fin n → ℂ) {p q : Polynomial ℂ} (h : Ds N κ ε lc σ a b s ∣ p - q) : Lc N κ ε lc σ a b s p = Lc N κ ε lc σ a b s q := by
  have h1 := (Polynomial.modByMonic_eq_zero_iff_dvd (F.Ds_monic s).1).mpr h
  rw [Polynomial.sub_modByMonic, sub_eq_zero] at h1
  funext j; rw [Lc, Lc, h1]

theorem mono_mod (s : Fin n → ℂ) (t : ℂ) (j : Fin n) : (Polynomial.C t * Polynomial.X ^ (j : ℕ)) %ₘ Ds N κ ε lc σ a b s = Polynomial.C t * Polynomial.X ^ (j : ℕ) := by
  refine (Polynomial.modByMonic_eq_self_iff (F.Ds_monic s).1).mpr (lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_)
  rw [Polynomial.degree_eq_natDegree (F.Ds_monic s).1.ne_zero, F.Ds_deg]; exact_mod_cast j.2

/-- `μ_j z^(σ j)` has the coordinate vector `e_j` -/
theorem Lc_basis {s : Fin n → ℂ} (hs : Pg κ σ s) (j : Fin n) : Lc N κ ε lc σ a b s (Polynomial.C (mu a b s j) * Polynomial.X ^ (σ j : ℕ)) = Pi.single j 1 := by
  funext i
  rw [Lc, F.mono_mod, Polynomial.coeff_C_mul_X_pow]
  by_cases h : i = j
  · rw [h, ite_eq_left rfl, inv_mul_cancel₀ (F.mu_ne hs j), Pi.single_eq_same]
  · rw [ite_eq_right (fun h' => h (σ.injective (Fin.ext h'))), mul_zero, Pi.single_eq_of_ne h]

/-- a polynomial is, modulo the divisor, the combination of its coordinates -/
theorem expand {s : Fin n → ℂ} (hs : Pg κ σ s) (p : Polynomial ℂ) : p %ₘ Ds N κ ε lc σ a b s = ∑ j, Polynomial.C (Lc N κ ε lc σ a b s p j) * (Polynomial.C (mu a b s j) * Polynomial.X ^ (σ j : ℕ)) := by
  have h1 : (p %ₘ Ds N κ ε lc σ a b s).natDegree < n := by
    have := Polynomial.natDegree_modByMonic_lt p (F.Ds_monic s).1 (fun h => by have := F.Ds_deg s; rw [h, Polynomial.natDegree_one] at this; have := F.hn; omega)
    rwa [F.Ds_deg] at this
  conv_lhs => rw [Polynomial.as_sum_range' _ n h1, Finset.sum_range, ← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, ← Polynomial.C_mul]; congr 2
  rw [Lc, mul_comm (mu a b s j)⁻¹, mul_assoc, inv_mul_cancel₀ (F.mu_ne hs j), mul_one]

/-- the matrix of the multiplication by `u` -/
theorem mult_mat {s : Fin n → ℂ} (hs : Pg κ σ s) (u p : Polynomial ℂ) :
    (Matrix.of fun i j => Lc N κ ε lc σ a b s (u * (Polynomial.C (mu a b s j) * Polynomial.X ^ (σ j : ℕ))) i) *ᵥ Lc N κ ε lc σ a b s p = Lc N κ ε lc σ a b s (u * p) := by
  have h1 : Lc N κ ε lc σ a b s (u * p) = Lc N κ ε lc σ a b s (u * (p %ₘ Ds N κ ε lc σ a b s)) := by
    refine F.Lc_congr s ?_
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right ⟨p /ₘ Ds N κ ε lc σ a b s, by linear_combination -(Polynomial.modByMonic_add_div p (Ds N κ ε lc σ a b s))⟩ _
  rw [h1, F.expand hs p, Finset.mul_sum, F.Lc_sum]
  funext i
  rw [Finset.sum_apply, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm, F.Lc_smul, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, mul_comm]

/-- the change of `χ` along the line in the direction `e_n` -/
theorem cs_line (s : Fin n → ℂ) (t : ℂ) : cs N σ a b (s + t • en last) = cs N σ a b s + Polynomial.C t * Polynomial.X ^ κ := by
  rw [cs, cs, add_assoc]; congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last), ← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
  rw [Finset.sum_congr rfl (g := fun j => Polynomial.C (a j * s j ^ b j) * Polynomial.X ^ (σ j : ℕ))]
  · rw [F.al, F.bl, F.sl]; simp [en]; ring
  · intro j hj
    have : (s + t • en last) j = s j := by simp [en, Finset.ne_of_mem_erase hj]
    rw [this]

theorem mu_line (s : Fin n → ℂ) (t : ℂ) : mu a b (s + t • en last) = mu a b s := by
  funext j
  by_cases hj : j = last
  · rw [hj, mu, mu, F.bl]; simp
  · have : (s + t • en last) j = s j := by simp [en, hj]
    rw [mu, mu, this]

theorem Ds_line (s : Fin n → ℂ) (t : ℂ) : Ds N κ ε lc σ a b (s + t • en last) = Ds N κ ε lc σ a b s := by
  have h1 := F.hκ
  have h2 := F.hε
  have key : ∀ p : Polynomial ℂ, dv κ ε lc (p + Polynomial.C t * Polynomial.X ^ κ) = dv κ ε lc p := by
    intro p
    unfold dv
    refine congrArg _ ?_
    rcases Nat.eq_zero_or_pos κ with h | h
    · rw [h]; simp
    · obtain rfl : κ = 1 := by omega
      obtain rfl : ε = 1 := by omega
      simp; ring
  unfold Ds
  rw [F.cs_line, key]

theorem Lc_line (s : Fin n → ℂ) (t : ℂ) : Lc N κ ε lc σ a b (s + t • en last) = Lc N κ ε lc σ a b s := by
  funext p j; rw [Lc, Lc, F.Ds_line, F.mu_line]

theorem us_line (s : Fin n → ℂ) (t : ℂ) : us N κ σ a b (s + t • en last) = us N κ σ a b s + Polynomial.C t := by
  have h1 := F.hκ
  have h2 := F.hε
  rcases Nat.eq_zero_or_pos κ with h | h
  · rw [us, us, F.cs_line, ite_eq_left h, ite_eq_left h, h]; simp
  · obtain rfl : κ = 1 := by omega
    rw [us, us, F.cs_line, ite_eq_right one_ne_zero, ite_eq_right one_ne_zero]; simp

theorem Pg_line {s : Fin n → ℂ} (hs : Pg κ σ s) (t : ℂ) : Pg κ σ (s + t • en last) := by
  intro h j hj
  have h1 := F.sl
  have : (s + t • en last) j = s j := by
    have : j ≠ last := by rintro rfl; omega
    simp [en, this]
  rw [this]; exact hs h j hj

/-- `u z^κ ≡ χ` -/
theorem u_chi (s : Fin n → ℂ) : Ds N κ ε lc σ a b s ∣ us N κ σ a b s * Polynomial.X ^ κ - cs N σ a b s := by
  have h1 := F.hκ
  have h2 := F.hε
  rcases Nat.eq_zero_or_pos κ with h | h
  · rw [us, ite_eq_left h, h]; simp
  · obtain rfl : κ = 1 := by omega
    obtain rfl : ε = 1 := by omega
    refine ⟨Polynomial.C lc, ?_⟩
    rw [mul_comm (Ds _ _ _ _ _ _ _ _), Ds, dv_mul _ _ F.hlc0, us, ite_eq_right one_ne_zero]; push_cast; ring

/-- the divisor is prime to `z^κ` at a good point -/
theorem cop {s : Fin n → ℂ} (hs : Pg κ σ s) : IsCoprime (Ds N κ ε lc σ a b s) (Polynomial.X ^ κ) := by
  have h1 := F.hκ
  have h2 := F.hε
  rcases Nat.eq_zero_or_pos κ with h | h
  · rw [h, pow_zero]; exact isCoprime_one_right
  · obtain rfl : κ = 1 := by omega
    obtain rfl : ε = 1 := by omega
    rw [pow_one]
    refine (Polynomial.irreducible_X.coprime_iff_not_dvd.mpr fun h3 => ?_).symm
    rw [Polynomial.X_dvd_iff] at h3
    have h4 := congrArg (fun p => Polynomial.coeff p 0) (dv_mul 1 1 F.hlc0 (cs N σ a b s))
    simp only [Polynomial.coeff_C_mul] at h4
    rw [show (dv 1 1 lc (cs N σ a b s)).coeff 0 = 0 from h3, mul_zero] at h4
    obtain ⟨j, hj⟩ : ∃ j, (σ j : ℕ) = 0 := ⟨σ.symm ⟨0, F.hn⟩, by simp⟩
    have h5 : (cs N σ a b s).coeff 0 = a j * s j ^ b j := by
      have hN := F.hN
      have hn := F.hn
      rw [cs, Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right (by omega), zero_add, Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
      · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left hj.symm]
      · intro i _ hi
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right fun h => hi (σ.injective (Fin.ext (h.symm.trans hj.symm)))]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp at h4
    rw [h5] at h4
    exact (mul_ne_zero (F.ha j) (pow_ne_zero _ (hs rfl j hj))) h4

/-- **the motion of the invariants** if the zeros `Y_i` move with the speeds `c y_i^ε q(y_i)/lc` -/
theorem jac_motion {x : Fin n → ℂ} (hs : Pg κ σ (Pm f x)) {N0 : Polynomial ℂ} (h0 : cs N σ a b (Pm f x) ∣ N0) {v : Fin n → ℂ}
    (hv : ∀ i, de x v (Y i) = c * (Polynomial.C lc⁻¹ * Polynomial.X ^ ε * (N0 /ₘ Ds N κ ε lc σ a b (Pm f x))).eval (eval x (Y i))) :
    Jac f x *ᵥ v = c • Lc N κ ε lc σ a b (Pm f x) N0 := by
  have hl : HasDerivAt (fun t : ℂ => x + t • v) v 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x
  have hx0 : x + (0 : ℂ) • v = x := by simp
  have hJ : ∀ i, (Jac f x *ᵥ v) i = de x v (f i) := fun i => by simp only [Jac, de, mulVec, dotProduct, Matrix.of_apply]
  have hm := motion F.hκ F.hε F.hN F.hn F.hlc F.hlc0 (fun i => eval x (Y i)) (N0 := N0) (by rw [F.cs_eq]; exact h0)
  rw [F.cs_eq] at hm
  have key : ∑ j, Polynomial.C (mu a b (Pm f x) j * (Jac f x *ᵥ v) j) * Polynomial.X ^ (σ j : ℕ) = Polynomial.C c * (N0 %ₘ Ds N κ ε lc σ a b (Pm f x)) := by
    refine Polynomial.funext fun z => ?_
    have d1 : HasDerivAt (fun t : ℂ => ∏ i, (z - eval (x + t • v) (Y i))) (∑ i, (∏ l ∈ Finset.univ.erase i, (z - eval x (Y l))) * -(de x v (Y i))) 0 := by
      have := HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun i (t : ℂ) => z - eval (x + t • v) (Y i)) (f' := fun i => -(de x v (Y i))) (x := 0) fun i _ => by
        have := (deriv_curve (Y i) hl).const_sub z
        rwa [hx0] at this
      simpa using this
    have d2 : HasDerivAt (fun t : ℂ => z ^ N + ∑ j, (a j * eval (x + t • v) (f j) ^ b j) * z ^ (σ j : ℕ)) (∑ j, mu a b (Pm f x) j * (Jac f x *ᵥ v) j * z ^ (σ j : ℕ)) 0 := by
      refine (HasDerivAt.fun_sum fun j _ => ?_).const_add _
      have := (((deriv_curve (f j) hl).fun_pow (b j)).const_mul (a j)).mul_const (z ^ (σ j : ℕ))
      rw [hx0] at this
      refine this.congr_deriv ?_
      rw [hJ, mu]; simp only [Pm]; ring
    have h3 : (fun t : ℂ => ∏ i, (z - eval (x + t • v) (Y i))) = fun t : ℂ => z ^ N + ∑ j, (a j * eval (x + t • v) (f j) ^ b j) * z ^ (σ j : ℕ) := by
      funext t
      have := congrArg (Polynomial.eval z) (F.coef (x + t • v))
      simpa [chi, Polynomial.eval_prod, Polynomial.eval_finsetSum] using this
    rw [h3] at d1
    have h4 := d2.unique d1
    have h5 := congrArg (Polynomial.eval z) hm
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_neg] at h5
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [h4, show Polynomial.eval z (N0 %ₘ Ds N κ ε lc σ a b (Pm f x)) = - -Polynomial.eval z (N0 %ₘ dv κ ε lc (cs N σ a b (Pm f x))) by rw [neg_neg]; rfl, ← h5, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hv i]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Ds]; ring
  funext j
  have h6 := congrArg (fun p => Polynomial.coeff p (σ j)) key
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at h6
  rw [Polynomial.coeff_C_mul] at h6
  rw [Finset.sum_eq_single j (fun i _ hi => ite_eq_right fun h => hi (σ.injective (Fin.ext h)).symm) (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl] at h6
  rw [Pi.smul_apply, smul_eq_mul, Lc, mul_left_comm, ← h6, inv_mul_cancel_left₀ (F.mu_ne hs j)]

/-- the quotient depends on `x` by polynomials -/
theorem qhat (R : Polynomial (MvPolynomial (Fin n) ℂ)) : ∃ q : Polynomial (MvPolynomial (Fin n) ℂ),
    (∀ x, q.map (eval x) = Polynomial.C lc⁻¹ * ((cs N σ a b (Pm f x) * R.map (eval x)) /ₘ Ds N κ ε lc σ a b (Pm f x))) ∧
    (ε = 0 → ∀ x, ∑ i, (q.map (eval x)).eval (eval x (Y i)) = 0) := by
  have hm := (dv_monic F.hκ F.hε F.hN F.hn F.hlc F.hlc0 (chi_coeff Y).1 (chi_coeff Y).2).1
  have hq : ∀ x, (Polynomial.C (C lc⁻¹) * ((chi Y * R) /ₘ dv κ ε lc (chi Y))).map (eval x) = Polynomial.C lc⁻¹ * ((cs N σ a b (Pm f x) * R.map (eval x)) /ₘ Ds N κ ε lc σ a b (Pm f x)) := by
    intro x
    have h1 : (dv κ ε lc (chi Y)).map (eval x) = Ds N κ ε lc σ a b (Pm f x) := by
      have h2 : ((aeval x : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ).toRingHom) = eval x := MvPolynomial.ringHom_ext (fun a => by simp) fun i => by simp
      have h3 := dv_map (aeval x : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ) κ ε lc (chi Y)
      rw [h2, chi_map, F.cs_eq] at h3
      exact h3
    rw [Polynomial.map_mul, Polynomial.map_C, eval_C, Polynomial.map_divByMonic _ hm, h1, Polynomial.map_mul, chi_map, F.cs_eq]
  refine ⟨_, hq, fun h0 x => ?_⟩
  rw [hq]
  have h1 := motion F.hκ F.hε F.hN F.hn F.hlc F.hlc0 (fun i => eval x (Y i)) (N0 := cs N σ a b (Pm f x) * R.map (eval x)) (by rw [F.cs_eq]; exact dvd_mul_right _ _)
  rw [F.cs_eq] at h1
  have hN := F.hN
  have h2 := (lag_deg (fun i => eval x (Y i)) (fun i => (Polynomial.C lc⁻¹ * Polynomial.X ^ ε * ((cs N σ a b (Pm f x) * R.map (eval x)) /ₘ dv κ ε lc (cs N σ a b (Pm f x)))).eval (eval x (Y i))) (by omega)).2
  rw [h1, h0, pow_zero, mul_one] at h2
  subst h0
  refine h2.symm.trans ?_
  rw [Polynomial.coeff_neg, neg_eq_zero]
  refine Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (Polynomial.degree_modByMonic_lt _ (F.Ds_monic (Pm f x)).1) ?_)
  change (Ds N κ 0 lc σ a b (Pm f x)).degree ≤ _
  rw [Polynomial.degree_eq_natDegree (F.Ds_monic _).1.ne_zero]
  exact_mod_cast (by rw [F.Ds_deg]; omega : (Ds N κ 0 lc σ a b (Pm f x)).natDegree ≤ N - 1)

/-- **the general formula**: `Θ` is the field with which the zeros `Y_i` of `χ` move with the speeds `(-1)^k h Y_i^ε q(Y_i)`, `χ u^k = q D + r` -/
theorem core (S : Setting W f d θ ds last h) {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (hM : IsPencil f θ last M0 M1) {k : ℕ} (hk : 1 ≤ k)
    (hlift : ∀ q : Polynomial (MvPolynomial (Fin n) ℂ), (ε = 0 → ∀ x, ∑ i, (q.map (eval x)).eval (eval x (Y i)) = 0) →
      ∃ G : Fin n → MvPolynomial (Fin n) ℂ, ∀ x i, de x (fun s => eval x (G s)) (Y i) = c * (eval x (Y i) ^ ε * (q.map (eval x)).eval (eval x (Y i))))
    {G : Fin n → MvPolynomial (Fin n) ℂ} (hG : ∀ x i, de x (fun s => eval x (G s)) (Y i) =
      c * (eval x (Y i) ^ ε * (Polynomial.C lc⁻¹ * ((cs N σ a b (Pm f x) * us N κ σ a b (Pm f x) ^ k) /ₘ Ds N κ ε lc σ a b (Pm f x))).eval (eval x (Y i)))) (x : Fin n → ℂ) :
    Theta f θ last h M0 M1 k x = fun s => (-1) ^ k * (h / c) * eval x (G s) := by
  choose q hq hq0 using fun j : Fin n => F.qhat (Polynomial.X ^ (σ j : ℕ))
  choose H hH using fun j => hlift (q j) (hq0 j)
  let B : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ := fun s => Matrix.of fun i j => Lc N κ ε lc σ a b s (us N κ σ a b s * (Polynomial.C (mu a b s j) * Polynomial.X ^ (σ j : ℕ))) i
  let K : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ := fun s => Matrix.of fun i j => c * Lc N κ ε lc σ a b s (Polynomial.X ^ κ * Polynomial.X ^ (σ j : ℕ)) i
  have hB : ∀ s, Pg κ σ s → ∀ p, B s *ᵥ Lc N κ ε lc σ a b s p = Lc N κ ε lc σ a b s (us N κ σ a b s * p) := fun s hs p => F.mult_mat hs _ p
  have hrw : ∀ (x : Fin n → ℂ) (y : ℂ) (p : Polynomial ℂ), c * (y ^ ε * (Polynomial.C lc⁻¹ * p).eval y) = c * (Polynomial.C lc⁻¹ * Polynomial.X ^ ε * p).eval y := fun x y p => by
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; ring
  -- a polynomial that is not 0 and that vanishes at the points that are not good
  let g : MvPolynomial (Fin n) ℂ := ∏ j, f j
  have hg : g ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ h0 => ?_
    obtain ⟨x, hx⟩ := (inv_facts S).2.1 (Pi.single j 1)
    have := congrFun hx j
    simp [Pm, h0] at this
  have hgood : ∀ x, eval x g ≠ 0 → Pg κ σ (Pm f x) := fun x hx _ j _ hj => hx (by
    simp only [g, map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ j) hj)
  have hU : ∀ s, Pg κ σ s → Um last M0 M1 s = B s := by
    refine Um_ident S hM H B K (Pg κ σ) (fun x hs => ?_) (fun s hs t => ⟨F.Pg_line hs t, ?_, ?_⟩) (fun s hs => ?_) hg hgood
    · refine Matrix.ext_of_mulVec_single fun j => ?_
      have e1 : (Jac f x * Fm H x) *ᵥ Pi.single j 1 = Jac f x *ᵥ fun s => eval x (H j s) := by rw [← mulVec_mulVec]; congr 1; funext s; simp [Fm]
      have e2 : (B (Pm f x) * K (Pm f x)) *ᵥ Pi.single j 1 = B (Pm f x) *ᵥ (c • Lc N κ ε lc σ a b (Pm f x) (Polynomial.X ^ κ * Polynomial.X ^ (σ j : ℕ))) := by rw [← mulVec_mulVec]; congr 1; funext s; simp [K]
      rw [e1, e2, mulVec_smul, hB _ hs]
      rw [F.jac_motion hs (N0 := cs N σ a b (Pm f x) * Polynomial.X ^ (σ j : ℕ)) (dvd_mul_right _ _) fun i => by
        rw [hH j x i, hq, hrw x]; simp]
      congr 1
      refine F.Lc_congr _ ?_
      have h5 := dvd_mul_of_dvd_left (F.u_chi (Pm f x)) (-(Polynomial.X ^ (σ j : ℕ)))
      refine h5.trans (dvd_of_eq ?_); ring
    · ext i j
      simp only [B, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply]
      rw [F.Lc_line, F.us_line, F.mu_line, add_mul, F.Lc_add, F.Lc_smul, F.Lc_basis hs, Pi.add_apply, Pi.smul_apply, Matrix.one_apply, Pi.single_apply]
    · ext i j
      simp only [K, Matrix.of_apply]; rw [F.Lc_line]
    · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      intro h0
      obtain ⟨v, hv, hv'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      let p : Polynomial ℂ := ∑ j, Polynomial.C (v j) * Polynomial.X ^ (σ j : ℕ)
      have h1 : Lc N κ ε lc σ a b s (Polynomial.X ^ κ * p) = 0 := by
        have h2 : c • Lc N κ ε lc σ a b s (Polynomial.X ^ κ * p) = 0 := by
          rw [← hv', Finset.mul_sum, F.Lc_sum]
          funext i
          rw [Pi.smul_apply, Finset.sum_apply, mulVec, dotProduct, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_left_comm, F.Lc_smul]; simp only [K, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]; ring
        exact (smul_eq_zero.mp h2).resolve_left F.hc
      have h2 : Ds N κ ε lc σ a b s ∣ Polynomial.X ^ κ * p := by
        rw [← Polynomial.modByMonic_eq_zero_iff_dvd (F.Ds_monic s).1, F.expand hs, h1]; simp
      have h3 := (F.cop hs).dvd_of_dvd_mul_left h2
      have h4 : p.degree < (Ds N κ ε lc σ a b s).degree := by
        rw [Polynomial.degree_eq_natDegree (F.Ds_monic s).1.ne_zero, F.Ds_deg]
        refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun j _ => ?_)
        exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (Nat.cast_lt.mpr (σ j).2)
      have h5 := Polynomial.eq_zero_of_dvd_of_degree_lt h3 h4
      refine hv (funext fun j => ?_)
      have h6 := congrArg (fun p => Polynomial.coeff p (σ j)) h5
      simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at h6
      rwa [Finset.sum_eq_single j (fun i _ hi => ite_eq_right fun h => hi (σ.injective (Fin.ext h)).symm) (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl] at h6
  -- the comparison
  obtain ⟨T, hT, -⟩ := proposition_map S hM hk
  have hz := field_zero S hg (fun s => T s - C ((-1) ^ k * (h / c)) * G s) fun x hx => by
    have hs := hgood x hx
    have e0 : (fun s => eval x (T s - C ((-1) ^ k * (h / c)) * G s)) = Theta f θ last h M0 M1 k x - ((-1 : ℂ) ^ k * (h / c)) • fun s => eval x (G s) := by
      rw [← hT]; funext s; simp
    have e1 : Jac f x *ᵥ Theta f θ last h M0 M1 k x = ((-1 : ℂ) ^ k * h) • Lc N κ ε lc σ a b (Pm f x) (cs N σ a b (Pm f x) * us N κ σ a b (Pm f x) ^ k) := by
      rw [Theta, mulVec_smul, mulVec_mulVec, ← Matrix.mul_assoc, (lemma_linear S hM).2.2.2.1 x, ← pow_succ', hU _ hs]
      congr 1
      have h7 : ∀ m : ℕ, B (Pm f x) ^ m *ᵥ en last = Lc N κ ε lc σ a b (Pm f x) (us N κ σ a b (Pm f x) ^ m * Polynomial.X ^ κ) := by
        intro m
        induction m with
        | zero =>
          have := F.Lc_basis hs last
          rw [mu, F.al, F.bl, F.sl] at this
          rw [pow_zero, one_mulVec, pow_zero, one_mul, en, ← this]; simp
        | succ m ih => rw [pow_succ', ← mulVec_mulVec, ih, hB _ hs, pow_succ', mul_assoc]
      rw [h7]
      refine F.Lc_congr _ ((dvd_mul_of_dvd_left (F.u_chi (Pm f x)) (us N κ σ a b (Pm f x) ^ k)).trans (dvd_of_eq ?_))
      ring
    have e2 := F.jac_motion hs (N0 := cs N σ a b (Pm f x) * us N κ σ a b (Pm f x) ^ k) (dvd_mul_right _ _) fun i => (hG x i).trans (hrw x _ _)
    rw [e0, mulVec_sub, mulVec_smul, e1, e2, smul_smul, mul_assoc, div_mul_cancel₀ _ F.hc, sub_self]
  rw [← hT]
  funext s
  have := congrArg (eval x) (hz s)
  simp only [map_sub, map_mul, eval_C, map_zero] at this
  exact sub_eq_zero.mp this

/-- the Coxeter number: `h = D (N - κ)` if the `Y_i` are homogeneous of degree `D` -/
theorem h_eq (S : Setting W f d θ ds last h) {D : ℕ} (hY : ∀ (t : ℂ) x i, eval (t • x) (Y i) = t ^ D * eval x (Y i)) : h = D * (N - κ) := by
  obtain ⟨x, hx⟩ := (inv_facts S).2.1 (Pi.single last 1)
  have hx1 : eval x (f last) = 1 := by have := congrFun hx last; simpa [Pm] using this
  have h1 : eval ((2 : ℂ) • x) (f last) = 2 ^ h * eval x (f last) := by rw [S.top]; exact NCL.Dat.hom_eval (S.inv.hom last) 2 x
  have hc : ∀ x, (chi fun i => eval x (Y i)).coeff κ = eval x (f last) := fun x => by
    have hN := F.hN
    have h2 := F.hκ
    have h3 := F.hε
    have h4 := (σ last).2
    have h5 := F.sl
    rw [F.coef x, Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right (by omega), zero_add, Polynomial.finsetSum_coeff, Finset.sum_eq_single last]
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left h5.symm, F.al, F.bl]; simp
    · intro i _ hi
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right fun h => hi (σ.injective (Fin.ext (h.symm.trans h5.symm)))]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : (chi fun i => eval ((2 : ℂ) • x) (Y i)).comp (Polynomial.C ((2 : ℂ) ^ D) * Polynomial.X) = Polynomial.C (((2 : ℂ) ^ D) ^ N) * chi fun i => eval x (Y i) := by
    refine Polynomial.funext fun z => ?_
    simp only [chi, Polynomial.eval_comp, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_sub, hY]
    rw [show ((2 : ℂ) ^ D) ^ N = ∏ _i : Fin N, (2 : ℂ) ^ D by simp, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring
  have h3 := congrArg (fun p => Polynomial.coeff p κ) h2
  simp only [Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_C_mul] at h3
  rw [hc, hc, h1, hx1, mul_one, mul_one, ← pow_mul, ← pow_mul, ← pow_add] at h3
  have h4 : h + D * κ = D * N := by
    have h5 : ((2 ^ (h + D * κ) : ℕ) : ℂ) = ((2 ^ (D * N) : ℕ) : ℂ) := by push_cast; exact h3
    exact Nat.pow_right_injective le_rfl (Nat.cast_injective h5)
  rw [Nat.mul_sub]; omega

/-- the quotient of the printed division is the quotient of the general formula -/
theorem quot_eq (s : Fin n → ℂ) {N0 q r : Polynomial ℂ} (h1 : N0 = q * (Polynomial.X ^ ε * Polynomial.derivative (cs N σ a b s) - (κ : Polynomial ℂ) * cs N σ a b s) + r) (h2 : r.degree < n) :
    Polynomial.C lc⁻¹ * (N0 /ₘ Ds N κ ε lc σ a b s) = q := by
  have h3 := (Polynomial.div_modByMonic_unique (f := N0) (Polynomial.C lc * q) r (F.Ds_monic s).1 ⟨?_, ?_⟩).1
  · rw [h3, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ F.hlc0]; simp
  · rw [h1, ← dv_mul κ ε F.hlc0, Ds]; ring
  · rwa [Polynomial.degree_eq_natDegree (F.Ds_monic s).1.ne_zero, F.Ds_deg]

end

end Fam8

/-! ## Part 4: the three families -/
theorem ev_ev (q : Polynomial (MvPolynomial (Fin n) ℂ)) (y : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) : (q.map (eval x)).eval (eval x y) = eval x (q.eval y) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]

theorem chi_sum {N : ℕ} (y : Fin N → ℂ) : chi y = Polynomial.X ^ N + ∑ m : Fin N, Polynomial.C ((chi y).coeff m) * Polynomial.X ^ (m : ℕ) := by
  have h1 := (chi_monic y).as_sum
  rw [chi_deg, Finset.sum_range] at h1
  exact h1

theorem de_pow (x v : Fin n → ℂ) (i : Fin n) (e : ℕ) : de x v (X i ^ e) = e * x i ^ (e - 1) * v i := by
  simp only [de, pderiv_pow, pderiv_X, map_mul, map_natCast, map_pow, eval_X]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- the lifting for `Y_i = x_i^e` -/
theorem lift_pow {e : ℕ} (he : e ≠ 0) {G : Fin n → MvPolynomial (Fin n) ℂ} {x : Fin n → ℂ} {p : ℂ} {i : Fin n} (h : eval x (G i) = x i * p) : de x (fun s => eval x (G s)) (X i ^ e) = (e : ℂ) * (eval x (X i ^ e) ^ 1 * p) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
  rw [de_pow, h]; simp; ring

/-- **(B), the group `G(e,1,n)`** -/
theorem explicit_B {e : ℕ} (he : e ≠ 0) (S : Setting W f d θ ds last h) {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (hM : IsPencil f θ last M0 M1) {k : ℕ} (hk : 1 ≤ k)
    (σ : Equiv.Perm (Fin n)) (hσ : (σ last : ℕ) = 0) (hf : ∀ x j, eval x (f j) = (∏ i, (Polynomial.X - Polynomial.C (x i ^ e))).coeff (σ j)) (x : Fin n → ℂ) {q r : Polynomial ℂ}
    (hq : (∏ i, (Polynomial.X - Polynomial.C (x i ^ e))) ^ (k + 1) = q * (Polynomial.X * Polynomial.derivative (∏ i, (Polynomial.X - Polynomial.C (x i ^ e)))) + r) (hr : r.degree < n) :
    h = e * n ∧ ∀ i, Theta f θ last h M0 M1 k x i = (-1) ^ k * n * x i * q.eval (x i ^ e) := by
  have hn : 0 < n := last.pos
  have hY : ∀ (x : Fin n → ℂ), (fun i => eval x ((X i : MvPolynomial (Fin n) ℂ) ^ e)) = fun i => x i ^ e := fun x => by simp
  have F : Fam8 f last n 0 1 n e (fun i => (X i : MvPolynomial (Fin n) ℂ) ^ e) σ (fun _ => 1) fun _ => 1 := by
    refine ⟨Nat.zero_le _, le_rfl, rfl, hn, by simp, by exact_mod_cast hn.ne', by exact_mod_cast he, by simp, by simp, by simp, rfl, rfl, hσ, fun x => ?_⟩
    rw [hY, chi_sum, ← Equiv.sum_comp σ]
    simp only [hf, chi, one_mul, pow_one]
  have hh : h = e * n := F.h_eq S fun t x i => by simp [mul_pow]
  refine ⟨hh, ?_⟩
  have hcs : ∀ x, Fam8.cs n σ (fun _ => 1) (fun _ => 1) (Pm f x) = ∏ i, (Polynomial.X - Polynomial.C (x i ^ e)) := fun x => by rw [← F.cs_eq, hY]; rfl
  obtain ⟨qh, hqh, -⟩ := F.qhat (chi (fun i => (X i : MvPolynomial (Fin n) ℂ) ^ e) ^ k)
  have hR : ∀ x, (chi (fun i => (X i : MvPolynomial (Fin n) ℂ) ^ e) ^ k).map (eval x) = Fam8.us n 0 σ (fun _ => 1) (fun _ => 1) (Pm f x) ^ k := fun x => by
    rw [Polynomial.map_pow, chi_map, F.cs_eq, Fam8.us, ite_eq_left rfl]
  have hG : ∀ (q : Polynomial (MvPolynomial (Fin n) ℂ)) x i, eval x (X i * q.eval (X i ^ e)) = x i * (q.map (eval x)).eval (eval x (X i ^ e)) := fun q x i => by rw [ev_ev]; simp
  have h1 := F.core S hM hk (fun q _ => ⟨fun i => X i * q.eval (X i ^ e), fun x i => lift_pow he (hG q x i)⟩) (G := fun i => X i * qh.eval (X i ^ e))
    (fun x i => by rw [← hR, ← hqh]; exact lift_pow he (hG qh x i)) x
  intro i
  rw [h1]
  have h2 : qh.map (eval x) = q := by
    rw [hqh, hR]
    refine F.quot_eq _ (r := r) ?_ hr
    rw [Fam8.us, ite_eq_left rfl, hcs, ← pow_succ', hq]; simp
  have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he
  simp only [hG, h2, hh]
  push_cast; simp only [map_pow, eval_X]; field_simp

/-- **(C), the group `G(e,e,n)`** -/
theorem explicit_C {e : ℕ} (he : e ≠ 0) (hn2 : 2 ≤ n) (S : Setting W f d θ ds last h) {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (hM : IsPencil f θ last M0 M1) {k : ℕ} (hk : 1 ≤ k)
    (σ : Equiv.Perm (Fin n)) (hσ : (σ last : ℕ) = 1) (hf : ∀ x j, eval x (f j) = if (σ j : ℕ) = 0 then ∏ i, x i else (∏ i, (Polynomial.X - Polynomial.C (x i ^ e))).coeff (σ j)) (x : Fin n → ℂ) {q r : Polynomial ℂ}
    (hq : (∏ i, (Polynomial.X - Polynomial.C (x i ^ e))) * Polynomial.derivative (∏ i, (Polynomial.X - Polynomial.C (x i ^ e))) ^ k =
      q * (Polynomial.X * Polynomial.derivative (∏ i, (Polynomial.X - Polynomial.C (x i ^ e))) - ∏ i, (Polynomial.X - Polynomial.C (x i ^ e))) + r) (hr : r.degree < n) :
    h = e * (n - 1) ∧ ∀ i, Theta f θ last h M0 M1 k x i = (-1) ^ k * (n - 1) * x i * q.eval (x i ^ e) := by
  have hn : 0 < n := last.pos
  have hY : ∀ (x : Fin n → ℂ), (fun i => eval x ((X i : MvPolynomial (Fin n) ℂ) ^ e)) = fun i => x i ^ e := fun x => by simp
  have hlc : ((n : ℂ) - 1) ≠ 0 := by
    have : ((n - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n - 1 ≠ 0)
    rwa [Nat.cast_sub hn, Nat.cast_one] at this
  let a : Fin n → ℂ := fun j => if (σ j : ℕ) = 0 then (-1) ^ n else 1
  let b : Fin n → ℕ := fun j => if (σ j : ℕ) = 0 then e else 1
  have F : Fam8 f last n 1 1 (n - 1) e (fun i => (X i : MvPolynomial (Fin n) ℂ) ^ e) σ a b := by
    refine ⟨le_rfl, le_rfl, rfl, hn, by simp, hlc, by exact_mod_cast he, fun j => ?_, fun j => ?_, fun j hj => ⟨rfl, ?_⟩, ?_, ?_, hσ, fun x => ?_⟩
    · simp only [a]; split_ifs <;> simp
    · simp only [b]; split_ifs <;> simp [he]
    · by_contra h; exact hj (ite_eq_right h)
    · exact ite_eq_right (by rw [hσ]; exact one_ne_zero)
    · exact ite_eq_right (by rw [hσ]; exact one_ne_zero)
    · rw [hY, chi_sum, ← Equiv.sum_comp σ]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 2
      rw [hf]
      by_cases h : (σ j : ℕ) = 0
      · simp only [a, b, ite_eq_left h, h]
        rw [Polynomial.coeff_zero_eq_eval_zero, chi, Polynomial.eval_prod, ite_eq_left trivial, ← Finset.prod_pow, show ((-1 : ℂ)) ^ n = ∏ _i : Fin n, (-1 : ℂ) by simp, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by simp
      · simp only [a, b, ite_eq_right h, one_mul, pow_one, chi]
  have hh : h = e * (n - 1) := F.h_eq S fun t x i => by simp [mul_pow]
  refine ⟨hh, ?_⟩
  have hcs : ∀ x, Fam8.cs n σ a b (Pm f x) = ∏ i, (Polynomial.X - Polynomial.C (x i ^ e)) := fun x => by rw [← F.cs_eq, hY]; rfl
  obtain ⟨qh, hqh, -⟩ := F.qhat (Polynomial.derivative (chi (fun i => (X i : MvPolynomial (Fin n) ℂ) ^ e)) ^ k)
  have hR : ∀ x, (Polynomial.derivative (chi (fun i => (X i : MvPolynomial (Fin n) ℂ) ^ e)) ^ k).map (eval x) = Fam8.us n 1 σ a b (Pm f x) ^ k := fun x => by
    rw [Polynomial.map_pow, ← Polynomial.derivative_map, chi_map, F.cs_eq, Fam8.us, ite_eq_right one_ne_zero]
  have hG : ∀ (q : Polynomial (MvPolynomial (Fin n) ℂ)) x i, eval x (X i * q.eval (X i ^ e)) = x i * (q.map (eval x)).eval (eval x (X i ^ e)) := fun q x i => by rw [ev_ev]; simp
  have h1 := F.core S hM hk (fun q _ => ⟨fun i => X i * q.eval (X i ^ e), fun x i => lift_pow he (hG q x i)⟩) (G := fun i => X i * qh.eval (X i ^ e))
    (fun x i => by rw [← hR, ← hqh]; exact lift_pow he (hG qh x i)) x
  intro i
  rw [h1]
  have h2 : qh.map (eval x) = q := by
    rw [hqh, hR]
    refine F.quot_eq _ (r := r) ?_ hr
    rw [Fam8.us, ite_eq_right one_ne_zero, hcs, hq]; simp
  have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he
  simp only [hG, h2, hh]
  rw [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]
  simp only [map_pow, eval_X]; field_simp

/-- **(A), the group `S_(n+1)`** on the space of the vectors with the coordinate sum 0, in any linear coordinates `φ` -/
theorem explicit_A (S : Setting W f d θ ds last h) {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (hM : IsPencil f θ last M0 M1) {k : ℕ} (hk : 1 ≤ k)
    (φ : (Fin n → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) (hφ : Function.Injective φ) (hφ' : ∀ y, (∃ x, φ x = y) ↔ ∑ i, y i = 0)
    (σ : Equiv.Perm (Fin n)) (hσ : (σ last : ℕ) = 0) (hf : ∀ x j, eval x (f j) = (∏ i, (Polynomial.X - Polynomial.C (φ x i))).coeff (σ j)) (x : Fin n → ℂ) {q r : Polynomial ℂ}
    (hq : (∏ i, (Polynomial.X - Polynomial.C (φ x i))) ^ (k + 1) = q * Polynomial.derivative (∏ i, (Polynomial.X - Polynomial.C (φ x i))) + r) (hr : r.degree < n) :
    h = n + 1 ∧ ∀ i, φ (Theta f θ last h M0 M1 k x) i = (-1) ^ k * (n + 1) * q.eval (φ x i) := by
  have hn : 0 < n := last.pos
  let Y : Fin (n + 1) → MvPolynomial (Fin n) ℂ := fun i => ∑ j, C (φ (Pi.single j 1) i) * X j
  have hφs : ∀ v i, φ v i = ∑ j, φ (Pi.single j 1) i * v j := fun v i => by
    conv_lhs => rw [show v = ∑ j, v j • (Pi.single j 1 : Fin n → ℂ) by funext s; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hY : ∀ x i, eval x (Y i) = φ x i := fun x i => by rw [hφs]; simp [Y]
  have hY' : ∀ (x : Fin n → ℂ), (fun i => eval x (Y i)) = φ x := fun x => funext (hY x)
  have hdY : ∀ x v i, de x v (Y i) = φ v i := fun x v i => by
    rw [hφs, de]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [Y, Pi.single_apply]
  have F : Fam8 f last (n + 1) 0 0 (n + 1) 1 Y σ (fun _ => 1) fun _ => 1 := by
    refine ⟨le_rfl, Nat.zero_le _, rfl, hn, by simp, by exact_mod_cast n.succ_ne_zero, one_ne_zero, by simp, by simp, by simp, rfl, rfl, hσ, fun x => ?_⟩
    rw [hY', chi_sum, Fin.sum_univ_castSucc, ← Equiv.sum_comp σ]
    have h0 : (chi (φ x)).coeff n = 0 := by
      have h1 := Polynomial.prod_X_sub_C_coeff_card_pred Finset.univ (φ x) (by simp)
      rw [Finset.card_fin, Nat.add_sub_cancel, (hφ' (φ x)).mp ⟨x, rfl⟩, neg_zero] at h1
      exact h1
    rw [chi] at h0
    simp only [Fin.val_last, hf, one_mul, pow_one, Fin.val_castSucc, chi, h0]; simp
  have hh : h = n + 1 := by
    have := F.h_eq S (D := 1) fun t x i => by rw [hY, hY, map_smul]; simp
    omega
  refine ⟨hh, ?_⟩
  have hcs : ∀ x, Fam8.cs (n + 1) σ (fun _ => 1) (fun _ => 1) (Pm f x) = ∏ i, (Polynomial.X - Polynomial.C (φ x i)) := fun x => by rw [← F.cs_eq, hY']; rfl
  have hlift : ∀ q : Polynomial (MvPolynomial (Fin n) ℂ), ((0 : ℕ) = 0 → ∀ x, ∑ i, (q.map (eval x)).eval (eval x (Y i)) = 0) →
      ∃ G : Fin n → MvPolynomial (Fin n) ℂ, ∀ x i, de x (fun s => eval x (G s)) (Y i) = 1 * (eval x (Y i) ^ 0 * (q.map (eval x)).eval (eval x (Y i))) := by
    intro q hq
    obtain ⟨ψ, hψ⟩ := φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hφ)
    have hψs : ∀ v i, ψ v i = ∑ j, ψ (Pi.single j 1) i * v j := fun v i => by
      conv_lhs => rw [show v = ∑ j, v j • (Pi.single j 1 : Fin (n + 1) → ℂ) by funext s; simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    refine ⟨fun s => ∑ i, C (ψ (Pi.single i 1) s) * q.eval (Y i), fun x i => ?_⟩
    have h1 : (fun s => eval x (∑ i, C (ψ (Pi.single i 1) s) * q.eval (Y i))) = ψ fun i => (q.map (eval x)).eval (eval x (Y i)) := by
      funext s; rw [hψs]; simp
    obtain ⟨u, hu⟩ := (hφ' fun i => (q.map (eval x)).eval (eval x (Y i))).mpr (hq rfl x)
    rw [h1, hdY, ← hu, show ψ (φ u) = u from LinearMap.congr_fun hψ u, hu]; simp
  obtain ⟨qh, hqh, hqh0⟩ := F.qhat (chi Y ^ k)
  have hR : ∀ x, (chi Y ^ k).map (eval x) = Fam8.us (n + 1) 0 σ (fun _ => 1) (fun _ => 1) (Pm f x) ^ k := fun x => by
    rw [Polynomial.map_pow, chi_map, F.cs_eq, Fam8.us, ite_eq_left rfl]
  obtain ⟨G, hG⟩ := hlift qh hqh0
  have h1 := F.core S hM hk hlift (G := G) (fun x i => by rw [← hR, ← hqh]; exact hG x i) x
  intro i
  have h2 : qh.map (eval x) = q := by
    rw [hqh, hR]
    refine F.quot_eq _ (r := r) ?_ hr
    rw [Fam8.us, ite_eq_left rfl, hcs, ← pow_succ', hq]; simp
  have h3 := hG x i
  rw [hdY, h2, hY] at h3
  have h4 : Theta f θ last h M0 M1 k x = ((-1 : ℂ) ^ k * (h / 1)) • fun s => eval x (G s) := h1
  rw [h4, map_smul, Pi.smul_apply, h3, hh, smul_eq_mul]
  push_cast; ring

end PLP8

namespace PLP8

open NCL NCL.CRG NCL.CRG.Rp ComplexParking.WellGen ComplexParking.Printed

variable {n : ℕ}

section grp

variable {N : ℕ}

/-- in the coordinates `φ` the matrix `g` permutes the coordinates by `τ` and multiplies them by the numbers `z_i` -/
def Acts (φ : (Fin n → ℂ) →ₗ[ℂ] (Fin N → ℂ)) (g : GL (Fin n) ℂ) (τ : Equiv.Perm (Fin N)) (z : Fin N → ℂˣ) : Prop :=
  ∀ x i, φ ((g : Matrix (Fin n) (Fin n) ℂ) *ᵥ x) i = z i * φ x (τ⁻¹ i)

theorem Acts.mul {φ : (Fin n → ℂ) →ₗ[ℂ] (Fin N → ℂ)} {g g' : GL (Fin n) ℂ} {τ τ' : Equiv.Perm (Fin N)} {z z' : Fin N → ℂˣ} (h : Acts φ g τ z) (h' : Acts φ g' τ' z') :
    Acts φ (g * g') (τ * τ') fun i => z i * z' (τ⁻¹ i) := by
  intro x i
  rw [Units.val_mul, ← mulVec_mulVec, h, h', _root_.mul_inv_rev, Units.val_mul, mul_assoc]; rfl

theorem Acts.one (φ : (Fin n → ℂ) →ₗ[ℂ] (Fin N → ℂ)) : Acts φ 1 1 fun _ => 1 := fun x i => by simp

theorem Acts.inv {φ : (Fin n → ℂ) →ₗ[ℂ] (Fin N → ℂ)} {g : GL (Fin n) ℂ} {τ : Equiv.Perm (Fin N)} {z : Fin N → ℂˣ} (h : Acts φ g τ z) : Acts φ g⁻¹ τ⁻¹ fun i => (z (τ i))⁻¹ := by
  intro x i
  have h1 := h ((g⁻¹ : GL (Fin n) ℂ) *ᵥ x) (τ i)
  rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec, show τ⁻¹ (τ i) = i from τ.symm_apply_apply i] at h1
  change _ = _ * φ x (τ i)
  rw [h1]; simp

theorem Acts.uniq {φ : (Fin n → ℂ) →ₗ[ℂ] (Fin N → ℂ)} (hφ : Function.Injective φ) {g g' : GL (Fin n) ℂ} {τ : Equiv.Perm (Fin N)} {z : Fin N → ℂˣ} (h : Acts φ g τ z) (h' : Acts φ g' τ z) : g = g' := by
  refine Units.ext (Matrix.mulVec_injective (funext fun x => hφ (funext fun i => ?_)))
  rw [h, h']

/-- the group of all matrices that permute the coordinates and multiply them by `e`-th roots of 1, with the product 1 if `δ` -/
def Wg (φ : (Fin n → ℂ) →ₗ[ℂ] (Fin N → ℂ)) (e : ℕ) (δ : Prop) : Subgroup (GL (Fin n) ℂ) where
  carrier := {g | ∃ (τ : Equiv.Perm (Fin N)) (z : Fin N → ℂˣ), (∀ i, z i ^ e = 1) ∧ (δ → ∏ i, z i = 1) ∧ Acts φ g τ z}
  mul_mem' := by
    rintro g g' ⟨τ, z, h1, h2, h3⟩ ⟨τ', z', h1', h2', h3'⟩
    refine ⟨_, _, fun i => by rw [mul_pow, h1, h1', one_mul], fun hδ => ?_, h3.mul h3'⟩
    rw [Finset.prod_mul_distrib, h2 hδ, Equiv.prod_comp τ⁻¹ z', h2' hδ, one_mul]
  one_mem' := ⟨1, _, by simp, by simp, Acts.one φ⟩
  inv_mem' := by
    rintro g ⟨τ, z, h1, h2, h3⟩
    refine ⟨_, _, fun i => by rw [inv_pow, h1, inv_one], fun hδ => ?_, h3.inv⟩
    rw [Finset.prod_inv_distrib, Equiv.prod_comp τ z, h2 hδ, inv_one]

variable {φ : (Fin n → ℂ) →ₗ[ℂ] (Fin N → ℂ)} {e : ℕ} {δ : Prop}

theorem Wg_finite (hφ : Function.Injective φ) (he : e ≠ 0) : Finite (Wg φ e δ) := by
  haveI : NeZero e := ⟨he⟩
  choose τ z h1 h2 h3 using fun g : Wg φ e δ => g.2
  refine Finite.of_injective (β := Equiv.Perm (Fin N) × (Fin N → rootsOfUnity e ℂ)) (fun g => (τ g, fun i => ⟨z g i, h1 g i⟩)) fun g g' h => ?_
  have e1 : τ g = τ g' := congrArg Prod.fst h
  have e2 : z g = z g' := funext fun i => congrArg Subtype.val (congrFun (congrArg Prod.snd h) i)
  refine Subtype.ext ((h3 g).uniq hφ ?_)
  rw [e1, e2]; exact h3 g'

/-- a matrix that moves each vector along one line is a reflection -/
theorem refl_line (hφ : Function.Injective φ) (g : GL (Fin n) ℂ) (u : Fin N → ℂ) (h : ∀ x, ∃ a : ℂ, φ x - φ ((g : Matrix (Fin n) (Fin n) ℂ) *ᵥ x) = a • u) (h' : ∃ x, (g : Matrix (Fin n) (Fin n) ℂ) *ᵥ x ≠ x) :
    (1 - (g : Matrix (Fin n) (Fin n) ℂ)).rank = 1 := by
  refine le_antisymm ?_ (Nat.one_le_iff_ne_zero.mpr fun h0 => ?_)
  · have h1 : ((LinearMap.range (1 - (g : Matrix (Fin n) (Fin n) ℂ)).mulVecLin).map φ) ≤ Submodule.span ℂ {u} := by
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      obtain ⟨a, ha⟩ := h x
      rw [Matrix.mulVecLin_apply, sub_mulVec, one_mulVec, map_sub, ha]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
    have h2 := (Submodule.equivMapOfInjective φ hφ (LinearMap.range (1 - (g : Matrix (Fin n) (Fin n) ℂ)).mulVecLin)).finrank_eq
    rw [Matrix.rank, h2]
    exact (Submodule.finrank_mono h1).trans ((finrank_span_le_card ({u} : Set (Fin N → ℂ))).trans (by simp))
  · have h2 : LinearMap.range (1 - (g : Matrix (Fin n) (Fin n) ℂ)).mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h0
    obtain ⟨x, hx⟩ := h'
    have h3 : (1 - (g : Matrix (Fin n) (Fin n) ℂ)) *ᵥ x = 0 := (Submodule.mem_bot ℂ).mp (h2 ▸ ⟨_, rfl⟩)
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at h3; exact hx h3.symm

/-- the pair of factors `a` at `i`, `a⁻¹` at `j` -/
def pr2 (i j : Fin N) (a : ℂˣ) : Fin N → ℂˣ := Pi.mulSingle i a * Pi.mulSingle j a⁻¹

theorem refl_swap (hφ : Function.Injective φ) {g : GL (Fin n) ℂ} {i j : Fin N} (hij : i ≠ j) {a : ℂˣ} (h : Acts φ g (Equiv.swap i j) (pr2 i j a)) (h' : ∃ x, φ x i ≠ a * φ x j) :
    (1 - (g : Matrix (Fin n) (Fin n) ℂ)).rank = 1 := by
  have vi : pr2 i j a i = a := by simp [pr2, hij]
  have vj : pr2 i j a j = a⁻¹ := by simp [pr2, hij.symm]
  have vl : ∀ l, l ≠ i → l ≠ j → pr2 i j a l = 1 := fun l h1 h2 => by simp [pr2, h1, h2]
  refine refl_line hφ g (Pi.single i 1 - (a⁻¹ : ℂˣ) • Pi.single j 1) (fun x => ⟨φ x i - a * φ x j, ?_⟩) ?_
  · funext l
    rw [Pi.sub_apply, h, Equiv.swap_inv]
    by_cases h1 : l = i
    · subst h1; rw [vi, Equiv.swap_apply_left]; simp [hij]
    · by_cases h2 : l = j
      · subst h2; rw [vj, Equiv.swap_apply_right]; simp [h1, Units.smul_def]; field_simp; ring
      · rw [vl l h1 h2, Equiv.swap_apply_of_ne_of_ne h1 h2]; simp [h1, h2]
  · obtain ⟨x, hx⟩ := h'
    refine ⟨x, fun h1 => hx ?_⟩
    have h2 := h x i
    rwa [h1, vi, Equiv.swap_inv, Equiv.swap_apply_left] at h2

theorem refl_diag (hφ : Function.Injective φ) {g : GL (Fin n) ℂ} {i : Fin N} {a : ℂˣ} (ha : a ≠ 1) (h : Acts φ g 1 (Pi.mulSingle i a)) (h' : ∃ x, φ x i ≠ 0) :
    (1 - (g : Matrix (Fin n) (Fin n) ℂ)).rank = 1 := by
  refine refl_line hφ g (Pi.single i 1) (fun x => ⟨(1 - a) * φ x i, ?_⟩) ?_
  · funext l
    rw [Pi.sub_apply, h, inv_one, Equiv.Perm.one_apply]
    by_cases h1 : l = i
    · subst h1; simp; ring
    · simp [h1]
  · obtain ⟨x, hx⟩ := h'
    refine ⟨x, fun h1 => ha (Units.ext (mul_right_cancel₀ hx ?_))⟩
    have h2 := h x i
    rw [h1, Pi.mulSingle_eq_same, inv_one, Equiv.Perm.one_apply] at h2
    rw [← h2]; simp

/-- the closure of the reflections -/
def Cl (W : Subgroup (GL (Fin n) ℂ)) : Subgroup W := Subgroup.closure {r : W | IsRefl r}

theorem pr2_adm (i j : Fin N) {a : ℂˣ} (ha : a ^ e = 1) : (∀ l, pr2 i j a l ^ e = 1) ∧ ∏ l, pr2 i j a l = 1 := by
  constructor
  · intro l
    have h1 : ∀ (i l : Fin N) (b : ℂˣ), b ^ e = 1 → (Pi.mulSingle i b : Fin N → ℂˣ) l ^ e = 1 := fun i l b hb => by
      by_cases h : l = i
      · subst h; rw [Pi.mulSingle_eq_same, hb]
      · rw [Pi.mulSingle_eq_of_ne h, one_pow]
    rw [pr2, Pi.mul_apply, mul_pow, h1 _ _ _ ha, h1 _ _ _ (by rw [inv_pow, ha, inv_one]), one_mul]
  · simp only [pr2, Pi.mul_apply, Finset.prod_mul_distrib, Finset.prod_pi_mulSingle']; simp

/-- the group contains each permutation matrix, as a product of reflections -/
theorem perm_cl (hφ : Function.Injective φ) (hex : ∀ (i j : Fin N) (a : ℂˣ), i ≠ j → a ^ e = 1 → ∃ g : GL (Fin n) ℂ, Acts φ g (Equiv.swap i j) (pr2 i j a))
    (hsep : ∀ (i j : Fin N) (a : ℂˣ), i ≠ j → a ^ e = 1 → ∃ x, φ x i ≠ a * φ x j) :
    (∀ (i j : Fin N) (a : ℂˣ), i ≠ j → a ^ e = 1 → ∃ g : Wg φ e δ, Acts φ g (Equiv.swap i j) (pr2 i j a) ∧ IsRefl g) ∧
    ∀ τ : Equiv.Perm (Fin N), ∃ g : Wg φ e δ, Acts φ g τ (fun _ => 1) ∧ g ∈ Cl (Wg φ e δ) := by
  have h1 : ∀ (i j : Fin N) (a : ℂˣ), i ≠ j → a ^ e = 1 → ∃ g : Wg φ e δ, Acts φ g (Equiv.swap i j) (pr2 i j a) ∧ IsRefl g := by
    intro i j a hij ha
    obtain ⟨g, hg⟩ := hex i j a hij ha
    exact ⟨⟨g, _, _, (pr2_adm i j ha).1, fun _ => (pr2_adm i j ha).2, hg⟩, hg, refl_swap hφ hij hg (hsep i j a hij ha)⟩
  refine ⟨h1, fun τ => ?_⟩
  induction τ using Equiv.Perm.swap_induction_on with
  | one => exact ⟨1, Acts.one φ, Subgroup.one_mem _⟩
  | swap_mul τ i j hij ih =>
    obtain ⟨g, hg, hg'⟩ := ih
    obtain ⟨r, hr, hr'⟩ := h1 i j 1 hij (one_pow _)
    have e1 : pr2 i j 1 = fun _ => 1 := by simp [pr2]; rfl
    rw [e1] at hr
    refine ⟨r * g, ?_, Subgroup.mul_mem _ (Subgroup.subset_closure hr') hg'⟩
    have := hr.mul hg
    simpa using this

/-- the group is generated by its reflections -/
theorem Wg_gen (hφ : Function.Injective φ) (hex : ∀ (i j : Fin N) (a : ℂˣ), i ≠ j → a ^ e = 1 → ∃ g : GL (Fin n) ℂ, Acts φ g (Equiv.swap i j) (pr2 i j a))
    (hsep : ∀ (i j : Fin N) (a : ℂˣ), i ≠ j → a ^ e = 1 → ∃ x, φ x i ≠ a * φ x j) (i0 : Fin N)
    (hdiag : ∀ a : ℂˣ, a ^ e = 1 → a ≠ 1 → ¬δ → ∃ g : Wg φ e δ, Acts φ g 1 (Pi.mulSingle i0 a) ∧ IsRefl g) : Cl (Wg φ e δ) = ⊤ := by
  obtain ⟨h1, h2⟩ := perm_cl (δ := δ) hφ hex hsep
  let Q : (Fin N → ℂˣ) → Prop := fun z => ∃ g : Wg φ e δ, Acts φ g 1 z ∧ g ∈ Cl (Wg φ e δ)
  have Q1 : Q 1 := ⟨1, Acts.one φ, Subgroup.one_mem _⟩
  have Qm : ∀ z z', Q z → Q z' → Q (z * z') := by
    rintro z z' ⟨g, hg, hg'⟩ ⟨r, hr, hr'⟩
    refine ⟨g * r, ?_, Subgroup.mul_mem _ hg' hr'⟩
    have := hg.mul hr
    rw [mul_one] at this
    exact this
  have Qp : ∀ i a, a ^ e = 1 → Q (pr2 i i0 a) := by
    intro i a ha
    by_cases h : i = i0
    · have : pr2 i i0 a = 1 := by rw [h, pr2, ← Pi.mulSingle_mul]; simp
      rw [this]; exact Q1
    · obtain ⟨g, hg, hg'⟩ := h1 i i0 a h ha
      obtain ⟨r, hr, hr'⟩ := h2 (Equiv.swap i i0)
      refine ⟨g * r, ?_, Subgroup.mul_mem _ (Subgroup.subset_closure hg') hr'⟩
      have := hg.mul hr
      simpa using this
  have Qz : ∀ z : Fin N → ℂˣ, (∀ i, z i ^ e = 1) → (δ → ∏ i, z i = 1) → Q z := by
    intro z hz hz'
    have h3 : Q (∏ i, pr2 i i0 (z i)) := Finset.prod_induction _ Q Qm Q1 fun i _ => Qp i _ (hz i)
    have h4 : Q (Pi.mulSingle i0 (∏ i, z i)) := by
      by_cases h : ∏ i, z i = 1
      · rw [h, Pi.mulSingle_one]; exact Q1
      · obtain ⟨g, hg, hg'⟩ := hdiag (∏ i, z i) (by rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun i _ => hz i) h fun h' => h (hz' h')
        exact ⟨g, hg, Subgroup.subset_closure hg'⟩
    have h5 : z = (∏ i, pr2 i i0 (z i)) * Pi.mulSingle i0 (∏ i, z i) := by
      simp only [pr2, Finset.prod_mul_distrib]
      have h6 : ∏ i, (Pi.mulSingle i0 (z i)⁻¹ : Fin N → ℂˣ) = Pi.mulSingle i0 (∏ i, (z i)⁻¹) := (map_prod (MonoidHom.mulSingle (fun _ : Fin N => ℂˣ) i0) (fun i => (z i)⁻¹) Finset.univ).symm
      rw [Finset.univ_prod_mulSingle, h6, mul_assoc, ← Pi.mulSingle_mul, Finset.prod_inv_distrib]; simp
    rw [h5]; exact Qm _ _ h3 h4
  rw [eq_top_iff]
  rintro g -
  obtain ⟨τ, z, hz, hz', hg⟩ := g.2
  obtain ⟨a, ha, ha'⟩ := Qz z hz hz'
  obtain ⟨b, hb, hb'⟩ := h2 τ
  have : g = a * b := by
    refine Subtype.ext (hg.uniq hφ ?_)
    have := ha.mul hb
    simpa using this
  rw [this]; exact Subgroup.mul_mem _ ha' hb'

/-! ### Irreducibility -/
/-- a subspace that contains one difference `e_i - e_j` and is stable under the permutations contains all vectors with the sum 0 -/
theorem irr_A (hφ : Function.Injective φ) (hφ' : ∀ y, (∃ x, φ x = y) ↔ ∑ i, y i = 0) (hP : ∀ i j : Fin N, i ≠ j → ∃ g : Wg φ e δ, Acts φ g (Equiv.swap i j) fun _ => 1)
    (U : Submodule ℂ (Fin n → ℂ)) (hU : ∀ w : Wg φ e δ, ∀ x ∈ U, mat w *ᵥ x ∈ U) : U = ⊥ ∨ U = ⊤ := by
  by_cases h : U = ⊥
  · exact Or.inl h
  right
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp h
  let E : Fin N → Fin N → (Fin N → ℂ) := fun i j => Pi.single i 1 - Pi.single j 1
  -- the set of the pairs whose difference is in `U`
  let R : Fin N → Fin N → Prop := fun i j => ∃ u ∈ U, φ u = E i j
  have hsw : ∀ i j, φ v i ≠ φ v j → R i j := by
    intro i j hne
    have hij : i ≠ j := by rintro rfl; exact hne rfl
    obtain ⟨g, hg⟩ := hP i j hij
    refine ⟨(φ v i - φ v j)⁻¹ • (v - mat g *ᵥ v), U.smul_mem _ (U.sub_mem hv (hU g v hv)), ?_⟩
    funext l
    rw [map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, hg v l, Equiv.swap_inv]
    have h0 : φ v i - φ v j ≠ 0 := sub_ne_zero.mpr hne
    by_cases h1 : l = i
    · subst h1; simp [E, hij, h0]
    · by_cases h2 : l = j
      · subst h2; simp [E, h1]; field_simp; ring
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; simp [E, h1, h2]
  have hsum : ∑ i, φ v i = 0 := (hφ' _).mp ⟨v, rfl⟩
  have hR : ∀ i j, R i j := by
    intro i j
    by_cases h1 : φ v i = φ v j
    · obtain ⟨l, hl⟩ : ∃ l, φ v l ≠ φ v i := by
        by_contra h2; push Not at h2
        have h3 : φ v i = 0 := by
          rw [Finset.sum_congr rfl fun l _ => h2 l, Finset.sum_const, nsmul_eq_mul] at hsum
          exact (mul_eq_zero.mp hsum).resolve_left (by simpa using (Fin.pos i).ne')
        exact hv0 (hφ (by rw [map_zero]; funext l; rw [h2 l, h3]; rfl))
      obtain ⟨u, hu, hu'⟩ := hsw l i hl
      obtain ⟨u', hu1, hu2⟩ := hsw l j (by rw [← h1]; exact hl)
      exact ⟨u' - u, U.sub_mem hu1 hu, by rw [map_sub, hu', hu2]; simp only [E]; abel⟩
    · exact hsw i j h1
  rw [eq_top_iff]; rintro x -
  by_cases hN : Nonempty (Fin N)
  · obtain ⟨i0⟩ := hN
    choose u hu hu' using fun i => hR i i0
    have : x = ∑ i, φ x i • u i := hφ (by
      rw [map_sum]
      simp only [map_smul, hu', E, smul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_smul, (hφ' _).mp ⟨x, rfl⟩, zero_smul, sub_zero]
      funext l; simp [Finset.sum_apply, Pi.single_apply])
    rw [this]; exact U.sum_mem fun i _ => U.smul_mem _ (hu i)
  · have : x = 0 := hφ (funext fun l => (hN ⟨l⟩).elim)
    rw [this]; exact U.zero_mem

/-- the same for the monomial groups: here the diagonal elements separate the coordinates -/
theorem irr_BC (hP : ∀ i j : Fin n, i ≠ j → ∃ g : Wg (n := n) LinearMap.id e δ, Acts LinearMap.id g (Equiv.swap i j) fun _ => 1)
    (hD : ∀ (U : Submodule ℂ (Fin n → ℂ)), (∀ w : Wg (n := n) LinearMap.id e δ, ∀ x ∈ U, mat w *ᵥ x ∈ U) → ∀ v ∈ U, ∀ i, v i ≠ 0 → (Pi.single i 1 : Fin n → ℂ) ∈ U)
    (U : Submodule ℂ (Fin n → ℂ)) (hU : ∀ w : Wg (n := n) LinearMap.id e δ, ∀ x ∈ U, mat w *ᵥ x ∈ U) : U = ⊥ ∨ U = ⊤ := by
  by_cases h : U = ⊥
  · exact Or.inl h
  right
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
  have h1 := hD U hU v hv i hi
  have h2 : ∀ j, (Pi.single j 1 : Fin n → ℂ) ∈ U := by
    intro j
    by_cases hj : i = j
    · rw [← hj]; exact h1
    · obtain ⟨g, hg⟩ := hP i j hj
      have h3 := hU g _ h1
      have : mat g *ᵥ (Pi.single i 1 : Fin n → ℂ) = Pi.single j 1 := by
        funext l
        have := hg (Pi.single i 1) l
        rw [LinearMap.id_apply, LinearMap.id_apply, Equiv.swap_inv] at this
        refine this.trans ?_
        by_cases h4 : l = i
        · subst h4; rw [Equiv.swap_apply_left]; simp [hj, Ne.symm hj]
        · by_cases h5 : l = j
          · subst h5; rw [Equiv.swap_apply_right]; simp
          · rw [Equiv.swap_apply_of_ne_of_ne h4 h5]; simp [h4, h5]
      rwa [this] at h3
  rw [eq_top_iff]; rintro x -
  have : x = ∑ i, x i • (Pi.single i 1 : Fin n → ℂ) := by funext l; simp [Finset.sum_apply, Pi.single_apply]
  rw [this]; exact U.sum_mem fun i _ => U.smul_mem _ (h2 i)

/-! ### The Coxeter element -/
/-- the product of the swaps `(a_0 a_1)(a_1 a_2)...(a_(m-1) a_m)` is the cycle `a_i ↦ a_(i+1)`, `a_m ↦ a_0` -/
theorem cyc_prod {α : Type} [DecidableEq α] : ∀ {m : ℕ} (a : Fin (m + 1) → α), Function.Injective a →
    let P := (List.ofFn fun i : Fin m => Equiv.swap (a i.castSucc) (a i.succ)).prod
    (∀ i : Fin m, P (a i.castSucc) = a i.succ) ∧ P (a (Fin.last m)) = a 0 ∧ ∀ x, (∀ i, x ≠ a i) → P x = x := by
  intro m
  induction m with
  | zero => intro a _; refine ⟨fun i => i.elim0, by simp, fun x _ => by simp⟩
  | succ m ih =>
    intro a ha P
    obtain ⟨h1, h2, h3⟩ := ih (fun i => a i.succ) (fun i j h => Fin.succ_injective _ (ha h))
    have hP : P = Equiv.swap (a 0) (a 1) * (List.ofFn fun i : Fin m => Equiv.swap (a i.castSucc.succ) (a i.succ.succ)).prod := by
      simp only [P]; rw [List.ofFn_succ, List.prod_cons]; rfl
    have hne : ∀ i j, i ≠ j → a i ≠ a j := fun i j h h' => h (ha h')
    refine ⟨fun i => ?_, ?_, fun x hx => ?_⟩
    · rw [hP, Equiv.Perm.mul_apply]
      refine Fin.cases ?_ (fun i => ?_) i
      · have : (List.ofFn fun i : Fin m => Equiv.swap (a i.castSucc.succ) (a i.succ.succ)).prod (a 0) = a 0 := h3 (a 0) fun i => hne _ _ (Fin.succ_ne_zero i).symm
        rw [Fin.castSucc_zero, this, Equiv.swap_apply_left]; rfl
      · have : (List.ofFn fun i : Fin m => Equiv.swap (a i.castSucc.succ) (a i.succ.succ)).prod (a i.succ.castSucc) = a i.succ.succ := h1 i
        rw [this, Equiv.swap_apply_of_ne_of_ne (hne _ _ (Fin.succ_ne_zero _)) (hne _ 1 fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h))]
    · rw [hP, Equiv.Perm.mul_apply]
      have : (List.ofFn fun i : Fin m => Equiv.swap (a i.castSucc.succ) (a i.succ.succ)).prod (a (Fin.last (m + 1))) = a 1 := h2
      rw [this, Equiv.swap_apply_right]
    · rw [hP, Equiv.Perm.mul_apply]
      have : (List.ofFn fun i : Fin m => Equiv.swap (a i.castSucc.succ) (a i.succ.succ)).prod x = x := h3 x fun i => hx i.succ
      rw [this, Equiv.swap_apply_of_ne_of_ne (hx 0) (hx 1)]

theorem acts_list {W : Subgroup (GL (Fin n) ℂ)} : ∀ {m : ℕ} (t : Fin m → W) (τ : Fin m → Equiv.Perm (Fin N)), (∀ i, Acts φ (t i) (τ i) fun _ => 1) → Acts φ ((List.ofFn t).prod : W) (List.ofFn τ).prod fun _ => 1 := by
  intro m
  induction m with
  | zero => intro t τ _; exact Acts.one φ
  | succ m ih =>
    intro t τ h
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    have := (h 0).mul (ih (fun i => t i.succ) (fun i => τ i.succ) fun i => h i.succ)
    simpa using this

/-- the vector with the coordinates `η^(m-i)` at `a_i` and 0 at the other places is fixed only by the elements that are trivial on the `a_i` -/
theorem reg_vec {m : ℕ} (a : Fin (m + 1) → Fin N) {η : ℂ} (hη : IsPrimitiveRoot (η ^ e) (m + 1)) {v : Fin n → ℂ} (hv : ∀ i, φ v (a i) = η ^ (m - (i : ℕ))) (hv' : ∀ l, (∀ i, l ≠ a i) → φ v l = 0)
    {g : GL (Fin n) ℂ} {τ : Equiv.Perm (Fin N)} {z : Fin N → ℂˣ} (hz : ∀ i, z i ^ e = 1) (hg : Acts φ g τ z) (h : (g : Matrix (Fin n) (Fin n) ℂ) *ᵥ v = v) (he : e ≠ 0) :
    ∀ i, τ⁻¹ (a i) = a i ∧ z (a i) = 1 := by
  have hη0 : η ≠ 0 := by rintro rfl; exact hη.ne_zero (by omega) (zero_pow he)
  intro i
  have h1 := hg v (a i)
  rw [h, hv] at h1
  have h2 : ∃ j, τ⁻¹ (a i) = a j := by
    by_contra h2; push Not at h2
    rw [hv' _ h2, mul_zero] at h1; exact pow_ne_zero _ hη0 h1
  obtain ⟨j, hj⟩ := h2
  rw [hj, hv] at h1
  have h3 : (η ^ e) ^ (m - (i : ℕ)) = (η ^ e) ^ (m - (j : ℕ)) := by
    have := congrArg (· ^ e) h1
    simp only [mul_pow] at this
    rw [← Units.val_pow_eq_pow_val, hz, Units.val_one, one_mul] at this
    rw [← pow_mul, ← pow_mul, mul_comm e, mul_comm e, pow_mul, pow_mul]; exact this
  have h4 := hη.pow_inj (by omega) (by omega) h3
  have h5 : i = j := Fin.ext (by have := i.2; have := j.2; omega)
  subst h5
  refine ⟨hj, Units.ext ?_⟩
  have := mul_right_cancel₀ (pow_ne_zero (m - (i : ℕ)) hη0) ((one_mul _).trans h1)
  rw [← this]; simp

/-- the cycle with the factor `η^(m+1)` at `a_0` multiplies this vector by `η` -/
theorem cyc_vec (hφ : Function.Injective φ) {m : ℕ} (a : Fin (m + 1) → Fin N) (ha : Function.Injective a) {η : ℂ} {v : Fin n → ℂ} (hv : ∀ i, φ v (a i) = η ^ (m - (i : ℕ))) (hv' : ∀ l, (∀ i, l ≠ a i) → φ v l = 0)
    {g : GL (Fin n) ℂ} {z : Fin N → ℂˣ} (hg : Acts φ g (List.ofFn fun i : Fin m => Equiv.swap (a i.castSucc) (a i.succ)).prod z) (hz0 : (z (a 0) : ℂ) = η ^ (m + 1)) (hz : ∀ i : Fin m, z (a i.succ) = 1) :
    (g : Matrix (Fin n) (Fin n) ℂ) *ᵥ v = η • v := by
  obtain ⟨h1, h2, h3⟩ := cyc_prod a ha
  refine hφ (funext fun l => ?_)
  rw [hg, map_smul, Pi.smul_apply, smul_eq_mul]
  set P := (List.ofFn fun i : Fin m => Equiv.swap (a i.castSucc) (a i.succ)).prod
  by_cases hl : ∃ i, l = a i
  · obtain ⟨i, rfl⟩ := hl
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [show P⁻¹ (a 0) = a (Fin.last m) from by rw [← h2]; exact P.symm_apply_apply _, hv, hv, hz0]; simp [pow_succ']
    · rw [show P⁻¹ (a i.succ) = a i.castSucc from by rw [← h1]; exact P.symm_apply_apply _, hv, hv, hz, Units.val_one, one_mul, ← pow_succ']
      congr 1; have := i.2; simp; omega
  · push Not at hl
    rw [show P⁻¹ l = l from by conv_lhs => rw [← h3 l hl]
                               exact P.symm_apply_apply _, hv' l hl, mul_zero, mul_zero]

end grp

section inv

variable {N : ℕ}

theorem chi_esymm {A : Type*} [CommRing A] [Algebra ℂ A] (y : Fin N → A) {m : ℕ} (hm : m ≤ N) : (chi y).coeff m = (-1) ^ (N - m) * aeval y (esymm (Fin N) ℂ (N - m)) := by
  have h1 := Multiset.prod_X_sub_C_coeff (Finset.univ.val.map y) (k := m) (by simpa using hm)
  rw [Multiset.map_map] at h1
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
  simpa [chi, Finset.prod] using h1

/-- a symmetric polynomial in the `Y_i` is a polynomial in the coefficients of `∏ (z - Y_i)` -/
theorem sym_range (A : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)) (Y : Fin N → MvPolynomial (Fin n) ℂ) (hA : ∀ m, m < N → (chi Y).coeff m ∈ A) {R : MvPolynomial (Fin N) ℂ} (hR : R.IsSymmetric) : aeval Y R ∈ A := by
  obtain ⟨q, hq⟩ := esymmAlgHom_surjective (σ := Fin N) ℂ (n := N) (by simp) ⟨R, hR⟩
  have h2 : aeval (fun i : Fin N => esymm (Fin N) ℂ ((i : ℕ) + 1)) q = R := by rw [← esymmAlgHom_apply, hq]
  have h3 : aeval Y R = aeval (fun i : Fin N => aeval Y (esymm (Fin N) ℂ ((i : ℕ) + 1))) q := by
    rw [← h2]; exact comp_aeval_apply (fun i : Fin N => esymm (Fin N) ℂ ((i : ℕ) + 1)) (aeval Y) q
  have h4 : ∀ i : Fin N, aeval Y (esymm (Fin N) ℂ ((i : ℕ) + 1)) ∈ A := by
    intro i
    have h5 := chi_esymm Y (m := N - (i + 1)) (by omega)
    rw [show N - (N - ((i : ℕ) + 1)) = i + 1 by have := i.2; omega] at h5
    have h6 : aeval Y (esymm (Fin N) ℂ ((i : ℕ) + 1)) = (-1) ^ ((i : ℕ) + 1) * (chi Y).coeff (N - (i + 1)) := by
      rw [h5, ← mul_assoc, ← mul_pow]; simp
    rw [h6]
    exact A.mul_mem (A.pow_mem (A.neg_mem A.one_mem) _) (hA _ (by have := i.2; omega))
  rw [h3]
  have h7 : aeval (fun i : Fin N => aeval Y (esymm (Fin N) ℂ ((i : ℕ) + 1))) q ∈ (aeval (R := ℂ) fun i : Fin N => aeval Y (esymm (Fin N) ℂ ((i : ℕ) + 1))).range := ⟨q, rfl⟩
  rw [← Algebra.adjoin_range_eq_range_aeval] at h7
  exact Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact h4 i) h7

theorem coef_eval (Y : Fin N → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) (m : ℕ) : eval x ((chi Y).coeff m) = (chi fun i => eval x (Y i)).coeff m := by
  rw [← chi_map, Polynomial.coeff_map]

theorem esymm_scale' (t : Fin N → ℂ) (a : ℂ) (k : ℕ) : aeval (fun i => a * t i) (esymm (Fin N) ℂ k) = a ^ k * aeval t (esymm (Fin N) ℂ k) := by
  have h := esymm_scale t a k
  rw [aeval_eq_eval, aeval_eq_eval]; exact h

theorem coef_hom {D : ℕ} (Y : Fin N → MvPolynomial (Fin n) ℂ) (hY : ∀ (t : ℂ) x i, eval (t • x) (Y i) = t ^ D * eval x (Y i)) {m : ℕ} (hm : m ≤ N) : ((chi Y).coeff m).IsHomogeneous (D * (N - m)) := by
  refine hom_of_smul fun t x => ?_
  rw [coef_eval, coef_eval, chi_esymm _ hm, chi_esymm _ hm]
  have h1 := esymm_scale' (fun i => eval x (Y i)) (t ^ D) (N - m)
  simp only [hY]
  rw [h1, pow_mul]; ring

theorem coef_inv {φ : (Fin n → ℂ) →ₗ[ℂ] (Fin N → ℂ)} {e : ℕ} {δ : Prop} {g : GL (Fin n) ℂ} (hg : g ∈ Wg φ e δ) (x : Fin n → ℂ) :
    (chi fun i => φ ((g : Matrix (Fin n) (Fin n) ℂ) *ᵥ x) i ^ e) = chi fun i => φ x i ^ e := by
  obtain ⟨τ, z, hz, -, h⟩ := hg
  have h1 : (fun i => φ ((g : Matrix (Fin n) (Fin n) ℂ) *ᵥ x) i ^ e) = fun i => φ x (τ⁻¹ i) ^ e := by
    funext i; rw [h, mul_pow, ← Units.val_pow_eq_pow_val, hz, Units.val_one, one_mul]
  rw [h1, chi, chi]
  exact Equiv.prod_comp τ⁻¹ fun i => Polynomial.X - Polynomial.C (φ x i ^ e)

/-- the sum of the permuted copies of a polynomial is symmetric -/
theorem avg_sym (R : MvPolynomial (Fin N) ℂ) : (∑ τ : Equiv.Perm (Fin N), rename τ R).IsSymmetric := by
  intro σ
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun τ _ => ?_) (Equiv.sum_comp (Equiv.mulLeft σ) fun τ : Equiv.Perm (Fin N) => rename τ R)
  rw [rename_rename]; rfl

/-- a polynomial that is invariant under a diagonal matrix has only the monomials that are invariant -/
theorem supp_diag {z : Fin n → ℂ} {p : MvPolynomial (Fin n) ℂ} (hp : ∀ x : Fin n → ℂ, eval (fun i => z i * x i) p = eval x p) : ∀ μ ∈ p.support, ∏ i, z i ^ μ i = 1 := by
  classical
  let q : MvPolynomial (Fin n) ℂ := ∑ μ ∈ p.support, monomial μ (p.coeff μ * ∏ i, z i ^ μ i)
  have hq : q = p := by
    refine pext fun x => ?_
    rw [← hp x, eval_eq' _ p]
    simp only [q, map_sum, eval_monomial, Finsupp.prod_pow]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [mul_pow, Finset.prod_mul_distrib]; ring
  intro μ hμ
  have h1 : q.coeff μ = p.coeff μ * ∏ i, z i ^ μ i := by
    simp only [q, MvPolynomial.coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq' p.support μ, ite_eq_left hμ]
  rw [hq] at h1
  exact mul_left_cancel₀ (mem_support_iff.mp hμ) (by rw [← h1, mul_one])

/-- the invariants of the monomial groups -/
theorem gen_BC {e : ℕ} {δ : Prop} (he : e ≠ 0) (hex : ∀ (τ : Equiv.Perm (Fin n)) (z : Fin n → ℂˣ), ∃ g : GL (Fin n) ℂ, Acts LinearMap.id g τ z) (A : Subalgebra ℂ (MvPolynomial (Fin n) ℂ))
    (hA : ∀ m, m < n → (chi fun i : Fin n => (X i : MvPolynomial (Fin n) ℂ) ^ e).coeff m ∈ A) (hA' : δ → ∏ i, (X i : MvPolynomial (Fin n) ℂ) ∈ A)
    {p : MvPolynomial (Fin n) ℂ} (hp : ∀ (w : Wg (n := n) LinearMap.id e δ) x, eval (mat w *ᵥ x) p = eval x p) : p ∈ A := by
  classical
  have hdiag : ∀ z : Fin n → ℂˣ, (∀ i, z i ^ e = 1) → (δ → ∏ i, z i = 1) → ∀ μ ∈ p.support, ∏ i, ((z i : ℂ)) ^ μ i = 1 := by
    intro z hz hz'
    refine supp_diag fun x => ?_
    obtain ⟨g, hg⟩ := hex 1 z
    rw [← hp ⟨g, 1, z, hz, hz', hg⟩ x]
    congr 1; congr 1; funext i; exact (hg x i).symm
  have hperm : ∀ τ : Equiv.Perm (Fin n), rename τ p = p := by
    intro τ
    refine pext fun x => ?_
    obtain ⟨g, hg⟩ := hex τ⁻¹ fun _ => 1
    rw [eval_rename, ← hp ⟨g, _, _, fun _ => one_pow _, fun _ => Finset.prod_const_one, hg⟩ x]
    congr 1; congr 1; funext i
    refine Eq.trans ?_ (hg x i).symm
    simp
  have hz := Complex.isPrimitiveRoot_exp e he
  set ζ0 := Complex.exp (2 * Real.pi * Complex.I / e)
  let ζ : ℂˣ := Units.mk0 ζ0 (hz.ne_zero he)
  have hζ : ζ ^ e = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hz.pow_eq_one)
  -- the exponents
  have hexp : ∀ μ ∈ p.support, ∃ (r : ℕ) (b : Fin n → ℕ), (∀ i, μ i = r + e * b i) ∧ (r = 0 ∨ δ) := by
    intro μ hμ
    by_cases hδ : δ
    · by_cases hn : 0 < n
      · let i0 : Fin n := ⟨0, hn⟩
        refine ⟨μ i0 % e, fun i => μ i / e, fun i => ?_, Or.inr hδ⟩
        have h1 : μ i % e = μ i0 % e := by
          by_cases h : i = i0
          · rw [h]
          · have h2 := hdiag (pr2 i i0 ζ) (pr2_adm i i0 hζ).1 (fun _ => (pr2_adm i i0 hζ).2) μ hμ
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ i0⟩), Finset.prod_eq_one, mul_one] at h2
            · have v1 : pr2 i i0 ζ i = ζ := by simp [pr2, h]
              have v2 : pr2 i i0 ζ i0 = ζ⁻¹ := by simp [pr2, Ne.symm h]
              rw [v1, v2, Units.val_inv_eq_inv_val, inv_pow, mul_inv_eq_one₀ (pow_ne_zero _ ζ.ne_zero)] at h2
              have h3 : ζ ^ μ i = ζ ^ μ i0 := Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]; exact h2)
              have h4 := pow_inj_mod.mp h3
              have h5 : orderOf ζ = e := by rw [← orderOf_units]; exact hz.eq_orderOf.symm
              rwa [h5] at h4
            · intro l hl
              have h3 := Finset.ne_of_mem_erase hl
              have h4 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
              have : pr2 i i0 ζ l = 1 := by simp [pr2, h3, h4]
              rw [this]; simp
        rw [← h1]; exact (Nat.mod_add_div _ _).symm
      · exact ⟨0, fun _ => 0, fun i => (hn (Fin.pos i)).elim, Or.inl rfl⟩
    · refine ⟨0, fun i => μ i / e, fun i => ?_, Or.inl rfl⟩
      have h2 := hdiag (Pi.mulSingle i ζ) (fun l => by
        by_cases h : l = i
        · subst h; rw [Pi.mulSingle_eq_same, hζ]
        · rw [Pi.mulSingle_eq_of_ne h, one_pow]) (fun h => absurd h hδ) μ hμ
      rw [Finset.prod_eq_single i (fun l _ hl => by rw [Pi.mulSingle_eq_of_ne hl]; simp) (fun h => absurd (Finset.mem_univ _) h), Pi.mulSingle_eq_same] at h2
      rw [zero_add, Nat.mul_div_cancel' (hz.dvd_of_pow_eq_one _ h2)]
  have hfac : ((n.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h1 : p = C ((n.factorial : ℂ)⁻¹) * ∑ μ ∈ p.support, ∑ τ : Equiv.Perm (Fin n), rename τ (monomial μ (p.coeff μ)) := by
    rw [Finset.sum_comm]
    have : ∀ τ : Equiv.Perm (Fin n), ∑ μ ∈ p.support, rename τ (monomial μ (p.coeff μ)) = p := fun τ => by rw [← map_sum, ← p.as_sum, hperm]
    rw [Finset.sum_congr rfl fun τ _ => this τ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← map_natCast (C : ℂ →+* MvPolynomial (Fin n) ℂ), ← C_mul, inv_mul_cancel₀ hfac, C_1, one_mul]
  rw [h1]
  refine A.mul_mem (A.algebraMap_mem _) (A.sum_mem fun μ hμ => ?_)
  obtain ⟨r, b, hb, hr⟩ := hexp μ hμ
  have h2 : ∀ τ : Equiv.Perm (Fin n), rename τ (monomial μ (p.coeff μ)) = (∏ i, X i) ^ r * aeval (fun i : Fin n => (X i : MvPolynomial (Fin n) ℂ) ^ e) (rename τ (C (p.coeff μ) * ∏ i, X i ^ b i)) := by
    intro τ
    have h3 : monomial μ (p.coeff μ) = C (p.coeff μ) * ∏ i, (X i : MvPolynomial (Fin n) ℂ) ^ μ i := by
      rw [monomial_eq, Finsupp.prod_pow]
    rw [h3]
    simp only [map_mul, map_prod, map_pow, rename_X, rename_C, aeval_X, aeval_C, MvPolynomial.algebraMap_eq, hb]
    rw [← Equiv.prod_comp τ (fun i => (X i : MvPolynomial (Fin n) ℂ)), ← Finset.prod_pow, mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1; exact Finset.prod_congr rfl fun i _ => by rw [pow_add, pow_mul]
  rw [Finset.sum_congr rfl fun τ _ => h2 τ, ← Finset.mul_sum, ← map_sum]
  refine A.mul_mem ?_ (sym_range A _ hA (avg_sym _))
  rcases hr with rfl | hδ
  · rw [pow_zero]; exact A.one_mem
  · exact A.pow_mem (hA' hδ) _

end inv

section exist

theorem mk_setting {W : Subgroup (GL (Fin n) ℂ)} {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {last : Fin n} {h : ℕ} (hW : IsCRG W) (hf : BasicInv W f d) (hl : ∀ i, i ≤ last) (hm : Monotone d) (hd : h = d last)
    {c : W} (hc : IsRegFor W c (Complex.exp (2 * Real.pi * Complex.I / h))) (ht : ∃ t : Fin n → W, (∀ i, IsRefl (t i)) ∧ (List.ofFn t).prod = c) : ∃ θ ds, Setting W f d θ ds last h := by
  obtain ⟨f', d', θ, ds, hf', hθ⟩ := exists_basic hW.toIsFinIrr hW.gen
  have hθ' := fields_change hf hf' hθ
  obtain ⟨s, hs⟩ := duality_of_length hW.toIsFinIrr hf hθ' (fun i => by rw [hd]; exact hm (hl i)) hc ht
  refine ⟨fun j => θ (s j), fun j => ds (s j), hW, hf, ⟨fun j => hθ'.hom (s j), fun j => hθ'.equiv (s j), fun F hF => ?_⟩, hl, hm, hd, hs⟩
  obtain ⟨a, ha⟩ := hθ'.gen F hF
  exact ⟨fun j => a (s j), fun i => by rw [ha]; exact (Equiv.sum_comp s fun j => aeval f (a j) * θ j i).symm⟩

/-- the matrix of a permutation with factors, in the coordinates `φ` with the left inverse `ψ` -/
theorem act_ex {N : ℕ} {φ : (Fin n → ℂ) →ₗ[ℂ] (Fin N → ℂ)} (hφ : Function.Injective φ) (τ : Equiv.Perm (Fin N)) (z : Fin N → ℂˣ) (h1 : ∀ x, ∃ y, ∀ i, φ y i = z i * φ x (τ⁻¹ i)) (h2 : ∀ x, ∃ y, ∀ i, φ y i = (z (τ i))⁻¹ * φ x (τ i)) :
    ∃ g : GL (Fin n) ℂ, Acts φ g τ z := by
  have mk : ∀ T : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ), (∀ x, ∃ y, φ y = T (φ x)) → ∃ M : Matrix (Fin n) (Fin n) ℂ, ∀ x, φ (M *ᵥ x) = T (φ x) := by
    intro T hT
    obtain ⟨ψ, hψ⟩ := φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hφ)
    refine ⟨LinearMap.toMatrix' (ψ.comp (T.comp φ)), fun x => ?_⟩
    obtain ⟨y, hy⟩ := hT x
    rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearMap.comp_apply, ← hy, show ψ (φ y) = y from LinearMap.congr_fun hψ y]
  let T1 : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) := LinearMap.pi fun i => (z i : ℂ) • LinearMap.proj (τ⁻¹ i)
  let T2 : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) := LinearMap.pi fun i => (((z (τ i))⁻¹ : ℂˣ) : ℂ) • LinearMap.proj (τ i)
  obtain ⟨M1, hM1⟩ := mk T1 fun x => by
    obtain ⟨y, hy⟩ := h1 x
    exact ⟨y, funext fun i => by rw [hy]; simp [T1]⟩
  obtain ⟨M2, hM2⟩ := mk T2 fun x => by
    obtain ⟨y, hy⟩ := h2 x
    exact ⟨y, funext fun i => by rw [hy]; simp [T2]⟩
  have e1 : ∀ x i, φ (M1 *ᵥ x) i = z i * φ x (τ⁻¹ i) := fun x i => by rw [hM1]; simp [T1]
  have e2 : ∀ x i, φ (M2 *ᵥ x) i = ((z (τ i))⁻¹ : ℂˣ) * φ x (τ i) := fun x i => by rw [hM2]; simp [T2]
  refine ⟨⟨M1, M2, ?_, ?_⟩, fun x i => e1 x i⟩
  · refine Matrix.mulVec_injective (funext fun x => hφ (funext fun i => ?_))
    rw [← mulVec_mulVec, e1, e2, show τ (τ⁻¹ i) = i from τ.apply_symm_apply i, one_mulVec]; simp
  · refine Matrix.mulVec_injective (funext fun x => hφ (funext fun i => ?_))
    rw [← mulVec_mulVec, e2, e1, show τ⁻¹ (τ i) = i from τ.symm_apply_apply i, one_mulVec]; simp

theorem act_ex_id (τ : Equiv.Perm (Fin n)) (z : Fin n → ℂˣ) : ∃ g : GL (Fin n) ℂ, Acts LinearMap.id g τ z :=
  act_ex (fun _ _ h => h) τ z (fun x => ⟨fun i => z i * x (τ⁻¹ i), fun _ => rfl⟩) fun x => ⟨fun i => (z (τ i) : ℂ)⁻¹ * x (τ i), fun _ => by simp⟩

section typeA

variable {φ : (Fin n → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)}

theorem act_ex_A (hφ : Function.Injective φ) (hφ' : ∀ y, (∃ x, φ x = y) ↔ ∑ i, y i = 0) (τ : Equiv.Perm (Fin (n + 1))) : ∃ g : GL (Fin n) ℂ, Acts φ g τ fun _ => 1 := by
  refine act_ex hφ τ _ (fun x => ?_) fun x => ?_
  · obtain ⟨y, hy⟩ := (hφ' fun i => φ x (τ⁻¹ i)).mpr (by rw [Equiv.sum_comp τ⁻¹ (φ x)]; exact (hφ' _).mp ⟨x, rfl⟩)
    exact ⟨y, fun i => by rw [hy]; simp⟩
  · obtain ⟨y, hy⟩ := (hφ' fun i => φ x (τ i)).mpr (by rw [Equiv.sum_comp τ (φ x)]; exact (hφ' _).mp ⟨x, rfl⟩)
    exact ⟨y, fun i => by rw [hy]; simp⟩

theorem eval_aeval' {k l : ℕ} (g : Fin k → MvPolynomial (Fin l) ℂ) (y : Fin l → ℂ) (p : MvPolynomial (Fin k) ℂ) : eval y (aeval g p) = eval (fun j => eval y (g j)) p := by
  have h : ((eval y).comp (aeval (R := ℂ) g).toRingHom) = eval fun j => eval y (g j) := MvPolynomial.ringHom_ext (fun a => by simp) fun i => by simp
  exact congrArg (fun F => F p) h

/-- **the datum for `S_(n+1)`** -/
theorem exists_A (hn : 0 < n) (hφ : Function.Injective φ) (hφ' : ∀ y, (∃ x, φ x = y) ↔ ∑ i, y i = 0) :
    ∃ (f : Fin n → MvPolynomial (Fin n) ℂ) (d : Fin n → ℕ) (θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ) (ds : Fin n → ℕ) (last : Fin n),
      Setting (Wg φ 1 False) f d θ ds last (n + 1) ∧ (Fin.revPerm last : ℕ) = 0 ∧ ∀ x j, eval x (f j) = (∏ i, (Polynomial.X - Polynomial.C (φ x i))).coeff (Fin.revPerm j : Fin n) := by
  have hz1 : ∀ a : ℂˣ, a ^ 1 = 1 → a = 1 := fun a ha => by rwa [pow_one] at ha
  have pr1 : ∀ i j : Fin (n + 1), pr2 i j 1 = fun _ => 1 := fun i j => by simp [pr2]; rfl
  have hex : ∀ (i j : Fin (n + 1)) (a : ℂˣ), i ≠ j → a ^ 1 = 1 → ∃ g : GL (Fin n) ℂ, Acts φ g (Equiv.swap i j) (pr2 i j a) := fun i j a _ ha => by
    rw [hz1 a ha, pr1]; exact act_ex_A hφ hφ' _
  have hsep : ∀ (i j : Fin (n + 1)) (a : ℂˣ), i ≠ j → a ^ 1 = 1 → ∃ x, φ x i ≠ a * φ x j := fun i j a hij ha => by
    obtain ⟨x, hx⟩ := (hφ' (Pi.single i 1 - Pi.single j 1)).mpr (by simp)
    refine ⟨x, ?_⟩
    rw [hx, hz1 a ha]; simp [hij, hij.symm]; norm_num
  obtain ⟨hr, -⟩ := perm_cl (δ := False) hφ hex hsep
  have hr1 : ∀ i j : Fin (n + 1), i ≠ j → ∃ g : Wg φ 1 False, Acts φ g (Equiv.swap i j) (fun _ => 1) ∧ IsRefl g := fun i j hij => by
    obtain ⟨g, hg, hg'⟩ := hr i j 1 hij (one_pow _)
    rw [pr1] at hg; exact ⟨g, hg, hg'⟩
  have hne : ∀ i : Fin n, i.castSucc ≠ i.succ := fun i => (Fin.castSucc_lt_succ).ne
  have hW : IsCRG (Wg φ 1 False) :=
    { finite := Wg_finite hφ one_ne_zero
      irr := irr_A hφ hφ' fun i j hij => ⟨_, (hr1 i j hij).choose_spec.1⟩
      nontriv := ⟨_, refl_ne_one (hr1 _ _ (hne ⟨0, hn⟩)).choose_spec.2⟩
      gen := Wg_gen hφ hex hsep 0 fun a ha ha' _ => absurd (hz1 a ha) ha' }
  let Y : Fin (n + 1) → MvPolynomial (Fin n) ℂ := fun i => ∑ j, C (φ (Pi.single j 1) i) * X j
  have hφs : ∀ v i, φ v i = ∑ j, φ (Pi.single j 1) i * v j := fun v i => by
    conv_lhs => rw [show v = ∑ j, v j • (Pi.single j 1 : Fin n → ℂ) by funext s; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hY : ∀ x i, eval x (Y i) = φ x i := fun x i => by rw [hφs]; simp [Y]
  let f : Fin n → MvPolynomial (Fin n) ℂ := fun j => (chi Y).coeff (Fin.revPerm j : Fin n)
  have hfe : ∀ x j, eval x (f j) = (∏ i, (Polynomial.X - Polynomial.C (φ x i))).coeff (Fin.revPerm j : Fin n) := fun x j => by
    simp only [f]; rw [coef_eval, show (fun i => eval x (Y i)) = φ x from funext (hY x)]; rfl
  have hsum : ∀ x, ∑ i, φ x i = 0 := fun x => (hφ' _).mp ⟨x, rfl⟩
  have hcn : (chi Y).coeff n = 0 := pext fun x => by
    have h1 := Polynomial.prod_X_sub_C_coeff_card_pred Finset.univ (φ x) (by simp)
    rw [Finset.card_fin, Nat.add_sub_cancel, hsum, neg_zero] at h1
    rw [coef_eval, show (fun i => eval x (Y i)) = φ x from funext (hY x), map_zero]; exact h1
  let d : Fin n → ℕ := fun j => 1 * (n + 1 - (Fin.revPerm j : Fin n))
  have hf : BasicInv (Wg φ 1 False) f d := by
    refine ⟨fun j => coef_hom (D := 1) Y (fun t x i => by rw [hY, hY, map_smul]; simp) (by have := (Fin.revPerm j).2; omega), fun j w x => ?_, fun p hp => ?_⟩
    · rw [hfe, hfe]
      have := coef_inv w.2 x
      simp only [pow_one] at this
      exact congrArg (fun P => Polynomial.coeff P _) this
    · obtain ⟨ψ, hψ⟩ := φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hφ)
      have hψ' : ∀ x, ψ (φ x) = x := fun x => LinearMap.congr_fun hψ x
      -- the projection along the vector of ones
      let me : (Fin (n + 1) → ℂ) → ℂ := fun y => ((n + 1 : ℕ) : ℂ)⁻¹ * ∑ i, y i
      have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
      have hme : ∀ y, ∃ x, φ x = fun i => y i - me y := fun y => (hφ' _).mpr (by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_inv_cancel_left₀ hn1, sub_self])
      have hψs : ∀ v j, ψ v j = ∑ i, ψ (Pi.single i 1) j * v i := fun v j => by
        conv_lhs => rw [show v = ∑ i, v i • (Pi.single i 1 : Fin (n + 1) → ℂ) by funext s; simp [Finset.sum_apply, Pi.single_apply]]
        rw [map_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun j _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      let P : MvPolynomial (Fin (n + 1)) ℂ := aeval (fun j : Fin n => ∑ i, C (ψ (Pi.single i 1) j) * (X i - C (((n + 1 : ℕ) : ℂ)⁻¹) * ∑ l, X l)) p
      have hP : ∀ y, eval y P = eval (ψ fun i => y i - me y) p := fun y => by
        simp only [P]; rw [eval_aeval']; congr 2; funext j; rw [hψs]; simp [me]
      have hsym : P.IsSymmetric := by
        intro τ
        refine pext fun y => ?_
        rw [eval_rename, hP, hP]
        obtain ⟨g, hg⟩ := act_ex_A hφ hφ' τ⁻¹
        obtain ⟨x, hx⟩ := hme y
        have hme' : me (y ∘ τ) = me y := by simp only [me]; rw [← Equiv.sum_comp τ y]; rfl
        have h1 : (fun i => (y ∘ τ) i - me (y ∘ τ)) = φ ((g : Matrix (Fin n) (Fin n) ℂ) *ᵥ x) := by
          funext i; rw [hg, hx, hme']; simp
        rw [h1, hψ', ← hx, hψ']
        exact hp ⟨g, _, _, fun _ => one_pow _, fun h => h.elim, hg⟩ x
      have h1 : aeval Y P = p := pext fun x => by
        rw [NCL.eval_aeval, show (fun i => eval x (Y i)) = φ x from funext (hY x), hP]
        have : me (φ x) = 0 := by simp only [me]; rw [hsum, mul_zero]
        rw [this]; simp only [sub_zero]; rw [show (fun i => φ x i) = φ x from rfl, hψ']
      obtain ⟨q, hq⟩ := sym_range (aeval (R := ℂ) f).range Y (fun m hm => by
        rcases Nat.lt_or_ge m n with h | h
        · refine ⟨X (Fin.revPerm ⟨m, h⟩), ?_⟩
          change aeval f (X (Fin.revPerm ⟨m, h⟩)) = _
          rw [aeval_X]
          change (chi Y).coeff _ = _
          rw [show Fin.revPerm (Fin.revPerm (⟨m, h⟩ : Fin n)) = ⟨m, h⟩ from Fin.rev_rev _]
        · obtain rfl : m = n := by omega
          rw [hcn]; exact Subalgebra.zero_mem _) hsym
      exact ⟨q, by rw [← h1]; exact hq.symm⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  have hl0 : (Fin.revPerm last : ℕ) = 0 := by simp [last, Fin.val_rev]; omega
  -- the Coxeter element
  choose t ht using fun i : Fin n => hr1 i.castSucc i.succ (hne i)
  have hc := acts_list t _ fun i => (ht i).1
  have hη := Complex.isPrimitiveRoot_exp (n + 1) n.succ_ne_zero
  set η := Complex.exp (2 * Real.pi * Complex.I / (n + 1 : ℕ)) with hηd
  obtain ⟨v, hv⟩ := (hφ' fun i => η ^ (n - (i : ℕ))).mpr (by
    rw [← Equiv.sum_comp Fin.revPerm]
    have := hη.geom_sum_eq_zero (by omega)
    rw [Finset.sum_range] at this
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
    congr 1; simp [Fin.val_rev]; omega)
  have hreg : IsRegFor (Wg φ 1 False) (List.ofFn t).prod η := by
    refine ⟨v, fun w hw => ?_, ?_⟩
    · obtain ⟨τ, z, hz, -, hg⟩ := w.2
      have h1 := reg_vec id (e := 1) (by rw [pow_one]; exact hη) (v := v) (fun i => by rw [hv]; rfl) (fun l hl => absurd rfl (hl l)) hz hg hw one_ne_zero
      refine Subtype.ext (Acts.uniq hφ hg ?_)
      have e1 : τ = 1 := by
        refine inv_eq_one.mp (Equiv.ext fun i => (h1 i).1)
      have e2 : z = fun _ => 1 := funext fun i => (h1 i).2
      rw [e1, e2]; exact Acts.one φ
    · exact cyc_vec hφ id Function.injective_id (fun i => by rw [hv]; rfl) (fun l hl => absurd rfl (hl l)) hc (by rw [hη.pow_eq_one]; rfl) fun _ => rfl
  have hdl : n + 1 = d last := by simp only [d]; rw [hl0]; omega
  obtain ⟨θ, ds, S⟩ := mk_setting hW hf (last := last) (h := n + 1) (fun i => Fin.le_def.mpr (by simp only [last]; omega))
    (fun i j hij => by simp only [d, Fin.revPerm_apply, Fin.val_rev]; have := Fin.le_def.mp hij; omega) hdl hreg ⟨t, fun i => (ht i).2, rfl⟩
  exact ⟨f, d, θ, ds, last, S, hl0, hfe⟩

end typeA

section typeBC

variable {e : ℕ}

theorem idY (x : Fin n → ℂ) : (fun i => eval x ((X i : MvPolynomial (Fin n) ℂ) ^ e)) = fun i => x i ^ e := by funext i; simp

theorem sep_id (i j : Fin n) (a : ℂˣ) (hij : i ≠ j) (_ : a ^ e = 1) : ∃ x : Fin n → ℂ, (LinearMap.id : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) x i ≠ a * (LinearMap.id : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) x j :=
  ⟨Pi.single i 1, by simp [hij.symm]⟩

theorem swaps_id (δ : Prop) : (∀ (i j : Fin n) (a : ℂˣ), i ≠ j → a ^ e = 1 → ∃ g : Wg (n := n) LinearMap.id e δ, Acts LinearMap.id g (Equiv.swap i j) (pr2 i j a) ∧ IsRefl g) ∧
    ∀ i j : Fin n, i ≠ j → ∃ g : Wg (n := n) LinearMap.id e δ, Acts LinearMap.id g (Equiv.swap i j) (fun _ => 1) ∧ IsRefl g := by
  obtain ⟨hr, -⟩ := perm_cl (δ := δ) (e := e) (φ := (LinearMap.id : (Fin n → ℂ) →ₗ[ℂ] _)) (fun _ _ h => h) (fun i j a _ _ => act_ex_id _ _) sep_id
  refine ⟨hr, fun i j hij => ?_⟩
  obtain ⟨g, hg, hg'⟩ := hr i j 1 hij (one_pow _)
  rw [show pr2 i j 1 = fun _ => 1 by simp [pr2]; rfl] at hg; exact ⟨g, hg, hg'⟩

theorem root_unit (he : 2 ≤ e) : ∃ ζ : ℂˣ, IsPrimitiveRoot (ζ : ℂ) e ∧ (ζ : ℂ) = Complex.exp (2 * Real.pi * Complex.I / e) ∧ ζ ^ e = 1 ∧ ζ ≠ 1 := by
  have hz := Complex.isPrimitiveRoot_exp e (by omega)
  refine ⟨Units.mk0 _ (hz.ne_zero (by omega)), hz, rfl, Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hz.pow_eq_one), fun h => hz.ne_one (by omega) ?_⟩
  exact congrArg Units.val h

theorem single_adm (i : Fin n) {a : ℂˣ} (ha : a ^ e = 1) (l : Fin n) : (Pi.mulSingle i a : Fin n → ℂˣ) l ^ e = 1 := by
  by_cases h : l = i
  · subst h; rw [Pi.mulSingle_eq_same, ha]
  · rw [Pi.mulSingle_eq_of_ne h, one_pow]

theorem root_split {m : ℕ} (he : e ≠ 0) : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (e * (m + 1) : ℕ)) ^ e) (m + 1) ∧ Complex.exp (2 * Real.pi * Complex.I / (e * (m + 1) : ℕ)) ^ (m + 1) = Complex.exp (2 * Real.pi * Complex.I / e) := by
  constructor
  · exact (Complex.isPrimitiveRoot_exp (e * (m + 1)) (Nat.mul_ne_zero he m.succ_ne_zero)).pow (Nat.mul_pos (Nat.pos_of_ne_zero he) m.succ_pos) rfl
  · have h1 : (e : ℂ) ≠ 0 := by exact_mod_cast he
    have h2 : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast m.succ_ne_zero
    rw [← Complex.exp_nat_mul]; congr 1; push_cast at h2 ⊢; field_simp

/-- **the datum for `G(e,1,n)`** -/
theorem exists_B {m : ℕ} (he : 2 ≤ e) :
    ∃ (f : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℂ) (d : Fin (m + 1) → ℕ) (θ : Fin (m + 1) → Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℂ) (ds : Fin (m + 1) → ℕ) (last : Fin (m + 1)),
      Setting (Wg (n := m + 1) LinearMap.id e False) f d θ ds last (e * (m + 1)) ∧ (Fin.revPerm last : ℕ) = 0 ∧
      ∀ x j, eval x (f j) = (∏ i, (Polynomial.X - Polynomial.C (x i ^ e))).coeff (Fin.revPerm j : Fin (m + 1)) := by
  have he0 : e ≠ 0 := by omega
  obtain ⟨ζ, hζp, hζe, hζ, hζ1⟩ := root_unit he
  have hinj : Function.Injective (LinearMap.id : (Fin (m + 1) → ℂ) →ₗ[ℂ] _) := fun _ _ h => h
  obtain ⟨hr, hr1⟩ := swaps_id (n := m + 1) (e := e) False
  have hdg : ∀ (i : Fin (m + 1)) (a : ℂˣ), a ^ e = 1 → a ≠ 1 → ∃ g : Wg (n := m + 1) LinearMap.id e False, Acts LinearMap.id g 1 (Pi.mulSingle i a) ∧ IsRefl g := by
    intro i a ha ha'
    obtain ⟨g, hg⟩ := act_ex_id 1 (Pi.mulSingle i a : Fin (m + 1) → ℂˣ)
    exact ⟨⟨g, _, _, single_adm i ha, fun h => h.elim, hg⟩, hg, refl_diag hinj ha' hg ⟨Pi.single i 1, by simp⟩⟩
  have hW : IsCRG (Wg (n := m + 1) LinearMap.id e False) :=
    { finite := Wg_finite hinj he0
      irr := irr_BC (fun i j hij => ⟨_, (hr1 i j hij).choose_spec.1⟩) fun U hU v hv i hi => by
        obtain ⟨g, hg, -⟩ := hdg i ζ hζ hζ1
        have h1 : ((ζ : ℂ) - 1) * v i ≠ 0 := mul_ne_zero (sub_ne_zero.mpr fun h => hζ1 (Units.ext h)) hi
        have h2 : (Pi.single i 1 : Fin (m + 1) → ℂ) = (((ζ : ℂ) - 1) * v i)⁻¹ • (mat g *ᵥ v - v) := by
          funext l
          have h3 : (mat g *ᵥ v) l = _ := hg v l
          rw [Pi.smul_apply, Pi.sub_apply, h3]
          by_cases hl : l = i
          · subst hl; simp only [Pi.single_eq_same, Pi.mulSingle_eq_same, LinearMap.id_apply, inv_one, Equiv.Perm.one_apply, smul_eq_mul]
            rw [eq_inv_mul_iff_mul_eq₀ h1]; ring
          · simp [hl]
        rw [h2]; exact U.smul_mem _ (U.sub_mem (hU g v hv) hv)
      nontriv := ⟨_, refl_ne_one (hdg 0 ζ hζ hζ1).choose_spec.2⟩
      gen := Wg_gen hinj (fun i j a _ _ => act_ex_id _ _) sep_id 0 fun a ha ha' _ => hdg 0 a ha ha' }
  let Y : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℂ := fun i => X i ^ e
  let f : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℂ := fun j => (chi Y).coeff (Fin.revPerm j : Fin (m + 1))
  have hfe : ∀ x j, eval x (f j) = (∏ i, (Polynomial.X - Polynomial.C (x i ^ e))).coeff (Fin.revPerm j : Fin (m + 1)) := fun x j => by
    simp only [f]; rw [coef_eval, idY]; rfl
  let d : Fin (m + 1) → ℕ := fun j => e * (m + 1 - (Fin.revPerm j : Fin (m + 1)))
  have hf : BasicInv (Wg (n := m + 1) LinearMap.id e False) f d := by
    refine ⟨fun j => coef_hom (D := e) Y (fun t x i => by simp [Y, mul_pow]) (Fin.revPerm j).2.le, fun j w x => ?_, fun p hp => ?_⟩
    · rw [hfe, hfe]
      exact congrArg (fun P => Polynomial.coeff P _) (coef_inv w.2 x)
    · obtain ⟨q, hq⟩ := gen_BC he0 act_ex_id (aeval (R := ℂ) f).range (fun l hl => ⟨X (Fin.revPerm ⟨l, hl⟩), by
        change aeval f (X (Fin.revPerm ⟨l, hl⟩)) = _
        rw [aeval_X]
        change (chi Y).coeff _ = _
        rw [show Fin.revPerm (Fin.revPerm (⟨l, hl⟩ : Fin (m + 1))) = ⟨l, hl⟩ from Fin.rev_rev _]⟩) (fun h => h.elim) hp
      exact ⟨q, hq.symm⟩
  have hl0 : (Fin.revPerm (Fin.last m) : ℕ) = 0 := by simp
  have hne : ∀ i : Fin m, i.castSucc ≠ i.succ := fun i => (Fin.castSucc_lt_succ).ne
  choose t ht using fun i : Fin m => hr1 i.castSucc i.succ (hne i)
  obtain ⟨g0, hg0, hg0'⟩ := hdg 0 ζ hζ hζ1
  obtain ⟨hη, hη'⟩ := root_split (m := m) he0
  set η := Complex.exp (2 * Real.pi * Complex.I / (e * (m + 1) : ℕ)) with hηd
  have hc : Acts LinearMap.id ((List.ofFn (Fin.cons g0 t : Fin (m + 1) → Wg (n := m + 1) LinearMap.id e False)).prod : Wg (n := m + 1) LinearMap.id e False)
      (List.ofFn fun i : Fin m => Equiv.swap (id i.castSucc) (id i.succ)).prod (Pi.mulSingle 0 ζ) := by
    rw [List.ofFn_succ, List.prod_cons]
    have := hg0.mul (acts_list t _ fun i => (ht i).1)
    simpa using this
  let v : Fin (m + 1) → ℂ := fun i => η ^ (m - (i : ℕ))
  have hreg : IsRegFor (Wg (n := m + 1) LinearMap.id e False) (List.ofFn (Fin.cons g0 t : Fin (m + 1) → Wg (n := m + 1) LinearMap.id e False)).prod η := by
    refine ⟨v, fun w hw => ?_, ?_⟩
    · obtain ⟨τ, z, hz, -, hg⟩ := w.2
      have h1 := reg_vec id (e := e) hη (v := v) (fun i => rfl) (fun l hl => absurd rfl (hl l)) hz hg hw he0
      refine Subtype.ext (Acts.uniq hinj hg ?_)
      have e1 : τ = 1 := inv_eq_one.mp (Equiv.ext fun i => (h1 i).1)
      have e2 : z = fun _ => 1 := funext fun i => (h1 i).2
      rw [e1, e2]; exact Acts.one _
    · exact cyc_vec hinj id Function.injective_id (fun i => rfl) (fun l hl => absurd rfl (hl l)) hc (by rw [hη', ← hζe]; simp) fun i => by simp
  obtain ⟨θ, ds, S⟩ := mk_setting hW hf (last := Fin.last m) (h := e * (m + 1)) Fin.le_last
    (fun i j hij => by simp only [d, Fin.revPerm_apply, Fin.val_rev]; have := Fin.le_def.mp hij; exact Nat.mul_le_mul_left _ (by omega)) (by simp only [d]; rw [hl0]; rfl) hreg
    ⟨Fin.cons g0 t, fun i => by refine Fin.cases ?_ (fun i => ?_) i; exacts [hg0', (ht i).2], rfl⟩
  exact ⟨f, d, θ, ds, Fin.last m, S, hl0, hfe⟩

/-- **the datum for `G(e,e,n)`**, `n = m + 2` -/
theorem exists_C {m : ℕ} (he : 2 ≤ e) (hem : ¬(e = 2 ∧ m = 0)) :
    ∃ (f : Fin (m + 2) → MvPolynomial (Fin (m + 2)) ℂ) (d : Fin (m + 2) → ℕ) (θ : Fin (m + 2) → Fin (m + 2) → MvPolynomial (Fin (m + 2)) ℂ) (ds : Fin (m + 2) → ℕ) (last : Fin (m + 2)) (σ : Equiv.Perm (Fin (m + 2))),
      Setting (Wg (n := m + 2) LinearMap.id e True) f d θ ds last (e * (m + 1)) ∧ (σ last : ℕ) = 1 ∧
      ∀ x j, eval x (f j) = if (σ j : ℕ) = 0 then ∏ i, x i else (∏ i, (Polynomial.X - Polynomial.C (x i ^ e))).coeff (σ j) := by
  have he0 : e ≠ 0 := by omega
  obtain ⟨ζ, hζp, hζe, hζ, hζ1⟩ := root_unit he
  have hζ1' : (ζ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr fun h => hζ1 (Units.ext h)
  have hinj : Function.Injective (LinearMap.id : (Fin (m + 2) → ℂ) →ₗ[ℂ] _) := fun _ _ h => h
  obtain ⟨hr, hr1⟩ := swaps_id (n := m + 2) (e := e) True
  have hdg : ∀ (i j : Fin (m + 2)), ∃ g : Wg (n := m + 2) LinearMap.id e True, Acts LinearMap.id g 1 (pr2 i j ζ) := by
    intro i j
    obtain ⟨g, hg⟩ := act_ex_id 1 (pr2 i j ζ)
    exact ⟨⟨g, _, _, (pr2_adm i j hζ).1, fun _ => (pr2_adm i j hζ).2, hg⟩, hg⟩
  -- `g v - v` for the diagonal element
  have hdv : ∀ {i j : Fin (m + 2)} {g : Wg (n := m + 2) LinearMap.id e True}, i ≠ j → Acts LinearMap.id g 1 (pr2 i j ζ) → ∀ v : Fin (m + 2) → ℂ,
      mat g *ᵥ v = v + ((ζ : ℂ) - 1) • Pi.single i (v i) + ((ζ : ℂ)⁻¹ - 1) • Pi.single j (v j) := by
    intro i j g hij hg v
    funext l
    have h3 : (mat g *ᵥ v) l = _ := hg v l
    rw [h3]
    by_cases h1 : l = i
    · subst h1; simp [pr2, hij]; ring
    · by_cases h2 : l = j
      · subst h2; simp [pr2, h1]; ring
      · simp [pr2, h1, h2]
  have hW : IsCRG (Wg (n := m + 2) LinearMap.id e True) :=
    { finite := Wg_finite hinj he0
      irr := irr_BC (fun i j hij => ⟨_, (hr1 i j hij).choose_spec.1⟩) fun U hU v hv i hi => by
        obtain ⟨j, hj⟩ : ∃ j, j ≠ i := exists_ne i
        obtain ⟨g, hg⟩ := hdg i j
        have h1 := U.sub_mem (hU g v hv) hv
        rw [hdv hj.symm hg] at h1
        by_cases h3 : ∃ l, l ≠ i ∧ l ≠ j
        · obtain ⟨l, hl, hl'⟩ := h3
          obtain ⟨g', hg'⟩ := hdg i l
          have h2 := U.sub_mem (hU g' _ h1) h1
          rw [hdv hl.symm hg'] at h2
          have h4 := U.smul_mem ((((ζ : ℂ) - 1) * ((ζ : ℂ) - 1) * v i)⁻¹) h2
          convert h4 using 1
          funext r
          have h5 : ((ζ : ℂ) - 1) * ((ζ : ℂ) - 1) * v i ≠ 0 := mul_ne_zero (mul_ne_zero hζ1' hζ1') hi
          by_cases r1 : r = i
          · subst r1
            simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hj.symm, Pi.single_eq_of_ne hl.symm, Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hl', smul_eq_mul]
            rw [eq_inv_mul_iff_mul_eq₀ h5]; ring
          · by_cases r2 : r = l
            · subst r2; simp [hl, hl']
            · simp [r1, r2]
        · push Not at h3
          have hm0 : m = 0 := by
            by_contra hm
            have h5 : (Finset.univ : Finset (Fin (m + 2))) ⊆ {i, j} := fun l _ => by
              by_cases hl : l = i
              · simp [hl]
              · simp [h3 l hl]
            have h6 := Finset.card_le_card h5
            have h7 := Finset.card_le_two (a := i) (b := j)
            simp at h6; omega
          have he3 : 3 ≤ e := by by_contra h; exact hem ⟨by omega, hm0⟩
          have hz2 : (ζ : ℂ) - (ζ : ℂ)⁻¹ ≠ 0 := by
            intro h
            have h0 := ζ.ne_zero
            have h1 : (ζ : ℂ) ^ 2 = 1 := by field_simp at h; linear_combination h
            have := Nat.le_of_dvd (by omega) (hζp.dvd_of_pow_eq_one 2 h1); omega
          have h2 := U.sub_mem (hU g _ h1) (U.smul_mem ((ζ : ℂ)⁻¹) h1)
          rw [hdv hj.symm hg] at h2
          have h4 := U.smul_mem ((((ζ : ℂ) - (ζ : ℂ)⁻¹) * ((ζ : ℂ) - 1) * v i)⁻¹) h2
          convert h4 using 1
          funext r
          have h5 : ((ζ : ℂ) - (ζ : ℂ)⁻¹) * ((ζ : ℂ) - 1) * v i ≠ 0 := mul_ne_zero (mul_ne_zero hz2 hζ1') hi
          by_cases r1 : r = i
          · subst r1
            simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hj.symm, Pi.single_eq_of_ne hj, smul_eq_mul]
            rw [eq_inv_mul_iff_mul_eq₀ h5]; ring
          · rw [h3 r r1]
            simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj.symm, smul_eq_mul]
            ring
      nontriv := ⟨_, refl_ne_one (hr1 0 1 (by simp)).choose_spec.2⟩
      gen := Wg_gen hinj (fun i j a _ _ => act_ex_id _ _) sep_id 0 fun a _ _ h => absurd trivial h }
  let Y : Fin (m + 2) → MvPolynomial (Fin (m + 2)) ℂ := fun i => X i ^ e
  let f0 : Fin (m + 2) → MvPolynomial (Fin (m + 2)) ℂ := fun j => if (j : ℕ) = 0 then ∏ i, X i else (chi Y).coeff j
  let d0 : Fin (m + 2) → ℕ := fun j => if (j : ℕ) = 0 then m + 2 else e * (m + 2 - j)
  have hfe : ∀ x j, eval x (f0 j) = if (j : ℕ) = 0 then ∏ i, x i else (∏ i, (Polynomial.X - Polynomial.C (x i ^ e))).coeff j := fun x j => by
    simp only [f0]; split_ifs
    · simp
    · rw [coef_eval, idY]; rfl
  have hf0 : BasicInv (Wg (n := m + 2) LinearMap.id e True) f0 d0 := by
    refine ⟨fun j => ?_, fun j w x => ?_, fun p hp => ?_⟩
    · simp only [f0, d0]; split_ifs
      · refine hom_of_smul fun t x => ?_
        simp [Finset.prod_mul_distrib]
      · exact coef_hom (D := e) Y (fun t x i => by simp [Y, mul_pow]) j.2.le
    · rw [hfe, hfe]; split_ifs
      · obtain ⟨τ, z, -, hz, hg⟩ := w.2
        have h1 : ∀ i, (mat w *ᵥ x) i = z i * x (τ⁻¹ i) := fun i => hg x i
        rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_mul_distrib, Equiv.prod_comp τ⁻¹ x, ← Units.coe_prod, hz trivial, Units.val_one, one_mul]
      · exact congrArg (fun P => Polynomial.coeff P _) (coef_inv w.2 x)
    · have h0 : ∏ i, (X i : MvPolynomial (Fin (m + 2)) ℂ) ∈ (aeval (R := ℂ) f0).range := ⟨X 0, by simp [f0]⟩
      obtain ⟨q, hq⟩ := gen_BC he0 act_ex_id (aeval (R := ℂ) f0).range (fun l hl => by
        rcases Nat.eq_zero_or_pos l with h | h
        · subst h
          have : (chi fun i : Fin (m + 2) => (X i : MvPolynomial (Fin (m + 2)) ℂ) ^ e).coeff 0 = (-1) ^ (m + 2) * (∏ i, X i) ^ e := by
            rw [Polynomial.coeff_zero_eq_eval_zero, chi, Polynomial.eval_prod, ← Finset.prod_pow, show ((-1 : MvPolynomial (Fin (m + 2)) ℂ)) ^ (m + 2) = ∏ _i : Fin (m + 2), (-1) by simp, ← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun i _ => by simp
          rw [this]
          exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _) (Subalgebra.pow_mem _ h0 _)
        · exact ⟨X ⟨l, hl⟩, by simp [f0, Y, h.ne']⟩) (fun _ => h0) hp
      exact ⟨q, hq.symm⟩
  -- the order by the degrees
  let σ : Equiv.Perm (Fin (m + 2)) := Tuple.sort d0
  have hmono : Monotone (d0 ∘ σ) := Tuple.monotone_sort d0
  have hf := basicInv_perm hf0 σ
  have hσ : σ (Fin.last (m + 1)) = 1 := by
    have h1 := hmono (Fin.le_last (σ.symm 1))
    simp only [Function.comp, Equiv.apply_symm_apply] at h1
    have h2 : d0 1 = e * (m + 1) := by simp [d0]
    rw [h2] at h1
    by_contra h3
    set j := σ (Fin.last (m + 1))
    have h4 : (j : ℕ) ≠ 1 := fun h => h3 (Fin.ext (by simpa using h))
    simp only [d0] at h1
    split_ifs at h1 with h5
    · have h6 : 2 * (m + 1) ≤ e * (m + 1) := Nat.mul_le_mul_right _ he
      have hm0 : m = 0 := by omega
      subst hm0; exact hem ⟨by omega, rfl⟩
    · have h6 : m + 1 ≤ m + 2 - j := Nat.le_of_mul_le_mul_left h1 (by omega)
      omega
  have hσ1 : (σ (Fin.last (m + 1)) : ℕ) = 1 := by rw [hσ]; simp
  -- the Coxeter element
  have hne : ∀ i : Fin m, i.castSucc.castSucc ≠ i.succ.castSucc := fun i h => (Fin.castSucc_lt_succ (i := i)).ne (Fin.castSucc_injective _ h)
  choose t ht using fun i : Fin m => hr1 i.castSucc.castSucc i.succ.castSucc (hne i)
  have h0l : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := fun h => by have := congrArg Fin.val h; simp at this
  obtain ⟨g1, hg1, hg1'⟩ := hr 0 (Fin.last (m + 1)) ζ h0l hζ
  obtain ⟨g2, hg2, hg2'⟩ := hr1 0 (Fin.last (m + 1)) h0l
  obtain ⟨hη, hη'⟩ := root_split (m := m) he0
  set η := Complex.exp (2 * Real.pi * Complex.I / (e * (m + 1) : ℕ)) with hηd
  let T : Fin (m + 2) → Wg (n := m + 2) LinearMap.id e True := Fin.cons g1 (Fin.cons g2 t)
  let a : Fin (m + 1) → Fin (m + 2) := Fin.castSucc
  have hc : Acts LinearMap.id ((List.ofFn T).prod : Wg (n := m + 2) LinearMap.id e True) (List.ofFn fun i : Fin m => Equiv.swap (a i.castSucc) (a i.succ)).prod (pr2 0 (Fin.last (m + 1)) ζ) := by
    have h1 : (List.ofFn T).prod = g1 * (g2 * (List.ofFn t).prod) := by simp only [T]; rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons]; rfl
    rw [h1]
    have := hg1.mul (hg2.mul (acts_list t _ fun i => (ht i).1))
    rw [Equiv.swap_mul_self_mul] at this
    simp only [mul_one] at this
    exact this
  let v : Fin (m + 2) → ℂ := Fin.snoc (fun i : Fin (m + 1) => η ^ (m - (i : ℕ))) 0
  have hv : ∀ i, (LinearMap.id : (Fin (m + 2) → ℂ) →ₗ[ℂ] (Fin (m + 2) → ℂ)) v (a i) = η ^ (m - (i : ℕ)) := fun i => by
    change v i.castSucc = _; simp only [v]; rw [Fin.snoc_castSucc]
  have hv' : ∀ l, (∀ i, l ≠ a i) → (LinearMap.id : (Fin (m + 2) → ℂ) →ₗ[ℂ] (Fin (m + 2) → ℂ)) v l = 0 := fun l hl => by
    have : l = Fin.last (m + 1) := by
      by_contra h
      obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr h
      exact hl j hj.symm
    rw [this]; change v _ = _; simp only [v]; rw [Fin.snoc_last]
  have hreg : IsRegFor (Wg (n := m + 2) LinearMap.id e True) (List.ofFn T).prod η := by
    refine ⟨v, fun w hw => ?_, ?_⟩
    · obtain ⟨τ, z, hz, hz', hg⟩ := w.2
      have h1 := reg_vec a (e := e) hη (v := v) hv hv' hz hg hw he0
      refine Subtype.ext (Acts.uniq hinj hg ?_)
      have e1 : τ = 1 := by
        refine inv_eq_one.mp (Equiv.ext fun i => ?_)
        refine Fin.lastCases ?_ (fun i => (h1 i).1) i
        change τ⁻¹ (Fin.last (m + 1)) = Fin.last (m + 1)
        by_contra h
        obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr h
        have := (h1 j).1.trans hj
        exact Fin.castSucc_ne_last j (τ⁻¹.injective this)
      have e2 : z = fun _ => 1 := by
        funext i
        refine Fin.lastCases ?_ (fun i => (h1 i).2) i
        have h2 := hz' trivial
        rwa [Fin.prod_univ_castSucc, Finset.prod_eq_one fun i _ => (h1 i).2, one_mul] at h2
      rw [e1, e2]; exact Acts.one _
    · refine cyc_vec hinj a (Fin.castSucc_injective _) hv hv' hc ?_ fun i => ?_
      · rw [hη', ← hζe]
        have : pr2 0 (Fin.last (m + 1)) ζ (a 0) = ζ := by
          change pr2 0 (Fin.last (m + 1)) ζ 0 = ζ; simp [pr2, h0l]
        rw [this]
      · have q1 : a i.succ ≠ 0 := fun h => by have := congrArg Fin.val h; simp [a] at this
        have q2 : a i.succ ≠ Fin.last (m + 1) := Fin.castSucc_ne_last _
        simp [pr2, q1, q2]
  obtain ⟨θ, ds, S⟩ := mk_setting hW hf (last := Fin.last (m + 1)) (h := e * (m + 1)) Fin.le_last hmono (by simp only [Function.comp, hσ]; simp [d0]) hreg
    ⟨T, fun i => by
      refine Fin.cases hg1' (fun i => ?_) i
      refine Fin.cases hg2' (fun i => (ht i).2) i, rfl⟩
  exact ⟨f0 ∘ σ, d0 ∘ σ, θ, ds, Fin.last (m + 1), σ, S, hσ1, fun x j => hfe x (σ j)⟩

end typeBC

end exist

/-- **Proposition 13.3 (ex:explicit), case (A).** Source: `W = S_h`, `h = n + 1 ≥ 2`, acts on `V = {x ∈ ℂ^h : ∑ x_i = 0}`; `χ(z) = ∏ (z - x_i)`; the basic
invariants are the coefficients of `z^0, ..., z^(h-2)` in `χ`, and `f_n = χ(0)`. If `χ^(k+1) = q χ' + r` with `deg r < h - 1`, then `Θ(x)_i = (-1)^k h q(x_i)` for `1 ≤ i ≤ h`.
HAND PROOF (one proof for the three cases). Let `D = z^ε χ' - κ χ` with `(ε, κ) = (0,0), (1,0), (1,1)` in the cases (A), (B), (C); `D` has the degree `n` and depends only on the invariants `f_1, ..., f_(n-1)`.
Let `Y_i` be the zeros of `χ`. (1) For each polynomial `p`, `∑ p(Y_i) ∏_(l ≠ i)(z - Y_l) ≡ p χ'` modulo `χ` (`lag`). So if `χ | N_0` and `N_0 = q D + r`, and the zeros move with the speeds `c Y_i^ε q(Y_i)`,
then the derivative of `χ` is `c r` (`motion`: both sides have a degree less than `deg χ` and agree modulo `χ`). (2) Let `L` be the coordinate isomorphism from `ℂ[z]/(D)` onto `ℂ^n` in which the derivative of `χ`
becomes the derivative of `(f_1, ..., f_n)` (in (C) at the points with `x_1 ... x_n ≠ 0`). The fields for `N_0 = χ z^j` have the images `c L(χ z^j)`. Since `χ ≡ u z^κ` modulo `D`, with `u = χ` in (A), (B) and
`u = χ'` in (C), these are the columns of `B K`, where `B = L u L⁻¹` and `K` is invertible and constant on the lines `s + t e_n`, and `B(s + t e_n) = B(s) + t`. These fields are `W`-equivariant, because `J` is
injective off a hypersurface. (3) So `U(s) A(s) = B(s) K(s)` with a matrix `A` of polynomials; on a line `(U + t) A(t) = (B + t) K`, and by comparison of the highest powers of `t` this gives `U = B` (`mat_ident`,
`Um_ident`). (4) So `J Θ = (-1)^k h U^(k+1) e_n = (-1)^k h L(u^(k+1) z^κ) = (-1)^k h L(χ u^k)`, and by (1) this is `J` of the field with the speeds `(-1)^k h Y_i^ε q(Y_i)`. `J` is injective off a hypersurface, so
the two polynomial fields are equal (`Fam8.core`). In (A) `∑ q(x_i) = 0` because `deg r < h - 1`, so the field is tangent to `V`. (5) The data exist: `W` is irreducible and generated by its reflections; its invariants
are the polynomials in the coefficients (main theorem on symmetric polynomials); the Coxeter cycle has a regular eigenvector and is a product of `n` reflections, so (D) holds (`exists_A`, `exists_B`, `exists_C`).
FIDELITY. `V` is given by any injective linear map `φ : ℂ^n → ℂ^(n+1)` with the image `{y : ∑ y_i = 0}` (one exists: `exists_phi`), and `W` is the group of the matrices that act on `φ(x)` by permutations (`mem_SA`).
The formula is stated for EVERY choice of the order of the basic invariants with `f_n = χ(0)` last, of the basic fields and of the pencil; the first part says that such data exist (not empty). `Setting` contains (D),
the degrees in increasing order and `h = d_n`; `h = n + 1` is a conclusion. The formula is stated for `q`, `r` with the printed property. The printed proof uses the speed of the roots of `π(x)`; the Lean proof is
another one. No cited theorem. No difference in the statement. -/
theorem proposition_explicit_A (hn : 0 < n) {φ : (Fin n → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)} (hφ : Function.Injective φ) (hφ' : ∀ y, (∃ x, φ x = y) ↔ ∑ i, y i = 0) :
    (∃ f d θ ds last, ∃ (σ : Equiv.Perm (Fin n)) (M0 M1 : _), Setting (Wg φ 1 False) f d θ ds last (n + 1) ∧ (σ last : ℕ) = 0 ∧
      (∀ x j, eval x (f j) = (∏ i, (Polynomial.X - Polynomial.C (φ x i))).coeff (σ j)) ∧ IsPencil f θ last M0 M1) ∧
    ∀ f d θ ds last h (σ : Equiv.Perm (Fin n)) M0 M1, Setting (Wg φ 1 False) f d θ ds last h → (σ last : ℕ) = 0 →
      (∀ x j, eval x (f j) = (∏ i, (Polynomial.X - Polynomial.C (φ x i))).coeff (σ j)) → IsPencil f θ last M0 M1 →
      ∀ k, 1 ≤ k → ∀ (x : Fin n → ℂ) (q r : Polynomial ℂ),
        (∏ i, (Polynomial.X - Polynomial.C (φ x i))) ^ (k + 1) = q * Polynomial.derivative (∏ i, (Polynomial.X - Polynomial.C (φ x i))) + r → r.degree < n →
        h = n + 1 ∧ ∀ i, φ (Theta f θ last h M0 M1 k x) i = (-1) ^ k * (n + 1) * q.eval (φ x i) := by
  constructor
  · obtain ⟨f, d, θ, ds, last, S, h1, h2⟩ := exists_A hn hφ hφ'
    obtain ⟨M, hM, -⟩ := pencil_exists S
    exact ⟨f, d, θ, ds, last, Fin.revPerm, M.1, M.2, S, h1, h2, hM⟩
  · intro f d θ ds last h σ M0 M1 S hσ hf hM k hk x q r hq hr
    exact explicit_A S hM hk φ hφ hφ' σ hσ hf x hq hr

/-- **Proposition 13.3 (ex:explicit), case (B).** Source: `W = G(e,1,n)`, `e ≥ 2`, `n ≥ 1` (the printed `d` is `e`), `X_i = x_i^e`, `χ(z) = ∏ (z - X_i)`, `f_n = χ(0)`. If
`χ^(k+1) = q z χ' + r` with `deg r < n`, then `Θ(x)_i = (-1)^k n x_i q(X_i)`.
HAND PROOF. See case (A), with `ε = 1`, `κ = 0`.
FIDELITY. `Wg id e False` is the group of the monomial matrices whose entries are `e`-th roots of 1 (`mem_SBC`). The formula holds for every choice of the order of the basic invariants with `f_n` last, of the basic
fields and of the pencil, and such data exist. `h = e n` is a conclusion. No cited theorem. No difference in the statement. -/
theorem proposition_explicit_B (hn : 0 < n) {e : ℕ} (he : 2 ≤ e) :
    (∃ f d θ ds last, ∃ (σ : Equiv.Perm (Fin n)) (M0 M1 : _), Setting (Wg (n := n) LinearMap.id e False) f d θ ds last (e * n) ∧ (σ last : ℕ) = 0 ∧
      (∀ x j, eval x (f j) = (∏ i, (Polynomial.X - Polynomial.C (x i ^ e))).coeff (σ j)) ∧ IsPencil f θ last M0 M1) ∧
    ∀ f d θ ds last h (σ : Equiv.Perm (Fin n)) M0 M1, Setting (Wg (n := n) LinearMap.id e False) f d θ ds last h → (σ last : ℕ) = 0 →
      (∀ x j, eval x (f j) = (∏ i, (Polynomial.X - Polynomial.C (x i ^ e))).coeff (σ j)) → IsPencil f θ last M0 M1 →
      ∀ k, 1 ≤ k → ∀ (x : Fin n → ℂ) (q r : Polynomial ℂ),
        (∏ i, (Polynomial.X - Polynomial.C (x i ^ e))) ^ (k + 1) = q * (Polynomial.X * Polynomial.derivative (∏ i, (Polynomial.X - Polynomial.C (x i ^ e)))) + r → r.degree < n →
        h = e * n ∧ ∀ i, Theta f θ last h M0 M1 k x i = (-1) ^ k * n * x i * q.eval (x i ^ e) := by
  constructor
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨f, d, θ, ds, last, S, h1, h2⟩ := exists_B (m := m) he
    obtain ⟨M, hM, -⟩ := pencil_exists S
    exact ⟨f, d, θ, ds, last, Fin.revPerm, M.1, M.2, S, h1, h2, hM⟩
  · intro f d θ ds last h σ M0 M1 S hσ hf hM k hk x q r hq hr
    exact explicit_B (by omega) S hM hk σ hσ hf x hq hr

/-- **Proposition 13.3 (ex:explicit), case (C).** Source: `W = G(e,e,n)`, `e, n ≥ 2`, `(e,n) ≠ (2,2)` (the printed `d` is `e`), `X_i = x_i^e`, `χ(z) = ∏ (z - X_i)`; the basic
invariants are the coefficients of `z^1, ..., z^(n-1)` in `χ` and `x_1 ... x_n` in the place of `χ(0)`; `f_n` is the coefficient of `z`. If `χ (χ')^k = q (z χ' - χ) + r` with `deg r < n`, then
`Θ(x)_i = (-1)^k (n-1) x_i q(X_i)`.
HAND PROOF. See case (A), with `ε = κ = 1`, `u = χ'`.
FIDELITY. `Wg id e True` is the group of the monomial matrices whose entries are `e`-th roots of 1 with the product 1 (`mem_SBC`). The formula holds for every choice of the order of the basic invariants with the
coefficient of `z` last, of the basic fields and of the pencil, and such data exist. `h = e (n-1)` is a conclusion. No cited theorem. No difference in the statement. -/
theorem proposition_explicit_C {e : ℕ} (he : 2 ≤ e) (hn : 2 ≤ n) (hen : ¬(e = 2 ∧ n = 2)) :
    (∃ f d θ ds last, ∃ (σ : Equiv.Perm (Fin n)) (M0 M1 : _), Setting (Wg (n := n) LinearMap.id e True) f d θ ds last (e * (n - 1)) ∧ (σ last : ℕ) = 1 ∧
      (∀ x j, eval x (f j) = if (σ j : ℕ) = 0 then ∏ i, x i else (∏ i, (Polynomial.X - Polynomial.C (x i ^ e))).coeff (σ j)) ∧ IsPencil f θ last M0 M1) ∧
    ∀ f d θ ds last h (σ : Equiv.Perm (Fin n)) M0 M1, Setting (Wg (n := n) LinearMap.id e True) f d θ ds last h → (σ last : ℕ) = 1 →
      (∀ x j, eval x (f j) = if (σ j : ℕ) = 0 then ∏ i, x i else (∏ i, (Polynomial.X - Polynomial.C (x i ^ e))).coeff (σ j)) → IsPencil f θ last M0 M1 →
      ∀ k, 1 ≤ k → ∀ (x : Fin n → ℂ) (q r : Polynomial ℂ),
        (∏ i, (Polynomial.X - Polynomial.C (x i ^ e))) * Polynomial.derivative (∏ i, (Polynomial.X - Polynomial.C (x i ^ e))) ^ k =
          q * (Polynomial.X * Polynomial.derivative (∏ i, (Polynomial.X - Polynomial.C (x i ^ e))) - ∏ i, (Polynomial.X - Polynomial.C (x i ^ e))) + r → r.degree < n →
        h = e * (n - 1) ∧ ∀ i, Theta f θ last h M0 M1 k x i = (-1) ^ k * (n - 1) * x i * q.eval (x i ^ e) := by
  constructor
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨f, d, θ, ds, last, σ, S, h1, h2⟩ := exists_C (m := m) he (by omega)
    obtain ⟨M, hM, -⟩ := pencil_exists S
    exact ⟨f, d, θ, ds, last, σ, M.1, M.2, S, h1, h2, hM⟩
  · intro f d θ ds last h σ M0 M1 S hσ hf hM k hk x q r hq hr
    exact explicit_C (by omega) hn S hM hk σ hσ hf x hq hr

end PLP8

end ComplexParking
