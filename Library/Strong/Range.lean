/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Strong.Intermediate

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Theorem 1.2(3), Theorem 12.1 (the range) and Proposition 12.2 of "The Strong Parking Conjecture for reflection groups". For k >= 2 the Lean proof is a proof of its own; for k = 1 and n >= 3 it uses the theorem thm8 of another file, which gives a system that is not reduced.

OBJECTS. W is a finite irreducible real reflection group on R^n (R^n is not 0), c a Coxeter element, h its order, k = m+1 >= 1. A SYSTEM is a W-equivariant n-tuple T of homogeneous polynomials of degree kh+1 over C with the only zero 0. (In Lean the finiteness of the quotient of the polynomial ring by the T_i is a further clause of the definition; it follows from the only zero.) T is reduced if the quotient of the polynomial ring by the T_i - x_i has no nilpotent element except 0. A fixed point x is simple if det(dT(x) - 1) is not 0.
The DATUM of (W, c): basic invariants p_i of degrees d_i, where "one" is the index of the invariant x.x/2 of degree 2 and "last" is the index with d_last = h; and a vector v with c v = z v, z = e^(2 pi i/h), on no mirror, with p_i(v) = 0 for i different from last (pv) and p_last(v) different from 0. So v is not 0, because p_last(0) = 0 (v_ne).

1. dual. Let B be the matrix of the scalar products grad p_i . grad p_j. Its entries are invariant of degree d_i + d_j - 2, so they are polynomials in the values z of the invariants. Let e be the point z with the coordinate 1 at last and 0 elsewhere, and eta_0 = B(e) - B(0). The determinant of eta_0 is not 0 (part of the library on the datum). As d_i + d_j - 2 < 2h, an entry of B has no monomial that is divisible by the square of the last coordinate, so on the line through 0 and e it is a constant plus a linear function. The scaling of the coordinates of x by 2 multiplies the last value by 2^h and the entry by 2^(d_i+d_j-2), and this gives (2^(h+2) - 2^(d_i+d_j)) eta_0(i,j) = 0. If d_i + d_j were different from h+2 for all j, the row i of eta_0 would be 0. So for each i there is a j with d_i + d_j = h+2.

2. no_line. Let O be a field over C, tau_a (a in a finite set) algebraically independent over C in O, and Th_a and S n-tuples of forms of the same degree. Let y in O^n be not 0 with sum of tau_a Th_a(y) = 0, and let S(y) = sum of t_a Th_a(y) with t_a in O. In O(X) the elements X and tau_a - X t_a are algebraically independent over C, and X S + sum of (tau_a - X t_a) Th_a is 0 at y. If some combination c S + sum of t0_a Th_a with complex coefficients had only the zero 0, the same would hold for the generic combination, by specialization (generic_ne): a valuation of O whose ring contains the coefficients and sends them to the complex ones carries a scaled zero of the generic combination to a zero of the special one. So y = 0, a contradiction.

3. The hyperplane (coreM). Let M = k >= 2. For invariants g_i of degree Mh+2-d_i the map T = sum of g_i grad p_i is equivariant of degree Mh+1. Let u be the vector with (grad p_i(v)).u = 1 for i = one and 0 for all other i; it exists because the gradients at v are a basis. Let H be the space of the tuples g such that the derivative of g_last at v in the direction u is 0. Claim: for n >= 2, and not (n = 2, M = 2, h odd), H contains a tuple whose map is a system.
Suppose not. Take a basis of H and algebraically independent coefficients. The generic element of H then has a zero y different from 0 over a larger field. The space of all tuples contains a system g_M. The invariant s = p_one p_last^(M-1) has a nonzero derivative at v in the direction u, so g_M - const s e_last is in H. By specialization to this element, p_one(y) and p_last(y) are not 0, because a common zero of this element and of p_one or of p_last would be a zero of g_M. Next, let r be an invariant of degree (M-1)h+2 whose derivative at v in the direction u is 0. Then r(y) = 0: otherwise the value of the map of s e_last at y is a multiple of the value of the map of r e_last, which is in H, and 2 gives a contradiction with the system g_M. If h is even or M >= 3, there are a >= 0 and b >= 0 with r = p_one^(a+2) p_last^b of this degree; its derivative is 0, because p_one(v) = 0, and r(y) is not 0. This is a contradiction. In the last case M = 2, h is odd and n >= 3. There is an index j different from one and last, and by 1 there is j' with d_j + d_j' = h+2; also j' is not one and not last. For r = p_j p_j' the derivative at v is 0, because both factors are 0 at v. So p_j(y) = 0 or p_j'(y) = 0. So there is an index j0 different from one with p_j0(y) = 0. Scale y such that p_one(y) = 1. The coordinates of y depend on the independent coefficients. A count of ranks (rank_lemma) shows that for each vector w orthogonal to y there is a derivation of the field over C that sends each p_i(y) to (grad p_i(y)).w. A specialization argument shows that the matrix of the gradients of the p_i at y is invertible. So there is a w with (grad p_j0(y)).w = 1 and (grad p_i(y)).w = 0 for all other i. As grad p_one(y) = y, w is orthogonal to y. The derivation of w sends p_j0(y) = 0 to 1, which is impossible.

4. A system that is not reduced for k >= 2 (assembleM, fuss). For g in H let T be the map. At v the values g_i(v) are 0 for i different from one, because the degree of g_i is not a multiple of h. The derivatives of all g_i at v in the direction u are 0: for g_last by the definition of H, and for the others because h does not divide the degree minus 2. So T(v) = a v and dT(v) u = a u with a = g_one(v). As T has only the zero 0, a is not 0. Choose l with l^(kh) a = 1. Then l v is a fixed point, and dT(l v) u = l^(kh) a u = u with u different from 0. So the fixed point l v is not simple, and T is not reduced.

5. Rank one. A system is T(x) = a x^(kh+1), a not 0. At a fixed point x different from 0 the derivative is kh+1, by Euler, and not 1; at 0 it is 0.

6. Rank two (simple_two). For T of degree Mh+1 let b(T) = T_0 x_1 - T_1 x_0 and N = x_0 dp_last/dx_1 - x_1 dp_last/dx_0.
factor: b(T) = N a with an invariant a of degree (M-1)h+2. The zeros of N are the points on the mirrors, and N is a product of different linear forms (up to a constant). At a point x on a mirror T(x) is on the same mirror line, so b(T) is 0 there. So N divides b(T). Under w both b(T) and N get the factor det(w), so a is invariant, and its degree is Mh+2-h.
exists_root is used to show that b(T) is not 0: if b(T) = 0, then T = q (x_0, x_1) with a form q that is not constant; q has a zero different from 0, which would be a zero of T. The proof of exists_root: if q has no zero except 0, then by the theorem of zeros of Hilbert q divides a power of x_0 and a power of x_1, so q is a unit.
de_lin: the derivative of a polynomial at x is linear in the direction.
Let x be a fixed point that is not simple. Then x is not 0, and dT(x) u = u for some u different from 0. By Euler dT(x) x = (Mh+1) x, so x and u are independent. The derivatives of b(T) at x in the directions u and x are 0, so all first derivatives of b(T) at x are 0, that is, x is on a multiple line of zeros of b(T) = N a.
last_ne: if h is odd, p_last is not 0 at a point x different from 0 of a mirror. Let a_0 be the root of the mirror, so x.a_0 = 0. The gradient of p_last at x is a multiple of x with the factor h p_last(x)/(x.x). If p_last(x) = 0, the gradient is 0, and by Euler the Hessian at x is 0 on x. The Laplacian of p_last is an invariant of the odd degree h-2, and all invariants of a degree less than h are polynomials in p_one, which have even degree; so the Laplacian is 0. So the Hessian has trace 0, and it is 0 on x, so its eigenvalue on a_0 is 0. But this eigenvalue is not 0 (theorem ee_last). The reason: f(z) = 2 p_one(z) - (x.z)^2/(x.x) is invariant under the stabilizer of x and has the gradient 0 at 0 and the Hessian eigenvalue 2 on a_0. By the theorem on local invariants (hs_comb) this eigenvalue is a combination of the numbers ee_i = (eigenvalue of the Hessian of p_i at x on a_0) - d_i p_i(x)/(x.x). The number for p_one is 0, so the number for p_last is not 0; for p_last(x) = 0 it is the eigenvalue.
End for M = 1: a has degree 2, so a = r p_one with r not 0. End for M = 2 and h odd: a has degree h+2, which is odd, so a = r p_one p_last with r not 0. If x is on a mirror, then N(x) = 0 with a nonzero derivative, so a(x) = 0. But p_one(x) = x.x/2 is not 0, because the mirror is a real line, and p_last(x) is not 0 by last_ne. This is a contradiction. If x is on no mirror, then N(x) is not 0, so a and all its first derivatives are 0 at x. For a = r p_one the derivative is r x.w, which is not 0 for some w. For a = r p_one p_last: if p_one(x) = 0, the derivative gives p_last(x) = 0, so both basic invariants are 0 at x and x = 0, a contradiction. If p_last(x) = 0 and p_one(x) is not 0, the derivative gives that the gradient of p_last is 0 at x, so N(x) = 0, a contradiction.

7. range_simple. Outside the list n >= 2, because R^n is not 0. For k = 1 the rank is at least 3, and thm8 gives a system with a fixed point that is not simple. For k >= 2, 4 gives one, because the case n = 2, k = 2, h odd is excluded. In the list 5 and 6 apply.

8. D_poly, lin_zero, reduced_of_simple. D_poly: both sides are C-linear in f, they agree for constants and for the variables, and by the rule of Leibniz they agree for fg if they agree for f and for g; so the formula follows by induction on f. lin_zero: multiply J w = 0 by the adjugate of J; this gives det(J) w_k = 0 for each k, and then w_k = u det(J) w_k = 0. reduced_of_simple: in the quotient ring the Jacobian determinant is a unit, so all differentials are 0, and an algebra of finite type over C without differentials is reduced.

9. range, not_reduced_exists, strong_only_if. A system is reduced if and only if all its fixed points are simple: one direction is 8, the other says that the local ring at a fixed point that is not simple has a nilpotent element. So range is range_simple. The second statement is its negation. The strong version says that each system satisfies a list of conclusions, and one of these is that all fixed points are simple. So it implies that the pair is in the list. two_le_deg: h >= 1 and k >= 1, so kh+1 >= 2.

=== STATEMENTS
* no_line : Let O be a field that contains C, let tau_a (a in a finite set I) be algebraically independent over C in O, and let Th_a (a in I) and S be n-tuples of homogeneous polynomials over C of one degree m. Let y in O^n be not 0 with sum over a of tau_a Th_a(y) = 0, and let S(y) = sum over a of t_a Th_a(y) with t_a in O. Then for no complex numbers c and t0_a does the map c S + sum over a of t0_a Th_a have only the zero 0 in C^n. (In Lean: such numbers give a contradiction.)
  Reader verdict: FAITHFUL
* pv : For the datum of (W, c) and each index i different from last: p_i(v) = 0.
  Reader verdict: FAITHFUL
* v_ne : For the datum of (W, c): the vector v is not 0.
  Reader verdict: FAITHFUL
* dual : For the datum of (W, c) and each index i there is an index j with d_i + d_j = h + 2, where d_i are the degrees of the basic invariants.
  Reader verdict: FAITHFUL
* two_le_deg : For a finite group W of linear isometries of R^n, c in W and m >= 0: 2 <= (m+1) ord(c) + 1, where ord(c) is the order of c.
  Reader verdict: FAITHFUL
* de_lin : For x, v, w in C^n, complex a, b and a polynomial f in n variables: the derivative of f at x in the direction a v + b w is a times the derivative in the direction v plus b times the derivative in the direction w.
  Reader verdict: FAITHFUL
* exists_root : Each polynomial q in two variables over C that is not a unit has a zero x in C^2 different from 0. The polynomial q does not have to be homogeneous, and q = 0 is allowed.
  Reader verdict: FAITHFUL
* factor : For a datum of rank 2, M >= 1, and a pair T of homogeneous polynomials of degree Mh+1 with T(w z) = w T(z) for all w in W and z in C^2: there is a W-invariant homogeneous polynomial a of degree (M-1)h+2 (it can be 0) with T_0 x_1 - T_1 x_0 = N a, where N = x_0 dp_last/dx_1 - x_1 dp_last/dx_0.
  Reader verdict: FAITHFUL
* last_ne : For a datum of rank 2 with h odd: if x in C^2 is not 0 and is fixed by a reflection of W with a root a_0, then p_last(x) is not 0.
  Reader verdict: FAITHFUL
* range_simple : Let W be a finite irreducible real reflection group on R^n, c a Coxeter element, h its order and k = m+1 >= 1. Then the following are equivalent: for each system T of degree kh+1 and each fixed point x of T, det(d(T - id)(x)) is not 0; and: n = 1, or n = 2 and k = 1, or n = 2, k = 2 and h is odd.
  Reader verdict: FAITHFUL
* D_poly : Let A be a commutative algebra over C and over the polynomial ring C[x_1,...,x_n], in a compatible way. For each polynomial f the universal derivation d of A over C satisfies d(f) = sum over j of (df/dx_j) d(x_j), where polynomials stand for their images in A.
  Reader verdict: FAITHFUL
* lin_zero : Let A be a commutative ring, N an A-module, J an n x n matrix over A, and u in A with u det(J) = 1. If w_1,...,w_n in N satisfy sum over j of J_ij w_j = 0 for each i, then all w_k = 0.
  Reader verdict: FAITHFUL
* reduced_of_simple : Let F_1,...,F_n be polynomials in n variables over C such that at each common zero x the determinant of the matrix (dF_i/dx_j)(x) is not 0. Then the quotient of the polynomial ring by the ideal of the F_i has no nilpotent element except 0.
  Reader verdict: FAITHFUL
* range : Let W be a finite irreducible real reflection group on R^n, c a Coxeter element, h its order and k = m+1 >= 1. Then the following are equivalent: for each system T of degree kh+1 the quotient of C[x_1,...,x_n] by the T_i - x_i is reduced; and: n = 1, or n = 2 and k = 1, or n = 2, k = 2 and h is odd.
  Reader verdict: FAITHFUL
* not_reduced_exists : With W, c, h, k as in range: if neither n = 1, nor n = 2 and k = 1, nor n = 2, k = 2 and h odd, then there is a system T of degree kh+1 for which the quotient of the polynomial ring by the T_i - x_i is not reduced.
  Reader verdict: FAITHFUL
* strong_only_if : With W, c, h, k as in range: if each system T of degree kh+1 satisfies the conclusion of the strong version of the conjecture (in the form of the library, where the simplicity of all fixed points is one of the conclusions), then n = 1, or n = 2 and k = 1, or n = 2, k = 2 and h is odd.
  Reader verdict: FAITHFUL
-/

/-! # The range of the strong parking statement

-/

noncomputable section

open MvPolynomial Matrix

namespace PARKRANGE

open NRK2

variable {n : ℕ}

section field

variable {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- the elements `S` and `τ a - S * t a` of `Ω[S]` are algebraically independent when the `τ a` are -/
theorem indep_line {ι : Type} (τ : ι → Ω) (hτ : AlgebraicIndependent ℂ τ) (t : ι → Ω) :
    AlgebraicIndependent ℂ (fun a : Option ι => (a.elim Polynomial.X fun a => Polynomial.C (τ a) - Polynomial.X * Polynomial.C (t a) : Polynomial Ω)) := by
  classical
  set v : Option ι → Polynomial Ω := fun a => a.elim Polynomial.X fun a => Polynomial.C (τ a) - Polynomial.X * Polynomial.C (t a) with hv
  let ψ : MvPolynomial ι ℂ →ₐ[ℂ] Polynomial Ω := aeval fun a => v (some a)
  let φ : Polynomial (MvPolynomial ι ℂ) →+* Polynomial Ω := Polynomial.eval₂RingHom (ψ : MvPolynomial ι ℂ →+* Polynomial Ω) Polynomial.X
  have h0 : ∀ q : MvPolynomial ι ℂ, (ψ q).eval 0 = aeval τ q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C r => simp [ψ, Polynomial.algebraMap_apply]
    | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
    | mul_X p a hp =>
      rw [map_mul, Polynomial.eval_mul, hp, map_mul, aeval_X]
      congr 1
      simp [v]
  have key : ∀ (N : ℕ) (q : Polynomial (MvPolynomial ι ℂ)), q.natDegree < N → φ q = 0 → q = 0 := by
    intro N
    induction N with
    | zero => intro q hq; omega
    | succ N ih =>
      intro q hq h1
      have h2 : φ q = φ q.divX * Polynomial.X + ψ (q.coeff 0) := by
        conv_lhs => rw [← Polynomial.divX_mul_X_add q]
        rw [map_add, map_mul]
        congr 1
        · congr 1; simp [φ]
        · simp [φ]
      have h3 : q.coeff 0 = 0 := by
        have h4 := congrArg (Polynomial.eval 0) h2
        rw [h1, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, mul_zero, zero_add, h0, Polynomial.eval_zero] at h4
        exact (injective_iff_map_eq_zero (aeval τ : MvPolynomial ι ℂ →ₐ[ℂ] Ω)).mp hτ _ h4.symm
      rw [h3, map_zero, add_zero, h1] at h2
      have h5 : φ q.divX = 0 := (mul_eq_zero.mp h2.symm).resolve_right Polynomial.X_ne_zero
      have h6 : q.divX = 0 := by
        by_cases h7 : q.natDegree = 0
        · rw [Polynomial.eq_C_of_natDegree_eq_zero h7]; exact Polynomial.divX_C _
        · exact ih q.divX (by rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]; omega) h5
      rw [← Polynomial.divX_mul_X_add q, h6, h3]; simp
  rw [AlgebraicIndependent, injective_iff_map_eq_zero]
  intro P hP
  have h1 : φ (optionEquivLeft ℂ ι P) = aeval v P := by
    have h2 : ((φ : Polynomial (MvPolynomial ι ℂ) →+* Polynomial Ω).comp (optionEquivLeft ℂ ι : MvPolynomial (Option ι) ℂ →+* Polynomial (MvPolynomial ι ℂ))) =
        (aeval v : MvPolynomial (Option ι) ℂ →ₐ[ℂ] Polynomial Ω).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) fun a => ?_
      · simp [φ, ψ, optionEquivLeft_C]
      · cases a with
        | none => simp [φ, v, optionEquivLeft_X_none]
        | some a => simp [φ, ψ, v, optionEquivLeft_X_some]
    exact congrArg (fun f => f P) h2
  have h3 := key _ _ (Nat.lt_succ_self _) (h1.trans hP)
  exact (map_eq_zero_iff _ (optionEquivLeft ℂ ι).injective).mp h3

/-- when the value at a generic zero of a further form map is a combination of the values of the family, no combination of the
further map and the family has only the zero 0 -/
theorem no_line {ι : Type} [Fintype ι] (τ : ι → Ω) (hτ : AlgebraicIndependent ℂ τ)
    (Θ : ι → Fin n → MvPolynomial (Fin n) ℂ) (S : Fin n → MvPolynomial (Fin n) ℂ) (m : ℕ) (hΘ : ∀ a j, (Θ a j).IsHomogeneous m)
    (hS : ∀ j, (S j).IsHomogeneous m) (y : Fin n → Ω) (hy0 : y ≠ 0) (hy : ∀ j, ∑ a, τ a * aeval y (Θ a j) = 0)
    (t : ι → Ω) (ht : ∀ j, aeval y (S j) = ∑ a, t a * aeval y (Θ a j)) (c : ℂ) (t0 : ι → ℂ)
    (h0 : ∀ x : Fin n → ℂ, (∀ j, c * eval x (S j) + ∑ a, t0 a * eval x (Θ a j) = 0) → x = 0) : False := by
  classical
  let F := FractionRing (Polynomial Ω)
  have hinj : Function.Injective (algebraMap (Polynomial Ω) F) := IsFractionRing.injective _ _
  let v : Option ι → Polynomial Ω := fun a => a.elim Polynomial.X fun a => Polynomial.C (τ a) - Polynomial.X * Polynomial.C (t a)
  have hv : AlgebraicIndependent ℂ (fun a => algebraMap (Polynomial Ω) F (v a)) := by
    have := (indep_line τ hτ t).map' (f := IsScalarTower.toAlgHom ℂ (Polynomial Ω) F) hinj
    exact this
  let κ : Ω →ₐ[ℂ] F := (IsScalarTower.toAlgHom ℂ (Polynomial Ω) F).comp (IsScalarTower.toAlgHom ℂ Ω (Polynomial Ω))
  have hκ : ∀ a, κ a = algebraMap (Polynomial Ω) F (Polynomial.C a) := fun a => rfl
  have hev : ∀ f : MvPolynomial (Fin n) ℂ, aeval (fun j => κ (y j)) f = κ (aeval y f) := fun f => by
    rw [← AlgHom.comp_apply, comp_aeval]
  have h1 := generic_ne (Ω := F) (fun a => algebraMap (Polynomial Ω) F (v a)) hv (fun a => a.elim S Θ) m
    (by rintro (_ | a) j; exacts [hS j, hΘ a j]) 0 0 (isHomogeneous_zero _ _ _) (fun a => a.elim c t0)
    (fun x hx _ => h0 x fun j => by have := hx j; rwa [Fintype.sum_option] at this)
    (fun j => κ (y j)) (fun j => by
      rw [Fintype.sum_option]
      change algebraMap (Polynomial Ω) F Polynomial.X * aeval _ (S j) +
        ∑ a, algebraMap (Polynomial Ω) F (Polynomial.C (τ a) - Polynomial.X * Polynomial.C (t a)) * aeval _ (Θ a j) = 0
      simp only [hev, ht, map_sum, map_mul, map_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      have h2 := congrArg κ (hy j)
      rw [map_sum, map_zero] at h2
      simp only [map_mul] at h2
      simp only [← hκ]
      rw [h2]
      rw [zero_sub, ← sub_eq_add_neg, sub_eq_zero]
      exact Finset.sum_congr rfl fun a _ => by ring) (by rw [map_zero])
  apply hy0
  funext j
  have h2 : κ (y j) = 0 := congrFun h1 j
  exact (map_eq_zero κ).mp h2

end field

section dat

open NCL

variable {W : Type} [Group W] [Fintype W] (D : Dat (Fin n) W)

theorem pv (i : Fin n) (hi : i ≠ D.last) : eval D.v (D.p i) = 0 := by
  have h1 := congrFun D.P_v i
  change eval D.v (D.p i) = _ at h1
  rw [h1]; simp [Dat.e, Pi.single_eq_of_ne hi]

theorem pvl : eval D.v (D.p D.last) ≠ 0 := D.det_eta_ne.2

theorem v_ne : D.v ≠ 0 := fun h => pvl D (by
  have h1 := Dat.hom_eval (D.hom D.last) 0 D.v
  rw [zero_smul, zero_pow (by have := D.d_ge D.last; omega), zero_mul] at h1
  rw [h]; exact h1)

theorem one_ne_last (hn : 2 ≤ n) : D.one ≠ D.last := by
  intro h
  have h1 : D.h = 2 := by rw [← D.d_last, ← h, D.d_one]
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j, hj⟩ := exists_ne D.last
  have h2 := D.d_lt j hj
  have h3 := D.d_ge j
  omega

theorem two_lt (hn : 2 ≤ n) : 2 < D.h := by
  have := D.d_lt D.one (one_ne_last D hn); rwa [D.d_one] at this

/-- only one basic invariant has degree 2 -/
theorem two_uniq {i : Fin n} (hi : D.d i = 2) : i = D.one := by
  by_contra hne
  set ζ := Complex.exp (2 * Real.pi * Complex.I / D.h) with hζ
  have h1 : Dat.grad (D.p i) (ζ • D.v) = ζ • Dat.grad (D.p i) D.v := by
    funext s
    have := Dat.hom_eval ((D.hom i).pderiv (i := s)) ζ D.v
    rw [hi, show 2 - 1 = 1 from rfl, pow_one] at this
    exact this
  have h2 := D.grad_inv (D.p i) D.c (fun z => D.inv D.c z i) D.v
  have h3 : D.act D.c D.v = ζ • D.v := D.cv
  rw [h3, h1] at h2
  obtain ⟨a, ha⟩ := D.c_mult (Dat.grad (D.p i) D.v) h2.symm
  refine D.det_J_ne_zero D.v D.v_reg (Matrix.exists_vecMul_eq_zero_iff.mp ⟨Pi.single i 1 - a • Pi.single D.one 1, ?_, ?_⟩)
  · intro h4
    have := congrFun h4 i
    simp [Pi.single_eq_of_ne hne] at this
  · rw [sub_vecMul, smul_vecMul, single_one_vecMul, single_one_vecMul]
    have h5 : (D.J D.v).row i = a • D.v := ha
    have h6 : (D.J D.v).row D.one = D.v := D.grad_one D.v
    rw [h5, h6, sub_self]

/-- duality of the degrees -/
theorem dual (i : Fin n) : ∃ j, D.d i + D.d j = D.h + 2 := by
  by_contra hno
  refine D.det_eta_ne.1 (Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_)
  have h1 := congrFun (congrFun (D.eta_sc 2 0) i) j
  have h0 : D.sc 2 0 = 0 := by funext k; simp [Dat.sc]
  rw [h0, mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul] at h1
  have h2 : ((2 : ℂ) ^ (D.h + 2) - 2 ^ (D.d i + D.d j)) * D.eta 0 i j = 0 := by rw [pow_add 2 (D.d i)]; linear_combination h1
  refine (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr fun h3 => hno ⟨j, ?_⟩)
  exact (Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h3)).symm

/-- the vector dual to the gradient of the quadratic invariant at the regular vector -/
theorem exists_u : ∃ u : Fin n → ℂ, ∀ i, Dat.grad (D.p i) D.v ⬝ᵥ u = if i = D.one then 1 else 0 := by
  have h1 : IsUnit (D.J D.v).det := isUnit_iff_ne_zero.mpr (D.det_J_ne_zero D.v D.v_reg)
  refine ⟨(D.J D.v)⁻¹ *ᵥ Pi.single D.one 1, fun i => ?_⟩
  have h2 : D.J D.v *ᵥ ((D.J D.v)⁻¹ *ᵥ Pi.single D.one 1) = Pi.single D.one 1 := by
    rw [mulVec_mulVec, mul_nonsing_inv _ h1, one_mulVec]
  have h3 := congrFun h2 i
  rw [Pi.single_apply] at h3
  exact h3

variable {D}

variable {u : Fin n → ℂ} (hu : ∀ i, Dat.grad (D.p i) D.v ⬝ᵥ u = if i = D.one then 1 else 0)

include hu

theorem u_ne : u ≠ 0 := fun h => by have := hu D.one; rw [h, dotProduct_zero, ite_eq_left rfl] at this; exact zero_ne_one this

theorem de_p (i : Fin n) : de D.v u (D.p i) = if i = D.one then 1 else 0 := hu i

theorem c_u : Complex.exp (2 * Real.pi * Complex.I / D.h) • D.act D.c u = u := by
  set ζ := Complex.exp (2 * Real.pi * Complex.I / D.h) with hζ
  have h1 : D.J D.v *ᵥ (ζ • D.act D.c u) = D.J D.v *ᵥ u := by
    funext i
    change Dat.grad (D.p i) D.v ⬝ᵥ (ζ • D.act D.c u) = Dat.grad (D.p i) D.v ⬝ᵥ u
    have h2 := D.grad_inv (D.p i) D.c (fun z => D.inv D.c z i) D.v
    have h3 : D.act D.c D.v = ζ • D.v := D.cv
    have h4 : Dat.grad (D.p i) (ζ • D.v) = ζ ^ (D.d i - 1) • Dat.grad (D.p i) D.v := by
      funext s; exact Dat.hom_eval ((D.hom i).pderiv (i := s)) ζ D.v
    rw [h3, h4] at h2
    have h5 : ζ ^ (D.d i - 1) * (Dat.grad (D.p i) D.v ⬝ᵥ D.act D.c u) = Dat.grad (D.p i) D.v ⬝ᵥ u := by
      rw [← smul_eq_mul, ← smul_dotProduct, h2, D.dot_act]
    rw [dotProduct_smul, smul_eq_mul]
    by_cases hi : i = D.one
    · subst hi; rwa [D.d_one, show 2 - 1 = 1 from rfl, pow_one] at h5
    · rw [hu i, ite_eq_right hi] at h5 ⊢
      rw [(mul_eq_zero.mp h5).resolve_left (pow_ne_zero _ (Complex.exp_ne_zero _)), mul_zero]
  have h2 : IsUnit (D.J D.v).det := isUnit_iff_ne_zero.mpr (D.det_J_ne_zero D.v D.v_reg)
  exact Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr h2) h1

/-- the derivative in the direction `u` at the regular vector of an invariant of degree `m` is 0 when `h` does not divide `m - 2` -/
theorem de_zero {m : ℕ} (hm : 2 ≤ m) {f : MvPolynomial (Fin n) ℂ} (hf : f ∈ Inv D.p m) (hd : ¬ D.h ∣ m - 2) : de D.v u f = 0 := by
  set ζ := Complex.exp (2 * Real.pi * Complex.I / D.h) with hζ
  have h2 := D.grad_inv f D.c (inv_of_range hf.2 D.c) D.v
  have h3 : D.act D.c D.v = ζ • D.v := D.cv
  have h4 : Dat.grad f (ζ • D.v) = ζ ^ (m - 1) • Dat.grad f D.v := by
    funext s; exact Dat.hom_eval (hf.1.pderiv (i := s)) ζ D.v
  rw [h3, h4] at h2
  have h5 : ζ ^ (m - 1) * (Dat.grad f D.v ⬝ᵥ D.act D.c u) = Dat.grad f D.v ⬝ᵥ u := by
    rw [← smul_eq_mul, ← smul_dotProduct, h2, D.dot_act]
  have h6 : ζ * (Dat.grad f D.v ⬝ᵥ D.act D.c u) = Dat.grad f D.v ⬝ᵥ u := by
    rw [← smul_eq_mul, ← dotProduct_smul, c_u hu]
  have h7 : (ζ ^ (m - 2) - 1) * (Dat.grad f D.v ⬝ᵥ u) = 0 := by
    have : ζ ^ (m - 1) = ζ ^ (m - 2) * ζ := by rw [← pow_succ]; congr 1; omega
    rw [this] at h5
    linear_combination h5 - ζ ^ (m - 2) * h6
  have h8 := Complex.isPrimitiveRoot_exp D.h (by have := D.h_ge; omega)
  exact (mul_eq_zero.mp h7).resolve_left (sub_ne_zero.mpr fun h9 => hd (h8.dvd_of_pow_eq_one _ h9))

end dat

end PARKRANGE

end

noncomputable section

open MvPolynomial Matrix NCL

namespace PARKRANGE

open NRK2

variable {n : ℕ}

section dat

variable {W : Type} [Group W] [Fintype W] (D : Dat (Fin n) W) (M : ℕ)

/-- the coefficients of the system of degree `M h + 1` -/
def gM (i : Fin n) : MvPolynomial (Fin n) ℂ := ((D.cp D.Up) ^ M) i D.one

theorem TH_gM (j : Fin n) : TH D.p (gM D M) j = D.Tp M j := by
  rw [Dat.Tp, Matrix.mul_apply, TH]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem gM_zero (y : Fin n → ℂ) (hy : ∀ j, eval y (TH D.p (gM D M) j) = 0) : y = 0 :=
  D.Th_zero M y (funext fun j => by rw [Dat.Th, ← TH_gM]; exact hy j)

/-- the degree of the coefficient `i` -/
def eM (i : Fin n) : ℕ := M * D.h + 2 - D.d i

theorem gM_mem (i : Fin n) : gM D M i ∈ Inv D.p (eM D M i) := by
  constructor
  · refine hom_of_eval fun x => ?_
    have h1 : ∀ x, eval x (gM D M i) = (D.U (D.P x) ^ M) i D.one := by
      intro x
      have h2 := congrFun (congrFun (ev_pow x (D.cp D.Up) M) i) D.one
      rw [D.ev_cp, D.ev_Up] at h2
      exact h2
    set t : ℂ := 2 with ht
    have ht0 : t ≠ 0 := two_ne_zero
    set Δ : Matrix (Fin n) (Fin n) ℂ := diagonal (fun k => t ^ D.d k) with hΔ
    have h3 : ∀ k : ℕ, Δ * D.U (D.sc t (D.P x)) ^ k = t ^ (k * D.h) • (D.U (D.P x) ^ k * Δ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, D.U_sc _ ht0, mul_smul_comm, smul_smul, ← mul_assoc, ← pow_succ, ← pow_add, add_mul, one_mul]
    rw [h1, h1, D.P_smul]
    have h4 := congrFun (congrFun (h3 M) i) D.one
    rw [hΔ, diagonal_mul, Matrix.smul_apply, mul_diagonal, D.d_one, smul_eq_mul] at h4
    have h5 : t ^ (M * D.h + 2) = t ^ D.d i * t ^ eM D M i ∨ M = 0 := by
      by_cases hM : M = 0
      · exact Or.inr hM
      · left
        rw [← pow_add, eM]; congr 1
        have := d_le D i
        have := Nat.le_mul_of_pos_left D.h (Nat.pos_of_ne_zero hM)
        omega
    have h6 : t ^ D.d i ≠ 0 := pow_ne_zero _ ht0
    refine mul_left_cancel₀ h6 ?_
    rcases h5 with h5 | h5
    · rw [h4]; rw [pow_add] at h5; linear_combination (D.U (D.P x) ^ M) i D.one * h5
    · subst h5
      simp only [pow_zero, Matrix.one_apply, eM, zero_mul, zero_add]
      by_cases hi : i = D.one
      · subst hi; rw [D.d_one]; simp
      · simp [hi]
  · have h1 : ∀ k : ℕ, ∀ a b, ((D.cp D.Up) ^ k) a b ∈ (aeval D.p : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).range := by
      intro k
      induction k with
      | zero =>
        intro a b
        rw [pow_zero, Matrix.one_apply]
        split_ifs
        · exact one_mem _
        · exact zero_mem _
      | succ k ih =>
        intro a b
        rw [pow_succ, Matrix.mul_apply]
        exact sum_mem fun j _ => mul_mem (ih a j) ⟨_, rfl⟩
    exact h1 M i D.one

variable {M}

theorem eM_ge (hM : 1 ≤ M) (i : Fin n) : eM D M i + D.d i = M * D.h + 2 := by
  have := d_le D i
  have := Nat.le_mul_of_pos_left D.h hM
  rw [eM]; omega

theorem TH_homM (hM : 1 ≤ M) {g : Fin n → MvPolynomial (Fin n) ℂ} (hg : ∀ i, g i ∈ Inv D.p (eM D M i)) (j : Fin n) :
    (TH D.p g j).IsHomogeneous (M * D.h + 1) := IsHomogeneous.sum _ _ _ fun i _ => by
  have h1 := IsHomogeneous.mul (hg i).1 ((D.hom i).pderiv (i := j))
  have h2 := D.d_ge i
  have h3 := eM_ge D hM i
  rwa [show eM D M i + (D.d i - 1) = M * D.h + 1 by omega] at h1

variable (M) in
/-- the coefficient vectors that the linear form `g ↦ ∂_u (g last) (v)` kills -/
def HS (u : Fin n → ℂ) : Submodule ℂ (Fin n → MvPolynomial (Fin n) ℂ) where
  carrier := {g | (∀ i, g i ∈ Inv D.p (eM D M i)) ∧ de D.v u (g D.last) = 0}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨fun i => (Inv D.p _).add_mem (ha i) (hb i), by rw [Pi.add_apply, de_add, ha', hb', add_zero]⟩
  zero_mem' := ⟨fun i => (Inv D.p _).zero_mem, by simp [de]⟩
  smul_mem' := by
    rintro c a ⟨ha, ha'⟩
    refine ⟨fun i => (Inv D.p _).smul_mem c (ha i), ?_⟩
    rw [Pi.smul_apply, smul_eq_C_mul, de_mul, de_C, ha']; simp

variable (M) in
theorem exists_famM (u : Fin n → ℂ) : ∃ (N : ℕ) (G : Fin N → Fin n → MvPolynomial (Fin n) ℂ), (∀ a, G a ∈ HS D M u) ∧
    ∀ g ∈ HS D M u, ∃ t : Fin N → ℂ, ∑ a, t a • G a = g := by
  have h1 : (Submodule.pi Set.univ fun i : Fin n => homogeneousSubmodule (Fin n) ℂ (eM D M i)).FG :=
    Submodule.fg_pi fun i => homogeneousSubmodule_fg (Fin n) ℂ _
  have h2 : (HS D M u).FG := isNoetherian_submodule.mp (isNoetherian_of_fg_of_noetherian _ h1) _ fun g hg i _ => (hg.1 i).1
  obtain ⟨N, G, hG⟩ := Submodule.fg_iff_exists_fin_generating_family.mp h2
  refine ⟨N, G, fun a => hG ▸ Submodule.subset_span ⟨a, rfl⟩, fun g hg => ?_⟩
  rw [← hG] at hg
  exact (Submodule.mem_span_range_iff_exists_fun ℂ).mp hg

variable {D}

/-- a power of the quadratic invariant times a power of the top invariant -/
theorem mon_mem (a b : ℕ) : D.p D.one ^ a * D.p D.last ^ b ∈ Inv D.p (2 * a + D.h * b) := by
  have h1 := Inv.pow (gen' D.hom D.one) a
  have h2 := Inv.pow (gen' D.hom D.last) b
  rw [D.d_one] at h1; rw [D.d_last] at h2
  exact Inv.mul h1 h2

theorem de_mon {u : Fin n → ℂ} (hn : 2 ≤ n) (hu : ∀ i, Dat.grad (D.p i) D.v ⬝ᵥ u = if i = D.one then 1 else 0) (a b : ℕ) :
    de D.v u (D.p D.one ^ (a + 1) * D.p D.last ^ b) = if a = 0 then eval D.v (D.p D.last) ^ b else 0 := by
  have h0 := pv D D.one (one_ne_last D hn)
  have h1 : de D.v u (D.p D.one ^ (a + 1)) = if a = 0 then 1 else 0 := by
    rw [pow_succ, de_mul, h0, mul_zero, zero_add, de_p hu, ite_eq_left rfl, mul_one, map_pow, h0]
    by_cases ha : a = 0
    · simp [ha]
    · simp [ha]
  rw [de_mul, h1, map_pow, map_pow, h0, zero_pow (Nat.succ_ne_zero a), zero_mul, add_zero]
  split_ifs <;> simp

theorem aeval_smul_sum {ι : Type} [Fintype ι] {Ω : Type} [Field Ω] [Algebra ℂ Ω] (G : ι → Fin n → MvPolynomial (Fin n) ℂ) (t : ι → ℂ) (y : Fin n → Ω) (j : Fin n) :
    aeval y (TH D.p (∑ a, t a • G a) j) = ∑ a, algebraMap ℂ Ω (t a) * aeval y (TH D.p (G a) j) := by
  rw [TH_sum, map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_smul, Algebra.smul_def]

/-- **the hyperplane contains a system** -/
theorem coreM (hn : 2 ≤ n) (hM : 2 ≤ M) {u : Fin n → ℂ} (hu : ∀ i, Dat.grad (D.p i) D.v ⬝ᵥ u = if i = D.one then 1 else 0)
    (hex : ¬ (n = 2 ∧ M = 2 ∧ Odd D.h)) :
    ∃ g : Fin n → MvPolynomial (Fin n) ℂ, (∀ i, g i ∈ Inv D.p (eM D M i)) ∧
      (∀ y : Fin n → ℂ, (∀ j, eval y (TH D.p g j) = 0) → y = 0) ∧ de D.v u (g D.last) = 0 := by
  classical
  by_contra hcon
  have hcon' : ∀ g ∈ HS D M u, ∃ z : Fin n → ℂ, z ≠ 0 ∧ ∀ j, eval z (TH D.p g j) = 0 := by
    intro g hg
    by_contra h1
    exact hcon ⟨g, hg.1, fun y hy => by_contra fun h2 => h1 ⟨y, h2, hy⟩, hg.2⟩
  have hh := two_lt D hn
  have h1l := one_ne_last D hn
  have hM1 : 1 ≤ M := by omega
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 2 := ⟨M - 2, by omega⟩
  obtain ⟨N, G, hG, hG'⟩ := exists_famM D (M' + 2) u
  have hhom : ∀ a j, (TH D.p (G a) j).IsHomogeneous ((M' + 2) * D.h + 1) := fun a j => TH_homM D hM1 (hG a).1 j
  obtain ⟨y0, hy0, hy1⟩ := generic_zero (fun a => TH D.p (G a)) (fun t => by
    obtain ⟨z, hz, hz'⟩ := hcon' (∑ a, t a • G a) (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hG a))
    refine ⟨z, hz, fun j => ?_⟩
    have := hz' j
    rw [TH_sum, map_sum] at this
    simpa [smul_eval] using this)
  have hdl : eM D (M' + 2) D.last = (M' + 1) * D.h + 2 := by
    rw [eM, D.d_last]
    have : (M' + 2) * D.h = (M' + 1) * D.h + D.h := by ring
    omega
  -- the element outside the hyperplane
  set s : MvPolynomial (Fin n) ℂ := D.p D.one ^ (0 + 1) * D.p D.last ^ (M' + 1) with hs
  have hsm : s ∈ Inv D.p (eM D (M' + 2) D.last) := by
    have := mon_mem (D := D) (0 + 1) (M' + 1)
    rwa [show 2 * (0 + 1) + D.h * (M' + 1) = eM D (M' + 2) D.last by rw [hdl]; ring] at this
  have hsl : de D.v u s = eval D.v (D.p D.last) ^ (M' + 1) := by rw [hs, de_mon hn hu]; simp
  have hsl0 : de D.v u s ≠ 0 := by rw [hsl]; exact pow_ne_zero _ (pvl D)
  set c := de D.v u (gM D (M' + 2) D.last) / de D.v u s with hc
  have hgb : gM D (M' + 2) - Pi.single D.last (c • s) ∈ HS D (M' + 2) u := by
    constructor
    · intro i
      exact (Inv D.p _).sub_mem (gM_mem D _ i) (single_mem (m := eM D (M' + 2)) D.last ((Inv D.p _).smul_mem _ hsm) i)
    · have h1 : (gM D (M' + 2) - Pi.single D.last (c • s) : Fin n → MvPolynomial (Fin n) ℂ) D.last = gM D (M' + 2) D.last + C (-c) * s := by
        rw [Pi.sub_apply, Pi.single_eq_same, smul_eq_C_mul, C_neg]; ring
      rw [h1, de_add, de_mul, de_C, eval_C, zero_mul, zero_add, hc, neg_mul, div_mul_cancel₀ _ hsl0, add_neg_cancel]
  obtain ⟨t0, ht0⟩ := hG' _ hgb
  have hval : ∀ (z : Fin n → ℂ) j, ∑ a, t0 a * eval z (TH D.p (G a) j) = eval z (TH D.p (gM D (M' + 2)) j) - c * eval z s * eval z (pderiv j (D.p D.last)) := by
    intro z j
    have h3 : eval z (TH D.p (gM D (M' + 2) - Pi.single D.last (c • s)) j) = ∑ a, t0 a * eval z (TH D.p (G a) j) := by
      rw [← ht0, TH_sum, map_sum]; simp [smul_eval]
    rw [← h3, TH_sub, map_sub, TH_single, map_mul, smul_eval]
  have hne : ∀ (f : MvPolynomial (Fin n) ℂ) (k : ℕ), f.IsHomogeneous k → (∀ z : Fin n → ℂ, eval z f = 0 → eval z s = 0) → aeval y0 f ≠ 0 := by
    intro f k hf hfs h1
    refine hy0 (generic_ne _ (tau_indep (Fin N)) (fun a => TH D.p (G a)) _ hhom f k hf t0 (fun z hz hz1 => ?_) y0 hy1 h1)
    refine gM_zero D (M' + 2) z fun j => ?_
    have h3 := hz j
    rw [hval, hfs z hz1, mul_zero, zero_mul, sub_zero] at h3
    exact h3
  have hy1' : aeval y0 (D.p D.one) ≠ 0 := hne _ _ (D.hom D.one) fun z hz => by rw [hs, map_mul, map_pow, hz]; simp
  have hyl : aeval y0 (D.p D.last) ≠ 0 := hne _ _ (D.hom D.last) fun z hz => by rw [hs, map_mul, map_pow (eval z) (D.p D.last), hz]; simp
  -- an element of the hyperplane in the row of the top invariant that is not 0 at the generic zero gives a contradiction
  have hrow : ∀ r ∈ Inv D.p (eM D (M' + 2) D.last), de D.v u r = 0 → aeval y0 r = 0 := by
    intro r hr hr0
    by_contra hry
    obtain ⟨t, ht⟩ := hG' (Pi.single D.last r) ⟨single_mem (m := eM D (M' + 2)) D.last hr, by rw [Pi.single_eq_same]; exact hr0⟩
    refine no_line _ (tau_indep (Fin N)) (fun a => TH D.p (G a)) (fun j => TH D.p (Pi.single D.last s) j) _ hhom
      (TH_homM D hM1 (single_mem (m := eM D (M' + 2)) D.last hsm)) y0 hy0 hy1
      (fun a => (aeval y0 s / aeval y0 r) * algebraMap ℂ (Om (Fin N)) (t a)) (fun j => ?_) c t0 (fun z hz => ?_)
    · have h3 := aeval_smul_sum (D := D) G t y0 j
      rw [ht, TH_single, map_mul] at h3
      rw [TH_single, map_mul]
      simp only [mul_assoc, ← Finset.mul_sum]
      rw [← h3, ← mul_assoc, div_mul_cancel₀ _ hry]
    · refine gM_zero D (M' + 2) z fun j => ?_
      have h3 := hz j
      rw [hval, TH_single, map_mul] at h3
      linear_combination h3
  -- the case split
  by_cases hcase : Even D.h ∨ 1 ≤ M'
  · obtain ⟨a, b, hab⟩ : ∃ a b, 2 * (a + 1 + 1) + D.h * b = (M' + 1) * D.h + 2 := by
      rcases Nat.even_or_odd D.h with ⟨r, hr⟩ | hodd
      · refine ⟨r - 1, M', ?_⟩
        have : (M' + 1) * D.h = D.h * M' + D.h := by ring
        omega
      · obtain ⟨M'', rfl⟩ : ∃ M'', M' = M'' + 1 := ⟨M' - 1, by rcases hcase with h | h; exacts [absurd h (Nat.not_even_iff_odd.mpr hodd), by omega]⟩
        refine ⟨D.h - 1, M'', ?_⟩
        have : (M'' + 1 + 1) * D.h = D.h * M'' + 2 * D.h := by ring
        omega
    have h1 := mon_mem (D := D) (a + 1 + 1) b
    rw [hab, ← hdl] at h1
    have h2 := hrow _ h1 (by rw [de_mon hn hu, ite_eq_right (Nat.succ_ne_zero a)])
    rw [map_mul, map_pow, map_pow] at h2
    exact mul_ne_zero (pow_ne_zero _ hy1') (pow_ne_zero _ hyl) h2
  · push Not at hcase
    obtain ⟨hodd, hM0⟩ := hcase
    obtain rfl : M' = 0 := by omega
    have hodd' : Odd D.h := Nat.not_even_iff_odd.mp hodd
    have hn3 : 3 ≤ n := by
      by_contra h; exact hex ⟨by omega, rfl, hodd'⟩
    -- normalise the generic zero
    obtain ⟨c1, hc1⟩ := IsAlgClosed.exists_pow_nat_eq (aeval y0 (D.p D.one))⁻¹ (n := 2) (by norm_num)
    have hc10 : c1 ≠ 0 := by rintro rfl; rw [zero_pow two_ne_zero] at hc1; exact inv_ne_zero hy1' hc1.symm
    set y : Fin n → Om (Fin N) := fun j => c1 * y0 j with hydef
    have hyone : aeval y (D.p D.one) = 1 := by rw [hydef, hom_aeval (D.hom D.one), D.d_one, hc1, inv_mul_cancel₀ hy1']
    have hylast : aeval y (D.p D.last) ≠ 0 := by rw [hydef, hom_aeval (D.hom D.last)]; exact mul_ne_zero (pow_ne_zero _ hc10) hyl
    have hyz : ∀ j, ∑ a, algebraMap (MvPolynomial (Fin N) ℂ) (Om (Fin N)) (X a) * aeval y (TH D.p (G a) j) = 0 := by
      intro j
      have : ∀ a, aeval y (TH D.p (G a) j) = c1 ^ ((0 + 2) * D.h + 1) * aeval y0 (TH D.p (G a) j) := fun a => hom_aeval (hhom a j) _ _
      simp only [this]
      rw [← mul_zero (c1 ^ ((0 + 2) * D.h + 1)), ← hy1 j, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    choose δ hδ using (exists_der (ι := Fin N))
    let J : Matrix (Fin n) (Fin n) (Om (Fin N)) := of fun i k => aeval y (pderiv k (D.p i))
    let E : Matrix (Fin n) (Fin N) (Om (Fin N)) := of fun j a => aeval y (TH D.p (G a) j)
    let P : Matrix (Fin n) (Fin N) (Om (Fin N)) := of fun i a => δ a (aeval y (D.p i))
    let DD : (Fin N → Om (Fin N)) → Derivation ℂ (Om (Fin N)) (Om (Fin N)) := fun t => ∑ a, t a • δ a
    have hDD : ∀ t z, DD t z = ∑ a, t a * δ a z := by
      intro t z
      simp only [DD]
      rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
      rfl
    have hP : ∀ t i, (P *ᵥ t) i = DD t (aeval y (D.p i)) := by
      intro t i; rw [hDD]; simp only [mulVec, dotProduct, P, of_apply]; exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    have hτ : ∀ t b, DD t (algebraMap (MvPolynomial (Fin N) ℂ) (Om (Fin N)) (X b)) = t b := by
      intro t b
      rw [hDD, Finset.sum_eq_single b]
      · rw [hδ, pderiv_X_self, map_one, mul_one]
      · intro a _ ha; rw [hδ, pderiv_X_of_ne ha.symm, map_zero, mul_zero]
      · simp
    have hone : J D.one = y := by funext k; simp [J, NRK2.pderiv_one]
    have hyy : y ⬝ᵥ y = 2 := by
      have h1 := euler_aeval (D.hom D.one) y
      rw [D.d_one, hyone, mul_one] at h1
      rw [← Nat.cast_two, ← h1]
      exact Finset.sum_congr rfl fun k _ => by rw [NRK2.pderiv_one, aeval_X]
    have hS : ∀ g ∈ HS D (0 + 2) u, ∃ t : Fin N → Om (Fin N), ∀ j, aeval y (TH D.p g j) = (E *ᵥ t) j := by
      intro g hg
      obtain ⟨t, ht⟩ := hG' g hg
      refine ⟨fun a => algebraMap ℂ _ (t a), fun j => ?_⟩
      rw [← ht, aeval_smul_sum]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    have hfull : ∀ i, i ≠ D.last → ∃ w ∈ Inv D.p (eM D (0 + 2) i), aeval y w ≠ 0 := by
      intro i hi
      obtain ⟨a, b, hab⟩ : ∃ a b, 2 * a + D.h * b = eM D (0 + 2) i := by
        have h2 := d_le D i
        have h3 := eM_ge D hM1 i
        have h4 : (0 + 2) * D.h = 2 * D.h := by ring
        rcases Nat.even_or_odd (D.d i) with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact ⟨D.h + 1 - r, 0, by omega⟩
        · obtain ⟨q, hq⟩ := hodd'
          exact ⟨q + 1 - r, 1, by omega⟩
      refine ⟨_, hab ▸ mon_mem a b, ?_⟩
      rw [map_mul, map_pow, map_pow, hyone, one_pow, one_mul]
      exact pow_ne_zero _ hylast
    have h2s : ∀ i, i ≠ D.last → ∃ t, J i = E *ᵥ t := by
      intro i hi
      obtain ⟨w, hw, hw0⟩ := hfull i hi
      obtain ⟨t, ht⟩ := hS (Pi.single i w) ⟨single_mem (m := eM D (0 + 2)) i hw, by rw [Pi.single_eq_of_ne (Ne.symm hi)]; simp [de]⟩
      refine ⟨(aeval y w)⁻¹ • t, funext fun j => ?_⟩
      rw [mulVec_smul, Pi.smul_apply, ← ht, TH_single, map_mul, smul_eq_mul, inv_mul_cancel_left₀ hw0]; rfl
    obtain ⟨hr1, hr2⟩ := rank_lemma J y D.one D.last hone (by rw [hyy]; exact two_ne_zero) E P
      (fun t ht => by
        have hz : ∀ j, DD t (y j) = 0 := der_zero D.p D.d (fun i => by have := D.d_ge i; omega) D.hom (fun z hz => D.P_eq_zero (funext hz)) (DD t) y
          (fun i => by rw [← hP]; exact congrFun ht i)
        have hz' : ∀ f, DD t (aeval y f) = 0 := fun f => by rw [der_aeval]; simp [hz]
        funext j
        have h5 := congrArg (DD t) (hyz j)
        rw [map_sum, map_zero] at h5
        rw [Pi.zero_apply, ← h5]
        simp only [mulVec, dotProduct]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Derivation.leibniz, hz', hτ, smul_zero, zero_add, smul_eq_mul]; rfl)
      (fun i => by
        by_cases hi : i = D.last
        · subst hi; exact ⟨1, 0, by rw [one_smul, sub_self, mulVec_zero]⟩
        · obtain ⟨t, ht⟩ := h2s i hi; exact ⟨0, t, by rw [zero_smul, sub_zero, ht]⟩)
      (fun t => by
        refine ⟨fun k => DD t (y k), ?_, ?_⟩
        · have h5 := der_aeval (DD t) y (D.p D.one)
          rw [hyone, Derivation.map_one_eq_zero] at h5
          rw [h5]
          simp only [dotProduct]
          exact Finset.sum_congr rfl fun k _ => by rw [NRK2.pderiv_one, aeval_X]
        · funext i; rw [hP, der_aeval]; rfl)
    obtain ⟨ξ, hξ1, hξ2⟩ := exists_dot E (J D.last) hr2 1
    have hξ : ∀ i, i ≠ D.last → J i ⬝ᵥ ξ = 0 := fun i hi => by obtain ⟨t, ht⟩ := h2s i hi; rw [ht]; exact hξ2 t
    obtain ⟨t1, ht1⟩ := hr1 ξ (by have := hξ _ h1l; rwa [hone] at this)
    have hD1 : ∀ i, DD t1 (aeval y (D.p i)) = J i ⬝ᵥ ξ := fun i => by rw [← hP, ht1]; rfl
    -- the generic zero is regular
    let detp : MvPolynomial (Fin n) ℂ := (Matrix.of fun i j => pderiv j (D.p i)).det
    have hdetJ : J.det = aeval y detp := by
      simp only [detp]; rw [AlgHom.map_det]; rfl
    have hJ : J.det ≠ 0 := by
      intro h0
      obtain ⟨z, hz, hz'⟩ := czero (fun a : Option (Fin n) => a.elim detp fun i => if i = D.last then 0 else D.p i)
        (fun a => a.elim (∑ i, (D.d i - 1)) D.d)
        (by
          rintro (_ | i)
          · refine Finset.sum_pos (fun i _ => ?_) ⟨D.last, Finset.mem_univ _⟩
            have := D.d_ge i; omega
          · have := D.d_ge i; change 0 < D.d i; omega)
        (by
          rintro (_ | i)
          · exact det_hom D.hom
          · change (if i = D.last then 0 else D.p i : MvPolynomial (Fin n) ℂ).IsHomogeneous (D.d i)
            split_ifs
            · exact isHomogeneous_zero _ _ _
            · exact D.hom i)
        (DD t1) y
        (by
          rintro (_ | i)
          · change DD t1 (aeval y detp) = 0
            rw [← hdetJ, h0, map_zero]
          · change DD t1 (aeval y (if i = D.last then 0 else D.p i)) = 0
            split_ifs with hi
            · rw [map_zero, map_zero]
            · rw [hD1, hξ i hi])
        (D.p D.last) (by rw [hD1, hξ1]; exact one_ne_zero)
      refine reg_dat D z hz (fun i hi => ?_) ?_
      · have hi' : i ≠ D.last := fun h => hi (by rw [h, D.d_last])
        have := hz' (some i)
        simpa [hi'] using this
      · have h5 : eval z detp = 0 := hz' none
        rw [← h5, RingHom.map_det]; rfl
    -- a basic invariant of middle degree is 0 at the generic zero
    obtain ⟨j, hj1, hj2⟩ : ∃ j, j ≠ D.one ∧ j ≠ D.last := by
      by_contra hno
      push Not at hno
      have h5 : (Finset.univ : Finset (Fin n)) ⊆ {D.one, D.last} := fun j _ => by
        by_cases h6 : j = D.one
        · simp [h6]
        · simp [hno j h6]
      have h6 := (Finset.card_le_card h5).trans Finset.card_le_two
      rw [Finset.card_univ, Fintype.card_fin] at h6
      omega
    obtain ⟨j', hj'⟩ := dual D j
    have hj3 : D.d j ≠ 2 := fun h => hj1 (two_uniq D h)
    have hj4 := D.d_ge j
    have hj5 := D.d_lt j hj2
    have hj6 : j' ≠ D.last := by rintro rfl; rw [D.d_last] at hj'; omega
    have hj7 : j' ≠ D.one := by rintro rfl; rw [D.d_one] at hj'; omega
    have h5 := hrow (D.p j * D.p j') (by
        have := Inv.mul (gen' D.hom j) (gen' D.hom j')
        rwa [show D.d j + D.d j' = eM D (0 + 2) D.last by rw [hdl]; omega] at this)
      (by rw [de_mul, pv D j hj2, pv D j' hj6]; ring)
    obtain ⟨j0, hj0, hj0'⟩ : ∃ j0, j0 ≠ D.one ∧ aeval y0 (D.p j0) = 0 := by
      rw [map_mul] at h5
      rcases mul_eq_zero.mp h5 with h6 | h6
      exacts [⟨j, hj1, h6⟩, ⟨j', hj7, h6⟩]
    have hyj0 : aeval y (D.p j0) = 0 := by rw [hydef, hom_aeval (D.hom j0), hj0', mul_zero]
    have h6 : J *ᵥ (J⁻¹ *ᵥ Pi.single j0 1) = Pi.single j0 1 := by
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hJ), one_mulVec]
    obtain ⟨t2, ht2⟩ := hr1 (J⁻¹ *ᵥ Pi.single j0 1) (by
      have h7 := congrFun h6 D.one
      rw [Pi.single_eq_of_ne (Ne.symm hj0)] at h7
      rw [← hone]; exact h7)
    have h7 := congrFun (ht2.trans h6) j0
    rw [hP, hyj0, map_zero, Pi.single_eq_same] at h7
    exact zero_ne_one h7

end dat

end PARKRANGE

end

noncomputable section

open MvPolynomial Matrix NCL

namespace PARKRANGE

open NRK2

variable {n : ℕ}

section dat

variable {W : Type} [Group W] [Fintype W] {D : Dat (Fin n) W} {M : ℕ}

/-- the map at the regular vector and its differential on `u` -/
theorem assembleM (hn : 2 ≤ n) (hM : 1 ≤ M) {u : Fin n → ℂ} (hu : ∀ i, Dat.grad (D.p i) D.v ⬝ᵥ u = if i = D.one then 1 else 0)
    {g : Fin n → MvPolynomial (Fin n) ℂ} (hg : ∀ i, g i ∈ Inv D.p (eM D M i)) (h0 : de D.v u (g D.last) = 0) :
    ∃ a : ℂ, (fun j => eval D.v (TH D.p g j)) = a • D.v ∧ (Matrix.of fun i j => eval D.v (pderiv j (TH D.p g i))) *ᵥ u = a • u := by
  have hh := two_lt D hn
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have hsplit : ∀ i, eM D (M' + 1) i = D.h * M' + (D.h + 2 - D.d i) := by
    intro i
    have h1 := eM_ge D hM i
    have h2 := d_le D i
    have : (M' + 1) * D.h = D.h * M' + D.h := by ring
    omega
  have hv : ∀ i, i ≠ D.one → eval D.v (g i) = 0 := by
    intro i hi
    refine vanish' D.hom (hg i) D.v D.h (by omega) (fun j hj => pv D j fun h => hj (by rw [h, D.d_last])) fun hd => ?_
    rw [hsplit, Nat.dvd_add_right (Dvd.intro _ rfl)] at hd
    have h1 := d_le D i
    have h2 := D.d_ge i
    have h3 : D.d i ≠ 2 := fun h => hi (two_uniq D h)
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hde : ∀ i, de D.v u (g i) = 0 := by
    intro i
    by_cases hi : i = D.last
    · rw [hi]; exact h0
    · have h1 := D.d_lt i hi
      have h2 := D.d_ge i
      refine de_zero hu (by rw [hsplit]; omega) (hg i) fun hd => ?_
      rw [hsplit, show D.h * M' + (D.h + 2 - D.d i) - 2 = D.h * M' + (D.h - D.d i) by omega, Nat.dvd_add_right (Dvd.intro _ rfl)] at hd
      have := Nat.le_of_dvd (by omega) hd
      omega
  have hone : ∀ k, pderiv k (D.p D.one) = X k := NRK2.pderiv_one
  refine ⟨eval D.v (g D.one), funext fun j => ?_, funext fun k => ?_⟩
  · rw [TH, map_sum, Finset.sum_eq_single D.one]
    · rw [map_mul, hone, eval_X]; rfl
    · intro i _ hi; rw [map_mul, hv i hi, zero_mul]
    · simp
  · change de D.v u (TH D.p g k) = _
    rw [TH, de_sum, Finset.sum_eq_single D.one]
    · rw [de_mul, hde, zero_mul, zero_add, hone, de_X]; rfl
    · intro i _ hi; rw [de_mul, hde, hv i hi, zero_mul, zero_mul, add_zero]
    · simp

end dat

open NCCount in
/-- the coefficients give a system of degree `(m + 1) h + 1` -/
theorem choice_ofM {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} {c : W} [Fintype W] (D : Dat (Fin n) W) (hc : D.c = c) (hρ : D.ρ = matH W) {m : ℕ}
    {g : Fin n → MvPolynomial (Fin n) ℂ} (hg : ∀ i, g i ∈ Inv D.p (eM D (m + 1) i))
    (hz : ∀ y : Fin n → ℂ, (∀ j, eval y (TH D.p g j) = 0) → y = 0) : PARKSTRONG.Choice W c m (TH D.p g) where
  hom i := by
    have := TH_homM D (Nat.succ_le_succ (Nat.zero_le m)) hg i
    rwa [← D.c_ord, hc] at this
  zero := hz
  fin := C86.finite_quot hz
  equiv w z i := by
    have h1 : C86.cM W w = D.R w := by rw [C86.cM_eq, Dat.R, hρ]; rfl
    rw [h1]
    exact TH_act D hg w z i

open NCCount in
/-- the datum of the group, with `h` the order of the Coxeter element -/
theorem get_dat {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} {c : W} [Fintype W] (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) :
    ∃ D : Dat (Fin n) W, D.c = c ∧ D.ρ = matH W ∧ D.h = orderOf c := by
  obtain ⟨D, hD1, hρ⟩ := exists_dat chevalleyThm coxeterThm W c (fun y g hg h => steinbergW hW hc y g hg h) hW hc
  exact ⟨D, hD1, hρ, by rw [← D.c_ord, hD1]⟩

open NCCount in
/-- **k ≥ 2**: outside `n = 2`, `k = 2`, `h` odd there is a system with an eigenvector `u` whose eigenvalue is that of a line -/
theorem eigenM {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} {c : W} {m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hex : ¬ (n = 2 ∧ m = 1 ∧ Odd (orderOf c)))
    (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) :
    ∃ θ : Fin n → MvPolynomial (Fin n) ℂ, PARKSTRONG.Choice W c m θ ∧
      ∃ (x u : Fin n → ℂ) (a : ℂ), x ≠ 0 ∧ u ≠ 0 ∧ (fun i => eval x (θ i)) = a • x ∧
        (Matrix.of fun i j => eval x (pderiv j (θ i))) *ᵥ u = a • u := by
  have := hW.fin
  have := Fintype.ofFinite W
  obtain ⟨D, hD1, hρ, hh⟩ := get_dat hW hc
  obtain ⟨u, hu⟩ := exists_u D
  obtain ⟨g, hg, hz, h0⟩ := coreM (M := m + 1) hn (by omega) hu (by rw [hh]; rintro ⟨h1, h2, h3⟩; exact hex ⟨h1, by omega, h3⟩)
  obtain ⟨a, ha1, ha2⟩ := assembleM hn (by omega) hu hg h0
  exact ⟨TH D.p g, choice_ofM D hD1 hρ hg hz, D.v, u, a, v_ne D, u_ne hu, ha1, ha2⟩

open NCCount in
theorem two_le_deg {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} (c : W) (m : ℕ) [Finite W] : 2 ≤ (m + 1) * orderOf c + 1 := by
  have := Nat.mul_le_mul (show 1 ≤ m + 1 by omega) (orderOf_pos c)
  omega

open NCCount in
/-- **k ≥ 2**: outside `n = 2`, `k = 2`, `h` odd there is a system that is not reduced (Proposition 12.5, and one half of
Proposition 12.2) -/
theorem fuss {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} {c : W} {m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hex : ¬ (n = 2 ∧ m = 1 ∧ Odd (orderOf c)))
    (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) :
    ∃ θ : Fin n → MvPolynomial (Fin n) ℂ, PARKSTRONG.Choice W c m θ ∧
      ¬ IsReduced (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal θ) ∧
      ∃ p ∈ C86.VT θ, (Matrix.of fun i j => eval p (pderiv j (θ i - X i))).det = 0 := by
  obtain ⟨θ, hθ, x, u, a, hx, hu, hfix, heig⟩ := eigenM hn hm hex hW hc
  have := hW.fin
  have hD := two_le_deg c m
  obtain ⟨s, -, hsx, hdet⟩ := NRK1.fixed_singular hD hθ.hom hθ.zero hx hu hfix heig
  exact ⟨θ, hθ, NRK1.not_reduced_of_singular (NRK1.fix_finite hD θ hθ.hom hθ.zero) hsx hdet, s • x, hsx, hdet⟩

end PARKRANGE

end

noncomputable section

open MvPolynomial Matrix NCL

namespace PARKRANGE

open NRK2

/-! ### two dimensions -/
/-- the determinant of two vectors -/
def wed (a b : Fin 2 → ℂ) : ℂ := a 0 * b 1 - a 1 * b 0

theorem dot2 (a b : Fin 2 → ℂ) : a ⬝ᵥ b = a 0 * b 0 + a 1 * b 1 := by rw [dotProduct, Fin.sum_univ_two]

theorem wed_zero {α a b : Fin 2 → ℂ} (h0 : α ⬝ᵥ α ≠ 0) (ha : α ⬝ᵥ a = 0) (hb : α ⬝ᵥ b = 0) : wed a b = 0 := by
  rw [dot2] at h0 ha hb
  have h1 : (α 0 * α 0 + α 1 * α 1) * wed a b = 0 := by
    rw [wed]; linear_combination (α 0 * b 1 - α 1 * b 0) * ha + (α 1 * a 0 - α 0 * a 1) * hb
  exact (mul_eq_zero.mp h1).resolve_left h0

theorem wed_ne {a b : Fin 2 → ℂ} (ha : a ⬝ᵥ a ≠ 0) (hab : a ⬝ᵥ b = 0) (hb : b ≠ 0) : wed a b ≠ 0 := by
  intro h1
  apply hb
  rw [dot2] at ha hab
  rw [wed] at h1
  funext i
  refine (mul_eq_zero.mp (show (a 0 * a 0 + a 1 * a 1) * b i = 0 from ?_)).resolve_left ha
  fin_cases i
  · change (a 0 * a 0 + a 1 * a 1) * b 0 = 0; linear_combination a 0 * hab - a 1 * h1
  · change (a 0 * a 0 + a 1 * a 1) * b 1 = 0; linear_combination a 1 * hab + a 0 * h1

theorem self_ne {α x : Fin 2 → ℂ} (h0 : α ⬝ᵥ α ≠ 0) (hx : α ⬝ᵥ x = 0) (hx0 : x ≠ 0) : x ⬝ᵥ x ≠ 0 := by
  intro h1
  have h2 := wed_ne h0 hx hx0
  apply h2
  rw [dot2] at h0 hx h1
  have h3 : wed α x * wed α x = 0 := by
    rw [wed]; linear_combination (α 0 * α 0 + α 1 * α 1) * h1 - (α 0 * x 0 + α 1 * x 1) * hx
  exact mul_self_eq_zero.mp h3

theorem par_of_wed {a b : Fin 2 → ℂ} (ha : a ≠ 0) (h : wed a b = 0) : ∃ t : ℂ, b = t • a := by
  rw [wed] at h
  by_cases h0 : a 0 = 0
  · have h1 : a 1 ≠ 0 := fun h1 => ha (funext fun i => by fin_cases i; exacts [h0, h1])
    refine ⟨b 1 / a 1, funext fun i => ?_⟩
    fin_cases i
    · change b 0 = b 1 / a 1 * a 0
      rw [h0] at h ⊢
      have : a 1 * b 0 = 0 := by linear_combination -h
      rw [(mul_eq_zero.mp this).resolve_left h1]; ring
    · change b 1 = b 1 / a 1 * a 1; field_simp
  · refine ⟨b 0 / a 0, funext fun i => ?_⟩
    fin_cases i
    · change b 0 = b 0 / a 0 * a 0; field_simp
    · change b 1 = b 0 / a 0 * a 1; field_simp; linear_combination h

theorem de_lin {n : ℕ} (x v w : Fin n → ℂ) (a b : ℂ) (f : MvPolynomial (Fin n) ℂ) : de x (a • v + b • w) f = a * de x v f + b * de x w f := by
  simp only [de, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem exists_root {q : MvPolynomial (Fin 2) ℂ} (hq : ¬ IsUnit q) : ∃ x : Fin 2 → ℂ, x ≠ 0 ∧ eval x q = 0 := by
  by_contra hno
  have h1 : ∀ j : Fin 2, ∃ N : ℕ, q ∣ (X j : MvPolynomial (Fin 2) ℂ) ^ N := by
    intro j
    have h2 : (X j : MvPolynomial (Fin 2) ℂ) ∈ (Ideal.span {q}).radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
      intro x hx
      have h3 : eval x q = 0 := by simpa using hx q (Ideal.mem_span_singleton_self q)
      have h4 : x = 0 := by by_contra h5; exact hno ⟨x, h5, h3⟩
      simp [h4]
    obtain ⟨N, hN⟩ := h2
    exact ⟨N, Ideal.mem_span_singleton.mp hN⟩
  obtain ⟨a, ha⟩ := h1 0
  obtain ⟨b, hb⟩ := h1 1
  have h2 : IsRelPrime (X 0 : MvPolynomial (Fin 2) ℂ) (X 1) := by
    have hp : Prime (X 0 : MvPolynomial (Fin 2) ℂ) := prime_X
    rw [hp.irreducible.isRelPrime_iff_not_dvd]
    rintro ⟨r, hr⟩
    have := congrArg (eval ![0, 1]) hr
    simp at this
  exact hq (h2.pow ha hb)

/-! ### systems -/
/-- the direction of a fixed point that is not simple -/
theorem sing_dir {n d : ℕ} (hd : 2 ≤ d) {θ : Fin n → MvPolynomial (Fin n) ℂ} (hom : ∀ i, (θ i).IsHomogeneous d) {x : Fin n → ℂ}
    (hdet : (Matrix.of fun i j => eval x (pderiv j (θ i - X i))).det = 0) : x ≠ 0 ∧ ∃ u : Fin n → ℂ, u ≠ 0 ∧ ∀ i, de x u (θ i) = u i := by
  obtain ⟨u, hu, hJu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  rw [NRK1.jac_sub, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hJu
  have h1 : ∀ i, de x u (θ i) = u i := fun i => congrFun hJu i
  refine ⟨?_, u, hu, h1⟩
  rintro rfl
  apply hu
  funext i
  rw [← h1 i, de]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h2 := Dat.hom_eval ((hom i).pderiv (i := j)) 0 0
  rw [smul_zero, zero_pow (by omega), zero_mul] at h2
  rw [h2, zero_mul]

/-- the form `θ ∧ z` -/
def bet (θ : Fin 2 → MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ := θ 0 * X 1 + C (-1) * (θ 1 * X 0)

theorem eval_bet (θ : Fin 2 → MvPolynomial (Fin 2) ℂ) (z : Fin 2 → ℂ) : eval z (bet θ) = wed (fun i => eval z (θ i)) z := by
  simp only [bet, wed, map_add, map_mul, eval_X, eval_C]; ring

/-- all first derivatives of `θ ∧ z` are 0 at a fixed point that is not simple -/
theorem de_bet {d : ℕ} (hd : 2 ≤ d) {θ : Fin 2 → MvPolynomial (Fin 2) ℂ} (hom : ∀ i, (θ i).IsHomogeneous d) {x u : Fin 2 → ℂ}
    (hx : ∀ i, eval x (θ i) = x i) (hx0 : x ≠ 0) (hu : u ≠ 0) (hde : ∀ i, de x u (θ i) = u i) (w : Fin 2 → ℂ) : de x w (bet θ) = 0 := by
  have hex : ∀ i, de x x (θ i) = d * x i := fun i => by
    have := Dat.euler_eval (hom i) x
    rw [hx, dotProduct_comm] at this
    exact this
  have h1 : de x u (bet θ) = 0 := by
    simp only [bet, de_add, de_mul, de_C, de_X, eval_C, eval_X, hx, hde]; ring
  have h2 : de x x (bet θ) = 0 := by
    simp only [bet, de_add, de_mul, de_C, de_X, eval_C, eval_X, hx, hex]; ring
  have h3 : wed x u ≠ 0 := by
    intro h4
    obtain ⟨t, rfl⟩ := par_of_wed hx0 h4
    apply hu
    funext i
    have h5 := hde i
    have h6 : t • x = t • x + (0 : ℂ) • x := by simp
    rw [h6, de_lin, hex, zero_mul, add_zero, ← h6, Pi.smul_apply, smul_eq_mul] at h5
    have h7 : ((d : ℂ) - 1) * (t * x i) = 0 := by linear_combination h5
    have h8 : (d : ℂ) - 1 ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast (show d ≠ 1 by omega)
    exact (mul_eq_zero.mp h7).resolve_left h8
  have h4 : wed x u * de x w (bet θ) = 0 := by
    have h5 : wed x u • w + (0 : ℂ) • w = wed w u • x + wed x w • u := by
      funext i
      fin_cases i
      · change (x 0 * u 1 - x 1 * u 0) * w 0 + 0 * w 0 = (w 0 * u 1 - w 1 * u 0) * x 0 + (x 0 * w 1 - x 1 * w 0) * u 0; ring
      · change (x 0 * u 1 - x 1 * u 0) * w 1 + 0 * w 1 = (w 0 * u 1 - w 1 * u 0) * x 1 + (x 0 * w 1 - x 1 * w 0) * u 1; ring
    have h6 := congrArg (fun v => de x v (bet θ)) h5
    simp only [de_lin, h1, h2] at h6
    linear_combination h6
  exact (mul_eq_zero.mp h4).resolve_left h3

/-- a system in two variables of degree at least 2 is not a multiple of the identity -/
theorem bet_ne {d : ℕ} (hd : 2 ≤ d) {θ : Fin 2 → MvPolynomial (Fin 2) ℂ} (hom : ∀ i, (θ i).IsHomogeneous d)
    (zero : ∀ x, (∀ i, eval x (θ i) = 0) → x = 0) : bet θ ≠ 0 := by
  intro h0
  have hp : Prime (X 0 : MvPolynomial (Fin 2) ℂ) := prime_X
  have h1 : θ 0 * X 1 = X 0 * θ 1 := by
    have h2 : bet θ = θ 0 * X 1 - X 0 * θ 1 := by rw [bet, C_neg, C_1]; ring
    rw [h2, sub_eq_zero] at h0; exact h0
  have hnd : ¬ (X 0 : MvPolynomial (Fin 2) ℂ) ∣ X 1 := by
    rintro ⟨r, hr⟩
    have := congrArg (eval ![0, 1]) hr
    simp at this
  obtain ⟨q, hq⟩ := (hp.dvd_or_dvd ⟨θ 1, h1⟩).resolve_right hnd
  have hq1 : θ 1 = X 1 * q := by
    refine mul_left_cancel₀ hp.ne_zero ?_
    rw [← h1, hq]; ring
  have hnu : ¬ IsUnit q := by
    intro hu
    obtain ⟨r, hr, hqr⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
    have h3 := Dat.hom_eval (hom 0) 2 ![1, 0]
    rw [hq, hqr] at h3
    simp at h3
    have hr0 : r ≠ 0 := hr.ne_zero
    have h4 : (2 : ℂ) ^ 1 = 2 ^ d := by
      refine mul_right_cancel₀ hr0 ?_
      rw [pow_one]; simpa using h3
    have h5 : 1 = d := Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h4)
    omega
  obtain ⟨z, hz, hz'⟩ := exists_root hnu
  refine hz (zero z fun i => ?_)
  fin_cases i
  · change eval z (θ 0) = 0; rw [hq, map_mul, hz', mul_zero]
  · change eval z (θ 1) = 0; rw [hq1, map_mul, hz', mul_zero]

section dat

variable {W : Type} [Group W] [Fintype W] {D : Dat (Fin 2) W}

theorem one_or_last (i : Fin 2) : i = D.one ∨ i = D.last := by
  have h := one_ne_last D le_rfl
  omega

theorem sum2 {A : Type*} [AddCommMonoid A] (F : Fin 2 → A) : ∑ i, F i = F D.one + F D.last := by
  have h := one_ne_last D le_rfl
  have h1 : (Finset.univ : Finset (Fin 2)) = {D.one, D.last} := by
    ext i; simpa using one_or_last (D := D) i
  rw [h1, Finset.sum_pair h]

variable (D) in
/-- the form `z ∧ grad (p last)` -/
def NN2 : MvPolynomial (Fin 2) ℂ := X 0 * pderiv 1 (D.p D.last) + C (-1) * (X 1 * pderiv 0 (D.p D.last))

theorem eval_NN (z : Fin 2 → ℂ) : eval z (NN2 D) = wed z (Dat.grad (D.p D.last) z) := by
  simp only [NN2, wed, map_add, map_mul, eval_X, eval_C, Dat.grad]; ring

theorem det_J2 (z : Fin 2 → ℂ) : (D.J z).det = eval z (NN2 D) ∨ (D.J z).det = -eval z (NN2 D) := by
  have h1 : ∀ s, D.J z D.one s = z s := fun s => congrFun (D.grad_one z) s
  have h2 : ∀ s, D.J z D.last s = Dat.grad (D.p D.last) z s := fun s => rfl
  have h := one_ne_last D le_rfl
  rw [eval_NN, wed, det_fin_two]
  have h3 : (D.one = 0 ∧ D.last = 1) ∨ (D.one = 1 ∧ D.last = 0) := by omega
  rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · left; rw [← h1, ← h1, ← h2, ← h2, h3, h4]
  · right; rw [← h1, ← h1, ← h2, ← h2, h3, h4]; ring

/-- a zero of the form is on the mirror of a reflection -/
theorem exists_refl {x : Fin 2 → ℂ} (hx : eval x (NN2 D) = 0) : ∃ s α, D.Rt x s α := by
  by_contra hno
  have h1 : {s : W | ∃ α, D.Rt x s α} = ∅ := by
    ext s; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨α, h⟩; exact hno ⟨s, α, h⟩
  refine D.det_J_ne_zero x (fun w hw => ?_) (by rcases det_J2 (D := D) x with h | h <;> rw [h, hx]; simp)
  have h2 := D.stab' x w hw
  rwa [h1, Subgroup.closure_empty, Subgroup.mem_bot] at h2

theorem NN_ne : NN2 D ≠ 0 := by
  intro h
  refine D.det_J_ne_zero D.v D.v_reg ?_
  rcases det_J2 (D := D) D.v with h1 | h1 <;> rw [h1, h, map_zero]
  rw [neg_zero]

theorem vert2 {x α : Fin 2 → ℂ} {s : W} (hx : x ≠ 0) (hα : D.Rt x s α) : Vert D x := by
  have h1 : α ⬝ᵥ x = 0 := Dat.Rt.perp hα fun w hw => hw
  refine ⟨self_ne hα.2.2.1 h1 hx, fun y hy => par_of_wed hx (wed_zero hα.2.2.1 h1 (Dat.Rt.perp hα hy))⟩

/-- the second variation of the top invariant is not 0 -/
theorem ee_last {x α : Fin 2 → ℂ} {s : W} (hx : x ≠ 0) (hα : D.Rt x s α) : ee D x α D.last ≠ 0 := by
  intro h0
  have hv := vert2 hx hα
  obtain ⟨f, hf1, hf2, hf3⟩ := form_two hv hα
  have h1 := hs_comb hv hα hf1 hf2
  rw [hf3, sum2 (D := D), ee_one hv hα, h0, mul_zero, mul_zero, add_zero, zero_smul] at h1
  exact hα.2.1 ((smul_eq_zero.mp h1).resolve_left two_ne_zero)

theorem hess_dir (x α : Fin 2 → ℂ) (f : MvPolynomial (Fin 2) ℂ) (k : Fin 2) : de x α (pderiv k f) = (hs (tr x f) *ᵥ α) k := by
  rw [hs_HH]; rfl

/-- the form has only simple zeros -/
theorem de_NN {x α : Fin 2 → ℂ} {s : W} (hx : x ≠ 0) (hα : D.Rt x s α) : de x α (NN2 D) ≠ 0 := by
  have hv := vert2 hx hα
  have h1 : α ⬝ᵥ x = 0 := Dat.Rt.perp hα fun w hw => hw
  have hg := grad_vert hv (D.hom D.last) (fun w z => D.inv w z D.last)
  set b := (D.d D.last : ℂ) * eval x (D.p D.last) / (x ⬝ᵥ x) with hb
  have hgk : ∀ k, eval x (pderiv k (D.p D.last)) = b * x k := fun k => congrFun hg k
  have hh : ∀ k, de x α (pderiv k (D.p D.last)) = (ee D x α D.last + b) * α k := fun k => by
    rw [hess_dir, hs_ee hα]; rfl
  have h2 : de x α (NN2 D) = ee D x α D.last * wed x α := by
    simp only [NN2, de_add, de_mul, de_C, de_X, eval_C, eval_X, hgk, hh, wed, map_mul]; ring
  rw [h2]
  exact mul_ne_zero (ee_last hx hα) (wed_ne hv.1 (by rw [dotProduct_comm]; exact h1) hα.2.1)

theorem NN_sqf : Squarefree (NN2 D) := by
  rintro q ⟨r, hr⟩
  by_contra hq
  obtain ⟨x, hx, hx0⟩ := exists_root hq
  have h1 : eval x (NN2 D) = 0 := by rw [hr, map_mul, map_mul, hx0]; ring
  obtain ⟨s, α, hα⟩ := exists_refl h1
  refine de_NN hx hα ?_
  rw [hr, de_mul, de_mul, map_mul, hx0]; ring

theorem wed_mul (R : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 2 → ℂ) : wed (R *ᵥ a) (R *ᵥ b) = R.det * wed a b := by
  simp only [wed, det_fin_two, mulVec, dotProduct, Fin.sum_univ_two]; ring

theorem NN_act (w : W) (z : Fin 2 → ℂ) : eval (D.act w z) (NN2 D) = (D.R w).det * eval z (NN2 D) := by
  rw [eval_NN, eval_NN, D.grad_inv (D.p D.last) w (fun z => D.inv w z D.last), D.act_apply, D.act_apply, wed_mul]

theorem det_R_ne (w : W) : (D.R w).det ≠ 0 := by
  intro h
  have := congrArg Matrix.det (D.R_orth w)
  rw [det_mul, h, mul_zero, det_one] at this
  exact zero_ne_one this

theorem NN_hom : (NN2 D).IsHomogeneous D.h := by
  have h1 : ∀ j k : Fin 2, ((X j : MvPolynomial (Fin 2) ℂ) * pderiv k (D.p D.last)).IsHomogeneous D.h := fun j k => by
    have := (isHomogeneous_X ℂ j).mul ((D.hom D.last).pderiv (i := k))
    have h2 := D.h_ge
    rwa [D.d_last, show 1 + (D.h - 1) = D.h by omega] at this
  have h2 := (isHomogeneous_C (Fin 2) (-1 : ℂ)).mul (h1 1 0)
  rw [zero_add] at h2
  exact (h1 0 1).add h2

/-- `θ ∧ z` is an invariant times the form -/
theorem factor {M : ℕ} (hM : 1 ≤ M) {θ : Fin 2 → MvPolynomial (Fin 2) ℂ} (hom : ∀ i, (θ i).IsHomogeneous (M * D.h + 1))
    (heq : ∀ w z, (fun i => eval (D.act w z) (θ i)) = D.act w (fun i => eval z (θ i))) :
    ∃ a ∈ Inv D.p ((M - 1) * D.h + 2), bet θ = NN2 D * a := by
  have hvan : ∀ z, eval z (NN2 D) = 0 → eval z (bet θ) = 0 := by
    intro z hz
    obtain ⟨s, α, hα⟩ := exists_refl hz
    rw [eval_bet]
    exact wed_zero hα.2.2.1 (Dat.Rt.perp hα fun w hw => by rw [← heq, hw]) (Dat.Rt.perp hα fun w hw => hw)
  have hdvd : NN2 D ∣ bet θ := by
    have h1 : bet θ ∈ (Ideal.span {NN2 D}).radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
      intro x hx
      have h3 : eval x (NN2 D) = 0 := by simpa using hx _ (Ideal.mem_span_singleton_self _)
      simpa using hvan x h3
    obtain ⟨N, hN⟩ := h1
    have h2 := Ideal.mem_span_singleton.mp hN
    exact NN_sqf.isRadical N _ h2
  obtain ⟨a, ha⟩ := hdvd
  have hbh : (bet θ).IsHomogeneous (M * D.h + 2) := by
    have h1 : ∀ j k : Fin 2, (θ j * X k).IsHomogeneous (M * D.h + 2) := fun j k => (hom j).mul (isHomogeneous_X ℂ k)
    have h2 := (isHomogeneous_C (Fin 2) (-1 : ℂ)).mul (h1 1 0)
    rw [zero_add] at h2
    exact (h1 0 1).add h2
  refine ⟨a, ⟨hom_of_eval fun x => ?_, ?_⟩, ha⟩
  · have h1 : NN2 D * (NCL.sub ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) a - C (2 ^ ((M - 1) * D.h + 2)) * a) = 0 := by
      refine MvPolynomial.funext fun z => ?_
      have h2 : ∀ f : MvPolynomial (Fin 2) ℂ, eval z (NCL.sub ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) f) = eval ((2 : ℂ) • z) f := fun f => by
        rw [NCL.eval_sub, smul_mulVec, one_mulVec]
      have h3 := Dat.hom_eval hbh 2 z
      rw [ha, map_mul, map_mul, Dat.hom_eval NN_hom] at h3
      have h4 : (2 : ℂ) ^ (M * D.h + 2) = 2 ^ D.h * 2 ^ ((M - 1) * D.h + 2) := by
        rw [← pow_add]; congr 1
        obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
        rw [Nat.add_sub_cancel]; ring
      rw [map_mul, map_sub, map_mul, h2, eval_C, map_zero]
      refine (mul_eq_zero.mp (show (2 : ℂ) ^ D.h * (eval z (NN2 D) * (eval ((2 : ℂ) • z) a - 2 ^ ((M - 1) * D.h + 2) * eval z a)) = 0 from ?_)).resolve_left
        (pow_ne_zero _ two_ne_zero)
      rw [h4] at h3
      linear_combination h3
    have h2 := congrArg (eval x) ((mul_eq_zero.mp h1).resolve_left NN_ne)
    rw [map_sub, NCL.eval_sub, smul_mulVec, one_mulVec, map_mul, eval_C, map_zero, sub_eq_zero] at h2
    exact h2
  · obtain ⟨q, hq⟩ := D.gen a (fun w x => by
      change eval (D.R w *ᵥ x) a = eval x a
      have h1 : NN2 D * (NCL.sub (D.R w) a - a) = 0 := by
        refine MvPolynomial.funext fun z => ?_
        have h2 : eval (D.act w z) (bet θ) = (D.R w).det * eval z (bet θ) := by
          rw [eval_bet, eval_bet, heq, D.act_apply, D.act_apply, wed_mul]
        rw [ha, map_mul, map_mul, NN_act] at h2
        rw [map_mul, map_sub, NCL.eval_sub, map_zero]
        refine (mul_eq_zero.mp (show (D.R w).det * (eval z (NN2 D) * (eval (D.R w *ᵥ z) a - eval z a)) = 0 from ?_)).resolve_left (det_R_ne w)
        rw [D.act_apply] at h2
        linear_combination h2
      have h2 := congrArg (eval x) ((mul_eq_zero.mp h1).resolve_left NN_ne)
      rw [map_sub, NCL.eval_sub, map_zero, sub_eq_zero] at h2
      exact h2)
    exact ⟨q, hq.symm⟩

end dat

end PARKRANGE

end

noncomputable section

open MvPolynomial Matrix NCL

namespace PARKRANGE

open NRK2

section dat

variable {W : Type} [Group W] [Fintype W] {D : Dat (Fin 2) W}

/-- an invariant whose degree has only one monomial in the basic invariants is a multiple of that monomial -/
theorem inv_mono {k : ℕ} {f : MvPolynomial (Fin 2) ℂ} (hf : f ∈ Inv D.p k) (a b : ℕ)
    (h : ∀ i j : ℕ, i * 2 + j * D.h = k → i = a ∧ j = b) : ∃ r : ℂ, f = C r * (D.p D.one ^ a * D.p D.last ^ b) := by
  classical
  obtain ⟨ψ, h1, rfl⟩ := wh_rep D hf
  have h1l := one_ne_last D le_rfl
  set m0 : Fin 2 →₀ ℕ := Finsupp.single D.one a + Finsupp.single D.last b with hm0
  have h2 : ψ = monomial m0 (ψ.coeff m0) := by
    ext m
    rw [coeff_monomial]
    split_ifs with hm
    · rw [hm]
    · by_contra h3
      have h4 := h1 h3
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun i => by simp), sum2 (D := D), smul_eq_mul, smul_eq_mul, D.d_one, D.d_last] at h4
      obtain ⟨h5, h6⟩ := h _ _ h4
      apply hm
      ext i
      rcases one_or_last (D := D) i with rfl | rfl
      · simp [hm0, h5, h1l.symm]
      · simp [hm0, h6, h1l]
  refine ⟨ψ.coeff m0, ?_⟩
  conv_lhs => rw [h2]
  rw [aeval_monomial, hm0, Finsupp.prod_add_index' (by simp) (by intro a b₁ b₂; exact pow_add _ _ _), Finsupp.prod_single_index (by simp),
    Finsupp.prod_single_index (by simp)]
  rfl

/-- `p last` is not 0 on a mirror when `h` is odd -/
theorem last_ne {x α : Fin 2 → ℂ} {s : W} (hodd : Odd D.h) (hx : x ≠ 0) (hα : D.Rt x s α) : eval x (D.p D.last) ≠ 0 := by
  intro h0
  have hv := vert2 hx hα
  have h1 : x ⬝ᵥ α = 0 := by rw [dotProduct_comm]; exact Dat.Rt.perp hα fun w hw => hw
  have hg := grad_vert hv (D.hom D.last) (fun w z => D.inv w z D.last)
  rw [h0, mul_zero, zero_div, zero_smul] at hg
  have htr : (HH (D.p D.last) x).trace = 0 := by
    refine lap_odd (o := D.last) (by rw [D.d_last]; exact hodd) (fun i hi => ?_) x
    rcases one_or_last (D := D) i with rfl | rfl
    · rw [D.d_one] at hi; exact absurd hi (by decide)
    · exact le_rfl
  have h2 : HH (D.p D.last) x *ᵥ x = 0 := by
    funext k
    have h3 := Dat.euler_eval ((D.hom D.last).pderiv (i := k)) x
    have h4 : eval x (pderiv k (D.p D.last)) = 0 := congrFun hg k
    rw [h4, mul_zero, dotProduct_comm] at h3
    exact h3
  have h3 : HH (D.p D.last) x *ᵥ α = ee D x α D.last • α := by
    rw [← hs_HH, hs_ee hα, h0, mul_zero, zero_div, add_zero]
  have h4 : (HH (D.p D.last) x).trace * wed x α = wed (HH (D.p D.last) x *ᵥ x) α + wed x (HH (D.p D.last) x *ᵥ α) := by
    simp only [trace, diag, wed, mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [htr, h2, h3] at h4
  have h5 : ee D x α D.last * wed x α = 0 := by
    simp only [wed, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at h4 ⊢; linear_combination -h4
  exact mul_ne_zero (ee_last hx hα) (wed_ne hv.1 h1 hα.2.1) h5

/-- **rank two**: a system of degree `M h + 1`, `M = 1`, or `M = 2` and `h` odd, has only simple fixed points -/
theorem simple_two {M : ℕ} (hM : M = 1 ∨ (M = 2 ∧ Odd D.h)) {θ : Fin 2 → MvPolynomial (Fin 2) ℂ} (hom : ∀ i, (θ i).IsHomogeneous (M * D.h + 1))
    (heq : ∀ w z, (fun i => eval (D.act w z) (θ i)) = D.act w (fun i => eval z (θ i)))
    (zero : ∀ x, (∀ i, eval x (θ i) = 0) → x = 0) {x : Fin 2 → ℂ} (hx : ∀ i, eval x (θ i) = x i) :
    (Matrix.of fun i j => eval x (pderiv j (θ i - X i))).det ≠ 0 := by
  intro hdet
  have hh := two_lt D le_rfl
  have hM1 : 1 ≤ M := by omega
  have hd : 2 ≤ M * D.h + 1 := by have := Nat.le_mul_of_pos_left D.h hM1; omega
  obtain ⟨hx0, u, hu, hde⟩ := sing_dir hd hom hdet
  have hbd := de_bet hd hom hx hx0 hu hde
  have hbn := bet_ne hd hom zero
  obtain ⟨a, ha, hab⟩ := factor hM1 hom heq
  have hb0 : eval x (bet θ) = 0 := by
    rw [eval_bet, show (fun i => eval x (θ i)) = x from funext hx, wed]; ring
  have key1 : ∀ s α, D.Rt x s α → eval x a = 0 := by
    intro s α hα
    have h1 : eval x (NN2 D) = 0 := by
      rw [eval_NN, grad_vert (vert2 hx0 hα) (D.hom D.last) (fun w z => D.inv w z D.last)]
      simp only [wed, Pi.smul_apply, smul_eq_mul]; ring
    have h2 := hbd α
    rw [hab, de_mul, h1, zero_mul, add_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_left (de_NN hx0 hα)
  have key2 : eval x (NN2 D) ≠ 0 → eval x a = 0 ∧ ∀ w, de x w a = 0 := by
    intro h1
    rw [hab, map_mul] at hb0
    have h2 := (mul_eq_zero.mp hb0).resolve_left h1
    refine ⟨h2, fun w => ?_⟩
    have h3 := hbd w
    rw [hab, de_mul, h2, mul_zero, zero_add] at h3
    exact (mul_eq_zero.mp h3).resolve_left h1
  have hdot : ∀ w, de x w (D.p D.one) = x ⬝ᵥ w := fun w => by
    change Dat.grad (D.p D.one) x ⬝ᵥ w = _; rw [D.grad_one]
  obtain ⟨w0, hw0⟩ : ∃ w, x ⬝ᵥ w ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hx0
    funext i
    have := hno (Pi.single i 1)
    simpa using this
  have hone : ∀ s α, D.Rt x s α → eval x (D.p D.one) ≠ 0 := fun s α hα => by
    rw [D.p_one]; exact div_ne_zero (vert2 hx0 hα).1 two_ne_zero
  rcases hM with rfl | ⟨rfl, hodd⟩
  · obtain ⟨r, rfl⟩ := inv_mono ha 1 0 (fun i j hij => by
      rw [Nat.sub_self, zero_mul, zero_add] at hij
      have hj : j = 0 := by
        by_contra h
        have := Nat.le_mul_of_pos_left D.h (Nat.pos_of_ne_zero h)
        omega
      subst hj; omega)
    have hr : r ≠ 0 := by rintro rfl; apply hbn; rw [hab]; simp
    rw [pow_one, pow_zero, mul_one] at key1 key2
    by_cases hN : eval x (NN2 D) = 0
    · obtain ⟨s, α, hα⟩ := exists_refl hN
      have h1 := key1 s α hα
      rw [map_mul, eval_C] at h1
      exact mul_ne_zero hr (hone s α hα) h1
    · have h1 := (key2 hN).2 w0
      rw [de_mul, de_C, zero_mul, zero_add, eval_C, hdot] at h1
      exact mul_ne_zero hr hw0 h1
  · obtain ⟨r, rfl⟩ := inv_mono ha 1 1 (fun i j hij => by
      rw [show (2 - 1) * D.h = D.h by simp] at hij
      obtain ⟨q, hq⟩ := hodd
      rcases j with _ | _ | j
      · omega
      · omega
      · have : (j + 1 + 1) * D.h = j * D.h + 2 * D.h := by ring
        have h2 : 0 ≤ j * D.h := Nat.zero_le _
        omega)
    have hr : r ≠ 0 := by rintro rfl; apply hbn; rw [hab]; simp
    rw [pow_one, pow_one] at key1 key2
    by_cases hN : eval x (NN2 D) = 0
    · obtain ⟨s, α, hα⟩ := exists_refl hN
      have h1 := key1 s α hα
      rw [map_mul, map_mul, eval_C] at h1
      exact mul_ne_zero hr (mul_ne_zero (hone s α hα) (last_ne hodd hx0 hα)) h1
    · obtain ⟨h1, h2⟩ := key2 hN
      rw [map_mul, map_mul, eval_C] at h1
      have h1' := (mul_eq_zero.mp h1).resolve_left hr
      have h2' : ∀ w, x ⬝ᵥ w * eval x (D.p D.last) + eval x (D.p D.one) * de x w (D.p D.last) = 0 := fun w => by
        have h3 := h2 w
        rw [de_mul, de_mul, de_C, zero_mul, zero_add, eval_C, hdot] at h3
        exact (mul_eq_zero.mp h3).resolve_left hr
      rcases mul_eq_zero.mp h1' with h3 | h3
      · have h4 := h2' w0
        rw [h3, zero_mul, add_zero] at h4
        have h5 := (mul_eq_zero.mp h4).resolve_left hw0
        refine hx0 (D.P_eq_zero (funext fun i => ?_))
        rcases one_or_last (D := D) i with rfl | rfl
        exacts [h3, h5]
      · by_cases h4 : eval x (D.p D.one) = 0
        · refine hx0 (D.P_eq_zero (funext fun i => ?_))
          rcases one_or_last (D := D) i with rfl | rfl
          exacts [h4, h3]
        · apply hN
          have h5 : ∀ k, Dat.grad (D.p D.last) x k = 0 := fun k => by
            have h6 := h2' (Pi.single k 1)
            rw [h3, mul_zero, zero_add] at h6
            have h7 := (mul_eq_zero.mp h6).resolve_left h4
            change Dat.grad (D.p D.last) x ⬝ᵥ Pi.single k 1 = 0 at h7
            simpa using h7
          rw [eval_NN, wed, h5, h5]; ring

end dat

open NCCount

/-- every system is reduced: the ring of the fixed-point scheme has no nilpotent element except 0 -/
def AllReduced {n : ℕ} (W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)) (c : W) (m : ℕ) : Prop :=
  ∀ θ : Fin n → MvPolynomial (Fin n) ℂ, PARKSTRONG.Choice W c m θ → IsReduced (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal θ)

/-- every fixed point of every system is simple -/
def AllSimple {n : ℕ} (W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)) (c : W) (m : ℕ) : Prop :=
  ∀ θ : Fin n → MvPolynomial (Fin n) ℂ, PARKSTRONG.Choice W c m θ →
    ∀ x ∈ C86.VT θ, (Matrix.of fun i j => eval x (pderiv j (θ i - X i))).det ≠ 0

/-- the range of the theorem: n = 1, or n = 2 and k = 1, or n = 2, k = 2 and h odd -/
def InRange (n k h : ℕ) : Prop := n = 1 ∨ (n = 2 ∧ k = 1) ∨ (n = 2 ∧ k = 2 ∧ Odd h)

/-- rank one -/
theorem simple_one {W : Subgroup (EV 1 ≃ₗᵢ[ℝ] EV 1)} {c : W} {m : ℕ} [Finite W] : AllSimple W c m := by
  intro θ hθ x hx hdet
  have hD := two_le_deg c m
  obtain ⟨hx0, u, hu, hde⟩ := sing_dir hD hθ.hom hdet
  have h1 : ∀ i, eval x (θ i) = x i := fun i => by
    have := hx i; rwa [map_sub, eval_X, sub_eq_zero] at this
  have h2 := Dat.euler_eval (hθ.hom 0) x
  have h3 := hde 0
  rw [de, Fin.sum_univ_one] at h3
  rw [dotProduct, Fin.sum_univ_one, h1, Dat.grad] at h2
  have hx1 : x 0 ≠ 0 := fun h => hx0 (funext fun i => by rw [Subsingleton.elim i 0]; exact h)
  have hu1 : u 0 ≠ 0 := fun h => hu (funext fun i => by rw [Subsingleton.elim i 0]; exact h)
  have h4 : eval x (pderiv 0 (θ 0)) = 1 := mul_right_cancel₀ hu1 (by rw [h3, one_mul])
  rw [h4, mul_one] at h2
  have h5 : (((m + 1) * orderOf c + 1 : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := mul_right_cancel₀ hx1 (by rw [← h2, Nat.cast_one, one_mul])
  have h6 := Nat.cast_injective h5
  omega

/-- rank two -/
theorem simple_two_group {W : Subgroup (EV 2 ≃ₗᵢ[ℝ] EV 2)} {c : W} {m : ℕ} (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c)
    (h : m = 0 ∨ (m = 1 ∧ Odd (orderOf c))) : AllSimple W c m := by
  intro θ hθ x hx
  have := hW.fin
  have := Fintype.ofFinite W
  obtain ⟨D, hD1, hρ, hh⟩ := get_dat hW hc
  refine simple_two (D := D) (M := m + 1) (h.imp (fun h => by omega) fun h => ⟨by omega, by rw [hh]; exact h.2⟩) (by rw [hh]; exact hθ.hom) (fun w z => ?_) hθ.zero fun i => ?_
  · have h1 : C86.cM W w = D.R w := by rw [C86.cM_eq, Dat.R, hρ]; rfl
    funext i
    rw [D.act_apply, D.act_apply, ← h1]
    exact hθ.equiv w z i
  · have := hx i; rwa [map_sub, eval_X, sub_eq_zero] at this

/-- **Theorem strong:thm:range**, with simple fixed points -/
theorem range_simple {n : ℕ} (W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)) (c : W) (m : ℕ) (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) :
    AllSimple W c m ↔ InRange n (m + 1) (orderOf c) := by
  have := hW.fin
  constructor
  · intro h
    by_contra hno
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact (not_subsingleton_iff_nontrivial.mpr hW.nontriv) inferInstance
    have hn : 2 ≤ n := by
      by_contra h1; exact hno (Or.inl (by omega))
    by_cases hm : m = 0
    · subst hm
      have hn3 : 3 ≤ n := by
        by_contra h1; exact hno (Or.inr (Or.inl ⟨by omega, rfl⟩))
      obtain ⟨θ, hθ, -, p, hp, hdet⟩ := thm8 n W c hn3 hW hc
      exact h θ hθ p hp hdet
    · obtain ⟨θ, hθ, -, p, hp, hdet⟩ := fuss (m := m) hn (by omega) (fun h1 => hno (Or.inr (Or.inr ⟨h1.1, by rw [h1.2.1], h1.2.2⟩))) hW hc
      exact h θ hθ p hp hdet
  · rintro (rfl | ⟨rfl, h⟩ | ⟨rfl, h, ho⟩)
    · exact simple_one
    · exact simple_two_group hW hc (Or.inl (by omega))
    · exact simple_two_group hW hc (Or.inr ⟨by omega, ho⟩)

section kaehler

variable {n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A] [Algebra (MvPolynomial (Fin n) ℂ) A] [IsScalarTower ℂ (MvPolynomial (Fin n) ℂ) A]

/-- the differential of a polynomial in a quotient ring -/
theorem D_poly (f : MvPolynomial (Fin n) ℂ) : KaehlerDifferential.D ℂ A (algebraMap (MvPolynomial (Fin n) ℂ) A f) =
    ∑ j, algebraMap (MvPolynomial (Fin n) ℂ) A (pderiv j f) • KaehlerDifferential.D ℂ A (algebraMap (MvPolynomial (Fin n) ℂ) A (X j)) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    have : algebraMap (MvPolynomial (Fin n) ℂ) A (C a) = algebraMap ℂ A a := by
      rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin n) ℂ) A]; rfl
    rw [this, Derivation.map_algebraMap]; simp
  | add p q hp hq => simp only [map_add, add_smul, Finset.sum_add_distrib, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Derivation.leibniz, hp]
    simp only [Derivation.leibniz, pderiv_X, map_add, smul_eq_mul, map_mul, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj.symm]
    · simp

end kaehler

theorem lin_zero {n : ℕ} {A N : Type} [CommRing A] [AddCommGroup N] [Module A N] {J : Matrix (Fin n) (Fin n) A} {u : A} (hu : u * J.det = 1) {ω : Fin n → N}
    (h : ∀ i, ∑ j, J i j • ω j = 0) (k : Fin n) : ω k = 0 := by
  have h1 : ∑ i, J.adjugate k i • ∑ j, J i j • ω j = 0 := Finset.sum_eq_zero fun i _ => by rw [h, smul_zero]
  simp only [Finset.smul_sum, smul_smul] at h1
  rw [Finset.sum_comm] at h1
  simp only [← Finset.sum_smul, ← Matrix.mul_apply, J.adjugate_mul, Matrix.smul_apply, Matrix.one_apply] at h1
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj.symm]) (by simp)] at h1
  rw [← one_smul A (ω k), ← hu, mul_smul]
  have : J.det • ω k = 0 := by simpa using h1
  rw [this, smul_zero]

open scoped KaehlerDifferential in
/-- a square system whose zeros are all simple has a reduced quotient ring -/
theorem reduced_of_simple {n : ℕ} {F : Fin n → MvPolynomial (Fin n) ℂ}
    (h : ∀ x, (∀ i, eval x (F i) = 0) → (Matrix.of fun i j => eval x (pderiv j (F i))).det ≠ 0) :
    IsReduced (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range F)) := by
  classical
  set I := Ideal.span (Set.range F) with hI
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ) := Matrix.of fun i j => pderiv j (F i)
  have hev : ∀ x, eval x M.det = (Matrix.of fun i j => eval x (pderiv j (F i))).det := fun x => by rw [RingHom.map_det]; rfl
  have htop : (1 : MvPolynomial (Fin n) ℂ) ∈ I ⊔ Ideal.span {M.det} := by
    have h1 : (1 : MvPolynomial (Fin n) ℂ) ∈ (I ⊔ Ideal.span {M.det}).radical := by
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ), MvPolynomial.mem_vanishingIdeal_iff]
      intro y hy
      exfalso
      have h2 : ∀ p ∈ I ⊔ Ideal.span {M.det}, eval y p = 0 := fun p hp => by simpa using MvPolynomial.mem_zeroLocus_iff.mp hy p hp
      refine h y (fun i => h2 _ (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))) ?_
      rw [← hev]; exact h2 _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    obtain ⟨k, hk⟩ := h1
    simpa using hk
  let q := algebraMap (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ ⧸ I)
  have hq : ∀ f ∈ I, q f = 0 := fun f hf => Ideal.Quotient.eq_zero_iff_mem.mpr hf
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp htop
  obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hb
  have hu : q u * q M.det = 1 := by rw [← map_mul, ← map_one q, ← hab, map_add, hq a ha, zero_add]
  let ω : Fin n → Ω[(MvPolynomial (Fin n) ℂ ⧸ I)⁄ℂ] := fun j => KaehlerDifferential.D ℂ _ (q (X j))
  have hrel : ∀ i, ∑ j, q (M i j) • ω j = 0 := fun i => by
    refine (D_poly (A := MvPolynomial (Fin n) ℂ ⧸ I) (F i)).symm.trans ?_
    change KaehlerDifferential.D ℂ _ (q (F i)) = 0
    rw [hq _ (Ideal.subset_span ⟨i, rfl⟩), map_zero]
  have hω : ∀ k, ω k = 0 := lin_zero (J := M.map q) (u := q u) (by rw [show (M.map q).det = q M.det from (RingHom.map_det q M).symm, hu]) hrel
  have : Subsingleton Ω[(MvPolynomial (Fin n) ℂ ⧸ I)⁄ℂ] := by
    rw [← Submodule.subsingleton_iff (MvPolynomial (Fin n) ℂ ⧸ I), ← subsingleton_iff_bot_eq_top, eq_comm,
      ← KaehlerDifferential.span_range_derivation ℂ (MvPolynomial (Fin n) ℂ ⧸ I), Submodule.span_eq_bot]
    rintro _ ⟨y, rfl⟩
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine (D_poly (A := MvPolynomial (Fin n) ℂ ⧸ I) f).trans (Finset.sum_eq_zero fun j _ => ?_)
    change _ • ω j = 0
    rw [hω, smul_zero]
  have : Algebra.FormallyUnramified ℂ (MvPolynomial (Fin n) ℂ ⧸ I) := ⟨inferInstance⟩
  exact Algebra.FormallyUnramified.isReduced_of_field ℂ (MvPolynomial (Fin n) ℂ ⧸ I)

/-- for the systems, reduced and simple are the same -/
theorem reduced_iff_simple {n : ℕ} (W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)) (c : W) (m : ℕ) [Finite W] : AllReduced W c m ↔ AllSimple W c m := by
  have hD := two_le_deg c m
  constructor
  · intro h θ hθ x hx hdet
    exact NRK1.not_reduced_of_singular (NRK1.fix_finite hD θ hθ.hom hθ.zero) hx hdet (h θ hθ)
  · intro h θ hθ
    exact reduced_of_simple fun x hx => h θ hθ x hx

/-- **Theorem strong:thm:range**: for every finite irreducible real reflection group `W` of rank `n`, every Coxeter element `c` (of order `h`)
and every `k = m + 1`, every system of degree `k h + 1` is reduced if and only if `n = 1`, or `n = 2` and `k = 1`, or `n = 2`, `k = 2` and `h`
is odd -/
theorem range {n : ℕ} (W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)) (c : W) (m : ℕ) (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) :
    AllReduced W c m ↔ InRange n (m + 1) (orderOf c) := by
  have := hW.fin
  rw [reduced_iff_simple]; exact range_simple W c m hW hc

/-- outside the range there is a system that is not reduced -/
theorem not_reduced_exists {n : ℕ} (W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)) (c : W) (m : ℕ) (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c)
    (h : ¬ InRange n (m + 1) (orderOf c)) : ∃ θ : Fin n → MvPolynomial (Fin n) ℂ, PARKSTRONG.Choice W c m θ ∧
      ¬ IsReduced (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal θ) := by
  have h1 := mt (range W c m hW hc).mp h
  rw [AllReduced] at h1
  push Not at h1
  exact h1

/-- the strong version of the conjecture holds for `W`, `c` and `k = m + 1` only in the range of the theorem -/
theorem strong_only_if {n : ℕ} (W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)) (c : W) (m : ℕ) (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c)
    (h : PARKSTRONG.Strong W c m) : InRange n (m + 1) (orderOf c) :=
  (range_simple W c m hW hc).mp fun θ hθ => (h θ hθ).2.1

end PARKRANGE

end
