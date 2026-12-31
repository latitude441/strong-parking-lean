/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Koszul.Deformation
public import Library.ComplexReflection.Groups
public import Library.Strong.Generic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Theorem 8.7 (theorem_generic) and Theorem 8.8 (theorem_every) of the paper The Strong Parking Conjecture for reflection groups.

Objects. W is a subgroup of GL_n(C). A(D) is the complex vector space of the W-equivariant maps T: C^n -> C^n whose coordinates are 0 or homogeneous polynomials of degree D. A system of degree D is a T in A(D) with the only zero 0. It is reduced if 1 is no eigenvalue of dT(x) for any fixed point x. V^T is the set of the fixed points of T. R = C[x_1, ..., x_n], I_T is the ideal of the T_i - x_i, and the multiplicity mult_T(v) of a point v is the dimension of the localization of R/I_T at the classes of the polynomials that are not 0 at v. A subset of a complex vector space is Zariski open if it is the set of the points at which some member of a set of polynomial functions is not 0. The parking functions of c in W for k = m+1 are the pairs (u*W_X; v_0, ..., v_k) with v_0*...*v_k = c, the sum of the reflection lengths of the v_i equal to n, and W_X the pointwise stabilizer of the fixed space X of v_0; W acts from the left on the coset, and g is the cyclic generator.

det_iff. The matrix of the derivatives of the T_i - x_i at x is dT(x) - 1. Its determinant is not 0 if and only if dT(x)u = u has only the solution u = 0.
mem_redSys. So the reduced systems are the good maps of the group library (homogeneous, equivariant, the only zero 0, and determinant not 0 at each fixed point).

redSys_open. Let D >= 2. Add one variable t. The forms T_i - t^(D-1)*x_i and det(dT/dx - t^(D-1)) in n+1 variables have only the common zero 0 if and only if T is a reduced system (good_iff): a common zero with t = 0 and x not 0 is a zero of T, and one with t not 0 can be scaled to t = 1 and is a fixed point at which dT has the eigenvalue 1. The coefficients of these forms are polynomial functions of T. The condition that forms of fixed degrees have only the common zero 0 is Zariski open in their coefficients (open_only_zero, elimination theory).
line_open. On a line v + t*w a polynomial function is a polynomial in t. If v + w is in the open set, one of the functions is not 0 at t = 1, so its polynomial is not the zero polynomial and has finitely many zeros. So all t near 0, t not 0, give points of the set.

inv_poly. For units u_a of a commutative ring (a in a finite set) with inverses w_a let R(X) be the product of the 1 - w_a*X. Then 1 - R(X) = X*Q(X), and R(u_a) = 0, so Q(u_a)*u_a = 1.

mult_eq. For a fixed point v the evaluation at v is defined on R/I_T, and its kernel m_v is a maximal ideal. The classes of the polynomials that are not 0 at v are the complement of m_v.
mx_inj. If m_v = m_(v'), then the class of x_i - v_i is in m_(v'), so v'_i = v_i for all i.
mx_surj. A maximal ideal of R that contains I_T is the ideal of a point by the Nullstellensatz, and this point is a fixed point.
sum_loc_eq. An algebra of finite dimension is Artinian, and it is the product of its localizations at the maximal ideals. So the dimensions add up.
sum_mult_le. By mult_eq and mx_inj the multiplicities of different fixed points are dimensions of different factors of R/I_T.

quot_finrank. n forms of degree D with the only common zero 0 are a regular sequence (hsop_reg), and the quotient by them has the dimension D^n (from the Koszul complex, koszulP). The polynomials T_i - x_i differ from the T_i by terms of lower degree (D >= 2), and the quotient by them has the same dimension (deform_finrank).

bounded. Let N(x) = T(x), N'(x) = T'(x) - T(x). On the unit sphere |N| >= q > 0, as T has the only zero 0, and |N'| is at most a constant b. For |t|*b < q/2 and a fixed point x of T + t*(T'-T), x not 0, homogeneity gives |x| = |x|^D*|N(y) + t*N'(y)| >= |x|^D*q/2 with y = x/|x|. So |x| <= max(1, 2/q).

fibre_le. Let points f_a(t) (a in a finite set Y, t along an ultrafilter that goes to 0) be different fixed points of T + t*(T'-T) which all tend to v. Consider the ring O of the germs of functions of t that have a limit. It is a domain (germs along an ultrafilter), and an element with a limit that is not 0 is a unit. The f_a are different points of O^n over v. At these points T_i - x_i has a value divisible by the germ t, because T_i(f_a) - f_a = t*(T_i - T'_i)(f_a). Let L be the O-module of the value vectors in O^Y of the polynomials over O. It is finitely generated. If the class of p in the local ring at v is a combination of a basis b_1, ..., b_M of this local ring (M = mult_T(v)), then s*(p - combination) is in I_T for some s with s(v) not 0; the values of s are units, so p is congruent to the combination modulo t*L. By Nakayama's lemma L is generated by M elements. On the other hand L contains |Y| independent vectors, since the points are different (interpolation polynomials). So |Y| <= M (card_le_local).
mult_pos. The local ring at a fixed point is not the zero ring and has finite dimension.

inv_equivariant. The inverse of an equivariant bijection is equivariant.
deg_two. (m+1)*h + 1 >= 2.

generic. The set is Zariski open by redSys_open. It is not empty: there is an element c with a regular eigenvector for w0^-(m+1), w0 a primitive root of unity of order (m+1)*h (exists_regular), and then a reduced system exists (good_exists).

limit_map, limit_family, every_system. Let T be any system of degree D = k*h+1 and T' a reduced one. By line_open, T + t*(T'-T) is reduced for all small t not 0. For such t the parking theorem parking_prim gives an equivariant bijection f_t from the parking functions to its fixed points; so there are D^n parking functions (Bezout for a reduced system). The points f_t(a) are bounded by bounded. Take an ultrafilter that goes to 0 and let Phi(a) be the limit of f_t(a). By continuity Phi(a) is a fixed point of T, and Phi is equivariant. By fibre_le the fibre over v has at most mult_T(v) elements. The sum of the fibres is D^n, and the sum of the multiplicities is at most D^n (sum_mult_le, quot_finrank). So each fibre has exactly mult_T(v) elements. This number is positive, so Phi is onto.

one_ne. If 1 = 0 in the local ring at the fixed point v, then some s with s(v) not 0 is in I_T, but all members of I_T are 0 at v.
taylor. For the class cl(p) of a polynomial in the local ring and the ideal m generated by the cl(x_j - v_j): cl(p) - p(v) - sum of (dp/dx_j)(v)*cl(x_j - v_j) is in m^2. This is true for constants, it is additive in p, and it passes from p to p*x_i by the product rule.
mult_eq_one_iff. Let the multiplicity be 1 and dT(v)u = u. Then cl(x_k - v_k) is a constant, so s*(x_k - v_k - c) is in I_T for some s with s(v) not 0. Each member of I_T is 0 at v and has the derivative 0 in the direction u. So c = 0 and u_k = 0. Conversely, let 1 be no eigenvalue of dT(v). The matrix G of the derivatives of the T_i - x_i at v is invertible. By taylor for T_i - x_i, whose class is 0, the elements sum over j of G_ij*cl(x_j - v_j) are in m^2. So m = m^2, and m = 0 by Nakayama's lemma. By taylor each class is a constant, and the dimension is 1.

VT_finite, sum_mult. The set of the fixed points is finite (fix_finite). The fixed points are in bijection with the maximal ideals of R/I_T (mx_inj, mx_surj). By mult_eq, sum_loc_eq and quot_finrank the multiplicities add up to D^n.

theorem_generic, theorem_every. The lists of degrees and codegrees with d_i + d*_(sigma(i)) = h give the duality used above (duality_iff_lists). An eigenvector on no mirror can be replaced by one with trivial stabilizer (regFor_iff_mirror). Then the claims are generic and every_system.
real_every. The same limit argument (limit_family) with the parking theorem for reduced systems of a real group (unit_GSTRONG) and the existence and openness of the reduced systems (unit_RR_open).

=== STATEMENTS
* det_iff : For every polynomial map T: C^n -> C^n and every x in C^n: (dT(x)u = u implies u = 0, for all u in C^n) if and only if the determinant of the matrix of the derivatives of the T_i - x_i at x is not 0. The point x need not be fixed.
  Reader verdict: FAITHFUL
* mem_redSys : For every subgroup W of GL_n(C), every D and every T in A(D): T is a reduced system if and only if T is a good map of degree D, that is, homogeneous of degree D, W-equivariant, with the only zero 0, and with the determinant of the derivatives of the T_i - x_i not 0 at each fixed point.
  Reader verdict: FAITHFUL
* redSys_open : For every subgroup W of GL_n(C) and every D >= 2, the set of the reduced systems of degree D is a Zariski open subset of A(D). (It may be empty in this statement.)
  Reader verdict: FAITHFUL
* line_open : Let E be a complex vector space, U a Zariski open subset of E, and v, w in E with v + w in U. Then v + t*w is in U for all complex t in some neighbourhood of 0 with t not 0.
  Reader verdict: FAITHFUL
* inv_poly : Let O be a commutative ring, X a finite set and u: X -> O a function whose values are units. Then there is one polynomial Q over O with Q(u(a))*u(a) = 1 for all a in X.
  Reader verdict: FAITHFUL
* mult_eq : For every polynomial map T: C^n -> C^n and every fixed point v of T: mult_T(v) is the complex dimension of the localization of R/I_T at the maximal ideal of v.
  Reader verdict: FAITHFUL
* mx_inj : For every polynomial map T and fixed points v, v' of T: if the maximal ideals of v and v' in R/I_T are equal, then v = v'.
  Reader verdict: FAITHFUL
* sum_loc_eq : For every commutative C-algebra A of finite dimension: the sum over all maximal ideals m of A of the dimension of the localization of A at m is the dimension of A.
  Reader verdict: FAITHFUL
* sum_mult_le : For every polynomial map T such that R/I_T has finite dimension and every finite set Z of fixed points of T: the sum of mult_T(v) over v in Z is at most the dimension of R/I_T.
  Reader verdict: FAITHFUL
* quot_finrank : Let D >= 2 and let T_1, ..., T_n be homogeneous polynomials of degree D in n variables over C with the only common zero 0. Then R/I_T has finite dimension, and this dimension is D^n.
  Reader verdict: FAITHFUL
* bounded : Let D >= 2, let T_i and T'_i (i = 1, ..., n) be homogeneous of degree D, and let 0 be the only common zero of the T_i. Then there is a real number r such that for all complex t in some neighbourhood of 0, every x with T_i(x) + t*(T'_i(x) - T_i(x)) = x_i for all i has norm at most r (the maximum norm).
  Reader verdict: FAITHFUL
* fibre_le : Let T, T' be polynomial maps C^n -> C^n, v in C^n, and let R/I_T have finite dimension. Let Y be a finite set, U an ultrafilter on C that converges to 0, and f_a(t) in C^n for a in Y, t in C, such that for U-almost all t the points f_a(t) are pairwise different and are fixed points of T + t*(T' - T), and such that f_a(t) tends to v along U for each a. Then |Y| <= mult_T(v).
  Reader verdict: FAITHFUL
* mult_pos : For every polynomial map T such that R/I_T has finite dimension and every fixed point v of T: mult_T(v) > 0.
  Reader verdict: FAITHFUL
* inv_equivariant : Let Phi be a bijection from a set A in a non-empty type to a set B, and for each k in an index set let M_k and op_k be operations such that for x in A, M_k(x) is in A and Phi(M_k(x)) = op_k(Phi(x)). Then the inverse Psi of Phi on B is a bijection from B to A, and for all k and all b in B, op_k(b) is in B and Psi(op_k(b)) = M_k(Psi(b)).
  Reader verdict: FAITHFUL
* deg_two : For all natural numbers h >= 1 and m: 2 <= (m+1)*h + 1.
  Reader verdict: FAITHFUL
* generic : Let W be a finite irreducible non-trivial subgroup of GL_n(C) with basic invariants of degrees d_i and a basis of the equivariant fields of codegrees d*_i, d_i + d*_i = h for all i, h >= 1, and let m be a natural number. Then the reduced systems of degree (m+1)*h + 1 form a Zariski open subset of A((m+1)*h + 1), and this subset is not empty.
  Reader verdict: FAITHFUL
* one_ne : For every polynomial map T and every fixed point v of T: 1 is not 0 in the localization of R/I_T at the classes of the polynomials that are not 0 at v.
  Reader verdict: FAITHFUL
* taylor : For every polynomial map T, every v in C^n and every p in R: in the localization of R/I_T at the classes of the polynomials that are not 0 at v, the element cl(p) - p(v)*1 - sum over j of (dp/dx_j)(v)*cl(x_j - v_j) is in m*m, where m is the ideal generated by the cl(x_j - v_j). (The point v need not be fixed.)
  Reader verdict: FAITHFUL
* mult_eq_one_iff : For every polynomial map T such that R/I_T has finite dimension and every fixed point v of T: mult_T(v) = 1 if and only if dT(v)u = u has only the solution u = 0.
  Reader verdict: FAITHFUL
* mx_surj : For every polynomial map T: C^n -> C^n, every maximal ideal of R/I_T is the maximal ideal of some fixed point v of T.
  Reader verdict: FAITHFUL
* VT_finite : Let D >= 2 and let T_1, ..., T_n be homogeneous of degree D in n variables over C with the only common zero 0. Then the set of the fixed points of T is finite.
  Reader verdict: FAITHFUL
* sum_mult : Under the same hypotheses (D >= 2, T_1, ..., T_n homogeneous of degree D in n variables with the only common zero 0), the sum of mult_T(v) over all fixed points v of T is D^n.
  Reader verdict: FAITHFUL
* theorem_generic : Let W be a finite irreducible subgroup of GL_n(C), not trivial, generated by complex reflections. Let d be a list of its degrees and d* a list of its codegrees, h > 0, and let sigma be a permutation with d_i + d*_(sigma(i)) = h for all i. For every natural number m, with k = m+1: the reduced systems of degree k*h + 1 form a non-empty Zariski open subset of the space of the W-equivariant maps with coordinates homogeneous of degree k*h + 1 (or 0).
  Reader verdict: FAITHFUL
* theorem_every : Let W, d, d*, sigma and h be as in theorem_generic, m a natural number, k = m+1, and let w0 be a primitive root of unity of order k*h. Let c in W have an eigenvector for the eigenvalue w0^(-k) that lies on the mirror of no reflection of W. Let T be a system of degree k*h + 1. Then there is a map Phi that maps the parking functions of c onto the set V^T of the fixed points of T, with Phi(w a) = w Phi(a) for all w in W and Phi(g a) = w0*Phi(a) for the cyclic generator g, for all parking functions a; and for every v in V^T the number of the parking functions a with Phi(a) = v is mult_T(v).
  Reader verdict: FAITHFUL
* real_every : Let W be a finite irreducible group of linear isometries of R^n (n >= 1) that is generated by reflections, c a Coxeter element of W (the product, in some order, of the simple reflections of a simple system), h the order of c, m a natural number and k = m+1. Let T be a W-equivariant polynomial map C^n -> C^n with coordinates homogeneous of degree k*h + 1 (or 0) and with the only zero 0. Then there is a map Phi that maps the k-parking functions of c onto the fixed points of T, commutes with every w in W, carries the cyclic generator to the multiplication by exp(2 pi i/(k*h)), and has exactly mult_T(v) elements in the fibre over each fixed point v. Here a k-parking function is a pair (u*W_X; v_0, ..., v_k) with v_0*...*v_k = c, reflection lengths of the v_i that add up to the reflection length of c, and X the fixed space of v_0.
  Reader verdict: FAITHFUL
-/

/-! # Generic systems and every system

-/

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

open scoped Topology

namespace PARKDEGEN

open ComplexParking (mat IsFinIrr IsCRG IsDuality IsRegFor IsEquiv IsGoodMap VT LPark Ract Rgen)

variable {n : ℕ}

/-- the space `𝒜` of the `W`-equivariant maps `V → V` whose coordinates are `0` or forms of degree `D` -/
noncomputable def EqMaps (W : Subgroup (GL (Fin n) ℂ)) (D : ℕ) : Submodule ℂ (Fin n → MvPolynomial (Fin n) ℂ) where
  carrier := {T | (∀ i, (T i).IsHomogeneous D) ∧ IsEquiv W T}
  add_mem' := fun {a b} ha hb => ⟨fun i => (ha.1 i).add (hb.1 i), fun w x => by
    have h1 := ha.2 w x; have h2 := hb.2 w x
    simp only [Pi.add_apply, map_add]
    change ((fun s => eval (mat w *ᵥ x) (a s)) + fun s => eval (mat w *ᵥ x) (b s)) = mat w *ᵥ ((fun s => eval x (a s)) + fun s => eval x (b s))
    rw [h1, h2, mulVec_add]⟩
  zero_mem' := ⟨fun i => isHomogeneous_zero _ _ _, fun w x => by
    simp only [Pi.zero_apply, map_zero]; exact (mulVec_zero _).symm⟩
  smul_mem' := fun r a ha => ⟨fun i => by
      rw [Pi.smul_apply, smul_eq_C_mul]; simpa using (isHomogeneous_C (Fin n) r).mul (ha.1 i), fun w x => by
    have h1 := ha.2 w x
    simp only [Pi.smul_apply, smul_eval]
    change (r • fun s => eval (mat w *ᵥ x) (a s)) = mat w *ᵥ (r • fun s => eval x (a s))
    rw [h1, mulVec_smul]⟩

/-- a system of degree `D`: an element of `𝒜` with the only zero `0` -/
def IsSystem (W : Subgroup (GL (Fin n) ℂ)) (D : ℕ) (T : Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  T ∈ EqMaps W D ∧ ∀ x, (∀ i, eval x (T i) = 0) → x = 0

/-- the reduced systems of degree `D`: the systems such that `1` is not an eigenvalue of the differential at a fixed point -/
def RedSys (W : Subgroup (GL (Fin n) ℂ)) (D : ℕ) : Set (EqMaps W D) :=
  {T | IsSystem W D T.1 ∧ ∀ x ∈ VT T.1, ∀ u : Fin n → ℂ, (Matrix.of fun i j => eval x (pderiv j (T.1 i))) *ᵥ u = u → u = 0}

variable {W : Subgroup (GL (Fin n) ℂ)} {D : ℕ}

/-- the condition on the eigenvalue `1` in the form of a determinant -/
theorem det_iff (T : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    (∀ u : Fin n → ℂ, (Matrix.of fun i j => eval x (pderiv j (T i))) *ᵥ u = u → u = 0) ↔ (Matrix.of fun i j => eval x (pderiv j (T i - X i))).det ≠ 0 := by
  have e : (Matrix.of fun i j => eval x (pderiv j (T i - X i))) = (Matrix.of fun i j => eval x (pderiv j (T i))) - 1 := by
    rw [GSTRONG.jac_eq]; ext i j; simp [Matrix.one_apply]
  rw [e, Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro h ⟨u, hu, h1⟩
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at h1
    exact hu (h u h1)
  · intro h u hu
    by_contra hne
    exact h ⟨u, hne, by rw [sub_mulVec, one_mulVec, hu, sub_self]⟩

/-- reduced systems are the good maps of the file Library.ComplexReflection.Groups -/
theorem mem_redSys (T : EqMaps W D) : T ∈ RedSys W D ↔ IsGoodMap W D T.1 :=
  ⟨fun h => ⟨T.2.1, h.1.2, T.2.2, fun x hx => (det_iff _ _).mp (h.2 x hx)⟩, fun h => ⟨⟨T.2, h.zero⟩, fun x hx => (det_iff _ _).mpr (h.simple x hx)⟩⟩

theorem good_iff_forms (hD : 2 ≤ D) (T : EqMaps W D) : T ∈ RedSys W D ↔ ∀ y, (∀ i, eval y (GSTRONG.GG D T.1 i) = 0) → y = 0 := by
  rw [mem_redSys, GSTRONG.good_iff hD T.2.1]
  constructor
  · intro h; exact ⟨h.zero, fun x hx => h.simple x (by rwa [GSTRONG.VT_eq] at hx)⟩
  · intro h; exact ⟨T.2.1, h.1, T.2.2, fun x hx => h.2 x (by rwa [GSTRONG.VT_eq])⟩

/-- **the reduced systems are a Zariski open subset of `𝒜`** (for each group `W` and each degree `D ≥ 2`) -/
theorem redSys_open (hD : 2 ≤ D) : GSTRONG.ZOpen (RedSys W D) := by
  have e : RedSys W D = {T | ∀ y, (∀ i, eval y (GSTRONG.GG D T.1 i) = 0) → y = 0} := Set.ext fun T => good_iff_forms hD T
  rw [e]
  refine GSTRONG.open_only_zero (fun i (T : EqMaps W D) => GSTRONG.GG D T.1 i) (GSTRONG.dg n D) (fun i T => GSTRONG.GG_hom (by omega) T.2.1 i) fun i => ?_
  have pr : ∀ i, GSTRONG.CP fun T : EqMaps W D => rename (some : Fin n → Option (Fin n)) (T.1 i) := fun i =>
    GSTRONG.CP.lin ((rename (R := ℂ) (some : Fin n → Option (Fin n))).toLinearMap.comp ((LinearMap.proj i).comp (EqMaps W D).subtype))
  have pd : ∀ i j, GSTRONG.CP fun T : EqMaps W D => rename (some : Fin n → Option (Fin n)) (pderiv j (T.1 i)) := fun i j =>
    GSTRONG.CP.lin ((rename (R := ℂ) (some : Fin n → Option (Fin n))).toLinearMap.comp ((pderiv j).toLinearMap.comp ((LinearMap.proj i).comp (EqMaps W D).subtype)))
  cases i with
  | some i => exact (pr i).sub (GSTRONG.CP.const _)
  | none => exact GSTRONG.CP.det fun i j => (pd i j).sub (GSTRONG.CP.const _)

/-! ### the line through two elements -/
/-- a polynomial function is a polynomial in the parameter of a line -/
theorem polyFun_line {E : Type*} [AddCommGroup E] [Module ℂ E] {f : E → ℂ} (hf : f ∈ GSTRONG.PolyFun E) (v w : E) :
    ∃ P : Polynomial ℂ, ∀ t : ℂ, f (v + t • w) = P.eval t := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨φ, rfl⟩ := hf
    exact ⟨Polynomial.C (φ v) + Polynomial.C (φ w) * Polynomial.X, fun t => by
      change φ (v + t • w) = _
      rw [map_add, map_smul, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_comm]⟩
  | algebraMap r => exact ⟨Polynomial.C r, fun t => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨P, hP⟩ := hf; obtain ⟨Q, hQ⟩ := hg
    exact ⟨P + Q, fun t => by rw [Pi.add_apply, hP, hQ, Polynomial.eval_add]⟩
  | mul f g _ _ hf hg =>
    obtain ⟨P, hP⟩ := hf; obtain ⟨Q, hQ⟩ := hg
    exact ⟨P * Q, fun t => by rw [Pi.mul_apply, hP, hQ, Polynomial.eval_mul]⟩

/-- on a line that contains a point of a Zariski open set all points but finitely many are in the set; so all points near `v` but not `v` -/
theorem line_open {E : Type*} [AddCommGroup E] [Module ℂ E] {U : Set E} (hU : GSTRONG.ZOpen U) {v w : E} (h1 : v + w ∈ U) :
    ∀ᶠ t : ℂ in 𝓝[≠] 0, v + t • w ∈ U := by
  obtain ⟨S, hS, rfl⟩ := hU
  obtain ⟨f, hf, h2⟩ := h1
  obtain ⟨P, hP⟩ := polyFun_line (hS f hf) v w
  have hP0 : P ≠ 0 := by
    rintro rfl
    apply h2
    have := hP 1
    rwa [one_smul, Polynomial.eval_zero] at this
  have h3 : ∀ᶠ t : ℂ in Filter.cofinite, P.eval t ≠ 0 := by
    rw [Filter.eventually_cofinite]
    refine (P.roots.toFinset.finite_toSet).subset fun t ht => ?_
    simp only [ne_eq, not_not, Set.mem_ofPred_eq] at ht
    simpa [hP0] using ht
  exact (h3.filter_mono (nhdsNE_le_cofinite (0 : ℂ))).mono fun t ht => ⟨f, hf, by rw [hP]; exact ht⟩

end PARKDEGEN

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module

open scoped Topology

namespace PARKDEGEN

/-- the inverse of a function with values in the units, on a finite set, is a polynomial in the function -/
theorem inv_poly {O X : Type*} [CommRing O] [Fintype X] (u : X → O) (hu : ∀ a, IsUnit (u a)) : ∃ Q : Polynomial O, ∀ a, Q.eval (u a) * u a = 1 := by
  classical
  choose w hw using fun a => (hu a).exists_left_inv
  let R : Polynomial O := ∏ a, (1 - Polynomial.C (w a) * Polynomial.X)
  have h0 : Polynomial.X ∣ 1 - R := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_one_zero, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    simp
  obtain ⟨Q, hQ⟩ := h0
  refine ⟨Q, fun a => ?_⟩
  have h1 : R.eval (u a) = 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [hw])
  have h2 := congrArg (Polynomial.eval (u a)) hQ
  rw [Polynomial.eval_sub, Polynomial.eval_one, h1, sub_zero, Polynomial.eval_mul, Polynomial.eval_X] at h2
  rw [h2, mul_comm]

/-- **points that come together**: `ξ a` are different points of `O^n`,
all over the point `v` of `ℂ^n`. The polynomials `F l` have at these points values divisible by an element `t` of the kernel (in the sense of `hF`).
`A` is a quotient of `ℂ[x]` such that the kernel is in the kernel of the localization of `ℂ[x]/(F)` at `v`. Then the number of the points is at most `dim A`. -/
theorem card_le_local {O X : Type} [CommRing O] [IsDomain O] [Fintype X] {n : ℕ} (ρ : O →+* ℂ) (j : ℂ →+* O) (hj : ∀ z, ρ (j z) = z)
    (hρ : ∀ x, ρ x ≠ 0 → IsUnit x) (ξ : X → Fin n → O) (hξ : Function.Injective ξ) (v : Fin n → ℂ) (hv : ∀ a i, ρ (ξ a i) = v i)
    (F G : Fin n → MvPolynomial (Fin n) ℂ) (t : O) (ht : ρ t = 0) (hF : ∀ a l, eval (ξ a) (map j (F l)) = t * eval (ξ a) (map j (G l)))
    {A : Type} [AddCommGroup A] [Module ℂ A] [Module.Finite ℂ A] (q : MvPolynomial (Fin n) ℂ →ₗ[ℂ] A) (hq : Function.Surjective q)
    (hker : ∀ p, q p = 0 → ∃ s, eval v s ≠ 0 ∧ s * p ∈ Ideal.span (Set.range F)) : Fintype.card X ≤ finrank ℂ A := by
  classical
  let ev : MvPolynomial (Fin n) O →ₐ[O] (X → O) := aeval fun i a => ξ a i
  have hev : ∀ P a, ev P a = eval (ξ a) P := fun P a => by
    have : ((Pi.evalAlgHom O (fun _ : X => O) a).comp ev) = aeval (ξ a) := by ext i; simp [ev]
    have h2 := DFunLike.congr_fun this P
    rw [aeval_eq_eval] at h2
    exact h2
  let Λ : Submodule O (X → O) := LinearMap.range ev.toLinearMap
  have hΛ : ∀ P, ev P ∈ Λ := fun P => ⟨P, rfl⟩
  have hfg : Λ.FG := by
    have h1 : (Algebra.adjoin O (Set.range fun (i : Fin n) (a : X) => ξ a i)).toSubmodule.FG :=
      fg_adjoin_of_finite (Set.finite_range _) fun x _ => (Algebra.IsIntegral.of_finite O (X → O)).isIntegral x
    rw [Algebra.adjoin_range_eq_range_aeval] at h1
    exact h1
  -- the residue of a value
  have hres : ∀ a (p : MvPolynomial (Fin n) ℂ), ρ (eval (ξ a) (map j p)) = eval v p := fun a p => by
    have : (ρ.comp (eval (ξ a))).comp (map j) = eval v := by
      refine MvPolynomial.ringHom_ext (fun z => ?_) fun i => ?_
      · simp [hj]
      · simp [hv]
    exact DFunLike.congr_fun this p
  let b := Module.finBasis ℂ A
  choose β hβ using fun k => hq (b k)
  let N : Submodule O (X → O) := Submodule.span O (Set.range fun k => ev (map j (β k)))
  let 𝔪 : Ideal O := RingHom.ker ρ
  have hjac : 𝔪 ≤ Ideal.jacobson ⊥ := fun x hx => by
    rw [Ideal.mem_jacobson_bot]
    intro y
    refine hρ _ ?_
    have : ρ x = 0 := hx
    rw [map_add, map_mul, this, zero_mul, zero_add, map_one]; exact one_ne_zero
  -- polynomials with complex coefficients
  have h1 : ∀ p : MvPolynomial (Fin n) ℂ, ev (map j p) ∈ N ⊔ 𝔪 • Λ := fun p => by
    let r := p - ∑ k, C (b.repr (q p) k) * β k
    have hr : q r = 0 := by
      simp only [r, map_sub, map_sum, ← smul_eq_C_mul, map_smul, hβ]
      rw [b.sum_repr, sub_self]
    obtain ⟨s, hs, hsr⟩ := hker r hr
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hsr
    obtain ⟨Q, hQ⟩ := inv_poly (fun a => eval (ξ a) (map j s)) fun a => hρ _ (by rw [hres]; exact hs)
    let H : MvPolynomial (Fin n) O := Polynomial.aeval (map j s) Q * ∑ l, map j (c l) * map j (G l)
    have hH : ev (map j r) = t • ev H := by
      funext a
      rw [Pi.smul_apply, hev, hev, smul_eq_mul]
      have e1 : eval (ξ a) (Polynomial.aeval (map j s) Q) = Q.eval (eval (ξ a) (map j s)) := by
        have := Polynomial.hom_eval₂ Q (algebraMap O (MvPolynomial (Fin n) O)) (eval (ξ a)) (map j s)
        rw [Polynomial.aeval_def, this]
        have e : (eval (ξ a)).comp (algebraMap O (MvPolynomial (Fin n) O)) = RingHom.id O := by ext x; simp [algebraMap_eq]
        rw [e]; rfl
      have e2 : eval (ξ a) (map j s) * eval (ξ a) (map j r) = t * ∑ l, eval (ξ a) (map j (c l)) * eval (ξ a) (map j (G l)) := by
        rw [← map_mul, ← map_mul, ← hc, map_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, map_mul, hF]; ring
      simp only [H, map_mul, map_sum, e1]
      calc _ = (Q.eval (eval (ξ a) (map j s)) * eval (ξ a) (map j s)) * eval (ξ a) (map j r) := by rw [hQ, one_mul]
        _ = _ := by rw [mul_assoc, e2]; ring
    have e3 : ev (map j p) = (∑ k, j (b.repr (q p) k) • ev (map j (β k))) + t • ev H := by
      rw [← hH, ← sub_eq_iff_eq_add', ]
      simp only [r, map_sub, map_sum, map_mul, map_C]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← algebraMap_eq, AlgHom.commutes, Algebra.smul_def]
    rw [e3]
    refine Submodule.add_mem_sup (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)) ?_
    exact Submodule.smul_mem_smul ht (hΛ H)
  -- all polynomials
  have h2 : Λ ≤ N ⊔ 𝔪 • Λ := by
    rintro _ ⟨P, rfl⟩
    change ev P ∈ _
    rw [P.as_sum, map_sum]
    refine Submodule.sum_mem _ fun s _ => ?_
    have e1 : ev (monomial s (P.coeff s)) = j (ρ (P.coeff s)) • ev (map j (monomial s 1)) + (P.coeff s - j (ρ (P.coeff s))) • ev (monomial s 1) := by
      rw [map_monomial, map_one, ← add_smul, add_sub_cancel, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
    rw [e1]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (h1 _)) (Submodule.mem_sup_right (Submodule.smul_mem_smul ?_ (hΛ _)))
    change ρ _ = 0
    rw [map_sub, hj, sub_self]
  have h3 : Λ ≤ N := Submodule.le_of_le_smul_of_le_jacobson_bot hfg hjac h2
  -- the points are separated by polynomials
  have h4 : ∀ a, ∃ L : MvPolynomial (Fin n) O, eval (ξ a) L ≠ 0 ∧ ∀ b, b ≠ a → eval (ξ b) L = 0 := fun a => by
    have : ∀ b : X, ∃ g : MvPolynomial (Fin n) O, b ≠ a → eval (ξ a) g ≠ 0 ∧ eval (ξ b) g = 0 := fun b => by
      by_cases hb : b = a
      · exact ⟨0, fun h => absurd hb h⟩
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp fun h => hb (hξ h)
        exact ⟨MvPolynomial.X i - C (ξ b i), fun _ => ⟨by simpa [sub_eq_zero] using Ne.symm hi, by simp⟩⟩
    choose g hg using this
    refine ⟨∏ b ∈ Finset.univ.erase a, g b, ?_, fun b hb => ?_⟩
    · rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun b hb => (hg b (Finset.ne_of_mem_erase hb)).1
    · rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩) (hg b hb).2
  choose L hL1 hL2 using h4
  have hli : LinearIndependent O fun a => ev (L a) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    have h5 := congrFun hc a
    rw [Finset.sum_apply, Finset.sum_eq_single a] at h5
    · rw [Pi.smul_apply, hev, smul_eq_mul, Pi.zero_apply] at h5
      exact (mul_eq_zero.mp h5).resolve_right (hL1 a)
    · intro b _ hb; rw [Pi.smul_apply, hev, hL2 b a (Ne.symm hb), smul_zero]
    · intro h; exact absurd (Finset.mem_univ a) h
  have h6 := linearIndependent_le_span_aux' _ hli (Set.range fun k => ev (map j (β k))) (by
    rintro _ ⟨a, rfl⟩; exact h3 (hΛ _))
  refine h6.trans ?_
  have h7 := Fintype.card_le_of_surjective _ (Set.rangeFactorization_surjective (f := fun k => ev (map j (β k))))
  simpa using h7

end PARKDEGEN

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

open scoped Topology

namespace PARKDEGEN

open ComplexParking (mat IsFinIrr IsCRG IsDuality IsRegFor IsEquiv IsGoodMap VT LPark Ract Rgen)

variable {n : ℕ}

/-! ### the multiplicity of a fixed point -/
/-- the denominators of the local ring at `v`: the classes, modulo the coordinates of `T - id`, of the polynomials that are not `0` at `v` -/
noncomputable def denom (T : Fin n → MvPolynomial (Fin n) ℂ) (v : Fin n → ℂ) : Submonoid (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal T) :=
  Submonoid.map (Ideal.Quotient.mk (PARKSTRONG.pideal T))
    { carrier := {p | eval v p ≠ 0}
      mul_mem' := fun {a b} ha hb => by
        change eval v (a * b) ≠ 0
        rw [map_mul]; exact mul_ne_zero ha hb
      one_mem' := by
        change eval v 1 ≠ 0
        rw [map_one]; exact one_ne_zero }

/-- **the multiplicity** of `v` as a solution of `T(v) = v`: the dimension of the local ring at `v` of the quotient of `ℂ[V]` by the coordinates of `T - id` -/
noncomputable def mult (T : Fin n → MvPolynomial (Fin n) ℂ) (v : Fin n → ℂ) : ℕ := finrank ℂ (Localization (denom T v))

/-- the evaluation of the quotient ring at a fixed point -/
noncomputable def evq (T : Fin n → MvPolynomial (Fin n) ℂ) (v : Fin n → ℂ) (hv : v ∈ VT T) : (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal T) →+* ℂ :=
  Ideal.Quotient.lift (PARKSTRONG.pideal T) (eval v) fun p hp => by
    have h : PARKSTRONG.pideal T ≤ RingHom.ker (eval v) := by
      unfold PARKSTRONG.pideal
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      change eval v (T i - X i) = 0
      rw [map_sub, eval_X, hv i, sub_self]
    exact h hp

theorem evq_mk (T : Fin n → MvPolynomial (Fin n) ℂ) (v : Fin n → ℂ) (hv : v ∈ VT T) (p : MvPolynomial (Fin n) ℂ) :
    evq T v hv (Ideal.Quotient.mk _ p) = eval v p := rfl

theorem evq_surj (T : Fin n → MvPolynomial (Fin n) ℂ) (v : Fin n → ℂ) (hv : v ∈ VT T) : Function.Surjective (evq T v hv) := fun z =>
  ⟨Ideal.Quotient.mk _ (C z), by rw [evq_mk, eval_C]⟩

/-- the maximal ideal of a fixed point in the quotient ring -/
noncomputable def mx (T : Fin n → MvPolynomial (Fin n) ℂ) (v : Fin n → ℂ) (hv : v ∈ VT T) : MaximalSpectrum (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal T) :=
  ⟨RingHom.ker (evq T v hv), RingHom.ker_isMaximal_of_surjective _ (evq_surj T v hv)⟩

theorem denom_eq (T : Fin n → MvPolynomial (Fin n) ℂ) (v : Fin n → ℂ) (hv : v ∈ VT T) : denom T v = (mx T v hv).asIdeal.primeCompl := by
  ext a
  constructor
  · rintro ⟨p, hp, rfl⟩ h
    exact hp h
  · intro h
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨p, fun h1 => h h1, rfl⟩

/-- the multiplicity is the dimension of the localization of the quotient ring at the maximal ideal of the fixed point -/
theorem mult_eq (T : Fin n → MvPolynomial (Fin n) ℂ) (v : Fin n → ℂ) (hv : v ∈ VT T) :
    mult T v = finrank ℂ (Localization.AtPrime (mx T v hv).asIdeal) := by
  unfold mult Localization.AtPrime
  rw [denom_eq T v hv]

theorem mx_inj (T : Fin n → MvPolynomial (Fin n) ℂ) {v v' : Fin n → ℂ} (hv : v ∈ VT T) (hv' : v' ∈ VT T) (h : mx T v hv = mx T v' hv') : v = v' := by
  funext i
  have h1 : Ideal.Quotient.mk (PARKSTRONG.pideal T) (X i - C (v i)) ∈ (mx T v hv).asIdeal := by
    change evq T v hv _ = 0
    rw [evq_mk]; simp
  rw [h] at h1
  have h2 : evq T v' hv' (Ideal.Quotient.mk _ (X i - C (v i))) = 0 := h1
  rw [evq_mk] at h2
  simp only [map_sub, eval_X, eval_C, sub_eq_zero] at h2
  exact h2.symm

/-- a finite-dimensional algebra is the product of its localizations at the maximal ideals; the dimensions add up -/
theorem sum_loc_eq (A : Type) [CommRing A] [Algebra ℂ A] [Module.Finite ℂ A] [Fintype (MaximalSpectrum A)] :
    ∑ m : MaximalSpectrum A, finrank ℂ (Localization.AtPrime m.asIdeal) = finrank ℂ A := by
  classical
  have : IsArtinianRing A := IsArtinianRing.of_finite ℂ A
  have h0 : ∀ m : MaximalSpectrum A, Module.Finite ℂ (Localization.AtPrime m.asIdeal) := fun m =>
    Module.Finite.of_surjective (IsScalarTower.toAlgHom ℂ A (Localization.AtPrime m.asIdeal)).toLinearMap
      (IsArtinianRing.localization_surjective m.asIdeal.primeCompl _)
  have hf : ∀ m : MaximalSpectrum A, Module.Free ℂ (Localization.AtPrime m.asIdeal) := fun m => Module.Free.of_divisionRing ℂ _
  have e : A ≃ₗ[ℂ] (∀ m : MaximalSpectrum A, Localization.AtPrime m.asIdeal) :=
    ((MaximalSpectrum.toPiLocalizationEquiv A).toLinearEquiv).restrictScalars ℂ
  rw [e.finrank_eq, Module.finrank_pi_fintype]

theorem sum_loc_le (A : Type) [CommRing A] [Algebra ℂ A] [Module.Finite ℂ A] (S : Finset (MaximalSpectrum A)) :
    ∑ m ∈ S, finrank ℂ (Localization.AtPrime m.asIdeal) ≤ finrank ℂ A := by
  have : IsArtinianRing A := IsArtinianRing.of_finite ℂ A
  have : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
  rw [← sum_loc_eq A]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- the multiplicities of different fixed points add up to at most the dimension of the quotient ring -/
theorem sum_mult_le (T : Fin n → MvPolynomial (Fin n) ℂ) [Module.Finite ℂ (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal T)] (Z : Finset (Fin n → ℂ))
    (hZ : ∀ v ∈ Z, v ∈ VT T) : ∑ v ∈ Z, mult T v ≤ finrank ℂ (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal T) := by
  classical
  let g : {v // v ∈ Z} → MaximalSpectrum (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal T) := fun v => mx T v.1 (hZ v.1 v.2)
  have hg : Set.InjOn g (Z.attach : Set {v // v ∈ Z}) := fun v _ v' _ h => Subtype.ext (mx_inj T (hZ v.1 v.2) (hZ v'.1 v'.2) h)
  have h1 : ∑ v ∈ Z, mult T v = ∑ m ∈ Z.attach.image g, finrank ℂ (Localization.AtPrime m.asIdeal) := by
    rw [Finset.sum_image hg, ← Finset.sum_attach]
    exact Finset.sum_congr rfl fun v _ => mult_eq T v.1 (hZ v.1 v.2)
  rw [h1]
  exact sum_loc_le (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal T) (Z.attach.image g)

/-- for `n` forms of degree `D ≥ 2` with the only common zero `0` the quotient of `ℂ[x]` by the `T i - x i` has the dimension `D ^ n` -/
theorem quot_finrank {D : ℕ} (hD : 2 ≤ D) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : ∀ i, (T i).IsHomogeneous D) (h0 : ∀ x, (∀ i, eval x (T i) = 0) → x = 0) :
    Module.Finite ℂ (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal T) ∧ finrank ℂ (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal T) = D ^ n := by
  have hD1 : 1 ≤ D := by omega
  have hreg : FCKOSZ.IsReg T := N3LAST.hsop_reg hD1 T hT h0
  -- the quotient by the forms
  let ρ : Unit →* Matrix (Fin n) (Fin n) ℝ := 1
  have hρ : ∀ g, ((ρ g⁻¹).map (algebraMap ℝ ℂ)) = 1 := fun g => by
    rw [show ρ g⁻¹ = 1 from rfl]; exact Matrix.map_one _ (map_zero _) (map_one _)
  have hact : ∀ g (p : MvPolynomial (Fin n) ℂ), FCKOSZ.pact ρ g p = p := fun g p => by
    unfold FCKOSZ.pact FCKOSZ.sub
    rw [hρ, FCKOSZ.comb_one, aeval_X_left]; rfl
  have hdual : FCKOSZ.IsDual ρ T := ⟨1, by rw [Matrix.det_one]; exact isUnit_one, fun g i => by rw [hact, hρ, FCKOSZ.comb_one, FCKOSZ.comb_one]⟩
  obtain ⟨hhigh, hs, hform⟩ := FCKOSZ.koszulP Unit n ρ D hD1 T hT hreg hdual
  have hhom : FCKOSZ.Homog (Ideal.span (Set.range T)) := by rw [← FCKOSZ.Jc_range]; exact FCKOSZ.homog_Jc hT n le_rfl
  have := N3LAST.quot_finite (Ideal.span (Set.range T)) hhom (n * (D - 1)) hhigh
  have h1 := N3LAST.trace_graded (Ideal.span (Set.range T)) hhom (n * (D - 1)) hhigh LinearMap.id (FCKOSZ.pact_graded ρ ()) (hs ()) (fun _ => 1)
    (fun d p _ => by rw [hact, one_smul]; rfl)
  have h2 := hform () 1 (one_pow _)
  have h3 : ((ρ ()).map (algebraMap ℝ ℂ) - (1 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) = 0 := by
    rw [show ρ () = 1 from rfl, Matrix.map_one _ (map_zero _) (map_one _), one_smul, sub_self]
  have h5 : finrank ℂ (LinearMap.ker (Matrix.toLin' (0 : Matrix (Fin n) (Fin n) ℂ))) = n := by
    rw [LinearEquiv.map_zero, LinearMap.ker_zero, finrank_top, Module.finrank_fin_fun]
  rw [h3, h5, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, show ρ () = 1 from rfl, Matrix.det_one] at h2
  simp only [one_pow, mul_one, one_mul, Complex.ofReal_one] at h1 h2
  rw [LinearMap.trace_id, h2] at h1
  have h4 : finrank ℂ (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range T)) = D ^ n := by exact_mod_cast h1
  -- the deformation by the coordinates
  obtain ⟨f1, f2⟩ := N3LAST.deform_finrank (g := fun i => T i - X i) hT hreg (fun i => ⟨-X i, sub_eq_add_neg _ _, by rw [totalDegree_neg, totalDegree_X]; omega⟩) hD1 h0
  exact ⟨f1, f2.trans h4⟩

/-! ### bounded fixed points -/
/-- the fixed points of the maps `T + t (T' - T)`, `t` near `0`, are in one ball -/
theorem bounded {D : ℕ} (hD : 2 ≤ D) {T T' : Fin n → MvPolynomial (Fin n) ℂ} (hT : ∀ i, (T i).IsHomogeneous D) (hT' : ∀ i, (T' i).IsHomogeneous D)
    (h0 : ∀ x, (∀ i, eval x (T i) = 0) → x = 0) :
    ∃ R : ℝ, ∀ᶠ t : ℂ in 𝓝 0, ∀ x, (∀ i, eval x (T i) + t * (eval x (T' i) - eval x (T i)) = x i) → ‖x‖ ≤ R := by
  let N : (Fin n → ℂ) → Fin n → ℂ := fun x i => eval x (T i)
  let N' : (Fin n → ℂ) → Fin n → ℂ := fun x i => eval x (T' i) - eval x (T i)
  have hN : Continuous N := continuous_pi fun i => MvPolynomial.continuous_eval (T i)
  have hN' : Continuous N' := continuous_pi fun i => (MvPolynomial.continuous_eval (T' i)).sub (MvPolynomial.continuous_eval (T i))
  have hK : IsCompact (Metric.sphere (0 : Fin n → ℂ) 1) := isCompact_sphere 0 1
  obtain ⟨κ, hκ, h1⟩ : ∃ κ : ℝ, 0 < κ ∧ ∀ y ∈ Metric.sphere (0 : Fin n → ℂ) 1, κ ≤ ‖N y‖ := by
    rcases (Metric.sphere (0 : Fin n → ℂ) 1).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun y hy => by rw [he] at hy; exact absurd hy (Set.notMem_empty y)⟩
    · obtain ⟨y0, hy0, hmin⟩ := hK.exists_isMinOn hne hN.norm.continuousOn
      refine ⟨‖N y0‖, norm_pos_iff.mpr fun h => ?_, fun y hy => hmin hy⟩
      have : y0 = 0 := h0 y0 fun i => congrFun h i
      rw [this] at hy0; simp at hy0
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hN'.continuousOn
  refine ⟨max 1 (2 / κ), ?_⟩
  have h2 : ∀ᶠ t : ℂ in 𝓝 0, ‖t‖ * |B| < κ / 2 := by
    have : Filter.Tendsto (fun t : ℂ => ‖t‖ * |B|) (𝓝 0) (𝓝 (‖(0 : ℂ)‖ * |B|)) := (continuous_norm.mul continuous_const).tendsto 0
    rw [norm_zero, zero_mul] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  refine h2.mono fun t ht x hx => ?_
  by_cases hx0 : x = 0
  · rw [hx0, norm_zero]; positivity
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hc : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  let y : Fin n → ℂ := (‖x‖ : ℂ)⁻¹ • x
  have hy : y ∈ Metric.sphere (0 : Fin n → ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hp.ne']
  have hxy : x = (‖x‖ : ℂ) • y := by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  have h3 : x = (‖x‖ : ℂ) ^ D • (N y + t • N' y) := by
    funext i
    have e1 := NCL.Dat.hom_eval (hT i) (‖x‖ : ℂ) y
    have e2 := NCL.Dat.hom_eval (hT' i) (‖x‖ : ℂ) y
    rw [← hxy] at e1 e2
    rw [← hx i, e1, e2]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, N, N']; ring
  have h4 : κ / 2 ≤ ‖N y + t • N' y‖ := by
    have e1 := h1 y hy
    have e2 : ‖t • N' y‖ ≤ ‖t‖ * |B| := by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left ((hB y hy).trans (le_abs_self B)) (norm_nonneg t)
    have e3 := norm_sub_le_norm_add (N y) (t • N' y)
    linarith
  have h5 : ‖x‖ = ‖x‖ ^ D * ‖N y + t • N' y‖ := by
    conv_lhs => rw [h3]
    rw [norm_smul, norm_pow, Complex.norm_real, norm_norm]
  by_contra hcon
  rw [not_le, max_lt_iff] at hcon
  obtain ⟨c1, c2⟩ := hcon
  have h6 : ‖x‖ * ‖x‖ ≤ ‖x‖ ^ D := by
    rw [← pow_two]; exact pow_le_pow_right₀ c1.le hD
  have h7 : ‖x‖ * ‖x‖ * (κ / 2) ≤ ‖x‖ := by
    conv_rhs => rw [h5]
    exact mul_le_mul h6 h4 (by positivity) (by positivity)
  have h8 : ‖x‖ * (κ / 2) ≤ 1 := by
    have : ‖x‖ * (‖x‖ * (κ / 2)) ≤ ‖x‖ * 1 := by rw [mul_one, ← mul_assoc]; exact h7
    exact le_of_mul_le_mul_left this hp
  rw [div_lt_iff₀ hκ] at c2
  linarith

end PARKDEGEN

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

open scoped Topology

namespace PARKDEGEN

open ComplexParking (mat IsFinIrr IsCRG IsDuality IsRegFor IsEquiv IsGoodMap VT LPark Ract Rgen)

section germs

variable {ι : Type} (U : Ultrafilter ι)

/-- the germs along `U` of the functions that have a limit along `U` -/
def Cv : Subring (Filter.Germ (U : Filter ι) ℂ) where
  carrier := {x | ∃ (g : ι → ℂ) (z : ℂ), Filter.Tendsto g U (𝓝 z) ∧ (g : Filter.Germ (U : Filter ι) ℂ) = x}
  mul_mem' := by rintro _ _ ⟨g, z, h, rfl⟩ ⟨g', z', h', rfl⟩; exact ⟨g * g', z * z', h.mul h', rfl⟩
  one_mem' := ⟨1, 1, tendsto_const_nhds, rfl⟩
  add_mem' := by rintro _ _ ⟨g, z, h, rfl⟩ ⟨g', z', h', rfl⟩; exact ⟨g + g', z + z', h.add h', rfl⟩
  zero_mem' := ⟨0, 0, tendsto_const_nhds, rfl⟩
  neg_mem' := by rintro _ ⟨g, z, h, rfl⟩; exact ⟨-g, -z, h.neg, rfl⟩

/-- the limit -/
noncomputable def limv (x : Cv U) : ℂ := x.2.choose_spec.choose

theorem limv_spec (x : Cv U) : ∃ g : ι → ℂ, Filter.Tendsto g U (𝓝 (limv U x)) ∧ (g : Filter.Germ (U : Filter ι) ℂ) = x.1 := ⟨_, x.2.choose_spec.choose_spec⟩

theorem limv_eq {x : Cv U} {g : ι → ℂ} {z : ℂ} (h : Filter.Tendsto g U (𝓝 z)) (hx : (g : Filter.Germ (U : Filter ι) ℂ) = x.1) : limv U x = z := by
  obtain ⟨g', h1, h2⟩ := limv_spec U x
  have h3 : g' =ᶠ[(U : Filter ι)] g := Filter.Germ.coe_eq.mp (h2.trans hx.symm)
  exact tendsto_nhds_unique (h1.congr' h3) h

/-- the limit as a map of rings -/
noncomputable def limHom : Cv U →+* ℂ where
  toFun := limv U
  map_one' := limv_eq U (g := 1) tendsto_const_nhds rfl
  map_zero' := limv_eq U (g := 0) tendsto_const_nhds rfl
  map_mul' x y := by
    obtain ⟨g, h1, h2⟩ := limv_spec U x
    obtain ⟨g', h1', h2'⟩ := limv_spec U y
    exact limv_eq U (h1.mul h1') (by rw [Subring.coe_mul, ← h2, ← h2']; rfl)
  map_add' x y := by
    obtain ⟨g, h1, h2⟩ := limv_spec U x
    obtain ⟨g', h1', h2'⟩ := limv_spec U y
    exact limv_eq U (h1.add h1') (by rw [Subring.coe_add, ← h2, ← h2']; rfl)

/-- the germ of a function with a limit -/
def gm (g : ι → ℂ) (z : ℂ) (h : Filter.Tendsto g U (𝓝 z)) : Cv U := ⟨(g : Filter.Germ (U : Filter ι) ℂ), g, z, h, rfl⟩

theorem lim_gm (g : ι → ℂ) (z : ℂ) (h : Filter.Tendsto g U (𝓝 z)) : limHom U (gm U g z h) = z := limv_eq U h rfl

/-- the constants -/
def cst : ℂ →+* Cv U where
  toFun z := gm U (fun _ => z) z tendsto_const_nhds
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem isUnit_of_lim {x : Cv U} (hx : limHom U x ≠ 0) : IsUnit x := by
  obtain ⟨g, h1, h2⟩ := limv_spec U x
  have h3 : Filter.Tendsto (fun t => (g t)⁻¹) U (𝓝 (limv U x)⁻¹) := h1.inv₀ hx
  refine IsUnit.of_mul_eq_one (gm U (fun t => (g t)⁻¹) _ h3) (Subtype.ext ?_)
  rw [Subring.coe_mul, ← h2]
  change ((g * fun t => (g t)⁻¹ : ι → ℂ) : Filter.Germ (U : Filter ι) ℂ) = ((1 : ι → ℂ) : Filter.Germ (U : Filter ι) ℂ)
  rw [Filter.Germ.coe_eq]
  exact (h1.eventually_ne hx).mono fun t ht => mul_inv_cancel₀ ht

/-- the value of a polynomial with constant coefficients at a point with coordinates in the ring of germs -/
theorem eval_gm {n : ℕ} (g : Fin n → ι → ℂ) (z : Fin n → ℂ) (h : ∀ i, Filter.Tendsto (g i) U (𝓝 (z i))) (p : MvPolynomial (Fin n) ℂ) :
    ((eval (fun i => gm U (g i) (z i) (h i)) (map (cst U) p) : Cv U) : Filter.Germ (U : Filter ι) ℂ) = ((fun t => eval (fun i => g i t) p : ι → ℂ) : Filter.Germ (U : Filter ι) ℂ) := by
  have key : ((Cv U).subtype.comp (eval fun i => gm U (g i) (z i) (h i))).comp (map (cst U)) =
      (Filter.Germ.coeRingHom (U : Filter ι)).comp (RingHom.pi fun t => eval fun i => g i t) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
    · simp only [RingHom.comp_apply, map_C, eval_C]
      change _ = ((fun t => eval (fun i => g i t) (C c) : ι → ℂ) : Filter.Germ (U : Filter ι) ℂ)
      simp only [eval_C]; rfl
    · simp only [RingHom.comp_apply, map_X, eval_X]
      change _ = ((fun t => eval (fun i => g i t) (X i) : ι → ℂ) : Filter.Germ (U : Filter ι) ℂ)
      simp only [eval_X]; rfl
  exact DFunLike.congr_fun key p

end germs

variable {n : ℕ}

/-- **the number of the fixed points of `T + t (T' - T)` that go to `v` for `t → 0` is at most the multiplicity of `v`** -/
theorem fibre_le (T T' : Fin n → MvPolynomial (Fin n) ℂ) (v : Fin n → ℂ) [Module.Finite ℂ (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal T)]
    {Y : Type} [Fintype Y] (U : Ultrafilter ℂ) (hU : Filter.Tendsto (fun t : ℂ => t) U (𝓝 0)) (f : ℂ → Y → Fin n → ℂ)
    (hf : ∀ᶠ t in (U : Filter ℂ), Function.Injective (f t) ∧ ∀ a i, eval (f t a) (T i) + t * (eval (f t a) (T' i) - eval (f t a) (T i)) = f t a i)
    (hlim : ∀ a, Filter.Tendsto (fun t => f t a) U (𝓝 v)) : Fintype.card Y ≤ mult T v := by
  have hlim' : ∀ a i, Filter.Tendsto (fun t => f t a i) U (𝓝 (v i)) := fun a i => ((continuous_apply i).tendsto v).comp (hlim a)
  have : IsArtinianRing (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal T) := IsArtinianRing.of_finite ℂ _
  let q0 := (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal T) (Localization (denom T v))).toLinearMap
  have hq0 : Function.Surjective q0 := IsArtinianRing.localization_surjective (denom T v) (Localization (denom T v))
  have : Module.Finite ℂ (Localization (denom T v)) := Module.Finite.of_surjective q0 hq0
  refine card_le_local (O := Cv U) (limHom U) (cst U) (fun z => lim_gm U (fun _ => z) z tendsto_const_nhds) (fun x hx => isUnit_of_lim U hx)
    (fun a i => gm U (fun t => f t a i) (v i) (hlim' a i)) (fun a b hab => ?_) v (fun a i => lim_gm U _ _ _)
    (fun l => T l - X l) (fun l => T l - T' l) (gm U (fun t => t) 0 hU) (lim_gm U _ _ _) (fun a l => Subtype.ext ?_)
    (q0 ∘ₗ (Ideal.Quotient.mkₐ ℂ (PARKSTRONG.pideal T)).toLinearMap) (hq0.comp Ideal.Quotient.mk_surjective) (fun p hp => ?_)
  · have h1 : ∀ᶠ t in (U : Filter ℂ), ∀ i, f t a i = f t b i := by
      rw [Filter.eventually_all]
      intro i
      exact Filter.Germ.coe_eq.mp (congrArg Subtype.val (congrFun hab i))
    obtain ⟨t, h2, h3⟩ := (h1.and hf).exists
    exact h3.1 (funext h2)
  · rw [Subring.coe_mul, eval_gm U (fun i t => f t a i) v (hlim' a), eval_gm U (fun i t => f t a i) v (hlim' a)]
    change _ = ((fun t => t * eval (fun i => f t a i) (T l - T' l) : ℂ → ℂ) : Filter.Germ (U : Filter ℂ) ℂ)
    rw [Filter.Germ.coe_eq]
    refine hf.mono fun t ht => ?_
    have h1 := ht.2 a l
    change eval (f t a) (T l - X l) = t * eval (f t a) (T l - T' l)
    rw [map_sub, map_sub, eval_X, ← h1]; ring
  · have h1 : algebraMap (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal T) (Localization (denom T v)) (Ideal.Quotient.mk _ p) = 0 := hp
    obtain ⟨⟨_, s, hs, rfl⟩, h2⟩ := (IsLocalization.map_eq_zero_iff (denom T v) (Localization (denom T v)) _).mp h1
    refine ⟨s, hs, ?_⟩
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at h2
    exact h2

theorem mult_pos {T : Fin n → MvPolynomial (Fin n) ℂ} [Module.Finite ℂ (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal T)] {v : Fin n → ℂ} (hv : v ∈ VT T) :
    0 < mult T v := by
  have : IsArtinianRing (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal T) := IsArtinianRing.of_finite ℂ _
  rw [mult_eq T v hv]
  have : Module.Finite ℂ (Localization.AtPrime (mx T v hv).asIdeal) :=
    Module.Finite.of_surjective (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal T) (Localization.AtPrime (mx T v hv).asIdeal)).toLinearMap
      (IsArtinianRing.localization_surjective (mx T v hv).asIdeal.primeCompl _)
  have : Nontrivial (Localization.AtPrime (mx T v hv).asIdeal) := inferInstance
  exact Module.finrank_pos (R := ℂ) (M := Localization.AtPrime (mx T v hv).asIdeal)

/-- **the limit map.** `T` and `T'` are given by forms of degree `D ≥ 2`, and `T` has the only zero `0`. `P` is a set with `D ^ n` elements and with maps `op k`.
For each `t ≠ 0` near `0` the set `P` with these maps is isomorphic to the set of the fixed points of `T + t (T' - T)` with the linear maps `M k`.
Then there is a map from `P` to the fixed points of `T` that commutes with these maps, and its fibre over `v` has `mult T v` elements. -/
theorem limit_map {α κ : Type} (P : Set α) (op : κ → α → α) (M : κ → Matrix (Fin n) (Fin n) ℂ) {D : ℕ} (hD : 2 ≤ D) {T T' : Fin n → MvPolynomial (Fin n) ℂ}
    (hT : ∀ i, (T i).IsHomogeneous D) (hT' : ∀ i, (T' i).IsHomogeneous D) (h0 : ∀ x, (∀ i, eval x (T i) = 0) → x = 0) (hop : ∀ k, ∀ a ∈ P, op k a ∈ P)
    (hcard : P.ncard = D ^ n)
    (hgood : ∀ᶠ t : ℂ in 𝓝[≠] 0, ∃ f : α → Fin n → ℂ, Set.BijOn f P {x | ∀ i, eval x (T i) + t * (eval x (T' i) - eval x (T i)) = x i} ∧
      ∀ k, ∀ a ∈ P, f (op k a) = M k *ᵥ f a) :
    ∃ Φ : α → Fin n → ℂ, (∀ a ∈ P, Φ a ∈ VT T) ∧ (∀ k, ∀ a ∈ P, Φ (op k a) = M k *ᵥ Φ a) ∧
      ∀ v ∈ VT T, {a | a ∈ P ∧ Φ a = v}.ncard = mult T v := by
  classical
  have hPfin : P.Finite := Set.finite_of_ncard_pos (by rw [hcard]; positivity)
  obtain ⟨hfin, hdim⟩ := quot_finrank hD hT h0
  let U : Ultrafilter ℂ := Ultrafilter.of (𝓝[≠] (0 : ℂ))
  have hU1 : (U : Filter ℂ) ≤ 𝓝[≠] 0 := Ultrafilter.of_le _
  have hU0 : (U : Filter ℂ) ≤ 𝓝 0 := hU1.trans nhdsWithin_le_nhds
  have hU : Filter.Tendsto (fun t : ℂ => t) U (𝓝 0) := hU0
  let f : ℂ → α → Fin n → ℂ := fun t => if h : ∃ f : α → Fin n → ℂ, Set.BijOn f P {x | ∀ i, eval x (T i) + t * (eval x (T' i) - eval x (T i)) = x i} ∧
      ∀ k, ∀ a ∈ P, f (op k a) = M k *ᵥ f a then h.choose else fun _ => 0
  have hf : ∀ᶠ t in (U : Filter ℂ), Set.BijOn (f t) P {x | ∀ i, eval x (T i) + t * (eval x (T' i) - eval x (T i)) = x i} ∧ ∀ k, ∀ a ∈ P, f t (op k a) = M k *ᵥ f t a :=
    (hgood.filter_mono hU1).mono fun t ht => by simp only [f, dite_eq_left ht]; exact ht.choose_spec
  obtain ⟨R, hR⟩ := bounded hD hT hT' h0
  have hlim : ∀ a, ∃ z : Fin n → ℂ, a ∈ P → Filter.Tendsto (fun t => f t a) U (𝓝 z) := fun a => by
    by_cases ha : a ∈ P
    · have h1 : ∀ᶠ t in (U : Filter ℂ), f t a ∈ Metric.closedBall (0 : Fin n → ℂ) R := (hf.and (hR.filter_mono hU0)).mono fun t ht => by
        rw [mem_closedBall_zero_iff]; exact ht.2 _ (ht.1.1.1 ha)
      obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0 : Fin n → ℂ) R).ultrafilter_le_nhds (U.map fun t => f t a) (Filter.le_principal_iff.mpr h1)
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose Φ hΦ using hlim
  have hVT : ∀ a ∈ P, Φ a ∈ VT T := fun a ha i => by
    have h1 : Filter.Tendsto (fun t => eval (f t a) (T i) + t * (eval (f t a) (T' i) - eval (f t a) (T i))) U
        (𝓝 (eval (Φ a) (T i) + 0 * (eval (Φ a) (T' i) - eval (Φ a) (T i)))) := by
      have e1 := ((MvPolynomial.continuous_eval (T i)).tendsto _).comp (hΦ a ha)
      have e2 := ((MvPolynomial.continuous_eval (T' i)).tendsto _).comp (hΦ a ha)
      exact e1.add (hU.mul (e2.sub e1))
    have h2 : Filter.Tendsto (fun t => f t a i) U (𝓝 (Φ a i)) := ((continuous_apply i).tendsto _).comp (hΦ a ha)
    have h3 := tendsto_nhds_unique (h1.congr' (hf.mono fun t ht => ht.1.1 ha i)) h2
    rwa [zero_mul, add_zero] at h3
  refine ⟨Φ, hVT, fun k a ha => ?_, ?_⟩
  · have h1 := hΦ _ (hop k a ha)
    have h2 : Filter.Tendsto (fun t => M k *ᵥ f t a) U (𝓝 (M k *ᵥ Φ a)) :=
      ((Continuous.matrix_mulVec continuous_const continuous_id).tendsto (Φ a)).comp (hΦ a ha)
    exact tendsto_nhds_unique (h1.congr' (hf.mono fun t ht => ht.2 k a ha)) h2
  -- the count
  have hZfin : (VT T).Finite := by
    refine (NRK1.fix_finite hD T hT h0).subset fun x hx i => ?_
    rw [map_sub, eval_X, hx i, sub_self]
  let S := hPfin.toFinset
  let Z := hZfin.toFinset
  let cc : (Fin n → ℂ) → ℕ := fun v => (S.filter fun a => Φ a = v).card
  have h1 : ∀ v ∈ Z, cc v ≤ mult T v := fun v _ => by
    have h2 : Fintype.card {a // a ∈ S.filter fun a => Φ a = v} ≤ mult T v := by
      refine fibre_le T T' v U hU (fun t a => f t a.1) (hf.mono fun t ht => ⟨fun a b hab => ?_, fun a i => ?_⟩) fun a => ?_
      · have ha := hPfin.mem_toFinset.mp (Finset.mem_filter.mp a.2).1
        have hb := hPfin.mem_toFinset.mp (Finset.mem_filter.mp b.2).1
        exact Subtype.ext (ht.1.2.1 ha hb hab)
      · exact ht.1.1 (hPfin.mem_toFinset.mp (Finset.mem_filter.mp a.2).1) i
      · have h3 := hΦ a.1 (hPfin.mem_toFinset.mp (Finset.mem_filter.mp a.2).1)
        rwa [(Finset.mem_filter.mp a.2).2] at h3
    rwa [Fintype.card_coe] at h2
  have h2 : ∑ v ∈ Z, cc v = D ^ n := by
    rw [← hcard, Set.ncard_eq_toFinset_card _ hPfin]
    exact (Finset.card_eq_sum_card_fiberwise fun a ha => hZfin.mem_toFinset.mpr (hVT a (hPfin.mem_toFinset.mp ha))).symm
  have h3 : ∑ v ∈ Z, mult T v ≤ D ^ n := by
    rw [← hdim]; exact sum_mult_le T Z fun v hv => hZfin.mem_toFinset.mp hv
  have h4 := (Finset.sum_eq_sum_iff_of_le h1).mp (le_antisymm (Finset.sum_le_sum h1) (h2 ▸ h3))
  intro v hv
  rw [← h4 v (hZfin.mem_toFinset.mpr hv)]
  have e : {a | a ∈ P ∧ Φ a = v} = ((S.filter fun a => Φ a = v : Finset α) : Set α) := by
    ext a; simp [S]
  rw [e, Set.ncard_coe_finset]

end PARKDEGEN

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

open scoped Topology

namespace PARKDEGEN

open ComplexParking (mat IsFinIrr IsCRG IsDuality IsRegFor IsEquiv IsGoodMap VT LPark Ract Rgen)

variable {n : ℕ}

/-- the inverse of a bijection that carries `M k` to `op k` carries `op k` to `M k` -/
theorem inv_equivariant {α β κ : Type} [Nonempty α] {A : Set α} {B : Set β} {Φ : α → β} (h : Set.BijOn Φ A B) (M : κ → α → α) (op : κ → β → β)
    (hM : ∀ k, ∀ x ∈ A, M k x ∈ A ∧ Φ (M k x) = op k (Φ x)) :
    Set.BijOn (Function.invFunOn Φ A) B A ∧ ∀ k, ∀ b ∈ B, op k b ∈ B ∧ Function.invFunOn Φ A (op k b) = M k (Function.invFunOn Φ A b) := by
  have h1 : ∀ x ∈ A, Function.invFunOn Φ A (Φ x) = x := fun x hx => h.2.1.leftInvOn_invFunOn hx
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro b hb; obtain ⟨x, hx, rfl⟩ := h.2.2 hb; rw [h1 x hx]; exact hx
  · intro b hb b' hb' e
    obtain ⟨x, hx, rfl⟩ := h.2.2 hb; obtain ⟨x', hx', rfl⟩ := h.2.2 hb'
    rw [h1 x hx, h1 x' hx'] at e; rw [e]
  · intro x hx; exact ⟨Φ x, h.1 hx, h1 x hx⟩
  · intro k b hb
    obtain ⟨x, hx, rfl⟩ := h.2.2 hb
    obtain ⟨e1, e2⟩ := hM k x hx
    exact ⟨e2 ▸ h.1 e1, by rw [← e2, h1 _ e1, h1 x hx]⟩

/-- the fixed points of the map `T + t (T' - T)` in two forms -/
theorem line_VT (T T' : Fin n → MvPolynomial (Fin n) ℂ) (t : ℂ) : VT (T + t • (T' - T)) = {x | ∀ i, eval x (T i) + t * (eval x (T' i) - eval x (T i)) = x i} := by
  ext x
  refine forall_congr' fun i => ?_
  rw [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, map_add, smul_eval, map_sub]

/-- **the limit map for a family.** `E` is a space of tuples of forms of degree `D ≥ 2`, `R` a Zariski open subset of `E` that contains a member `T'`. Each member of `R` has the only zero `0`
and only simple fixed points, and its fixed points are isomorphic to `P`. Then for each `T` in `E` with the only zero `0` there is a map from `P` onto the fixed points of `T` that commutes
with the operations, and its fibre over `v` has `mult T v` elements. -/
theorem limit_family {α κ : Type} (P : Set α) (op : κ → α → α) (M : κ → Matrix (Fin n) (Fin n) ℂ) {D : ℕ} (hD : 2 ≤ D) (E : Submodule ℂ (Fin n → MvPolynomial (Fin n) ℂ))
    (hE : ∀ S ∈ E, ∀ i, (S i).IsHomogeneous D) {R : Set E} (hR : GSTRONG.ZOpen R)
    (hR1 : ∀ S ∈ R, (∀ x, (∀ i, eval x (S.1 i) = 0) → x = 0) ∧ ∀ x ∈ VT S.1, (Matrix.of fun i j => eval x (pderiv j (S.1 i - X i))).det ≠ 0)
    (hpark : ∀ S ∈ R, ∃ Ψ : (Fin n → ℂ) → α, Set.BijOn Ψ (VT S.1) P ∧ ∀ k, ∀ x ∈ VT S.1, M k *ᵥ x ∈ VT S.1 ∧ Ψ (M k *ᵥ x) = op k (Ψ x))
    {T' : E} (hT' : T' ∈ R) (T : E) (h0 : ∀ x, (∀ i, eval x (T.1 i) = 0) → x = 0) :
    ∃ Φ : α → Fin n → ℂ, Set.MapsTo Φ P (VT T.1) ∧ Set.SurjOn Φ P (VT T.1) ∧ (∀ k, ∀ a ∈ P, Φ (op k a) = M k *ᵥ Φ a) ∧
      ∀ v ∈ VT T.1, {a | a ∈ P ∧ Φ a = v}.ncard = mult T.1 v := by
  have hopen := line_open hR (v := T) (w := T' - T) (by rw [add_sub_cancel]; exact hT')
  obtain ⟨Ψ, hΨ, hΨ2⟩ := hpark T' hT'
  have hcard : P.ncard = D ^ n := by
    have h := NCBez.bez T'.1 D hD (hE _ T'.2) (hR1 T' hT').1 fun x hx => (hR1 T' hT').2 x hx
    rw [Fintype.card_fin] at h
    rw [← h, ← hΨ.image_eq]; exact hΨ.2.1.ncard_image
  obtain ⟨-, hop⟩ := inv_equivariant hΨ (fun k x => M k *ᵥ x) op hΨ2
  obtain ⟨Φ, h1, h2, h3⟩ := limit_map P op M hD (hE _ T.2) (hE _ T'.2) h0 (fun k a ha => (hop k a ha).1) hcard
    (hopen.mono fun t ht => by
      obtain ⟨Ψ, e1, e2⟩ := hpark _ ht
      obtain ⟨f1, f2⟩ := inv_equivariant e1 (fun k x => M k *ᵥ x) op e2
      refine ⟨_, ?_, fun k a ha => (f2 k a ha).2⟩
      rw [← line_VT]; exact f1)
  refine ⟨Φ, h1, fun v hv => ?_, h2, h3⟩
  have := (quot_finrank hD (hE _ T.2) h0).1
  have h4 := mult_pos hv
  rw [← h3 v hv] at h4
  obtain ⟨a, ha, h5⟩ := Set.nonempty_of_ncard_ne_zero h4.ne'
  exact ⟨a, ha, h5⟩

section complex

variable {W : Subgroup (GL (Fin n) ℂ)}

theorem deg_two {h : ℕ} (hh : 1 ≤ h) (m : ℕ) : 2 ≤ (m + 1) * h + 1 := by
  have := Nat.mul_le_mul (show 1 ≤ m + 1 by omega) hh; omega

/-- **THEOREM 7.6.** `W` finite and irreducible with the duality (D), `k = m + 1 ≥ 1`. The reduced systems of degree `k h + 1` are a non-empty Zariski open subset of the
space of the equivariant maps. -/
theorem generic (hW : IsFinIrr W) {h : ℕ} (hh : 1 ≤ h) (hD : IsDuality W h) (m : ℕ) :
    GSTRONG.ZOpen (RedSys W ((m + 1) * h + 1)) ∧ (RedSys W ((m + 1) * h + 1)).Nonempty := by
  refine ⟨redSys_open (deg_two hh m), ?_⟩
  have hN : (m + 1) * h ≠ 0 := by positivity
  have hω := Complex.isPrimitiveRoot_exp ((m + 1) * h) hN
  obtain ⟨c, hc⟩ := ComplexParking.exists_regular hW hD ((hω.pow (by positivity) rfl : IsPrimitiveRoot (_ ^ (m + 1)) h).inv)
  obtain ⟨T, hT⟩ := ComplexParking.good_exists hW hh hD m hω hc
  exact ⟨⟨T, hT.hom, hT.equiv⟩, (mem_redSys _).mpr hT⟩

/-- the operations on the parking functions and the linear maps on `V`: the elements of `W`, and the generator of the cyclic group -/
noncomputable def lin (ω : ℂ) : Option W → Matrix (Fin n) (Fin n) ℂ
  | some w => mat w
  | none => ω • 1

/-- the operations on the parking functions -/
def ops (c : W) (m : ℕ) : Option W → Set W × (Fin (m + 2) → W) → Set W × (Fin (m + 2) → W)
  | some w => Ract w
  | none => Rgen c

/-- **THEOREM 7.7.** `W` finite and irreducible with the duality (D), `k = m + 1 ≥ 1`, `ω` a primitive root of unity of order `k h`, `c` with a regular eigenvector of the eigenvalue `ω^(-k)`.
For every system `T` of degree `k h + 1` there is a map `Φ` from the parking functions onto the fixed points of `T` that commutes with `W`, carries the generator `g` to the
multiplication by `ω`, and has a fibre with `mult T v` elements over each fixed point `v`. -/
theorem every_system (hW : IsFinIrr W) {h : ℕ} (hh : 1 ≤ h) (hD : IsDuality W h) (m : ℕ) {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * h)) {c : W}
    (hc : IsRegFor W c (ω ^ (m + 1))⁻¹) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : IsSystem W ((m + 1) * h + 1) T) :
    ∃ Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ, Set.MapsTo Φ (LPark c (m + 1)) (VT T) ∧ Set.SurjOn Φ (LPark c (m + 1)) (VT T) ∧
      (∀ w : W, ∀ a ∈ LPark c (m + 1), Φ (Ract w a) = mat w *ᵥ Φ a) ∧ (∀ a ∈ LPark c (m + 1), Φ (Rgen c a) = ω • Φ a) ∧
      ∀ v ∈ VT T, {a | a ∈ LPark c (m + 1) ∧ Φ a = v}.ncard = mult T v := by
  obtain ⟨T', hT'⟩ := ComplexParking.good_exists hW hh hD m hω hc
  obtain ⟨Φ, h1, h2, h3, h4⟩ := limit_family (LPark c (m + 1)) (ops c m) (lin ω) (deg_two hh m) (EqMaps W ((m + 1) * h + 1)) (fun S hS => hS.1) (redSys_open (deg_two hh m))
    (fun S hS => ⟨((mem_redSys S).mp hS).zero, ((mem_redSys S).mp hS).simple⟩)
    (fun S hS => by
      obtain ⟨Ψ, e1, e2, e3⟩ := ComplexParking.parking_prim hW hh hD m hω hc ((mem_redSys S).mp hS)
      refine ⟨Ψ, e1, fun k x hx => ?_⟩
      cases k with
      | none => simpa [lin, ops, smul_mulVec, one_mulVec] using e3 x hx
      | some w => exact e2 w x hx)
    (T' := ⟨T', hT'.hom, hT'.equiv⟩) ((mem_redSys _).mpr hT') ⟨T, hT.1⟩ hT.2
  exact ⟨Φ, h1, h2, fun w a ha => h3 (some w) a ha, fun a ha => by simpa [lin, ops, smul_mulVec, one_mulVec] using h3 none a ha, h4⟩

end complex

end PARKDEGEN

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

open scoped Topology

namespace PARKDEGEN

open ComplexParking (mat IsFinIrr IsCRG IsDuality IsRegFor IsEquiv IsGoodMap VT LPark Ract Rgen IsRefl IsDegrees IsCodegrees)

variable {n : ℕ}

section simple

variable (T : Fin n → MvPolynomial (Fin n) ℂ) (v : Fin n → ℂ)

/-- the class of a polynomial in the local ring at `v` -/
noncomputable def cl : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Localization (denom T v) :=
  (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal T) (Localization (denom T v))).comp (Ideal.Quotient.mkₐ ℂ (PARKSTRONG.pideal T))

variable {T v}

theorem cl_eq_zero {p : MvPolynomial (Fin n) ℂ} : cl T v p = 0 ↔ ∃ s, eval v s ≠ 0 ∧ s * p ∈ PARKSTRONG.pideal T := by
  refine (IsLocalization.map_eq_zero_iff (denom T v) (Localization (denom T v)) (Ideal.Quotient.mk _ p)).trans ?_
  constructor
  · rintro ⟨⟨_, s, hs, rfl⟩, h2⟩
    exact ⟨s, hs, Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_mul]; exact h2)⟩
  · rintro ⟨s, hs, h2⟩
    exact ⟨⟨_, s, hs, rfl⟩, by rw [← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.mpr h2⟩

theorem cl_unit {p : MvPolynomial (Fin n) ℂ} (h : eval v p ≠ 0) : IsUnit (cl T v p) :=
  IsLocalization.map_units (Localization (denom T v)) (⟨_, p, h, rfl⟩ : denom T v)

theorem cl_surj [Module.Finite ℂ (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal T)] : Function.Surjective (cl T v) := by
  have : IsArtinianRing (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal T) := IsArtinianRing.of_finite ℂ _
  exact (IsArtinianRing.localization_surjective (denom T v) (Localization (denom T v))).comp Ideal.Quotient.mk_surjective

theorem cl_C (a : ℂ) : cl T v (C a) = a • 1 := by
  rw [← algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]

theorem cl_ideal {p : MvPolynomial (Fin n) ℂ} (h : p ∈ PARKSTRONG.pideal T) : cl T v p = 0 := cl_eq_zero.mpr ⟨1, by simp, by rwa [one_mul]⟩

theorem one_ne (hv : v ∈ VT T) : (1 : Localization (denom T v)) ≠ 0 := fun h => by
  rw [← map_one (cl T v), cl_eq_zero] at h
  obtain ⟨s, hs, h1⟩ := h
  have h2 : evq T v hv (Ideal.Quotient.mk _ (s * 1)) = 0 := by rw [Ideal.Quotient.eq_zero_iff_mem.mpr h1, map_zero]
  rw [evq_mk, mul_one] at h2
  exact hs h2

/-- the members of the ideal have the value `0` at `v`, and the derivative `0` in the direction of each fixed vector of the differential -/
theorem ideal_de (hv : v ∈ VT T) {u : Fin n → ℂ} (hu : (Matrix.of fun i j => eval v (pderiv j (T i))) *ᵥ u = u) :
    ∀ g ∈ PARKSTRONG.pideal T, eval v g = 0 ∧ NCL.de v u g = 0 := fun g hg => by
  unfold PARKSTRONG.pideal at hg
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨i, rfl⟩ := hg
    refine ⟨by rw [map_sub, eval_X, hv i, sub_self], ?_⟩
    have h1 : NCL.de v u (T i) = u i := congrFun hu i
    change NCL.de v u (T i - X i) = 0
    rw [sub_eq_add_neg, NCL.de_add, show (-X i : MvPolynomial (Fin n) ℂ) = C (-1) * X i by simp, NCL.de_mul, NCL.de_C, NCL.de_X, h1, eval_C]; ring
  | zero => exact ⟨map_zero _, by simp [NCL.de]⟩
  | add a b _ _ ha hb => exact ⟨by rw [map_add, ha.1, hb.1, add_zero], by rw [NCL.de_add, ha.2, hb.2, add_zero]⟩
  | smul a b _ hb => exact ⟨by rw [smul_eq_mul, map_mul, hb.1, mul_zero], by rw [smul_eq_mul, NCL.de_mul, hb.1, hb.2, mul_zero, mul_zero, add_zero]⟩

/-- the ideal of the local ring that the coordinates `x_k - v_k` generate -/
noncomputable def mloc (T : Fin n → MvPolynomial (Fin n) ℂ) (v : Fin n → ℂ) : Ideal (Localization (denom T v)) := Ideal.span (Set.range fun k => cl T v (X k - C (v k)))

/-- the first terms of the Taylor formula in the local ring -/
theorem taylor (p : MvPolynomial (Fin n) ℂ) :
    cl T v p - eval v p • 1 - ∑ j, eval v (pderiv j p) • cl T v (X j - C (v j)) ∈ mloc T v * mloc T v := by
  classical
  have hy : ∀ k, cl T v (X k - C (v k)) ∈ mloc T v := fun k => Ideal.subset_span ⟨k, rfl⟩
  induction p using MvPolynomial.induction_on with
  | C a =>
    have e : cl T v (C a) - eval v (C a) • 1 - ∑ j, eval v (pderiv j (C a)) • cl T v (X j - C (v j)) = 0 := by rw [cl_C, eval_C, sub_self]; simp
    rw [e]; exact zero_mem _
  | add p q hp hq =>
    have := Ideal.add_mem _ hp hq
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    convert this using 1; ring
  | mul_X p i hp =>
    have h1 : ∑ j, eval v (pderiv j (p * X i)) • cl T v (X j - C (v j)) = v i • (∑ j, eval v (pderiv j p) • cl T v (X j - C (v j))) + eval v p • cl T v (X i - C (v i)) := by
      rw [Finset.smul_sum]
      have : ∀ j, eval v (pderiv j (p * X i)) • cl T v (X j - C (v j)) = v i • eval v (pderiv j p) • cl T v (X j - C (v j)) + (if j = i then eval v p • cl T v (X i - C (v i)) else 0) := fun j => by
        rw [pderiv_mul, map_add, map_mul, map_mul, eval_X, add_smul, smul_smul, mul_comm (v i)]
        congr 1
        by_cases hj : j = i
        · subst hj; rw [ite_eq_left rfl, pderiv_X_self, map_one, mul_one]
        · rw [ite_eq_right hj, pderiv_X_of_ne (Ne.symm hj), map_zero, mul_zero, zero_smul]
      rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ _)]
    set L := ∑ j, eval v (pderiv j p) • cl T v (X j - C (v j)) with hL
    have hLm : L ∈ mloc T v := Ideal.sum_mem _ fun j _ => Submodule.smul_of_tower_mem _ _ (hy j)
    have h2 : cl T v (X i) = cl T v (X i - C (v i)) + v i • 1 := by rw [map_sub, cl_C, sub_add_cancel]
    rw [h1, map_mul, map_mul, eval_X]
    have h3 := Ideal.add_mem _ (Ideal.mul_mem_left _ (cl T v (X i)) hp) (Ideal.mul_mem_mul hLm (hy i))
    convert h3 using 1
    rw [h2]
    simp only [Algebra.smul_def, map_mul]
    ring

/-- a finitely generated ideal in the Jacobson radical that is contained in its square is zero -/
theorem nak {B : Type} [CommRing B] (K : Ideal B) (hfg : K.FG) (hu : ∀ x ∈ K, ∀ y, IsUnit (x * y + 1)) (hsq : K ≤ K * K) : K = ⊥ := by
  rw [eq_bot_iff]
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := K) hfg (fun x hx => Ideal.mem_jacobson_bot.mpr (hu x hx)) ?_
  rw [bot_sup_eq]; exact hsq

/-- **a fixed point has multiplicity one if and only if `1` is not an eigenvalue of the differential there** -/
theorem mult_eq_one_iff [Module.Finite ℂ (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal T)] (hv : v ∈ VT T) :
    mult T v = 1 ↔ ∀ u : Fin n → ℂ, (Matrix.of fun i j => eval v (pderiv j (T i))) *ᵥ u = u → u = 0 := by
  classical
  constructor
  · intro h u hu
    funext k
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : Localization (denom T v)) (one_ne hv)).mp h (cl T v (X k - C (v k)))
    obtain ⟨s, hs, h2⟩ := cl_eq_zero.mp (show cl T v (X k - C (v k) - C c) = 0 by rw [map_sub, ← hc, cl_C, sub_self])
    obtain ⟨h3, h4⟩ := ideal_de hv hu _ h2
    rw [map_mul] at h3
    have h5 := (mul_eq_zero.mp h3).resolve_left hs
    rw [NCL.de_mul, h5, mul_zero, zero_add] at h4
    have h6 := (mul_eq_zero.mp h4).resolve_left hs
    rw [sub_eq_add_neg, sub_eq_add_neg, ← C_neg, ← C_neg, NCL.de_add, NCL.de_add, NCL.de_X, NCL.de_C, NCL.de_C, add_zero, add_zero] at h6
    exact h6
  · intro h
    have hdet := (det_iff T v).mp h
    set J : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => eval v (pderiv j (T i - X i)) with hJ
    let ε : Localization (denom T v) →+* ℂ := IsLocalization.lift (M := denom T v) (S := Localization (denom T v)) (g := evq T v hv) (by
      rintro ⟨_, s, hs, rfl⟩; exact isUnit_iff_ne_zero.mpr hs)
    have hε : ∀ p, ε (cl T v p) = eval v p := fun p => IsLocalization.lift_eq _ _
    have hunit : ∀ z, ε z ≠ 0 → IsUnit z := fun z hz => by
      obtain ⟨p, rfl⟩ := cl_surj z
      rw [hε] at hz; exact cl_unit hz
    have hker : mloc T v ≤ RingHom.ker ε := by
      unfold mloc; rw [Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      change ε _ = 0
      rw [hε]; simp
    have hjac : ∀ x ∈ mloc T v, ∀ y, IsUnit (x * y + 1) := fun x hx y => by
      refine hunit _ ?_
      have : ε x = 0 := hker hx
      rw [map_add, map_mul, this, zero_mul, zero_add, map_one]; exact one_ne_zero
    have hsq : mloc T v ≤ mloc T v * mloc T v := by
      conv_lhs => unfold mloc
      rw [Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      have h1 : ∀ i, ∑ j, J i j • cl T v (X j - C (v j)) ∈ mloc T v * mloc T v := fun i => by
        have hi : T i - X i ∈ PARKSTRONG.pideal T := Ideal.subset_span ⟨i, rfl⟩
        have h2 := taylor (T := T) (v := v) (T i - X i)
        rw [cl_ideal hi, map_sub, eval_X, hv i, sub_self, zero_smul, sub_zero, zero_sub] at h2
        exact (Ideal.neg_mem_iff _).mp h2
      have h2 : cl T v (X k - C (v k)) = ∑ i, J⁻¹ k i • ∑ j, J i j • cl T v (X j - C (v j)) := by
        simp only [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        simp only [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul J (isUnit_iff_ne_zero.mpr hdet)]
        rw [Finset.sum_eq_single k (fun j _ hj => by rw [Matrix.one_apply_ne (Ne.symm hj), zero_smul]) (by simp), Matrix.one_apply_eq, one_smul]
      change cl T v (X k - C (v k)) ∈ _
      rw [h2]
      exact Ideal.sum_mem _ fun i _ => Submodule.smul_of_tower_mem _ _ (h1 i)
    have hfg : (mloc T v).FG := by
      unfold mloc; exact Submodule.fg_span (Set.finite_range _)
    have hbot : mloc T v = ⊥ := nak (B := Localization (denom T v)) (mloc T v) hfg hjac hsq
    refine (finrank_eq_one_iff_of_nonzero' (1 : Localization (denom T v)) (one_ne hv)).mpr fun w => ?_
    obtain ⟨p, rfl⟩ := cl_surj w
    have h3 := taylor (T := T) (v := v) p
    have h4 : ∀ j, cl T v (X j - C (v j)) = 0 := fun j => by
      have : cl T v (X j - C (v j)) ∈ mloc T v := Ideal.subset_span ⟨j, rfl⟩
      rwa [hbot, Submodule.mem_bot] at this
    rw [hbot, Ideal.bot_mul, Submodule.mem_bot, Finset.sum_eq_zero fun j _ => by rw [h4 j, smul_zero], sub_zero, sub_eq_zero] at h3
    exact ⟨eval v p, h3.symm⟩

end simple

/-! ### the theorem of Bezout with multiplicities -/
theorem mx_surj (T : Fin n → MvPolynomial (Fin n) ℂ) (m : MaximalSpectrum (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal T)) : ∃ (v : Fin n → ℂ) (hv : v ∈ VT T), mx T v hv = m := by
  have hm : (m.asIdeal.comap (Ideal.Quotient.mk (PARKSTRONG.pideal T))).IsMaximal := by
    have := m.isMaximal
    exact Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨x, hx⟩ := (isMaximal_iff_eq_vanishingIdeal_singleton (K := ℂ)).1 hm
  have h1 : ∀ p, Ideal.Quotient.mk (PARKSTRONG.pideal T) p ∈ m.asIdeal ↔ eval x p = 0 := fun p => by
    rw [← Ideal.mem_comap, hx, mem_vanishingIdeal_singleton_iff, aeval_eq_eval]
  have hv : x ∈ VT T := fun i => by
    have h2 : Ideal.Quotient.mk (PARKSTRONG.pideal T) (T i - X i) ∈ m.asIdeal := by
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (show T i - X i ∈ PARKSTRONG.pideal T from Ideal.subset_span ⟨i, rfl⟩)]; exact zero_mem _
    rw [h1, map_sub, eval_X, sub_eq_zero] at h2
    exact h2
  refine ⟨x, hv, MaximalSpectrum.ext (Ideal.ext fun a => ?_)⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [h1]; rfl

/-- a system of forms has finitely many fixed points -/
theorem VT_finite {D : ℕ} (hD : 2 ≤ D) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : ∀ i, (T i).IsHomogeneous D) (h0 : ∀ x, (∀ i, eval x (T i) = 0) → x = 0) : (VT T).Finite :=
  (NRK1.fix_finite hD T hT h0).subset fun x hx i => by rw [map_sub, eval_X, hx i, sub_self]

/-- **Bezout**: the multiplicities of the fixed points of `n` forms of degree `D ≥ 2` with the only common zero `0` add up to `D ^ n` -/
theorem sum_mult {D : ℕ} (hD : 2 ≤ D) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : ∀ i, (T i).IsHomogeneous D) (h0 : ∀ x, (∀ i, eval x (T i) = 0) → x = 0) :
    ∑ᶠ v ∈ VT T, mult T v = D ^ n := by
  classical
  obtain ⟨hfin, hdim⟩ := quot_finrank hD hT h0
  have hZ := VT_finite hD hT h0
  rw [finsum_mem_eq_finite_toFinset_sum _ hZ, ← hdim]
  have : IsArtinianRing (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal T) := IsArtinianRing.of_finite ℂ _
  have : Fintype (MaximalSpectrum (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal T)) := Fintype.ofFinite _
  rw [← sum_loc_eq]
  let g : VT T → MaximalSpectrum (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal T) := fun v => mx T v.1 v.2
  have hg : Function.Bijective g := ⟨fun v v' h => Subtype.ext (mx_inj T v.2 v'.2 h), fun m => by
    obtain ⟨v, hv, h⟩ := mx_surj T m; exact ⟨⟨v, hv⟩, h⟩⟩
  have : Fintype (VT T) := hZ.fintype
  rw [← hg.sum_comp fun m => finrank ℂ (Localization.AtPrime m.asIdeal)]
  rw [← Finset.sum_coe_sort]
  refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun v => hZ.mem_toFinset) _ _ fun v => ?_
  exact mult_eq T v.1 (hZ.mem_toFinset.mp v.2)

section printed

variable {W : Subgroup (GL (Fin n) ℂ)}

/-- **THEOREM 7.6 (`strong:thm:generic`)** for a finite irreducible reflection group `W ≠ 1` with the degrees `d`, the codegrees `ds` and `d_i + d*_σ(i) = h` for all `i`, `k = m + 1`:
the reduced systems of degree `k h + 1` form a non-empty Zariski open subset of the space `𝒜` -/
theorem theorem_generic (hW : IsCRG W) {h : ℕ} (hh : 0 < h) {d ds : Fin n → ℕ} (hd : IsDegrees W d) (hds : IsCodegrees W ds) (hD : ∃ σ : Equiv.Perm (Fin n), ∀ i, d i + ds (σ i) = h)
    (m : ℕ) : GSTRONG.ZOpen (RedSys W ((m + 1) * h + 1)) ∧ (RedSys W ((m + 1) * h + 1)).Nonempty :=
  generic hW.toIsFinIrr hh ((ComplexParking.duality_iff_lists hW hd hds).mpr hD) m

/-- **THEOREM 7.7 (`strong:thm:every`)** for the same groups, `ω` a primitive root of unity of order `k h`, `c` with an eigenvector of the eigenvalue `ω^(-k)` on no mirror: for every system `T` of
degree `k h + 1` there is a surjective map `Φ : Park_c(k) → V^T` that commutes with `W` and carries `g` to the multiplication by `ω`, with `|Φ⁻¹(v)| = mult(v)` for every `v` in `V^T` -/
theorem theorem_every (hW : IsCRG W) {h : ℕ} (hh : 0 < h) {d ds : Fin n → ℕ} (hd : IsDegrees W d) (hds : IsCodegrees W ds) (hD : ∃ σ : Equiv.Perm (Fin n), ∀ i, d i + ds (σ i) = h)
    (m : ℕ) {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * h)) {c : W}
    (hc : ∃ v : Fin n → ℂ, (∀ r : W, IsRefl r → mat r *ᵥ v ≠ v) ∧ mat c *ᵥ v = (ω ^ (m + 1))⁻¹ • v) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : IsSystem W ((m + 1) * h + 1) T) :
    ∃ Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ, Set.MapsTo Φ (LPark c (m + 1)) (VT T) ∧ Set.SurjOn Φ (LPark c (m + 1)) (VT T) ∧
      (∀ w : W, ∀ a ∈ LPark c (m + 1), Φ (Ract w a) = mat w *ᵥ Φ a) ∧ (∀ a ∈ LPark c (m + 1), Φ (Rgen c a) = ω • Φ a) ∧
      ∀ v ∈ VT T, {a | a ∈ LPark c (m + 1) ∧ Φ a = v}.ncard = mult T v := by
  obtain ⟨f, d', θ, ds', hf, hθ⟩ := ComplexParking.exists_basic hW.toIsFinIrr hW.gen
  exact every_system hW.toIsFinIrr hh ((ComplexParking.duality_iff_lists hW hd hds).mpr hD) m hω ((ComplexParking.regFor_iff_mirror hW.finite ⟨f, d', θ, ds', hf, hθ⟩ c _).mpr hc) hT

end printed

section real

variable (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)))

/-- the linear maps for a real group -/
noncomputable def linR (ω : ℂ) : Option W → Matrix (Fin n) (Fin n) ℂ
  | some w => C86.cM W w
  | none => ω • 1

/-- the operations for a real group -/
noncomputable def opsR (c : W) (m : ℕ) : Option W → Set W × (Fin (m + 2) → W) → Set W × (Fin (m + 2) → W)
  | some w => C86.Ract W w
  | none => C86.Rgen W c

/-- **Theorem 8.8 for every finite irreducible real reflection group**, every Coxeter element `c` (of order `h`), every `k = m + 1`, `ω = exp(2 π i/(k h))` and every system `T` -/
theorem real_every (c : W) (m : ℕ) (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (T : GSTRONG.HomW W ((m + 1) * orderOf c + 1)) (h0 : ∀ x, (∀ i, eval x (T.1 i) = 0) → x = 0) :
    ∃ Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ, Set.MapsTo Φ (C86.RPark W c (m + 1)) (VT T.1) ∧ Set.SurjOn Φ (C86.RPark W c (m + 1)) (VT T.1) ∧
      (∀ w : W, ∀ a ∈ C86.RPark W c (m + 1), Φ (C86.Ract W w a) = C86.cM W w *ᵥ Φ a) ∧
      (∀ a ∈ C86.RPark W c (m + 1), Φ (C86.Rgen W c a) = Complex.exp (2 * Real.pi * Complex.I / (((m + 1 : ℕ) : ℂ) * orderOf c)) • Φ a) ∧
      ∀ v ∈ VT T.1, {a | a ∈ C86.RPark W c (m + 1) ∧ Φ a = v}.ncard = mult T.1 v := by
  have : Finite W := hW.fin
  have hD := deg_two (orderOf_pos c) m
  obtain ⟨hopen, T', hT'⟩ := GSTRONG.unit_RR_open W c m hW hc
  have hall := (GSTRONG.unit_GSTRONG W c m hW hc).1
  obtain ⟨Φ, h1, h2, h3, h4⟩ := limit_family (C86.RPark W c (m + 1)) (opsR W c m) (linR W (Complex.exp (2 * Real.pi * Complex.I / (((m + 1 : ℕ) : ℂ) * orderOf c)))) hD
    (GSTRONG.HomW W ((m + 1) * orderOf c + 1)) (fun S hS => hS.1) hopen
    (fun S hS => ⟨hS.1, fun x hx => (GSTRONG.reduced_iff hD S.2.1 hS.1).mp hS.2 x (by rw [GSTRONG.VT_eq]; exact hx)⟩)
    (fun S hS => by
      obtain ⟨Ψ, e1, e2, e3⟩ := hall S hS
      rw [GSTRONG.VT_eq] at e1 e2 e3
      refine ⟨Ψ, e1, fun k x hx => ?_⟩
      cases k with
      | none => simpa [linR, opsR, smul_mulVec, one_mulVec] using e3 x hx
      | some w => exact e2 w x hx) hT' T h0
  exact ⟨Φ, h1, h2, fun w a ha => h3 (some w) a ha, fun a ha => by simpa [linR, opsR, smul_mulVec, one_mulVec] using h3 none a ha, h4⟩

end real

end PARKDEGEN

end
