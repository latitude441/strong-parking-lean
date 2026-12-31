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
Printed: Remark 12.8 of "The Strong Parking Conjecture for reflection groups". The remark reports an exact computation for the groups G_24, G_25, G_26 and G_27. Here the computation is a proof in the kernel: every identity between polynomials with integral coefficients (in Z, Z[alpha] or Z[omega]) is checked by the reduction of a finite list, and the rest is the argument below.

Lists of terms. A polynomial in x, y, z is a list of terms with the coefficients a + b t, where t^2 = -t - m (t = omega = exp(2 pi i/3) for m = 1, t = alpha = (-1 + sqrt(-7))/2 for m = 2, and t = 0 for m = 0). den t is the polynomial of a list. The sum, the product, the derivative, the matrices of the second derivatives and the substitution on lists are correct for den t (den_add, den_mul, den_dd, den_xiS, den_detS, eval_cmpS). So the equality of two lists after subtraction proves the equality of the polynomials (eqS_den).

Covariants. Let M be a matrix with det M = 1 or -1, and let F(M x) = F(x). Then grad F(x) = M^T grad F(M x) and H(F)(x) = M^T H(F)(M x) M. For a matrix A of size 3 the adjugate satisfies adj(M^T B M) = adj(M) adj(B) adj(M)^T, and adj(M) = det(M) M^(-1). So adj H(F)(M x) = M adj H(F)(x) M^T, because det(M)^2 = 1. The same holds for the polarization H(F, F'). So H(F, F') grad F'' commutes with M for invariants F, F', F'' (xi_inv), and det H(F) and (grad F)^T H(F', F'') grad F''' are invariant (det_inv, dot_inv).

One line (notRed_of_line). Let T be equivariant and homogeneous of degree D + 1 with the only zero 0. Let T(p) = tau p, and let dT(p) u = tau u for all u in a set U that contains a vector u != 0, where tau != 0 and p != 0. Choose s with s^D tau = 1. Then T(s p) = s^(D+1) tau p = s p, and dT(s p) u = s^D tau u = u. So T is a system with a fixed point s p != 0 at which dT has the eigenvalue 1. It is not reduced.

G_24. The reflections of order 2 that fix f_1 have the determinant -1, so by the covariants the map T = f_1 xi_1 + (5/12) f_2 xi_2 + f_3 id is equivariant. It has the degree 15.
The only zero (T24_zero). Let T(x) = 0. The numbers (grad f_i)^T T, i = 1, 2, 3, are polynomials in f_1, f_2, f_3 (checked). So these three polynomials are 0 at x, and a certificate gives f_1(x) = f_2(x) = 0. Then T(x) = f_3(x) x. So if x != 0, then f_3(x) = 0 too. The f_i are polynomials in the elementary symmetric functions e_1, e_2, e_3 of x^2, y^2, z^2 (checked). Another certificate gives e_1 = e_2 = e_3 = 0, so x = 0 (zero24_inv).
The line. At p = (1, 0, 0) the value of a multiple of T is tau p, and its derivatives in the directions y and z are tau (0, 1, 0) and tau (0, 0, 1), with tau != 0 (ck24k).

G_27. The same proof for T = f_1 xi_1 + (f_2 - f_1^2/15) xi_2 + (f_3 + f_1^5) id of degree 31. The f_i are polynomials in U = x y, V = x^5 + y^5 and z. If z = 0, then f_1 = 0 gives U = 0, and f_3 = 0 gives V = 0, so x = y = 0. If z != 0, we divide by the powers of z; f_1 = 0 gives V as a polynomial in U, and the other two equations are polynomials in U without a common zero (zero27_inv). The line is the line of (0, 0, 1), and the plane is z = 0.

G_25. The map T_j = x_j A(x_j^3; x_k^3, x_l^3) commutes with the diagonal matrices of order 3 and with the permutations of the coordinates, because A(X; Y, Z) = A(X; Z, Y). For the reflection r of order 3 with the root (1, 1, 1) the identity T_1(3 r x) = 3^13 (r T(x))_1 is checked, and the cyclic shifts, which commute with r, give the other two coordinates.
The only zero (T25_zero). Let T(x) = 0 and X = x_1^3, Y = x_2^3, Z = x_3^3. If all three are not 0, then A(X; Y, Z) = A(Y; Z, X) = A(Z; X, Y) = 0. Now A(X; Y, Z) is a polynomial of degree 2 in X whose coefficients are symmetric in X, Y, Z (quad25). It has the three zeros X, Y, Z. If these are different, the coefficients are 0, and this gives a contradiction. If two are equal, eq25 gives that they are 0. If one of X, Y, Z is 0, then two25 gives that the other two are 0.
The line. At p = (1, -1, 0) we have T(p) = 12 p, and the derivative in the direction z is 12 (0, 0, 1).

G_26. The same proof with the second form A, the degree 19 and the permutations as further generators. At p = (1, 0, 0) we have T(p) = -763 p, and dT(p) is -763 on the plane x_1 = 0.

A change of the basis (notRed_conj). If T' is a system for g W g^(-1), then T = g^(-1) T'(g x) is a system for W of the same degree. The map g carries the fixed points of T to those of T', and dT(x) = g^(-1) dT'(g x) g. So T is reduced if and only if T' is.

remark_12_7. For k >= 2 use Proposition 12.5. For k = 1 the list gives a group that is conjugate to G(d,1,3) or G(d,d,3) with d >= 3 or to one of the four groups. For the first two use Example 12.7, and for the others the systems above. Then change the basis.

=== STATEMENTS
* G24_line : Let f_1 = x^4 + y^4 + z^4 + 3 alpha (x^2 y^2 + y^2 z^2 + z^2 x^2), alpha = (-1 + sqrt(-7))/2, and let G_24 be the group that is generated by the reflections of order 2 that fix f_1. Let T be the printed map of degree 15. On the line of (1, 0, 0) there is a fixed point p != 0 of T with dT(p) u = u for all u with u_1 = 0. T is a system for G_24 of degree 15 that is not reduced.
  Reader verdict: WEAKER. Missing: the statement that the printed map T itself is a system for G_24; it is remark_12_7_systems in S12_7b. The formula, the fixed point and the eigenvectors match.
* G25_line : Let G_25 be the group that is generated by the three diagonal reflections of order 3 and the reflection of order 3 with the root (1, 1, 1), and let T be the printed map of degree 13. On the line of (1, -1, 0) there is a fixed point p != 0 of T with dT(p) (0, 0, 1) = (0, 0, 1). T is a system for G_25 of degree 13 that is not reduced.
  Reader verdict: WEAKER. Missing: the statement that the printed map T itself is a system for G_25; it is remark_12_7_systems in S12_7b. The formula, the fixed point and the eigenvectors match.
* G26_line : Let G_26 be the group that is generated by G_25 and the permutations of the coordinates, and let T be the printed map of degree 19. On the line of (1, 0, 0) there is a fixed point p != 0 of T with dT(p) u = u for all u with u_1 = 0. T is a system for G_26 of degree 19 that is not reduced.
  Reader verdict: WEAKER. Missing: the statement that the printed map T itself is a system for G_26; it is remark_12_7_systems in S12_7b. The formula, the fixed point and the eigenvectors match.
* G27_line : Let f_1 = 10 x^3 y^3 + 9 (x^5 + y^5) z - 45 x^2 y^2 z^2 - 135 x y z^4 + 27 z^6, and let G_27 be the group that is generated by the reflections of order 2 that fix f_1. Let T be the printed map of degree 31. On the line of (0, 0, 1) there is a fixed point p != 0 of T with dT(p) u = u for all u with u_3 = 0. T is a system for G_27 of degree 31 that is not reduced.
  Reader verdict: WEAKER. Missing: the statement that the printed map T itself is a system for G_27; it is remark_12_7_systems in S12_7b. The formula, the fixed point and the eigenvectors match.
* remark_12_7_higher : Let W be a finite irreducible complex reflection group on C^3 with (D) for h, and let k >= 2. Then there is a system for W of degree kh + 1 that is not reduced.
  Reader verdict: STRONGER (compared with this clause of the remark only). Real groups are included, and no classification is used.
* remark_12_7 : Suppose the list ShephardTodd1954_rank_three below. This is a tool: remark_12_7_table in S12_7_Table has the same conclusion, and its only hypothesis is the published list of 1954. Let W be a finite irreducible complex reflection group on C^3 with (D) for h that is not real, and let k >= 1. Then there is a system for W of degree kh + 1 that is not reduced.
  Reader verdict: SAME on the last conclusion, with the list below as a hypothesis. That list is not a published theorem; the theorem of the claim is remark_12_7_table in S12_7_Table.

Hypothesis in remark_12_7 only, for k = 1. It is not a published theorem.
* ShephardTodd1954_rank_three : a consequence of the list of Shephard and Todd, derived in Lean: rank_three_of_table in S12_7_Table proves it from the list of 1954 (G. C. Shephard, J. A. Todd, Finite unitary reflection groups, Canad. J. Math. 6 (1954), 274-304). It says more than the article, because it has the condition (D) and the numbers h. Let W be a finite irreducible complex reflection group on C^3 with (D) for h that is not real. Then W is conjugate in GL_3(C) to G(d,1,3), with h = 3d, or to G(d,d,3), with h = 2d, for some d >= 3, or to G_24 with h = 14, G_25 with h = 12, G_26 with h = 18 or G_27 with h = 30.

Differences from the printed text. (1) The list with the numbers h and the condition (D) is a hypothesis here; S12_7_Table derives it from the list of 1954. (2) "W is real" means that in some basis of C^3 all matrices of W are real. (3) G_24 and G_27 are generated by the reflections that fix f_1, as printed; the definition here takes the reflections of order 2, that is those with the determinant -1. That each reflection that fixes f_1 has the determinant -1, and that these reflections generate the same group, is remark_12_7_determinants in S12_7_Determinants. (4) The theorems do not say that the four groups have the orders 336, 648, 1296 and 2160, that they are irreducible, or that they have (D) with the given h; the last two facts are remark_12_7_converse in S12_7_Converse, and the orders are not stated. (5) The constants with which f_2 and f_3 have the leading coefficient 1 are written down as numbers. (6) For k = 1 in G_29, G_32, G_33 and G_34 see Corollary 12.10 of Theorem 12.9 in OpenCase.lean.
-/

set_option autoImplicit false

namespace StrongParking.Remark127

open MvPolynomial Matrix
open ComplexParking (mat IsRefl IsCRG IsDuality IsEquiv VT mat_mulVec)
open NONREAL (NotRed Mon)
open PARKDEGEN (EqMaps IsSystem RedSys)

abbrev Po := MvPolynomial (Fin 3) ℂ

/-! ## Sparse polynomials with coefficients in `ℤ[θ]`, `θ² = - θ - m`

A term `(i, j, k, a, b)` is `(a + b θ) x^i y^j z^k`. These lists are the data of the exact computations; `den` is the polynomial of a list. -/
section Sparse

abbrev Tm := ℕ × ℕ × ℕ × ℤ × ℤ
abbrev SP := List Tm

variable (m : ℤ) (t : ℂ)

/-- the complex number of a coefficient -/
def cv (a b : ℤ) : ℂ := (a : ℂ) + (b : ℂ) * t

noncomputable def dt (s : Tm) : Po := C (cv t s.2.2.2.1 s.2.2.2.2) * (X 0 ^ s.1 * X 1 ^ s.2.1 * X 2 ^ s.2.2.1)

/-- the polynomial of a list of terms -/
noncomputable def den (p : SP) : Po := (p.map (dt t)).sum

theorem den_nil : den t [] = 0 := rfl
theorem den_cons (s : Tm) (p : SP) : den t (s :: p) = dt t s + den t p := by rw [den, List.map_cons, List.sum_cons]; rfl
theorem den_append (p q : SP) : den t (p ++ q) = den t p + den t q := by rw [den, List.map_append, List.sum_append]; rfl

/-- comparison of the exponents: 0 smaller, 1 equal, 2 larger -/
def cmp3 (s u : Tm) : ℕ :=
  if Nat.blt s.1 u.1 then 0 else if Nat.blt u.1 s.1 then 2 else
  if Nat.blt s.2.1 u.2.1 then 0 else if Nat.blt u.2.1 s.2.1 then 2 else
  if Nat.blt s.2.2.1 u.2.2.1 then 0 else if Nat.blt u.2.2.1 s.2.2.1 then 2 else 1

theorem cmp3_one {s u : Tm} (h : cmp3 s u = 1) : s.1 = u.1 ∧ s.2.1 = u.2.1 ∧ s.2.2.1 = u.2.2.1 := by
  unfold cmp3 at h
  split_ifs at h <;> first | exact absurd h (by decide) | skip
  simp only [Nat.blt_eq, not_lt] at *
  omega

/-- the sum of two terms with the same exponents, in front of a list -/
def comb1 (s u : Tm) (r : SP) : SP :=
  bif (s.2.2.2.1 + u.2.2.2.1 == 0 && s.2.2.2.2 + u.2.2.2.2 == 0) then r else (s.1, s.2.1, s.2.2.1, s.2.2.2.1 + u.2.2.2.1, s.2.2.2.2 + u.2.2.2.2) :: r

theorem den_comb1 {s u : Tm} (h : cmp3 s u = 1) (r : SP) : den t (comb1 s u r) = dt t s + dt t u + den t r := by
  obtain ⟨h1, h2, h3⟩ := cmp3_one h
  have h4 : dt t s + dt t u = C (cv t (s.2.2.2.1 + u.2.2.2.1) (s.2.2.2.2 + u.2.2.2.2)) * (X 0 ^ s.1 * X 1 ^ s.2.1 * X 2 ^ s.2.2.1) := by
    rw [dt, dt, ← h1, ← h2, ← h3, ← add_mul, ← C_add]
    congr 2; simp only [cv]; push_cast; ring
  rw [h4, comb1]
  cases h5 : (s.2.2.2.1 + u.2.2.2.1 == 0 && s.2.2.2.2 + u.2.2.2.2 == 0)
  · rw [Bool.cond_false, den_cons]; rfl
  · rw [Bool.cond_true]
    simp only [Bool.and_eq_true, beq_iff_eq] at h5
    rw [h5.1, h5.2, cv]; simp

/-- the sum; the first argument bounds the number of the steps -/
def add : ℕ → SP → SP → SP
  | 0, p, q => p ++ q
  | _ + 1, [], q => q
  | _ + 1, s :: p, [] => s :: p
  | N + 1, s :: p, u :: q =>
    match cmp3 s u with
    | 0 => u :: add N (s :: p) q
    | 1 => comb1 s u (add N p q)
    | _ => s :: add N p (u :: q)

theorem den_add (N : ℕ) : ∀ p q : SP, den t (add N p q) = den t p + den t q := by
  induction N with
  | zero => exact fun p q => den_append t p q
  | succ N ih =>
    intro p q
    match p, q with
    | [], q => rw [add, den_nil, zero_add]
    | s :: p, [] => rw [add, den_nil, add_zero]
    | s :: p, u :: q =>
      rw [add]
      split
      · rw [den_cons, ih, den_cons, den_cons]; ring
      · rename_i h; rw [den_comb1 t h, ih, den_cons, den_cons]; ring
      · rw [den_cons, ih, den_cons, den_cons]; ring

/-- the product with a term -/
def shift (s : Tm) (p : SP) : SP :=
  p.map fun u => (s.1 + u.1, s.2.1 + u.2.1, s.2.2.1 + u.2.2.1, s.2.2.2.1 * u.2.2.2.1 - m * (s.2.2.2.2 * u.2.2.2.2), s.2.2.2.1 * u.2.2.2.2 + s.2.2.2.2 * u.2.2.2.1 - s.2.2.2.2 * u.2.2.2.2)

variable {m t} (ht : t ^ 2 = - t - m)
include ht

theorem den_shift (s : Tm) (p : SP) : den t (shift m s p) = dt t s * den t p := by
  induction p with
  | nil => rw [den_nil, mul_zero]; rfl
  | cons u p ih =>
    have h1 : shift m s (u :: p) = _ :: shift m s p := rfl
    rw [h1, den_cons, den_cons, ih, mul_add]
    congr 1
    have h2 : cv t (s.2.2.2.1 * u.2.2.2.1 - m * (s.2.2.2.2 * u.2.2.2.2)) (s.2.2.2.1 * u.2.2.2.2 + s.2.2.2.2 * u.2.2.2.1 - s.2.2.2.2 * u.2.2.2.2) = cv t s.2.2.2.1 s.2.2.2.2 * cv t u.2.2.2.1 u.2.2.2.2 := by
      simp only [cv]; push_cast
      linear_combination -((s.2.2.2.2 : ℂ) * u.2.2.2.2) * ht
    simp only [dt]
    rw [h2, C_mul, pow_add, pow_add, pow_add]; ring

omit ht in
variable (m) in
/-- the product -/
def mul (p q : SP) : SP := p.foldr (fun s r => add 1000000 (shift m s q) r) []

theorem den_mul (p q : SP) : den t (mul m p q) = den t p * den t q := by
  induction p with
  | nil => rw [den_nil, zero_mul]; rfl
  | cons s p ih =>
    have h1 : mul m (s :: p) q = add 1000000 (shift m s q) (mul m p q) := rfl
    rw [h1, den_add, den_shift ht, ih, den_cons, add_mul]

omit ht in
variable (m) in
def pw (p : SP) : ℕ → SP
  | 0 => [(0, 0, 0, 1, 0)]
  | n + 1 => mul m p (pw p n)

theorem den_pw (p : SP) (n : ℕ) : den t (pw m p n) = den t p ^ n := by
  induction n with
  | zero => rw [pw, den_cons, den_nil, dt]; simp [cv]
  | succ n ih => rw [pw, den_mul ht, ih, pow_succ, mul_comm]

omit ht in
variable (m) in
/-- the product with a number -/
def sc (a b : ℤ) (p : SP) : SP := shift m (0, 0, 0, a, b) p

theorem den_sc (a b : ℤ) (p : SP) : den t (sc m a b p) = C (cv t a b) * den t p := by
  rw [sc, den_shift ht, dt]; simp

omit ht in
/-- the derivatives -/
def dd (i : Fin 3) (p : SP) : SP :=
  p.filterMap fun u =>
    match i with
    | 0 => bif u.1 == 0 then none else some (u.1 - 1, u.2.1, u.2.2.1, u.1 * u.2.2.2.1, u.1 * u.2.2.2.2)
    | 1 => bif u.2.1 == 0 then none else some (u.1, u.2.1 - 1, u.2.2.1, u.2.1 * u.2.2.2.1, u.2.1 * u.2.2.2.2)
    | 2 => bif u.2.2.1 == 0 then none else some (u.1, u.2.1, u.2.2.1 - 1, u.2.2.1 * u.2.2.2.1, u.2.2.1 * u.2.2.2.2)

omit ht in
theorem den_dd (i : Fin 3) (p : SP) : den t (dd i p) = pderiv i (den t p) := by
  induction p with
  | nil => rw [den_nil, map_zero]; rfl
  | cons u p ih =>
    obtain ⟨a, b, c, e, f⟩ := u
    have hc : ∀ n : ℕ, cv t (n * e) (n * f) = n * cv t e f := fun n => by simp only [cv]; push_cast; ring
    rw [den_cons, map_add, ← ih]
    have key : ∀ (o : Option Tm) (q : Po), (∀ u, o = some u → dt t u = q) → (o = none → q = 0) → den t ((match o with | none => id | some b => List.cons b) (dd i p)) = q + den t (dd i p) := by
      intro o q h1 h2
      cases o with
      | none => rw [h2 rfl, zero_add]; rfl
      | some u => rw [← h1 u rfl]; exact den_cons t u _
    have hx : ∀ n : ℕ, n ≠ 0 → ∀ i : Fin 3, pderiv i ((X i : Po) ^ n) = (n : Po) * X i ^ (n - 1) := fun n _ i => by rw [Derivation.leibniz_pow, pderiv_X_self]; simp
    fin_cases i
    · refine Eq.trans ?_ (key (bif a == 0 then none else some (a - 1, b, c, a * e, a * f)) _ ?_ ?_)
      · simp only [dd, List.filterMap_cons]; cases h : (a == 0) <;> rfl
      · intro u hu
        cases h : (a == 0) with
        | true => rw [h] at hu; cases hu
        | false =>
          rw [h] at hu; cases hu
          have h0 : a ≠ 0 := by simpa using h
          simp only [dt, hc, Fin.zero_eta]
          rw [Derivation.leibniz, pderiv_C, Derivation.leibniz, Derivation.leibniz, hx a h0, pderiv_pow, pderiv_pow, pderiv_X_of_ne (by decide), pderiv_X_of_ne (by decide), C_mul]
          simp; ring
      · intro hu
        cases h : (a == 0) with
        | true =>
          have h0 : a = 0 := by simpa using h
          subst h0; simp [dt, Derivation.leibniz, Derivation.leibniz_pow]
        | false => rw [h] at hu; cases hu
    · refine Eq.trans ?_ (key (bif b == 0 then none else some (a, b - 1, c, b * e, b * f)) _ ?_ ?_)
      · simp only [dd, List.filterMap_cons]; cases h : (b == 0) <;> rfl
      · intro u hu
        cases h : (b == 0) with
        | true => rw [h] at hu; cases hu
        | false =>
          rw [h] at hu; cases hu
          have h0 : b ≠ 0 := by simpa using h
          simp only [dt, hc, Fin.mk_one]
          rw [Derivation.leibniz, pderiv_C, Derivation.leibniz, Derivation.leibniz, hx b h0, pderiv_pow, pderiv_pow, pderiv_X_of_ne (by decide), pderiv_X_of_ne (by decide), C_mul]
          simp; ring
      · intro hu
        cases h : (b == 0) with
        | true =>
          have h0 : b = 0 := by simpa using h
          subst h0; simp [dt, Derivation.leibniz, Derivation.leibniz_pow]
        | false => rw [h] at hu; cases hu
    · refine Eq.trans ?_ (key (bif c == 0 then none else some (a, b, c - 1, c * e, c * f)) _ ?_ ?_)
      · simp only [dd, List.filterMap_cons]; cases h : (c == 0) <;> rfl
      · intro u hu
        cases h : (c == 0) with
        | true => rw [h] at hu; cases hu
        | false =>
          rw [h] at hu; cases hu
          have h0 : c ≠ 0 := by simpa using h
          simp only [dt, hc, Fin.reduceFinMk]
          rw [Derivation.leibniz, pderiv_C, Derivation.leibniz, Derivation.leibniz, hx c h0, pderiv_pow, pderiv_pow, pderiv_X_of_ne (by decide), pderiv_X_of_ne (by decide), C_mul]
          simp; ring
      · intro hu
        cases h : (c == 0) with
        | true =>
          have h0 : c = 0 := by simpa using h
          subst h0; simp [dt, Derivation.leibniz, Derivation.leibniz_pow]
        | false => rw [h] at hu; cases hu

omit ht in
/-- the value of a list at a point -/
theorem eval_den (p : SP) (x : Fin 3 → ℂ) : eval x (den t p) = (p.map fun u : Tm => cv t u.2.2.2.1 u.2.2.2.2 * (x 0 ^ u.1 * x 1 ^ u.2.1 * x 2 ^ u.2.2.1)).sum := by
  induction p with
  | nil => rw [den_nil, map_zero]; rfl
  | cons u p ih => rw [den_cons, map_add, ih, List.map_cons, List.sum_cons]; simp [dt]

omit ht in
theorem den_hom {D : ℕ} (p : SP) (h : p.all (fun u => u.1 + u.2.1 + u.2.2.1 == D) = true) : (den t p).IsHomogeneous D := by
  induction p with
  | nil => exact isHomogeneous_zero _ _ _
  | cons u p ih =>
    rw [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [den_cons]
    refine IsHomogeneous.add ?_ (ih h.2)
    rw [← h.1, dt, ← zero_add (u.1 + u.2.1 + u.2.2.1)]
    exact (isHomogeneous_C _ _).mul ((((isHomogeneous_X_pow _ _).mul (isHomogeneous_X_pow _ _))).mul (isHomogeneous_X_pow _ _))

end Sparse

/-! ## Covariance -/
section Covariance

/-- the substitution of the linear forms of `M` -/
noncomputable def lin (M : Matrix (Fin 3) (Fin 3) ℂ) : Po →ₐ[ℂ] Po := aeval fun i => ∑ j, C (M i j) * X j

theorem eval_lin (M : Matrix (Fin 3) (Fin 3) ℂ) (p : Po) (x : Fin 3 → ℂ) : eval x (lin M p) = eval (M *ᵥ x) p := by
  have h : (aeval x).comp (lin M) = (aeval (M *ᵥ x) : Po →ₐ[ℂ] ℂ) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, lin, aeval_X, aeval_X]
    simp [Matrix.mulVec, dotProduct]
  have := AlgHom.congr_fun h p
  simpa [MvPolynomial.aeval_eq_eval] using this

theorem pderiv_lin (M : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) (p : Po) : pderiv i (lin M p) = ∑ k, C (M k i) * lin M (pderiv k p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [lin]
  | add p q hp hq => rw [map_add, map_add, hp, hq, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by rw [map_add, map_add, mul_add]
  | mul_X p l hp =>
    rw [map_mul, Derivation.leibniz, hp]
    have h1 : pderiv i (lin M (X l)) = C (M l i) := by
      rw [lin, aeval_X, map_sum, Finset.sum_eq_single i]
      · rw [Derivation.leibniz, pderiv_C, pderiv_X_self]; simp
      · intro j _ hj; rw [Derivation.leibniz, pderiv_C, pderiv_X_of_ne hj]; simp
      · exact fun h => absurd (Finset.mem_univ _) h
    have h2 : ∀ k, C (M k i) * lin M (pderiv k (p * X l)) = lin M (X l) * (C (M k i) * lin M (pderiv k p)) + lin M p * (if k = l then C (M k i) else 0) := fun k => by
      rw [Derivation.leibniz, map_add]
      by_cases hk : k = l
      · subst hk; rw [pderiv_X_self]; simp; ring
      · rw [pderiv_X_of_ne (Ne.symm hk)]; simp [hk]; ring
    rw [h1, Finset.sum_congr rfl fun k _ => h2 k, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ l]
    simp; ring

/-- the gradient, a column -/
noncomputable def grad (F : Po) : Fin 3 → Po := fun i => pderiv i F
/-- the Hessian matrix -/
noncomputable def hess (F : Po) : Matrix (Fin 3) (Fin 3) Po := Matrix.of fun i j => pderiv i (pderiv j F)
/-- the polarization `H(F, G)` of the adjugate matrix of the Hessian: `H(F, F) = 2 adj H(F)` -/
noncomputable def polar (F G : Po) : Matrix (Fin 3) (Fin 3) Po := adjugate (hess F + hess G) - adjugate (hess F) - adjugate (hess G)
/-- the map `H(F, G) grad E` -/
noncomputable def xi (F G E : Po) : Fin 3 → Po := polar F G *ᵥ grad E

theorem polar_self (F : Po) : polar F F = 2 • adjugate (hess F) := by
  rw [polar, ← two_smul Po (hess F), adjugate_smul, Fintype.card_fin]
  ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, nsmul_eq_mul]; push_cast; ring

/-- the value of a matrix of polynomials -/
noncomputable def ev (x : Fin 3 → ℂ) (A : Matrix (Fin 3) (Fin 3) Po) : Matrix (Fin 3) (Fin 3) ℂ := A.map (eval x)

variable {M : Matrix (Fin 3) (Fin 3) ℂ}

/-- `F(M x) = F(x)` -/
def Inv (M : Matrix (Fin 3) (Fin 3) ℂ) (F : Po) : Prop := ∀ x, eval (M *ᵥ x) F = eval x F

theorem Inv.lin_eq {F : Po} (h : Inv M F) : lin M F = F := MvPolynomial.funext fun x => by rw [eval_lin, h x]

theorem grad_inv {F : Po} (h : Inv M F) (x : Fin 3 → ℂ) : (fun i => eval x (grad F i)) = Mᵀ *ᵥ fun i => eval (M *ᵥ x) (grad F i) := by
  funext i
  have h1 := congrArg (eval x) (pderiv_lin M i F)
  rw [h.lin_eq, map_sum] at h1
  rw [grad, h1]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, grad, map_mul, eval_C]
  exact Finset.sum_congr rfl fun k _ => by rw [eval_lin]

theorem hess_inv {F : Po} (h : Inv M F) (x : Fin 3 → ℂ) : ev x (hess F) = Mᵀ * ev (M *ᵥ x) (hess F) * M := by
  ext i j
  have h0 := pderiv_lin M j F
  rw [h.lin_eq] at h0
  have h1 : eval x (pderiv i (pderiv j F)) = ∑ k, ∑ l, M k j * (M l i * eval (M *ᵥ x) (pderiv l (pderiv k F))) := by
    rw [h0, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Derivation.leibniz, pderiv_C, pderiv_lin, smul_zero, add_zero, smul_eq_mul, map_mul, eval_C, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_mul, eval_C, eval_lin]
  change eval x (pderiv i (pderiv j F)) = _
  rw [h1, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => by rw [Matrix.transpose_apply]; change _ = M l i * eval (M *ᵥ x) (pderiv l (pderiv k F)) * _; ring

theorem ev_adj (x : Fin 3 → ℂ) (A : Matrix (Fin 3) (Fin 3) Po) : ev x (adjugate A) = adjugate (ev x A) := RingHom.map_adjugate (eval x) A

theorem adj_inv (hM : M.det ^ 2 = 1) {A B : Matrix (Fin 3) (Fin 3) ℂ} (h : A = Mᵀ * B * M) : adjugate B = M * adjugate A * Mᵀ := by
  have h1 : M * adjugate M = M.det • (1 : Matrix (Fin 3) (Fin 3) ℂ) := mul_adjugate M
  have h2 : adjugate Mᵀ * Mᵀ = M.det • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by rw [adjugate_mul, det_transpose]
  rw [h, adjugate_mul_distrib, adjugate_mul_distrib]
  calc adjugate B = (M.det ^ 2) • adjugate B := by rw [hM, one_smul]
    _ = (M.det • 1) * adjugate B * (M.det • 1) := by simp [smul_smul, pow_two]
    _ = (M * adjugate M) * adjugate B * (adjugate Mᵀ * Mᵀ) := by rw [h1, h2]
    _ = _ := by simp only [mul_assoc]

theorem polar_inv (hM : M.det ^ 2 = 1) {F G : Po} (hF : Inv M F) (hG : Inv M G) (x : Fin 3 → ℂ) : ev (M *ᵥ x) (polar F G) = M * ev x (polar F G) * Mᵀ := by
  have h0 : ∀ y, ev y (polar F G) = adjugate (ev y (hess F) + ev y (hess G)) - adjugate (ev y (hess F)) - adjugate (ev y (hess G)) := fun y => by
    have h1 : ∀ A B : Matrix (Fin 3) (Fin 3) Po, ev y (A - B) = ev y A - ev y B := fun A B => Matrix.map_sub _ (map_sub (eval y)) A B
    have h2 : ∀ A B : Matrix (Fin 3) (Fin 3) Po, ev y (A + B) = ev y A + ev y B := fun A B => Matrix.map_add _ (map_add (eval y)) A B
    rw [polar, h1, h1, ev_adj, ev_adj, ev_adj, h2]
  rw [h0, h0, adj_inv hM (hess_inv hF x), adj_inv hM (hess_inv hG x), adj_inv hM (A := ev x (hess F) + ev x (hess G)) (B := ev (M *ᵥ x) (hess F) + ev (M *ᵥ x) (hess G))
    (by rw [hess_inv hF x, hess_inv hG x, Matrix.mul_add, Matrix.add_mul])]
  simp only [Matrix.mul_sub, Matrix.sub_mul]

theorem ev_mulVec (x : Fin 3 → ℂ) (A : Matrix (Fin 3) (Fin 3) Po) (v : Fin 3 → Po) : (fun i => eval x ((A *ᵥ v) i)) = ev x A *ᵥ fun i => eval x (v i) := by
  funext i; simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]; rfl

/-- For invariants `F`, `G`, `E` the map `H(F, G) grad E` is equivariant, because the determinants are `± 1`. -/
theorem xi_inv (hM : M.det ^ 2 = 1) {F G E : Po} (hF : Inv M F) (hG : Inv M G) (hE : Inv M E) (x : Fin 3 → ℂ) :
    (fun i => eval (M *ᵥ x) (xi F G E i)) = M *ᵥ fun i => eval x (xi F G E i) := by
  unfold xi
  rw [ev_mulVec, ev_mulVec, polar_inv hM hF hG, grad_inv hE x, mulVec_mulVec, mulVec_mulVec]

theorem dot_inv (hM : M.det ^ 2 = 1) {F G E K : Po} (hF : Inv M F) (hG : Inv M G) (hE : Inv M E) (hK : Inv M K) : Inv M (grad K ⬝ᵥ xi F G E) := fun x => by
  have h0 : ∀ y, eval y (grad K ⬝ᵥ xi F G E) = (fun i => eval y (grad K i)) ⬝ᵥ fun i => eval y (xi F G E i) := fun y => by simp only [dotProduct, map_sum, map_mul]
  rw [h0, h0, xi_inv hM hF hG hE, grad_inv hK x, dotProduct_mulVec, ← mulVec_transpose]

theorem det_inv (hM : M.det ^ 2 = 1) {F : Po} (hF : Inv M F) : Inv M (hess F).det := fun x => by
  have h0 : ∀ y, eval y (hess F).det = (ev y (hess F)).det := fun y => RingHom.map_det (eval y) (hess F)
  rw [h0, h0, hess_inv hF x, det_mul, det_mul, det_transpose]
  linear_combination -(ev (M *ᵥ x) (hess F)).det * hM

theorem Inv.cmul {F : Po} (h : Inv M F) (c : ℂ) : Inv M (C c * F) := fun x => by rw [map_mul, map_mul, eval_C, eval_C, h x]

end Covariance

/-! ## The exact computations -/
section Compute

variable (m : ℤ) {t : ℂ}

/-- equality of two polynomials, a computation -/
def eqS (p q : SP) : Bool := (add 1000000 p (sc m (-1) 0 q)).isEmpty

/-- the substitution of three polynomials -/
def cmpS (L p q r : SP) : SP :=
  L.foldr (fun s acc => add 1000000 (sc m s.2.2.2.1 s.2.2.2.2 (mul m (pw m p s.1) (mul m (pw m q s.2.1) (pw m r s.2.2.1)))) acc) []

def hS (F : SP) (i j : Fin 3) : SP := dd i (dd j F)

/-- `a b - c d` -/
def sub2 (a b c d : SP) : SP := add 1000000 (mul m a b) (sc m (-1) 0 (mul m c d))

/-- the entries of the polarization of the adjugate matrix -/
def polS (F G : SP) (i j : Fin 3) : SP :=
  add 1000000 (sub2 m (hS F (j + 1) (i + 1)) (hS G (j + 2) (i + 2)) (hS F (j + 1) (i + 2)) (hS G (j + 2) (i + 1)))
    (sub2 m (hS G (j + 1) (i + 1)) (hS F (j + 2) (i + 2)) (hS G (j + 1) (i + 2)) (hS F (j + 2) (i + 1)))

def dotS (a b : Fin 3 → SP) : SP := add 1000000 (mul m (a 0) (b 0)) (add 1000000 (mul m (a 1) (b 1)) (mul m (a 2) (b 2)))

def xiS (F G E : SP) (i : Fin 3) : SP := dotS m (polS m F G i) fun j => dd j E

def detS (F : SP) : SP :=
  dotS m (hS F 0) fun j => sub2 m (hS F 1 (j + 1)) (hS F 2 (j + 2)) (hS F 1 (j + 2)) (hS F 2 (j + 1))

variable {m} (ht : t ^ 2 = - t - m)
include ht

theorem eqS_den {p q : SP} (h : eqS m p q = true) : den t p = den t q := by
  have h1 : add 1000000 p (sc m (-1) 0 q) = [] := List.isEmpty_iff.1 h
  have h2 := congrArg (den t) h1
  rw [den_add, den_sc ht, den_nil] at h2
  have h3 : (C (cv t (-1) 0) : Po) = -1 := by simp [cv]
  rw [h3] at h2
  linear_combination h2

theorem eval_cmpS (L p q r : SP) (x : Fin 3 → ℂ) : eval x (den t (cmpS m L p q r)) = eval ![eval x (den t p), eval x (den t q), eval x (den t r)] (den t L) := by
  induction L with
  | nil => simp only [cmpS, List.foldr_nil, den_nil, map_zero]
  | cons s L ih =>
    have h1 : cmpS m (s :: L) p q r = add 1000000 (sc m s.2.2.2.1 s.2.2.2.2 (mul m (pw m p s.1) (mul m (pw m q s.2.1) (pw m r s.2.2.1)))) (cmpS m L p q r) := rfl
    rw [h1, den_add, map_add, ih, den_cons, map_add, den_sc ht, den_mul ht, den_mul ht, den_pw ht, den_pw ht, den_pw ht]
    congr 1
    simp only [dt, map_mul, map_pow, eval_C, eval_X]
    simp [mul_assoc]

omit ht in
theorem den_hS (F : SP) (i j : Fin 3) : den t (hS F i j) = hess (den t F) i j := by
  rw [hS, den_dd, den_dd]; rfl

theorem den_sub2 (a b c d : SP) : den t (sub2 m a b c d) = den t a * den t b - den t c * den t d := by
  rw [sub2, den_add, den_sc ht, den_mul ht, den_mul ht]; simp [cv]; ring

theorem den_dotS (a b : Fin 3 → SP) : den t (dotS m a b) = (fun i => den t (a i)) ⬝ᵥ fun i => den t (b i) := by
  rw [dotS, den_add, den_add, den_mul ht, den_mul ht, den_mul ht, dotProduct, Fin.sum_univ_three]; ring

omit ht in
theorem adj_entry {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) (i j : Fin 3) :
    adjugate A i j = A (j + 1) (i + 1) * A (j + 2) (i + 2) - A (j + 1) (i + 2) * A (j + 2) (i + 1) := by
  rw [adjugate_fin_three]
  fin_cases i <;> fin_cases j <;> simp <;> ring

omit ht in
theorem polar_entry (F G : Po) (i j : Fin 3) : polar F G i j =
    hess F (j + 1) (i + 1) * hess G (j + 2) (i + 2) - hess F (j + 1) (i + 2) * hess G (j + 2) (i + 1) +
      (hess G (j + 1) (i + 1) * hess F (j + 2) (i + 2) - hess G (j + 1) (i + 2) * hess F (j + 2) (i + 1)) := by
  rw [polar, Matrix.sub_apply, Matrix.sub_apply, adj_entry, adj_entry, adj_entry]
  simp only [Matrix.add_apply]; ring

theorem den_xiS (F G E : SP) (i : Fin 3) : den t (xiS m F G E i) = xi (den t F) (den t G) (den t E) i := by
  rw [xiS, den_dotS ht, xi, Matrix.mulVec]
  congr 1
  · funext j
    rw [polar_entry, polS, den_add, den_sub2 ht, den_sub2 ht]
    simp only [den_hS]
  · funext j; exact den_dd j E

theorem den_detS (F : SP) : den t (detS m F) = (hess (den t F)).det := by
  rw [detS, den_dotS ht, det_fin_three, dotProduct, Fin.sum_univ_three]
  simp only [den_sub2 ht, den_hS]
  have e1 : (0 : Fin 3) + 1 = 1 := rfl
  have e2 : (0 : Fin 3) + 2 = 2 := rfl
  have e3 : (1 : Fin 3) + 1 = 2 := rfl
  have e4 : (1 : Fin 3) + 2 = 0 := rfl
  have e5 : (2 : Fin 3) + 1 = 0 := rfl
  have e6 : (2 : Fin 3) + 2 = 1 := rfl
  rw [e1, e2, e3, e4, e5, e6]; ring

omit ht in
/-- the value of a list at a point with integer coordinates -/
def evZ (p : SP) (x y z : ℤ) : ℤ × ℤ := p.foldr (fun u r => let w := x ^ u.1 * y ^ u.2.1 * z ^ u.2.2.1; (u.2.2.2.1 * w + r.1, u.2.2.2.2 * w + r.2)) (0, 0)

omit ht in
theorem evZ_den (p : SP) (x y z : ℤ) : eval ![(x : ℂ), y, z] (den t p) = cv t (evZ p x y z).1 (evZ p x y z).2 := by
  induction p with
  | nil => rw [den_nil, map_zero]; simp [evZ, cv]
  | cons u p ih =>
    have h1 : evZ (u :: p) x y z = (u.2.2.2.1 * (x ^ u.1 * y ^ u.2.1 * z ^ u.2.2.1) + (evZ p x y z).1, u.2.2.2.2 * (x ^ u.1 * y ^ u.2.1 * z ^ u.2.2.1) + (evZ p x y z).2) := rfl
    rw [den_cons, map_add, ih, h1]
    simp only [dt, cv, map_mul, map_pow, eval_C, eval_X]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast; ring

end Compute

/-! ## A system that is not reduced from one line -/
section Line

/-- Scaling of the argument. -/
theorem eval_smul {D : ℕ} {p : Po} (hp : p.IsHomogeneous D) (s : ℂ) (x : Fin 3 → ℂ) : eval (s • x) p = s ^ D * eval x p := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h1 : ∑ i, d i = D := by
    have := hp (mem_support_iff.1 hd)
    rwa [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Finset.sum_congr rfl fun i _ => by rw [Pi.one_apply, smul_eq_mul, mul_one]] at this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1]
  ring

/-- Let `T` be equivariant and homogeneous of degree `D + 1`, `D ≥ 1`, with the only zero `0`. Let `T(p) = τ p`, and let `dT(p) u = τ u` for all `u` in a set `U` that contains a vector `≠ 0`; `τ, p ≠ 0`.
Then the line of `p` has a fixed point `≠ 0`, at which `dT` has the eigenvalue `1` on `U`. So `T` is a system that is not reduced. -/
theorem notRed_of_line {W : Subgroup (GL (Fin 3) ℂ)} {D : ℕ} (hD : 1 ≤ D) {T : Fin 3 → Po} (hT : IsSystem W (D + 1) T) {p : Fin 3 → ℂ} {U : Set (Fin 3 → ℂ)} {τ : ℂ} (hτ : τ ≠ 0) (hp : p ≠ 0) (hU : ∃ u ∈ U, u ≠ 0)
    (h1 : ∀ i, eval p (T i) = τ * p i) (h2 : ∀ u ∈ U, (Matrix.of fun i j => eval p (pderiv j (T i))) *ᵥ u = τ • u) :
    (∃ s : ℂ, s • p ≠ 0 ∧ (∀ i, eval (s • p) (T i) = (s • p) i) ∧ ∀ u ∈ U, (Matrix.of fun i j => eval (s • p) (pderiv j (T i))) *ᵥ u = u) ∧ NotRed W (D + 1) := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (τ⁻¹) (n := D) (by omega)
  have hs0 : s ≠ 0 := fun h => by rw [h, zero_pow (by omega)] at hs; exact inv_ne_zero hτ hs.symm
  have h3 : ∀ i, eval (s • p) (T i) = (s • p) i := fun i => by
    rw [eval_smul (hT.1.1 i), h1, pow_succ, hs, Pi.smul_apply, smul_eq_mul]; field_simp
  have h4 : ∀ u ∈ U, (Matrix.of fun i j => eval (s • p) (pderiv j (T i))) *ᵥ u = u := fun u hu => by
    have h5 : (Matrix.of fun i j => eval (s • p) (pderiv j (T i))) = τ⁻¹ • Matrix.of fun i j => eval p (pderiv j (T i)) := by
      ext i j
      have h6 : (pderiv j (T i)).IsHomogeneous D := by simpa using (hT.1.1 i).pderiv (i := j)
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      rw [eval_smul h6, hs]
    rw [h5, smul_mulVec, h2 u hu, smul_smul, inv_mul_cancel₀ hτ, one_smul]
  obtain ⟨u, hu, hu0⟩ := hU
  exact ⟨⟨s, smul_ne_zero hs0 hp, h3, h4⟩, ⟨⟨T, hT.1⟩, hT, fun h => hu0 (h.2 (s • p) h3 u (h4 u hu))⟩⟩

/-- the columns of the differential on a coordinate plane or line -/
theorem col_sum {A : Matrix (Fin 3) (Fin 3) ℂ} {τ : ℂ} {u : Fin 3 → ℂ} (h : ∀ i j, u j ≠ 0 → A i j = if i = j then τ else 0) : A *ᵥ u = τ • u := by
  funext i
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_eq_single i]
  · by_cases hu : u i = 0
    · rw [hu, mul_zero, mul_zero]
    · rw [h i i hu, ite_eq_left rfl]
  · intro j _ hj
    by_cases hu : u j = 0
    · rw [hu, mul_zero]
    · rw [h i j hu, ite_eq_right (Ne.symm hj), zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

end Line

/-! ## The construction for `G₂₄` and `G₂₇` -/
section Forms

variable (f1 : Po) (c2 c3 : ℂ)

/-- the invariant `f₂`, a multiple of the Hessian determinant of `f₁` -/
noncomputable def inv2 : Po := C c2⁻¹ * (hess f1).det
/-- the invariant `f₃`, a multiple of `(grad f₂)ᵀ ξ₂` with `ξ₂ = H(f₁, f₁) grad f₂` -/
noncomputable def inv3 : Po := C c3⁻¹ * (grad (inv2 f1 c2) ⬝ᵥ xi f1 f1 (inv2 f1 c2))

theorem grad_C (c : ℂ) (F : Po) (i : Fin 3) : grad (C c * F) i = C c * grad F i := by
  rw [grad, grad, Derivation.leibniz, pderiv_C]; simp

theorem hess_C (c : ℂ) (F : Po) (i j : Fin 3) : hess (C c * F) i j = C c * hess F i j := by
  change pderiv i (pderiv j (C c * F)) = C c * pderiv i (pderiv j F)
  have h : ∀ (k : Fin 3) (G : Po), pderiv k (C c * G) = C c * pderiv k G := fun k G => grad_C c G k
  rw [h, h]

theorem xi_C (a b : ℂ) (F G E : Po) (i : Fin 3) : xi F (C a * G) (C b * E) i = C (a * b) * xi F G E i := by
  simp only [xi, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [polar_entry, polar_entry, grad_C, C_mul]
  simp only [hess_C]; ring

theorem xi_C' (b : ℂ) (F E : Po) (i : Fin 3) : xi F F (C b * E) i = C b * xi F F E i := by
  simp only [xi, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [grad_C]; ring

theorem inv3_eq (f1 : Po) (c2 c3 : ℂ) : inv3 f1 c2 c3 = C c3⁻¹ * (C c2⁻¹ * C c2⁻¹ * (grad (hess f1).det ⬝ᵥ xi f1 f1 (hess f1).det)) := by
  rw [inv3, inv2]
  congr 1
  simp only [dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [grad_C, xi_C']; ring

/-- The system and its multiple with integral coefficients. -/
theorem scale_sys (f1 : Po) {c2 c3 : ℂ} (h3 : c3 ≠ 0) (κ : ℂ) (i : Fin 3) :
    f1 * xi f1 (inv2 f1 c2) (inv2 f1 c2) i + C κ * inv2 f1 c2 * xi f1 f1 (inv2 f1 c2) i + inv3 f1 c2 c3 * X i =
      C (c2⁻¹ * c2⁻¹ * c3⁻¹) * (C c3 * (f1 * xi f1 (hess f1).det (hess f1).det i) + (C (κ * c3) * ((hess f1).det * xi f1 f1 (hess f1).det i) +
        (grad (hess f1).det ⬝ᵥ xi f1 f1 (hess f1).det) * X i)) := by
  have h : (C c3⁻¹ : Po) * C c3 = 1 := by rw [← C_mul, inv_mul_cancel₀ h3, C_1]
  rw [inv3_eq, inv2, xi_C, xi_C']
  simp only [C_mul]
  linear_combination -(C c2⁻¹ * C c2⁻¹ * (f1 * xi f1 (hess f1).det (hess f1).det i + C κ * ((hess f1).det * xi f1 f1 (hess f1).det i))) * h

variable {f1 c2 c3} {M : Matrix (Fin 3) (Fin 3) ℂ}

theorem inv2_inv (hM : M.det ^ 2 = 1) (h : Inv M f1) : Inv M (inv2 f1 c2) := (det_inv hM h).cmul _
theorem inv3_inv (hM : M.det ^ 2 = 1) (h : Inv M f1) : Inv M (inv3 f1 c2 c3) := (dot_inv hM h h (inv2_inv hM h) (inv2_inv hM h)).cmul _

end Forms

/-- the group that is generated by the reflections of order 2 that fix the polynomial `F` -/
def ReflGroup (F : Po) : Subgroup (GL (Fin 3) ℂ) :=
  Subgroup.closure {g | (1 - (g : Matrix (Fin 3) (Fin 3) ℂ)).rank = 1 ∧ (g : Matrix (Fin 3) (Fin 3) ℂ).det = -1 ∧ ∀ x, eval ((g : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ x) F = eval x F}

theorem reflGroup_mem {F : Po} {g : GL (Fin 3) ℂ} (hg : g ∈ ReflGroup F) : (g : Matrix (Fin 3) (Fin 3) ℂ).det ^ 2 = 1 ∧ Inv (g : Matrix (Fin 3) (Fin 3) ℂ) F := by
  induction hg using Subgroup.closure_induction with
  | mem g h => exact ⟨by rw [h.2.1]; norm_num, h.2.2⟩
  | one => exact ⟨by simp, fun x => by simp⟩
  | mul a b _ _ ha hb => exact ⟨by rw [Units.val_mul, det_mul, mul_pow, ha.1, hb.1, one_mul], fun x => by rw [Units.val_mul, ← mulVec_mulVec, ha.2, hb.2]⟩
  | inv a _ ha =>
    have h1 : (a : Matrix (Fin 3) (Fin 3) ℂ) * ((a⁻¹ : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) = 1 := by rw [← Units.val_mul, mul_inv_cancel]; rfl
    refine ⟨?_, fun x => ?_⟩
    · have h2 := congrArg (fun A => det A ^ 2) h1
      simp only [det_mul, mul_pow, ha.1, one_mul, det_one, one_pow] at h2
      exact h2
    · rw [← ha.2, mulVec_mulVec, h1, one_mulVec]

/-! ## The group `G₂₄` -/
section G24

/-- `f₁` -/
def f24L : SP := [(4, 0, 0, 1, 0), (2, 2, 0, 0, 3), (2, 0, 2, 0, 3), (0, 4, 0, 1, 0), (0, 2, 2, 0, 3), (0, 0, 4, 1, 0)]
/-- the Hessian determinant of `f₁` -/
def d24L : SP := [(6, 0, 0, -864, -432), (4, 2, 0, -2160, 1080), (4, 0, 2, -2160, 1080), (2, 4, 0, -2160, 1080), (2, 2, 2, 17280, 0), (2, 0, 4, -2160, 1080), (0, 6, 0, -864, -432), (0, 4, 2, -2160, 1080), (0, 2, 4, -2160, 1080), (0, 0, 6, -864, -432)]
/-- a multiple of `f₃` -/
def e24L : SP := [(14, 0, 0, 967458816, -2418647040), (12, 2, 0, 1881169920, 1316818944), (12, 0, 2, 1881169920, 1316818944), (10, 4, 0, 59633086464, 52578699264), (10, 2, 2, -252453003264, -338046234624), (10, 0, 4, 59633086464, 52578699264), (8, 6, 0, 158582624256, 100172298240), (8, 4, 2, -538955182080, 218686003200), (8, 2, 4, -538955182080, 218686003200), (8, 0, 6, 158582624256, 100172298240), (6, 8, 0, 158582624256, 100172298240), (6, 6, 2, 1649033551872, 338046234624), (6, 4, 4, -818308915200, -753408552960), (6, 2, 6, 1649033551872, 338046234624), (6, 0, 8, 158582624256, 100172298240), (4, 10, 0, 59633086464, 52578699264), (4, 8, 2, -538955182080, 218686003200), (4, 6, 4, -818308915200, -753408552960), (4, 4, 6, -818308915200, -753408552960), (4, 2, 8, -538955182080, 218686003200), (4, 0, 10, 59633086464, 52578699264), (2, 12, 0, 1881169920, 1316818944), (2, 10, 2, -252453003264, -338046234624), (2, 8, 4, -538955182080, 218686003200), (2, 6, 6, 1649033551872, 338046234624), (2, 4, 8, -538955182080, 218686003200), (2, 2, 10, -252453003264, -338046234624), (2, 0, 12, 1881169920, 1316818944), (0, 14, 0, 967458816, -2418647040), (0, 12, 2, 1881169920, 1316818944), (0, 10, 4, 59633086464, 52578699264), (0, 8, 6, 158582624256, 100172298240), (0, 6, 8, 158582624256, 100172298240), (0, 4, 10, 59633086464, 52578699264), (0, 2, 12, 1881169920, 1316818944), (0, 0, 14, 967458816, -2418647040)]
/-- a multiple of the first coordinate of the system -/
def t24x : SP := [(15, 0, 0, 1219965566976, -263632527360), (13, 2, 0, 4268374548480, 12089714724864), (13, 0, 2, 4268374548480, 12089714724864), (11, 4, 0, 44553064034304, 22096127821824), (11, 2, 2, 98892726460416, -14153358127104), (11, 0, 4, 44553064034304, 22096127821824), (9, 6, 0, -58251743391744, -31035071047680), (9, 4, 2, 275868865843200, 172249794017280), (9, 2, 4, 275868865843200, 172249794017280), (9, 0, 6, -58251743391744, -31035071047680), (7, 8, 0, 73298469113856, 129313971763200), (7, 6, 2, 830567747100672, 580581145718784), (7, 4, 4, 753741520035840, 160763840778240), (7, 2, 6, 830567747100672, 580581145718784), (7, 0, 8, 73298469113856, 129313971763200), (5, 10, 0, -51443036983296, 23162751166464), (5, 8, 2, -1217403816652800, -53874355046400), (5, 6, 4, 71102579466240, -317083417620480), (5, 4, 6, 71102579466240, -317083417620480), (5, 2, 8, -1217403816652800, -53874355046400), (5, 0, 10, -51443036983296, 23162751166464), (3, 12, 0, 35555992657920, -20620067844096), (3, 10, 2, -93099475574784, -12020111437824), (3, 8, 4, -460101241958400, -547720963614720), (3, 6, 6, -1322589244612608, -1272499145035776), (3, 4, 8, -460101241958400, -547720963614720), (3, 2, 10, -93099475574784, -12020111437824), (3, 0, 12, 35555992657920, -20620067844096), (1, 14, 0, 1219965566976, -263632527360), (1, 12, 2, -140792400322560, -34841712439296), (1, 10, 4, -8778103197696, -220027371411456), (1, 8, 6, 173561063510016, 322372797143040), (1, 6, 8, 173561063510016, 322372797143040), (1, 4, 10, -8778103197696, -220027371411456), (1, 2, 12, -140792400322560, -34841712439296), (1, 0, 14, 1219965566976, -263632527360)]
/-- a multiple of the second coordinate of the system -/
def t24y : SP := [(14, 1, 0, 1219965566976, -263632527360), (12, 3, 0, 35555992657920, -20620067844096), (12, 1, 2, -140792400322560, -34841712439296), (10, 5, 0, -51443036983296, 23162751166464), (10, 3, 2, -93099475574784, -12020111437824), (10, 1, 4, -8778103197696, -220027371411456), (8, 7, 0, 73298469113856, 129313971763200), (8, 5, 2, -1217403816652800, -53874355046400), (8, 3, 4, -460101241958400, -547720963614720), (8, 1, 6, 173561063510016, 322372797143040), (6, 9, 0, -58251743391744, -31035071047680), (6, 7, 2, 830567747100672, 580581145718784), (6, 5, 4, 71102579466240, -317083417620480), (6, 3, 6, -1322589244612608, -1272499145035776), (6, 1, 8, 173561063510016, 322372797143040), (4, 11, 0, 44553064034304, 22096127821824), (4, 9, 2, 275868865843200, 172249794017280), (4, 7, 4, 753741520035840, 160763840778240), (4, 5, 6, 71102579466240, -317083417620480), (4, 3, 8, -460101241958400, -547720963614720), (4, 1, 10, -8778103197696, -220027371411456), (2, 13, 0, 4268374548480, 12089714724864), (2, 11, 2, 98892726460416, -14153358127104), (2, 9, 4, 275868865843200, 172249794017280), (2, 7, 6, 830567747100672, 580581145718784), (2, 5, 8, -1217403816652800, -53874355046400), (2, 3, 10, -93099475574784, -12020111437824), (2, 1, 12, -140792400322560, -34841712439296), (0, 15, 0, 1219965566976, -263632527360), (0, 13, 2, 4268374548480, 12089714724864), (0, 11, 4, 44553064034304, 22096127821824), (0, 9, 6, -58251743391744, -31035071047680), (0, 7, 8, 73298469113856, 129313971763200), (0, 5, 10, -51443036983296, 23162751166464), (0, 3, 12, 35555992657920, -20620067844096), (0, 1, 14, 1219965566976, -263632527360)]
/-- a multiple of the third coordinate of the system -/
def t24z : SP := [(14, 0, 1, 1219965566976, -263632527360), (12, 2, 1, -140792400322560, -34841712439296), (12, 0, 3, 35555992657920, -20620067844096), (10, 4, 1, -8778103197696, -220027371411456), (10, 2, 3, -93099475574784, -12020111437824), (10, 0, 5, -51443036983296, 23162751166464), (8, 6, 1, 173561063510016, 322372797143040), (8, 4, 3, -460101241958400, -547720963614720), (8, 2, 5, -1217403816652800, -53874355046400), (8, 0, 7, 73298469113856, 129313971763200), (6, 8, 1, 173561063510016, 322372797143040), (6, 6, 3, -1322589244612608, -1272499145035776), (6, 4, 5, 71102579466240, -317083417620480), (6, 2, 7, 830567747100672, 580581145718784), (6, 0, 9, -58251743391744, -31035071047680), (4, 10, 1, -8778103197696, -220027371411456), (4, 8, 3, -460101241958400, -547720963614720), (4, 6, 5, 71102579466240, -317083417620480), (4, 4, 7, 753741520035840, 160763840778240), (4, 2, 9, 275868865843200, 172249794017280), (4, 0, 11, 44553064034304, 22096127821824), (2, 12, 1, -140792400322560, -34841712439296), (2, 10, 3, -93099475574784, -12020111437824), (2, 8, 5, -1217403816652800, -53874355046400), (2, 6, 7, 830567747100672, 580581145718784), (2, 4, 9, 275868865843200, 172249794017280), (2, 2, 11, 98892726460416, -14153358127104), (2, 0, 13, 4268374548480, 12089714724864), (0, 14, 1, 1219965566976, -263632527360), (0, 12, 3, 35555992657920, -20620067844096), (0, 10, 5, -51443036983296, 23162751166464), (0, 8, 7, 73298469113856, 129313971763200), (0, 6, 9, -58251743391744, -31035071047680), (0, 4, 11, 44553064034304, 22096127821824), (0, 2, 13, 4268374548480, 12089714724864), (0, 0, 15, 1219965566976, -263632527360)]
/-- the relation of the system with the gradient of the invariant number 1 -/
def r24_1 : SP := [(3, 1, 0, 1612431360, -4031078400), (1, 0, 1, 4324, 2160), (0, 3, 0, -8640, -4320)]
/-- the relation of the system with the gradient of the invariant number 2 -/
def r24_2 : SP := [(5, 0, 0, -852602105364480, -275841857617920), (2, 2, 0, -4568555520, 11421388800), (0, 1, 1, -2154, -1080)]
/-- the relation of the system with the gradient of the invariant number 3 -/
def r24_3 : SP := [(7, 0, 0, 6239843737707479040, 283912890065690296320), (4, 2, 0, 6820816842915840, 2206734860943360), (2, 1, 1, -8599633920, 21499084800), (1, 4, 0, 15407677440, -38519193600), (0, 0, 2, 14, 0)]

def t24 (i : Fin 3) : SP := match i with | 0 => t24x | 1 => t24y | 2 => t24z

/-- `α = (-1 + √-7)/2` -/
noncomputable def al : ℂ := (-1 + Real.sqrt 7 * Complex.I) / 2

theorem al_sq : al ^ 2 = - al - ((2 : ℤ) : ℂ) := by
  have h : ((Real.sqrt 7 : ℝ) : ℂ) ^ 2 = 7 := by rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [al]; push_cast
  linear_combination (-1 / 4 : ℂ) * h + (Real.sqrt 7 : ℂ) ^ 2 / 4 * Complex.I_sq

/-- `f₁ = x⁴ + y⁴ + z⁴ + 3 α (x² y² + y² z² + z² x²)` -/
noncomputable def f24 : Po := X 0 ^ 4 + X 1 ^ 4 + X 2 ^ 4 + C (3 * al) * (X 0 ^ 2 * X 1 ^ 2 + X 1 ^ 2 * X 2 ^ 2 + X 2 ^ 2 * X 0 ^ 2)

/-- `G₂₄`: the group that is generated by the reflections of order 2 that fix `f₁` -/
noncomputable def G24 : Subgroup (GL (Fin 3) ℂ) := ReflGroup f24

/-- the factor of the Hessian determinant -/
noncomputable def c24 : ℂ := -864 - 432 * al
/-- the factor of `(grad f₂)ᵀ ξ₂` -/
noncomputable def e24 : ℂ := -5184 - 2592 * al

noncomputable def f24_2 : Po := inv2 f24 c24
noncomputable def f24_3 : Po := inv3 f24 c24 e24

/-- the system `T = f₁ ξ₁ + (5/12) f₂ ξ₂ + f₃ id` of degree 15 -/
noncomputable def T24 (i : Fin 3) : Po := f24 * xi f24 f24_2 f24_2 i + C (5 / 12) * f24_2 * xi f24 f24 f24_2 i + f24_3 * X i

theorem ck24a : eqS 2 (detS 2 f24L) d24L = true := by decide +kernel
theorem ck24b : eqS 2 (dotS 2 (fun j => dd j d24L) (xiS 2 f24L f24L d24L)) e24L = true := by decide +kernel
/-- the variables -/
def vS (i : Fin 3) : SP := match i with | 0 => [(1, 0, 0, 1, 0)] | 1 => [(0, 1, 0, 1, 0)] | 2 => [(0, 0, 1, 1, 0)]
theorem ck24c : ∀ i, eqS 2 (add 1000000 (sc 2 (-5184) (-2592) (mul 2 f24L (xiS 2 f24L d24L d24L i))) (add 1000000 (sc 2 (-2160) (-1080) (mul 2 d24L (xiS 2 f24L f24L d24L i))) (mul 2 e24L (vS i)))) (t24 i) = true := by decide +kernel
theorem ck24d : eqS 2 (dotS 2 (fun j => dd j f24L) t24) (cmpS 2 r24_1 f24L d24L e24L) = true := by decide +kernel
theorem ck24e : eqS 2 (dotS 2 (fun j => dd j d24L) t24) (cmpS 2 r24_2 f24L d24L e24L) = true := by decide +kernel
theorem ck24f : eqS 2 (dotS 2 (fun j => dd j e24L) t24) (cmpS 2 r24_3 f24L d24L e24L) = true := by decide +kernel

/-- the relations of `f₁`, `f₂`, `f₃` with the elementary symmetric functions of `x²`, `y²`, `z²` -/
def e1S : SP := [(2, 0, 0, 1, 0), (0, 2, 0, 1, 0), (0, 0, 2, 1, 0)]
def e2S : SP := [(2, 2, 0, 1, 0), (2, 0, 2, 1, 0), (0, 2, 2, 1, 0)]
def e3S : SP := [(2, 2, 2, 1, 0)]
def g24_1 : SP := [(2, 0, 0, 1, 0), (0, 1, 0, -2, 3)]
def g24_2 : SP := [(3, 0, 0, -864, -432), (1, 1, 0, 432, 2376), (0, 0, 1, 21168, -4536)]
def g24_3 : SP := [(7, 0, 0, 967458816, -2418647040), (5, 1, 0, -4891041792, 18247348224), (4, 0, 1, -366828134400, -461450981376), (3, 2, 0, 63771660288, 12133545984), (2, 1, 1, 349521371136, 1648469200896), (1, 3, 0, -17682997248, -34049175552), (1, 0, 2, -4212503801856, -2889759172608), (0, 2, 1, 2235958566912, -744002703360)]
theorem ck24g : eqS 2 f24L (cmpS 2 g24_1 e1S e2S e3S) = true := by decide +kernel
theorem ck24h : eqS 2 d24L (cmpS 2 g24_2 e1S e2S e3S) = true := by decide +kernel
theorem ck24i : eqS 2 e24L (cmpS 2 g24_3 e1S e2S e3S) = true := by decide +kernel

theorem f24_den : den al f24L = f24 := by
  simp only [f24L, den, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dt, cv, f24]
  simp; ring

theorem d24_den : den al d24L = (hess f24).det := by rw [← eqS_den al_sq ck24a, den_detS al_sq, f24_den]

theorem e24_den : den al e24L = grad (hess f24).det ⬝ᵥ xi f24 f24 (hess f24).det := by
  rw [← eqS_den al_sq ck24b, den_dotS al_sq]
  congr 1
  · funext j; rw [den_dd, d24_den]; rfl
  · funext j; rw [den_xiS al_sq, f24_den, d24_den]

theorem v_den (t : ℂ) (i : Fin 3) : den t (vS i) = X i := by
  fin_cases i <;> simp [vS, den, dt, cv]

/-- the norm of a number `a + b α` with integers `a`, `b` -/
theorem al_ne (a b : ℤ) (h : a ^ 2 - a * b + 2 * b ^ 2 ≠ 0) : (a : ℂ) + b * al ≠ 0 := fun h0 => h (by
  have h1 : ((a ^ 2 - a * b + 2 * b ^ 2 : ℤ) : ℂ) = 0 := by
    have := al_sq
    push_cast at this ⊢
    linear_combination ((a : ℂ) - b - b * al) * h0 + (b : ℂ) ^ 2 * this
  exact_mod_cast h1)

theorem c24_ne : c24 ≠ 0 := by have := al_ne (-864) (-432) (by norm_num); rw [c24]; push_cast at this; convert this using 1; ring
theorem e24_ne : e24 ≠ 0 := by have := al_ne (-5184) (-2592) (by norm_num); rw [e24]; push_cast at this; convert this using 1; ring

theorem T24_den (i : Fin 3) : T24 i = C (c24⁻¹ * c24⁻¹ * e24⁻¹) * den al (t24 i) := by
  rw [T24, f24_3, f24_2, scale_sys f24 e24_ne, ← eqS_den al_sq (ck24c i), den_add, den_add, den_sc al_sq, den_sc al_sq, den_mul al_sq, den_mul al_sq, den_mul al_sq, den_xiS al_sq, den_xiS al_sq,
    f24_den, d24_den, e24_den, v_den]
  have h1 : cv al (-5184) (-2592) = e24 := by rw [cv, e24]; push_cast; ring
  have h2 : cv al (-2160) (-1080) = 5 / 12 * e24 := by rw [cv, e24]; push_cast; ring
  rw [h1, h2]

theorem r24_ne : c24⁻¹ * c24⁻¹ * e24⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero (inv_ne_zero c24_ne) (inv_ne_zero c24_ne)) (inv_ne_zero e24_ne)

/-- `f₁`, `f₂`, `f₃` have the only common zero `0`. -/
theorem zero24_inv {x : Fin 3 → ℂ} (h1 : eval x (den al f24L) = 0) (h2 : eval x (den al d24L) = 0) (h3 : eval x (den al e24L) = 0) : x = 0 := by
  have hal := al_sq
  rw [eqS_den al_sq ck24g, eval_cmpS al_sq] at h1
  rw [eqS_den al_sq ck24h, eval_cmpS al_sq] at h2
  rw [eqS_den al_sq ck24i, eval_cmpS al_sq] at h3
  have e1 : eval x (den al e1S) = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by simp [eval_den, e1S, cv]; ring
  have e2 : eval x (den al e2S) = x 0 ^ 2 * x 1 ^ 2 + x 0 ^ 2 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 2 := by simp [eval_den, e2S, cv]; ring
  have e3 : eval x (den al e3S) = x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 := by simp [eval_den, e3S, cv]
  rw [e1, e2, e3] at h1 h2 h3
  generalize hp : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = p at h1 h2 h3
  generalize hq : x 0 ^ 2 * x 1 ^ 2 + x 0 ^ 2 * x 2 ^ 2 + x 1 ^ 2 * x 2 ^ 2 = q at h1 h2 h3
  generalize hr : x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 = r at h1 h2 h3
  simp only [eval_den, g24_1, g24_2, g24_3, cv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3
  push_cast at h1 h2 h3 hal
  have h4 : p ^ 7 = 0 := by linear_combination (-63/1024*p^5*al + 467/512*p^5 - 5373/2048*p^3*q*al + 2169/1024*p^3*q - 3941/1024*p^2*r*al - 10815/512*p^2*r - 29995/4096*p*q^2*al - 26481/2048*p*q^2 + 326361/4096*q*r*al - 6181/2048*q*r) * h1 + (49/884736*p*r*al - 245/49152*p*r + 14357/884736*q^2*al + 6223/442368*q^2) * h2 + (1/55037657088*al) * h3 + (45/1024*p^7 - 301/2048*p^5*q + 4305/512*p^4*r + 60049/4096*p^3*q^2 - 75929/4096*p^2*q*r - 511/32*p*q^3 + 108045/2048*p*r^2 - 77777/512*q^2*r) * hal
  have hp0 : p = 0 := pow_eq_zero_iff (by norm_num) |>.1 h4
  rw [hp0] at h1 h2
  have hq0 : q = 0 := by
    have h5 := al_ne (-2) 3 (by norm_num)
    push_cast at h5
    exact (mul_eq_zero.1 (show (-2 + 3 * al) * q = 0 by linear_combination h1)).resolve_left h5
  rw [hq0] at h2
  have hr0 : r = 0 := by
    have h5 := al_ne 21168 (-4536) (by norm_num)
    push_cast at h5
    exact (mul_eq_zero.1 (show (21168 + -4536 * al) * r = 0 by linear_combination h2)).resolve_left h5
  rw [hp0] at hp; rw [hq0] at hq; rw [hr0] at hr
  funext i
  have h6 : (x i) ^ 6 = 0 := by
    fin_cases i
    · change x 0 ^ 6 = 0; linear_combination x 0 ^ 4 * hp - x 0 ^ 2 * hq + hr
    · change x 1 ^ 6 = 0; linear_combination x 1 ^ 4 * hp - x 1 ^ 2 * hq + hr
    · change x 2 ^ 6 = 0; linear_combination x 2 ^ 4 * hp - x 2 ^ 2 * hq + hr
  exact pow_eq_zero_iff (by norm_num) |>.1 h6

/-- the sum of the products with the coordinates of the system is `0` at a zero of the system -/
theorem dot_zero {m : ℤ} {t : ℂ} (ht : t ^ 2 = - t - m) {T : Fin 3 → SP} {x : Fin 3 → ℂ} (h : ∀ i, eval x (den t (T i)) = 0) (a : Fin 3 → SP) : eval x (den t (dotS m a T)) = 0 := by
  rw [den_dotS ht, dotProduct, map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_mul, h, mul_zero]

theorem T24_zero (x : Fin 3 → ℂ) (h : ∀ i, eval x (T24 i) = 0) : x = 0 := by
  have hal := al_sq
  have h0 : ∀ i, eval x (den al (t24 i)) = 0 := fun i => by
    have := h i
    rw [T24_den, map_mul, eval_C] at this
    exact (mul_eq_zero.1 this).resolve_left r24_ne
  have h1 := dot_zero al_sq h0 fun j => dd j f24L
  have h2 := dot_zero al_sq h0 fun j => dd j d24L
  have h3 := dot_zero al_sq h0 fun j => dd j e24L
  rw [eqS_den al_sq ck24d, eval_cmpS al_sq] at h1
  rw [eqS_den al_sq ck24e, eval_cmpS al_sq] at h2
  rw [eqS_den al_sq ck24f, eval_cmpS al_sq] at h3
  have key : eval x (den al f24L) = 0 ∧ eval x (den al d24L) = 0 := by
    generalize eval x (den al f24L) = a at *
    generalize eval x (den al d24L) = d at *
    generalize eval x (den al e24L) = e at *
    simp only [eval_den, r24_1, r24_2, r24_3, cv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3
    push_cast at h1 h2 h3 hal
    have h4 : a ^ 10 = 0 := by linear_combination (12252195487954866661274005301/10494882194311742760597791868643545112903680*a^4*d*al - 25621182019093850360453164073/10494882194311742760597791868643545112903680*a^4*d + 1515960508130537412663571/3581434321611400559458381366297111704046695088128*a^2*e*al + 4417990728888023969188289/3581434321611400559458381366297111704046695088128*a^2*e - 145622943004263771204378899/279799556375890668707686044241961851878648053760*a*d^3*al - 993326393960384065533357127/1958596894631234680953802309693732963150536376320*a*d^3) * h1 + (5773325517872944537089560659/15742323291467614140896687802965317669355520*a^5*al - 12075660036178073110433257087/15742323291467614140896687802965317669355520*a^5 + 101625916896926291002407973/839398669127672006123058132725885555635944161280*a^2*d^2*al + 693587050433622455872100369/5875790683893704042861406929081198889451609128960*a^2*d^2 - 45409294035118021639139/111396933139401003001393494017305362442668404021133312*d*e*al + 104175542780369207111563/556984665697005015006967470086526812213342020105666560*d*e) * h2 + (-3205849628498153683612667971/12535020125639901958104334782039890964163432808448*a^3*al - 3138610629146973505015883729/12535020125639901958104334782039890964163432808448*a^3 - 4377944092192834417389613/259926177325269007003251486040379179032892942715977728*d^2*al + 119135749121364984303501317/1299630886626345035016257430201895895164464713579888640*d^2) * h3 + (129291561602145792707381084399/744025049614301726492585312256*a^10 + 350505689917682872526045629/312966786309285000912739837673472*a^7*d^2 + 786979392029473971710675489111/233219604318038728013284263747634335842304*a^5*d*e - 35637638315889632647926490831/4318881561445161629875634513845080293376*a^4*d^4 - 7579802540652687063317855/8290357225952316109857364273835906722330312704*a^3*e^2 + 70663185828863270709138258617/43524375436249659576751162437638510292234141696*a^2*d^3*e - 2335117723953871041509363407/806006952523141844013910415511824264671002624*a*d^6 - 227046470175590108195695/515726542312041680562006916746784085382724092690432*d^2*e^2) * hal
    have ha : a = 0 := pow_eq_zero_iff (by norm_num) |>.1 h4
    refine ⟨ha, ?_⟩
    rw [ha] at h1
    have h5 := al_ne (-8640) (-4320) (by norm_num)
    push_cast at h5
    have h6 : d ^ 3 = 0 := (mul_eq_zero.1 (show (-8640 + -4320 * al) * d ^ 3 = 0 by linear_combination h1)).resolve_left h5
    exact pow_eq_zero_iff (by norm_num) |>.1 h6
  by_contra hx
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  refine hx (zero24_inv key.1 key.2 ?_)
  have h4 := h0 i
  rw [← eqS_den al_sq (ck24c i), den_add, den_add, den_sc al_sq, den_sc al_sq, den_mul al_sq, den_mul al_sq, den_mul al_sq, v_den, map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_mul, key.1, key.2, eval_X] at h4
  simp only [zero_mul, mul_zero, zero_add] at h4
  exact (mul_eq_zero.1 h4).resolve_right hi

theorem ck24j : ∀ i, (t24 i).all (fun u => u.1 + u.2.1 + u.2.2.1 == 15) = true := by decide +kernel

theorem T24_sys : IsSystem G24 15 T24 := by
  refine ⟨⟨fun i => ?_, fun w x => ?_⟩, T24_zero⟩
  · rw [T24_den, ← zero_add 15]; exact (isHomogeneous_C _ _).mul (den_hom _ (ck24j i))
  · obtain ⟨hM, h1⟩ := reflGroup_mem w.2
    have h2 : Inv (mat w) f24_2 := inv2_inv hM h1
    have h3 : Inv (mat w) f24_3 := inv3_inv hM h1
    funext i
    have h4 := congrFun (xi_inv hM h1 h2 h2 x) i
    have h5 := congrFun (xi_inv hM h1 h1 h2 x) i
    simp only [T24, map_add, map_mul, eval_C, eval_X]
    rw [h1 x, h2 x, h3 x]
    simp only [Matrix.mulVec, dotProduct] at h4 h5 ⊢
    rw [h4, h5, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring

theorem ck24k : (∀ i : Fin 3, evZ (t24 i) 1 0 0 = if i = 0 then (1219965566976, -263632527360) else (0, 0)) ∧
    ∀ i j : Fin 3, j ≠ 0 → evZ (dd j (t24 i)) 1 0 0 = if i = j then (1219965566976, -263632527360) else (0, 0) := by decide +kernel

/-- **`G₂₄`, `h = 14`.** On the line of `(1, 0, 0)` there is a fixed point `≠ 0` of `T` at which `dT` has the eigenvalue `1` on the plane `x = 0`. The system is not reduced. -/
theorem G24_line : (∃ s : ℂ, s • ![(1 : ℂ), 0, 0] ≠ 0 ∧ (∀ i, eval (s • ![(1 : ℂ), 0, 0]) (T24 i) = (s • ![(1 : ℂ), 0, 0]) i) ∧
      ∀ u ∈ {u : Fin 3 → ℂ | u 0 = 0}, (Matrix.of fun i j => eval (s • ![(1 : ℂ), 0, 0]) (pderiv j (T24 i))) *ᵥ u = u) ∧ NotRed G24 15 := by
  have hp : ![(1 : ℂ), 0, 0] = ![((1 : ℤ) : ℂ), ((0 : ℤ) : ℂ), ((0 : ℤ) : ℂ)] := by simp
  have h5 := al_ne 1219965566976 (-263632527360) (by norm_num)
  refine notRed_of_line (D := 14) (by norm_num) T24_sys (τ := c24⁻¹ * c24⁻¹ * e24⁻¹ * (((1219965566976 : ℤ) : ℂ) + ((-263632527360 : ℤ) : ℂ) * al)) (mul_ne_zero r24_ne h5) ?_ ⟨![0, 1, 0], rfl, ?_⟩ ?_ ?_
  · intro h; have := congrFun h 0; simp at this
  · intro h; have := congrFun h 1; simp at this
  · intro i
    rw [T24_den, map_mul, eval_C, hp, evZ_den, ck24k.1 i]
    fin_cases i <;> simp [cv]
  · intro u hu
    refine col_sum fun i j hj => ?_
    have h8 : j ≠ 0 := fun h => hj (by rw [h]; exact hu)
    have h7 : pderiv j (T24 i) = C (c24⁻¹ * c24⁻¹ * e24⁻¹) * den al (dd j (t24 i)) := by rw [T24_den, den_dd]; exact grad_C _ _ j
    rw [Matrix.of_apply, h7, map_mul, eval_C, hp, evZ_den, ck24k.2 i j h8]
    split_ifs <;> simp [cv]

end G24

/-! ## The group `G₂₇` -/
section G27

/-- `f₁` -/
def f27L : SP := [(5, 0, 1, 9, 0), (3, 3, 0, 10, 0), (2, 2, 2, -45, 0), (1, 1, 4, -135, 0), (0, 5, 1, 9, 0), (0, 0, 6, 27, 0)]
/-- the Hessian determinant of `f₁` -/
def d27L : SP := [(11, 1, 0, -121500, 0), (10, 0, 2, 182250, 0), (8, 3, 1, -1822500, 0), (7, 2, 3, -21870000, 0), (6, 6, 0, 769500, 0), (6, 1, 5, 6561000, 0), (5, 5, 2, 9477000, 0), (5, 0, 7, -59049000, 0), (4, 4, 4, -68343750, 0), (3, 8, 1, -1822500, 0), (3, 3, 6, 21870000, 0), (2, 7, 3, -21870000, 0), (2, 2, 8, -24603750, 0), (1, 11, 0, -121500, 0), (1, 6, 5, 6561000, 0), (1, 1, 10, -88573500, 0), (0, 10, 2, 182250, 0), (0, 5, 7, -59049000, 0), (0, 0, 12, -14762250, 0)]
/-- a multiple of `f₃` -/
def e27L : SP := [(30, 0, 0, -59787112500000, 0), (27, 2, 1, -6098285475000000, 0), (26, 1, 3, -75331761750000000, 0), (25, 5, 0, -31049440425000000, 0), (25, 0, 5, 22599528525000000, 0), (24, 4, 2, -1354477033687500000, 0), (23, 3, 4, -2046512860875000000, 0), (22, 7, 1, 388018360125000000, 0), (22, 2, 6, -24800292136125000000, 0), (21, 6, 3, -9820033228125000000, 0), (21, 1, 8, 27135576750375000000, 0), (20, 10, 0, -283091977687500000, 0), (20, 5, 5, -4939611234750000000, 0), (20, 0, 10, 7288347949312500000, 0), (19, 9, 2, -7181627953500000000, 0), (19, 4, 7, -326288764339875000000, 0), (18, 8, 4, -169499154357562500000, 0), (18, 3, 9, 58791059205750000000, 0), (17, 12, 1, 895610945250000000, 0), (17, 7, 6, 561969561814875000000, 0), (17, 2, 11, 2414162349642375000000, 0), (16, 11, 3, 75842941561875000000, 0), (16, 6, 8, -3609524054671312500000, 0), (16, 1, 13, 7122192987092625000000, 0), (15, 15, 0, 492247226250000000, 0), (15, 10, 5, -693724813115625000000, 0), (15, 5, 10, -6727798929290625000000, 0), (15, 0, 15, -3759189432328125000000, 0), (14, 14, 2, -10159624027125000000, 0), (14, 9, 7, -657630137557125000000, 0), (14, 4, 12, -17492616209083500000000, 0), (13, 13, 4, 218872846537875000000, 0), (13, 8, 9, 15745834079304750000000, 0), (13, 3, 14, 73216806396348375000000, 0), (12, 17, 1, 895610945250000000, 0), (12, 12, 6, 6353943538245750000000, 0), (12, 7, 11, -19315187472022875000000, 0), (12, 2, 16, -37703689348138312500000, 0), (11, 16, 3, 75842941561875000000, 0), (11, 11, 8, 10091997030562875000000, 0), (11, 6, 13, 46445275765470375000000, 0), (11, 1, 18, 27470195055228375000000, 0), (10, 20, 0, -283091977687500000, 0), (10, 15, 5, -693724813115625000000, 0), (10, 10, 10, -32134156612054875000000, 0), (10, 5, 15, 66165656641426125000000, 0), (10, 0, 20, -29084358308866312500000, 0), (9, 19, 2, -7181627953500000000, 0), (9, 14, 7, -657630137557125000000, 0), (9, 9, 12, 141046530893151750000000, 0), (9, 4, 17, 225692580707928000000000, 0), (8, 18, 4, -169499154357562500000, 0), (8, 13, 9, 15745834079304750000000, 0), (8, 8, 14, -19733456317459500000000, 0), (8, 3, 19, 144650994267685500000000, 0), (7, 22, 1, 388018360125000000, 0), (7, 17, 6, 561969561814875000000, 0), (7, 12, 11, -19315187472022875000000, 0), (7, 7, 16, 385959574763542125000000, 0), (7, 2, 21, 18004882950663750000000, 0), (6, 21, 3, -9820033228125000000, 0), (6, 16, 8, -3609524054671312500000, 0), (6, 11, 13, 46445275765470375000000, 0), (6, 6, 18, 88518123892086750000000, 0), (6, 1, 23, 81339706506528000000000, 0), (5, 25, 0, -31049440425000000, 0), (5, 20, 5, -4939611234750000000, 0), (5, 15, 10, -6727798929290625000000, 0), (5, 10, 15, 66165656641426125000000, 0), (5, 5, 20, 494734172633238375000000, 0), (5, 0, 25, 28341803985868350000000, 0), (4, 24, 2, -1354477033687500000, 0), (4, 19, 7, -326288764339875000000, 0), (4, 14, 12, -17492616209083500000000, 0), (4, 9, 17, 225692580707928000000000, 0), (4, 4, 22, 153500453077423500000000, 0), (3, 23, 4, -2046512860875000000, 0), (3, 18, 9, 58791059205750000000, 0), (3, 13, 14, 73216806396348375000000, 0), (3, 8, 19, 144650994267685500000000, 0), (3, 3, 24, -25842302588011500000000, 0), (2, 27, 1, -6098285475000000, 0), (2, 22, 6, -24800292136125000000, 0), (2, 17, 11, 2414162349642375000000, 0), (2, 12, 16, -37703689348138312500000, 0), (2, 7, 21, 18004882950663750000000, 0), (2, 2, 26, -2414772536912550000000, 0), (1, 26, 3, -75331761750000000, 0), (1, 21, 8, 27135576750375000000, 0), (1, 16, 13, 7122192987092625000000, 0), (1, 11, 18, 27470195055228375000000, 0), (1, 6, 23, 81339706506528000000000, 0), (1, 1, 28, -1906399371246750000000, 0), (0, 30, 0, -59787112500000, 0), (0, 25, 5, 22599528525000000, 0), (0, 20, 10, 7288347949312500000, 0), (0, 15, 15, -3759189432328125000000, 0), (0, 10, 20, -29084358308866312500000, 0), (0, 5, 25, 28341803985868350000000, 0), (0, 0, 30, -1143839622748050000000, 0)]
/-- a multiple of the first coordinate of the system -/
def t27x : SP := [(31, 0, 0, -59787112500000, 0), (28, 2, 1, -708297921787500000, 0), (27, 1, 3, -43950702141000000000, 0), (26, 5, 0, 9923504790825000000, 0), (26, 0, 5, -68667053171175000000, 0), (25, 4, 2, -171028508695312500000, 0), (24, 3, 4, -3456263379004312500000, 0), (23, 7, 1, -438446398034250000000, 0), (23, 2, 6, -13122397405100812500000, 0), (22, 6, 3, 2424270257817187500000, 0), (22, 1, 8, 10367630565966000000000, 0), (21, 10, 0, -127297823128312500000, 0), (21, 5, 5, 57533322801992062500000, 0), (21, 0, 10, 54760045872827250000000, 0), (20, 9, 2, -11248348541492250000000, 0), (20, 4, 7, -18349695257133937500000, 0), (19, 8, 4, -11827708081784437500000, 0), (19, 3, 9, 516028788238684500000000, 0), (18, 12, 1, -431266563694125000000, 0), (18, 7, 6, 679302689920850812500000, 0), (18, 2, 11, 554681585143531125000000, 0), (17, 11, 3, -57971368925308125000000, 0), (17, 6, 8, 1108267181937461812500000, 0), (17, 1, 13, 3776144357326037625000000, 0), (16, 15, 0, 593885317500000000, 0), (16, 10, 5, 1859182499149875000000, 0), (16, 5, 10, 14588368321041617062500000, 0), (16, 0, 15, -2396078578194638625000000, 0), (15, 14, 2, -1399815394709625000000, 0), (15, 9, 7, 3116302436197211625000000, 0), (15, 4, 12, 11258251656685518375000000, 0), (14, 13, 4, -65638090377757125000000, 0), (14, 8, 9, 19103494354898742562500000, 0), (14, 3, 14, -22497257280456300375000000, 0), (13, 17, 1, 266332454311500000000, 0), (13, 12, 6, 698819801489824500000000, 0), (13, 7, 11, 7592278499664460875000000, 0), (13, 2, 16, 11898915892330875750000000, 0), (12, 16, 3, 161766752576934375000000, 0), (12, 11, 8, -1612002238292815875000000, 0), (12, 6, 13, 113522278911810521625000000, 0), (12, 1, 18, 8007340229865582750000000, 0), (11, 20, 0, 29419145512312500000, 0), (11, 15, 5, -20459143320917625000000, 0), (11, 10, 10, -31147948192279308187500000, 0), (11, 5, 15, -158587990995103241625000000, 0), (11, 0, 20, 27613547658154738125000000, 0), (10, 19, 2, 10999595889740250000000, 0), (10, 14, 7, -168111177408999000000000, 0), (10, 9, 12, -45839810255146404187500000, 0), (10, 4, 17, -190664989016824109812500000, 0), (9, 18, 4, -76740616358248500000000, 0), (9, 13, 9, -6435098415584404312500000, 0), (9, 8, 14, 186850622528894310187500000, 0), (9, 3, 19, 179652274901623469250000000, 0), (8, 22, 1, 270977016146062500000, 0), (8, 17, 6, -138597775122345750000000, 0), (8, 12, 11, 58688429968531944000000000, 0), (8, 7, 16, -279609652116381290062500000, 0), (8, 2, 21, -172615990180298782500000000, 0), (7, 21, 3, -23902041589858125000000, 0), (7, 16, 8, -6085451739041051625000000, 0), (7, 11, 13, -185720758591797543375000000, 0), (7, 6, 18, 272438732842752865500000000, 0), (7, 1, 23, 144090748210486023000000000, 0), (6, 25, 0, -45875807305425000000, 0), (6, 20, 5, -163596727875885750000000, 0), (6, 15, 10, 8563927294256699250000000, 0), (6, 10, 15, 24234649596698279625000000, 0), (6, 5, 20, 116542771276384290375000000, 0), (6, 0, 25, -19875897431358636712500000, 0), (5, 24, 2, 346274699241937500000, 0), (5, 19, 7, 1154047781355231375000000, 0), (5, 14, 12, -39472153562439069750000000, 0), (5, 9, 17, 418381950112231346437500000, 0), (5, 4, 22, 119573534400259254750000000, 0), (4, 23, 4, 8723873588447250000000, 0), (4, 18, 9, 15272067248818875000000, 0), (4, 13, 14, 71692110543655696500000000, 0), (4, 8, 19, 57968391701086122375000000, 0), (4, 3, 24, -39747261868656753375000000, 0), (3, 27, 1, 11116098252900000000, 0), (3, 22, 6, 62050131833500125000000, 0), (3, 17, 11, 913053285878311125000000, 0), (3, 12, 16, 8806930282474977937500000, 0), (3, 7, 21, 277132217487378243750000000, 0), (3, 2, 26, -94259089085561537737500000, 0), (2, 26, 3, -338511342683812500000, 0), (2, 21, 8, -155700283112786812500000, 0), (2, 16, 13, -6073703406422371125000000, 0), (2, 11, 18, -106682969832791151937500000, 0), (2, 6, 23, 35554666006980428625000000, 0), (2, 1, 28, -33514977546360676687500000, 0), (1, 30, 0, 242078018512500000, 0), (1, 25, 5, -932735812543987500000, 0), (1, 20, 10, -235308817306738687500000, 0), (1, 15, 15, -7685630759563167375000000, 0), (1, 10, 20, -179660518313719508437500000, 0), (1, 5, 25, -18331713940648769212500000, 0), (1, 0, 30, -233629242946289212500000, 0), (0, 29, 2, -2033957567250000000, 0), (0, 24, 7, -1642057528845937500000, 0), (0, 19, 12, 251401513792601250000000, 0), (0, 14, 17, -8239881726833175000000000, 0), (0, 9, 22, -24685488858431354062500000, 0), (0, 4, 27, -27177629436493668000000000, 0)]
/-- a multiple of the second coordinate of the system -/
def t27y : SP := [(30, 1, 0, 242078018512500000, 0), (29, 0, 2, -2033957567250000000, 0), (27, 3, 1, 11116098252900000000, 0), (26, 2, 3, -338511342683812500000, 0), (25, 6, 0, -45875807305425000000, 0), (25, 1, 5, -932735812543987500000, 0), (24, 5, 2, 346274699241937500000, 0), (24, 0, 7, -1642057528845937500000, 0), (23, 4, 4, 8723873588447250000000, 0), (22, 8, 1, 270977016146062500000, 0), (22, 3, 6, 62050131833500125000000, 0), (21, 7, 3, -23902041589858125000000, 0), (21, 2, 8, -155700283112786812500000, 0), (20, 11, 0, 29419145512312500000, 0), (20, 6, 5, -163596727875885750000000, 0), (20, 1, 10, -235308817306738687500000, 0), (19, 10, 2, 10999595889740250000000, 0), (19, 5, 7, 1154047781355231375000000, 0), (19, 0, 12, 251401513792601250000000, 0), (18, 9, 4, -76740616358248500000000, 0), (18, 4, 9, 15272067248818875000000, 0), (17, 13, 1, 266332454311500000000, 0), (17, 8, 6, -138597775122345750000000, 0), (17, 3, 11, 913053285878311125000000, 0), (16, 12, 3, 161766752576934375000000, 0), (16, 7, 8, -6085451739041051625000000, 0), (16, 2, 13, -6073703406422371125000000, 0), (15, 16, 0, 593885317500000000, 0), (15, 11, 5, -20459143320917625000000, 0), (15, 6, 10, 8563927294256699250000000, 0), (15, 1, 15, -7685630759563167375000000, 0), (14, 15, 2, -1399815394709625000000, 0), (14, 10, 7, -168111177408999000000000, 0), (14, 5, 12, -39472153562439069750000000, 0), (14, 0, 17, -8239881726833175000000000, 0), (13, 14, 4, -65638090377757125000000, 0), (13, 9, 9, -6435098415584404312500000, 0), (13, 4, 14, 71692110543655696500000000, 0), (12, 18, 1, -431266563694125000000, 0), (12, 13, 6, 698819801489824500000000, 0), (12, 8, 11, 58688429968531944000000000, 0), (12, 3, 16, 8806930282474977937500000, 0), (11, 17, 3, -57971368925308125000000, 0), (11, 12, 8, -1612002238292815875000000, 0), (11, 7, 13, -185720758591797543375000000, 0), (11, 2, 18, -106682969832791151937500000, 0), (10, 21, 0, -127297823128312500000, 0), (10, 16, 5, 1859182499149875000000, 0), (10, 11, 10, -31147948192279308187500000, 0), (10, 6, 15, 24234649596698279625000000, 0), (10, 1, 20, -179660518313719508437500000, 0), (9, 20, 2, -11248348541492250000000, 0), (9, 15, 7, 3116302436197211625000000, 0), (9, 10, 12, -45839810255146404187500000, 0), (9, 5, 17, 418381950112231346437500000, 0), (9, 0, 22, -24685488858431354062500000, 0), (8, 19, 4, -11827708081784437500000, 0), (8, 14, 9, 19103494354898742562500000, 0), (8, 9, 14, 186850622528894310187500000, 0), (8, 4, 19, 57968391701086122375000000, 0), (7, 23, 1, -438446398034250000000, 0), (7, 18, 6, 679302689920850812500000, 0), (7, 13, 11, 7592278499664460875000000, 0), (7, 8, 16, -279609652116381290062500000, 0), (7, 3, 21, 277132217487378243750000000, 0), (6, 22, 3, 2424270257817187500000, 0), (6, 17, 8, 1108267181937461812500000, 0), (6, 12, 13, 113522278911810521625000000, 0), (6, 7, 18, 272438732842752865500000000, 0), (6, 2, 23, 35554666006980428625000000, 0), (5, 26, 0, 9923504790825000000, 0), (5, 21, 5, 57533322801992062500000, 0), (5, 16, 10, 14588368321041617062500000, 0), (5, 11, 15, -158587990995103241625000000, 0), (5, 6, 20, 116542771276384290375000000, 0), (5, 1, 25, -18331713940648769212500000, 0), (4, 25, 2, -171028508695312500000, 0), (4, 20, 7, -18349695257133937500000, 0), (4, 15, 12, 11258251656685518375000000, 0), (4, 10, 17, -190664989016824109812500000, 0), (4, 5, 22, 119573534400259254750000000, 0), (4, 0, 27, -27177629436493668000000000, 0), (3, 24, 4, -3456263379004312500000, 0), (3, 19, 9, 516028788238684500000000, 0), (3, 14, 14, -22497257280456300375000000, 0), (3, 9, 19, 179652274901623469250000000, 0), (3, 4, 24, -39747261868656753375000000, 0), (2, 28, 1, -708297921787500000, 0), (2, 23, 6, -13122397405100812500000, 0), (2, 18, 11, 554681585143531125000000, 0), (2, 13, 16, 11898915892330875750000000, 0), (2, 8, 21, -172615990180298782500000000, 0), (2, 3, 26, -94259089085561537737500000, 0), (1, 27, 3, -43950702141000000000, 0), (1, 22, 8, 10367630565966000000000, 0), (1, 17, 13, 3776144357326037625000000, 0), (1, 12, 18, 8007340229865582750000000, 0), (1, 7, 23, 144090748210486023000000000, 0), (1, 2, 28, -33514977546360676687500000, 0), (0, 31, 0, -59787112500000, 0), (0, 26, 5, -68667053171175000000, 0), (0, 21, 10, 54760045872827250000000, 0), (0, 16, 15, -2396078578194638625000000, 0), (0, 11, 20, 27613547658154738125000000, 0), (0, 6, 25, -19875897431358636712500000, 0), (0, 1, 30, -233629242946289212500000, 0)]
/-- a multiple of the third coordinate of the system -/
def t27z : SP := [(30, 0, 1, -266411373300000000, 0), (28, 3, 0, 2771132664375000000, 0), (27, 2, 2, -21023659813725000000, 0), (26, 1, 4, 103438580142937500000, 0), (25, 5, 1, -25089621902550000000, 0), (25, 0, 6, 22497830646637500000, 0), (24, 4, 3, -1196990604909000000000, 0), (23, 8, 0, -95375391215625000000, 0), (23, 3, 5, 3976761909169125000000, 0), (22, 7, 2, 995412974275125000000, 0), (22, 2, 7, 662386800227625000000, 0), (21, 6, 4, 7928667924187500000000, 0), (21, 1, 9, 43510605917596312500000, 0), (20, 10, 1, 539509337262000000000, 0), (20, 5, 6, -50051046684154500000000, 0), (20, 0, 11, -150158273373942750000000, 0), (19, 9, 3, 4936142386482750000000, 0), (19, 4, 8, -271720152616174875000000, 0), (18, 13, 0, -299981836968750000000, 0), (18, 8, 5, 283916986330534312500000, 0), (18, 3, 10, -858870230182507687500000, 0), (17, 12, 2, -14551371273512250000000, 0), (17, 7, 7, -1143783236924380125000000, 0), (17, 2, 12, -1587173798981997000000000, 0), (16, 11, 4, -90431031389464687500000, 0), (16, 6, 9, 802162379373671812500000, 0), (16, 1, 14, -871292504955584250000000, 0), (15, 15, 1, 3881363400270000000000, 0), (15, 10, 6, -978756071890504500000000, 0), (15, 5, 11, -30684801986009976375000000, 0), (15, 0, 16, 1956425356668022312500000, 0), (14, 14, 3, -22405027894872750000000, 0), (14, 9, 8, -5276742833170640250000000, 0), (14, 4, 13, 5438732218007746500000000, 0), (13, 18, 0, -299981836968750000000, 0), (13, 13, 5, -106705872900785250000000, 0), (13, 8, 10, -11647590482450582437500000, 0), (13, 3, 15, 794941951078837125000000, 0), (12, 17, 2, -14551371273512250000000, 0), (12, 12, 7, 2024566419264878250000000, 0), (12, 7, 12, -42122812148973187875000000, 0), (12, 2, 17, -40980101445316303312500000, 0), (11, 16, 4, -90431031389464687500000, 0), (11, 11, 9, 4038979117882119750000000, 0), (11, 6, 14, -14063087132470854000000000, 0), (11, 1, 19, 22214781544081987125000000, 0), (10, 20, 1, 539509337262000000000, 0), (10, 15, 6, -978756071890504500000000, 0), (10, 10, 11, 17377473411139646812500000, 0), (10, 5, 16, 74663414186912483062500000, 0), (10, 0, 21, -8602480064034042187500000, 0), (9, 19, 3, 4936142386482750000000, 0), (9, 14, 8, -5276742833170640250000000, 0), (9, 9, 13, 59281581173330366437500000, 0), (9, 4, 18, 40380288448354403625000000, 0), (8, 23, 0, -95375391215625000000, 0), (8, 18, 5, 283916986330534312500000, 0), (8, 13, 10, -11647590482450582437500000, 0), (8, 8, 15, -93924053386787330437500000, 0), (8, 3, 20, 9958900868522134875000000, 0), (7, 22, 2, 995412974275125000000, 0), (7, 17, 7, -1143783236924380125000000, 0), (7, 12, 12, -42122812148973187875000000, 0), (7, 7, 17, 453194114751751902750000000, 0), (7, 2, 22, -31606777686818860312500000, 0), (6, 21, 4, 7928667924187500000000, 0), (6, 16, 9, 802162379373671812500000, 0), (6, 11, 14, -14063087132470854000000000, 0), (6, 6, 19, 48593819891697146437500000, 0), (6, 1, 24, -29258146616980954500000000, 0), (5, 25, 1, -25089621902550000000, 0), (5, 20, 6, -50051046684154500000000, 0), (5, 15, 11, -30684801986009976375000000, 0), (5, 10, 16, 74663414186912483062500000, 0), (5, 5, 21, 139245604788719024437500000, 0), (5, 0, 26, 4384940967127503787500000, 0), (4, 24, 3, -1196990604909000000000, 0), (4, 19, 8, -271720152616174875000000, 0), (4, 14, 13, 5438732218007746500000000, 0), (4, 9, 18, 40380288448354403625000000, 0), (4, 4, 23, -44503110485306342437500000, 0), (3, 28, 0, 2771132664375000000, 0), (3, 23, 5, 3976761909169125000000, 0), (3, 18, 10, -858870230182507687500000, 0), (3, 13, 15, 794941951078837125000000, 0), (3, 8, 20, 9958900868522134875000000, 0), (3, 3, 25, 8923114079272774125000000, 0), (2, 27, 2, -21023659813725000000, 0), (2, 22, 7, 662386800227625000000, 0), (2, 17, 12, -1587173798981997000000000, 0), (2, 12, 17, -40980101445316303312500000, 0), (2, 7, 22, -31606777686818860312500000, 0), (2, 2, 27, 14794580547237549262500000, 0), (1, 26, 4, 103438580142937500000, 0), (1, 21, 9, 43510605917596312500000, 0), (1, 16, 14, -871292504955584250000000, 0), (1, 11, 19, 22214781544081987125000000, 0), (1, 6, 24, -29258146616980954500000000, 0), (1, 1, 29, 6839684344190527312500000, 0), (0, 30, 1, -266411373300000000, 0), (0, 25, 6, 22497830646637500000, 0), (0, 20, 11, -150158273373942750000000, 0), (0, 15, 16, 1956425356668022312500000, 0), (0, 10, 21, -8602480064034042187500000, 0), (0, 5, 26, 4384940967127503787500000, 0), (0, 0, 31, -233629242946289212500000, 0)]
/-- the relation of the system with the gradient of the first invariant -/
def r27_1 : SP := [(6, 0, 0, -358722675000000, 0), (4, 1, 0, -2922925500000, 0), (2, 2, 0, 91854000, 0), (1, 0, 1, 4461, 0), (0, 3, 0, -19440, 0)]
/-- the relation of the system with the gradient of the second invariant -/
def r27_2 : SP := [(7, 0, 0, 133175793093750000000, 0), (5, 1, 0, -66483269100000000, 0), (3, 2, 0, 13965088500000, 0), (2, 0, 1, -21870000, 0), (1, 3, 0, -183708000, 0), (0, 1, 1, -4038, 0)]
/-- the relation of the system with the gradient of the third invariant -/
def r27_3 : SP := [(10, 0, 0, -29125545949603125000000000000, 0), (8, 1, 0, 5099422186462500000000000, 0), (6, 2, 0, 1995215518350000000000, 0), (5, 0, 1, -131531647500000000, 0), (4, 3, 0, -870181493400000000, 0), (3, 1, 1, 27428260500000, 0), (2, 4, 0, -85313995200000, 0), (1, 2, 1, 8748000, 0), (0, 5, 0, 2729376000, 0), (0, 0, 2, 30, 0)]
/-- the Hessian determinant in `x y`, `x⁵ + y⁵`, `z` -/
def g27_2 : SP := [(6, 0, 0, 1012500, 0), (5, 0, 2, 9112500, 0), (4, 0, 4, -68343750, 0), (3, 1, 1, -1822500, 0), (3, 0, 6, 21870000, 0), (2, 1, 3, -21870000, 0), (2, 0, 8, -24603750, 0), (1, 2, 0, -121500, 0), (1, 1, 5, 6561000, 0), (1, 0, 10, -88573500, 0), (0, 2, 2, 182250, 0), (0, 1, 7, -59049000, 0), (0, 0, 12, -14762250, 0)]
/-- the multiple of `f₃` in `x y`, `x⁵ + y⁵`, `z` -/
def g27_3 : SP := [(15, 0, 0, 996451875000000000, 0), (14, 0, 2, 1494677812500000000, 0), (13, 0, 4, 553778129531250000000, 0), (12, 1, 1, -298935562500000000, 0), (12, 0, 6, 5180403830343750000000, 0), (11, 1, 3, 104926382437500000000, 0), (11, 0, 8, 17365316293406250000000, 0), (10, 2, 0, -159432300000000000, 0), (10, 1, 5, -678792981768750000000, 0), (10, 0, 10, -18663982057575000000000, 0), (9, 2, 2, -1763719818750000000, 0), (9, 1, 7, 321236155462500000000, 0), (9, 0, 12, 176031763311318750000000, 0), (8, 2, 4, -161313102914062500000, 0), (8, 1, 9, 15569460901687500000000, 0), (8, 0, 14, -166167069110156250000000, 0), (7, 3, 1, 418509787500000000, 0), (7, 2, 6, 661170730359375000000, 0), (7, 1, 11, -26557674520950000000000, 0), (7, 0, 16, 461366953459818750000000, 0), (6, 3, 3, -9443374419375000000, 0), (6, 2, 8, -3718066361672812500000, 0), (6, 1, 13, 25078696804192500000000, 0), (6, 0, 18, 33577733781630000000000, 0), (5, 4, 0, -30690717750000000, 0), (5, 3, 5, -5052608877375000000, 0), (5, 2, 10, -6756952321087875000000, 0), (5, 1, 15, 77443224938410500000000, 0), (5, 0, 20, 552902889250971000000000, 0), (4, 4, 2, -1354477033687500000, 0), (4, 3, 7, -326288764339875000000, 0), (4, 2, 12, -17492616209083500000000, 0), (4, 1, 17, 225692580707928000000000, 0), (4, 0, 22, 153500453077423500000000, 0), (3, 4, 4, -2046512860875000000, 0), (3, 3, 9, 58791059205750000000, 0), (3, 2, 14, 73216806396348375000000, 0), (3, 1, 19, 144650994267685500000000, 0), (3, 0, 24, -25842302588011500000000, 0), (2, 5, 1, -6098285475000000, 0), (2, 4, 6, -24800292136125000000, 0), (2, 3, 11, 2414162349642375000000, 0), (2, 2, 16, -37703689348138312500000, 0), (2, 1, 21, 18004882950663750000000, 0), (2, 0, 26, -2414772536912550000000, 0), (1, 5, 3, -75331761750000000, 0), (1, 4, 8, 27135576750375000000, 0), (1, 3, 13, 7122192987092625000000, 0), (1, 2, 18, 27470195055228375000000, 0), (1, 1, 23, 81339706506528000000000, 0), (1, 0, 28, -1906399371246750000000, 0), (0, 6, 0, -59787112500000, 0), (0, 5, 5, 22599528525000000, 0), (0, 4, 10, 7288347949312500000, 0), (0, 3, 15, -3759189432328125000000, 0), (0, 2, 20, -29084358308866312500000, 0), (0, 1, 25, 28341803985868350000000, 0), (0, 0, 30, -1143839622748050000000, 0)]

def t27 (i : Fin 3) : SP := match i with | 0 => t27x | 1 => t27y | 2 => t27z

/-- `f₁ = 10 x³ y³ + 9 (x⁵ + y⁵) z - 45 x² y² z² - 135 x y z⁴ + 27 z⁶` -/
noncomputable def f27 : Po := C 10 * X 0 ^ 3 * X 1 ^ 3 + C 9 * (X 0 ^ 5 + X 1 ^ 5) * X 2 - C 45 * X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2 - C 135 * X 0 * X 1 * X 2 ^ 4 + C 27 * X 2 ^ 6

/-- `G₂₇`: the group that is generated by the reflections of order 2 that fix `f₁` -/
noncomputable def G27 : Subgroup (GL (Fin 3) ℂ) := ReflGroup f27

noncomputable def f27_2 : Po := inv2 f27 (-121500)
noncomputable def f27_3 : Po := inv3 f27 (-121500) (-4050)

/-- the system `T = f₁ ξ₁ + (f₂ - f₁²/15) ξ₂ + (f₃ + f₁⁵) id` of degree 31 -/
noncomputable def T27 (i : Fin 3) : Po := f27 * xi f27 f27_2 f27_2 i + (f27_2 - C (1 / 15) * f27 ^ 2) * xi f27 f27 f27_2 i + (f27_3 + f27 ^ 5) * X i

theorem ck27a : eqS 0 (detS 0 f27L) d27L = true := by decide +kernel
theorem ck27b : eqS 0 (dotS 0 (fun j => dd j d27L) (xiS 0 f27L f27L d27L)) e27L = true := by decide +kernel
theorem ck27c : ∀ i, eqS 0 (add 1000000 (sc 0 (-4050) 0 (mul 0 f27L (xiS 0 f27L d27L d27L i))) (add 1000000 (mul 0 (add 1000000 (sc 0 (-4050) 0 d27L) (sc 0 (-32805000) 0 (pw 0 f27L 2))) (xiS 0 f27L f27L d27L i))
    (mul 0 (add 1000000 e27L (sc 0 (-59787112500000) 0 (pw 0 f27L 5))) (vS i)))) (t27 i) = true := by decide +kernel
theorem ck27d : eqS 0 (dotS 0 (fun j => dd j f27L) t27) (cmpS 0 r27_1 f27L d27L e27L) = true := by decide +kernel
theorem ck27e : eqS 0 (dotS 0 (fun j => dd j d27L) t27) (cmpS 0 r27_2 f27L d27L e27L) = true := by decide +kernel
theorem ck27f : eqS 0 (dotS 0 (fun j => dd j e27L) t27) (cmpS 0 r27_3 f27L d27L e27L) = true := by decide +kernel
/-- `x y` and `x⁵ + y⁵` -/
def uS : SP := [(1, 1, 0, 1, 0)]
def wS : SP := [(5, 0, 0, 1, 0), (0, 5, 0, 1, 0)]
theorem ck27h : eqS 0 d27L (cmpS 0 g27_2 uS wS (vS 2)) = true := by decide +kernel
theorem ck27i : eqS 0 e27L (cmpS 0 g27_3 uS wS (vS 2)) = true := by decide +kernel

theorem zz : (0 : ℂ) ^ 2 = - 0 - ((0 : ℤ) : ℂ) := by simp

theorem f27_den : den 0 f27L = f27 := by
  simp only [f27L, den, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dt, cv, f27]
  simp; ring

theorem d27_den : den 0 d27L = (hess f27).det := by rw [← eqS_den zz ck27a, den_detS zz, f27_den]

theorem e27_den : den 0 e27L = grad (hess f27).det ⬝ᵥ xi f27 f27 (hess f27).det := by
  rw [← eqS_den zz ck27b, den_dotS zz]
  congr 1
  · funext j; rw [den_dd, d27_den]; rfl
  · funext j; rw [den_xiS zz, f27_den, d27_den]

/-- the factor between the system and the lists -/
noncomputable def r27 : ℂ := (-121500)⁻¹ * (-121500)⁻¹ * (-4050)⁻¹

theorem r27_ne : r27 ≠ 0 := by rw [r27]; norm_num

theorem T27_den (i : Fin 3) : T27 i = C r27 * den 0 (t27 i) := by
  have h1 : T27 i = (f27 * xi f27 f27_2 f27_2 i + C 1 * f27_2 * xi f27 f27 f27_2 i + f27_3 * X i) - C (1 / 15) * f27 ^ 2 * xi f27 f27 f27_2 i + f27 ^ 5 * X i := by
    rw [T27, C_1]; ring
  rw [h1, f27_3, f27_2, scale_sys f27 (by norm_num : (-4050 : ℂ) ≠ 0), inv2, xi_C', ← eqS_den zz (ck27c i), den_add, den_add, den_sc zz, den_mul zz, den_mul zz, den_add, den_sc zz, den_sc zz, den_pw zz, den_mul zz, den_add, den_sc zz, den_pw zz,
    den_xiS zz, den_xiS zz, f27_den, d27_den, e27_den, v_den]
  have e1 : cv 0 (-4050) 0 = -4050 := by simp [cv]
  have e2 : cv 0 (-32805000) 0 = -32805000 := by simp [cv]
  have e3 : cv 0 (-59787112500000) 0 = -59787112500000 := by simp [cv]
  have e4 : (C (1 / 15) : Po) * C (-121500)⁻¹ = -(C r27 * C (-32805000)) := by rw [← C_mul, ← C_mul, ← C_neg]; congr 1; rw [r27]; norm_num
  have e5 : (1 : Po) = C r27 * C (-59787112500000) := by rw [← C_mul, ← C_1]; congr 1; rw [r27]; norm_num
  have e6 : (C ((-121500)⁻¹ * (-121500)⁻¹ * (-4050)⁻¹) : Po) = C r27 := rfl
  rw [e1, e2, e3, e6, one_mul]
  linear_combination -(f27 ^ 2 * xi f27 f27 (hess f27).det i) * e4 + f27 ^ 5 * X i * e5

set_option maxHeartbeats 4000000 in
/-- `f₁`, `f₂`, `f₃` have the only common zero `0`. -/
theorem zero27_inv {x : Fin 3 → ℂ} (h1 : eval x (den 0 f27L) = 0) (h2 : eval x (den 0 d27L) = 0) (h3 : eval x (den 0 e27L) = 0) : x = 0 := by
  rw [f27_den] at h1
  rw [eqS_den zz ck27h, eval_cmpS zz] at h2
  rw [eqS_den zz ck27i, eval_cmpS zz] at h3
  have e1 : eval x (den 0 uS) = x 0 * x 1 := by simp [eval_den, uS, cv]
  have e2 : eval x (den 0 wS) = x 0 ^ 5 + x 1 ^ 5 := by simp [eval_den, wS, cv]
  have e4 : eval x f27 = 10 * (x 0 * x 1) ^ 3 + 9 * (x 0 ^ 5 + x 1 ^ 5) * x 2 - 45 * (x 0 * x 1) ^ 2 * x 2 ^ 2 - 135 * (x 0 * x 1) * x 2 ^ 4 + 27 * x 2 ^ 6 := by
    simp only [f27, map_add, map_sub, map_mul, map_pow, eval_C, eval_X]; ring
  rw [e1, e2, v_den, eval_X] at h2 h3
  rw [e4] at h1
  generalize hu : x 0 * x 1 = u at h1 h2 h3
  generalize hv : x 0 ^ 5 + x 1 ^ 5 = v at h1 h2 h3
  simp only [eval_den, g27_2, g27_3, cv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero] at h2 h3
  push_cast at h2 h3
  by_cases hz : x 2 = 0
  · rw [hz] at h1 h3
    have hu0 : u = 0 := pow_eq_zero_iff (n := 3) (by norm_num) |>.1 (by linear_combination h1 / 10)
    rw [hu0] at h3
    have hv0 : v = 0 := pow_eq_zero_iff (n := 6) (by norm_num) |>.1 (by linear_combination -h3 / 59787112500000)
    rw [hu0] at hu; rw [hv0] at hv
    have h6 : x 0 = 0 ∧ x 1 = 0 := by
      rcases mul_eq_zero.1 hu with h | h
      · rw [h] at hv; exact ⟨h, pow_eq_zero_iff (n := 5) (by norm_num) |>.1 (by linear_combination hv)⟩
      · rw [h] at hv; exact ⟨pow_eq_zero_iff (n := 5) (by norm_num) |>.1 (by linear_combination hv), h⟩
    funext i; fin_cases i
    · exact h6.1
    · exact h6.2
    · exact hz
  · exfalso
    obtain ⟨U, rfl⟩ : ∃ U, u = U * x 2 ^ 2 := ⟨u / x 2 ^ 2, by field_simp⟩
    obtain ⟨V, rfl⟩ : ∃ V, v = V * x 2 ^ 5 := ⟨v / x 2 ^ 5, by field_simp⟩
    generalize x 2 = z at *
    have g1 : V = -(10 * U ^ 3 - 45 * U ^ 2 - 135 * U + 27) / 9 := by
      have : z ^ 6 * (10 * U ^ 3 + 9 * V - 45 * U ^ 2 - 135 * U + 27) = 0 := by linear_combination h1
      have := (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hz)
      linear_combination this / 9
    have g2 : (1012500) * U ^ 6 * V ^ 0 + (9112500) * U ^ 5 * V ^ 0 + (-68343750) * U ^ 4 * V ^ 0 + (-1822500) * U ^ 3 * V ^ 1 + (21870000) * U ^ 3 * V ^ 0 + (-21870000) * U ^ 2 * V ^ 1 + (-24603750) * U ^ 2 * V ^ 0 + (-121500) * U ^ 1 * V ^ 2 + (6561000) * U ^ 1 * V ^ 1 + (-88573500) * U ^ 1 * V ^ 0 + (182250) * U ^ 0 * V ^ 2 + (-59049000) * U ^ 0 * V ^ 1 + (-14762250) * U ^ 0 * V ^ 0 = 0 := by
      refine (mul_eq_zero.1 (?_ : z ^ 12 * ((1012500) * U ^ 6 * V ^ 0 + (9112500) * U ^ 5 * V ^ 0 + (-68343750) * U ^ 4 * V ^ 0 + (-1822500) * U ^ 3 * V ^ 1 + (21870000) * U ^ 3 * V ^ 0 + (-21870000) * U ^ 2 * V ^ 1 + (-24603750) * U ^ 2 * V ^ 0 + (-121500) * U ^ 1 * V ^ 2 + (6561000) * U ^ 1 * V ^ 1 + (-88573500) * U ^ 1 * V ^ 0 + (182250) * U ^ 0 * V ^ 2 + (-59049000) * U ^ 0 * V ^ 1 + (-14762250) * U ^ 0 * V ^ 0) = 0)).resolve_left (pow_ne_zero _ hz)
      linear_combination h2
    have g3 : (996451875000000000) * U ^ 15 * V ^ 0 + (1494677812500000000) * U ^ 14 * V ^ 0 + (553778129531250000000) * U ^ 13 * V ^ 0 + (-298935562500000000) * U ^ 12 * V ^ 1 + (5180403830343750000000) * U ^ 12 * V ^ 0 + (104926382437500000000) * U ^ 11 * V ^ 1 + (17365316293406250000000) * U ^ 11 * V ^ 0 + (-159432300000000000) * U ^ 10 * V ^ 2 + (-678792981768750000000) * U ^ 10 * V ^ 1 + (-18663982057575000000000) * U ^ 10 * V ^ 0 + (-1763719818750000000) * U ^ 9 * V ^ 2 + (321236155462500000000) * U ^ 9 * V ^ 1 + (176031763311318750000000) * U ^ 9 * V ^ 0 + (-161313102914062500000) * U ^ 8 * V ^ 2 + (15569460901687500000000) * U ^ 8 * V ^ 1 + (-166167069110156250000000) * U ^ 8 * V ^ 0 + (418509787500000000) * U ^ 7 * V ^ 3 + (661170730359375000000) * U ^ 7 * V ^ 2 + (-26557674520950000000000) * U ^ 7 * V ^ 1 + (461366953459818750000000) * U ^ 7 * V ^ 0 + (-9443374419375000000) * U ^ 6 * V ^ 3 + (-3718066361672812500000) * U ^ 6 * V ^ 2 + (25078696804192500000000) * U ^ 6 * V ^ 1 + (33577733781630000000000) * U ^ 6 * V ^ 0 + (-30690717750000000) * U ^ 5 * V ^ 4 + (-5052608877375000000) * U ^ 5 * V ^ 3 + (-6756952321087875000000) * U ^ 5 * V ^ 2 + (77443224938410500000000) * U ^ 5 * V ^ 1 + (552902889250971000000000) * U ^ 5 * V ^ 0 + (-1354477033687500000) * U ^ 4 * V ^ 4 + (-326288764339875000000) * U ^ 4 * V ^ 3 + (-17492616209083500000000) * U ^ 4 * V ^ 2 + (225692580707928000000000) * U ^ 4 * V ^ 1 + (153500453077423500000000) * U ^ 4 * V ^ 0 + (-2046512860875000000) * U ^ 3 * V ^ 4 + (58791059205750000000) * U ^ 3 * V ^ 3 + (73216806396348375000000) * U ^ 3 * V ^ 2 + (144650994267685500000000) * U ^ 3 * V ^ 1 + (-25842302588011500000000) * U ^ 3 * V ^ 0 + (-6098285475000000) * U ^ 2 * V ^ 5 + (-24800292136125000000) * U ^ 2 * V ^ 4 + (2414162349642375000000) * U ^ 2 * V ^ 3 + (-37703689348138312500000) * U ^ 2 * V ^ 2 + (18004882950663750000000) * U ^ 2 * V ^ 1 + (-2414772536912550000000) * U ^ 2 * V ^ 0 + (-75331761750000000) * U ^ 1 * V ^ 5 + (27135576750375000000) * U ^ 1 * V ^ 4 + (7122192987092625000000) * U ^ 1 * V ^ 3 + (27470195055228375000000) * U ^ 1 * V ^ 2 + (81339706506528000000000) * U ^ 1 * V ^ 1 + (-1906399371246750000000) * U ^ 1 * V ^ 0 + (-59787112500000) * U ^ 0 * V ^ 6 + (22599528525000000) * U ^ 0 * V ^ 5 + (7288347949312500000) * U ^ 0 * V ^ 4 + (-3759189432328125000000) * U ^ 0 * V ^ 3 + (-29084358308866312500000) * U ^ 0 * V ^ 2 + (28341803985868350000000) * U ^ 0 * V ^ 1 + (-1143839622748050000000) * U ^ 0 * V ^ 0 = 0 := by
      refine (mul_eq_zero.1 (?_ : z ^ 30 * ((996451875000000000) * U ^ 15 * V ^ 0 + (1494677812500000000) * U ^ 14 * V ^ 0 + (553778129531250000000) * U ^ 13 * V ^ 0 + (-298935562500000000) * U ^ 12 * V ^ 1 + (5180403830343750000000) * U ^ 12 * V ^ 0 + (104926382437500000000) * U ^ 11 * V ^ 1 + (17365316293406250000000) * U ^ 11 * V ^ 0 + (-159432300000000000) * U ^ 10 * V ^ 2 + (-678792981768750000000) * U ^ 10 * V ^ 1 + (-18663982057575000000000) * U ^ 10 * V ^ 0 + (-1763719818750000000) * U ^ 9 * V ^ 2 + (321236155462500000000) * U ^ 9 * V ^ 1 + (176031763311318750000000) * U ^ 9 * V ^ 0 + (-161313102914062500000) * U ^ 8 * V ^ 2 + (15569460901687500000000) * U ^ 8 * V ^ 1 + (-166167069110156250000000) * U ^ 8 * V ^ 0 + (418509787500000000) * U ^ 7 * V ^ 3 + (661170730359375000000) * U ^ 7 * V ^ 2 + (-26557674520950000000000) * U ^ 7 * V ^ 1 + (461366953459818750000000) * U ^ 7 * V ^ 0 + (-9443374419375000000) * U ^ 6 * V ^ 3 + (-3718066361672812500000) * U ^ 6 * V ^ 2 + (25078696804192500000000) * U ^ 6 * V ^ 1 + (33577733781630000000000) * U ^ 6 * V ^ 0 + (-30690717750000000) * U ^ 5 * V ^ 4 + (-5052608877375000000) * U ^ 5 * V ^ 3 + (-6756952321087875000000) * U ^ 5 * V ^ 2 + (77443224938410500000000) * U ^ 5 * V ^ 1 + (552902889250971000000000) * U ^ 5 * V ^ 0 + (-1354477033687500000) * U ^ 4 * V ^ 4 + (-326288764339875000000) * U ^ 4 * V ^ 3 + (-17492616209083500000000) * U ^ 4 * V ^ 2 + (225692580707928000000000) * U ^ 4 * V ^ 1 + (153500453077423500000000) * U ^ 4 * V ^ 0 + (-2046512860875000000) * U ^ 3 * V ^ 4 + (58791059205750000000) * U ^ 3 * V ^ 3 + (73216806396348375000000) * U ^ 3 * V ^ 2 + (144650994267685500000000) * U ^ 3 * V ^ 1 + (-25842302588011500000000) * U ^ 3 * V ^ 0 + (-6098285475000000) * U ^ 2 * V ^ 5 + (-24800292136125000000) * U ^ 2 * V ^ 4 + (2414162349642375000000) * U ^ 2 * V ^ 3 + (-37703689348138312500000) * U ^ 2 * V ^ 2 + (18004882950663750000000) * U ^ 2 * V ^ 1 + (-2414772536912550000000) * U ^ 2 * V ^ 0 + (-75331761750000000) * U ^ 1 * V ^ 5 + (27135576750375000000) * U ^ 1 * V ^ 4 + (7122192987092625000000) * U ^ 1 * V ^ 3 + (27470195055228375000000) * U ^ 1 * V ^ 2 + (81339706506528000000000) * U ^ 1 * V ^ 1 + (-1906399371246750000000) * U ^ 1 * V ^ 0 + (-59787112500000) * U ^ 0 * V ^ 6 + (22599528525000000) * U ^ 0 * V ^ 5 + (7288347949312500000) * U ^ 0 * V ^ 4 + (-3759189432328125000000) * U ^ 0 * V ^ 3 + (-29084358308866312500000) * U ^ 0 * V ^ 2 + (28341803985868350000000) * U ^ 0 * V ^ 1 + (-1143839622748050000000) * U ^ 0 * V ^ 0) = 0)).resolve_left (pow_ne_zero _ hz)
      linear_combination h3
    clear h1 h2 h3
    subst g1
    have : (1 : ℂ) = 0 := by linear_combination (1262551826432/343539356911466493988037109375*U^17 + 125059400384512/114513118970488831329345703125*U^16 + 2654184872787968/38171039656829610443115234375*U^15 - 4211071406688256/2544735977121974029541015625*U^14 + 16145641750346752/848245325707324676513671875*U^13 - 212513655080437712/1413742209512207794189453125*U^12 + 156851048537745248/471247403170735931396484375*U^11 - 6670853525839568/157082467723578643798828125*U^10 - 156124562156851136/10472164514905242919921875*U^9 - 5094377148399368/3490721504968414306640625*U^8 + 1217429827618288189/5817869174947357177734375*U^7 + 1717567836626054231/7757158899929809570312500*U^6 - 2131247516415538901/2585719633309936523437500*U^5 - 133106974788409633/86190654443664550781250*U^4 + 9048576550543037/57460436295776367187500*U^3 + 12190051193645639/23941848456573486328125*U^2 - 319695438554939/31922464608764648437500*U - 118559205634084/2660205384063720703125) * g2 + (-9863686144/2012925919403123988211154937744140625*U^6 + 33527048576/223658435489235998690128326416015625*U^5 + 11697865376/14910562365949066579341888427734375*U^4 - 22315380752/2982112473189813315868377685546875*U^3 - 12652731716/1656729151772118508815765380859375*U^2 - 105642892657/22089722023628246784210205078125000*U - 2986758955577/88358888094512987136840820312500000) * g3
    exact one_ne_zero this

theorem T27_zero (x : Fin 3 → ℂ) (h : ∀ i, eval x (T27 i) = 0) : x = 0 := by
  have h0 : ∀ i, eval x (den 0 (t27 i)) = 0 := fun i => by
    have := h i
    rw [T27_den, map_mul, eval_C] at this
    exact (mul_eq_zero.1 this).resolve_left r27_ne
  have h1 := dot_zero zz h0 fun j => dd j f27L
  have h2 := dot_zero zz h0 fun j => dd j d27L
  have h3 := dot_zero zz h0 fun j => dd j e27L
  rw [eqS_den zz ck27d, eval_cmpS zz] at h1
  rw [eqS_den zz ck27e, eval_cmpS zz] at h2
  rw [eqS_den zz ck27f, eval_cmpS zz] at h3
  have key : eval x (den 0 f27L) = 0 ∧ eval x (den 0 d27L) = 0 := by
    generalize eval x (den 0 f27L) = a at *
    generalize eval x (den 0 d27L) = d at *
    generalize eval x (den 0 e27L) = e at *
    simp only [eval_den, r27_1, r27_2, r27_3, cv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero] at h1 h2 h3
    push_cast at h1 h2 h3
    have h4 : a ^ 16 = 0 := by linear_combination (-1/358722675000000*a^10 + 47388694824367184900397637232519742703/2071832940865401684929266216278406020662654296875000000*a^8*d - 185025640616713690294027498391012495917/16781846821009753647927056351855088767367499804687500000000*a^6*d^2 + 19487602413663053557447741447654861/50345540463029260943781169055565266302102499414062500000000000*a^5*e + 1057072123632484038568063804291069156680439/467269547422490328134468975296965127866388822686767578125000000000*a^4*d^3 - 156189479007602484458598357382238568567407/45418600009466059894670384398865010428612993565153808593750000000000000*a^3*d*e - 5220567041934055406479647314512823411189/175226080283433873050425865736361922949895808507537841796875000000000*a^2*d^4 - 300498267758365389217846770481252158539021/459863325095843856433537642038508230589706559847182312011718750000000000000*a*d^2*e + 1770769088147882429499525914598873881/709665625147907185854224756232265787947078024455528259277343750000000000*d^5 + 16575569140374200371816890824522197/993304782207022729896441306803177778073766169269913793945312500000000000000000*e^2) * h1 + (1944203903663234825814911804510880526837/4098855679144652001179552414885659016371831777954101562500000000*a^5*d^2 + 2131919773524560293622468148770337182333/22709300004733029947335192199432505214306496782576904296875000000000000*a^4*e - 8016940490970901326604849880953404216479/525678240850301619151277597209085768849687425522613525390625000000000*a^3*d^3 - 15089956606346653099150953516861471122411/20902878413447448019706256456295828663168479993053741455078125000000000000*a^2*d*e + 1116659818113129078931725925847662856111/354832812573953592927112378116132893973539012227764129638671875000000000*a*d^4 + 6604155656108882970734064950327/127739812526623293453760456121807841830474044401995086669921875000000000000*d^2*e) * h2 + (-59705596338654178212751913413754071/30584915831290276023347060201255899278527268394042968750000000000000*a^4*d + 88653860336864414852073275367981767/1032240909306046815787963281792386600650295308298950195312500000000000000*a^2*d^2 - 24647871311736435952891716656064506939/9933047822070227298964413068031777780737661692699137939453125000000000000000000*a*e + 136213006780606340730732762661451837/7664388751597397607225627367308470509828442664119705200195312500000000000000*d^3) * h3
    have ha : a = 0 := pow_eq_zero_iff (by norm_num) |>.1 h4
    refine ⟨ha, ?_⟩
    rw [ha] at h1
    exact pow_eq_zero_iff (n := 3) (by norm_num) |>.1 (by linear_combination -h1 / 19440)
  by_contra hx
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  refine hx (zero27_inv key.1 key.2 ?_)
  have h4 := h0 i
  rw [← eqS_den zz (ck27c i), den_add, den_add, den_sc zz, den_mul zz, den_mul zz, den_mul zz, den_add, den_add, den_sc zz, den_sc zz, den_sc zz, den_pw zz, den_pw zz, v_den] at h4
  simp only [map_add, map_mul, map_pow, key.1, key.2, eval_X] at h4
  simp only [zero_mul, mul_zero, zero_add, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h4
  exact (mul_eq_zero.1 h4).resolve_right hi

theorem ck27j : ∀ i, (t27 i).all (fun u => u.1 + u.2.1 + u.2.2.1 == 31) = true := by decide +kernel

theorem T27_sys : IsSystem G27 31 T27 := by
  refine ⟨⟨fun i => ?_, fun w x => ?_⟩, T27_zero⟩
  · rw [T27_den, ← zero_add 31]; exact (isHomogeneous_C _ _).mul (den_hom _ (ck27j i))
  · obtain ⟨hM, h1⟩ := reflGroup_mem w.2
    have h2 : Inv (mat w) f27_2 := inv2_inv hM h1
    have h3 : Inv (mat w) f27_3 := inv3_inv hM h1
    funext i
    have h4 := congrFun (xi_inv hM h1 h2 h2 x) i
    have h5 := congrFun (xi_inv hM h1 h1 h2 x) i
    simp only [T27, map_add, map_sub, map_mul, map_pow, eval_C, eval_X]
    rw [h1 x, h2 x, h3 x]
    simp only [Matrix.mulVec, dotProduct] at h4 h5 ⊢
    rw [h4, h5, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring

theorem ck27k : (∀ i : Fin 3, evZ (t27 i) 0 0 1 = if i = 2 then ((-233629242946289212500000), 0) else (0, 0)) ∧
    ∀ i j : Fin 3, j ≠ 2 → evZ (dd j (t27 i)) 0 0 1 = if i = j then ((-233629242946289212500000), 0) else (0, 0) := by decide +kernel

/-- **`G₂₇`, `h = 30`.** On the line of `(0, 0, 1)` there is a fixed point `≠ 0` of `T` at which `dT` has the eigenvalue `1` on the plane `z = 0`. The system is not reduced. -/
theorem G27_line : (∃ s : ℂ, s • ![(0 : ℂ), 0, 1] ≠ 0 ∧ (∀ i, eval (s • ![(0 : ℂ), 0, 1]) (T27 i) = (s • ![(0 : ℂ), 0, 1]) i) ∧
      ∀ u ∈ {u : Fin 3 → ℂ | u 2 = 0}, (Matrix.of fun i j => eval (s • ![(0 : ℂ), 0, 1]) (pderiv j (T27 i))) *ᵥ u = u) ∧ NotRed G27 31 := by
  have hp : ![(0 : ℂ), 0, 1] = ![((0 : ℤ) : ℂ), ((0 : ℤ) : ℂ), ((1 : ℤ) : ℂ)] := by simp
  refine notRed_of_line (D := 30) (by norm_num) T27_sys (τ := r27 * (-233629242946289212500000)) (mul_ne_zero r27_ne (by norm_num)) ?_ ⟨![0, 1, 0], rfl, ?_⟩ ?_ ?_
  · intro h; have := congrFun h 2; simp at this
  · intro h; have := congrFun h 1; simp at this
  · intro i
    rw [T27_den, map_mul, eval_C, hp, evZ_den, ck27k.1 i]
    fin_cases i <;> simp [cv]
  · intro u hu
    refine col_sum fun i j hj => ?_
    have h8 : j ≠ 2 := fun h => hj (by rw [h]; exact hu)
    have h7 : pderiv j (T27 i) = C r27 * den 0 (dd j (t27 i)) := by rw [T27_den, den_dd]; exact grad_C _ _ j
    rw [Matrix.of_apply, h7, map_mul, eval_C, hp, evZ_den, ck27k.2 i j h8]
    split_ifs <;> simp [cv]

end G27

/-! ## The groups `G₂₅` and `G₂₆` -/
section Cubic

/-- `ω = exp(2 π i / 3)` -/
noncomputable def om3 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

theorem om3_prim : IsPrimitiveRoot om3 3 := by
  have := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  simpa [om3] using this

theorem om3_sq : om3 ^ 2 = - om3 - ((1 : ℤ) : ℂ) := by
  have h1 := om3_prim.geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at h1
  push_cast; linear_combination h1

/-- the diagonal reflection of order 3 -/
noncomputable def diagR (j : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal fun i => if i = j then om3 else 1
/-- the reflection of order 3 with the root `(1, 1, 1)`: `x ↦ x - (1 - ω)/3 (x₁ + x₂ + x₃) (1, 1, 1)` -/
noncomputable def rootR : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => (if i = j then 1 else 0) - (1 - om3) / 3

/-- the four generators of `G₂₅` -/
def gen25 : Set (GL (Fin 3) ℂ) := {g | (∃ j, (g : Matrix (Fin 3) (Fin 3) ℂ) = diagR j) ∨ (g : Matrix (Fin 3) (Fin 3) ℂ) = rootR}
/-- `G₂₅`: generated by the diagonal reflections of order 3 and the reflection of order 3 with the root `(1, 1, 1)` -/
def G25 : Subgroup (GL (Fin 3) ℂ) := Subgroup.closure gen25
/-- `G₂₆`: generated by `G₂₅` and the permutations of the coordinates -/
def G26 : Subgroup (GL (Fin 3) ℂ) := Subgroup.closure (gen25 ∪ {g | ∃ σ : Equiv.Perm (Fin 3), ∀ (x : Fin 3 → ℂ) i, ((g : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ x) i = x (σ i)})

/-- `T(M x) = M T(x)` -/
def Eqv (M : Matrix (Fin 3) (Fin 3) ℂ) (T : Fin 3 → Po) : Prop := ∀ x, (fun i => eval (M *ᵥ x) (T i)) = M *ᵥ fun i => eval x (T i)

theorem eqv_closure {S : Set (GL (Fin 3) ℂ)} {T : Fin 3 → Po} (h : ∀ g ∈ S, Eqv (g : Matrix (Fin 3) (Fin 3) ℂ) T) {g : GL (Fin 3) ℂ} (hg : g ∈ Subgroup.closure S) : Eqv (g : Matrix (Fin 3) (Fin 3) ℂ) T := by
  induction hg using Subgroup.closure_induction with
  | mem g hg => exact h g hg
  | one => exact fun x => by simp
  | mul a b _ _ ha hb => exact fun x => by rw [Units.val_mul, ← mulVec_mulVec, ha, hb, mulVec_mulVec]
  | inv a _ ha =>
    have h1 : (a : Matrix (Fin 3) (Fin 3) ℂ) * ((a⁻¹ : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) = 1 := by rw [← Units.val_mul, mul_inv_cancel]; rfl
    have h2 : ((a⁻¹ : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) * (a : Matrix (Fin 3) (Fin 3) ℂ) = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
    intro x
    have h3 := ha (((a⁻¹ : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ x)
    rw [mulVec_mulVec, h1, one_mulVec] at h3
    rw [h3, mulVec_mulVec, h2, one_mulVec]

/-- the variables, the cubes, and the forms of `3 r`, where `r` is the reflection with the root `(1, 1, 1)` -/
def cuS (p : SP) : SP := pw 1 p 3
def lS (i : Fin 3) : SP := match i with
  | 0 => [(1, 0, 0, 2, 1), (0, 1, 0, -1, 1), (0, 0, 1, -1, 1)]
  | 1 => [(1, 0, 0, -1, 1), (0, 1, 0, 2, 1), (0, 0, 1, -1, 1)]
  | 2 => [(1, 0, 0, -1, 1), (0, 1, 0, -1, 1), (0, 0, 1, 2, 1)]

theorem lS_den (i : Fin 3) (x : Fin 3 → ℂ) : eval x (den om3 (lS i)) = 3 * (rootR *ᵥ x) i := by
  fin_cases i <;> simp [eval_den, lS, cv, rootR, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- the rows of `3 r` -/
def rowS (i j : Fin 3) : SP := if i = j then [(0, 0, 0, 2, 1)] else [(0, 0, 0, -1, 1)]

theorem rowS_sum (i : Fin 3) (a : Fin 3 → ℂ) (x : Fin 3 → ℂ) (b : Fin 3 → SP) (hb : ∀ j, eval x (den om3 (b j)) = a j) :
    eval x (den om3 (dotS 1 (rowS i) b)) = 3 * (rootR *ᵥ a) i := by
  rw [den_dotS om3_sq, dotProduct, map_sum, Fin.sum_univ_three]
  simp only [map_mul, hb]
  fin_cases i <;> simp [rowS, eval_den, cv, rootR, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- `r` commutes with the cyclic shifts of the coordinates. -/
theorem rootR_shift (a : Fin 3 → ℂ) (i : Fin 3) : (rootR *ᵥ fun j => a (j + i)) = fun j => (rootR *ᵥ a) (j + i) := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [rootR, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem perm_next : ∀ (σ : Equiv.Perm (Fin 3)) (i : Fin 3), (σ (i + 1) = σ i + 1 ∧ σ (i + 2) = σ i + 2) ∨ (σ (i + 1) = σ i + 2 ∧ σ (i + 2) = σ i + 1) := by decide

end Cubic


section G25

/-- the form `A` of the coordinates of the system -/
def A25 {R : Type*} [CommRing R] (a b c : R) : R := 171 * a ^ 4 + 704 * a ^ 3 * (b + c) + 1100 * a ^ 2 * (b ^ 2 + c ^ 2) + 41096 * a ^ 2 * b * c + 748 * a * (b ^ 3 + c ^ 3) + 38390 * a * b * c * (b + c) + 193 * (b ^ 4 + c ^ 4) + 374 * (b ^ 3 * c + b * c ^ 3) + 374 * b ^ 2 * c ^ 2

/-- the system `T_j = x_j A(x_j³; x_k³, x_l³)` of degree 13 -/
noncomputable def T25 (i : Fin 3) : Po := X i * A25 (X i ^ 3) (X (i + 1) ^ 3) (X (i + 2) ^ 3)

theorem A25_symm {R : Type*} [CommRing R] (a b c : R) : A25 a b c = A25 a c b := by unfold A25; ring

theorem T25_eval (x : Fin 3 → ℂ) (i : Fin 3) : eval x (T25 i) = x i * A25 (x i ^ 3) (x (i + 1) ^ 3) (x (i + 2) ^ 3) := by
  simp only [T25, A25, map_add, map_mul, map_pow, eval_X, map_ofNat]

/-- the terms of `A` -/
def a25L : SP := [(4, 0, 0, 171, 0), (3, 1, 0, 704, 0), (3, 0, 1, 704, 0), (2, 2, 0, 1100, 0), (2, 1, 1, 41096, 0), (2, 0, 2, 1100, 0), (1, 3, 0, 748, 0), (1, 2, 1, 38390, 0), (1, 1, 2, 38390, 0), (1, 0, 3, 748, 0), (0, 4, 0, 193, 0), (0, 3, 1, 374, 0), (0, 2, 2, 374, 0), (0, 1, 3, 374, 0), (0, 0, 4, 193, 0)]

theorem a25_den (a b c : ℂ) : eval ![a, b, c] (den om3 a25L) = A25 a b c := by
  simp only [eval_den, a25L, cv, A25, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast; ring

/-- `l A(l³; l'³, l''³)` -/
def tl25 (l : Fin 3 → SP) (i : Fin 3) : SP := mul 1 (l i) (cmpS 1 a25L (cuS (l i)) (cuS (l (i + 1))) (cuS (l (i + 2))))

theorem tl25_eval (l : Fin 3 → SP) (i : Fin 3) (x : Fin 3 → ℂ) : eval x (den om3 (tl25 l i)) =
    eval x (den om3 (l i)) * A25 (eval x (den om3 (l i)) ^ 3) (eval x (den om3 (l (i + 1))) ^ 3) (eval x (den om3 (l (i + 2))) ^ 3) := by
  rw [tl25, den_mul om3_sq, map_mul, eval_cmpS om3_sq, a25_den]
  simp only [cuS, den_pw om3_sq, map_pow]

theorem T25_den (i : Fin 3) : T25 i = den om3 (tl25 vS i) := MvPolynomial.funext fun x => by
  rw [tl25_eval, T25_eval]; simp only [v_den, eval_X]

theorem ck25a : eqS 1 (tl25 lS 0) (sc 1 531441 0 (dotS 1 (rowS 0) (tl25 vS))) = true := by decide +kernel
theorem ck25b : ∀ i, (tl25 vS i).all (fun u => u.1 + u.2.1 + u.2.2.1 == 13) = true := by decide +kernel

theorem T25_hom (i : Fin 3) : (T25 i).IsHomogeneous 13 := by rw [T25_den]; exact den_hom _ (ck25b i)

theorem T25_gen {g : GL (Fin 3) ℂ} (hg : g ∈ gen25) : Eqv (g : Matrix (Fin 3) (Fin 3) ℂ) T25 := by
  intro x; funext i
  rcases hg with ⟨j, h⟩ | h
  · rw [h]
    have h3 : om3 ^ 3 = 1 := om3_prim.pow_eq_one
    have h1 : ∀ k, ((diagR j *ᵥ x) k) ^ 3 = x k ^ 3 := fun k => by
      rw [diagR, mulVec_diagonal]; split_ifs
      · rw [mul_pow, h3, one_mul]
      · rw [one_mul]
    rw [T25_eval, h1, h1, h1, diagR, mulVec_diagonal, mulVec_diagonal, T25_eval, mul_assoc]
  · rw [h]
    have base : ∀ y : Fin 3 → ℂ, eval (rootR *ᵥ y) (T25 0) = (rootR *ᵥ fun j => eval y (T25 j)) 0 := fun y => by
      have h1 := congrArg (eval y) (eqS_den om3_sq ck25a)
      rw [tl25_eval, den_sc om3_sq, map_mul, eval_C, rowS_sum 0 (fun j => eval y (T25 j)) y _ (fun j => by rw [T25_den]), lS_den, lS_den, lS_den] at h1
      have h2 := eval_smul (T25_hom 0) 3 (rootR *ᵥ y)
      rw [T25_eval] at h2
      simp only [Pi.smul_apply, smul_eq_mul] at h2
      rw [h2] at h1
      have h4 : cv om3 531441 0 = 3 ^ 12 := by simp [cv]; norm_num
      rw [h4] at h1
      exact mul_left_cancel₀ (pow_ne_zero 13 (three_ne_zero)) (by linear_combination h1)
    have h1 := base fun j => x (j + i)
    have h2 : (fun j => eval (fun j => x (j + i)) (T25 j)) = fun j => eval x (T25 (j + i)) := funext fun j => by
      rw [T25_eval, T25_eval, add_right_comm j 1 i, add_right_comm j 2 i]
    rw [h2, rootR_shift x, rootR_shift (fun j => eval x (T25 j)), T25_eval, zero_add, zero_add, zero_add, add_comm 1 i, add_comm 2 i, ← T25_eval] at h1
    refine h1.trans ?_
    change (rootR *ᵥ fun j => eval x (T25 j)) (0 + i) = _
    rw [zero_add]

/-- two of the three arguments -/
theorem two25 {X Z : ℂ} (h1 : X * A25 X Z 0 = 0) (h2 : Z * A25 Z X 0 = 0) : X = 0 ∧ Z = 0 := by
  by_cases hX : X = 0
  · refine ⟨hX, ?_⟩
    by_contra hZ
    have h3 := (mul_eq_zero.1 h2).resolve_left hZ
    rw [hX] at h3
    have h4 : (171) * Z ^ (12 / 3) = 0 := by linear_combination (exp := 1) h3 - (by unfold A25; ring : A25 Z 0 0 = (171) * Z ^ (12 / 3))
    exact hZ (pow_eq_zero_iff (by norm_num) |>.1 ((mul_eq_zero.1 h4).resolve_left (by norm_num)))
  · exfalso
    have h3 := (mul_eq_zero.1 h1).resolve_left hX
    by_cases hZ : Z = 0
    · rw [hZ] at h3
      have h4 : (171) * X ^ (12 / 3) = 0 := by linear_combination (exp := 1) h3 - (by unfold A25; ring : A25 X 0 0 = (171) * X ^ (12 / 3))
      exact hX (pow_eq_zero_iff (by norm_num) |>.1 ((mul_eq_zero.1 h4).resolve_left (by norm_num)))
    · have h4 := (mul_eq_zero.1 h2).resolve_left hZ
      unfold A25 at h3 h4
      have h5 : X ^ 7 = 0 := by linear_combination (349867/128304*X^3 + 205895/32076*X^2*Z + 57503/11664*X*Z^2 + 1178/891*Z^3) * h3 + (-34369/14256*X^3 - 100885/16038*X^2*Z - 60701/11664*X*Z^2 - 11966/8019*Z^3) * h4
      exact hX (pow_eq_zero_iff (by norm_num) |>.1 h5)

/-- two equal arguments -/
theorem eq25 {X Z : ℂ} (h3 : A25 X X Z = 0) (h4 : A25 Z X X = 0) : X = 0 := by
  unfold A25 at h3 h4
  have h5 : X ^ 7 = 0 := by linear_combination (7639247683/10280848376430*X^3 + 207282354689/452357328562920*X^2*Z + 826121431/56544666070365*X*Z^2 + 962617/529072898904*Z^3) * h3 + (-21822703/28205345340*X^3 - 191080233611/452357328562920*X^2*Z - 2605417057/226178664281460*X*Z^2 - 185785081/90471465712584*Z^3) * h4
  exact pow_eq_zero_iff (by norm_num) |>.1 h5

/-- `A(X; Y, Z)` is a polynomial of degree 2 in `X` with coefficients that are symmetric in `X`, `Y`, `Z`. -/
theorem quad25 {X Y Z p q r : ℂ} (hp : p = X + Y + Z) (hq : q = X * Y + Y * Z + Z * X) (hr : r = X * Y * Z) :
    A25 X Y Z = (-396*p^2) * X ^ 2 + (374*p^3 + 2376*r) * X + (193*p^4 - 398*p^2*q + 36918*p*r + 12*q^2) := by
  subst hp hq hr; unfold A25; ring

theorem three25 {X Y Z : ℂ} (h1 : A25 X Y Z = 0) (h2 : A25 Y Z X = 0) (h3 : A25 Z X Y = 0) : X * Y * Z = 0 := by
  by_cases hxy : X = Y
  · subst hxy; rw [A25_symm X Z X] at h2; rw [eq25 h2 h3]; ring
  by_cases hyz : Y = Z
  · subst hyz; rw [eq25 (X := Y) (Z := X) (by rw [A25_symm]; exact h3) h1]; ring
  by_cases hxz : X = Z
  · subst hxz; rw [eq25 (X := X) (Z := Y) h3 h2]; ring
  obtain ⟨p, hp⟩ : ∃ p, p = X + Y + Z := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = X * Y + Y * Z + Z * X := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = X * Y * Z := ⟨_, rfl⟩
  rw [quad25 hp hq hr] at h1
  rw [quad25 (p := p) (q := q) (r := r) (by rw [hp]; ring) (by rw [hq]; ring) (by rw [hr]; ring)] at h2 h3
  obtain ⟨h2, h1, h0⟩ : -396*p^2 = 0 ∧ 374*p^3 + 2376*r = 0 ∧ 193*p^4 - 398*p^2*q + 36918*p*r + 12*q^2 = 0 := by
    generalize -396*p^2 = u at *
    generalize 374*p^3 + 2376*r = v at *
    generalize 193*p^4 - 398*p^2*q + 36918*p*r + 12*q^2 = w at *
    have g1 : u * (X + Y) + v = 0 := (mul_eq_zero.1 (show (X - Y) * (u * (X + Y) + v) = 0 by linear_combination h1 - h2)).resolve_left (sub_ne_zero.2 hxy)
    have g2 : u * (Y + Z) + v = 0 := (mul_eq_zero.1 (show (Y - Z) * (u * (Y + Z) + v) = 0 by linear_combination h2 - h3)).resolve_left (sub_ne_zero.2 hyz)
    have g3 : u = 0 := (mul_eq_zero.1 (show (X - Z) * u = 0 by linear_combination g1 - g2)).resolve_left (sub_ne_zero.2 hxz)
    have g4 : v = 0 := by linear_combination g1 - (X + Y) * g3
    exact ⟨g3, g4, by linear_combination h1 - X ^ 2 * g3 - X * g4⟩
  have e : r = 0 := by
    have e1 : p = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linear_combination -h2 / 396)
    rw [e1] at h1 h0
    have e3 : r = 0 := by linear_combination h1 / 2376
    rw [e3] at h0
    have e2 : q = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linear_combination h0 / 12)
    exact e3
  rw [← hr, e]

theorem T25_zero (x : Fin 3 → ℂ) (h : ∀ i, eval x (T25 i) = 0) : x = 0 := by
  have h' : ∀ i, x i ^ 3 * A25 (x i ^ 3) (x (i + 1) ^ 3) (x (i + 2) ^ 3) = 0 := fun i => by
    have := h i; rw [T25_eval] at this; linear_combination x i ^ 2 * this
  have h0 := h' 0; have h1 := h' 1; have h2 := h' 2
  have a1 : (0 : Fin 3) + 1 = 1 := rfl
  have a2 : (0 : Fin 3) + 2 = 2 := rfl
  have a3 : (1 : Fin 3) + 1 = 2 := rfl
  have a4 : (1 : Fin 3) + 2 = 0 := rfl
  have a5 : (2 : Fin 3) + 1 = 0 := rfl
  have a6 : (2 : Fin 3) + 2 = 1 := rfl
  rw [a1, a2] at h0; rw [a3, a4] at h1; rw [a5, a6] at h2
  have key : x 0 ^ 3 = 0 ∧ x 1 ^ 3 = 0 ∧ x 2 ^ 3 = 0 := by
    generalize x 0 ^ 3 = X at *
    generalize x 1 ^ 3 = Y at *
    generalize x 2 ^ 3 = Z at *
    have hc : X * Y * Z = 0 := by
      by_cases hX : X = 0
      · rw [hX]; ring
      by_cases hY : Y = 0
      · rw [hY]; ring
      by_cases hZ : Z = 0
      · rw [hZ]; ring
      exact three25 ((mul_eq_zero.1 h0).resolve_left hX) ((mul_eq_zero.1 h1).resolve_left hY) ((mul_eq_zero.1 h2).resolve_left hZ)
    rcases mul_eq_zero.1 hc with hc | hc
    · rcases mul_eq_zero.1 hc with hc | hc
      · rw [hc] at h1 h2; rw [A25_symm Z 0 Y] at h2
        exact ⟨hc, two25 h1 h2⟩
      · rw [hc] at h0 h2; rw [A25_symm X 0 Z] at h0
        have := two25 h0 h2; exact ⟨this.1, hc, this.2⟩
    · rw [hc] at h0 h1; rw [A25_symm Y 0 X] at h1
      have := two25 h0 h1; exact ⟨this.1, this.2, hc⟩
  funext i
  fin_cases i
  · exact pow_eq_zero_iff (n := 3) (by norm_num) |>.1 key.1
  · exact pow_eq_zero_iff (n := 3) (by norm_num) |>.1 key.2.1
  · exact pow_eq_zero_iff (n := 3) (by norm_num) |>.1 key.2.2

theorem T25_sys : IsSystem G25 13 T25 := by
  exact ⟨⟨T25_hom, fun w x => eqv_closure (fun g hg => T25_gen hg) w.2 x⟩, T25_zero⟩

theorem ck25k : (∀ i : Fin 3, evZ (tl25 vS i) 1 (-1) 0 = if i = 0 then ((12), 0) else if i = 1 then (-(12), 0) else (0, 0)) ∧
    ∀ i : Fin 3, evZ (dd 2 (tl25 vS i)) 1 (-1) 0 = if i = 2 then ((12), 0) else (0, 0) := by decide +kernel

/-- **`G₂₅`, `h = 12`.** On the line of `(1, -1, 0)` there is a fixed point `≠ 0` of `T` at which `dT` has the eigenvalue `1` on the vector `(0, 0, 1)`. The system is not reduced. -/
theorem G25_line : (∃ s : ℂ, s • ![(1 : ℂ), -1, 0] ≠ 0 ∧ (∀ i, eval (s • ![(1 : ℂ), -1, 0]) (T25 i) = (s • ![(1 : ℂ), -1, 0]) i) ∧
      ∀ u ∈ {u : Fin 3 → ℂ | u = ![0, 0, 1]}, (Matrix.of fun i j => eval (s • ![(1 : ℂ), -1, 0]) (pderiv j (T25 i))) *ᵥ u = u) ∧ NotRed G25 13 := by
  have hp : ![(1 : ℂ), -1, 0] = ![((1 : ℤ) : ℂ), ((-1 : ℤ) : ℂ), ((0 : ℤ) : ℂ)] := by simp
  refine notRed_of_line (D := 12) (by norm_num) T25_sys (τ := (12)) (by norm_num) ?_ ⟨_, rfl, ?_⟩ ?_ ?_
  · intro h; have := congrFun h 0; simp at this
  · intro h; have := congrFun h 2; simp at this
  · intro i
    rw [T25_den, hp, evZ_den, ck25k.1 i]
    fin_cases i <;> simp [cv]
  · rintro u rfl
    refine col_sum fun i j hj => ?_
    have h8 : j = 2 := by fin_cases j <;> simp at hj ⊢
    subst h8
    rw [Matrix.of_apply, T25_den, ← den_dd, hp, evZ_den, ck25k.2 i]
    split_ifs <;> simp [cv]

end G25


section G26

/-- the form `A` of the coordinates of the system -/
def A26 {R : Type*} [CommRing R] (a b c : R) : R := -763 * a ^ 6 + 5134 * a ^ 5 * (b + c) - 58378 * a ^ 4 * (b ^ 2 + c ^ 2) - 34952 * a ^ 4 * b * c + 289306 * a ^ 3 * (b ^ 3 + c ^ 3) + 1562266 * a ^ 3 * b * c * (b + c) - 119000 * a ^ 2 * (b ^ 4 + c ^ 4) + 1441702 * a ^ 2 * b * c * (b ^ 2 + c ^ 2) + 5419668 * a ^ 2 * b ^ 2 * c ^ 2 + 14756 * a * (b ^ 5 + c ^ 5) + 7378 * a * b * c * (b ^ 3 + c ^ 3) + 1656242 * a * b ^ 2 * c ^ 2 * (b + c) - 763 * (b ^ 6 + c ^ 6) + 7378 * (b ^ 5 * c + b ^ 4 * c ^ 2 + b ^ 3 * c ^ 3 + b ^ 2 * c ^ 4 + b * c ^ 5)

/-- the system `T_j = x_j A(x_j³; x_k³, x_l³)` of degree 19 -/
noncomputable def T26 (i : Fin 3) : Po := X i * A26 (X i ^ 3) (X (i + 1) ^ 3) (X (i + 2) ^ 3)

theorem A26_symm {R : Type*} [CommRing R] (a b c : R) : A26 a b c = A26 a c b := by unfold A26; ring

theorem T26_eval (x : Fin 3 → ℂ) (i : Fin 3) : eval x (T26 i) = x i * A26 (x i ^ 3) (x (i + 1) ^ 3) (x (i + 2) ^ 3) := by
  simp only [T26, A26, map_add, map_sub, map_neg, map_mul, map_pow, eval_X, map_ofNat]

/-- the terms of `A` -/
def a26L : SP := [(6, 0, 0, -763, 0), (5, 1, 0, 5134, 0), (5, 0, 1, 5134, 0), (4, 2, 0, -58378, 0), (4, 1, 1, -34952, 0), (4, 0, 2, -58378, 0), (3, 3, 0, 289306, 0), (3, 2, 1, 1562266, 0), (3, 1, 2, 1562266, 0), (3, 0, 3, 289306, 0), (2, 4, 0, -119000, 0), (2, 3, 1, 1441702, 0), (2, 2, 2, 5419668, 0), (2, 1, 3, 1441702, 0), (2, 0, 4, -119000, 0), (1, 5, 0, 14756, 0), (1, 4, 1, 7378, 0), (1, 3, 2, 1656242, 0), (1, 2, 3, 1656242, 0), (1, 1, 4, 7378, 0), (1, 0, 5, 14756, 0), (0, 6, 0, -763, 0), (0, 5, 1, 7378, 0), (0, 4, 2, 7378, 0), (0, 3, 3, 7378, 0), (0, 2, 4, 7378, 0), (0, 1, 5, 7378, 0), (0, 0, 6, -763, 0)]

theorem a26_den (a b c : ℂ) : eval ![a, b, c] (den om3 a26L) = A26 a b c := by
  simp only [eval_den, a26L, cv, A26, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast; ring

/-- `l A(l³; l'³, l''³)` -/
def tl26 (l : Fin 3 → SP) (i : Fin 3) : SP := mul 1 (l i) (cmpS 1 a26L (cuS (l i)) (cuS (l (i + 1))) (cuS (l (i + 2))))

theorem tl26_eval (l : Fin 3 → SP) (i : Fin 3) (x : Fin 3 → ℂ) : eval x (den om3 (tl26 l i)) =
    eval x (den om3 (l i)) * A26 (eval x (den om3 (l i)) ^ 3) (eval x (den om3 (l (i + 1))) ^ 3) (eval x (den om3 (l (i + 2))) ^ 3) := by
  rw [tl26, den_mul om3_sq, map_mul, eval_cmpS om3_sq, a26_den]
  simp only [cuS, den_pw om3_sq, map_pow]

theorem T26_den (i : Fin 3) : T26 i = den om3 (tl26 vS i) := MvPolynomial.funext fun x => by
  rw [tl26_eval, T26_eval]; simp only [v_den, eval_X]

theorem ck26a : eqS 1 (tl26 lS 0) (sc 1 387420489 0 (dotS 1 (rowS 0) (tl26 vS))) = true := by decide +kernel
theorem ck26b : ∀ i, (tl26 vS i).all (fun u => u.1 + u.2.1 + u.2.2.1 == 19) = true := by decide +kernel

theorem T26_hom (i : Fin 3) : (T26 i).IsHomogeneous 19 := by rw [T26_den]; exact den_hom _ (ck26b i)

theorem T26_gen {g : GL (Fin 3) ℂ} (hg : g ∈ gen25) : Eqv (g : Matrix (Fin 3) (Fin 3) ℂ) T26 := by
  intro x; funext i
  rcases hg with ⟨j, h⟩ | h
  · rw [h]
    have h3 : om3 ^ 3 = 1 := om3_prim.pow_eq_one
    have h1 : ∀ k, ((diagR j *ᵥ x) k) ^ 3 = x k ^ 3 := fun k => by
      rw [diagR, mulVec_diagonal]; split_ifs
      · rw [mul_pow, h3, one_mul]
      · rw [one_mul]
    rw [T26_eval, h1, h1, h1, diagR, mulVec_diagonal, mulVec_diagonal, T26_eval, mul_assoc]
  · rw [h]
    have base : ∀ y : Fin 3 → ℂ, eval (rootR *ᵥ y) (T26 0) = (rootR *ᵥ fun j => eval y (T26 j)) 0 := fun y => by
      have h1 := congrArg (eval y) (eqS_den om3_sq ck26a)
      rw [tl26_eval, den_sc om3_sq, map_mul, eval_C, rowS_sum 0 (fun j => eval y (T26 j)) y _ (fun j => by rw [T26_den]), lS_den, lS_den, lS_den] at h1
      have h2 := eval_smul (T26_hom 0) 3 (rootR *ᵥ y)
      rw [T26_eval] at h2
      simp only [Pi.smul_apply, smul_eq_mul] at h2
      rw [h2] at h1
      have h4 : cv om3 387420489 0 = 3 ^ 18 := by simp [cv]; norm_num
      rw [h4] at h1
      exact mul_left_cancel₀ (pow_ne_zero 19 (three_ne_zero)) (by linear_combination h1)
    have h1 := base fun j => x (j + i)
    have h2 : (fun j => eval (fun j => x (j + i)) (T26 j)) = fun j => eval x (T26 (j + i)) := funext fun j => by
      rw [T26_eval, T26_eval, add_right_comm j 1 i, add_right_comm j 2 i]
    rw [h2, rootR_shift x, rootR_shift (fun j => eval x (T26 j)), T26_eval, zero_add, zero_add, zero_add, add_comm 1 i, add_comm 2 i, ← T26_eval] at h1
    refine h1.trans ?_
    change (rootR *ᵥ fun j => eval x (T26 j)) (0 + i) = _
    rw [zero_add]

/-- two of the three arguments -/
theorem two26 {X Z : ℂ} (h1 : X * A26 X Z 0 = 0) (h2 : Z * A26 Z X 0 = 0) : X = 0 ∧ Z = 0 := by
  by_cases hX : X = 0
  · refine ⟨hX, ?_⟩
    by_contra hZ
    have h3 := (mul_eq_zero.1 h2).resolve_left hZ
    rw [hX] at h3
    have h4 : (-763) * Z ^ (18 / 3) = 0 := by linear_combination (exp := 1) h3 - (by unfold A26; ring : A26 Z 0 0 = (-763) * Z ^ (18 / 3))
    exact hZ (pow_eq_zero_iff (by norm_num) |>.1 ((mul_eq_zero.1 h4).resolve_left (by norm_num)))
  · exfalso
    have h3 := (mul_eq_zero.1 h1).resolve_left hX
    by_cases hZ : Z = 0
    · rw [hZ] at h3
      have h4 : (-763) * X ^ (18 / 3) = 0 := by linear_combination (exp := 1) h3 - (by unfold A26; ring : A26 X 0 0 = (-763) * X ^ (18 / 3))
      exact hX (pow_eq_zero_iff (by norm_num) |>.1 ((mul_eq_zero.1 h4).resolve_left (by norm_num)))
    · have h4 := (mul_eq_zero.1 h2).resolve_left hZ
      unfold A26 at h3 h4
      have h5 : X ^ 11 = 0 := by linear_combination (-559883270172985856131/564321136351622548936650*X^5 - 22568266561926616057663/2257284545406490195746600*X^4*Z + 478751332222328703780083/7900495908922715685113100*X^3*Z^2 - 468924522195997804523/37178804277283367929944*X^2*Z^3 + 1435804375849852145691/1316749318153785947518850*X*Z^4 - 1164277572716068887/6903010842221682555800*Z^5) * h3 + (-1258075240455360923933/3950247954461357842556550*X^5 - 44828127312312227523967/15800991817845431370226200*X^4*Z - 9031411448821492093607/158009918178454313702262*X^3*Z^2 + 3379628052511044699011/132781443847440599749800*X^2*Z^3 - 1210421164862387386677/376214090901081699291100*X*Z^4 + 1164277572716068887/6903010842221682555800*Z^5) * h4
      exact hX (pow_eq_zero_iff (by norm_num) |>.1 h5)

/-- two equal arguments -/
theorem eq26 {X Z : ℂ} (h3 : A26 X X Z = 0) (h4 : A26 Z X X = 0) : X = 0 := by
  unfold A26 at h3 h4
  have h5 : X ^ 11 = 0 := by linear_combination (419948700132088/40698115283453931639*X^5 + 41320046951866061/2075603879456150513589*X^4*Z + 121797476460282979/14529227156193053595123*X^3*Z^2 - 1655072695932163/4843075718731017865041*X^2*Z^3 + 671561551946549/29058454312386107190246*X*Z^4 - 265089037193/152337899409625725768*Z^5) * h3 + (-1022212687129/104953233776751612*X^5 - 304621915591290082/14529227156193053595123*X^4*Z - 223649035257719615/29058454312386107190246*X^3*Z^2 + 474724048054594/2075603879456150513589*X^2*Z^3 - 416556623079881/8302415517824602054356*X*Z^4 + 265089037193/152337899409625725768*Z^5) * h4
  exact pow_eq_zero_iff (by norm_num) |>.1 h5

/-- `A(X; Y, Z)` is a polynomial of degree 2 in `X` with coefficients that are symmetric in `X`, `Y`, `Z`. -/
theorem quad26 {X Y Z p q r : ℂ} (hp : p = X + Y + Z) (hq : q = X * Y + Y * Z + Z * X) (hr : r = X * Y * Z) :
    A26 X Y Z = (-7378*p^4 + 146268*p^2*q + 320382*p*r - 479196*q^2) * X ^ 2 + (7378*p^5 - 155890*p^3*q - 340578*p^2*r + 559062*p*q^2 - 398412*q*r) * X + (-763*p^6 + 11956*p^4*q + 99666*p^3*r - 29001*p^2*q^2 + 1180116*p*q*r + 8904*q^3 + 1465695*r^2) := by
  subst hp hq hr; unfold A26; ring

theorem three26 {X Y Z : ℂ} (h1 : A26 X Y Z = 0) (h2 : A26 Y Z X = 0) (h3 : A26 Z X Y = 0) : X * Y * Z = 0 := by
  by_cases hxy : X = Y
  · subst hxy; rw [A26_symm X Z X] at h2; rw [eq26 h2 h3]; ring
  by_cases hyz : Y = Z
  · subst hyz; rw [eq26 (X := Y) (Z := X) (by rw [A26_symm]; exact h3) h1]; ring
  by_cases hxz : X = Z
  · subst hxz; rw [eq26 (X := X) (Z := Y) h3 h2]; ring
  obtain ⟨p, hp⟩ : ∃ p, p = X + Y + Z := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = X * Y + Y * Z + Z * X := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = X * Y * Z := ⟨_, rfl⟩
  rw [quad26 hp hq hr] at h1
  rw [quad26 (p := p) (q := q) (r := r) (by rw [hp]; ring) (by rw [hq]; ring) (by rw [hr]; ring)] at h2 h3
  obtain ⟨h2, h1, h0⟩ : -7378*p^4 + 146268*p^2*q + 320382*p*r - 479196*q^2 = 0 ∧ 7378*p^5 - 155890*p^3*q - 340578*p^2*r + 559062*p*q^2 - 398412*q*r = 0 ∧ -763*p^6 + 11956*p^4*q + 99666*p^3*r - 29001*p^2*q^2 + 1180116*p*q*r + 8904*q^3 + 1465695*r^2 = 0 := by
    generalize -7378*p^4 + 146268*p^2*q + 320382*p*r - 479196*q^2 = u at *
    generalize 7378*p^5 - 155890*p^3*q - 340578*p^2*r + 559062*p*q^2 - 398412*q*r = v at *
    generalize -763*p^6 + 11956*p^4*q + 99666*p^3*r - 29001*p^2*q^2 + 1180116*p*q*r + 8904*q^3 + 1465695*r^2 = w at *
    have g1 : u * (X + Y) + v = 0 := (mul_eq_zero.1 (show (X - Y) * (u * (X + Y) + v) = 0 by linear_combination h1 - h2)).resolve_left (sub_ne_zero.2 hxy)
    have g2 : u * (Y + Z) + v = 0 := (mul_eq_zero.1 (show (Y - Z) * (u * (Y + Z) + v) = 0 by linear_combination h2 - h3)).resolve_left (sub_ne_zero.2 hyz)
    have g3 : u = 0 := (mul_eq_zero.1 (show (X - Z) * u = 0 by linear_combination g1 - g2)).resolve_left (sub_ne_zero.2 hxz)
    have g4 : v = 0 := by linear_combination g1 - (X + Y) * g3
    exact ⟨g3, g4, by linear_combination h1 - X ^ 2 * g3 - X * g4⟩
  have e : r = 0 := by
    have e1 : p = 0 := pow_eq_zero_iff (n := 10) (by norm_num) |>.1 (by linear_combination (-14585605896256431073637368/118210719294198126511530615*p^4 + 1975822473450202601841700553/814340510693364871523877570*p^2*q + 594405193326701876426531/111112090420707445971330*p*r - 119906221842872226516469999/15080379827654905028219955*q^2) * h0 + (-14430677037417377172573763/1143065120514539682047277690*p^5 + 15293363379266585923750573607/83062732090723216895435512140*p^3*q + 1908008343555398345706851957/4614596227262400938635306230*p^2*r - 3696071739618116669043773422/6921894340893601407952959345*p*q^2 + 1988344295291273163/10752387369372316906*q*r) * h1 + (-968088494472177837118337647/791073638959268732337481068*p^3*r - 532535261658856213589927/3756285085276679640728780*p^2*q^2 - 8315483912853548966488893287/439485354977371517965267260*p*q*r - 438277914322222621060200686/2966526146097257746265554005*q^3 - 244755079605112537352101/10000804527872830082268*r^2) * h2)
    rw [e1] at h2 h0
    have e2 : q = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linear_combination -h2 / 479196)
    rw [e2] at h0
    have e3 : r = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linear_combination h0 / 1465695)
    exact e3
  rw [← hr, e]

theorem T26_zero (x : Fin 3 → ℂ) (h : ∀ i, eval x (T26 i) = 0) : x = 0 := by
  have h' : ∀ i, x i ^ 3 * A26 (x i ^ 3) (x (i + 1) ^ 3) (x (i + 2) ^ 3) = 0 := fun i => by
    have := h i; rw [T26_eval] at this; linear_combination x i ^ 2 * this
  have h0 := h' 0; have h1 := h' 1; have h2 := h' 2
  have a1 : (0 : Fin 3) + 1 = 1 := rfl
  have a2 : (0 : Fin 3) + 2 = 2 := rfl
  have a3 : (1 : Fin 3) + 1 = 2 := rfl
  have a4 : (1 : Fin 3) + 2 = 0 := rfl
  have a5 : (2 : Fin 3) + 1 = 0 := rfl
  have a6 : (2 : Fin 3) + 2 = 1 := rfl
  rw [a1, a2] at h0; rw [a3, a4] at h1; rw [a5, a6] at h2
  have key : x 0 ^ 3 = 0 ∧ x 1 ^ 3 = 0 ∧ x 2 ^ 3 = 0 := by
    generalize x 0 ^ 3 = X at *
    generalize x 1 ^ 3 = Y at *
    generalize x 2 ^ 3 = Z at *
    have hc : X * Y * Z = 0 := by
      by_cases hX : X = 0
      · rw [hX]; ring
      by_cases hY : Y = 0
      · rw [hY]; ring
      by_cases hZ : Z = 0
      · rw [hZ]; ring
      exact three26 ((mul_eq_zero.1 h0).resolve_left hX) ((mul_eq_zero.1 h1).resolve_left hY) ((mul_eq_zero.1 h2).resolve_left hZ)
    rcases mul_eq_zero.1 hc with hc | hc
    · rcases mul_eq_zero.1 hc with hc | hc
      · rw [hc] at h1 h2; rw [A26_symm Z 0 Y] at h2
        exact ⟨hc, two26 h1 h2⟩
      · rw [hc] at h0 h2; rw [A26_symm X 0 Z] at h0
        have := two26 h0 h2; exact ⟨this.1, hc, this.2⟩
    · rw [hc] at h0 h1; rw [A26_symm Y 0 X] at h1
      have := two26 h0 h1; exact ⟨this.1, this.2, hc⟩
  funext i
  fin_cases i
  · exact pow_eq_zero_iff (n := 3) (by norm_num) |>.1 key.1
  · exact pow_eq_zero_iff (n := 3) (by norm_num) |>.1 key.2.1
  · exact pow_eq_zero_iff (n := 3) (by norm_num) |>.1 key.2.2

theorem T26_sys : IsSystem G26 19 T26 := by
  refine ⟨⟨T26_hom, fun w x => eqv_closure (S := gen25 ∪ _) (fun g hg => ?_) w.2 x⟩, T26_zero⟩
  rcases hg with hg | ⟨σ, hσ⟩
  · exact T26_gen hg
  · intro y; funext i
    rw [hσ, T26_eval, T26_eval, hσ, hσ, hσ]
    rcases perm_next σ i with h | h
    · rw [h.1, h.2]
    · rw [h.1, h.2, A26_symm]

theorem ck26k : (∀ i : Fin 3, evZ (tl26 vS i) 1 0 0 = if i = 0 then ((-763), 0) else (0, 0)) ∧
    ∀ i j : Fin 3, j ≠ 0 → evZ (dd j (tl26 vS i)) 1 0 0 = if i = j then ((-763), 0) else (0, 0) := by decide +kernel

/-- **`G₂₆`, `h = 18`.** On the line of `(1, 0, 0)` there is a fixed point `≠ 0` of `T` at which `dT` has the eigenvalue `1` on the plane `x₁ = 0`. The system is not reduced. -/
theorem G26_line : (∃ s : ℂ, s • ![(1 : ℂ), 0, 0] ≠ 0 ∧ (∀ i, eval (s • ![(1 : ℂ), 0, 0]) (T26 i) = (s • ![(1 : ℂ), 0, 0]) i) ∧
      ∀ u ∈ {u : Fin 3 → ℂ | u 0 = 0}, (Matrix.of fun i j => eval (s • ![(1 : ℂ), 0, 0]) (pderiv j (T26 i))) *ᵥ u = u) ∧ NotRed G26 19 := by
  have hp : ![(1 : ℂ), 0, 0] = ![((1 : ℤ) : ℂ), ((0 : ℤ) : ℂ), ((0 : ℤ) : ℂ)] := by simp
  refine notRed_of_line (D := 18) (by norm_num) T26_sys (τ := (-763)) (by norm_num) ?_ ⟨![0, 1, 0], rfl, ?_⟩ ?_ ?_
  · intro h; have := congrFun h 0; simp at this
  · intro h; have := congrFun h 1; simp at this
  · intro i
    rw [T26_den, hp, evZ_den, ck26k.1 i]
    fin_cases i <;> simp [cv]
  · intro u hu
    refine col_sum fun i j hj => ?_
    have h8 : j ≠ 0 := fun h => hj (by rw [h]; exact hu)
    rw [Matrix.of_apply, T26_den, ← den_dd, hp, evZ_den, ck26k.2 i j h8]
    split_ifs <;> simp [cv]

end G26


/-! ## The remark -/
section Remark

/-- A change of the basis: `W' = g W g⁻¹`. -/
theorem notRed_conj {W : Subgroup (GL (Fin 3) ℂ)} {D : ℕ} (g : GL (Fin 3) ℂ) (h : NotRed (W.map (MulAut.conj g).toMonoidHom) D) : NotRed W D := by
  obtain ⟨⟨T', hT'⟩, hS, hR⟩ := h
  obtain ⟨hhom, heq⟩ := hT'
  let A : Matrix (Fin 3) (Fin 3) ℂ := (g : Matrix (Fin 3) (Fin 3) ℂ)
  let B : Matrix (Fin 3) (Fin 3) ℂ := ((g⁻¹ : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ)
  have hAB : A * B = 1 := by rw [← Units.val_mul, mul_inv_cancel]; rfl
  have hBA : B * A = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
  let T : Fin 3 → Po := fun i => ∑ j, C (B i j) * lin A (T' j)
  have hT : ∀ x, (fun i => eval x (T i)) = B *ᵥ fun j => eval (A *ᵥ x) (T' j) := fun x => by
    funext i
    simp only [T, map_sum, map_mul, eval_C, eval_lin]; rfl
  have hE : T ∈ EqMaps W D := by
    refine ⟨fun i => ?_, fun w x => ?_⟩
    · refine IsHomogeneous.sum _ _ _ fun j _ => ?_
      rw [← zero_add D]
      refine (isHomogeneous_C _ _).mul ?_
      have h1 : ∀ i, (∑ j, C (A i j) * X j : Po).IsHomogeneous 1 := fun i => IsHomogeneous.sum _ _ _ fun j _ => by
        rw [← zero_add 1]; exact (isHomogeneous_C _ _).mul (isHomogeneous_X _ _)
      have h2 := (hhom j).aeval _ h1
      rwa [one_mul] at h2
    · have h1 := heq ⟨g * w.1 * g⁻¹, ⟨w.1, w.2, rfl⟩⟩ (A *ᵥ x)
      have h2 : mat (⟨g * w.1 * g⁻¹, ⟨w.1, w.2, rfl⟩⟩ : W.map (MulAut.conj g).toMonoidHom) = A * mat w * B := by
        change ((g * w.1 * g⁻¹ : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) = _
        rw [Units.val_mul, Units.val_mul]
      rw [h2, mulVec_mulVec, mul_assoc, hBA, mul_one] at h1
      have h3 := hT (mat w *ᵥ x)
      rw [mulVec_mulVec, h1, mulVec_mulVec, ← mul_assoc, ← mul_assoc, hBA, one_mul, ← mulVec_mulVec, ← hT x] at h3
      exact h3
  have hZ : ∀ x, (∀ i, eval x (T i) = 0) → x = 0 := fun x hx => by
    have h1 : B *ᵥ (fun j => eval (A *ᵥ x) (T' j)) = 0 := by rw [← hT x]; exact funext hx
    have h2 : (fun j => eval (A *ᵥ x) (T' j)) = 0 := by
      have := congrArg (A *ᵥ ·) h1
      simpa only [mulVec_mulVec, hAB, one_mulVec, mulVec_zero] using this
    have h3 := hS.2 _ (congrFun h2)
    have := congrArg (B *ᵥ ·) h3
    simpa only [mulVec_mulVec, hBA, one_mulVec, mulVec_zero] using this
  refine ⟨⟨T, hE⟩, ⟨hE, hZ⟩, fun h => hR ⟨hS, fun y hy u hu => ?_⟩⟩
  have hAy : A *ᵥ (B *ᵥ y) = y := by rw [mulVec_mulVec, hAB, one_mulVec]
  have h1 : (B *ᵥ y) ∈ VT T := fun i => by
    have h2 := congrFun (hT (B *ᵥ y)) i
    rw [hAy] at h2
    have h3 : (fun j => eval y (T' j)) = y := funext hy
    rw [h3] at h2; exact h2
  have h4 : (Matrix.of fun i j => eval (B *ᵥ y) (pderiv j (T i))) = B * (Matrix.of fun i j => eval y (pderiv j (T' i))) * A := by
    ext i j
    simp only [Matrix.of_apply, T, map_sum]
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul, map_mul, eval_C, pderiv_lin, map_sum, Matrix.mul_apply]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, eval_C, eval_lin, hAy, Matrix.of_apply, mul_comm]
  have h5 := h.2 _ h1 (B *ᵥ u) (by
    change (Matrix.of fun i j => eval (B *ᵥ y) (pderiv j (T i))) *ᵥ _ = _
    rw [h4, mulVec_mulVec, mul_assoc, hAB, mul_one, ← mulVec_mulVec]
    exact congrArg (B *ᵥ ·) hu)
  have := congrArg (A *ᵥ ·) h5
  simpa only [mulVec_mulVec, hAB, one_mulVec, mulVec_zero] using this

/-- `W` is real: in some basis all matrices of `W` are real. -/
def IsRealGp (W : Subgroup (GL (Fin 3) ℂ)) : Prop := ∃ g : GL (Fin 3) ℂ, ∀ w ∈ W, ∀ i j, (((g * w * g⁻¹ : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) i j).im = 0

/-- `W` is conjugate to `G` in `GL₃(ℂ)`. -/
def ConjTo (W G : Subgroup (GL (Fin 3) ℂ)) : Prop := ∃ g : GL (Fin 3) ℂ, W.map (MulAut.conj g).toMonoidHom = G

/-- **The groups of rank 3 with (D) that are not real.** This is not a published theorem and not a cited hypothesis: it is derived in Lean, by `rank_three_of_table` in `S12_7_Table`, from the list of the groups of rank 3 in
[G. C. Shephard, J. A. Todd, Finite unitary reflection groups, Canad. J. Math. 6 (1954), 274-304]. The article does not have the condition (D). The statement: let `W` be a finite irreducible reflection group on `ℂ³` with the property (D) for the number `h`, and let `W` be not real. Then `W` is conjugate to `G(d,1,3)` with `h = 3 d` or to `G(d,d,3)` with `h = 2 d`, `d ≥ 3`,
or to `G₂₄` with `h = 14`, to `G₂₅` with `h = 12`, to `G₂₆` with `h = 18` or to `G₂₇` with `h = 30`. -/
def ShephardTodd1954_rank_three : Prop :=
  ∀ (W : Subgroup (GL (Fin 3) ℂ)) (h : ℕ), IsCRG W → IsDuality W h → ¬ IsRealGp W →
    (∃ (d : ℕ) (_ : NeZero d), 3 ≤ d ∧ ((ConjTo W (Mon d d 3) ∧ h = 3 * d) ∨ (ConjTo W (Mon d 1 3) ∧ h = 2 * d))) ∨
    (ConjTo W G24 ∧ h = 14) ∨ (ConjTo W G25 ∧ h = 12) ∨ (ConjTo W G26 ∧ h = 18) ∨ (ConjTo W G27 ∧ h = 30)

/-- **Remark 12.8.** Let `W` be a finite irreducible reflection group on `ℂ³` with (D) that is not real, and let `k ≥ 1`. Then there is a system of degree `k h + 1` that is not reduced. The list
`ShephardTodd1954_rank_three` is a hypothesis; it is used for `k = 1` only. `remark_12_7_table` in `S12_7_Table` replaces it by the published list of 1954. The systems for `G₂₄`, `G₂₅`, `G₂₆`, `G₂₇` are `T24`, `T25`, `T26`, `T27`. -/
theorem remark_12_7 (shephardTodd1954 : ShephardTodd1954_rank_three) {W : Subgroup (GL (Fin 3) ℂ)} (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) (hR : ¬ IsRealGp W) {k : ℕ} (hk : 1 ≤ k) :
    NotRed W (k * h + 1) := by
  by_cases hk2 : 2 ≤ k
  · exact NONREAL.fuss_notRed hW.toIsFinIrr hD hk2 (by norm_num) (Or.inr le_rfl)
  · obtain rfl : k = 1 := by omega
    rcases shephardTodd1954 W h hW hD hR with ⟨d, hd0, hd, (⟨⟨g, hg⟩, rfl⟩ | ⟨⟨g, hg⟩, rfl⟩)⟩ | ⟨⟨g, hg⟩, rfl⟩ | ⟨⟨g, hg⟩, rfl⟩ | ⟨⟨g, hg⟩, rfl⟩ | ⟨⟨g, hg⟩, rfl⟩
    · exact notRed_conj g (hg ▸ NONREAL.Gd1n_notRed d 3 1 le_rfl (Or.inl le_rfl))
    · exact notRed_conj g (hg ▸ NONREAL.Gddn_notRed d 3 1 le_rfl (Or.inl le_rfl))
    · exact notRed_conj g (hg ▸ G24_line.2)
    · exact notRed_conj g (hg ▸ G25_line.2)
    · exact notRed_conj g (hg ▸ G26_line.2)
    · exact notRed_conj g (hg ▸ G27_line.2)

/-- **Remark 12.8, `k ≥ 2`**, without the classification. -/
theorem remark_12_7_higher {W : Subgroup (GL (Fin 3) ℂ)} (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {k : ℕ} (hk : 2 ≤ k) : NotRed W (k * h + 1) :=
  NONREAL.fuss_notRed hW.toIsFinIrr hD hk (by norm_num) (Or.inr le_rfl)

end Remark

end StrongParking.Remark127
