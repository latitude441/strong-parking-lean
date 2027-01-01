/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.ComplexReflection.Groups
public import Library.ComplexReflection.WellGenerated

@[expose] public section

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Theorem 10.1, Lemmas 10.2 and 10.3, Corollaries 10.5 and 10.6 of "The Strong Parking Conjecture for reflection groups", and a part of Lemma 4.5 there (reg_of_eig).

Conventions. W is a finite irreducible group of complex n x n matrices, not trivial (IsFinIrr); IsCRG says also that its reflections generate it. IsDuality(W, h) says that there are basic invariants f_i of degrees d_i and basic equivariant fields of codegrees ds_i with d_i + ds_i = h for all i. ze = exp(2 pi i/h), k = m + 1, and om = exp(2 pi i/(kh)), so om^k = ze. IsEig(c, mu): mu is an eigenvalue of c. IsRegFor(c, rho): c has an eigenvector with the eigenvalue rho whose stabilizer in W is trivial. IsRegEl(c, rho): c has an eigenvector with the eigenvalue rho that is fixed by no reflection. For IsCRG the two are equivalent (theorem of Steinberg). Kz = Q(ze), and QW is the subfield of C that the traces of the elements of W generate. FixesQW(u) says that QW lies in Kz and that each automorphism sigma of Kz with sigma(ze) = ze^u fixes each element of QW. The parking functions of c, Park_c(k), are the pairs of a coset and a list g_0, ..., g_k in W with g_0 ... g_k = c whose reflection lengths have the sum n; the coset is a left coset of the subgroup that fixes each vector fixed by g_0. W acts on them by multiplication on the coset, and g is the cyclic generator. BijAll(c, omega): for every reduced system T of degree kh + 1 there is a bijection from the fixed points of T to Park_c(k) that commutes with W and carries the multiplication by omega to g. InjSome(c, omega): for some system T of degree kh + 1 (not necessarily reduced) there is an injective map F from Park_c(k) to the fixed points of T that commutes with W, with F(g p) = omega F(p). ParkIso(c, c'): there is a bijection from Park_c(k) to Park_c'(k) that commutes with W and with the cyclic generators.
The main theorem on parking functions is used in two forms. (P) If omega is a primitive root of unity of order kh and c is regular for omega^(-k), then BijAll(c, omega) holds (parking_prim), and reduced systems exist (good_exists). (F) In this case the number of the p in Park_c(k) with w g^v p = p is (kh + 1)^e, where e is the dimension of the eigenspace of w for omega^(-v) (parking_fixed_prim).

reg_of_eig. Let rho be a primitive h-th root of unity and w x = rho x, x not 0. By the known theorem of Springer (exists_regular) some c has a vector v with trivial stabilizer and c v = rho v. For an invariant f_j of degree d_j < h, f_j(x) = f_j(w x) = rho^(d_j) f_j(x), so f_j(x) = 0; in the same way f_j(v) = 0. Only one basic invariant has the degree h. It is not 0 at v, because 0 is the only common zero of the f_j. So for a suitable t the vectors t v and x have the same values of all invariants, and x = g(t v) for some g in W. As x is not 0, t is not 0, and the stabilizer of x is conjugate to that of v. So it is trivial.

diag_form, charpoly_diag, isEig_iff_deg. Let c v = z^(-1) v with trivial stabilizer of v, and let J(x) be the matrix of the gradients of the f_i. J(v) is invertible. From f_i(c x) = f_i(x) the chain rule gives J(c v) c = J(v), and J(c v) = diag(z^(-(d_i - 1))) J(v), because the gradient of f_i is homogeneous of degree d_i - 1. So c = J(v)^(-1) diag(z^(d_i - 1)) J(v). So the characteristic polynomial of c is the product of the X - z^(d_i - 1), and its roots are the eigenvalues of c.

prod_single. In a product with the factor x at the place j and 1 at all other places, only x remains.

free and roots_free (Lemma 10.2). Let c have the reflection length n, and for 0 <= j <= m let p_j be the parking function with the coset {1} and the list that has c at the place j + 1 and 1 at the others. From the formula of the generator, g p_j = p_(j+1) for j < m, and g p_m = c^(-1) p_0. Put x = F(p_0). Then omega^k x = F(g^k p_0) = c^(-1) x, so c x = omega^(-k) x. If w x = x, then F(w p_0) = F(p_0), so w p_0 = p_0, and the cosets {w} and {1} are equal. So w = 1, and c is regular for omega^(-k). In roots_free the element c' is regular of order h. The eigenvalue of its regular eigenvector is a primitive root of unity of order h (reg_prim), so its reflection length is n by the main theorem, and 'free' applies.

ze_prim, om_prim, om_pow_eq, mat_pow, finrank_Efix. The number exp(2 pi i/N), N > 0, has the powers exp(2 pi i j/N), which are 1 exactly if N divides j; this gives ze_prim and om_prim. om^k = exp(k 2 pi i/(kh)) = ze. The matrix of a product in W is the product of the matrices, so the matrix of w^k is the k-th power (induction on k). For finrank_Efix: omega^v w x = x if and only if w x = omega^(-v) x.

The trace (trace_eq_sum). If A^N = 1, then A is diagonalizable, its eigenvalues are N-th roots of unity, and tr A is the sum of mu dim ker(A - mu) over these roots.

trace_fixed (the core of Lemma 10.3). Let c be regular for ze^(-1), and let tau be an automorphism of the field C such that tau(ze)^(-1) is an eigenvalue of c. Then tau fixes each trace. Take k = |W| and N = kh. Then w^N = 1 for all w. om and tau(om) are primitive roots of unity of order N; c is regular for om^(-k) = ze^(-1), and by reg_of_eig also for tau(om)^(-k) = tau(ze)^(-1). By (F) the number of the p with w g^v p = p is (N + 1)^e with e = dim ker(w - om^(-v)), and also with e = dim ker(w - tau(om)^(-v)). So dim ker(w - mu) = dim ker(w - tau(mu)) for all mu with mu^N = 1. As tau permutes these mu, tau(tr w) = sum_mu dim ker(w - mu) tau(mu) = sum_mu dim ker(w - tau(mu)) tau(mu) = tr w.

mem_of_fixed. Q(omega) is a Galois extension of Q, and each automorphism of it extends to an automorphism of C (ext_aut). So the statement is the main theorem of Galois theory for Q(omega) over F.

trace_mem, QW_le. The first is the definition of QW. For the second, take k = |W| again. tr w lies in Q(om) by trace_eq_sum. An automorphism of C that fixes Q(ze) has tau(ze)^(-1) = ze^(-1), which is an eigenvalue of c. So by trace_fixed it fixes tr w. By mem_of_fixed tr w is in Q(ze).

eig_of_reg. A vector with a trivial stabilizer is not 0, because W is not trivial.

fix_iff. The coefficients of the characteristic polynomial of c are in QW: by Newton's identities they are polynomials with rational coefficients in the power sums of the eigenvalues, that is, in the traces of the powers of c (coeff_mem, charpoly_mem). If tau fixes QW, it fixes this polynomial, so it permutes its roots, and tau(ze^(-1)) is an eigenvalue of c. The converse is trace_fixed.

reg_pow, reg_zpow, reg_conj, reg_prim. If c v = rho v, then c^u v = rho^u v with the same v. If c' = a c a^(-1), take the vector a v. If rho^l = 1, c^l fixes v, so c^l = 1; so rho has the order of c.

roots_field (Lemma 10.3), eig_iff_field. Let u be prime to h. There is exactly one automorphism sigma_u of Q(ze) with sigma_u(ze) = ze^u (sigma_exists), and it extends to an automorphism tau of C. By fix_iff, tau fixes QW if and only if ze^(-u) is an eigenvalue of c.

roots_main (Theorem 10.1). Put omega = om^u; then omega^(-k) = ze^(-u) is a primitive h-th root of unity. The Lean list has the conditions in the order (1) BijAll, (2) InjSome, (3) omega^(-k) is an eigenvalue of c, (4) c^u is conjugate to c, (5) FixesQW, (6) u = ds_i + 1 modulo h for some i; these are the printed conditions (1), (5), (6), (2), (4), (3). (1) to (2): a reduced system exists; take the inverse of the bijection. (2) to (3): 'free'. (3) to (1): reg_of_eig and (P). (3) and (4): c^u is regular for ze^(-u). If ze^(-u) is an eigenvalue of c, c is regular for it by reg_of_eig, and two elements that are regular for the same primitive h-th root of unity are conjugate (regular_conj). The converse is clear. (3) and (5): eig_iff_field. (3) and (6): the eigenvalues of c are the ze^(d_i - 1), and -u = d_i - 1 modulo h if and only if u = ds_i + 1 modulo h, because d_i + ds_i = h.

real_exponents (the last sentence of Theorem 10.1). If W is real in some basis, all traces are real. So the complex conjugation fixes QW and the characteristic polynomial of c. So ze^(-u) is an eigenvalue of c if and only if ze^u is one, that is, u = d_i - 1 modulo h for some i.

reg_exists. This is the theorem of Springer (exists_regular) for the root ze^(-1).

galois_one, galois_two, galois_three, galois_four (Corollary 10.6). The automorphisms of Q(ze) are the sigma_u, u a unit modulo h. By the equivalence of (5) and (6), sigma_u fixes QW if and only if u is in U = {u : u = ds_i + 1 for some i}. So U is a subgroup and corresponds to the Galois group of Q(ze) over QW. This is (1). For (2), let F be the field of the coefficients of the characteristic polynomial of c. F lies in QW. An automorphism of C that fixes F permutes the eigenvalues of c, so it fixes all traces by trace_fixed. So QW lies in F by mem_of_fixed. For (3), [Q(ze) : Q] = phi(h) gives [QW : Q] |U| = phi(h). Each regular element of order h is conjugate to some c^u with u a unit modulo h, and c^u and c^v are conjugate if and only if v/u is in U, by (4) and (6) of the theorem. So the number of the classes is the index of U, which is [QW : Q]. By iso_iff the isomorphism classes of the sets of parking functions are the conjugacy classes. For (4), a primitive root of unity om^u of order kh satisfies (1) of the theorem if and only if the residue of u modulo h is in U. The map from the units modulo kh to the units modulo h is surjective, so the number of these u is phi(kh)/[QW : Q].

exists_root. An automorphism of C carries ze to xi^(-1). Take the image of om.

iso_iff (Corollary 10.5, second part). Let a and b be regular of order h. If they are conjugate, they are regular for the same root xi. Take omega with omega^(-k) = xi and a reduced system T. By (P) both sets of parking functions are in bijection with the fixed points of T, with the same action of W and of omega. Conversely, let Psi be an isomorphism from Park_a(k) to Park_b(k), let b be regular for omega^(-k) and T a reduced system. The composition of Psi with the inverse of the bijection for b is an injective map as in 'free'. So a is regular for omega^(-k), and a and b are conjugate by regular_conj.

all_roots (Corollary 10.5, first part). c^u is regular for ze^(-u) = (om^u)^(-k). Use (P).

=== STATEMENTS
* reg_of_eig : Let W be a finite irreducible group of complex n x n matrices, not trivial, with IsDuality(W, h). Let rho be a primitive h-th root of unity that is an eigenvalue of w in W. Then w has an eigenvector with the eigenvalue rho whose stabilizer in W is trivial. (The statement that the eigenspace is a line is not a part of it.)
  AI reader verdict: FAITHFUL
* diag_form : Let W be a finite group of complex n x n matrices with basic invariants of degrees d_i and basic equivariant fields. Let z be a complex number, not 0, and let c in W have an eigenvector with the eigenvalue z^(-1) and a trivial stabilizer. Then there is an invertible matrix J with c = J^(-1) diag(z^(d_i - 1)) J (d_i - 1 is a subtraction of natural numbers).
  AI reader verdict: FAITHFUL
* charpoly_diag : Let c be in W and c = J^(-1) diag(mu_1, ..., mu_n) J with an invertible matrix J. Then the characteristic polynomial of c is the product of the X - mu_i.
  AI reader verdict: FAITHFUL
* prod_single : Let x be an element of a group, and j < N natural numbers. The product of the list of N elements that has x at the place j (counted from 0) and 1 at all other places is x.
  AI reader verdict: FAITHFUL
* free : Let W be a group of complex n x n matrices, c in W with the reflection length n, m >= 0, k = m + 1, and omega a complex number, not 0. Let F be a map from the pairs of a subset of W and a list of k + 1 elements of W to C^n that is injective on Park_c(k), with F(w p) = w F(p) and F(g p) = omega F(p) for all w in W and p in Park_c(k). Then c has an eigenvector with the eigenvalue omega^(-k) whose stabilizer in W is trivial. Neither the finiteness of W nor that F has values in the fixed points of a system is assumed.
  AI reader verdict: FAITHFUL
* ze_prim : For h > 0, exp(2 pi i/h) is a primitive root of unity of order h.
  AI reader verdict: FAITHFUL
* om_prim : For h > 0 and m >= 0, exp(2 pi i/((m + 1)h)) is a primitive root of unity of order (m + 1)h.
  AI reader verdict: FAITHFUL
* om_pow_eq : For h > 0 and m >= 0, the (m + 1)-th power of exp(2 pi i/((m + 1)h)) is exp(2 pi i/h).
  AI reader verdict: FAITHFUL
* mat_pow : For w in W and a natural number k, the matrix of w^k is the k-th power of the matrix of w.
  AI reader verdict: FAITHFUL
* finrank_Efix : Let w be in W, v a natural number and omega a complex number, not 0. The dimension of the space of the x in C^n with omega^v w x = x is the dimension of the eigenspace of w for the eigenvalue omega^(-v).
  AI reader verdict: FAITHFUL
* mem_of_fixed : Let omega be a primitive root of unity of order N > 0, F a subfield of C with F contained in Q(omega), and x in Q(omega). Suppose that each automorphism tau of the field C that fixes each element of F also fixes x. Then x is in F.
  AI reader verdict: FAITHFUL
* trace_mem : For w in W, the trace of w is in QW, the subfield of C that the traces of the elements of W generate.
  AI reader verdict: FAITHFUL
* QW_le : Let W be a finite irreducible group of complex matrices, not trivial, with IsDuality(W, h), and let c in W have an eigenvector with the eigenvalue exp(-2 pi i/h) and a trivial stabilizer. Then QW is contained in Q(exp(2 pi i/h)).
  AI reader verdict: FAITHFUL
* eig_of_reg : Let W be a finite irreducible group of complex matrices, not trivial, and let c in W have an eigenvector with the eigenvalue rho whose stabilizer in W is trivial. Then rho is an eigenvalue of c (with an eigenvector that is not 0).
  AI reader verdict: FAITHFUL
* fix_iff : Let W, h and c be as in QW_le, ze = exp(2 pi i/h), and let tau be an automorphism of the field C. Then tau fixes each element of QW if and only if tau(ze)^(-1) is an eigenvalue of c.
  AI reader verdict: FAITHFUL
* reg_pow : Let c in W have an eigenvector with the eigenvalue rho and a trivial stabilizer, and let k be a natural number. Then c^k has such an eigenvector with the eigenvalue rho^k.
  AI reader verdict: FAITHFUL
* reg_zpow : Let c in W have an eigenvector with the eigenvalue rho and a trivial stabilizer, let rho be not 0 and u an integer. Then c^u has such an eigenvector with the eigenvalue rho^u.
  AI reader verdict: FAITHFUL
* reg_conj : Let c in W have an eigenvector with the eigenvalue rho and a trivial stabilizer, and let c' be conjugate to c in W. Then c' has such an eigenvector with the eigenvalue rho.
  AI reader verdict: FAITHFUL
* isEig_iff_deg : Let W be a finite irreducible group of complex matrices, not trivial, with basic invariants of degrees d_i and basic equivariant fields, let h > 0, and let c in W have an eigenvector with the eigenvalue exp(-2 pi i/h) and a trivial stabilizer. Then a complex number mu is an eigenvalue of c if and only if mu = exp(2 pi i/h)^(d_i - 1) for some i.
  AI reader verdict: FAITHFUL
* roots_free : Let W be a finite irreducible complex reflection group (IsCRG) with IsDuality(W, h). Let c' in W be of order h with an eigenvector that no reflection fixes. Let m >= 0, k = m + 1, let omega be a primitive root of unity of order kh, let T be a system of degree kh + 1 (homogeneous, commutes with W, 0 is its only zero), and let F be a map that carries Park_c'(k) injectively into the fixed points of T, with F(w p) = w F(p) and F(g p) = omega F(p) for all w in W and p in Park_c'(k). Then c' has an eigenvector with the eigenvalue omega^(-k) that no reflection fixes.
  AI reader verdict: FAITHFUL
* roots_field : Let W be IsCRG with IsDuality(W, h), ze = exp(2 pi i/h), and let c in W have an eigenvector with the eigenvalue ze^(-1) that no reflection fixes. Let s be an integer that is prime to h such that ze^(-s) is an eigenvalue of c. Then QW is contained in Q(ze), and each automorphism sigma of Q(ze) with sigma(ze) = ze^s fixes each element of QW.
  AI reader verdict: FAITHFUL
* roots_main : Let W be IsCRG with IsDuality(W, h) and with codegrees ds_i, ze = exp(2 pi i/h), and let c in W have an eigenvector with the eigenvalue ze^(-1) that no reflection fixes. Let m >= 0, k = m + 1, let u be an integer that is prime to kh, and omega = exp(2 pi i/(kh))^u. The following are equivalent. (1) For every reduced system T of degree kh + 1 there is a bijection from the fixed points of T to Park_c(k) that commutes with W and carries the multiplication by omega to g. (2) For some system T of degree kh + 1 there is a map from Park_c(k) to the fixed points of T that is injective, commutes with W and carries g to the multiplication by omega. (3) omega^(-k) is an eigenvalue of c. (4) c^u and c are conjugate in W. (5) QW is contained in Q(ze), and each automorphism sigma of Q(ze) with sigma(ze) = ze^u fixes each element of QW. (6) For some i, u is congruent to ds_i + 1 modulo h.
  AI reader verdict: FAITHFUL
* reg_exists : Let W be a finite irreducible group of complex matrices, not trivial, with IsDuality(W, h). Then some c in W has an eigenvector with the eigenvalue exp(-2 pi i/h) whose stabilizer in W is trivial.
  AI reader verdict: FAITHFUL
* galois_one : Let W be IsCRG with IsDuality(W, h) and with codegrees ds_i, ze = exp(2 pi i/h). There is a subgroup H of the units modulo h such that a unit u is in H if and only if u = ds_i + 1 modulo h for some i; QW is contained in Q(ze); and there is an isomorphism e of H onto the group of the automorphisms of Q(ze) that fix each element of QW, with e(u)(ze) = ze^u for all u in H.
  AI reader verdict: FAITHFUL
* galois_two : Let W be IsCRG with IsDuality(W, h), and let c in W have an eigenvector with the eigenvalue exp(-2 pi i/h) that no reflection fixes. The subfield of C that the coefficients of the characteristic polynomial of c generate is QW.
  AI reader verdict: FAITHFUL
* reg_prim : Let W be a finite irreducible group of complex matrices, not trivial, and let a in W have an eigenvector with the eigenvalue xi whose stabilizer in W is trivial. Then xi is a primitive root of unity whose order is the order of a.
  AI reader verdict: FAITHFUL
* exists_root : Let h > 0, m >= 0, and let xi be a primitive root of unity of order h. Then there is a primitive root of unity omega of order (m + 1)h with omega^(-(m + 1)) = xi.
  AI reader verdict: FAITHFUL
* iso_iff : Let W be a finite irreducible group of complex matrices, not trivial, with IsDuality(W, h), m >= 0 and k = m + 1. Let a, b in W be of order h, each with an eigenvector (for some eigenvalue) whose stabilizer in W is trivial. Then a and b are conjugate in W if and only if there is a bijection from Park_a(k) to Park_b(k) that commutes with W and with the cyclic generators.
  AI reader verdict: FAITHFUL
* galois_three : Let W be IsCRG with IsDuality(W, h) and with codegrees ds_i. Then (a) [QW : Q] times the number of the units u modulo h with u = ds_i + 1 for some i is phi(h) (Euler's function); (b) the number of the conjugacy classes of W that contain a regular element of order h (an element of order h with an eigenvector that no reflection fixes) is [QW : Q]; (c) for each m >= 0 and k = m + 1, the relation 'there is a bijection from Park_a(k) to Park_b(k) that commutes with W and with the cyclic generators' on the regular elements a, b of order h is an equivalence relation with [QW : Q] classes.
  AI reader verdict: FAITHFUL
* all_roots : Let W be IsCRG with IsDuality(W, h), let c in W have an eigenvector with the eigenvalue exp(-2 pi i/h) that no reflection fixes, m >= 0, k = m + 1, and u an integer that is prime to kh. Then for every reduced system T of degree kh + 1 there is a bijection from the fixed points of T to the parking functions of c^u with the parameter k that commutes with W and carries the multiplication by exp(2 pi i/(kh))^u to the cyclic generator.
  AI reader verdict: FAITHFUL
* real_exponents : Let W be IsCRG with IsDuality(W, h), with degrees d_i and codegrees ds_i, and suppose that in some basis of C^n all matrices of W are real. Let u be an integer. Then u is congruent to ds_i + 1 modulo h for some i if and only if u is congruent to d_i - 1 modulo h for some i. The integer u need not be prime to h.
  AI reader verdict: FAITHFUL
* galois_four : Let W be IsCRG with IsDuality(W, h), let c in W have an eigenvector with the eigenvalue exp(-2 pi i/h) that no reflection fixes, m >= 0 and k = m + 1. The number of the primitive roots of unity omega of order kh that satisfy condition (1) of roots_main (for every reduced system of degree kh + 1 a bijection as described, for c and omega), multiplied by [QW : Q], is phi(kh).
  AI reader verdict: FAITHFUL
-/

/-! # Regular elements, primitive roots of unity and Galois twists

-/

open MvPolynomial Module Matrix

namespace ComplexParking

namespace Galois

open WellGen (IsRegEl)

variable {n : ℕ}

/-- `ζ = exp(2 pi i / h)` -/
noncomputable def ze (h : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / h)

/-- the field `ℚ(ζ)`, a subfield of `ℂ` -/
noncomputable def Kz (h : ℕ) : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {ze h}

/-- `ζ` as an element of `ℚ(ζ)` -/
noncomputable def zK (h : ℕ) : Kz h := ⟨ze h, IntermediateField.mem_adjoin_simple_self ℚ _⟩

/-- the field `ℚ_W`: the subfield of `ℂ` that the traces of the elements of `W` generate -/
noncomputable def QW (W : Subgroup (GL (Fin n) ℂ)) : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range fun w : W => (mat w).trace)

/-- a system: a homogeneous `W`-map of degree `D` with the only zero 0. Its fixed points need not be simple -/
structure IsSystem (W : Subgroup (GL (Fin n) ℂ)) (D : ℕ) (θ : Fin n → MvPolynomial (Fin n) ℂ) : Prop where
  hom : ∀ i, (θ i).IsHomogeneous D
  zero : ∀ x, (∀ i, eval x (θ i) = 0) → x = 0
  equiv : IsEquiv W θ

/-- condition (5): `ℚ_W` lies in `ℚ(ζ)`, and the automorphism `σ_u : ζ ↦ ζ^u` of `ℚ(ζ)` fixes each element of `ℚ_W`. (`sigma_exists`: for `u` prime to `h` there is one and only one such `σ_u`) -/
def FixesQW (W : Subgroup (GL (Fin n) ℂ)) (h : ℕ) (u : ℤ) : Prop :=
  QW W ≤ Kz h ∧ ∀ σ : Kz h ≃ₐ[ℚ] Kz h, σ (zK h) = zK h ^ u → ∀ x : Kz h, (x : ℂ) ∈ QW W → σ x = x

variable {W : Subgroup (GL (Fin n) ℂ)}

/-- condition (1), `k = m + 1`: for every reduced system there is a `W`-equivariant bijection of its fixed points with the parking functions that carries the multiplication by `ω` to the cyclic generator -/
def BijAll (h m : ℕ) (c : W) (ω : ℂ) : Prop :=
  ∀ θ, IsGoodMap W ((m + 1) * h + 1) θ → ∃ Φ : (Fin n → ℂ) → Set W × (Fin (m + 2) → W), Set.BijOn Φ (VT θ) (LPark c (m + 1)) ∧
    (∀ w : W, ∀ x ∈ VT θ, mat w *ᵥ x ∈ VT θ ∧ Φ (mat w *ᵥ x) = Ract w (Φ x)) ∧ ∀ x ∈ VT θ, ω • x ∈ VT θ ∧ Φ (ω • x) = Rgen c (Φ x)

/-- condition (2), `k = m + 1`: for some system there is an injective `W`-equivariant map of the parking functions to its fixed points that carries the cyclic generator to the multiplication by `ω` -/
def InjSome (h m : ℕ) (c : W) (ω : ℂ) : Prop :=
  ∃ θ, IsSystem W ((m + 1) * h + 1) θ ∧ ∃ F : Set W × (Fin (m + 2) → W) → (Fin n → ℂ), Set.MapsTo F (LPark c (m + 1)) (VT θ) ∧ Set.InjOn F (LPark c (m + 1)) ∧
    (∀ w : W, ∀ p ∈ LPark c (m + 1), F (Ract w p) = mat w *ᵥ F p) ∧ ∀ p ∈ LPark c (m + 1), F (Rgen c p) = ω • F p

/-- `μ` is an eigenvalue of `c` on `V` -/
def IsEig (c : W) (μ : ℂ) : Prop := ∃ x : Fin n → ℂ, x ≠ 0 ∧ mat c *ᵥ x = μ • x

/-- the `W × C_(kh)`-sets of the parking functions of `c` and of `c'` are isomorphic, `k = m + 1` -/
def ParkIso (m : ℕ) (c c' : W) : Prop :=
  ∃ Φ : Set W × (Fin (m + 2) → W) → Set W × (Fin (m + 2) → W), Set.BijOn Φ (LPark c (m + 1)) (LPark c' (m + 1)) ∧
    (∀ w : W, ∀ p ∈ LPark c (m + 1), Φ (Ract w p) = Ract w (Φ p)) ∧ ∀ p ∈ LPark c (m + 1), Φ (Rgen c p) = Rgen c' (Φ p)

/-- the regular elements of order `h` -/
abbrev RegOf (W : Subgroup (GL (Fin n) ℂ)) (h : ℕ) : Type := {c : W // (∃ ξ : ℂ, IsRegEl c ξ) ∧ orderOf c = h}

/-! ## Springer's theorems for the primitive `h`-th roots of unity -/
/-- **(S1)**, in part: if a primitive `h`-th root of unity `ρ` is an eigenvalue of `w`, then `w` has a regular eigenvector for `ρ` -/
theorem reg_of_eig (hW : IsFinIrr W) {h : ℕ} (hD : IsDuality W h) {ρ : ℂ} (hρ : IsPrimitiveRoot ρ h) {w : W} (hw : IsEig w ρ) : IsRegFor W w ρ := by
  have := hW.finite
  have := Fintype.ofFinite W
  obtain ⟨x, hx, hwx⟩ := hw
  have hh := duality_pos hW hD
  obtain ⟨c0, hc0⟩ := exists_regular hW hD (Complex.isPrimitiveRoot_exp h hh.ne')
  obtain ⟨D, hDh, -, hR⟩ := exists_datum hW hD hc0
  obtain ⟨c, v, hv, hcv⟩ := exists_regular hW hD hρ
  have hact : ∀ w x, D.act w x = mat w *ᵥ x := fun w x => by rw [NCL.CRG.Rp.act_apply, hR]
  have hz : ∀ (u : W) (x : Fin n → ℂ), mat u *ᵥ x = ρ • x → ∀ j, j ≠ D.last → D.P x j = 0 := by
    intro u x hx j hj
    have h1 := congrFun (D.P_act u x) j
    rw [hact, hx, D.P_smul] at h1
    have h1 : ρ ^ D.d j * D.P x j = D.P x j := h1
    have h2 : ρ ^ D.d j ≠ 1 := fun h3 => by
      have h4 := Nat.le_of_dvd (by have := D.d_ge j; omega) ((hρ.pow_eq_one_iff_dvd _).mp h3)
      have := D.d_lt j hj; omega
    have h3 : (ρ ^ D.d j - 1) * D.P x j = 0 := by rw [sub_mul, h1, one_mul, sub_self]
    exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr h2)
  obtain ⟨w0, hw0⟩ := hW.nontriv
  have hv0 : v ≠ 0 := fun h0 => hw0 (hv w0 (by rw [h0, mulVec_zero]))
  have hPl : D.P v D.last ≠ 0 := fun h0 => hv0 (D.P_eq_zero (funext fun j => by
    by_cases hj : j = D.last
    · rw [hj, h0]; rfl
    · exact hz c v hcv j hj))
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (D.P x D.last / D.P v D.last) hh
  obtain ⟨g, hg⟩ := D.orbit (x := t • v) (x' := x) (by
    funext j; rw [D.P_smul]
    change t ^ D.d j * D.P v j = _
    by_cases hj : j = D.last
    · rw [hj, D.d_last, hDh, ht, div_mul_cancel₀ _ hPl]
    · rw [hz c v hcv j hj, hz w x hwx j hj, mul_zero])
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_smul, map_zero] at hg; exact hx hg.symm
  refine ⟨x, fun u hu => ?_, hwx⟩
  have h1 : g⁻¹ * u * g = 1 := by
    refine hv _ ?_
    rw [← hact]
    have h2 : D.act (g⁻¹ * u * g) (t • v) = t • v := by
      rw [NCL.CRG.Rp.act_mul, NCL.CRG.Rp.act_mul, hg, hact u, hu, ← hg, NCL.CRG.Rp.act_inv_act]
    rw [map_smul] at h2
    exact smul_right_injective _ ht0 h2
  calc u = g * (g⁻¹ * u * g) * g⁻¹ := by group
    _ = 1 := by rw [h1]; group

/-- the eigenvalues of a regular element: in the basis of the gradients of the basic invariants, `c` is the diagonal matrix of the numbers `ζ^(d_i - 1)` -/
theorem diag_form (hfin : Finite W) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ}
    (hf : BasicInv W f d) (hθ : BasicFields W f θ ds) {c : W} {ζ : ℂ} (hζ : ζ ≠ 0) (hc : IsRegFor W c ζ⁻¹) :
    ∃ J : (Matrix (Fin n) (Fin n) ℂ)ˣ, mat c = (J⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).val * diagonal (fun i => ζ ^ (d i - 1)) * J.val := by
  have := Fintype.ofFinite W
  obtain ⟨v, hv, hcv⟩ := hc
  have hJ := (Jac_ne hfin hf hθ hv).1
  let D0 : NCL.CRG.Rp (Fin n) W := { ρ := (Units.coeHom (Matrix (Fin n) (Fin n) ℂ)).comp W.subtype, c := 1 }
  have h1 : Jac f (mat c *ᵥ v) * mat c = Jac f v := by
    ext i s
    have h3 := congrFun (D0.grad_inv (f i) c (fun x => hf.inv i c x) v) s
    change (Jac f (mat c *ᵥ v) * mat c) i s = NCL.Dat.grad (f i) v s
    rw [← h3]
    simp only [Matrix.mul_apply, mulVec, dotProduct, transpose_apply]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  rw [hcv, Jac_smul hf.hom] at h1
  obtain ⟨J, hJe⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hJ)
  refine ⟨J, ?_⟩
  rw [← hJe] at h1
  have h5 : diagonal (fun i => ζ ^ (d i - 1)) * diagonal (fun i => ζ⁻¹ ^ (d i - 1)) = (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
    rw [← mul_pow, mul_inv_cancel₀ hζ, one_pow]
  calc mat c = (J⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).val * (J.val * mat c) := by rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = (J⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).val * (diagonal (fun i => ζ ^ (d i - 1)) * (diagonal (fun i => ζ⁻¹ ^ (d i - 1)) * J.val * mat c)) := by
        congr 1; rw [← mul_assoc, ← mul_assoc, h5, one_mul]
    _ = _ := by rw [h1, mul_assoc]

theorem isEig_iff_root (c : W) (μ : ℂ) : IsEig c μ ↔ (mat c).charpoly.IsRoot μ := by
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  rw [sub_mulVec, sub_eq_zero, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, smul_mulVec, one_mulVec]
  exact eq_comm

theorem charpoly_diag {c : W} {J : (Matrix (Fin n) (Fin n) ℂ)ˣ} {μ : Fin n → ℂ} (h : mat c = (J⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).val * diagonal μ * J.val) :
    (mat c).charpoly = ∏ i, (Polynomial.X - Polynomial.C (μ i)) := by
  rw [h, Matrix.coe_units_inv, Matrix.charpoly_units_conj', Matrix.charpoly_diagonal]

theorem trace_pow_diag {c : W} {J : (Matrix (Fin n) (Fin n) ℂ)ˣ} {μ : Fin n → ℂ} (h : mat c = (J⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).val * diagonal μ * J.val) (k : ℕ) :
    (mat c ^ k).trace = ∑ i, μ i ^ k := by
  rw [h, Units.conj_pow', diagonal_pow, Matrix.trace_units_conj', trace_diagonal]
  rfl

/-- Newton: a field that contains the power sums contains the coefficients of the polynomial with these roots -/
theorem coeff_mem (F : IntermediateField ℚ ℂ) (μ : Fin n → ℂ) (h : ∀ k : ℕ, 0 < k → ∑ i, μ i ^ k ∈ F) (j : ℕ) : (∏ i, (Polynomial.X - Polynomial.C (μ i))).coeff j ∈ F := by
  have h1 : ∀ k : ℕ, aeval μ (esymm (Fin n) ℚ k) ∈ F := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [esymm_zero, map_one]; exact one_mem F
      · have h2 := congrArg (aeval μ) (mul_esymm_eq_sum (Fin n) ℚ k)
        rw [map_mul, map_natCast] at h2
        have h3 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
        have h4 : aeval μ (esymm (Fin n) ℚ k) = (k : ℂ)⁻¹ * ((k : ℂ) * aeval μ (esymm (Fin n) ℚ k)) := by rw [← mul_assoc, inv_mul_cancel₀ h3, one_mul]
        rw [h4, h2]
        refine mul_mem (inv_mem (natCast_mem F k)) ?_
        rw [map_mul, map_pow, map_neg, map_one, map_sum]
        refine mul_mem (pow_mem (neg_mem (one_mem F)) _) (sum_mem fun a ha => ?_)
        obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
        rw [map_mul, map_mul, map_pow, map_neg, map_one]
        refine mul_mem (mul_mem (pow_mem (neg_mem (one_mem F)) _) (ih _ ha2)) ?_
        have h5 : aeval μ (psum (Fin n) ℚ a.2) = ∑ i, μ i ^ a.2 := by simp [psum]
        rw [h5]
        exact h _ (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp ha1; omega)
  have h2 : ∏ i, (Polynomial.X - Polynomial.C (μ i)) = ((Finset.univ.val.map μ).map fun t => Polynomial.X - Polynomial.C t).prod := by
    rw [Multiset.map_map]; rfl
  rw [h2, Multiset.prod_X_sub_X_eq_sum_esymm, Polynomial.finsetSum_coeff]
  refine sum_mem fun k _ => ?_
  have h3 : ((-1 : Polynomial ℂ) ^ k * (Polynomial.C ((Finset.univ.val.map μ).esymm k) * Polynomial.X ^ ((Finset.univ.val.map μ).card - k))) =
      Polynomial.C ((-1) ^ k * (Finset.univ.val.map μ).esymm k) * Polynomial.X ^ ((Finset.univ.val.map μ).card - k) := by
    rw [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_neg, Polynomial.C_1, mul_assoc]
  rw [h3, Polynomial.coeff_C_mul_X_pow]
  split_ifs
  · rw [← aeval_esymm_eq_multiset_esymm (Fin n) ℚ]
    exact mul_mem (pow_mem (neg_mem (one_mem F)) _) (h1 k)
  · exact zero_mem F

/-! ## Lemma roots:free -/
theorem rlen_one : rlen (1 : W) = 0 := le_antisymm (by simpa using rlen_le (w := (1 : W)) (l := []) (by simp) rfl) bot_le

theorem prod_single {G : Type} [Group G] (x : G) : ∀ (N j : ℕ), j < N → (List.ofFn fun i : Fin N => if (i : ℕ) = j then x else 1).prod = x := by
  intro N
  induction N with
  | zero => intro j hj; omega
  | succ N ih =>
    intro j hj
    rw [List.ofFn_succ, List.prod_cons]
    rcases j with _ | j
    · have : (List.ofFn fun i : Fin N => if ((i.succ : Fin (N + 1)) : ℕ) = 0 then x else 1).prod = 1 := by
        refine List.prod_eq_one fun y hy => ?_
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
        simp
      rw [this]; simp
    · have h1 := ih j (by omega)
      have h2 : (fun i : Fin N => if ((i.succ : Fin (N + 1)) : ℕ) = j + 1 then x else 1) = fun i : Fin N => if (i : ℕ) = j then x else 1 := by
        funext i; simp
      rw [h2, h1]; simp

theorem prod_none {G : Type} [Group G] (x : G) (N j : ℕ) (hj : N ≤ j) : (List.ofFn fun i : Fin N => if (i : ℕ) = j then x else 1).prod = 1 := by
  refine List.prod_eq_one fun y hy => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
  have := i.2
  simp only [ite_eq_right_iff]; intro h; omega

/-- the tuple with `c` in the place `j + 1` and `1` in the other places -/
def slot (c : W) (m j : ℕ) : Fin (m + 2) → W := fun i => if (i : ℕ) = j + 1 then c else 1

theorem slot_mem {c : W} (hc : rlen c = n) (m : ℕ) {j : ℕ} (hj : j ≤ m) (u : W) : ((cosetFix u 1, slot c m j) : Set W × (Fin (m + 2) → W)) ∈ LPark c (m + 1) := by
  refine ⟨⟨u, ?_⟩, prod_single c (m + 2) (j + 1) (by omega), ?_⟩
  · change cosetFix u 1 = cosetFix u (slot c m j 0)
    simp [slot]
  · change ∑ i, rlen (slot c m j i) = n
    rw [Finset.sum_eq_single (⟨j + 1, by omega⟩ : Fin (m + 2))]
    · simp [slot, hc]
    · intro i _ hi
      have : (i : ℕ) ≠ j + 1 := fun h => hi (Fin.ext h)
      simp [slot, this, rlen_one]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem cosetFix_one (u : W) : cosetFix u (1 : W) = {u} := by
  ext g
  constructor
  · rintro ⟨t, ht, rfl⟩
    have : t = 1 := mat_ext fun x => ht x (one_mulVec x)
    rw [this, mul_one]; rfl
  · rintro rfl
    exact ⟨1, fun y _ => one_mulVec y, (mul_one _).symm⟩

theorem Rgen_slot (c : W) {m j : ℕ} (hj : j < m) : Rgen c ((cosetFix 1 1, slot c m j) : Set W × (Fin (m + 2) → W)) = (cosetFix 1 1, slot c m (j + 1)) := by
  have hl : slot c m j (Fin.last _) = 1 := by simp [slot]; omega
  have hp : (List.ofFn (Fin.init (slot c m j) : Fin (m + 1) → W)).prod = c := prod_single c (m + 1) (j + 1) (by omega)
  refine Prod.ext ?_ ?_
  · change {g | ∃ t ∈ cosetFix 1 1, g = t * ((List.ofFn (Fin.init (slot c m j) : Fin (m + 1) → W)).prod * c⁻¹)} = _
    rw [hp]; ext g; simp
  · change (Fin.cons (c * slot c m j (Fin.last _) * c⁻¹ * slot c m j 0 * (c * slot c m j (Fin.last _) * c⁻¹)⁻¹)
      (Fin.cons (c * slot c m j (Fin.last _) * c⁻¹) (fun i : Fin m => slot c m j i.succ.castSucc)) : Fin (m + 2) → W) = _
    rw [hl]
    funext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
    · simp [slot]
    · simp [slot]
    · simp [slot]

theorem Rgen_last (c : W) (m : ℕ) : Rgen c ((cosetFix 1 1, slot c m m) : Set W × (Fin (m + 2) → W)) = Ract c⁻¹ (cosetFix 1 1, slot c m 0) := by
  have hl : slot c m m (Fin.last _) = c := by simp [slot]
  have hp : (List.ofFn (Fin.init (slot c m m) : Fin (m + 1) → W)).prod = 1 := prod_none c (m + 1) (m + 1) le_rfl
  refine Prod.ext ?_ ?_
  · change {g | ∃ t ∈ cosetFix 1 1, g = t * ((List.ofFn (Fin.init (slot c m m) : Fin (m + 1) → W)).prod * c⁻¹)} = {g | ∃ t ∈ cosetFix 1 1, g = c⁻¹ * t}
    rw [hp, cosetFix_one]; ext g; simp
  · change (Fin.cons (c * slot c m m (Fin.last _) * c⁻¹ * slot c m m 0 * (c * slot c m m (Fin.last _) * c⁻¹)⁻¹)
      (Fin.cons (c * slot c m m (Fin.last _) * c⁻¹) (fun i : Fin m => slot c m m i.succ.castSucc)) : Fin (m + 2) → W) = slot c m 0
    rw [hl]
    funext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
    · simp [slot]
    · simp [slot]
    · have := i.2
      simp [slot]; omega

/-- **Lemma roots:free**: an injective map of the parking functions to `V` that carries `W` to `W` and the cyclic generator to `ω` shows that `c` is regular for `ω^(-k)`, `k = m + 1`.
Of `c` only the reflection length `n` is used; of the target only the vector space `V` -/
theorem free {c : W} (hlen : rlen c = n) (m : ℕ) {ω : ℂ} (hω : ω ≠ 0) {F : Set W × (Fin (m + 2) → W) → (Fin n → ℂ)}
    (hF : Set.InjOn F (LPark c (m + 1))) (hFW : ∀ w : W, ∀ p ∈ LPark c (m + 1), F (Ract w p) = mat w *ᵥ F p) (hFg : ∀ p ∈ LPark c (m + 1), F (Rgen c p) = ω • F p) :
    IsRegFor W c (ω ^ (m + 1))⁻¹ := by
  have h0 := slot_mem hlen m (Nat.zero_le m) 1
  have h1 : ∀ j ≤ m, F (cosetFix 1 1, slot c m j) = ω ^ j • F (cosetFix 1 1, slot c m 0) := by
    intro j
    induction j with
    | zero => intro _; rw [pow_zero, one_smul]
    | succ j ih =>
      intro hj
      rw [← Rgen_slot c (by omega : j < m), hFg _ (slot_mem hlen m (by omega) 1), ih (by omega), smul_smul, pow_succ, mul_comm]
  have h2 := hFg _ (slot_mem hlen m le_rfl 1)
  rw [Rgen_last, hFW _ _ h0, h1 m le_rfl, smul_smul, ← pow_succ'] at h2
  refine ⟨F (cosetFix 1 1, slot c m 0), fun w hw => ?_, ?_⟩
  · rw [← hFW _ _ h0] at hw
    have h3 : Ract w ((cosetFix 1 1, slot c m 0) : Set W × (Fin (m + 2) → W)) = (cosetFix w 1, slot c m 0) := by
      refine Prod.ext ?_ rfl
      change {g | ∃ t ∈ cosetFix 1 1, g = w * t} = cosetFix w 1
      rw [cosetFix_one, cosetFix_one]; ext g; simp
    rw [h3] at hw
    have h4 := congrArg Prod.fst (hF (slot_mem hlen m (Nat.zero_le m) w) h0 hw)
    change cosetFix w 1 = cosetFix 1 1 at h4
    rw [cosetFix_one, cosetFix_one] at h4
    exact Set.singleton_injective h4
  · have h3 := congrArg (mat c *ᵥ ·) h2
    simp only [mulVec_mulVec, ← mat_mul, mul_inv_cancel, mulVec_smul] at h3
    rw [mat_one, one_mulVec] at h3
    conv_rhs => rw [h3]
    rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hω), one_smul]

/-! ## The trace of a matrix of finite order -/
/-- `tr A = Σ dim ker(A - μ) μ`, the sum over the `N`-th roots of unity, if `A^N = 1` -/
theorem trace_eq_sum {A : Matrix (Fin n) (Fin n) ℂ} {N : ℕ} (hN : 0 < N) (hA : A ^ N = 1) :
    A.trace = ∑ μ ∈ Polynomial.nthRootsFinset N (1 : ℂ), (finrank ℂ (Module.End.eigenspace A.mulVecLin μ) : ℂ) * μ := by
  classical
  set f : Module.End ℂ (Fin n → ℂ) := A.mulVecLin with hf
  have hfN : f ^ N = 1 := by
    have h1 : f = Matrix.toLinAlgEquiv' A := rfl
    rw [h1, ← map_pow, hA, map_one]
  have hss : f.IsSemisimple := by
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := Polynomial.X ^ N - 1) ?_ ?_
    · exact (Polynomial.separable_X_pow_sub_C (1 : ℂ) (by exact_mod_cast hN.ne') one_ne_zero).squarefree
    · rw [map_sub, map_pow, Polynomial.aeval_X, map_one, hfN, sub_self]
  have htop := hss.iSup_eigenspace_eq_top
  have hint : DirectSum.IsInternal fun μ : ℂ => f.eigenspace μ :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top f.eigenspaces_iSupIndep htop
  have hroot : ∀ μ, f.eigenspace μ ≠ ⊥ → μ ∈ Polynomial.nthRootsFinset N (1 : ℂ) := by
    intro μ hμ
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
    rw [Polynomial.mem_nthRootsFinset hN]
    have h1 : ∀ k : ℕ, (f ^ k) x = μ ^ k • x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, Module.End.mem_eigenspace_iff.mp hx, smul_smul, pow_succ]
    have h2 := h1 N
    rw [hfN, Module.End.one_apply] at h2
    have h3 : (μ ^ N - 1) • x = 0 := by rw [sub_smul, one_smul, ← h2, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right hx0)
  have hfinite : {μ | f.eigenspace μ ≠ ⊥}.Finite := (Polynomial.nthRootsFinset N (1 : ℂ)).finite_toSet.subset hroot
  have hmaps : ∀ μ, Set.MapsTo f (f.eigenspace μ) (f.eigenspace μ) := fun μ x hx => by
    have h1 : f x = μ • x := Module.End.mem_eigenspace_iff.mp hx
    rw [h1]; exact Submodule.smul_mem _ _ hx
  have h1 := LinearMap.trace_eq_sum_trace_restrict' hint hfinite hmaps
  have h2 : ∀ μ, LinearMap.trace ℂ (f.eigenspace μ) (f.restrict (hmaps μ)) = (finrank ℂ (f.eigenspace μ) : ℂ) * μ := by
    intro μ
    have h3 : f.restrict (hmaps μ) = μ • LinearMap.id := by
      ext1 x; exact Subtype.ext (Module.End.mem_eigenspace_iff.mp x.2)
    rw [h3, map_smul, LinearMap.trace_id, smul_eq_mul, mul_comm]
  have h4 : A.trace = LinearMap.trace ℂ _ f := by rw [hf]; exact (Matrix.trace_toLin'_eq A).symm
  rw [h4, h1, Finset.sum_congr rfl fun μ _ => h2 μ]
  refine Finset.sum_subset (fun μ hμ => hroot μ ((Set.Finite.mem_toFinset _).mp hμ)) fun μ _ hμ => ?_
  have h5 : f.eigenspace μ = ⊥ := by
    by_contra h6; exact hμ ((Set.Finite.mem_toFinset _).mpr h6)
  rw [h5, finrank_bot, Nat.cast_zero, zero_mul]

/-! ## Automorphisms of `ℂ` and the traces -/
theorem ze_prim {h : ℕ} (hh : 0 < h) : IsPrimitiveRoot (ze h) h := Complex.isPrimitiveRoot_exp h hh.ne'

theorem om_prim {h : ℕ} (hh : 0 < h) (m : ℕ) : IsPrimitiveRoot (om (m + 1) h) ((m + 1) * h) := by
  have hom : om (m + 1) h = Complex.exp (2 * Real.pi * Complex.I / (((m + 1) * h : ℕ) : ℂ)) := by rw [om]; push_cast; rfl
  rw [hom]; exact Complex.isPrimitiveRoot_exp _ (by positivity)

theorem om_pow_eq {h : ℕ} (hh : 0 < h) (m : ℕ) : om (m + 1) h ^ (m + 1) = ze h := by
  rw [om, ze, ← Complex.exp_nat_mul]
  congr 1
  have : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
  field_simp

theorem mat_pow (w : W) (k : ℕ) : mat (w ^ k) = mat w ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ k ih => rw [pow_succ, mat_mul, ih, pow_succ]

theorem finrank_Efix (w : W) (v : ℕ) {ω : ℂ} (hω : ω ≠ 0) :
    finrank ℂ (Efix ((fun g : W × ℕ => (g.1, (g.2 : ℤ))) '' {(w, v)}) ω) = finrank ℂ (Module.End.eigenspace (mat w).mulVecLin (ω ^ v)⁻¹) := by
  have h1 : Efix ((fun g : W × ℕ => (g.1, (g.2 : ℤ))) '' {(w, v)}) ω = Module.End.eigenspace (mat w).mulVecLin (ω ^ v)⁻¹ := by
    ext x
    rw [Module.End.mem_eigenspace_iff, mulVecLin_apply]
    have h2 : ω ^ v ≠ 0 := pow_ne_zero _ hω
    constructor
    · intro hx
      have h3 := hx (w, (v : ℤ)) ⟨(w, v), rfl, rfl⟩
      change ω ^ (v : ℤ) • (mat w *ᵥ x) = x at h3
      rw [zpow_natCast] at h3
      conv_rhs => rw [← h3]
      rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
    · rintro hx _ ⟨_, rfl, rfl⟩
      change ω ^ (v : ℤ) • (mat w *ᵥ x) = x
      rw [zpow_natCast, hx, smul_smul, mul_inv_cancel₀ h2, one_smul]
  rw [h1]

/-- **the core of Lemma roots:field**: let `c` be regular for `ζ⁻¹` and let `τ` be an automorphism of `ℂ` such that `τ(ζ)⁻¹` is an eigenvalue of `c`. Then `τ` fixes each trace.
The count of the fixed points for `k = |W|` does not contain the root of unity -/
theorem trace_fixed (hW : IsFinIrr W) {h : ℕ} (hD : IsDuality W h) {c : W} (hc : IsRegFor W c (ze h)⁻¹) (τ : ℂ ≃+* ℂ) (hτ : IsEig c (τ (ze h))⁻¹) (w : W) :
    τ (mat w).trace = (mat w).trace := by
  classical
  have := hW.finite
  have hh := duality_pos hW hD
  obtain ⟨m, hm⟩ : ∃ m, Nat.card W = m + 1 := ⟨Nat.card W - 1, by have := Nat.card_pos (α := W); omega⟩
  have hN : 0 < (m + 1) * h := by positivity
  have : NeZero ((m + 1) * h) := ⟨hN.ne'⟩
  have hω := om_prim hh m
  have hω' : IsPrimitiveRoot (τ (om (m + 1) h)) ((m + 1) * h) := hω.map_of_injective τ.injective
  have hc' : IsRegFor W c (τ (om (m + 1) h) ^ (m + 1))⁻¹ := by
    rw [← map_pow, om_pow_eq hh]
    exact reg_of_eig hW hD ((ze_prim hh).map_of_injective τ.injective).inv hτ
  rw [← om_pow_eq hh m] at hc
  have key : ∀ μ ∈ Polynomial.nthRootsFinset ((m + 1) * h) (1 : ℂ),
      finrank ℂ (Module.End.eigenspace (mat w).mulVecLin (τ μ)) = finrank ℂ (Module.End.eigenspace (mat w).mulVecLin μ) := by
    intro μ hμ
    rw [Polynomial.mem_nthRootsFinset hN] at hμ
    obtain ⟨v, -, hv⟩ := hω.eq_pow_of_pow_eq_one (ξ := μ⁻¹) (by rw [inv_pow, hμ, inv_one])
    have e1 : μ = (om (m + 1) h ^ v)⁻¹ := by rw [hv, inv_inv]
    have h1 := parking_fixed_prim hW hh hD m hω hc {(w, v)}
    have h2 := parking_fixed_prim hW hh hD m hω' hc' {(w, v)}
    rw [h1] at h2
    have h3 := Nat.pow_right_injective (by have := hN; omega : 2 ≤ (m + 1) * h + 1) h2
    rw [finrank_Efix w v (hω.ne_zero hN.ne'), finrank_Efix w v (hω'.ne_zero hN.ne')] at h3
    rw [e1, map_inv₀, map_pow]; exact h3.symm
  have hwN : mat w ^ ((m + 1) * h) = 1 := by
    rw [← mat_pow, pow_mul, ← hm, pow_card_eq_one', one_pow]; rfl
  rw [trace_eq_sum hN hwN, map_sum]
  refine Finset.sum_bij (fun μ _ => τ μ) (fun μ hμ => ?_) (fun a _ b _ hab => τ.injective hab) (fun μ hμ => ⟨τ.symm μ, ?_, τ.apply_symm_apply μ⟩) (fun μ hμ => ?_)
  · rw [Polynomial.mem_nthRootsFinset hN] at hμ ⊢
    rw [← map_pow, hμ, map_one]
  · rw [Polynomial.mem_nthRootsFinset hN] at hμ ⊢
    rw [← map_pow, hμ, map_one]
  · rw [map_mul, map_natCast, key μ hμ]

/-! ## Cyclotomic fields inside `ℂ` -/
/-- each automorphism of `ℚ(ω)` is the restriction of an automorphism of `ℂ` -/
theorem ext_aut {N : ℕ} (hN : 0 < N) {ω : ℂ} (hω : IsPrimitiveRoot ω N) (σ : IntermediateField.adjoin ℚ {ω} ≃ₐ[ℚ] IntermediateField.adjoin ℚ {ω}) :
    ∃ τ : ℂ ≃+* ℂ, ∀ y : IntermediateField.adjoin ℚ {ω}, τ (y : ℂ) = (σ y : ℂ) := by
  let g : IntermediateField.adjoin ℚ {ω} := ⟨ω, IntermediateField.mem_adjoin_simple_self ℚ _⟩
  have hg : IsPrimitiveRoot g N := IsPrimitiveRoot.of_map_of_injective (f := (IntermediateField.adjoin ℚ {ω}).val) hω Subtype.val_injective
  have h1 : IsPrimitiveRoot ((σ g : IntermediateField.adjoin ℚ {ω}) : ℂ) N :=
    (hg.map_of_injective σ.injective).map_of_injective (f := (IntermediateField.adjoin ℚ {ω}).val) Subtype.val_injective
  obtain ⟨τ, hτ⟩ := NCAut.exists_aut hN hω h1
  refine ⟨τ, fun y => ?_⟩
  have h2 : ((τ : ℂ →+* ℂ).toRatAlgHom.comp (IntermediateField.adjoin ℚ {ω}).val) = (IntermediateField.adjoin ℚ {ω}).val.comp (σ : IntermediateField.adjoin ℚ {ω} →ₐ[ℚ] IntermediateField.adjoin ℚ {ω}) := by
    refine IntermediateField.algHom_ext_of_eq_adjoin ℚ rfl fun x hx => ?_
    obtain rfl : x = ω := hx
    exact hτ
  exact DFunLike.congr_fun h2 y

theorem fix_adjoin {S : Set ℂ} {τ : ℂ ≃+* ℂ} (h : ∀ x ∈ S, τ x = x) {x : ℂ} (hx : x ∈ IntermediateField.adjoin ℚ S) : τ x = x := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => exact map_ratCast τ x
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

/-- Galois theory in `ℚ(ω)`, with automorphisms of `ℂ` -/
theorem mem_of_fixed {N : ℕ} (hN : 0 < N) {ω : ℂ} (hω : IsPrimitiveRoot ω N) {F : IntermediateField ℚ ℂ} (hF : F ≤ IntermediateField.adjoin ℚ {ω}) {x : ℂ}
    (hx : x ∈ IntermediateField.adjoin ℚ {ω}) (h : ∀ τ : ℂ ≃+* ℂ, (∀ y ∈ F, τ y = y) → τ x = x) : x ∈ F := by
  have : NeZero N := ⟨hN.ne'⟩
  have hcyc : IsCyclotomicExtension {N} ℚ (IntermediateField.adjoin ℚ {ω}) := by
    have := (hω.isIntegral hN).tower_top (A := ℚ)
    refine (?_ : IsCyclotomicExtension {N} ℚ (IntermediateField.adjoin ℚ {ω}).toSubalgebra)
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic this.isAlgebraic]
    exact hω.adjoin_isCyclotomicExtension ℚ
  have hgal : IsGalois ℚ (IntermediateField.adjoin ℚ {ω}) := IsCyclotomicExtension.isGalois {N} ℚ _
  have hfd : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ω}) := IsCyclotomicExtension.finiteDimensional {N} ℚ _
  have h1 : (⟨x, hx⟩ : IntermediateField.adjoin ℚ {ω}) ∈ IntermediateField.restrict hF := by
    rw [← IsGalois.fixedField_fixingSubgroup (IntermediateField.restrict hF), IntermediateField.mem_fixedField_iff]
    intro g hg
    rw [IntermediateField.mem_fixingSubgroup_iff] at hg
    obtain ⟨τ, hτ⟩ := ext_aut hN hω g
    refine Subtype.ext ?_
    rw [← hτ ⟨x, hx⟩]
    refine h τ fun y hy => ?_
    have h2 := hg ⟨y, hF hy⟩ ((IntermediateField.mem_restrict hF _).mpr hy)
    have h3 := hτ ⟨y, hF hy⟩
    rw [h2] at h3; exact h3
  exact (IntermediateField.mem_restrict hF _).mp h1

theorem trace_mem (w : W) : (mat w).trace ∈ QW W := IntermediateField.subset_adjoin ℚ _ ⟨w, rfl⟩

/-- **Lemma roots:field**, first part: `ℚ_W` lies in `ℚ(ζ)` -/
theorem QW_le (hW : IsFinIrr W) {h : ℕ} (hD : IsDuality W h) {c : W} (hc : IsRegFor W c (ze h)⁻¹) : QW W ≤ Kz h := by
  have := hW.finite
  have hh := duality_pos hW hD
  refine IntermediateField.adjoin_le_iff.mpr ?_
  rintro _ ⟨w, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, Nat.card W = m + 1 := ⟨Nat.card W - 1, by have := Nat.card_pos (α := W); omega⟩
  have hN : 0 < (m + 1) * h := by positivity
  have : NeZero ((m + 1) * h) := ⟨hN.ne'⟩
  have hω := om_prim hh m
  have hω0 : om (m + 1) h ∈ IntermediateField.adjoin ℚ {om (m + 1) h} := IntermediateField.mem_adjoin_simple_self ℚ _
  have hwN : mat w ^ ((m + 1) * h) = 1 := by
    rw [← mat_pow, pow_mul, ← hm, pow_card_eq_one', one_pow]; rfl
  refine mem_of_fixed hN hω (F := Kz h) ?_ ?_ fun τ hτ => ?_
  · refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ rfl
    rw [← om_pow_eq hh m]; exact pow_mem hω0 _
  · change (mat w).trace ∈ _
    rw [trace_eq_sum hN hwN]
    refine sum_mem fun μ hμ => mul_mem (natCast_mem _ _) ?_
    rw [Polynomial.mem_nthRootsFinset hN] at hμ
    obtain ⟨v, -, rfl⟩ := hω.eq_pow_of_pow_eq_one hμ
    exact pow_mem hω0 _
  · refine trace_fixed hW hD hc τ ?_ w
    rw [hτ _ (IntermediateField.mem_adjoin_simple_self ℚ _)]
    obtain ⟨v, hv, hcv⟩ := hc
    refine ⟨v, ?_, hcv⟩
    rintro rfl
    obtain ⟨w0, hw0⟩ := hW.nontriv
    exact hw0 (hv w0 (mulVec_zero _))

theorem eig_of_reg (hW : IsFinIrr W) {c : W} {ρ : ℂ} (hc : IsRegFor W c ρ) : IsEig c ρ := by
  obtain ⟨v, hv, hcv⟩ := hc
  refine ⟨v, ?_, hcv⟩
  rintro rfl
  obtain ⟨w0, hw0⟩ := hW.nontriv
  exact hw0 (hv w0 (mulVec_zero _))

theorem charpoly_mem (hW : IsFinIrr W) {h : ℕ} (hD : IsDuality W h) {c : W} (hc : IsRegFor W c (ze h)⁻¹) (j : ℕ) : (mat c).charpoly.coeff j ∈ QW W := by
  have hh := duality_pos hW hD
  obtain ⟨f, d, θ, ds, hf, hθ, -⟩ := hD
  obtain ⟨J, hJ⟩ := diag_form hW.finite hf hθ ((ze_prim hh).ne_zero hh.ne') hc
  rw [charpoly_diag hJ]
  refine coeff_mem _ _ (fun k _ => ?_) j
  rw [← trace_pow_diag hJ, ← mat_pow]; exact trace_mem _

theorem eig_of_fix (hW : IsFinIrr W) {h : ℕ} {c : W} (hc : IsRegFor W c (ze h)⁻¹) (τ : ℂ ≃+* ℂ)
    (hτ : ∀ j, τ ((mat c).charpoly.coeff j) = (mat c).charpoly.coeff j) : IsEig c (τ (ze h))⁻¹ := by
  have h1 : (mat c).charpoly.map (τ : ℂ →+* ℂ) = (mat c).charpoly := by
    ext j; rw [Polynomial.coeff_map]; exact hτ j
  have h2 := ((isEig_iff_root c _).mp (eig_of_reg hW hc)).map (f := (τ : ℂ →+* ℂ))
  rw [h1] at h2
  rw [isEig_iff_root, ← map_inv₀]; exact h2

/-- **the field statement for automorphisms of `ℂ`**: `τ` fixes `ℚ_W` if and only if `τ(ζ)⁻¹` is an eigenvalue of `c` -/
theorem fix_iff (hW : IsFinIrr W) {h : ℕ} (hD : IsDuality W h) {c : W} (hc : IsRegFor W c (ze h)⁻¹) (τ : ℂ ≃+* ℂ) :
    (∀ x ∈ QW W, τ x = x) ↔ IsEig c (τ (ze h))⁻¹ := by
  refine ⟨fun H => eig_of_fix hW hc τ fun j => H _ (charpoly_mem hW hD hc j), fun H x hx => ?_⟩
  refine fix_adjoin ?_ hx
  rintro _ ⟨w, rfl⟩
  exact trace_fixed hW hD hc τ H w

theorem coeff_field (hW : IsFinIrr W) {h : ℕ} (hD : IsDuality W h) {c : W} (hc : IsRegFor W c (ze h)⁻¹) :
    IntermediateField.adjoin ℚ (Set.range (mat c).charpoly.coeff) = QW W := by
  have hh := duality_pos hW hD
  have h1 : IntermediateField.adjoin ℚ (Set.range (mat c).charpoly.coeff) ≤ QW W := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨j, rfl⟩; exact charpoly_mem hW hD hc j
  refine le_antisymm h1 (IntermediateField.adjoin_le_iff.mpr ?_)
  rintro _ ⟨w, rfl⟩
  have h2 := QW_le hW hD hc
  refine mem_of_fixed hh (ze_prim hh) (h1.trans h2) (h2 (trace_mem w)) fun τ hτ => ?_
  exact trace_fixed hW hD hc τ (eig_of_fix hW hc τ fun j => hτ _ (IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩)) w

/-! ## The automorphism `σ_u` -/
theorem Kz_cyc {h : ℕ} (hh : 0 < h) : IsCyclotomicExtension {h} ℚ (Kz h) := by
  have : NeZero h := ⟨hh.ne'⟩
  have := ((ze_prim hh).isIntegral hh).tower_top (A := ℚ)
  refine (?_ : IsCyclotomicExtension {h} ℚ (IntermediateField.adjoin ℚ {ze h}).toSubalgebra)
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic this.isAlgebraic]
  exact (ze_prim hh).adjoin_isCyclotomicExtension ℚ

theorem zK_prim {h : ℕ} (hh : 0 < h) : IsPrimitiveRoot (zK h) h :=
  IsPrimitiveRoot.of_map_of_injective (f := (Kz h).val) (ze_prim hh) Subtype.val_injective

/-- for `u` prime to `h` there is one and only one automorphism `σ_u` of `ℚ(ζ)` with `σ_u(ζ) = ζ^u` -/
theorem sigma_exists {h : ℕ} (hh : 0 < h) {u : ℤ} (hu : IsCoprime u (h : ℤ)) : ∃! σ : Kz h ≃ₐ[ℚ] Kz h, σ (zK h) = zK h ^ u := by
  have : NeZero h := ⟨hh.ne'⟩
  have := Kz_cyc hh
  have h1 := zK_prim hh
  have h2 : IsPrimitiveRoot (zK h ^ u) h := h1.zpow_of_gcd_eq_one u (Int.isCoprime_iff_gcd_eq_one.mp hu)
  have hirr := Polynomial.cyclotomic.irreducible_rat hh
  have hmp : minpoly ℚ (h1.powerBasis ℚ).gen = minpoly ℚ (h2.powerBasis ℚ).gen := by
    rw [IsPrimitiveRoot.powerBasis_gen, IsPrimitiveRoot.powerBasis_gen, ← h1.minpoly_eq_cyclotomic_of_irreducible hirr, ← h2.minpoly_eq_cyclotomic_of_irreducible hirr]
  have e1 : (h1.powerBasis ℚ).gen = zK h := h1.powerBasis_gen ℚ
  have e2 : (h2.powerBasis ℚ).gen = zK h ^ u := h2.powerBasis_gen ℚ
  have h3 := (h1.powerBasis ℚ).equivOfMinpoly_gen (h2.powerBasis ℚ) hmp
  refine ⟨(h1.powerBasis ℚ).equivOfMinpoly (h2.powerBasis ℚ) hmp, ?_, fun σ hσ => ?_⟩
  · exact (congrArg _ e1.symm).trans (h3.trans e2)
  · apply AlgEquiv.coe_toAlgHom_injective
    apply (h1.powerBasis ℚ).algHom_ext
    change σ (h1.powerBasis ℚ).gen = (h1.powerBasis ℚ).equivOfMinpoly (h2.powerBasis ℚ) hmp (h1.powerBasis ℚ).gen
    exact (congrArg σ e1).trans (hσ.trans (h3.trans e2).symm)

/-! ## Regular elements -/
theorem reg_pow_vec {c : W} {ρ : ℂ} {v : Fin n → ℂ} (hcv : mat c *ᵥ v = ρ • v) (k : ℕ) : mat (c ^ k) *ᵥ v = ρ ^ k • v := by
  induction k with
  | zero => rw [pow_zero, pow_zero, one_smul]; exact one_mulVec v
  | succ k ih => rw [pow_succ, mat_mul, ← mulVec_mulVec, hcv, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

theorem reg_pow {c : W} {ρ : ℂ} (hc : IsRegFor W c ρ) (k : ℕ) : IsRegFor W (c ^ k) (ρ ^ k) := by
  obtain ⟨v, hv, hcv⟩ := hc
  exact ⟨v, hv, reg_pow_vec hcv k⟩

theorem prim_of_vec {a : W} {ξ : ℂ} {v : Fin n → ℂ} (hv : ∀ w : W, mat w *ᵥ v = v → w = 1) (hv0 : v ≠ 0) (h2 : ∀ k : ℕ, mat (a ^ k) *ᵥ v = ξ ^ k • v) : IsPrimitiveRoot ξ (orderOf a) := by
  refine ⟨?_, fun l hl => orderOf_dvd_of_pow_eq_one (hv _ (by rw [h2, hl, one_smul]))⟩
  have h3 := h2 (orderOf a)
  rw [pow_orderOf_eq_one] at h3
  have h4 : v = ξ ^ orderOf a • v := (one_mulVec v).symm.trans h3
  have h5 : (ξ ^ orderOf a - 1) • v = 0 := by rw [sub_smul, one_smul, ← h4, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h5).resolve_right hv0)

theorem reg_zpow {c : W} {ρ : ℂ} (h0 : ρ ≠ 0) (hc : IsRegFor W c ρ) (u : ℤ) : IsRegFor W (c ^ u) (ρ ^ u) := by
  obtain ⟨k, rfl | rfl⟩ := u.eq_nat_or_neg
  · rw [zpow_natCast, zpow_natCast]; exact reg_pow hc k
  · rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]; exact reg_inv (pow_ne_zero _ h0) (reg_pow hc k)

theorem reg_conj {c c' : W} {ρ : ℂ} (hc : IsRegFor W c ρ) (h : IsConj c c') : IsRegFor W c' ρ := by
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  obtain ⟨v, hv, hcv⟩ := hc
  refine ⟨mat g *ᵥ v, fun w hw => ?_, ?_⟩
  · have h1 : g⁻¹ * w * g = 1 := by
      refine hv _ ?_
      rw [mat_mul, mat_mul, ← mulVec_mulVec, ← mulVec_mulVec, hw, mulVec_mulVec, ← mat_mul, inv_mul_cancel]; exact one_mulVec v
    calc w = g * (g⁻¹ * w * g) * g⁻¹ := by group
      _ = 1 := by rw [h1]; group
  · rw [← hg, mulVec_mulVec, ← mat_mul, show g * c * g⁻¹ * g = g * c by group, mat_mul, ← mulVec_mulVec, hcv, mulVec_smul]

/-- **(S2)**, eigenvalues: with `d_i` the degrees, the eigenvalues of `c` are the numbers `ζ^(d_i - 1)` -/
theorem isEig_iff_deg (hW : IsFinIrr W) {h : ℕ} (hh : 0 < h) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ}
    (hf : BasicInv W f d) (hθ : BasicFields W f θ ds) {c : W} (hc : IsRegFor W c (ze h)⁻¹) (μ : ℂ) : IsEig c μ ↔ ∃ i, μ = ze h ^ (d i - 1) := by
  obtain ⟨J, hJ⟩ := diag_form hW.finite hf hθ ((ze_prim hh).ne_zero hh.ne') hc
  rw [isEig_iff_root, charpoly_diag hJ, Polynomial.IsRoot.def, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  refine exists_congr fun i => ?_
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- (3) and (6) -/
theorem eig_iff_codeg (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {ds : Fin n → ℕ} (hds : IsCodegrees W ds) {c : W} (hc : IsRegFor W c (ze h)⁻¹) (u : ℤ) :
    IsEig c (ze h ^ u)⁻¹ ↔ ∃ i, u ≡ (ds i : ℤ) + 1 [ZMOD (h : ℤ)] := by
  have hh := duality_pos hW.toIsFinIrr hD
  obtain ⟨f, d, θ, ds', hf, hθ, hs⟩ := hD
  obtain ⟨σ, hσ⟩ := codegrees_perm hW hds ⟨f, d, θ, hf, hθ⟩
  have hz := ze_prim hh
  have hz0 := hz.ne_zero hh.ne'
  rw [isEig_iff_deg hW.toIsFinIrr hh hf hθ hc]
  have h1 : ∀ i, (ze h ^ u)⁻¹ = ze h ^ (d i - 1) ↔ u ≡ (ds' i : ℤ) + 1 [ZMOD (h : ℤ)] := by
    intro i
    have h2 := deg_pos hW.finite hf hθ i
    have h3 := hs i
    rw [← _root_.zpow_neg, ← zpow_natCast, ← div_eq_one_iff_eq (zpow_ne_zero _ hz0), ← zpow_sub₀ hz0, hz.zpow_eq_one_iff_dvd, Int.modEq_iff_dvd]
    have h4 : -u - ((d i - 1 : ℕ) : ℤ) = ((ds' i : ℤ) + 1 - u) + (h : ℤ) * (-1) := by push_cast [Nat.cast_sub h2, ← h3]; ring
    rw [h4]; exact dvd_add_left (Dvd.intro _ rfl)
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨σ i, by rw [← hσ]; exact (h1 i).mp hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨σ.symm i, (h1 _).mpr (by rw [hσ, σ.apply_symm_apply]; exact hi)⟩

/-- (3) and (4) -/
theorem eig_iff_conj (hW : IsFinIrr W) {h : ℕ} (hD : IsDuality W h) {c : W} (hc : IsRegFor W c (ze h)⁻¹) {u : ℤ} (hu : IsCoprime u (h : ℤ)) :
    IsEig c (ze h ^ u)⁻¹ ↔ IsConj (c ^ u) c := by
  have hh := duality_pos hW hD
  have hz := ze_prim hh
  have h1 : IsRegFor W (c ^ u) (ze h ^ u)⁻¹ := by
    rw [← _root_.inv_zpow]; exact reg_zpow (inv_ne_zero (hz.ne_zero hh.ne')) hc u
  have h2 : IsPrimitiveRoot (ze h ^ u)⁻¹ h := (hz.zpow_of_gcd_eq_one u (Int.isCoprime_iff_gcd_eq_one.mp hu)).inv
  constructor
  · intro H
    obtain ⟨w, hw⟩ := regular_conj hW hD h2 h1 (reg_of_eig hW hD h2 H)
    exact isConj_iff.mpr ⟨w, hw.symm⟩
  · exact fun H => eig_of_reg hW (reg_conj h1 H)

/-- (3) and (5) -/
theorem eig_iff_field (hW : IsFinIrr W) {h : ℕ} (hD : IsDuality W h) {c : W} (hc : IsRegFor W c (ze h)⁻¹) {u : ℤ} (hu : IsCoprime u (h : ℤ)) :
    IsEig c (ze h ^ u)⁻¹ ↔ FixesQW W h u := by
  have hh := duality_pos hW hD
  have hle := QW_le hW hD hc
  have key : ∀ (σ : Kz h ≃ₐ[ℚ] Kz h) (τ : ℂ ≃+* ℂ), (∀ y : Kz h, τ (y : ℂ) = (σ y : ℂ)) → σ (zK h) = zK h ^ u → τ (ze h) = ze h ^ u := fun σ τ hτ hσ => by
    have h1 := hτ (zK h)
    rw [hσ] at h1
    exact h1.trans (map_zpow₀ (Kz h).val (zK h) u)
  constructor
  · refine fun H => ⟨hle, fun σ hσ x hx => ?_⟩
    obtain ⟨τ, hτ⟩ := ext_aut hh (ze_prim hh) σ
    rw [← key σ τ hτ hσ] at H
    exact Subtype.ext ((hτ x).symm.trans ((fix_iff hW hD hc τ).mpr H x hx))
  · rintro ⟨-, H⟩
    obtain ⟨σ, hσ, -⟩ := sigma_exists hh hu
    obtain ⟨τ, hτ⟩ := ext_aut hh (ze_prim hh) σ
    rw [← key σ τ hτ hσ]
    refine (fix_iff hW hD hc τ).mp fun x hx => ?_
    have h1 := hτ ⟨x, hle hx⟩
    exact h1.trans (congrArg Subtype.val (H σ hσ ⟨x, hle hx⟩ hx))

/-! ## The parking functions -/
/-- the inverse of an equivariant bijection -/
theorem inv_map {m : ℕ} {c : W} {ω : ℂ} {θ : Fin n → MvPolynomial (Fin n) ℂ} {Φ : (Fin n → ℂ) → Set W × (Fin (m + 2) → W)} (h1 : Set.BijOn Φ (VT θ) (LPark c (m + 1)))
    (h2 : ∀ w : W, ∀ x ∈ VT θ, mat w *ᵥ x ∈ VT θ ∧ Φ (mat w *ᵥ x) = Ract w (Φ x)) (h3 : ∀ x ∈ VT θ, ω • x ∈ VT θ ∧ Φ (ω • x) = Rgen c (Φ x)) :
    ∃ F : Set W × (Fin (m + 2) → W) → (Fin n → ℂ), Set.BijOn F (LPark c (m + 1)) (VT θ) ∧ (∀ x ∈ VT θ, F (Φ x) = x) ∧
      (∀ w : W, ∀ p ∈ LPark c (m + 1), F (Ract w p) = mat w *ᵥ F p) ∧ ∀ p ∈ LPark c (m + 1), F (Rgen c p) = ω • F p := by
  have h4 := h1.injOn.leftInvOn_invFunOn
  have h5 : Set.InvOn (Function.invFunOn Φ (VT θ)) Φ (VT θ) (LPark c (m + 1)) := ⟨h4, h1.surjOn.rightInvOn_invFunOn⟩
  refine ⟨Function.invFunOn Φ (VT θ), h1.symm h5.symm, fun x hx => h4 hx, fun w p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := h1.surjOn hp
    rw [← (h2 w x hx).2, h4 hx, h4 (h2 w x hx).1]
  · obtain ⟨x, hx, rfl⟩ := h1.surjOn hp
    rw [← (h3 x hx).2, h4 hx, h4 (h3 x hx).1]

theorem om_zpow (h : ℕ) (hh : 0 < h) (m : ℕ) (u : ℤ) : (om (m + 1) h ^ u) ^ (m + 1) = ze h ^ u := by
  rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, om_pow_eq hh]

/-- **Lemma roots:free** in the printed form: `c'` is a regular element of order `h`, `ω` is a primitive root of unity of order `k h`, `k = m + 1`, `θ` is a system and `F` is an injective `W`-equivariant map
of the parking functions of `c'` to its fixed points with `F(g p) = ω F(p)`. Then `c'` is `ω^(-k)`-regular -/
theorem roots_free (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {c' : W} (hc : ∃ ξ : ℂ, IsRegEl c' ξ) (ho : orderOf c' = h) (m : ℕ) {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * h))
    {θ : Fin n → MvPolynomial (Fin n) ℂ} (_hθ : IsSystem W ((m + 1) * h + 1) θ) {F : Set W × (Fin (m + 2) → W) → (Fin n → ℂ)} (_hF0 : Set.MapsTo F (LPark c' (m + 1)) (VT θ))
    (hF : Set.InjOn F (LPark c' (m + 1))) (hFW : ∀ w : W, ∀ p ∈ LPark c' (m + 1), F (Ract w p) = mat w *ᵥ F p) (hFg : ∀ p ∈ LPark c' (m + 1), F (Rgen c' p) = ω • F p) :
    IsRegEl c' (ω ^ (m + 1))⁻¹ := by
  have hI := hW.toIsFinIrr
  have hh := duality_pos hI hD
  obtain ⟨ξ, hξ⟩ := hc
  have h1 := (WellGen.regFor hW c' ξ).mpr hξ
  obtain ⟨v, hv, hcv⟩ := id h1
  have h2 : IsPrimitiveRoot ξ h := by
    have h3 := fun k => reg_pow_vec hcv k
    obtain ⟨w0, hw0⟩ := hW.nontriv
    have hv0 : v ≠ 0 := fun h0 => hw0 (hv w0 (by rw [h0, mulVec_zero]))
    exact ho ▸ prim_of_vec hv hv0 h3
  exact (WellGen.regFor hW c' _).mp (free ((coxC_of_duality hI hD h2 h1).rlen_c hI hh) m (hω.ne_zero (by positivity)) hF hFW hFg)

/-- **Lemma roots:field** in the printed form: `s` is prime to `h` and `ζ^(-s)` is an eigenvalue of `c`. Then `ℚ_W` lies in `ℚ(ζ)` and `σ_s` fixes each element of `ℚ_W` -/
theorem roots_field (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {c : W} (hc : IsRegEl c (ze h)⁻¹) {s : ℤ} (hs : IsCoprime s (h : ℤ)) (H : IsEig c (ze h ^ s)⁻¹) : FixesQW W h s :=
  (eig_iff_field hW.toIsFinIrr hD ((WellGen.regFor hW c _).mpr hc) hs).mp H

/-- **Theorem roots:main** -/
theorem roots_main (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {ds : Fin n → ℕ} (hds : IsCodegrees W ds) {c : W} (hc : IsRegEl c (ze h)⁻¹) (m : ℕ) {u : ℤ}
    (hu : IsCoprime u (((m + 1) * h : ℕ) : ℤ)) :
    List.TFAE [BijAll h m c (om (m + 1) h ^ u), InjSome h m c (om (m + 1) h ^ u), IsEig c ((om (m + 1) h ^ u) ^ (m + 1))⁻¹, IsConj (c ^ u) c, FixesQW W h u,
      ∃ i, u ≡ (ds i : ℤ) + 1 [ZMOD (h : ℤ)]] := by
  have hI := hW.toIsFinIrr
  have hh := duality_pos hI hD
  have hc := (WellGen.regFor hW c _).mpr hc
  have hu' : IsCoprime u (h : ℤ) := by rw [Nat.cast_mul] at hu; exact hu.of_mul_right_right
  have hω0 := om_prim hh m
  have hω : IsPrimitiveRoot (om (m + 1) h ^ u) ((m + 1) * h) := hω0.zpow_of_gcd_eq_one u (Int.isCoprime_iff_gcd_eq_one.mp hu)
  have hω3 : IsPrimitiveRoot ((om (m + 1) h ^ u) ^ (m + 1))⁻¹ h := (hω.pow (by positivity) rfl).inv
  have hc0 : IsRegFor W c (om (m + 1) h ^ (m + 1))⁻¹ := by rw [om_pow_eq hh]; exact hc
  tfae_have 1 → 2 := by
    intro H
    obtain ⟨θ, hθ⟩ := good_exists hI hh hD m hω0 hc0
    obtain ⟨Φ, h1, h2, h3⟩ := H θ hθ
    obtain ⟨F, f1, -, f2, f3⟩ := inv_map h1 h2 h3
    exact ⟨θ, ⟨hθ.hom, hθ.zero, hθ.equiv⟩, F, f1.mapsTo, f1.injOn, f2, f3⟩
  tfae_have 2 → 3 := by
    rintro ⟨θ, -, F, -, f1, f2, f3⟩
    exact eig_of_reg hI (free ((coxC_of_duality hI hD (ze_prim hh).inv hc).rlen_c hI hh) m (hω.ne_zero (by positivity)) f1 f2 f3)
  tfae_have 3 → 1 := by
    intro H θ hθ
    exact parking_prim hI hh hD m hω (reg_of_eig hI hD hω3 H) hθ
  tfae_have 3 ↔ 4 := by rw [om_zpow h hh]; exact eig_iff_conj hI hD hc hu'
  tfae_have 3 ↔ 5 := by rw [om_zpow h hh]; exact eig_iff_field hI hD hc hu'
  tfae_have 3 ↔ 6 := by rw [om_zpow h hh]; exact eig_iff_codeg hW hD hds hc u
  tfae_finish

/-! ## The Galois corollary -/
/-- the subgroup `U_W` with all that the corollary says of it -/
theorem group_data (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {ds : Fin n → ℕ} (hds : IsCodegrees W ds) {c : W} (hc : IsRegFor W c (ze h)⁻¹) :
    ∃ H : Subgroup (ZMod h)ˣ, (∀ u : (ZMod h)ˣ, u ∈ H ↔ ∃ i, (u : ZMod h) = (ds i : ZMod h) + 1) ∧
      (∃ hle : QW W ≤ Kz h, ∃ e : H ≃* (Kz h ≃ₐ[IntermediateField.restrict hle] Kz h), ∀ u : H, e u (zK h) = zK h ^ ((u : (ZMod h)ˣ) : ZMod h).val) ∧
      finrank ℚ (QW W) * Nat.card H = h.totient ∧ ∀ u : (ZMod h)ˣ, u ∈ H ↔ IsConj (c ^ (u : ZMod h).val) c := by
  have hI := hW.toIsFinIrr
  have hh := duality_pos hI hD
  have : NeZero h := ⟨hh.ne'⟩
  have := Kz_cyc hh
  have hgal : IsGalois ℚ (Kz h) := IsCyclotomicExtension.isGalois {h} ℚ _
  have hfd : FiniteDimensional ℚ (Kz h) := IsCyclotomicExtension.finiteDimensional {h} ℚ _
  have hirr := Polynomial.cyclotomic.irreducible_rat hh
  have hle := QW_le hI hD hc
  let A := IsCyclotomicExtension.autEquivPow (Kz h) hirr
  have hA : ∀ u : (ZMod h)ˣ, A.symm u (zK h) = zK h ^ (u : ZMod h).val := fun u => by
    have h1 := IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one (Kz h) hirr (A.symm u) (zK_prim hh).pow_eq_one
    rwa [show IsCyclotomicExtension.autEquivPow (Kz h) hirr (A.symm u) = u from A.apply_symm_apply u] at h1
  have hcop : ∀ u : (ZMod h)ˣ, IsCoprime (((u : ZMod h).val : ℕ) : ℤ) (h : ℤ) := fun u => Nat.isCoprime_iff_coprime.mpr (ZMod.val_coe_unit_coprime u)
  let G := (IntermediateField.restrict hle).fixingSubgroup
  have h1 : ∀ u : (ZMod h)ˣ, A.symm u ∈ G ↔ FixesQW W h (((u : ZMod h).val : ℕ) : ℤ) := fun u => by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · refine fun H => ⟨hle, fun σ hσ x hx => ?_⟩
      have h2 : σ = A.symm u := (sigma_exists hh (hcop u)).unique hσ (by rw [hA, zpow_natCast])
      rw [h2]; exact H x ((IntermediateField.mem_restrict hle x).mpr hx)
    · exact fun H x hx => H.2 _ (by rw [hA, zpow_natCast]) x ((IntermediateField.mem_restrict hle x).mp hx)
  let e0 : G.comap (A.symm : (ZMod h)ˣ →* (Kz h ≃ₐ[ℚ] Kz h)) ≃* G :=
    { toFun := fun u => ⟨A.symm u.1, u.2⟩
      invFun := fun g => ⟨A g.1, by
        change A.symm (A g.1) ∈ G
        rw [A.symm_apply_apply]; exact g.2⟩
      left_inv := fun u => Subtype.ext (A.apply_symm_apply u.1)
      right_inv := fun g => Subtype.ext (A.symm_apply_apply g.1)
      map_mul' := fun u v => Subtype.ext (map_mul A.symm u.1 v.1) }
  refine ⟨G.comap (A.symm : (ZMod h)ˣ →* (Kz h ≃ₐ[ℚ] Kz h)), fun u => ?_, ⟨hle, e0.trans (IntermediateField.fixingSubgroupEquiv _), fun u => hA u.1⟩, ?_, fun u => ?_⟩
  · refine (h1 u).trans ?_
    rw [← eig_iff_field hI hD hc (hcop u), eig_iff_codeg hW hD hds hc]
    refine exists_congr fun i => ?_
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]
  · have h2 : Nat.card (G.comap (A.symm : (ZMod h)ˣ →* (Kz h ≃ₐ[ℚ] Kz h))) = finrank (IntermediateField.restrict hle) (Kz h) := by
      rw [Nat.card_congr e0.toEquiv]; exact IsGalois.card_fixingSubgroup_eq_finrank _
    have h3 : finrank ℚ (QW W) = finrank ℚ (IntermediateField.restrict hle) := (IntermediateField.restrictAlgEquiv hle).toLinearEquiv.finrank_eq
    rw [h2, h3, Module.finrank_mul_finrank, IsCyclotomicExtension.finrank (Kz h) hirr]
  · refine (h1 u).trans ?_
    rw [← eig_iff_field hI hD hc (hcop u), eig_iff_conj hI hD hc (hcop u), zpow_natCast]

theorem reg_exists (hW : IsFinIrr W) {h : ℕ} (hD : IsDuality W h) : ∃ c : W, IsRegFor W c (ze h)⁻¹ := exists_regular hW hD (ze_prim (duality_pos hW hD)).inv

/-- **Corollary roots:galois (1)**: the residues of the numbers `d*_i + 1` that are prime to `h` form a subgroup `U_W` of the units, and `u ↦ σ_u` is an isomorphism of `U_W` onto the
Galois group of `ℚ(ζ)` over `ℚ_W` -/
theorem galois_one (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {ds : Fin n → ℕ} (hds : IsCodegrees W ds) :
    ∃ H : Subgroup (ZMod h)ˣ, (∀ u : (ZMod h)ˣ, u ∈ H ↔ ∃ i, (u : ZMod h) = (ds i : ZMod h) + 1) ∧
      ∃ hle : QW W ≤ Kz h, ∃ e : H ≃* (Kz h ≃ₐ[IntermediateField.restrict hle] Kz h), ∀ u : H, e u (zK h) = zK h ^ ((u : (ZMod h)ˣ) : ZMod h).val := by
  obtain ⟨c, hc⟩ := reg_exists hW.toIsFinIrr hD
  obtain ⟨H, h1, h2, -⟩ := group_data hW hD hds hc
  exact ⟨H, h1, h2⟩

/-- **Corollary roots:galois (2)**: the coefficients of the characteristic polynomial of `c` generate `ℚ_W` -/
theorem galois_two (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {c : W} (hc : IsRegEl c (ze h)⁻¹) :
    IntermediateField.adjoin ℚ (Set.range (mat c).charpoly.coeff) = QW W := coeff_field hW.toIsFinIrr hD ((WellGen.regFor hW c _).mpr hc)

/-- the eigenvalue of a regular eigenvector has the order of the element -/
theorem reg_prim (hW : IsFinIrr W) {a : W} {ξ : ℂ} (ha : IsRegFor W a ξ) : IsPrimitiveRoot ξ (orderOf a) := by
  obtain ⟨v, hv, hav⟩ := ha
  obtain ⟨w0, hw0⟩ := hW.nontriv
  exact prim_of_vec hv (fun h0 => hw0 (hv w0 (by rw [h0, mulVec_zero]))) (reg_pow_vec hav)

/-- each regular element of order `h` is conjugate to a power `c^u`, `u` prime to `h` -/
theorem reg_class (hW : IsFinIrr W) {h : ℕ} (hD : IsDuality W h) {c : W} (hc : IsRegFor W c (ze h)⁻¹) {a : W} {ξ : ℂ} (ha : IsRegFor W a ξ) (ho : orderOf a = h) :
    ∃ u : (ZMod h)ˣ, IsConj (c ^ (u : ZMod h).val) a := by
  have hh := duality_pos hW hD
  have : NeZero h := ⟨hh.ne'⟩
  have hξ := reg_prim hW ha
  rw [ho] at hξ
  obtain ⟨i, hi, hcop, hpow⟩ := (ze_prim hh).inv.isPrimitiveRoot_iff.mp hξ
  refine ⟨ZMod.unitOfCoprime i hcop, ?_⟩
  rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hi]
  have h1 := reg_pow hc i
  rw [hpow] at h1
  obtain ⟨w, hw⟩ := regular_conj hW hD hξ h1 ha
  exact isConj_iff.mpr ⟨w, hw.symm⟩

/-- a primitive root of unity of order `k h` with a given `(-k)`-th power -/
theorem exists_root {h : ℕ} (hh : 0 < h) (m : ℕ) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ h) : ∃ ω : ℂ, IsPrimitiveRoot ω ((m + 1) * h) ∧ (ω ^ (m + 1))⁻¹ = ξ := by
  obtain ⟨τ, hτ⟩ := NCAut.exists_aut hh (ze_prim hh) hξ.inv
  exact ⟨τ (om (m + 1) h), (om_prim hh m).map_of_injective τ.injective, by rw [← map_pow, om_pow_eq hh, hτ, inv_inv]⟩

/-- **Corollary roots:allroots**, second statement: for two regular elements of order `h` the parking functions are isomorphic as `W × C_(kh)`-sets if and only if the elements are conjugate -/
theorem iso_iff (hW : IsFinIrr W) {h : ℕ} (hD : IsDuality W h) (m : ℕ) {a b : W} {ξ ξ' : ℂ} (ha : IsRegFor W a ξ) (hao : orderOf a = h) (hb : IsRegFor W b ξ') (hbo : orderOf b = h) :
    IsConj a b ↔ ParkIso m a b := by
  have hh := duality_pos hW hD
  have hξ := reg_prim hW ha
  have hξ' := reg_prim hW hb
  rw [hao] at hξ; rw [hbo] at hξ'
  constructor
  · intro H
    have hb' := reg_conj ha H
    obtain ⟨ω, hω, he⟩ := exists_root hh m hξ
    rw [← he] at ha hb'
    obtain ⟨θ, hθ⟩ := good_exists hW hh hD m hω ha
    obtain ⟨Φ, h1, h2, h3⟩ := parking_prim hW hh hD m hω ha hθ
    obtain ⟨Ψ, k1, k2, k3⟩ := parking_prim hW hh hD m hω hb' hθ
    obtain ⟨F, f1, -, f2, f3⟩ := inv_map h1 h2 h3
    refine ⟨Ψ ∘ F, k1.comp f1, fun w p hp => ?_, fun p hp => ?_⟩
    · change Ψ (F (Ract w p)) = Ract w (Ψ (F p))
      rw [f2 w p hp, (k2 w _ (f1.mapsTo hp)).2]
    · change Ψ (F (Rgen a p)) = Rgen b (Ψ (F p))
      rw [f3 p hp, (k3 _ (f1.mapsTo hp)).2]
  · rintro ⟨Ψ, k1, k2, k3⟩
    obtain ⟨ω, hω, he⟩ := exists_root hh m hξ'
    have hb' := hb
    rw [← he] at hb'
    obtain ⟨θ, hθ⟩ := good_exists hW hh hD m hω hb'
    obtain ⟨Φ, h1, h2, h3⟩ := parking_prim hW hh hD m hω hb' hθ
    obtain ⟨F, f1, -, f2, f3⟩ := inv_map h1 h2 h3
    have h4 := free ((coxC_of_duality hW hD hξ ha).rlen_c hW hh) m (hω.ne_zero (by positivity)) (F := F ∘ Ψ) (f1.injOn.comp k1.injOn k1.mapsTo)
      (fun w p hp => by change F (Ψ (Ract w p)) = _; rw [k2 w p hp, f2 w _ (k1.mapsTo hp)]; rfl)
      (fun p hp => by change F (Ψ (Rgen a p)) = _; rw [k3 p hp, f3 _ (k1.mapsTo hp)]; rfl)
    rw [he] at h4
    obtain ⟨w, hw⟩ := regular_conj hW hD hξ' h4 hb
    exact isConj_iff.mpr ⟨w, hw.symm⟩

/-- **Corollary roots:galois (3)**: `[ℚ_W : ℚ] = φ(h)/|U_W|`; this is the number of the conjugacy classes of the regular elements of order `h`, and for each `k = m + 1` it is the number of the
isomorphism classes of the `W × C_(kh)`-sets of parking functions of these elements -/
theorem galois_three (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {ds : Fin n → ℕ} (hds : IsCodegrees W ds) :
    finrank ℚ (QW W) * Set.ncard {u : (ZMod h)ˣ | ∃ i, (u : ZMod h) = (ds i : ZMod h) + 1} = h.totient ∧
    Set.ncard {C : ConjClasses W | ∃ c : RegOf W h, ConjClasses.mk c.1 = C} = finrank ℚ (QW W) ∧
    ∀ m : ℕ, ∃ s : Setoid (RegOf W h), (∀ a b, s a b ↔ ParkIso m a.1 b.1) ∧ Nat.card (Quotient s) = finrank ℚ (QW W) := by
  have hI := hW.toIsFinIrr
  have hh := duality_pos hI hD
  have : NeZero h := ⟨hh.ne'⟩
  obtain ⟨c, hc⟩ := reg_exists hI hD
  obtain ⟨H, h1, -, h2, h3⟩ := group_data hW hD hds hc
  have hset : {u : (ZMod h)ˣ | ∃ i, (u : ZMod h) = (ds i : ZMod h) + 1} = (H : Set (ZMod h)ˣ) := by ext u; exact (h1 u).symm
  have hord : orderOf c = h := regular_order (ze_prim hh).inv hc hI
  have hcl : Set.ncard {C : ConjClasses W | ∃ c : RegOf W h, ConjClasses.mk c.1 = C} = finrank ℚ (QW W) := by
    let f : (ZMod h)ˣ → ConjClasses W := fun u => ConjClasses.mk (c ^ (u : ZMod h).val)
    have hmul : ∀ u v : (ZMod h)ˣ, c ^ ((u * v : (ZMod h)ˣ) : ZMod h).val = (c ^ (u : ZMod h).val) ^ (v : ZMod h).val := fun u v => by
      rw [Units.val_mul, ZMod.val_mul, ← pow_mul]
      conv_rhs => rw [← pow_mod_orderOf, hord]
    have hone : c ^ ((1 : (ZMod h)ˣ) : ZMod h).val = c := by
      rw [Units.val_one, ZMod.val_one_eq_one_mod]
      conv_rhs => rw [← pow_one c, ← pow_mod_orderOf, hord]
    have hf : ∀ u v, f u = f v ↔ u⁻¹ * v ∈ H := fun u v => by
      rw [ConjClasses.mk_eq_mk_iff_isConj, h3]
      constructor
      · intro H1
        have h4 := H1.pow ((u⁻¹ : (ZMod h)ˣ) : ZMod h).val
        rw [← hmul, ← hmul, mul_inv_cancel, hone, mul_comm] at h4
        exact h4.symm
      · intro H1
        have h4 := H1.pow (u : ZMod h).val
        rw [← hmul, mul_comm, mul_inv_cancel_left] at h4
        exact h4.symm
    have hS : {C : ConjClasses W | ∃ c : RegOf W h, ConjClasses.mk c.1 = C} = Set.range f := by
      ext C; constructor
      · rintro ⟨⟨a, ⟨ξ, ha⟩, ho⟩, rfl⟩
        obtain ⟨u, hu⟩ := reg_class hI hD hc ((WellGen.regFor hW a ξ).mpr ha) ho
        exact ⟨u, ConjClasses.mk_eq_mk_iff_isConj.mpr hu⟩
      · rintro ⟨u, rfl⟩
        have h4 := reg_pow hc (u : ZMod h).val
        have h5 : IsPrimitiveRoot ((ze h)⁻¹ ^ (u : ZMod h).val) h := (ze_prim hh).inv.pow_of_coprime _ (ZMod.val_coe_unit_coprime u)
        exact ⟨⟨_, ⟨_, (WellGen.regFor hW _ _).mp h4⟩, regular_order h5 h4 hI⟩, rfl⟩
    have h4 : Nat.card (Set.range f) = H.index := by
      rw [Subgroup.index_eq_card]
      refine Nat.card_congr ((Setoid.quotientKerEquivRange f).symm.trans (Quotient.congrRight fun u v => ?_))
      rw [Setoid.ker_def, QuotientGroup.leftRel_apply]; exact hf u v
    rw [hS, ← Nat.card_coe_set_eq, h4]
    have h5 := H.card_mul_index
    rw [Nat.card_eq_fintype_card (α := (ZMod h)ˣ), ZMod.card_units_eq_totient, ← h2, mul_comm] at h5
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h5
  refine ⟨by rw [hset, ← Nat.card_coe_set_eq]; exact h2, hcl, fun m => ⟨Setoid.ker fun a : RegOf W h => ConjClasses.mk a.1, fun a b => ?_, ?_⟩⟩
  · obtain ⟨a, ⟨ξ, ha⟩, hao⟩ := a
    obtain ⟨b, ⟨ξ', hb⟩, hbo⟩ := b
    rw [Setoid.ker_def, ConjClasses.mk_eq_mk_iff_isConj]
    exact iso_iff hI hD m ((WellGen.regFor hW a ξ).mpr ha) hao ((WellGen.regFor hW b ξ').mpr hb) hbo
  · rw [Nat.card_congr (Setoid.quotientKerEquivRange _), ← hcl, Nat.card_coe_set_eq]; rfl

/-! ## Further statements of the section -/
/-- **Corollary roots:allroots**, first statement: with `c^u` in the place of `c` each primitive root of unity `ω_0^u` is good -/
theorem all_roots (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {c : W} (hc : IsRegEl c (ze h)⁻¹) (m : ℕ) {u : ℤ} (hu : IsCoprime u (((m + 1) * h : ℕ) : ℤ)) :
    BijAll h m (c ^ u) (om (m + 1) h ^ u) := by
  have hI := hW.toIsFinIrr
  have hh := duality_pos hI hD
  have hω : IsPrimitiveRoot (om (m + 1) h ^ u) ((m + 1) * h) := (om_prim hh m).zpow_of_gcd_eq_one u (Int.isCoprime_iff_gcd_eq_one.mp hu)
  have h1 : IsRegFor W (c ^ u) ((om (m + 1) h ^ u) ^ (m + 1))⁻¹ := by
    rw [om_zpow h hh, ← _root_.inv_zpow]; exact reg_zpow (inv_ne_zero ((ze_prim hh).ne_zero hh.ne')) ((WellGen.regFor hW c _).mpr hc) u
  exact fun θ hθ => parking_prim hI hh hD m hω h1 hθ

/-- `W` is real: in some basis of `V` all its matrices are real -/
def IsRealGroup (W : Subgroup (GL (Fin n) ℂ)) : Prop := ∃ P : (Matrix (Fin n) (Fin n) ℂ)ˣ, ∀ w : W, ∀ i j, ((P.val * mat w * (P⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).val) i j).im = 0

/-- the last sentence of Theorem roots:main: if `W` is real, (6) says that `u` is congruent modulo `h` to an exponent `d_i - 1` -/
theorem real_exponents (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {d ds : Fin n → ℕ} (hd : IsDegrees W d) (hds : IsCodegrees W ds) (hR : IsRealGroup W) (u : ℤ) :
    (∃ i, u ≡ (ds i : ℤ) + 1 [ZMOD (h : ℤ)]) ↔ ∃ i, u ≡ (d i : ℤ) - 1 [ZMOD (h : ℤ)] := by
  have hI := hW.toIsFinIrr
  have hh := duality_pos hI hD
  have hz := ze_prim hh
  have hz0 := hz.ne_zero hh.ne'
  obtain ⟨c, hc⟩ := reg_exists hI hD
  obtain ⟨f, hf⟩ := hd
  obtain ⟨f', d', θ, ds', hf', hθ', -⟩ := id hD
  have hθ := fields_change hf hf' hθ'
  let τ : ℂ ≃+* ℂ := starRingAut
  have hτ : ∀ x, τ x = (starRingEnd ℂ) x := fun _ => rfl
  have h1 : ∀ x ∈ QW W, τ x = x := fun x hx => by
    refine fix_adjoin ?_ hx
    rintro _ ⟨w, rfl⟩
    obtain ⟨P, hP⟩ := hR
    have h2 : (mat w).trace = (P.val * mat w * (P⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).val).trace := (Matrix.trace_units_conj P _).symm
    change τ (mat w).trace = (mat w).trace
    rw [h2, hτ, Complex.conj_eq_iff_im, Matrix.trace, Complex.im_sum]
    exact Finset.sum_eq_zero fun i _ => hP w i i
  have h2 : ∀ μ, IsEig c μ → IsEig c (τ μ) := fun μ hμ => by
    have e1 : (mat c).charpoly.map (τ : ℂ →+* ℂ) = (mat c).charpoly := by
      ext j; rw [Polynomial.coeff_map]; exact h1 _ (charpoly_mem hI hD hc j)
    have e2 := ((isEig_iff_root c _).mp hμ).map (f := (τ : ℂ →+* ℂ))
    rw [e1] at e2; exact (isEig_iff_root c _).mpr e2
  have h3 : τ (ze h) = (ze h)⁻¹ := by
    rw [hτ, Complex.inv_def, Complex.normSq_eq_norm_sq, hz.norm'_eq_one hh.ne']; simp
  have h4 : IsEig c (ze h ^ u)⁻¹ ↔ IsEig c (ze h ^ u) := by
    constructor
    · intro H; have := h2 _ H; rwa [map_inv₀, map_zpow₀, h3, _root_.inv_zpow, inv_inv] at this
    · intro H; have := h2 _ H; rwa [map_zpow₀, h3, _root_.inv_zpow] at this
  rw [← eig_iff_codeg hW hD hds hc, h4, isEig_iff_deg hI hh hf hθ hc]
  refine exists_congr fun i => ?_
  have h5 := deg_pos hW.finite hf hθ i
  rw [← zpow_natCast, ← div_eq_one_iff_eq (zpow_ne_zero _ hz0), ← zpow_sub₀ hz0, hz.zpow_eq_one_iff_dvd, Nat.cast_sub h5, Nat.cast_one, Int.modEq_iff_dvd, ← dvd_neg, neg_sub]

/-- **Corollary roots:galois (4)**: of the `φ(kh)` primitive roots of unity of order `kh`, exactly `φ(kh)/[ℚ_W : ℚ]` satisfy the conditions of the theorem for `c`, `k = m + 1` -/
theorem galois_four (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {c : W} (hc : IsRegEl c (ze h)⁻¹) (m : ℕ) :
    Set.ncard {ω : ℂ | IsPrimitiveRoot ω ((m + 1) * h) ∧ BijAll h m c ω} * finrank ℚ (QW W) = ((m + 1) * h).totient := by
  have hI := hW.toIsFinIrr
  have hh := duality_pos hI hD
  have : NeZero h := ⟨hh.ne'⟩
  have hN : 0 < (m + 1) * h := by positivity
  have : NeZero ((m + 1) * h) := ⟨hN.ne'⟩
  obtain ⟨-, ds, hds⟩ := exists_degrees hW
  obtain ⟨H, h1, -, h2, -⟩ := group_data hW hD hds ((WellGen.regFor hW c _).mpr hc)
  have hind : H.index = finrank ℚ (QW W) := by
    have h5 := H.card_mul_index
    rw [Nat.card_eq_fintype_card (α := (ZMod h)ˣ), ZMod.card_units_eq_totient, ← h2, mul_comm] at h5
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h5
  have hdvd : h ∣ (m + 1) * h := Dvd.intro_left _ rfl
  let K := H.comap (ZMod.unitsMap hdvd)
  have hω := om_prim hh m
  let g : (ZMod ((m + 1) * h))ˣ → ℂ := fun u => om (m + 1) h ^ (u : ZMod ((m + 1) * h)).val
  have hg : Function.Injective g := fun u v huv =>
    Units.ext (ZMod.val_injective _ (hω.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) huv))
  have hset : {ω : ℂ | IsPrimitiveRoot ω ((m + 1) * h) ∧ BijAll h m c ω} = g '' (K : Set (ZMod ((m + 1) * h))ˣ) := by
    have h3 : ∀ u : (ZMod ((m + 1) * h))ˣ, BijAll h m c (g u) ↔ u ∈ K := fun u => by
      have h4 := (roots_main hW hD hds hc m (u := (((u : ZMod ((m + 1) * h)).val : ℕ) : ℤ)) (Nat.isCoprime_iff_coprime.mpr (ZMod.val_coe_unit_coprime u))).out 1 6
      rw [zpow_natCast] at h4
      refine h4.trans ?_
      rw [Subgroup.mem_comap, h1]
      refine exists_congr fun i => ?_
      rw [← ZMod.intCast_eq_intCast_iff, ZMod.unitsMap_val]
      push_cast
      rw [ZMod.natCast_val]
    ext ω
    constructor
    · rintro ⟨h4, h5⟩
      obtain ⟨i, hi, hcop, rfl⟩ := hω.isPrimitiveRoot_iff.mp h4
      have h6 : g (ZMod.unitOfCoprime i hcop) = om (m + 1) h ^ i := by
        change om (m + 1) h ^ ((ZMod.unitOfCoprime i hcop : (ZMod ((m + 1) * h))ˣ) : ZMod ((m + 1) * h)).val = _
        rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hi]
      exact ⟨_, (h3 _).mp (by rw [h6]; exact h5), h6⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨hω.pow_of_coprime _ (ZMod.val_coe_unit_coprime u), (h3 u).mpr hu⟩
  rw [hset, Set.ncard_image_of_injective _ hg, ← Nat.card_coe_set_eq, ← hind, ← H.index_comap_of_surjective (ZMod.unitsMap_surjective hdvd)]
  have h5 := K.card_mul_index
  rw [Nat.card_eq_fintype_card (α := (ZMod ((m + 1) * h))ˣ), ZMod.card_units_eq_totient] at h5
  exact h5

end Galois

end ComplexParking
