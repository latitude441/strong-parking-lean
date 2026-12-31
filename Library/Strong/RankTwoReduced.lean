/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Strong.MonomialGroups

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Proposition 12.6 of "The Strong Parking Conjecture for reflection groups", the half that says that every system is reduced (k = 1, or k = 2 and d_1 does not divide h). The other half is in another file. The proof here compares with one known reduced system; the printed proof counts the zeros of a binary form.

Notation. de(x, u; f) = sum over k of u_k (d_k f)(x) is the derivative of a polynomial f at x in the direction u. EqMaps(W, D) is the space of the W-equivariant polynomial maps C^n -> C^n with coordinates that are homogeneous of degree D (or 0). A system is an element of this space with the only zero 0. RedSys(W, D) is the set of the systems T such that dT(x) u = u implies u = 0 at every fixed point x of T.

Forms. de_euler is Euler's identity: sum of x_k d_k f = D f for a form f of degree D. de_lin is the linearity of de in the direction. For a form f of degree D + 1, de(t x, u; f) = t^D de(x, u; f) (de_homog).
binary_zero: let f be a form of degree N > 0 in two variables, and phi(t) = f(t, 1). If phi has a root t, then (t, 1) is a zero. If phi has no root, it is a constant a, and then f(1, t) = t^N phi(1/t) = a t^N for t /= 0, so for all t; as N > 0, f(1, 0) = 0. (For phi = 0 each t is a root.)
prop_of_cross: if z /= 0 and y_0 z_1 = y_1 z_0, then y = c z with c = y_1/z_1 if z_0 = 0, and c = y_0/z_0 if z_0 /= 0.
fin2: a set with two elements has no third element.

red_line. Let T be reduced of degree N + 1, N > 0, T(v) = l v with l /= 0, and dT(v) u = l u. Take t with t^N = 1/l. Then T(t v) = t^(N+1) l v = t v, so t v is a fixed point, and dT(t v) u = t^N l u = u. So u = 0. (If v = 0, the same argument holds for the fixed point 0.)

The datum. W is a finite subgroup of GL_2(C), and D is a datum of the library for W: basic invariants p_1, p_2 of degrees d_1, d_2 with one index "last" of the largest degree h = d_last, and basic equivariant fields q_j of degree h + 1 - d_j with q_last = id. o is the other index, and 2 <= d_o < h.
two_sum: a sum over the two indices is the term of o plus the term of last.
inv_aeval: a polynomial in p_1, p_2 is an invariant of W, because p_j(w x) = p_j(x).

normal. Let M >= 1 and T in EqMaps(W, M h + 1). The fields q_j generate the equivariant maps over the invariants: T_s = a_o q_(o,s) + a_last q_(last,s) with polynomials a_j in p. Take the homogeneous component of degree M h + 1 on both sides. The component of a_o of degree M h + 1 - (h + 1 - d_o) = (M - 1) h + d_o is an invariant g, and the component of a_last of degree M h is an invariant f. So T_s = q_(o,s) g + x_s f.

one_mono. Suppose that d_o i + h j = N holds for (i, j) = (r, s) only. Let g be an invariant form of degree N. g is a polynomial in p_o and p_last; its component of degree N contains only monomials p_o^i p_last^j with d_o i + h j = N. So g = a p_o^r p_last^s.

all_red (the main step). Let M >= 1 and suppose that all invariant forms of degree (M - 1) h + d_o are multiples of one polynomial G. Let T be a system of degree M h + 1. The library has one reduced system T_0 of this degree (good). By normal, T = b G q_o + f x and T_0 = b_0 G q_o + f_0 x with numbers b, b_0. Here b /= 0: if b = 0, then T = f x, and the form f of positive degree M h has a zero x /= 0 (binary_zero), so T has a zero /= 0, a contradiction. In the same way b_0 /= 0. With a = b/b_0 and phi = f - a f_0 we have T = a T_0 + phi x.
Let v be a fixed point of T and dT(v) u = u. If v = 0, then dT(0) = 0 because the degree of the derivative is M h > 0, so u = 0. Let v /= 0. Then T_0(v) = l v with l = (1 - phi(v))/a, and l /= 0 because T_0 has no zero v /= 0. The derivative of T = a T_0 + phi x gives dT_0(v) u = l u - r v with r = de(v, u; phi)/a. By Euler dT_0(v) v = (M h + 1) l v. So for s = r/(M h l) the vector u' = u + s v satisfies dT_0(v) u' = l u'. By red_line, u' = 0, so u = -s v. Then dT(v) u = (M h + 1) u by Euler for T and T(v) = v. With dT(v) u = u this gives M h u = 0 and u = 0. So T is reduced.

red_half. Let M = 1, or M = 2 and d_o does not divide h. Put (r, s) = (1, M - 1). Then d_o i + h j = (M - 1) h + d_o has only the solution (i, j) = (1, M - 1). For M = 1: j = 0 gives i = 1, and j >= 1 is not possible because h > d_o. For M = 2: j = 0 gives d_o i = h + d_o, so d_o divides h, which is excluded; j = 1 gives i = 1; j >= 2 is not possible because 2 h > h + d_o. By one_mono the hypothesis of all_red holds with G = p_o p_last^(M-1). So every system is reduced.

=== STATEMENTS
* de_euler : For natural numbers n, D, a complex polynomial f in n variables that is homogeneous of degree D, and x in C^n: the sum over k of x_k (d_k f)(x) is D f(x).
  Reader verdict: FAITHFUL
* de_lin : For x, u, u' in C^n, a complex number s and a complex polynomial f in n variables: the derivative of f at x in the direction u + s u' is the derivative in the direction u plus s times the derivative in the direction u'.
  Reader verdict: FAITHFUL
* binary_zero : For N > 0 and a complex polynomial f in two variables that is homogeneous of degree N there is x in C^2 with x /= 0 and f(x) = 0. (f = 0 is allowed.)
  Reader verdict: FAITHFUL
* prop_of_cross : For y, z in C^2 with z /= 0 and y_0 z_1 - y_1 z_0 = 0 there is a complex number c with y = c z.
  Reader verdict: FAITHFUL
* fin2 : For o, l, x in the set {0, 1} with o /= l, it is not possible that x /= o and x /= l.
  Reader verdict: FAITHFUL
* red_line : Let W be a subgroup of GL_n(C), N > 0 and T a reduced system for W of degree N + 1 (equivariant, homogeneous of degree N + 1, only zero 0, and dT(x) u = u implies u = 0 at every fixed point x). Let v, u be in C^n and l /= 0 a complex number with T(v) = l v and dT(v) u = l u. Then u = 0.
  Reader verdict: FAITHFUL
* two_sum : Let W be a finite subgroup of GL_2(C), D a datum for W whose representation is the given one, and o an index in {0, 1} with o /= D.last. For every function F from {0, 1} to an additive commutative monoid, F(0) + F(1) = F(o) + F(D.last). (The hypothesis on the representation is not needed for the proof.)
  Reader verdict: FAITHFUL
* inv_aeval : Let W be a finite subgroup of GL_2(C) and D a datum for W whose representation is the given one, with basic invariants p_0, p_1. For every complex polynomial A in two variables the polynomial A(p_0, p_1) is W-invariant: its value at w x is its value at x for all w in W and x in C^2.
  Reader verdict: FAITHFUL
* normal : Let W, D, o be as in two_sum, with h = D.h, d_o the degree of the index o and q_o the basic field of the index o. Let M >= 1 and let T be an equivariant map of C^2 with coordinates that are homogeneous of degree M h + 1. Then there are W-invariant polynomials g and f, homogeneous of the degrees (M - 1) h + d_o and M h, with T_s = q_(o,s) g + X_s f for both coordinates s.
  Reader verdict: FAITHFUL
* one_mono : Let W, D, o be as in two_sum. Let N, r, s be natural numbers such that d_o i + h j = N implies i = r and j = s for all natural numbers i, j. Then every W-invariant polynomial g that is homogeneous of degree N is a complex multiple of p_o^r p_last^s. (It is not assumed that (r, s) is a solution.)
  Reader verdict: FAITHFUL
* red_half : Let W, D, o be as in two_sum. Let M = 1, or M = 2 and d_o does not divide h. Then every system T for W of degree M h + 1 (equivariant, homogeneous, only zero 0) is reduced: dT(x) u = u implies u = 0 at every point x with T(x) = x. (W is a finite subgroup of GL_2(C) that has a datum D of the library; M is the k of the print.)
  Reader verdict: FAITHFUL
-/

/-! # Rank two: the cases in which every system is reduced

-/

set_option linter.unusedSectionVars false

open MvPolynomial Matrix

namespace NONREAL

open ComplexParking (mat IsFinIrr IsCRG IsDuality IsDegrees IsEquiv VT IsInv hc hc_hom comp_mul comp_of_hom)

open PARKDEGEN (EqMaps IsSystem RedSys)

open NCL NCL.CRG

/-! ### forms -/
theorem de_homog {n D : ℕ} {f : MvPolynomial (Fin n) ℂ} (hf : f.IsHomogeneous (D + 1)) (t : ℂ) (x u : Fin n → ℂ) : de (t • x) u f = t ^ D * de x u f := by
  rw [de, de, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [NCL.Dat.hom_eval (by simpa using hf.pderiv (i := k)) t x]; ring

theorem de_euler {n D : ℕ} {f : MvPolynomial (Fin n) ℂ} (hf : f.IsHomogeneous D) (x : Fin n → ℂ) : de x x f = D * eval x f := by
  have := congrArg (eval x) hf.sum_X_mul_pderiv
  simp only [map_sum, map_mul, eval_X, nsmul_eq_mul, map_natCast] at this
  rw [de, ← this]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem de_lin {n : ℕ} (x u u' : Fin n → ℂ) (s : ℂ) (f : MvPolynomial (Fin n) ℂ) : de x (u + s • u') f = de x u f + s * de x u' f := by
  simp only [de, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun k _ => by ring

/-- a form of positive degree in two variables has a zero that is not `0` -/
theorem binary_zero {N : ℕ} (hN : 0 < N) {f : MvPolynomial (Fin 2) ℂ} (hf : f.IsHomogeneous N) : ∃ x : Fin 2 → ℂ, x ≠ 0 ∧ eval x f = 0 := by
  let φ : Polynomial ℂ := aeval ![Polynomial.X, 1] f
  let ψ : Polynomial ℂ := aeval ![1, Polynomial.X] f
  have hφ : ∀ t, φ.eval t = eval ![t, 1] f := fun t => by
    have : (Polynomial.evalRingHom t).comp (aeval ![Polynomial.X, 1] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial ℂ).toRingHom = eval ![t, 1] := by
      ext i
      · simp
      · fin_cases i <;> simp
    exact congrArg (fun F => F f) this
  have hψ : ∀ t, ψ.eval t = eval ![1, t] f := fun t => by
    have : (Polynomial.evalRingHom t).comp (aeval ![1, Polynomial.X] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial ℂ).toRingHom = eval ![1, t] := by
      ext i
      · simp
      · fin_cases i <;> simp
    exact congrArg (fun F => F f) this
  by_cases hd : φ.degree = 0
  · obtain ⟨c, hc⟩ : ∃ c, φ = Polynomial.C c := ⟨_, Polynomial.eq_C_of_degree_eq_zero hd⟩
    have h1 : ψ = Polynomial.C c * Polynomial.X ^ N := by
      refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono (s := {t : ℂ | t ≠ 0}) (fun t ht => ?_) (Set.finite_singleton (0 : ℂ)).infinite_compl)
      have e : (![1, t] : Fin 2 → ℂ) = t • ![t⁻¹, 1] := by
        ext i; fin_cases i
        · simp [mul_inv_cancel₀ (show t ≠ 0 from ht)]
        · simp
      show ψ.eval t = _
      rw [hψ, e, NCL.Dat.hom_eval hf, ← hφ, hc, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
    refine ⟨![1, 0], fun h => one_ne_zero (α := ℂ) (congrFun h 0), ?_⟩
    rw [← hψ, h1]; simp [hN.ne']
  · obtain ⟨t, ht⟩ := IsAlgClosed.exists_root φ hd
    exact ⟨![t, 1], fun h => one_ne_zero (α := ℂ) (congrFun h 1), by rw [← hφ]; exact ht⟩

/-- vectors of the plane with the determinant `0` are proportional -/
theorem prop_of_cross {y z : Fin 2 → ℂ} (hz : z ≠ 0) (h : y 0 * z 1 - y 1 * z 0 = 0) : ∃ c : ℂ, y = c • z := by
  by_cases h0 : z 0 = 0
  · have h1 : z 1 ≠ 0 := fun h1 => hz (funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩))
    refine ⟨y 1 / z 1, ?_⟩
    have h2 : y 0 = 0 := by rw [h0, mul_zero, sub_zero] at h; exact (mul_eq_zero.mp h).resolve_right h1
    ext i; fin_cases i
    · show y 0 = y 1 / z 1 * z 0
      rw [h2, h0, mul_zero]
    · show y 1 = y 1 / z 1 * z 1
      rw [div_mul_cancel₀ _ h1]
  · refine ⟨y 0 / z 0, ?_⟩
    ext i; fin_cases i
    · show y 0 = y 0 / z 0 * z 0
      rw [div_mul_cancel₀ _ h0]
    · show y 1 = y 0 / z 0 * z 1
      field_simp; linear_combination -h

theorem fin2 : ∀ {o l x : Fin 2}, o ≠ l → x ≠ o ∧ x ≠ l → False := by decide

/-! ### the eigenvalue of a line -/
/-- if `T(v) = l v`, `l ≠ 0`, and `l` is an eigenvalue of `dT(v)`, then `T` is not reduced -/
theorem red_line {n N : ℕ} {W : Subgroup (GL (Fin n) ℂ)} (hN : 0 < N) (T : EqMaps W (N + 1)) (hT : T ∈ RedSys W (N + 1)) {v u : Fin n → ℂ} {l : ℂ} (hl : l ≠ 0)
    (hv : ∀ i, eval v (T.1 i) = l * v i) (hu : ∀ i, de v u (T.1 i) = l * u i) : u = 0 := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq l⁻¹ hN
  have ht1 : t ^ N * l = 1 := by rw [ht, inv_mul_cancel₀ hl]
  refine hT.2 (t • v) (fun i => ?_) u ?_
  · rw [NCL.Dat.hom_eval (T.2.1 i), hv, pow_succ, Pi.smul_apply, smul_eq_mul]; linear_combination t * v i * ht1
  · rw [jac_de]; funext i
    rw [de_homog (T.2.1 i), hu]; linear_combination u i * ht1

section data

variable {W : Subgroup (GL (Fin 2) ℂ)} [Fintype W] (D : CDat (Fin 2) W) (hR : ∀ w, D.R w = mat w) {o : Fin 2} (ho : o ≠ D.last)

include hR ho

theorem two_sum {M : Type*} [AddCommMonoid M] (F : Fin 2 → M) : ∑ j, F j = F o + F D.last :=
  Fintype.sum_eq_add o D.last ho fun x hx => (fin2 ho hx).elim

omit ho in
theorem inv_aeval (A : MvPolynomial (Fin 2) ℂ) : IsInv W (aeval D.p A) := fun w x => by
  rw [NCL.eval_aeval, NCL.eval_aeval]
  refine congrArg (fun y => eval y A) (_root_.funext fun j => ?_)
  have := D.inv w x j
  rwa [show D.ρ w = mat w from hR w] at this

/-- **normal form**: each equivariant map of degree `Mh + 1` is `g q_o + f E`, `E` the Euler field -/
theorem normal {M : ℕ} (hM : 1 ≤ M) {T : Fin 2 → MvPolynomial (Fin 2) ℂ} (hT : T ∈ EqMaps W (M * D.h + 1)) :
    ∃ g f, IsInv W g ∧ IsInv W f ∧ g.IsHomogeneous ((M - 1) * D.h + D.d o) ∧ f.IsHomogeneous (M * D.h) ∧ ∀ s, T s = D.q o s * g + X s * f := by
  obtain ⟨a, ha⟩ := D.qgen T fun w x => by rw [show D.ρ w = mat w from hR w]; exact hT.2 w x
  have h1 := D.d_lt o ho
  have h2 : (M - 1) * D.h + D.h = M * D.h := by rw [← Nat.succ_mul]; congr 1; omega
  refine ⟨hc (M * D.h + 1) (D.h + 1 - D.d o) (aeval D.p (a o)), hc (M * D.h + 1) 1 (aeval D.p (a D.last)), (inv_aeval D hR _).hc _ _, (inv_aeval D hR _).hc _ _, ?_, ?_, fun s => ?_⟩
  · have := hc_hom (M * D.h + 1) (D.h + 1 - D.d o) (aeval D.p (a o))
    rwa [show M * D.h + 1 - (D.h + 1 - D.d o) = (M - 1) * D.h + D.d o by omega] at this
  · exact hc_hom _ _ _
  · have h3 : homogeneousComponent (M * D.h + 1) (T s) = T s := by rw [comp_of_hom (hT.1 s), ite_eq_left rfl]
    have h4 := D.qhom D.last s
    rw [D.d_last, show D.h + 1 - D.h = 1 by omega] at h4
    rw [← h3, ha s, two_sum D hR ho, map_add, mul_comm (aeval D.p (a o)), comp_mul (D.qhom o s), mul_comm (aeval D.p (a D.last)), comp_mul h4, D.q_last]

/-- the invariants of degree `N` are the multiples of one monomial, if the equation of the degrees has one solution only -/
theorem one_mono {N r s : ℕ} (hN : ∀ i j, D.d o * i + D.h * j = N → i = r ∧ j = s) {g : MvPolynomial (Fin 2) ℂ} (hg : IsInv W g) (hh : g.IsHomogeneous N) :
    ∃ c : ℂ, g = C c * (D.p o ^ r * D.p D.last ^ s) := by
  classical
  obtain ⟨A, hA⟩ := D.gen g fun w x => by rw [show D.ρ w = mat w from hR w]; exact hg w x
  have hp : ∀ m : Fin 2 →₀ ℕ, (m.prod fun i k => D.p i ^ k) = D.p o ^ m o * D.p D.last ^ m D.last := fun m => by
    rw [Finsupp.prod_fintype _ _ fun i => pow_zero _]
    exact Fintype.prod_eq_mul o D.last ho fun x hx => (fin2 ho hx).elim
  have hph : ∀ m : Fin 2 →₀ ℕ, (D.p o ^ m o * D.p D.last ^ m D.last).IsHomogeneous (D.d o * m o + D.h * m D.last) := fun m => by
    have h1 := ((D.hom o).pow (m o)).mul ((D.hom D.last).pow (m D.last))
    rwa [D.d_last] at h1
  refine ⟨∑ m ∈ A.support, if D.d o * m o + D.h * m D.last = N then A.coeff m else 0, ?_⟩
  have h1 : g = homogeneousComponent N (aeval D.p A) := by rw [← hA, comp_of_hom hh, ite_eq_left rfl]
  have h0 : aeval D.p A = ∑ m ∈ A.support, C (A.coeff m) * (D.p o ^ m o * D.p D.last ^ m D.last) := by
    conv_lhs => rw [A.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [aeval_monomial, hp, algebraMap_eq]
  rw [h1, h0, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [homogeneousComponent_C_mul, comp_of_hom (hph m)]
  by_cases h2 : D.d o * m o + D.h * m D.last = N
  · obtain ⟨h3, h4⟩ := hN _ _ h2
    rw [ite_eq_left h2.symm, ite_eq_left h2, h3, h4]
  · rw [ite_eq_right (Ne.symm h2), ite_eq_right h2]; simp

/-- **the reduced half**: if the invariants of degree `(M-1)h + d_1` are the multiples of one of them, each system is reduced -/
theorem all_red {M : ℕ} (hM : 1 ≤ M) (G : MvPolynomial (Fin 2) ℂ)
    (hG : ∀ g, IsInv W g → g.IsHomogeneous ((M - 1) * D.h + D.d o) → ∃ c : ℂ, g = C c * G) (T : EqMaps W (M * D.h + 1)) (hT : IsSystem W (M * D.h + 1) T.1) :
    T ∈ RedSys W (M * D.h + 1) := by
  have hh : 0 < M * D.h := Nat.mul_pos hM D.h_pos
  have hgood := ComplexParking.Sieve.good D hR hM
  let T0 : EqMaps W (M * D.h + 1) := ⟨D.Tp M, hgood.hom, hgood.equiv⟩
  have hT0 : T0 ∈ RedSys W (M * D.h + 1) := (PARKDEGEN.mem_redSys T0).mpr hgood
  obtain ⟨g, f, hg, -, hg1, hf1, e⟩ := normal D hR ho hM T.2
  obtain ⟨g0, f0, hg0, -, hg01, hf01, e0⟩ := normal D hR ho hM T0.2
  obtain ⟨c, rfl⟩ := hG g hg hg1
  obtain ⟨c0, rfl⟩ := hG g0 hg0 hg01
  have nz : ∀ {S : EqMaps W (M * D.h + 1)} {b : ℂ} {F : MvPolynomial (Fin 2) ℂ}, IsSystem W (M * D.h + 1) S.1 → F.IsHomogeneous (M * D.h) →
      (∀ s, S.1 s = D.q o s * (C b * G) + X s * F) → b ≠ 0 := by
    rintro S b F hS hF hE rfl
    obtain ⟨x, hx, hx0⟩ := binary_zero hh hF
    exact hx (hS.2 x fun i => by rw [hE, map_add, map_mul, map_mul, map_mul, hx0]; simp)
  have hc0 : c ≠ 0 := nz hT hf1 e
  have hc00 : c0 ≠ 0 := nz hT0.1 hf01 e0
  set a : ℂ := c / c0 with ha
  have ha0 : a ≠ 0 := div_ne_zero hc0 hc00
  set φ : MvPolynomial (Fin 2) ℂ := f + C (-a) * f0 with hφ
  have E : ∀ s, T.1 s = C a * T0.1 s + X s * φ := fun s => by
    rw [e, e0, hφ]
    have : (C c : MvPolynomial (Fin 2) ℂ) = C a * C c0 := by rw [← C_mul, ha, div_mul_cancel₀ _ hc00]
    rw [this, C_neg]; ring
  refine ⟨hT, fun v hv u hu => ?_⟩
  rw [jac_de] at hu
  have hu1 : ∀ i, de v u (T.1 i) = u i := fun i => congrFun hu i
  have hv1 : ∀ i, eval v (T.1 i) = v i := hv
  by_cases hv0 : v = 0
  · subst hv0
    funext i
    have := de_homog (T.2.1 i) 0 0 u
    rw [zero_pow hh.ne', zero_mul, smul_zero] at this
    rw [← hu1, this]; rfl
  set l : ℂ := (1 - eval v φ) / a with hl
  have hT0v : ∀ i, eval v (T0.1 i) = l * v i := fun i => by
    have := hv1 i
    rw [E, map_add, map_mul, map_mul, eval_C, eval_X] at this
    rw [hl]; field_simp; linear_combination this
  have hl0 : l ≠ 0 := fun h => hv0 (hT0.1.2 v fun i => by rw [hT0v, h, zero_mul])
  have hT0u : ∀ i, de v u (T0.1 i) = l * u i - de v u φ / a * v i := fun i => by
    have := hu1 i
    rw [E, NCL.de_add, NCL.de_mul, NCL.de_mul, NCL.de_C, eval_C, eval_X, de_X] at this
    rw [hl]; field_simp; linear_combination this
  have hN0 : ((M * D.h : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  set s : ℂ := de v u φ / a / ((M * D.h : ℕ) * l) with hs
  have hs1 : s * ((M * D.h : ℕ) * l) = de v u φ / a := div_mul_cancel₀ _ (mul_ne_zero hN0 hl0)
  have h1 : u + s • v = 0 := red_line hh T0 hT0 hl0 hT0v fun i => by
    rw [de_lin, hT0u, de_euler (T0.2.1 i), hT0v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast at hs1 ⊢
    linear_combination v i * hs1
  have h2 : ∀ i, de v u (T.1 i) = -s * ((M * D.h + 1 : ℕ) * v i) := fun i => by
    rw [eq_neg_of_add_eq_zero_left h1]
    have := de_lin v 0 v (-s) (T.1 i)
    rw [zero_add, neg_smul] at this
    rw [this, de_euler (T.2.1 i), hv1]; simp [de]
  funext i
  have h3 : u i = -s * v i := by have := congrFun h1 i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this; linear_combination this
  have h4 := (hu1 i).symm.trans (h2 i)
  have h5 : ((M * D.h : ℕ) : ℂ) * u i = 0 := by push_cast at h4 ⊢; linear_combination (-(1:ℂ)) * h4 + ((M : ℂ) * D.h + 1) * h3
  exact (mul_eq_zero.mp h5).resolve_left hN0

/-- the numbers for `M = 1`, and for `M = 2` if `d_1` does not divide `h` -/
theorem red_half {M : ℕ} (h : M = 1 ∨ M = 2 ∧ ¬ D.d o ∣ D.h) (T : EqMaps W (M * D.h + 1)) (hT : IsSystem W (M * D.h + 1) T.1) : T ∈ RedSys W (M * D.h + 1) := by
  have h1 := D.d_lt o ho
  have h2 := D.d_ge o
  have hM : 1 ≤ M := by omega
  refine all_red D hR ho hM (D.p o ^ 1 * D.p D.last ^ (M - 1)) (fun g hg hh => one_mono D hR ho (fun i j hij => ?_) hg hh) T hT
  rcases h with rfl | ⟨rfl, hd⟩
  · rcases j with _ | j
    · refine ⟨?_, rfl⟩
      simp only [mul_zero, add_zero, Nat.sub_self, zero_mul, zero_add] at hij
      exact Nat.mul_left_cancel (show 0 < D.d o by omega) (hij.trans (mul_one _).symm)
    · exfalso; rw [Nat.mul_succ] at hij; simp only [Nat.sub_self, zero_mul, zero_add] at hij; omega
  · rcases j with _ | _ | j
    · exfalso; refine hd ?_
      have h3 : D.d o ∣ (2 - 1) * D.h + D.d o := ⟨i, by rw [← hij]; ring⟩
      have h4 := (Nat.dvd_add_left (dvd_refl _)).mp h3
      simpa using h4
    · refine ⟨?_, rfl⟩
      have h3 : D.d o * i = D.d o := by simp at hij; omega
      exact Nat.mul_left_cancel (show 0 < D.d o by omega) (h3.trans (mul_one _).symm)
    · exfalso
      have h3 : D.h * (j + 1 + 1) = D.h * j + 2 * D.h := by ring
      rw [h3] at hij
      omega

end data

end NONREAL
