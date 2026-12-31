/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Bundle.TypeOfZero

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Lemma 6.2 and Lemma 6.4, The Strong Parking Conjecture for reflection groups.

Objects. Z is a finite subset of C, p : Y -> C \ Z is a universal covering, and Pi is its deck group. j is a fixed continuous lift of w -> e^w over the part of C \ Z outside the smallest disc around 0 that contains Z; the point j(w) with w = log R + i phi is the point (R, phi) of the paper. delta_infinity is the deck transformation with delta_infinity j(w) = j(w + 2 pi i). A function g on Y is holomorphic at y (HolAt) if g(y') = F(p(y')) for y' near y, where F is analytic at p(y). For a finite group Gamma in GL_n(C) and a homomorphism rho : Pi -> Gamma, a rho-function on an open set O (IsRF) is a function g : Y -> C^n that is holomorphic at the points over O with g(delta y) = rho(delta) g(y) there. It is bounded near z (BddNear) if one constant bounds |w g(y)| for all w in Gamma and all y over a punctured neighbourhood of z. For the main part of the proof the group is given by a matrix representation D : G -> GL_n(C) of a finite group G (IsEqv, Bdd); rpG is the representation of Gamma by its own matrices.

Part A. Functions on Y.
HolAt.eval, HolAt.sub: a polynomial of a holomorphic function and a difference of two holomorphic functions are holomorphic, because compositions and differences of analytic functions are analytic. HolAt.lft: if l is a continuous lift of a function q on an open set and q is analytic at u, then g(l(u')) = F(q(u')) near u, so g o l is analytic at u.
ydesc: let G : Y -> C be holomorphic, invariant under Pi, and bounded near every z in Z. Two points of Y over the same t differ by a deck transformation, so G(y) = Phi(p(y)) for a function Phi on C \ Z. Phi is holomorphic, because p is a local homeomorphism and G is locally F o p. Phi is bounded near every point of Z, so by Riemann's theorem on removable singularities it extends to an entire function.
act_bd: a finite group acts with a common bound: |D(g) x| <= K |x| for one K > 0. Take the sum of the operator norms plus 1.
inv_desc: let q be an invariant polynomial and let g be a rho-function that is bounded near Z. Then q(g(y)) is holomorphic, invariant and bounded near Z (a polynomial is bounded on a ball). By ydesc it is an entire function of p(y).

Part B. Lemma 6.2(1) (zero_one). Let g be a rho-function that is bounded near Z, with g(y) -> 0 for p(y) -> infinity, uniformly in the points y over t. Fix a coordinate s and a number T. The polynomial q_T(x) = product over a in G of (T - (D(a) x)_s) is invariant. By inv_desc, q_T(g(y)) = Phi(p(y)) with Phi entire. For t -> infinity it tends to q_T(0) = T^|G|. By Liouville's theorem q_T(g(y)) = T^|G| for all y and T. Put T = g(y)_s. The factor for a = 1 is 0, so g(y)_s^|G| = 0 and g(y)_s = 0.

Part C. The expansion at infinity.
per_int: a function on a right half plane with the period 2 pi i has the same value at w and at w + 2 pi i m for every integer m; use induction for m >= 0 and apply this at w - 2 pi i k for m = -k.
cusp: a holomorphic function on Re w > R_0 with the period 2 pi i that is bounded on the strip 0 <= Im w <= 2 pi is Psi(e^(-w)) with Psi analytic at 0. It is a holomorphic function of q = e^(-w) in a punctured disc, it is bounded by periodicity, and the singularity at q = 0 is removable.
Let the columns of the invertible matrix C be eigenvectors of D(rho(delta_infinity)) with the eigenvalues e^(2 pi i b_k), b_k real, and let crd(x) = C^(-1) x be the coordinates in this basis. crd_eq: C crd(x) = x. crd_act: the action of delta_infinity multiplies the coordinate k by e^(2 pi i b_k).
inf_form: if |crd(g(j(w)))_k| <= K e^(b_k Re w) on the strip 0 <= Im w <= 2 pi, Re w > R_1, then crd(g(j(w)))_k = e^(b_k w) P(e^(-w)) with P analytic at 0. Indeed e^(-b_k w) crd(g(j(w)))_k has the period 2 pi i, is holomorphic, and is bounded by K on the strip. Apply cusp.
inf_small: if g(j(w)) -> 0 for Re w -> infinity (uniformly in Im w), then g is small at all points over large t: such a point is delta j(log t) for some delta, and |rho(delta) x| <= K |x|.

Part D. Lemma 6.2(2) (zero_two). Let the exponents b_k of rho(delta_infinity) satisfy 1/h <= b_k < 1, and for every eps > 0 let |g(j(w))| <= eps e^(Re w/h) on the strip 0 <= Im w <= 2 pi for Re w large. As b_k >= 1/h, inf_form applies: crd(g(j(w)))_k = e^(b_k w) P(e^(-w)). Suppose P(0) != 0. On the real axis the left side has absolute value at most (|P(0)|/2) e^(x/h) <= (|P(0)|/2) e^(b_k x) for large x, and the right side has a larger absolute value than (|P(0)|/2) e^(b_k x). This is a contradiction, so P(0) = 0 and P(u) = u Q(u) with Q continuous at 0. So crd(g(j(w)))_k = e^((b_k - 1) w) Q(e^(-w)) -> 0, because b_k < 1. So g(j(w)) -> 0. By inf_small and zero_one, g = 0.

Part E. The angles of c^(-1) (inv_ang). Let c in W and v satisfy c v = e^(-2 pi i/h) v and pi(v) = e_n. The vector v is regular, so only w = 1 fixes it. As c^h v = v, c^h = 1. Let y be an eigenvector of c^(-1) with the eigenvalue e^(2 pi i t), 0 <= t < 1. Then e^(2 pi i h t) = 1, so h t is an integer m. If t = 0, then c y = y with y != 0, which is impossible because rk(1 - c) = n (lemma_monodromy_four). So m >= 1 and t >= 1/h.

Part F. The printed lemmas.
rpG_act, rpG_R: the representation rpG(Gamma) acts by the matrices of Gamma; both hold by definition. IsRF.toEqv, bdd_of: a rho-function on C \ Z that is bounded near Z in the sense of the orbits satisfies the hypotheses of Parts B and D; use w = 1 in the bound.
lemma_zero: part (1) is zero_one. For part (2), diagonalize the matrix rho(delta_infinity) = c^(-1), which has finite order, with exponents in [0,1). By inv_ang the exponents are in [1/h, 1). Apply zero_two.
xs_bdd: a function x with pi(x(y)) = s + p(y) e_n is bounded near every point z, because pi is proper and s + t e_n is bounded for t near z.
lemma_inj: let all roots of s and s' be in Z and let rho = rho_s = rho_(s') be the homomorphism of the functions x_s and x_(s'). By xs_rho the two functions are unique and holomorphic, and rho(delta_infinity) = c^(-1). The difference g = x_s - x_(s') is a rho-function that is bounded near Z. As e^(-w/h) x_s(j(w)) and e^(-w/h) x_(s')(j(w)) both tend to v, |g(j(w))| <= eps e^(Re w/h) for Re w large. By inv_ang and zero_two, g = 0. So s + p(y) e_n = pi(x_s(y)) = pi(x_(s')(y)) = s' + p(y) e_n, and s = s'.

=== STATEMENTS
* HolAt.eval : If g : Y -> C^n is holomorphic at y (that is, g = F o p near y with F analytic at p(y)) and q is a polynomial in n variables over C, then y' -> q(g(y')) is holomorphic at y. Here p : Y -> C \ Z is any map from a topological space Y.
  Reader verdict: FAITHFUL
* HolAt.sub : If g, g' : Y -> C^n are holomorphic at y, then g - g' is holomorphic at y.
  Reader verdict: FAITHFUL
* HolAt.lft : Let E be a complex normed space, g : Y -> E, Omega an open subset of C, u in Omega, q : C -> C analytic at u, and l : C -> Y continuous on Omega with p(l(u')) = q(u') for u' in Omega. If g is holomorphic at l(u), then u' -> g(l(u')) is analytic at u.
  Reader verdict: FAITHFUL
* ydesc : Let p : Y -> C \ Z be a universal covering and G : Y -> C holomorphic at every point, with G(delta y) = G(y) for every deck transformation delta and every y. For every z in Z let there be a constant C such that |G(y)| <= C for all t != z near z and all y over t. Then there is an entire function Phi with G(y) = Phi(p(y)) for all y.
  Reader verdict: FAITHFUL
* act_bd : For a representation D of a finite group G by n x n complex matrices there is K > 0 with |D(g) x| <= K |x| for all g in G and x in C^n.
  Reader verdict: FAITHFUL
* inv_desc : Let p be a universal covering of C \ Z, D a matrix representation of a finite group G on C^n, rho a homomorphism from the deck group to G, and g : Y -> C^n holomorphic at every point with g(delta y) = D(rho(delta)) g(y), bounded near every point of Z (one bound for all points over a punctured neighbourhood). Let q be a polynomial with q(D(w) x) = q(x) for all w in G and x. Then there is an entire function Phi with q(g(y)) = Phi(p(y)) for all y.
  Reader verdict: FAITHFUL
* zero_one : With p, D, rho and g as in inv_desc: if for every eps > 0 there is a neighbourhood of infinity in C such that |g(y)| < eps for all y over it, then g(y) = 0 for every y.
  Reader verdict: FAITHFUL
* per_int : Let psi be a function on C with values in any type and R0 a real number with psi(w + 2 pi i) = psi(w) for all w with Re w > R0. Then psi(w + m * 2 pi i) = psi(w) for every integer m and every w with Re w > R0.
  Reader verdict: FAITHFUL
* crd_eq : If the determinant of the n x n complex matrix C is a unit, then C (C^(-1) x) = x for every x in C^n (crd C x is defined as C^(-1) x).
  Reader verdict: FAITHFUL
* inf_form : Let p be a universal covering of C \ Z with the lift j at infinity and the deck transformation delta_infinity, D a representation of a finite group G, rho a homomorphism from the deck group to G, and g : Y -> C^n. Let R1, K be real numbers such that every w with Re w > R1 is in the domain of j, g is holomorphic at j(w), and g(delta_infinity j(w)) = D(rho(delta_infinity)) g(j(w)). Let C be a matrix with unit determinant and b_1, ..., b_n real with D(rho(delta_infinity)) C = C diag(e^(2 pi i b_k)). Let k be an index with |(C^(-1) g(j(w)))_k| <= K e^(b_k Re w) for all w with Re w > R1 and 0 <= Im w <= 2 pi. Then there is a function P analytic at 0 with (C^(-1) g(j(w)))_k = e^(b_k w) P(e^(-w)) for all w with Re w > R1.
  Reader verdict: FAITHFUL
* inf_small : Let p be a universal covering of C \ Z with the lift j at infinity, D a representation of a finite group G, rho a homomorphism from the deck group to G, and g : Y -> C^n with g(delta y) = D(rho(delta)) g(y) for all delta and y. If g(j(w)) tends to 0 for Re w -> infinity (uniformly in Im w), then for every eps > 0 there is a neighbourhood of infinity in C such that |g(y)| < eps for all y over it.
  Reader verdict: FAITHFUL
* zero_two : Let p be a universal covering of C \ Z with the lift j at infinity and the deck transformation delta_infinity, and let D, G, rho, g be as in inv_desc (g holomorphic, equivariant, bounded near Z). Let h be a natural number, C a matrix with unit determinant and t_1, ..., t_n real with D(rho(delta_infinity)) C = C diag(e^(2 pi i t_k)) and 1/h <= t_k < 1 for every k (h = 0 is allowed, with the convention 1/0 = 0). If for every eps > 0 there is R1 with |g(j(w))| <= eps e^(Re w/h) for all w with Re w > R1 and 0 <= Im w <= 2 pi, then g(y) = 0 for every y.
  Reader verdict: FAITHFUL
* rpG_act : For a finite subgroup Gamma of GL_n(C), w in Gamma and x in C^n, the action of w on x in the representation rpG(Gamma) is the product of the matrix w and x.
  Reader verdict: FAITHFUL
* rpG_R : For a finite subgroup Gamma of GL_n(C) and w in Gamma, the matrix of w in the representation rpG(Gamma) is the matrix w.
  Reader verdict: FAITHFUL
* IsRF.toEqv : Let Gamma be a finite subgroup of GL_n(C) and rho a homomorphism from the deck group of p to Gamma. If g is a rho-function on the set of all t not in Z, then g is holomorphic at every point of Y and g(delta y) = rho(delta) g(y) for all delta and y, that is, g satisfies the condition IsEqv for the representation rpG(Gamma).
  Reader verdict: FAITHFUL
* bdd_of : If g : Y -> C^n is bounded near every z in Z in the sense that for some C and all t != z near z, all y over t and all w in Gamma, |w g(y)| <= C, then for every z in Z there is C with |g(y)| <= C for all t != z near z and all y over t. Gamma is any subgroup of GL_n(C).
  Reader verdict: FAITHFUL
* inv_ang : Let W, f, d, theta, ds, last, h be a setting (W a nontrivial finite irreducible complex reflection group with basic invariants f of weakly increasing degrees d and basic fields theta of codegrees ds, h = d(last), d_i + ds_i = h). Let c in W and v satisfy c v = e^(-2 pi i/h) v and pi(v) = e_last. Let C be a matrix with unit determinant and t_1, ..., t_n real numbers with 0 <= t_k < 1 and c^(-1) C = C diag(e^(2 pi i t_k)). Then 1/h <= t_k for every k.
  Reader verdict: FAITHFUL
* lemma_zero : Let p : Y -> C \ Z be a universal covering for a finite set Z (Z may be empty), Gamma a finite subgroup of GL_n(C), rho a homomorphism from the deck group to Gamma, and g a rho-function on C \ Z that is bounded near every point of Z. (1) If for every eps > 0 there is a neighbourhood of infinity such that |w g(y)| < eps for all w in Gamma and all y over it, then g = 0. (2) For every setting W, f, d, theta, ds, last, h in the same dimension n, every c in W and v with c v = e^(-2 pi i/h) v and pi(v) = e_last, every lift j at infinity and its deck transformation delta_infinity: if rho(delta_infinity) = c^(-1) in GL_n(C), and for every eps > 0 there is R1 with |g(j(w))| <= eps e^(Re w/h) for all w with Re w > R1 and 0 <= Im w <= 2 pi, then g = 0. The group W need not be Gamma.
  Reader verdict: FAITHFUL
* lemma_inj : Let W, f, d, theta, ds, last, h be a setting, c in W and v with c v = e^(-2 pi i/h) v and pi(v) = e_last, p a universal covering of C \ Z for a finite set Z, and j a lift at infinity. Let s, s' be points of C^n with all roots in Z, and let rho be a homomorphism from the deck group to W. Assume that rho is the homomorphism of s and also of s': for s there is a continuous x : Y -> C^n with pi(x(y)) = s + p(y) e_last, with e^(-w/h) x(j(w)) -> v for Re w -> infinity, and with x(delta y) = rho(delta) x(y) for all delta and y, and the same holds for s'. Then s = s'.
  Reader verdict: FAITHFUL
-/

/-! # Zeros and bounded sections

-/

set_option linter.unusedSectionVars false

set_option linter.style.haveILetI false

set_option linter.deprecated false

set_option autoImplicit false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder

namespace ComplexParking

namespace Printed

open NCL NCL.CRG NCL.CRG.Rp ComplexParking.WellGen

open NCL.CRG.CDat

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}

variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}

variable {Z : Finset ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Bs Z} {j : ℂ → Y}

/-! ## holomorphic functions on the covering -/
theorem HolAt.eval {g : Y → Fin n → ℂ} {y : Y} (hg : HolAt p g y) (q : MvPolynomial (Fin n) ℂ) : HolAt p (fun y => eval (g y) q) y := by
  obtain ⟨F, h1, h2⟩ := hg
  refine ⟨fun t => MvPolynomial.eval (F t) q, ?_, h2.mono fun y' hy' => by beta_reduce; rw [hy']⟩
  have hd : AnalyticAt ℂ (fun x : Fin n → ℂ => MvPolynomial.eval x q) (F (p y)) := AnalyticOnNhd.eval_continuousLinearMap (𝕜 := ℂ) (ContinuousLinearMap.id ℂ (Fin n → ℂ)) q _ trivial
  exact hd.comp h1

theorem HolAt.sub {g g' : Y → Fin n → ℂ} {y : Y} (hg : HolAt p g y) (hg' : HolAt p g' y) : HolAt p (fun y => g y - g' y) y := by
  obtain ⟨F, h1, h2⟩ := hg
  obtain ⟨F', h1', h2'⟩ := hg'
  exact ⟨fun t => F t - F' t, h1.sub h1', by filter_upwards [h2, h2'] with y' e e'; rw [e, e']⟩

/-- a holomorphic function along a holomorphic lift -/
theorem HolAt.lft {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : Y → E} {Ω : Set ℂ} {q : ℂ → ℂ} {l : ℂ → Y} (hl : Lft p Ω q l) (ho : IsOpen Ω) {u : ℂ} (hu : u ∈ Ω) (hq : AnalyticAt ℂ q u) (hg : HolAt p g (l u)) : AnalyticAt ℂ (fun u => g (l u)) u := by
  obtain ⟨F, h1, h2⟩ := hg
  rw [hl.2 u hu] at h1
  refine (AnalyticAt.comp (g := F) h1 hq).congr ?_
  filter_upwards [(hl.1.continuousAt (ho.mem_nhds hu)).eventually h2, ho.mem_nhds hu] with u' e1 e2
  rw [e1, hl.2 u' e2]; rfl

/-- a deck-invariant holomorphic function that is bounded near `Z` is an entire function of `t` -/
theorem ydesc (H : IsUCov Z p) {G : Y → ℂ} (hG : ∀ y, HolAt p G y) (hδ : ∀ (δ : deck p) y, G (δ • y) = G y)
    (hb : ∀ z ∈ Z, ∃ C, ∀ᶠ t in 𝓝[≠] z, ∀ y, (p y : ℂ) = t → ‖G y‖ ≤ C) : ∃ Φ : ℂ → ℂ, Differentiable ℂ Φ ∧ ∀ y, G y = Φ (p y) := by
  classical
  let φ : ℂ → ℂ := fun t => if ht : t ∉ Z then G (H.surj ⟨t, ht⟩).choose else 0
  have hφ : ∀ y, φ (p y) = G y := fun y => by
    have h1 : φ (p y) = G (H.surj ⟨p y, (p y).2⟩).choose := dif_pos (p y).2
    obtain ⟨δ, h2⟩ := H.trans (y := y) (y' := (H.surj ⟨p y, (p y).2⟩).choose) (H.surj ⟨p y, (p y).2⟩).choose_spec.symm
    rw [h1, ← h2, hδ]
  have hφd : ∀ t ∉ Z, DifferentiableAt ℂ φ t := fun t ht => by
    obtain ⟨y, hy⟩ := H.surj ⟨t, ht⟩
    obtain rfl : (p y : ℂ) = t := congrArg Subtype.val hy
    obtain ⟨F, h1, h2⟩ := hG y
    refine h1.differentiableAt.congr_of_eventuallyEq ?_
    obtain ⟨U, hU, hUo, hyU⟩ := mem_nhds_iff.mp h2
    have h3 : IsOpen (Subtype.val '' (p '' U)) := (bs_open Z).isOpenMap_subtype_val _ (H.cov.isLocalHomeomorph.isOpenMap U hUo)
    filter_upwards [h3.mem_nhds ⟨p y, ⟨y, hyU, rfl⟩, rfl⟩] with t' ht'
    obtain ⟨-, ⟨y', hy', rfl⟩, rfl⟩ := ht'
    rw [hφ]; exact hU hy'
  let Φ : ℂ → ℂ := fun t => if t ∈ Z then limUnder (𝓝[≠] t) φ else φ t
  refine ⟨Φ, fun t => ?_, fun y => by rw [← hφ]; exact (if_neg (p y).2).symm⟩
  by_cases ht : t ∈ Z
  · obtain ⟨r, hr, hr'⟩ := loop_rad Z t
    obtain ⟨C, hC⟩ := hb t ht
    obtain ⟨r2, hr2, hC'⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp hC)
    have hZ : ∀ u ∈ Metric.ball t (min r r2) \ {t}, u ∉ Z := fun u hu hu' => by
      have h1 := hr' u hu' hu.2
      have h2 := Metric.mem_ball.mp hu.1
      rw [dist_eq_norm] at h2; exact absurd (h2.trans_le (min_le_left _ _)) (not_lt.mpr h1.le)
    have hs : Metric.ball t (min r r2) ∈ 𝓝 t := Metric.ball_mem_nhds _ (lt_min hr hr2)
    have h1 := Complex.differentiableOn_update_limUnder_of_bddAbove (f := φ) hs (fun u hu => (hφd u (hZ u hu)).differentiableWithinAt) ⟨C, by
      rintro - ⟨u, hu, rfl⟩
      obtain ⟨y, hy⟩ := H.surj ⟨u, hZ u hu⟩
      have h2 : (p y : ℂ) = u := congrArg Subtype.val hy
      have h3 := hC' u (Metric.ball_subset_ball (min_le_right _ _) hu.1) hu.2 y h2
      rw [Function.comp, ← h2, hφ]; exact h3⟩
    refine (h1.differentiableAt hs).congr_of_eventuallyEq ?_
    filter_upwards [hs] with u hu
    by_cases h2 : u = t
    · subst h2; simp only [Φ, if_pos ht, Function.update_self]
    · simp only [Φ, if_neg (hZ u ⟨hu, h2⟩), Function.update_of_ne h2]
  · refine (hφd t ht).congr_of_eventuallyEq ?_
    filter_upwards [(bs_open Z).mem_nhds ht] with u hu
    exact if_neg hu

theorem ydesc_lim (H : IsUCov Z p) {G : Y → ℂ} {Φ : ℂ → ℂ} (h1 : ∀ y, G y = Φ (p y)) {a : ℂ} (h2 : ∀ ε > 0, ∀ᶠ t in Bornology.cobounded ℂ, ∀ y, (p y : ℂ) = t → ‖G y - a‖ < ε) : Tendsto Φ (Bornology.cobounded ℂ) (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h2 ε hε, tendsto_norm_cobounded_atTop.eventually_gt_atTop (RZ Z)] with t h3 h4
  obtain ⟨y, hy⟩ := H.surj ⟨t, fun ht => absurd (le_RZ ht) (not_le.mpr h4)⟩
  have h5 : (p y : ℂ) = t := congrArg Subtype.val hy
  rw [dist_eq_norm, ← h5, ← h1]; exact h3 y h5

section core

variable {G : Type} [Group G] [Fintype G] {D : Rp (Fin n) G}

/-- `f` is a `ρ`-function on `ℂ ∖ Z` (over a representation) -/
structure IsEqv (D : Rp (Fin n) G) (ρ : deck p →* G) (g : Y → Fin n → ℂ) : Prop where
  hol : ∀ y, HolAt p g y
  eqv : ∀ (δ : deck p) y, g (δ • y) = D.act (ρ δ) (g y)

/-- near each point of `Z` the values are bounded -/
def Bdd (p : Y → Bs Z) (g : Y → Fin n → ℂ) : Prop := ∀ z ∈ Z, ∃ C, ∀ᶠ t in 𝓝[≠] z, ∀ y, (p y : ℂ) = t → ‖g y‖ ≤ C

theorem act_bd (D : Rp (Fin n) G) : ∃ K, 0 < K ∧ ∀ g x, ‖D.act g x‖ ≤ K * ‖x‖ := by
  refine ⟨∑ g, ‖(D.act g).toContinuousLinearMap‖ + 1, by positivity, fun g x => ?_⟩
  refine ((D.act g).toContinuousLinearMap.le_opNorm x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
  have := Finset.single_le_sum (f := fun g => ‖(D.act g).toContinuousLinearMap‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ g)
  linarith

/-- the value of an invariant polynomial on a `ρ`-function -/
theorem inv_desc (H : IsUCov Z p) {ρ : deck p →* G} {g : Y → Fin n → ℂ} (hg : IsEqv D ρ g) (hb : Bdd p g) (q : MvPolynomial (Fin n) ℂ) (hq : ∀ w x, eval (D.act w x) q = eval x q) :
    ∃ Φ : ℂ → ℂ, Differentiable ℂ Φ ∧ ∀ y, eval (g y) q = Φ (p y) := by
  refine ydesc H (fun y => (hg.hol y).eval q) (fun δ y => by rw [hg.eqv, hq]) fun z hz => ?_
  obtain ⟨C, hC⟩ := hb z hz
  obtain ⟨K, hK⟩ := pbd q 1 C
  exact ⟨K, hC.mono fun t ht y hy => by have := hK _ (ht y hy); rwa [one_mulVec] at this⟩

/-- Lemma 6.2 (1), over a representation -/
theorem zero_one (H : IsUCov Z p) {ρ : deck p →* G} {g : Y → Fin n → ℂ} (hg : IsEqv D ρ g) (hb : Bdd p g)
    (h0 : ∀ ε > 0, ∀ᶠ t in Bornology.cobounded ℂ, ∀ y, (p y : ℂ) = t → ‖g y‖ < ε) (y : Y) : g y = 0 := by
  classical
  funext s
  let q : ℂ → MvPolynomial (Fin n) ℂ := fun T => ∏ g : G, (C T - NCL.sub (D.R g) (X s))
  have hqe : ∀ T x, eval x (q T) = ∏ g : G, (T - D.act g x s) := by
    intro T x; simp only [q, map_prod, map_sub, eval_C, NCL.eval_sub, eval_X]; rfl
  have hq : ∀ T w x, eval (D.act w x) (q T) = eval x (q T) := by
    intro T w x
    rw [hqe, hqe]
    refine Fintype.prod_equiv (Equiv.mulRight w) _ _ fun g => ?_
    rw [Equiv.coe_mulRight, act_mul]
  have key : ∀ T, eval (g y) (q T) = T ^ Fintype.card G := by
    intro T
    obtain ⟨Φ, h1, h2⟩ := inv_desc H hg hb (q T) (hq T)
    have h3 : Tendsto Φ (Bornology.cobounded ℂ) (𝓝 (T ^ Fintype.card G)) := by
      refine ydesc_lim H h2 fun ε hε => ?_
      have h4 := (MvPolynomial.continuous_eval (q T)).tendsto 0
      have h5 : eval 0 (q T) = T ^ Fintype.card G := by
        rw [hqe]; simp
      rw [h5] at h4
      obtain ⟨δ, hδ, h6⟩ := Metric.tendsto_nhds_nhds.mp h4 ε hε
      filter_upwards [h0 δ hδ] with t ht y hy
      have := h6 (x := g y) (by rw [dist_zero_right]; exact ht y hy)
      rwa [dist_eq_norm] at this
    rw [h2, Metric.cobounded_eq_cocompact] at *
    exact h1.apply_eq_of_tendsto_cocompact _ h3
  have h7 := key (g y s)
  rw [hqe, Finset.prod_eq_zero (Finset.mem_univ (1 : G)) (by rw [act_one, sub_self])] at h7
  exact pow_eq_zero_iff (Fintype.card_ne_zero) |>.mp h7.symm

end core

/-! ## the expansion at the end of a half plane -/
theorem per_nat {E : Type} {ψ : ℂ → E} {R0 : ℝ} (hp : ∀ w : ℂ, R0 < w.re → ψ (w + 2 * Real.pi * Complex.I) = ψ w) (m : ℕ) (w : ℂ) (hw : R0 < w.re) : ψ (w + m * (2 * Real.pi * Complex.I)) = ψ w := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := hp (w + m * (2 * Real.pi * Complex.I)) (by simpa using hw)
    rw [ih] at h1; rw [← h1]; congr 1; push_cast; ring

theorem per_int {E : Type} {ψ : ℂ → E} {R0 : ℝ} (hp : ∀ w : ℂ, R0 < w.re → ψ (w + 2 * Real.pi * Complex.I) = ψ w) (m : ℤ) (w : ℂ) (hw : R0 < w.re) : ψ (w + m * (2 * Real.pi * Complex.I)) = ψ w := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · exact_mod_cast per_nat hp k w hw
  · have h1 := per_nat hp k (w + ((-(k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) (by simpa using hw)
    rw [← h1]; congr 1; push_cast; ring

/-- the strip `0 ≤ Im w ≤ 2π` meets every orbit of the translation -/
theorem strip_rep (w : ℂ) : ∃ m : ℤ, (w + m * (2 * Real.pi * Complex.I)).re = w.re ∧ 0 ≤ (w + m * (2 * Real.pi * Complex.I)).im ∧ (w + m * (2 * Real.pi * Complex.I)).im ≤ 2 * Real.pi := by
  have hpi := Real.two_pi_pos
  refine ⟨-⌊w.im / (2 * Real.pi)⌋, by simp, ?_, ?_⟩
  · have h1 := Int.floor_le (w.im / (2 * Real.pi))
    rw [le_div_iff₀ hpi] at h1
    simp; linarith
  · have h1 := (Int.lt_floor_add_one (w.im / (2 * Real.pi))).le
    rw [div_le_iff₀ hpi] at h1
    simp; linarith

/-- a bounded holomorphic function of the period `2πi` on a right half plane is a holomorphic function of `e^(-w)` -/
theorem cusp {ψ : ℂ → ℂ} {R0 C : ℝ} (hd : ∀ w : ℂ, R0 < w.re → DifferentiableAt ℂ ψ w) (hp : ∀ w : ℂ, R0 < w.re → ψ (w + 2 * Real.pi * Complex.I) = ψ w)
    (hb : ∀ w : ℂ, R0 < w.re → 0 ≤ w.im → w.im ≤ 2 * Real.pi → ‖ψ w‖ ≤ C) : ∃ Ψ : ℂ → ℂ, AnalyticAt ℂ Ψ 0 ∧ ∀ w : ℂ, R0 < w.re → ψ w = Ψ (Complex.exp (-w)) := by
  classical
  have hpi := Real.two_pi_pos
  have hre : ∀ z : ℂ, (-(2 * Real.pi * Complex.I * z)).re = 2 * Real.pi * z.im := fun z => by simp
  let φ : ℂ → ℂ := fun z => if R0 < 2 * Real.pi * z.im then ψ (-(2 * Real.pi * Complex.I * z)) else 0
  have hper : Function.Periodic φ (1 : ℝ) := fun z => by
    simp only [φ]
    have h1 : (z + ((1 : ℝ) : ℂ)).im = z.im := by simp
    rw [h1]; split_ifs with h2
    · rw [← hp _ (by rw [hre, h1]; exact h2)]; congr 1; push_cast; ring
    · rfl
  have hinf : ∀ᶠ z in comap Complex.im atTop, R0 < 2 * Real.pi * z.im := by
    refine ((eventually_gt_atTop (R0 / (2 * Real.pi))).comap Complex.im).mono fun z hz => ?_
    rw [div_lt_iff₀ hpi] at hz; linarith
  have hho : ∀ᶠ z in comap Complex.im atTop, DifferentiableAt ℂ φ z := hinf.mono fun z hz => by
    have h1 : DifferentiableAt ℂ (fun z => ψ (-(2 * Real.pi * Complex.I * z))) z := (hd _ (by rw [hre]; exact hz)).comp z (by fun_prop)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im)).mem_nhds hz] with u hu
    exact if_pos hu
  have hbd : BoundedAtFilter (comap Complex.im atTop) φ := by
    refine Asymptotics.IsBigO.of_bound C (hinf.mono fun z hz => ?_)
    simp only [Pi.one_apply, norm_one, mul_one, φ, if_pos hz]
    obtain ⟨m, h1, h2, h3⟩ := strip_rep (-(2 * Real.pi * Complex.I * z))
    rw [← per_int hp m _ (by rw [hre]; exact hz)]
    exact hb _ (by rw [h1, hre]; exact hz) h2 h3
  refine ⟨Function.Periodic.cuspFunction 1 φ, ?_, fun w hw => ?_⟩
  · rw [Complex.analyticAt_iff_eventually_differentiableAt]
    have h1 := Function.Periodic.eventually_differentiableAt_cuspFunction_nhds_ne_zero one_pos hper hho
    have h2 := Function.Periodic.differentiableAt_cuspFunction_zero one_pos hper hho hbd
    rw [eventually_nhdsWithin_iff] at h1
    exact h1.mono fun q hq => by
      by_cases h : q = 0
      · rw [h]; exact h2
      · exact hq h
  · have h1 := Function.Periodic.eq_cuspFunction one_ne_zero hper (-(w / (2 * Real.pi * Complex.I)))
    have hne := Complex.two_pi_I_ne_zero
    have h2 : -(2 * Real.pi * Complex.I * -(w / (2 * Real.pi * Complex.I))) = w := by field_simp
    have h3 : φ (-(w / (2 * Real.pi * Complex.I))) = ψ w := by
      simp only [φ]
      rw [h2, if_pos]
      rw [← hre, h2]; exact hw
    rw [← h3, ← h1]; congr 1
    rw [Function.Periodic.qParam]; congr 1; push_cast; field_simp

section core2

variable {G : Type} [Group G] [Fintype G] {D : Rp (Fin n) G}

/-- the coordinates of the eigenbasis `Cc` (the columns) -/
noncomputable def crd (Cc : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) : Fin n → ℂ := Cc⁻¹ *ᵥ x

theorem crd_eq {Cc : Matrix (Fin n) (Fin n) ℂ} (hC : IsUnit Cc.det) (x : Fin n → ℂ) : Cc *ᵥ crd Cc x = x := by
  rw [crd, mulVec_mulVec, mul_nonsing_inv _ hC, one_mulVec]

theorem crd_act {Cc : Matrix (Fin n) (Fin n) ℂ} (hC : IsUnit Cc.det) {b : Fin n → ℝ} {g : G} (hs : D.R g * Cc = Cc * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * b k))) (x : Fin n → ℂ) (k : Fin n) :
    crd Cc (D.act g x) k = Complex.exp (2 * Real.pi * Complex.I * b k) * crd Cc x k := by
  have h1 : D.act g x = Cc *ᵥ (diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * b k)) *ᵥ crd Cc x) := by
    conv_lhs => rw [← crd_eq hC x]
    rw [act_apply, mulVec_mulVec, hs, ← mulVec_mulVec]
  rw [h1, crd, mulVec_mulVec, nonsing_inv_mul _ hC, one_mulVec, mulVec_diagonal]

/-- the expansion of a `ρ`-function at infinity: `χ_k = t^(b_k) P_k(1/t)` -/
theorem inf_form (H : IsUCov Z p) (hj : IsEnd p j) {δi : deck p} (hδi : IsDinf p j δi) {ρ : deck p →* G} {g : Y → Fin n → ℂ}
    {R1 K : ℝ} (hg : ∀ w : ℂ, R1 < w.re → HolAt p g (j w)) (he : ∀ w : ℂ, R1 < w.re → g (δi • j w) = D.act (ρ δi) (g (j w))) {Cc : Matrix (Fin n) (Fin n) ℂ} (hC : IsUnit Cc.det) {b : Fin n → ℝ}
    (hs : D.R (ρ δi) * Cc = Cc * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * b k))) (hR1 : ∀ w : ℂ, R1 < w.re → w ∈ Out (RZ Z)) (k : Fin n)
    (hb : ∀ w : ℂ, R1 < w.re → 0 ≤ w.im → w.im ≤ 2 * Real.pi → ‖crd Cc (g (j w)) k‖ ≤ K * Real.exp (b k * w.re)) :
    ∃ P : ℂ → ℂ, AnalyticAt ℂ P 0 ∧ ∀ w : ℂ, R1 < w.re → crd Cc (g (j w)) k = Complex.exp (b k * w) * P (Complex.exp (-w)) := by
  have hn : ∀ w : ℂ, ‖Complex.exp (-(b k * w))‖ = Real.exp (-(b k * w.re)) := fun w => by rw [Complex.norm_exp]; simp
  suffices hs' : ∃ Ψ : ℂ → ℂ, AnalyticAt ℂ Ψ 0 ∧ ∀ w : ℂ, R1 < w.re → Complex.exp (-(b k * w)) * crd Cc (g (j w)) k = Ψ (Complex.exp (-w)) by
    obtain ⟨P, h1, h2⟩ := hs'
    refine ⟨P, h1, fun w hw => ?_⟩
    rw [← h2 w hw, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  refine cusp (ψ := fun w => Complex.exp (-(b k * w)) * crd Cc (g (j w)) k) (R0 := R1) (C := K) (fun w hw => ?_) (fun w hw => ?_) fun w hw h1 h2 => ?_
  · have h3 := (HolAt.lft hj (out_open _) (hR1 w hw) (Complex.differentiable_exp.analyticAt w) (hg w hw)).differentiableAt
    refine DifferentiableAt.mul (by fun_prop) ?_
    have h4 : Differentiable ℂ fun x : Fin n → ℂ => crd Cc x k := by
      unfold crd; simp only [mulVec, dotProduct]; fun_prop
    exact (h4 _).comp w h3
  · beta_reduce
    rw [← hδi w (hR1 w hw), he w hw, crd_act hC hs, ← mul_assoc, ← Complex.exp_add]
    congr 2; ring
  · beta_reduce
    rw [norm_mul, hn]
    calc _ ≤ Real.exp (-(b k * w.re)) * (K * Real.exp (b k * w.re)) := by gcongr; exact hb w hw h1 h2
      _ = K * (Real.exp (-(b k * w.re)) * Real.exp (b k * w.re)) := by ring
      _ = K := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- smallness on the fixed component at infinity gives smallness on all of `𝒴_Z` near infinity -/
theorem inf_small (H : IsUCov Z p) (hj : IsEnd p j) {ρ : deck p →* G} {g : Y → Fin n → ℂ} (he : ∀ (δ : deck p) y, g (δ • y) = D.act (ρ δ) (g y))
    (h0 : Tendsto (fun w => g (j w)) (comap Complex.re atTop) (𝓝 0)) : ∀ ε > 0, ∀ᶠ t in Bornology.cobounded ℂ, ∀ y, (p y : ℂ) = t → ‖g y‖ < ε := by
  intro ε hε
  obtain ⟨K, hK, hK'⟩ := act_bd D
  have h1 := (Metric.tendsto_nhds.mp h0 (ε / K) (by positivity)).and (out_ev (RZ Z))
  obtain ⟨a, -, ha⟩ := ((atTop_basis_Ioi).comap Complex.re).eventually_iff.mp h1
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (Real.exp a)] with t ht y hy
  have ht0 : t ≠ 0 := fun h => by rw [h, norm_zero] at ht; exact absurd ht (not_lt.mpr (Real.exp_pos a).le)
  obtain ⟨h3, h4⟩ := ha (x := Complex.log t) (by
    rw [Set.mem_preimage, Set.mem_Ioi, Complex.log_re, Real.lt_log_iff_exp_lt (norm_pos_iff.mpr ht0)]; exact ht)
  obtain ⟨δ, hδ⟩ := H.trans (y := j (Complex.log t)) (y' := y) (Subtype.ext (by rw [hj.2 _ h4, Complex.exp_log ht0, hy]))
  rw [← hδ, he]
  rw [dist_zero_right, lt_div_iff₀ hK] at h3
  exact (hK' _ _).trans_lt (by linarith)

/-- Lemma 6.2 (2), over a representation: each exponent of `ρ(δ_∞)` is in `[1/h, 1)` -/
theorem zero_two (H : IsUCov Z p) (hj : IsEnd p j) {δi : deck p} (hδi : IsDinf p j δi) {ρ : deck p →* G} {g : Y → Fin n → ℂ} (hg : IsEqv D ρ g) (hb : Bdd p g)
    {Cc : Matrix (Fin n) (Fin n) ℂ} (hC : IsUnit Cc.det) {t : Fin n → ℝ} (hs : D.R (ρ δi) * Cc = Cc * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * t k))) (ht : ∀ k, 1 / (h : ℝ) ≤ t k ∧ t k < 1)
    (h0 : ∀ ε > 0, ∃ R1 : ℝ, ∀ w : ℂ, R1 < w.re → 0 ≤ w.im → w.im ≤ 2 * Real.pi → ‖g (j w)‖ ≤ ε * Real.exp (w.re / h)) (y : Y) : g y = 0 := by
  obtain ⟨R2, -, hR2⟩ := ((atTop_basis_Ioi).comap Complex.re).eventually_iff.mp (out_ev (RZ Z))
  have hcr : Continuous fun x : Fin n → ℂ => crd Cc x := by unfold crd; fun_prop
  -- the bound for the coordinates
  obtain ⟨B, hB, hB'⟩ : ∃ B : ℝ, 0 < B ∧ ∀ x k, ‖crd Cc x k‖ ≤ B * ‖x‖ := by
    let L := (Matrix.mulVecLin Cc⁻¹).toContinuousLinearMap
    refine ⟨‖L‖ + 1, by positivity, fun x k => (norm_le_pi_norm (crd Cc x) k).trans ?_⟩
    refine (L.le_opNorm x).trans ?_
    nlinarith [norm_nonneg x]
  have hco : ∀ k, Tendsto (fun w => crd Cc (g (j w)) k) (comap Complex.re atTop) (𝓝 0) := by
    intro k
    obtain ⟨R1, hR1⟩ := h0 1 one_pos
    obtain ⟨P, h1, h2⟩ := inf_form H hj hδi (fun w _ => hg.hol _) (fun w _ => hg.eqv δi _) hC hs (R1 := max (max R1 R2) 0) (K := B) (fun w hw => hR2 (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hw)) k fun w hw h3 h4 => by
      have hw0 : 0 < w.re := lt_of_le_of_lt (le_max_right _ _) hw
      refine (hB' _ k).trans ?_
      have h5 := hR1 w (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hw) h3 h4
      rw [one_mul] at h5
      refine mul_le_mul_of_nonneg_left (h5.trans (Real.exp_le_exp.mpr ?_)) hB.le
      rw [div_eq_mul_one_div, mul_comm]; exact mul_le_mul_of_nonneg_right (ht k).1 hw0.le
    -- `P(0) = 0`
    have hP0 : P 0 = 0 := by
      by_contra hne
      have h3 : Tendsto (fun x : ℝ => ‖P (Complex.exp (-(x : ℂ)))‖) atTop (𝓝 ‖P 0‖) := by
        have h4 : Tendsto (fun x : ℝ => (x : ℂ)) atTop (comap Complex.re atTop) := by
          rw [tendsto_comap_iff]; exact tendsto_id
        exact ((h1.continuousAt.tendsto.comp eln).comp h4).norm
      have hpos : 0 < ‖P 0‖ := norm_pos_iff.mpr hne
      obtain ⟨R3, hR3⟩ := h0 (‖P 0‖ / 2 / B) (by positivity)
      obtain ⟨x, hx1, hx2, hx3⟩ := ((h3.eventually_const_lt (half_lt_self hpos)).and ((eventually_gt_atTop R3).and (eventually_gt_atTop (max (max R1 R2) 0)))).exists
      have hx0 : 0 < x := lt_of_le_of_lt (le_max_right _ _) hx3
      have h5 := h2 (x : ℂ) (by simpa using hx3)
      have h6 := (hB' (g (j x)) k).trans (mul_le_mul_of_nonneg_left (hR3 (x : ℂ) (by simpa using hx2) (by simp) (by simpa using Real.pi_pos.le)) hB.le)
      rw [h5, norm_mul, Complex.norm_exp] at h6
      have h7 : (((t k : ℂ) * (x : ℂ))).re = t k * x := by simp
      rw [h7, Complex.ofReal_re] at h6
      have h8 : Real.exp (x / h) ≤ Real.exp (t k * x) := Real.exp_le_exp.mpr (by rw [div_eq_mul_one_div, mul_comm]; exact mul_le_mul_of_nonneg_right (ht k).1 hx0.le)
      have h9 : B * (‖P 0‖ / 2 / B * Real.exp (x / h)) = ‖P 0‖ / 2 * Real.exp (x / h) := by field_simp
      rw [h9] at h6
      have h10 : ‖P 0‖ / 2 * Real.exp (x / h) ≤ ‖P 0‖ / 2 * Real.exp (t k * x) := mul_le_mul_of_nonneg_left h8 (by positivity)
      have h11 : Real.exp (t k * x) * (‖P 0‖ / 2) < Real.exp (t k * x) * ‖P (Complex.exp (-(x : ℂ)))‖ := mul_lt_mul_of_pos_left hx1 (Real.exp_pos _)
      linarith
    -- `P(u) = u Q(u)`
    have hQ : ContinuousAt (dslope P 0) 0 := continuousAt_dslope_same.mpr h1.differentiableAt
    have h3 := (el (c := t k - 1) (by linarith [(ht k).2])).mul (hQ.tendsto.comp eln)
    rw [zero_mul] at h3
    refine h3.congr' ?_
    filter_upwards [((atTop_basis_Ioi).comap Complex.re).mem_of_mem (i := max (max R1 R2) 0) trivial] with w hw
    rw [h2 w hw, Function.comp]
    have h4 : P (Complex.exp (-w)) = Complex.exp (-w) * dslope P 0 (Complex.exp (-w)) := by
      have := sub_smul_dslope P 0 (Complex.exp (-w))
      rw [hP0, sub_zero, sub_zero, smul_eq_mul] at this; exact this.symm
    rw [h4, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  refine zero_one H hg hb (inf_small H hj hg.eqv ?_) y
  have h1 : Tendsto (fun w => crd Cc (g (j w))) (comap Complex.re atTop) (𝓝 0) := tendsto_pi_nhds.mpr hco
  have h2 : Continuous fun x : Fin n → ℂ => Cc *ᵥ x := by fun_prop
  have h3 := (h2.tendsto 0).comp h1
  rw [mulVec_zero] at h3
  exact h3.congr fun w => crd_eq hC _

end core2

/-! ## the printed statements -/
/-- `f` is a `ρ`-function on the open set `O ⊆ ℂ ∖ Z`: a holomorphic function on the part of `𝒴_Z` over `O` with `f(δ y) = ρ(δ) f(y)` -/
structure IsRF {Γ : Subgroup (GL (Fin n) ℂ)} (ρ : deck p →* Γ) (O : Set ℂ) (g : Y → Fin n → ℂ) : Prop where
  hol : ∀ y, (p y : ℂ) ∈ O → HolAt p g y
  eqv : ∀ (δ : deck p) y, (p y : ℂ) ∈ O → g (δ • y) = mat (ρ δ) *ᵥ g y

/-- `f` is bounded near `z`: the orbits `Γ f(t)`, for `t` in a punctured neighbourhood of `z`, are in one bounded set -/
def BddNear (Γ : Subgroup (GL (Fin n) ℂ)) (p : Y → Bs Z) (g : Y → Fin n → ℂ) (z : ℂ) : Prop := ∃ C : ℝ, ∀ᶠ t in 𝓝[≠] z, ∀ y, (p y : ℂ) = t → ∀ w : Γ, ‖mat w *ᵥ g y‖ ≤ C

/-- `Γ f(t) → 0` for `t → ∞` -/
def OrbZero (Γ : Subgroup (GL (Fin n) ℂ)) (p : Y → Bs Z) (g : Y → Fin n → ℂ) : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ t in Bornology.cobounded ℂ, ∀ y, (p y : ℂ) = t → ∀ w : Γ, ‖mat w *ᵥ g y‖ < ε

/-- the matrices of `Γ` as a representation -/
noncomputable def rpG (Γ : Subgroup (GL (Fin n) ℂ)) [Fintype Γ] : Rp (Fin n) Γ := ⟨{ toFun := fun w => mat w, map_one' := mat_one, map_mul' := mat_mul }, 1⟩

theorem rpG_act (Γ : Subgroup (GL (Fin n) ℂ)) [Fintype Γ] (w : Γ) (x : Fin n → ℂ) : (rpG Γ).act w x = mat w *ᵥ x := rfl

theorem rpG_R (Γ : Subgroup (GL (Fin n) ℂ)) [Fintype Γ] (w : Γ) : (rpG Γ).R w = mat w := rfl

theorem IsRF.toEqv {Γ : Subgroup (GL (Fin n) ℂ)} [Fintype Γ] {ρ : deck p →* Γ} {g : Y → Fin n → ℂ} (hg : IsRF ρ {t | t ∉ Z} g) : IsEqv (rpG Γ) ρ g :=
  ⟨fun y => hg.hol y (p y).2, fun δ y => by rw [rpG_act]; exact hg.eqv δ y (p y).2⟩

theorem bdd_of {Γ : Subgroup (GL (Fin n) ℂ)} {g : Y → Fin n → ℂ} (hb : ∀ z ∈ Z, BddNear Γ p g z) : Bdd p g := fun z hz => by
  obtain ⟨C, hC⟩ := hb z hz
  exact ⟨C, hC.mono fun t ht y hy => by have := ht y hy 1; rwa [mat_one, one_mulVec] at this⟩

/-- the eigenvalues of `c⁻¹` are `e^(2πi t)` with `1/h ≤ t < 1` -/
theorem inv_ang (S : Setting W f d θ ds last h) {c : W} {v : Fin n → ℂ} (hcv : mat c *ᵥ v = (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ • v) (hv : Pm f v = en last)
    {C : Matrix (Fin n) (Fin n) ℂ} (hC : IsUnit C.det) {t : Fin n → ℝ} (ht : ∀ k, 0 ≤ t k ∧ t k < 1) (hs : mat c⁻¹ * C = C * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * t k))) (k : Fin n) : 1 / (h : ℝ) ≤ t k := by
  haveI := S.fin.finite
  haveI := Fintype.ofFinite W
  have hh : (0 : ℝ) < h := by exact_mod_cast S.h_pos
  have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast S.h_pos.ne'
  have hvr : ∀ w : W, mat w *ᵥ v = v → w = 1 := (free_iff S v).mpr (lemma_regular S v hv)
  have hrk : (1 - mat c).rank = n := (lemma_monodromy_four S ⟨v, lemma_regular S v hv, hcv⟩).2
  have hch : c ^ h = 1 := by
    refine hvr _ ?_
    have h1 := ev_pow (D := rpG W) (g := c) (x := v) hcv h
    rw [inv_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hhC, Complex.exp_two_pi_mul_I, inv_one, one_smul] at h1
    exact h1
  have hcol := col_rel (D := rpG W) (g := c⁻¹) hs k
  have hne := col_ne hC k
  have h1 := ev_pow hcol h
  rw [inv_pow, hch, inv_one, act_one] at h1
  have h2 : (Complex.exp (2 * Real.pi * Complex.I * t k) ^ h - 1) • (fun i => C i k) = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
  have h3 := sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hne)
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h3
  obtain ⟨m, hm⟩ := h3
  have h4 : ((h : ℝ) * t k) = m := by
    have : ((h : ℂ) * t k) * (2 * Real.pi * Complex.I) = m * (2 * Real.pi * Complex.I) := by rw [← hm]; ring
    have := mul_right_cancel₀ Complex.two_pi_I_ne_zero this
    exact_mod_cast this
  have h5 : t k ≠ 0 := fun h0 => by
    rw [h0] at hcol
    have h6 : mat c⁻¹ *ᵥ (fun i => C i k) = fun i => C i k := by simpa [rpG_act] using hcol
    have h7 := mat_inv_mulVec h6
    rw [inv_inv] at h7
    have h8 : (1 - mat c) *ᵥ (fun i => C i k) = 0 := by rw [sub_mulVec, one_mulVec, h7, sub_self]
    have h9 := LinearMap.finrank_range_add_finrank_ker (1 - mat c).mulVecLin
    rw [finrank_fintype_fun_eq_card, Fintype.card_fin] at h9
    have h10 : finrank ℂ (LinearMap.ker (1 - mat c).mulVecLin) = 0 := by
      have : finrank ℂ (LinearMap.range (1 - mat c).mulVecLin) = n := hrk
      omega
    have h11 : (fun i => C i k) ∈ LinearMap.ker (1 - mat c).mulVecLin := h8
    rw [Submodule.finrank_eq_zero.mp h10] at h11
    exact hne ((Submodule.mem_bot ℂ).mp h11)
  have h6 : 0 < t k := lt_of_le_of_ne (ht k).1 (Ne.symm h5)
  have h7 : (0 : ℝ) < m := by rw [← h4]; positivity
  have h8 : (1 : ℝ) ≤ m := by exact_mod_cast (by exact_mod_cast h7 : (0 : ℤ) < m)
  rw [div_le_iff₀ hh, mul_comm, h4]; exact h8

/-- **Lemma 6.2 (spine:lem:zero)** for a general finite set `Z`. Let `Γ ⊆ GL(V)` be finite, `ρ : Π_Z → Γ`, and let `f` be a `ρ`-function on `ℂ ∖ Z` that is bounded near every point of `Z`.
(1) If `Γ f(t) → 0` for `t → ∞`, then `f = 0`. (2) If `ρ(δ_∞) = c⁻¹` and `f(R, φ) = o(R^(1/h))` for `R → ∞`, uniformly for `0 ≤ φ ≤ 2π`, then `f = 0`. The point `(R, φ)` is `j(w)` with `w = log R + i φ`. -/
theorem lemma_zero (H : IsUCov Z p) {Γ : Subgroup (GL (Fin n) ℂ)} [Finite Γ] {ρ : deck p →* Γ} {g : Y → Fin n → ℂ} (hg : IsRF ρ {t | t ∉ Z} g) (hb : ∀ z ∈ Z, BddNear Γ p g z) :
    (OrbZero Γ p g → ∀ y, g y = 0) ∧
    ∀ {W : Subgroup (GL (Fin n) ℂ)} {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ} (_ : Setting W f d θ ds last h)
      {c : W} {v : Fin n → ℂ} (_ : mat c *ᵥ v = (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ • v) (_ : Pm f v = en last) {j : ℂ → Y} (_ : IsEnd p j) {δi : deck p} (_ : IsDinf p j δi),
      ((ρ δi : Γ) : GL (Fin n) ℂ) = (c : GL (Fin n) ℂ)⁻¹ →
      (∀ ε : ℝ, 0 < ε → ∃ R1 : ℝ, ∀ w : ℂ, R1 < w.re → 0 ≤ w.im → w.im ≤ 2 * Real.pi → ‖g (j w)‖ ≤ ε * Real.exp (w.re / h)) → ∀ y, g y = 0 := by
  haveI := Fintype.ofFinite Γ
  refine ⟨fun h0 y => zero_one H hg.toEqv (bdd_of hb) (fun ε hε => (h0 ε hε).mono fun t ht y hy => by have := ht y hy 1; rwa [mat_one, one_mulVec] at this) y, ?_⟩
  intro W f d θ ds last h S c v hcv hv j hj δi hδi hρ h0 y
  obtain ⟨C, t, hC, ht, hs, -⟩ := (rpG Γ).spec (ρ δi)
  have hm : mat (ρ δi) = mat c⁻¹ := by
    change ((ρ δi : Γ) : GL (Fin n) ℂ).1 = ((c⁻¹ : W) : GL (Fin n) ℂ).1
    rw [hρ]; rfl
  exact zero_two H hj hδi hg.toEqv (bdd_of hb) hC hs (fun k => ⟨inv_ang S hcv hv hC ht (by rw [← hm]; exact hs) k, (ht k).2⟩) h0 y

/-- `x_s` is bounded near every point -/
theorem xs_bdd (S : Setting W f d θ ds last h) {s : Fin n → ℂ} {x : Y → Fin n → ℂ} (hx : ∀ y, Pm f (x y) = s + (p y : ℂ) • en last) : Bdd p x := fun z _ => by
  haveI := S.fin.finite
  haveI := Fintype.ofFinite W
  obtain ⟨D, μ, hμ, rfl, rfl, rfl, rfl, hR, h6, h7, h8⟩ := S.dat
  have h1 := D.isProperMap_P.isCompact_preimage (isCompact_closedBall (0 : Fin n → ℂ) (‖s‖ + (‖z‖ + 1) * ‖en D.last‖))
  obtain ⟨C, hC⟩ := h1.isBounded.exists_norm_le
  refine ⟨C, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z one_pos)] with t ht y hy
  refine hC _ ?_
  rw [Set.mem_preimage, mem_closedBall_zero_iff, show D.P (x y) = _ from hx y, hy]
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  rw [norm_smul]
  have h2 : ‖t‖ ≤ ‖z‖ + 1 := by
    rw [Metric.mem_ball, dist_eq_norm] at ht
    have := norm_add_le (t - z) z; rw [sub_add_cancel] at this; linarith
  gcongr

/-- **Lemma 6.4 (spine:lem:inj)** for a general finite set `Z`: if all roots of `s` and `s'` are in `Z` and `ρ_s = ρ_(s')`, then `s = s'`. -/
theorem lemma_inj (S : Setting W f d θ ds last h) {c : W} {v : Fin n → ℂ} (hcv : mat c *ᵥ v = (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ • v) (hv : Pm f v = en last)
    (H : IsUCov Z p) (hj : IsEnd p j) {s s' : Fin n → ℂ} (hs : RtsIn W f last Z s) (hs' : RtsIn W f last Z s') {ρ : deck p →* W} (hρ : IsRho f last h v p j s ρ) (hρ' : IsRho f last h v p j s' ρ) : s = s' := by
  haveI := S.fin.finite
  haveI := Fintype.ofFinite W
  haveI := H.sc
  obtain ⟨x, hx, hxρ⟩ := hρ
  obtain ⟨x', hx', hxρ'⟩ := hρ'
  obtain ⟨x1, -, hu, a1, ρ1, -, r2, r3⟩ := xs_rho S hcv hv H hj hs
  obtain rfl := hu x hx
  obtain rfl := r2 ρ hxρ
  obtain ⟨x1', -, hu', a1', -⟩ := xs_rho S hcv hv H hj hs'
  obtain rfl := hu' x' hx'
  obtain ⟨δi, hδi, -⟩ := dinf_exists H hj
  have hinf := r3 δi hδi
  have hg : IsEqv (rpG W) ρ fun y => x y - x' y := ⟨fun y => (a1 y).sub (a1' y), fun δ y => by rw [map_sub, rpG_act, rpG_act, hxρ, hxρ']⟩
  have hb : Bdd p fun y => x y - x' y := fun z hz => by
    obtain ⟨C, hC⟩ := xs_bdd S hx.lies z hz
    obtain ⟨C', hC'⟩ := xs_bdd S hx'.lies z hz
    exact ⟨C + C', by filter_upwards [hC, hC'] with t h1 h2 y hy; exact (norm_sub_le _ _).trans (add_le_add (h1 y hy) (h2 y hy))⟩
  obtain ⟨C, t, hC, ht, hst, -⟩ := (rpG W).spec (ρ δi)
  have h0 := zero_two (h := h) H hj hδi hg hb hC hst (fun k => ⟨inv_ang S hcv hv hC ht (by rw [← hinf]; exact hst) k, (ht k).2⟩) (fun ε hε => by
    have h1 := hx.asym.sub hx'.asym
    rw [sub_self] at h1
    obtain ⟨a, -, ha⟩ := ((atTop_basis_Ioi).comap Complex.re).eventually_iff.mp (Metric.tendsto_nhds.mp h1 ε hε)
    refine ⟨a, fun w hw _ _ => ?_⟩
    have h2 := (ha (x := w) hw).le
    rw [dist_zero_right, ← smul_sub, norm_smul, Complex.norm_exp] at h2
    have h3 : (-(w / h)).re = -(w.re / h) := by simp
    rw [h3, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h2
    linarith)
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  have h4 : x y = x' y := sub_eq_zero.mp (h0 y)
  have h5 := (hx.lies y).symm.trans ((congrArg (Pm f) h4).trans (hx'.lies y))
  exact add_right_cancel h5

end Printed

end ComplexParking
