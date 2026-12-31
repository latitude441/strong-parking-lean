/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Bundle.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Lemma 7.2, The Strong Parking Conjecture for reflection groups (theorem lemma_angles). The other statements are steps of its proof.

Objects. Z is a finite set of complex numbers and p : Y -> C \ Z is a universal covering (Y is simply connected and p is a covering map; IsUCov). Its deck group is Pi. A function g on Y is holomorphic at y if near y it is a holomorphic function of the point p(y) (HolAt). R_Z is the maximum of |z| for z in Z. The map j is a continuous lift of w -> e^w on the half plane Re w > log R_Z (IsEnd; for R_Z = 0 the domain is the set called Out(0)). An element d of Pi belongs to z if a lift of a small positive circle around z goes from a point y to d*y (IsLoop), and d_inf is the deck element with d_inf j(w) = j(w + 2*pi*i) (IsDinf). D is a representation R of a finite group G by complex n x n matrices, rho : Pi -> G is a homomorphism, and cod(g) = n - dim Fix(g). For real t = (t_k) write E(t) for the diagonal matrix with the entries exp(2*pi*i*t_k).
The global frame. The structure GF records the data that the gluing theorem yglue gives: a holomorphic matrix function F on Y with F(d*y) = R(rho(d)) F(y) and det F(y) not 0; near z in Z, in the coordinate w with p = z + r*e^w and Re w < 0, F = Ce_z * diag(exp(te_{z,k} w)) * phi_z(p) with phi_z holomorphic and invertible at z; and for Re w > R1, F(j w) = Cc * diag(exp(b_k w)) * K(e^(-w)) * diag(exp(e_k w)) with integers e_k and with K holomorphic and invertible at 0.

HolAt.inv0. If g = f(p) near y with f holomorphic at p(y) and g(y) not 0, then 1/f is holomorphic at p(y), and 1/g = (1/f)(p) near y.

bd_near. If an invariant g is Theta(z + r*e^w) in the disc coordinate at z, with Theta continuous at z, then |g| <= |Theta(z)| + 1 near z on all sheets: each point over the punctured disc is a deck translate of a point of the parametrized component.

inv_zero. An invariant holomorphic g that is bounded near each point of Z is g = Phi(p) with Phi an entire function (ydesc, removable singularities). For t large put w = log t. Then Phi(t) = g(j(w)) tends to 0 as |t| grows. By Liouville's theorem (entire_zero) Phi = 0.

ydeg, the degree equation. Let N be the order of G. The numbers N*sum_k te_{z,k} are natural numbers l_z, because det R(rho(d_z))^N = 1 and the angles are not negative (ang_nat). Put P(t) = prod_z (t-z)^(l_z) and g = det(F)^N / P(p). Since det R(.)^N = 1, g is invariant; it is holomorphic and has no zero. Near z in Z the factor exp(N*sum_k te_{z,k} w) = exp(l_z w) of det(F)^N cancels the factor (r*e^w)^(l_z) of P, so g = Theta(z + r*e^w) with Theta continuous and not 0 at z. At infinity g(j w) = exp(kappa*w) * Theta_inf(e^(-w)) with Theta_inf(0) not 0 and kappa = N*(sum b_k + sum e_k) - sum_z l_z. If kappa < 0, g tends to 0 at infinity and inv_zero gives g = 0, which is false. If kappa > 0, the same holds for 1/g (HolAt.inv0). So kappa = 0, and division by N gives the equation.

GF.col. The m-th column f of F is holomorphic and f(d*y) = R(rho(d)) f(y). It is never 0, since det F is not 0. Near z it is Ce_z applied to the vector with the entries exp(te_{z,k} w) phi_z(p)_{k,m}. As te_{z,k} >= 0 and Re w < 0, the exponentials have absolute value at most 1; the entries of phi_z are bounded near z (colbd); and the finitely many matrices R(g) have a common bound (act_bd). So f is bounded near z on all sheets.

yang_le. Let the angles te at Z be >= 0 and let the angles tc of d_inf be < 1. Then sum tc_k <= sum_z sum_k te_{z,k}. Proof: glue the frame with b_k = tc_k - 1, which has the same exponentials E(b) = E(tc). Every e_m is >= 1. If e_m <= 0, the m-th column of F at j(w) is Cc applied to the vector with the entries exp((tc_k - 1 + e_m) w) K(e^(-w))_{k,m}, and tc_k - 1 + e_m < 0, so the column tends to 0 at infinity. It is bounded near Z by GF.col, so it is 0 (inf_small and zero_one), against GF.col. Now ydeg gives sum tc_k - n + sum e_k = sum of all te, with sum e_k >= n.

yang_eq. Now let all angles be in [0,1), let no tc_k be 0, and let sum_z cod(rho(d_z)) = n. One inequality is yang_le. For the other one apply yang_le to the complex conjugate representation. Its angles are 1 - t for t not 0, and 0 for t = 0 (tb). So sum (1 - tc_k) <= sum_z (cod(rho(d_z)) - sum_k te_{z,k}), that is, n - sum tc_k <= n - sum_z sum_k te_{z,k}.

alph_eq. For a matrix A let alph(A) be the sum of the numbers a in [0,1) for which exp(2*pi*i*a) is an eigenvalue, with multiplicity. If A = C E(t) C^(-1) with all t_k in [0,1), the characteristic polynomial of A is the product of the factors X - exp(2*pi*i*t_k), so alph(A) is the sum of the t_k.

rpG_cod. For a finite group Gamma of invertible matrices acting on C^n, the fixed space of w is ker(1 - w), and the rank formula gives n - dim ker(1 - w) = rk(1 - w).

lemma_angles. Each element of the finite group Gamma is diagonalizable with angles in [0,1) (Rp.spec), and its codimension is the number of the angles that are not 0. No angle of rho(d_inf) is 0, since a column of the diagonalizing matrix with the angle 0 would be a nonzero fixed vector. With rpG_cod the hypothesis on the ranks is the hypothesis on the codimensions in yang_eq. The splitting theorem for holomorphic vector bundles on the projective line, a hypothesis in yang_eq, is the theorem bgSplit here. The conclusion of yang_eq, written with alph_eq, is the claim.

=== STATEMENTS
* HolAt.inv0 : Let p : Y -> C \ Z be a map from a topological space to the complement of a finite set Z, let g : Y -> C be holomorphic at y (near y, g is F(p(y')) for a function F that is analytic at p(y)), and let g(y) be nonzero. Then the function y -> 1/g(y) is holomorphic at y.
  Reader verdict: FAITHFUL
* inv_zero : Let p : Y -> C \ Z be a universal covering (Z finite), and let j be a continuous lift of the exponential function on the region Out(R_Z). Let g : Y -> C be holomorphic at every point and invariant under all deck transformations. Suppose that for each z in Z there is a constant C such that, for all t in a punctured neighbourhood of z, |g(y)| <= C for all y over t. Suppose that g(j(w)) tends to 0 as Re w tends to +infinity (uniformly in Im w: the limit is along the filter of the sets Re w > a). Then g(y) = 0 for every y in Y.
  Reader verdict: FAITHFUL
* ydeg : Let p : Y -> C \ Z be a universal covering and j a lift of the exponential function on Out(R_Z). Let D be a representation of a finite group G on C^n and rho a homomorphism from the deck group to G. Let matrices Ce_z, Cc, real numbers te_{z,k}, b_k, integers e_k, functions F, phi, K, deck elements dz and a real number R1 satisfy GF (F is an equivariant invertible holomorphic frame on Y with the exponents te_z at each z in Z in a disc coordinate with the turn dz(z), and with the form Cc diag(exp(b_k w)) K(e^(-w)) diag(exp(e_k w)) at j(w) for Re w > R1). Suppose that for each z in Z the determinant of Ce_z is a unit, all te_{z,k} >= 0, and R(rho(dz(z))) Ce_z = Ce_z diag(exp(2 pi i te_{z,k})). Suppose that det Cc is a unit. Then sum_k b_k + sum_k e_k = sum over z in Z of sum_k te_{z,k}, as real numbers.
  Reader verdict: FAITHFUL
* GF.col : In the situation of GF (with p a universal covering and te_{z,k} >= 0 for all z in Z and all k), for every column index m the function y -> (F(y)_{i,m})_i has three properties: it is holomorphic at every point of Y and satisfies f(d y) = D(rho(d)) f(y) for every deck element d; it is bounded near each point of Z on all sheets; and its value is a nonzero vector at every y. (No hypothesis on det Ce_z or on the matrices D(rho(dz(z))) is used.)
  Reader verdict: FAITHFUL
* yang_eq : Assume the splitting statement BGSplit for holomorphic matrix cocycles on the projective line. Let p : Y -> C \ Z be a universal covering, j a lift of the exponential function on Out(R_Z), and di the deck element with di j(w) = j(w + 2 pi i). For each z in Z let dz(z) be a deck element that belongs to z. Let D be a representation of a finite group G on C^n and rho a homomorphism from the deck group to G. For z in Z let det Ce_z be a unit, 0 <= te_{z,k} < 1, R(rho(dz(z))) Ce_z = Ce_z diag(exp(2 pi i te_{z,k})), and let the codimension of the fixed space of rho(dz(z)) be the number of the k with te_{z,k} nonzero. Let det Cc be a unit, 0 <= tc_k < 1, R(rho(di)) Cc = Cc diag(exp(2 pi i tc_k)), and tc_k nonzero for every k. Suppose that the codimensions of the fixed spaces of the rho(dz(z)), z in Z, have the sum n. Then the sum over z in Z and k of te_{z,k} is equal to sum_k tc_k.
  Reader verdict: FAITHFUL
* alph_eq : Let A and C be complex n x n matrices, let det C be a unit, let t_k be real numbers with 0 <= t_k < 1 for all k, and let A C = C diag(exp(2 pi i t_k)). Then alph(A) = sum_k t_k. Here alph(A) is the sum, over the roots mu of the characteristic polynomial of A with multiplicity, of the fractional part of arg(mu)/(2 pi).
  Reader verdict: FAITHFUL
* rpG_cod : Let Gamma be a finite subgroup of GL_n(C), regarded as a representation on C^n by its matrices, and let w be in Gamma. Then n minus the dimension of the space of the vectors fixed by w is equal to the rank of the matrix 1 - w.
  Reader verdict: FAITHFUL
* lemma_angles : Let Z be a finite set of complex numbers, p : Y -> C \ Z a universal covering, j a continuous lift of the exponential function on Out(R_Z), and di the deck element with di j(w) = j(w + 2 pi i) for w in Out(R_Z). For each z in Z let dz(z) be a deck element that belongs to z. Let Gamma be a finite subgroup of GL_n(C) and rho a homomorphism from the deck group to Gamma. Suppose that the matrix rho(di) fixes no nonzero vector of C^n, and that the sum over z in Z of rk(1 - rho(dz(z))) is n. Then the sum over z in Z of alph(rho(dz(z))) is equal to alph(rho(di)), where alph(A) is the sum of the numbers a in [0,1) such that exp(2 pi i a) is an eigenvalue of A, with multiplicity. (Z can be empty, and Gamma need not be a reflection group.)
  Reader verdict: FAITHFUL
-/

/-! # Angles and degrees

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

variable {n : ℕ} {Z : Finset ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Bs Z} {j : ℂ → Y}

local notation "MM" => Matrix (Fin n) (Fin n) ℂ

theorem HolAt.inv0 {g : Y → ℂ} {y : Y} (hg : HolAt p g y) (h : g y ≠ 0) : HolAt p (fun y => (g y)⁻¹) y := by
  obtain ⟨F, a1, a2⟩ := hg
  exact ⟨fun t => (F t)⁻¹, a1.inv (by rw [← a2.self_of_nhds]; exact h), a2.mono fun y' e => by beta_reduce; rw [e]⟩

/-- an invariant function that is continuous in `t` at `z` is bounded near `z` -/
theorem bd_near (H : IsUCov Z p) {g : Y → ℂ} (hδ : ∀ (δ : deck p) y, g (δ • y) = g y) {z : ℂ} {δ : deck p} {r : ℝ} {l : ℂ → Y} (hd : IsDisc p z δ r l) {Θ : ℂ → ℂ} (hΘ : ContinuousAt Θ z)
    (h : ∀ w : ℂ, w.re < 0 → g (l w) = Θ (z + r * Complex.exp w)) : ∃ C, ∀ᶠ t in 𝓝[≠] z, ∀ y, (p y : ℂ) = t → ‖g y‖ ≤ C := by
  refine ⟨‖Θ z‖ + 1, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hd.pos), mem_nhdsWithin_of_mem_nhds (hΘ.norm.eventually_lt_const (lt_add_one _))] with t h1 h2 h3 y hy
  subst hy
  obtain ⟨δ', w, hw, h4, h5⟩ := hd.cov H h2 h1
  rw [← h4, hδ, h w hw, h5]; exact h3.le

/-- an invariant holomorphic function that is bounded near `Z` and tends to `0` at infinity is `0` -/
theorem inv_zero (H : IsUCov Z p) (hj : IsEnd p j) {g : Y → ℂ} (hG : ∀ y, HolAt p g y) (hδ : ∀ (δ : deck p) y, g (δ • y) = g y) (hb : ∀ z ∈ Z, ∃ C, ∀ᶠ t in 𝓝[≠] z, ∀ y, (p y : ℂ) = t → ‖g y‖ ≤ C)
    (h0 : Tendsto (fun w => g (j w)) (comap Complex.re atTop) (𝓝 0)) (y : Y) : g y = 0 := by
  obtain ⟨Φ, h1, h2⟩ := ydesc H hG hδ hb
  rw [h2]
  refine entire_zero h1 ?_ _
  refine (h0.comp log_tendsto).congr' ?_
  filter_upwards [log_tendsto.eventually (out_ev (RZ Z)), tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with t ht ht0
  rw [Function.comp, h2, hj.2 _ ht, Complex.exp_log (norm_pos_iff.mp ht0)]

section deg

variable {G : Type} [Group G] [Fintype G] {D : Rp (Fin n) G} {ρ : deck p →* G}

/-- the data of the global frame -/
structure GF (D : Rp (Fin n) G) (ρ : deck p →* G) (j : ℂ → Y) (dz : ℂ → deck p) (Ce : ℂ → MM) (te : ℂ → Fin n → ℝ) (Cc : MM) (b : Fin n → ℝ) (e : Fin n → ℤ) (F : Y → MM) (φ : ℂ → ℂ → MM) (K : ℂ → MM) (R1 : ℝ) : Prop where
  fr : FrO D ρ {t | t ∉ Z} F
  fin : ∀ z ∈ Z, ∃ r g, IsDisc p z (dz z) r g ∧ AnM (φ z) z ∧ IsUnit (φ z z).det ∧ ∀ w : ℂ, w.re < 0 → F (g w) = Ce z * diagonal (fun k => Complex.exp (te z k * w)) * φ z (z + r * Complex.exp w)
  an : AnM K 0
  det : IsUnit (K 0).det
  out : ∀ w : ℂ, R1 < w.re → w ∈ Out (RZ Z)
  inf : ∀ w : ℂ, R1 < w.re → F (j w) = Cc * diagonal (fun k => Complex.exp (b k * w)) * K (Complex.exp (-w)) * diagonal (fun k => Complex.exp (e k * w))

/-- the degree equation -/
theorem ydeg (H : IsUCov Z p) (hj : IsEnd p j) {dz : ℂ → deck p} {Ce : ℂ → MM} {te : ℂ → Fin n → ℝ} {Cc : MM} {b : Fin n → ℝ} {e : Fin n → ℤ} {F : Y → MM} {φ : ℂ → ℂ → MM} {K : ℂ → MM} {R1 : ℝ}
    (hCe : ∀ z ∈ Z, IsUnit (Ce z).det) (hte : ∀ z ∈ Z, ∀ k, 0 ≤ te z k) (hse : ∀ z ∈ Z, D.R (ρ (dz z)) * Ce z = Ce z * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * te z k)))
    (hCc : IsUnit Cc.det) (Q : GF D ρ j dz Ce te Cc b e F φ K R1) : ∑ k, b k + ∑ k, (e k : ℝ) = ∑ z ∈ Z, ∑ k, te z k := by
  classical
  haveI := H.sc
  set N := Fintype.card G with hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos
  have hl' : ∀ z, ∃ l : ℕ, z ∈ Z → (N : ℝ) * ∑ k, te z k = l := fun z => by
    by_cases hz : z ∈ Z
    · obtain ⟨l, hl⟩ := ang_nat (hCe z hz) (hte z hz) (hse z hz); exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose l hl using hl'
  let Pi : ℂ → ℂ := fun t => ∏ z ∈ Z, (t - z) ^ l z
  have hPi : ∀ t ∉ Z, Pi t ≠ 0 := fun t ht => Finset.prod_ne_zero_iff.mpr fun z hz => pow_ne_zero _ (sub_ne_zero.mpr fun h => ht (h ▸ hz))
  have hPia : ∀ t, AnalyticAt ℂ Pi t := fun t => Finset.analyticAt_fun_prod _ fun z _ => by fun_prop
  let g : Y → ℂ := fun y => (F y).det ^ N * (Pi (p y))⁻¹
  have hdet : ∀ y, (F y).det ≠ 0 := fun y => (Q.fr y (p y).2).2.2.ne_zero
  have hg0 : ∀ y, g y ≠ 0 := fun y => mul_ne_zero (pow_ne_zero _ (hdet y)) (inv_ne_zero (hPi _ (p y).2))
  have hgh : ∀ y, HolAt p g y := fun y => by
    obtain ⟨Fd, a1, a2⟩ := (Q.fr y (p y).2).2.1.det
    exact ⟨fun t => Fd t ^ N * (Pi t)⁻¹, (a1.pow N).mul ((hPia _).inv (hPi _ (p y).2)), a2.mono fun y' e => by simp only [g]; rw [show (F y').det = Fd (p y') from e]⟩
  have hgδ : ∀ (δ : deck p) y, g (δ • y) = g y := fun δ y => by
    simp only [g]
    rw [(Q.fr y (p y).2).1, det_mul, mul_pow, D.R_det_pow, one_mul, show p (δ • y) = p y from deck.proj_smul δ y]
  have hex : ∀ (t : Fin n → ℝ) (w : ℂ), (diagonal fun k => Complex.exp (t k * w)).det = Complex.exp ((∑ k, t k : ℝ) * w) := fun t w => by
    rw [det_diagonal, ← Complex.exp_sum, Complex.ofReal_sum, Finset.sum_mul]
  -- near a point of `Z`
  have hnear : ∀ z ∈ Z, ∃ r g', IsDisc p z (dz z) r g' ∧ ∃ Θ : ℂ → ℂ, ContinuousAt Θ z ∧ Θ z ≠ 0 ∧ ∀ w : ℂ, w.re < 0 → g (g' w) = Θ (z + r * Complex.exp w) := by
    intro z hz
    obtain ⟨r, g', hd, c1, c2, c3⟩ := Q.fin z hz
    have hr : (r : ℂ) ≠ 0 := by exact_mod_cast hd.pos.ne'
    let Θ : ℂ → ℂ := fun t => (Ce z).det ^ N * (φ z t).det ^ N * ((r : ℂ) ^ l z * ∏ z' ∈ Z.erase z, (t - z') ^ l z')⁻¹
    have hne : (r : ℂ) ^ l z * ∏ z' ∈ Z.erase z, (z - z') ^ l z' ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hr) (Finset.prod_ne_zero_iff.mpr fun z' hz' => pow_ne_zero _ (sub_ne_zero.mpr (Finset.ne_of_mem_erase hz').symm))
    refine ⟨r, g', hd, Θ, ?_, mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hCe z hz).ne_zero) (pow_ne_zero _ c2.ne_zero)) (inv_ne_zero hne), fun w hw => ?_⟩
    · exact (continuousAt_const.mul (c1.det.continuousAt.pow N)).mul (ContinuousAt.inv₀ (by fun_prop) hne)
    · simp only [g, Θ, Pi]
      have e1 : (p (g' w) : ℂ) = z + r * Complex.exp w := hd.lft.2 w hw
      rw [c3 w hw, e1, det_mul, det_mul, hex, ← Finset.mul_prod_erase Z _ hz, add_sub_cancel_left, mul_pow, mul_pow, mul_pow, ← Complex.exp_nat_mul]
      have e2 : (N : ℂ) * (((∑ k, te z k : ℝ) : ℂ) * w) = l z * w := by
        rw [← mul_assoc]; congr 1; exact_mod_cast hl z hz
      rw [e2, ← Complex.exp_nat_mul]
      have := Complex.exp_ne_zero (l z * w)
      simp only [mul_inv]; field_simp
  -- at infinity
  set κ : ℝ := N * (∑ k, b k + ∑ k, (e k : ℝ)) - ∑ z ∈ Z, (l z : ℝ) with hκ
  let Θ : ℂ → ℂ := fun u => Cc.det ^ N * (K u).det ^ N * (∏ z ∈ Z, (1 - z * u) ^ l z)⁻¹
  have hΘ0 : Θ 0 ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ hCc.ne_zero) (pow_ne_zero _ Q.det.ne_zero)) (inv_ne_zero (by simp))
  have hΘc : ContinuousAt Θ 0 := (continuousAt_const.mul (Q.an.det.continuousAt.pow N)).mul (ContinuousAt.inv₀ (by fun_prop) (by simp))
  have hinf : ∀ᶠ w in comap Complex.re atTop, g (j w) = Complex.exp (κ * w) * Θ (Complex.exp (-w)) := by
    filter_upwards [preimage_mem_comap (Ioi_mem_atTop R1)] with w hw
    simp only [g, Θ, Pi]
    have e1 : (p (j w) : ℂ) = Complex.exp w := hj.2 w (Q.out w hw)
    have h2 : ∀ z, (Complex.exp w - z) ^ l z = Complex.exp (l z * w) * (1 - z * Complex.exp (-w)) ^ l z := by
      intro z
      rw [Complex.exp_nat_mul, ← mul_pow, mul_sub, mul_one, mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    have e3 : (diagonal fun k => Complex.exp (e k * w)).det = Complex.exp ((∑ k, (e k : ℝ) : ℝ) * w) := by
      rw [← hex fun k => (e k : ℝ)]; push_cast; rfl
    rw [Q.inf w hw, e1, det_mul, det_mul, det_mul, hex, e3]
    simp only [h2]
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.sum_mul, mul_pow, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, mul_inv, ← Complex.exp_neg]
    have h3 : Complex.exp ((κ : ℂ) * w) = Complex.exp ((N : ℂ) * (((∑ k, b k : ℝ) : ℂ) * w)) * Complex.exp ((N : ℂ) * (((∑ k, (e k : ℝ) : ℝ) : ℂ) * w)) * Complex.exp (-((∑ z ∈ Z, (l z : ℂ)) * w)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; rw [hκ]; push_cast; ring
    rw [h3]; ring
  have hΘl : Tendsto (fun w : ℂ => Θ (Complex.exp (-w))) (comap Complex.re atTop) (𝓝 (Θ 0)) := hΘc.tendsto.comp eln
  obtain ⟨y0⟩ : Nonempty Y := inferInstance
  have hκ0 : κ = 0 := by
    rcases lt_trichotomy κ 0 with h | h | h
    · refine absurd (inv_zero H hj hgh hgδ (fun z hz => ?_) ?_ y0) (hg0 y0)
      · obtain ⟨r, g', hd, Θ', c1, -, c3⟩ := hnear z hz
        exact bd_near H hgδ hd c1 c3
      · have := (el h).mul hΘl
        rw [zero_mul] at this
        exact this.congr' (hinf.mono fun w hw => hw.symm)
    · exact h
    · refine absurd (inv_zero H hj (g := fun y => (g y)⁻¹) (fun y => (hgh y).inv0 (hg0 y)) (fun δ y => by rw [hgδ]) (fun z hz => ?_) ?_ y0) (inv_ne_zero (hg0 y0))
      · obtain ⟨r, g', hd, Θ', c1, c2, c3⟩ := hnear z hz
        exact bd_near H (g := fun y => (g y)⁻¹) (fun δ y => by rw [hgδ]) hd (c1.inv₀ c2) (fun w hw => by beta_reduce; rw [c3 w hw]; rfl)
      · have := (el (c := -κ) (by linarith)).mul (hΘl.inv₀ hΘ0)
        rw [zero_mul] at this
        refine this.congr' (hinf.mono fun w hw => ?_)
        beta_reduce
        rw [hw, mul_inv (Complex.exp _), ← Complex.exp_neg]; congr 2; push_cast; ring
  have h5 : (N : ℝ) * (∑ k, b k + ∑ k, (e k : ℝ)) = N * ∑ z ∈ Z, ∑ k, te z k := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun z hz => hl z hz]; linarith
  exact mul_left_cancel₀ hN0.ne' h5

/-- a column of the global frame is a `ρ`-function that is bounded near `Z` -/
theorem GF.col (H : IsUCov Z p) {dz : ℂ → deck p} {Ce : ℂ → MM} {te : ℂ → Fin n → ℝ} {Cc : MM} {b : Fin n → ℝ} {e : Fin n → ℤ} {F : Y → MM} {φ : ℂ → ℂ → MM} {K : ℂ → MM} {R1 : ℝ}
    (hte : ∀ z ∈ Z, ∀ k, 0 ≤ te z k) (Q : GF D ρ j dz Ce te Cc b e F φ K R1) (m : Fin n) : IsEqv D ρ (fun y i => F y i m) ∧ Bdd p (fun y i => F y i m) ∧ ∀ y, (fun i => F y i m) ≠ 0 := by
  have h1 : IsEqv D ρ (fun y i => F y i m) := ⟨fun y => (Q.fr y (p y).2).2.1.col m, fun δ y => by rw [(Q.fr y (p y).2).1]; rfl⟩
  refine ⟨h1, fun z hz => ?_, fun y h => (Q.fr y (p y).2).2.2.ne_zero (Matrix.det_eq_zero_of_column_eq_zero m fun i => congrFun h i)⟩
  obtain ⟨r, g', hd, c1, -, c3⟩ := Q.fin z hz
  obtain ⟨B, hB⟩ := colbd c1 m
  obtain ⟨A, hA, hA'⟩ := act_bd D
  let L := (Matrix.mulVecLin (Ce z)).toContinuousLinearMap
  refine ⟨A * (‖L‖ * B), ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hd.pos), mem_nhdsWithin_of_mem_nhds hB] with t t1 t2 t3 y hy
  subst hy
  obtain ⟨δ', w, hw, h4, h5⟩ := hd.cov H t2 t1
  rw [← h4, h1.eqv]
  refine (hA' _ _).trans (mul_le_mul_of_nonneg_left ?_ hA.le)
  have h6 : (fun i => F (g' w) i m) = L fun k => Complex.exp (te z k * w) * φ z (p y) k m := by
    rw [c3 w hw, h5, colmul]; rfl
  rw [h6]
  refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (t3 _ fun k => ?_) (norm_nonneg _))
  rw [Complex.norm_exp]
  have h7 : ((te z k : ℂ) * w).re = te z k * w.re := by simp
  rw [h7]; exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (hte z hz k) hw.le)

/-- one half of Lemma 7.2 -/
theorem yang_le (hBG : BGSplit) (H : IsUCov Z p) (hj : IsEnd p j) {δi : deck p} (hδi : IsDinf p j δi) {dz : ℂ → deck p} (hdz : ∀ z ∈ Z, IsLoop p z (dz z)) {Ce : ℂ → MM} {te : ℂ → Fin n → ℝ} {Cc : MM} {tc : Fin n → ℝ}
    (hCe : ∀ z ∈ Z, IsUnit (Ce z).det) (hte : ∀ z ∈ Z, ∀ k, 0 ≤ te z k) (hse : ∀ z ∈ Z, D.R (ρ (dz z)) * Ce z = Ce z * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * te z k)))
    (hCc : IsUnit Cc.det) (htc : ∀ k, tc k < 1) (hsc : D.R (ρ δi) * Cc = Cc * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * tc k))) : ∑ k, tc k ≤ ∑ z ∈ Z, ∑ k, te z k := by
  haveI := H.sc
  have hsb : D.R (ρ δi) * Cc = Cc * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * ((tc k - 1 : ℝ) : ℂ))) := by
    rw [hsc]; congr 2; funext k
    push_cast; rw [mul_sub, Complex.exp_sub, mul_one, Complex.exp_two_pi_mul_I, div_one]
  obtain ⟨e, F, φ, K, R1, y1, y2, y3, y4, y5, y6⟩ := yglue hBG H hj hδi hdz hCe hse hCc (b := fun k => tc k - 1) hsb
  have Q : GF D ρ j dz Ce te Cc (fun k => tc k - 1) e F φ K R1 := ⟨y1, y2, y3, y4, y5, y6⟩
  have he : ∀ m, 1 ≤ e m := by
    intro m
    by_contra hcon
    have hem : (e m : ℝ) ≤ 0 := by exact_mod_cast (by omega : e m ≤ 0)
    obtain ⟨c1, c2, c3⟩ := Q.col H hte m
    let gI : ℂ → Fin n → ℂ := fun w k => Complex.exp (((tc k - 1 : ℝ) : ℂ) * w) * (K (Complex.exp (-w)) k m * Complex.exp (e m * w))
    have hfI : ∀ w : ℂ, R1 < w.re → (fun i => F (j w) i m) = Cc *ᵥ gI w := by
      intro w hw
      rw [y6 w hw, Matrix.mul_assoc, colmul]
      simp only [mul_diagonal]; rfl
    have hH : ∀ k, Tendsto (fun w : ℂ => K (Complex.exp (-w)) k m) (comap Complex.re atTop) (𝓝 (K 0 k m)) := fun k => ((y3 k m).continuousAt.tendsto).comp eln
    have h1 : Tendsto gI (comap Complex.re atTop) (𝓝 0) := by
      rw [tendsto_pi_nhds]; intro k
      have h2 := (el (c := tc k - 1 + e m) (by linarith [htc k])).mul (hH k)
      rw [zero_mul] at h2
      refine h2.congr fun w => ?_
      simp only [gI]
      rw [show (((tc k - 1 + e m : ℝ)) : ℂ) * w = ((tc k - 1 : ℝ) : ℂ) * w + e m * w by push_cast; ring, Complex.exp_add]; ring
    have h2 : Tendsto (fun w i => F (j w) i m) (comap Complex.re atTop) (𝓝 0) := by
      have hcts : Continuous fun x : Fin n → ℂ => Cc *ᵥ x := by fun_prop
      have h3 := (hcts.tendsto 0).comp h1
      rw [mulVec_zero] at h3
      refine h3.congr' ?_
      filter_upwards [preimage_mem_comap (Ioi_mem_atTop R1)] with w hw
      exact (hfI w hw).symm
    obtain ⟨y0⟩ : Nonempty Y := inferInstance
    exact c3 y0 (zero_one H c1 c2 (inf_small H hj c1.eqv h2) y0)
  have hdeg := ydeg H hj hCe hte hse hCc Q
  have hsum : (n : ℝ) ≤ ∑ k, (e k : ℝ) := by
    calc (n : ℝ) = ∑ _k : Fin n, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun k _ => by exact_mod_cast he k
  rw [Finset.sum_sub_distrib] at hdeg
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_fin] at hdeg
  linarith

/-- the two angle sums are equal when the codimensions add up to `n` -/
theorem yang_eq (hBG : BGSplit) (H : IsUCov Z p) (hj : IsEnd p j) {δi : deck p} (hδi : IsDinf p j δi) {dz : ℂ → deck p} (hdz : ∀ z ∈ Z, IsLoop p z (dz z)) {Ce : ℂ → MM} {te : ℂ → Fin n → ℝ} {Cc : MM} {tc : Fin n → ℝ}
    (hCe : ∀ z ∈ Z, IsUnit (Ce z).det) (hte : ∀ z ∈ Z, ∀ k, 0 ≤ te z k ∧ te z k < 1) (hse : ∀ z ∈ Z, D.R (ρ (dz z)) * Ce z = Ce z * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * te z k)))
    (hce : ∀ z ∈ Z, (D.cod (ρ (dz z)) : ℝ) = ∑ k, if te z k = 0 then 0 else 1)
    (hCc : IsUnit Cc.det) (htc : ∀ k, 0 ≤ tc k ∧ tc k < 1) (hsc : D.R (ρ δi) * Cc = Cc * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * tc k)))
    (hpos : ∀ k, tc k ≠ 0) (hlen : ∑ z ∈ Z, D.cod (ρ (dz z)) = n) : ∑ z ∈ Z, ∑ k, te z k = ∑ k, tc k := by
  have tb0 : ∀ {t : Fin n → ℝ}, (∀ k, 0 ≤ t k ∧ t k < 1) → ∀ k, 0 ≤ tb t k := fun h k => by
    simp only [tb]; split_ifs
    · exact le_rfl
    · linarith [(h k).2]
  refine le_antisymm ?_ (yang_le hBG H hj hδi hdz hCe (fun z hz k => (hte z hz k).1) hse hCc (fun k => (htc k).2) hsc)
  have h1 := yang_le (D := D.bar) hBG H hj hδi hdz (Ce := fun z => (starRingEnd ℂ).mapMatrix (Ce z)) (te := fun z => tb (te z)) (fun z hz => bar_unit (hCe z hz)) (fun z hz => tb0 (hte z hz)) (fun z hz => bar_rel (hse z hz))
    (bar_unit hCc) (tc := tb tc) (fun k => by simp only [tb]; rw [if_neg (hpos k)]; linarith [lt_of_le_of_ne (htc k).1 (Ne.symm (hpos k))]) (bar_rel hsc)
  simp only [tb_sum] at h1
  rw [Finset.sum_sub_distrib, Finset.sum_congr rfl fun z hz => (hce z hz).symm, ← Nat.cast_sum, hlen] at h1
  have h2 : (∑ k, if tc k = 0 then (0 : ℝ) else 1) = n := by
    rw [Finset.sum_congr rfl fun k _ => if_neg (hpos k)]; simp
  linarith

end deg

/-! ## Lemma 7.2 -/
/-- `α(w)`: the sum of the numbers `α ∈ [0, 1)` such that `e^(2πi α)` is an eigenvalue of the matrix, with multiplicity (`tau μ` is the number in `[0, 1)` with `e^(2πi tau μ) = μ` for `|μ| = 1`) -/
noncomputable def alph (A : MM) : ℝ := (A.charpoly.roots.map tau).sum

theorem alph_eq {A C : MM} (hC : IsUnit C.det) {t : Fin n → ℝ} (ht : ∀ k, 0 ≤ t k ∧ t k < 1) (h : A * C = C * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * t k))) : alph A = ∑ k, t k := by
  have h1 : A = C * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * t k)) * C⁻¹ := by rw [← h, Matrix.mul_assoc, mul_nonsing_inv _ hC, Matrix.mul_one]
  have hu : IsUnit C := (Matrix.isUnit_iff_isUnit_det C).mpr hC
  have h2 : A.charpoly = ∏ k, (Polynomial.X - Polynomial.C (Complex.exp (2 * Real.pi * Complex.I * t k))) := by
    rw [h1]
    have := Matrix.charpoly_units_conj hu.unit (diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * t k)))
    rw [IsUnit.unit_spec] at this
    exact this.trans (Matrix.charpoly_diagonal _)
  have h3 : (∏ k, (Polynomial.X - Polynomial.C (Complex.exp (2 * Real.pi * Complex.I * t k)))).roots = Finset.univ.val.map fun k => Complex.exp (2 * Real.pi * Complex.I * t k) := by
    have := Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map fun k => Complex.exp (2 * Real.pi * Complex.I * t k))
    rwa [Multiset.map_map] at this
  rw [alph, h2, h3, Multiset.map_map]
  exact Finset.sum_congr rfl fun k _ => (tau_exp (t k)).trans (Int.fract_eq_self.mpr (ht k))

theorem rpG_cod (Γ : Subgroup (GL (Fin n) ℂ)) [Fintype Γ] (w : Γ) : (rpG Γ).cod w = (1 - mat w).rank := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (1 - mat w).mulVecLin
  have h2 : LinearMap.ker (1 - mat w).mulVecLin = (rpG Γ).fixS w := by
    ext x; rw [Rp.mem_fixS, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero, rpG_act]; exact eq_comm
  rw [h2, finrank_fintype_fun_eq_card] at h1
  rw [Matrix.rank, Rp.cod]; omega

/-- **Lemma 7.2 (spine:lem:angles)** for a general finite set `Z`, a finite group `Γ ⊆ GL(V)` and `ρ : Π_Z → Γ`: if `1` is not an eigenvalue of `ρ(δ_∞)` and `∑ rk(1 - ρ(δ_z)) = n`, then `∑ α(ρ(δ_z)) = α(ρ(δ_∞))`. -/
theorem lemma_angles (H : IsUCov Z p) (hj : IsEnd p j) {δi : deck p} (hδi : IsDinf p j δi) {dz : ℂ → deck p} (hdz : ∀ z ∈ Z, IsLoop p z (dz z)) {Γ : Subgroup (GL (Fin n) ℂ)} [Finite Γ] (ρ : deck p →* Γ)
    (h1 : ∀ x : Fin n → ℂ, mat (ρ δi) *ᵥ x = x → x = 0) (h2 : ∑ z ∈ Z, (1 - mat (ρ (dz z))).rank = n) : ∑ z ∈ Z, alph (mat (ρ (dz z))) = alph (mat (ρ δi)) := by
  haveI := Fintype.ofFinite Γ
  choose Ce te hCe hte hse hce using fun z : ℂ => (rpG Γ).spec (ρ (dz z))
  obtain ⟨Cc, tc, hCc, htc, hsc, -⟩ := (rpG Γ).spec (ρ δi)
  have h3 := yang_eq (D := rpG Γ) NCL.bgSplit H hj hδi hdz (fun z _ => hCe z) (fun z _ => hte z) (fun z _ => hse z) (fun z _ => hce z) hCc htc hsc (fun k hk => by
    have h4 := col_rel hsc k
    rw [hk] at h4
    exact col_ne hCc k (h1 _ (by simpa [rpG_act] using h4))) (by simp only [rpG_cod]; exact h2)
  refine Eq.trans ?_ (h3.trans (alph_eq hCc htc hsc).symm)
  exact Finset.sum_congr rfl fun z _ => alph_eq (hCe z) (hte z) (hse z)

end Printed

end ComplexParking
