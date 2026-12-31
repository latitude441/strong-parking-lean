/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Bundle.Degrees

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Lemma 7.1, "The Strong Parking Conjecture for reflection groups".

Objects. p: Y -> C - Z is the universal covering, j the end at infinity, Gamma a finite subgroup of GL_n(C) and rho a homomorphism from the deck group to Gamma. A rho-function g on Y is holomorphic (near each y a holomorphic function of p(y)) and satisfies g(d y) = rho(d) g(y). Let Cc be an invertible matrix with columns y_1, ..., y_n and beta_1, ..., beta_n real numbers. For an open set O of the projective line P^1 = C u {infinity} the sections over O (IsSec) are the functions g on Y that are rho-functions over O - Z - {infinity}, are bounded near each point of Z in O, and, if infinity is in O, whose coordinate k of g(j(w)) in the basis Cc is at most a constant times e^(beta_k Re w) for large Re w and 0 <= Im w <= 2 pi. This is the sheaf E_beta of the paper. A section of O(m) over O (IsO) is a holomorphic function a on O - {infinity} with a(t) = t^m Psi(1/t) near infinity, Psi holomorphic at 0, if infinity is in O. A splitting (IsSplit) with exponents m_k is a matrix function F on Y with F(y) invertible such that over each open O the sections are exactly the functions F(y) a(p(y)) with a_k a section of O(m_k), with a unique. The number N is a degree (IsDeg) if N = m_1 + ... + m_n for some splitting. A vector bundle (IsVB) is a sheaf with local bases of n sections. alph(A) is the sum of the numbers tau in [0,1) such that e^(2 pi i tau) is an eigenvalue of A, with multiplicity.

HolM.mulVec. Near y the matrix is Phi = F1(p) and the vector is g = F2(p) with F1, F2 holomorphic at p(y); so Phi g = (F1 F2)(p).
split_deg. Let F, F' be splittings with exponents m, m'. It is enough to show that the sum of the m' is at most the sum of the m; the other inequality follows by symmetry. The columns of F' are sections over C, so F' = F A with a matrix A of entire functions. Near infinity the columns multiplied by the powers t^(m'_k) are sections, so entry (i,k) of A is t^(m_i - m'_k) times a function that is holomorphic at infinity. So det A(t) = t^(sum m - sum m') times a function holomorphic at infinity. If the sum of the m' were larger, det A would tend to 0 at infinity, and an entire function that tends to 0 at infinity is 0 (entire_zero). But det A is not 0 because F and F' are invertible.
lemma_bundle. As Gamma is finite, each matrix rho(d) has finite order and is diagonalizable. For z in Z write rho(dz(z)) = C_z diag(e^(2 pi i e_k)) C_z^(-1) with e_k in [0,1). A holomorphic global frame is glued (lemma yglue): there is a holomorphic invertible matrix function F on Y with F(d y) = rho(d) F(y) such that near z it is C_z diag(e^(e_k log(t - z))) times a matrix that is holomorphic and invertible at z, and near infinity it is Cc diag(e^(beta_k w)) K(e^(-w)) diag(e^(e'_k w)) with t = e^w, K holomorphic and invertible at 0 and integers e'_k. The existence uses the splitting of holomorphic cocycles on P^1. The entries of the frame are such that a function g is a section over O if and only if psi = F^(-1) g is, as a function of t, of the required kind (lemma sec_split): psi is invariant under the deck group, so it is a function of t on O - Z; near z in Z the boundedness of g and the exponents in [0,1) give (t - z) psi(t) -> 0, so the singularity is removable; at infinity the growth condition on g gives psi_k(t) = t^(-e'_k) times a function holomorphic at infinity (lemma inf_form). Conversely such a psi gives a section, because e_k >= 0 near z, and because of the exponents beta at infinity. This is a splitting with m_k = -e'_k. The local bases of the bundle are the columns F_k over C and t^(m_k) F_k near infinity (lemma split_vb). The degree is found from det F (lemma ydeg). Let N be the order of Gamma. Then (det F)^N is invariant under the deck group, so it is a function of t; near z it is (t - z)^(N e(z)) times an invertible function, where e(z) = alph(rho(dz(z))) is the sum of the exponents at z and N e(z) is an integer. Divided by the product of these powers it is an entire function without zeros with the order N (sum beta_k + sum e'_k) - N (sum of the e(z)) at infinity, which must be 0. This gives sum m_k = -sum e'_k = sum beta_k - sum over z of alph(rho(dz(z))). In particular the right side is an integer. Last, let all beta_k < 0 and let g be a section over P^1. The function g is bounded near each point of Z, and tends to 0 at infinity by the growth condition (inf_form). For a coordinate s and a number T the product over gamma in Gamma of (T - (gamma g)_s) is invariant, so it is a function of t; it is bounded near Z and tends to T^N at infinity, so it is entire and bounded and has the constant value T^N. The choice T = g_s(y) makes one factor 0, so g_s(y) = 0 (lemma zero_one). The hypothesis that 1 is not an eigenvalue of rho(d_infinity) is not used in the proof.

=== STATEMENTS
* HolM.mulVec : If the matrix function Phi on Y is, near y, a holomorphic function of p(y), and the vector function g is so near y, then y -> Phi(y) g(y) is so near y.
  Reader verdict: FAITHFUL
* split_deg : Let p: Y -> C - Z be a universal covering and Sec any assignment of a set of functions Y -> C^n to each subset of P^1. If the integers N and N' are both degrees of Sec (each is the sum of the exponents of some splitting of Sec into line bundles O(m_k)), then N = N'.
  Reader verdict: FAITHFUL
* lemma_bundle : Let p: Y -> C - Z be a universal covering, j an end at infinity, d_inf a deck element of the loop at infinity for j, dz(z) a loop element at z for each z in Z, Gamma a finite subgroup of GL_n(C), rho a homomorphism from the deck group to Gamma, x = 0 the only vector with rho(d_inf) x = x (a hypothesis that is not used), Cc an invertible matrix and beta_k real numbers with rho(d_inf) Cc = Cc diag(e^(2 pi i beta_k)). Then the sheaf of the sections with the growth exponents beta (IsSec) is a vector bundle of rank n on P^1 (local bases); there is an integer N that is a degree of it with N = sum beta_k - sum over z in Z of alph(rho(dz(z))), where alph is the sum of the tau in [0,1) with e^(2 pi i tau) an eigenvalue, with multiplicity; and if all beta_k < 0, each section over the whole P^1 is 0 at all points of Y.
  Reader verdict: FAITHFUL
-/

/-! # Vector bundles on the projective line split

-/

set_option linter.unusedSectionVars false

set_option linter.style.haveILetI false

set_option linter.deprecated false

set_option autoImplicit false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder OnePoint

namespace ComplexParking

namespace Printed

open NCL NCL.CRG NCL.CRG.Rp ComplexParking.WellGen

open NCL.CRG.CDat

variable {n : ℕ} {Z : Finset ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Bs Z} {j : ℂ → Y}

local notation "MM" => Matrix (Fin n) (Fin n) ℂ

/-- the finite part of a subset of the projective line -/
def fp (O : Set (OnePoint ℂ)) : Set ℂ := {t | (t : OnePoint ℂ) ∈ O}

/-- the sections of the sheaf `ℰ_β` over the open set `O` of `ℙ¹ = ℂ ∪ {∞}`: the `ρ`-functions on `O ∖ (Z ∪ {∞})` that are bounded near every point of `Z ∩ O`; if `∞ ∈ O`, then `f(R, φ) = ∑ χ_i(R, φ) y_i` with `χ_i = O(R^(β_i))`
for `R → ∞`, uniformly for `0 ≤ φ ≤ 2π`. The basis `y_i` is the columns of `Cc`, and `χ = crd Cc f` -/
structure IsSec {Γ : Subgroup (GL (Fin n) ℂ)} (ρ : deck p →* Γ) (j : ℂ → Y) (Cc : MM) (β : Fin n → ℝ) (O : Set (OnePoint ℂ)) (g : Y → Fin n → ℂ) : Prop where
  rf : IsRF ρ {t | t ∈ fp O ∧ t ∉ Z} g
  bd : ∀ z ∈ Z, z ∈ fp O → BddNear Γ p g z
  gr : ∞ ∈ O → ∀ k, ∃ K R1 : ℝ, ∀ w : ℂ, R1 < w.re → 0 ≤ w.im → w.im ≤ 2 * Real.pi → ‖crd Cc (g (j w)) k‖ ≤ K * Real.exp (β k * w.re)

/-- the sections of the line bundle `𝒪(m)` over `O`: holomorphic functions on `O ∖ {∞}`; if `∞ ∈ O`, then `a(t) = t^m Ψ(1/t)` near `∞` with `Ψ` holomorphic at `0`. For `m = 0` these are the holomorphic functions on `O` -/
structure IsO (m : ℤ) (O : Set (OnePoint ℂ)) (a : ℂ → ℂ) : Prop where
  hol : DifferentiableOn ℂ a (fp O)
  inf : ∞ ∈ O → ∃ Ψ : ℂ → ℂ, AnalyticAt ℂ Ψ 0 ∧ ∀ᶠ t in Bornology.cobounded ℂ, a t = t ^ m * Ψ t⁻¹

/-- a splitting `𝒪(m_1) ⊕ ... ⊕ 𝒪(m_n) ≅ ℰ` of the sheaf with the sections `Sec`: over each open set `O` the sections are the functions `F(y) a(t(y))`, where `a_k` is a section of `𝒪(m_k)`, and `a` is unique -/
structure IsSplit (p : Y → Bs Z) (Sec : Set (OnePoint ℂ) → (Y → Fin n → ℂ) → Prop) (m : Fin n → ℤ) (F : Y → MM) : Prop where
  unit : ∀ y, IsUnit (F y).det
  iff : ∀ O, IsOpen O → ∀ g : Y → Fin n → ℂ, Sec O g ↔ ∃ a : Fin n → ℂ → ℂ, (∀ k, IsO (m k) O (a k)) ∧ ∀ y, (p y : ℂ) ∈ fp O → g y = F y *ᵥ fun k => a k (p y)
  uniq : ∀ O, IsOpen O → ∀ a a' : Fin n → ℂ → ℂ, (∀ k, IsO (m k) O (a k)) → (∀ k, IsO (m k) O (a' k)) → (∀ y, (p y : ℂ) ∈ fp O → (F y *ᵥ fun k => a k (p y)) = F y *ᵥ fun k => a' k (p y)) → ∀ k, ∀ t ∈ fp O, a k t = a' k t

/-- the sheaf with the sections `Sec` is a holomorphic vector bundle of rank `n`: each point of `ℙ¹` has an open neighbourhood `U` with `n` sections `s_k` over `U` that are a basis: over each open `O ⊆ U` each section is `∑ a_k s_k` with
unique holomorphic functions `a_k` on `O`, and each such sum is a section -/
def IsVB (p : Y → Bs Z) (Sec : Set (OnePoint ℂ) → (Y → Fin n → ℂ) → Prop) : Prop :=
  ∀ x : OnePoint ℂ, ∃ U : Set (OnePoint ℂ), IsOpen U ∧ x ∈ U ∧ ∃ s : Fin n → Y → Fin n → ℂ, (∀ k, Sec U (s k)) ∧ ∀ O, IsOpen O → O ⊆ U →
    (∀ g : Y → Fin n → ℂ, Sec O g ↔ ∃ a : Fin n → ℂ → ℂ, (∀ k, IsO 0 O (a k)) ∧ ∀ y, (p y : ℂ) ∈ fp O → g y = ∑ k, a k (p y) • s k y) ∧
    ∀ a a' : Fin n → ℂ → ℂ, (∀ k, IsO 0 O (a k)) → (∀ k, IsO 0 O (a' k)) → (∀ y, (p y : ℂ) ∈ fp O → ∑ k, a k (p y) • s k y = ∑ k, a' k (p y) • s k y) → ∀ k, ∀ t ∈ fp O, a k t = a' k t

/-- the degree of the bundle: the sum of the `m_k` for a splitting into line bundles `𝒪(m_k)` (it does not depend on the splitting, `split_deg`) -/
def IsDeg (p : Y → Bs Z) (Sec : Set (OnePoint ℂ) → (Y → Fin n → ℂ) → Prop) (N : ℤ) : Prop := ∃ m F, IsSplit p Sec m F ∧ ∑ k, m k = N

/-! ## open sets of the projective line -/
theorem fp_open {O : Set (OnePoint ℂ)} (h : IsOpen O) : IsOpen (fp O) := (OnePoint.isOpen_def.mp h).2

theorem fp_inf {O : Set (OnePoint ℂ)} (h : IsOpen O) (h1 : ∞ ∈ O) : ∀ᶠ t in Bornology.cobounded ℂ, t ∈ fp O := by
  have h2 := ((OnePoint.isOpen_def.mp h).1 h1).isBounded
  rw [Bornology.isBounded_def, compl_compl] at h2
  exact h2

theorem fin_open : IsOpen ({∞}ᶜ : Set (OnePoint ℂ)) := isClosed_singleton.isOpen_compl

theorem nz_open : IsOpen ({((0 : ℂ) : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ)) := isClosed_singleton.isOpen_compl

theorem fp_cont {O : Set (OnePoint ℂ)} (h : IsOpen O) (H : IsUCov Z p) {a a' : ℂ → ℂ} (h1 : DifferentiableOn ℂ a (fp O)) (h2 : DifferentiableOn ℂ a' (fp O)) (h3 : ∀ y, (p y : ℂ) ∈ fp O → a (p y) = a' (p y)) : ∀ t ∈ fp O, a t = a' t := by
  intro t ht
  have hn := (fp_open h).mem_nhds ht
  have e1 := ((h1.differentiableAt hn).continuousAt.tendsto).mono_left (nhdsWithin_le_nhds (s := {t}ᶜ))
  have e2 := ((h2.differentiableAt hn).continuousAt.tendsto).mono_left (nhdsWithin_le_nhds (s := {t}ᶜ))
  refine tendsto_nhds_unique (e1.congr' ?_) e2
  have h4 : ∀ᶠ u in 𝓝[≠] t, u ∉ Z := by
    obtain ⟨r, hr, hr'⟩ := loop_rad Z t
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hr)] with u hu1 hu2 hu3
    have := hr' u hu3 hu1
    rw [Metric.mem_ball, dist_eq_norm] at hu2; linarith
  filter_upwards [h4, mem_nhdsWithin_of_mem_nhds hn] with u hu hu'
  obtain ⟨y, hy⟩ := H.surj ⟨u, hu⟩
  obtain rfl : (p y : ℂ) = u := congrArg Subtype.val hy
  exact h3 y hu'

theorem pushE {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (H : IsUCov Z p) {φ : ℂ → E} {Φ : Y → E} {y : Y} (h1 : HolAt p Φ y) (h2 : ∀ᶠ y' in 𝓝 y, φ (p y') = Φ y') : AnalyticAt ℂ φ (p y) := by
  obtain ⟨F, a1, a2⟩ := h1
  refine a1.congr ?_
  obtain ⟨U, hU, hUo, hyU⟩ := mem_nhds_iff.mp (a2.and h2)
  have h3 : IsOpen (Subtype.val '' (p '' U)) := (bs_open Z).isOpenMap_subtype_val _ (H.cov.isLocalHomeomorph.isOpenMap U hUo)
  filter_upwards [h3.mem_nhds ⟨p y, ⟨y, hyU, rfl⟩, rfl⟩] with t' ht'
  obtain ⟨-, ⟨y', hy', rfl⟩, rfl⟩ := ht'
  rw [(hU hy').2, (hU hy').1]

theorem HolM.mulVec {Φ : Y → MM} {g : Y → Fin n → ℂ} {y : Y} (h1 : HolM p Φ y) (h2 : HolAt p g y) : HolAt p (fun y => Φ y *ᵥ g y) y := by
  obtain ⟨F, a1, a2⟩ := h1
  obtain ⟨F', b1, b2⟩ := h2
  refine ⟨fun t => F t *ᵥ F' t, analyticAt_pi_iff.mpr fun i => ?_, by filter_upwards [a2, b2] with y' e e'; rw [e, e']⟩
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.analyticAt_fun_sum _ fun k _ => (a1 i k).mul (analyticAt_pi_iff.mp b1 k)

section bun

variable {Γ : Subgroup (GL (Fin n) ℂ)} [Fintype Γ] {ρ : deck p →* Γ}

/-- a vector in terms of the frame, near a point of `Z`: the singularity is weaker than a pole -/
theorem weak_sing {φ : ℂ → ℂ} {z : ℂ} (h : Tendsto (fun t => φ t * (t - z)) (𝓝[≠] z) (𝓝 0)) : (fun t => φ t - φ z) =o[𝓝[≠] z] fun t => (t - z)⁻¹ := by
  rw [Asymptotics.isLittleO_iff_tendsto' (by filter_upwards [self_mem_nhdsWithin] with t ht h0; exact absurd (sub_eq_zero.mp (inv_eq_zero.mp h0)) ht)]
  have h1 : Tendsto (fun t : ℂ => φ z * (t - z)) (𝓝[≠] z) (𝓝 0) := by
    have : ContinuousAt (fun t : ℂ => φ z * (t - z)) z := by fun_prop
    have := this.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))
    simpa using this
  have h2 := h.sub h1
  rw [sub_zero] at h2
  exact h2.congr fun t => by rw [div_inv_eq_mul]; ring

theorem sec_split (H : IsUCov Z p) (hj : IsEnd p j) {δi : deck p} (hδi : IsDinf p j δi) {dz : ℂ → deck p} {Ce : ℂ → MM} {te : ℂ → Fin n → ℝ} {Cc : MM} {β : Fin n → ℝ} {e : Fin n → ℤ} {F : Y → MM} {φ : ℂ → ℂ → MM} {K : ℂ → MM} {R1 : ℝ}
    (hCe : ∀ z ∈ Z, IsUnit (Ce z).det) (hte : ∀ z ∈ Z, ∀ k, 0 ≤ te z k ∧ te z k < 1) (hCc : IsUnit Cc.det) (hsc : (rpG Γ).R (ρ δi) * Cc = Cc * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * β k)))
    (Q : GF (rpG Γ) ρ j dz Ce te Cc β e F φ K R1) : IsSplit p (IsSec ρ j Cc β) (fun k => -e k) F := by
  classical
  have hF : ∀ y, IsUnit (F y).det := fun y => (Q.fr y (p y).2).2.2
  have hinj : ∀ y, ∀ x x' : Fin n → ℂ, F y *ᵥ x = F y *ᵥ x' → x = x' := fun y x x' hx => by
    have := congrArg (fun u => (F y)⁻¹ *ᵥ u) hx
    simpa only [mulVec_mulVec, nonsing_inv_mul _ (hF y), one_mulVec] using this
  refine ⟨hF, fun O hO g => ⟨fun hg => ?_, ?_⟩, fun O hO a a' ha ha' he k => fp_cont hO H (ha k).hol (ha' k).hol fun y hy => congrFun (hinj y _ _ (he y hy)) k⟩
  · -- the coordinates of a section
    let ψ : ℂ → Fin n → ℂ := fun t => if ht : t ∉ Z then (F (H.surj ⟨t, ht⟩).choose)⁻¹ *ᵥ g (H.surj ⟨t, ht⟩).choose else 0
    have hψ : ∀ y, (p y : ℂ) ∈ fp O → ψ (p y) = (F y)⁻¹ *ᵥ g y := fun y hy => by
      have h1 : ψ (p y) = (F (H.surj ⟨p y, (p y).2⟩).choose)⁻¹ *ᵥ g (H.surj ⟨p y, (p y).2⟩).choose := dif_pos (p y).2
      obtain ⟨δ, h2⟩ := H.trans (y := y) (y' := (H.surj ⟨p y, (p y).2⟩).choose) (H.surj ⟨p y, (p y).2⟩).choose_spec.symm
      rw [h1, ← h2, (Q.fr y (p y).2).1, hg.rf.eqv δ y ⟨hy, (p y).2⟩, Matrix.mul_inv_rev, ← rpG_R, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ ((rpG Γ).R_det _), Matrix.mul_one]
    have hψa : ∀ t ∈ fp O, t ∉ Z → ∀ k, DifferentiableAt ℂ (fun t => ψ t k) t := fun t ht hz k => by
      obtain ⟨y, hy⟩ := H.surj ⟨t, hz⟩
      obtain rfl : (p y : ℂ) = t := congrArg Subtype.val hy
      have h1 := pushE H (φ := ψ) (((Q.fr y (p y).2).2.1.inv (hF y)).mulVec (hg.rf.hol y ⟨ht, hz⟩)) (by
        filter_upwards [(pcont H).continuousAt ((fp_open hO).mem_nhds ht)] with y' hy'
        exact hψ y' hy')
      exact (analyticAt_pi_iff.mp h1 k).differentiableAt
    -- the singularity at a point of `Z`
    have hsing : ∀ z ∈ Z, z ∈ fp O → ∀ k, Tendsto (fun t => ψ t k * (t - z)) (𝓝[≠] z) (𝓝 0) := by
      intro z hz hzO k
      obtain ⟨r, l, hd, c1, c2, c3⟩ := Q.fin z hz
      obtain ⟨C, hC⟩ := hg.bd z hz hzO
      have hφi : ∀ i, ContinuousAt (fun t => (φ z t)⁻¹ k i) z := fun i => ((c1.inv c2) k i).continuousAt
      obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 < B ∧ ∀ x i, ‖((Ce z)⁻¹ *ᵥ x) i‖ ≤ B * ‖x‖ := by
        let L := (Matrix.mulVecLin (Ce z)⁻¹).toContinuousLinearMap
        refine ⟨‖L‖ + 1, by positivity, fun x k => (norm_le_pi_norm ((Ce z)⁻¹ *ᵥ x) k).trans ?_⟩
        refine (L.le_opNorm x).trans ?_
        nlinarith [norm_nonneg x]
      have hlim : Tendsto (fun t : ℂ => ∑ i, ‖(φ z t)⁻¹ k i‖ * (B * C) * (r * (‖t - z‖ / r) ^ (1 - te z i))) (𝓝[≠] z) (𝓝 0) := by
        have h1 : ContinuousAt (fun t : ℂ => ∑ i, ‖(φ z t)⁻¹ k i‖ * (B * C) * (r * (‖t - z‖ / r) ^ (1 - te z i))) z := by
          refine tendsto_finsetSum _ fun i _ => ?_
          refine ((hφi i).norm.mul continuousAt_const).mul (continuousAt_const.mul (ContinuousAt.rpow_const (by fun_prop) (Or.inr ?_)))
          linarith [(hte z hz i).2]
        have h2 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))
        have h3 : (∑ i, ‖(φ z z)⁻¹ k i‖ * (B * C) * (r * (‖z - z‖ / r) ^ (1 - te z i))) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [sub_self, norm_zero, zero_div, Real.zero_rpow (by linarith [(hte z hz i).2]), mul_zero, mul_zero]
        rwa [h3] at h2
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hd.pos), hC, mem_nhdsWithin_of_mem_nhds ((fp_open hO).mem_nhds hzO)] with t t1 t2 t3 t4
      have htZ : t ∉ Z := fun h => by
        have := hd.sep t h t1
        rw [Metric.mem_ball, dist_eq_norm] at t2; linarith
      obtain ⟨y, hy⟩ := H.surj ⟨t, htZ⟩
      obtain rfl : (p y : ℂ) = t := congrArg Subtype.val hy
      obtain ⟨δ', w, hw, -, h5⟩ := hd.cov H t2 t1
      have e1 : (p (l w) : ℂ) = p y := (hd.lft.2 w hw).trans h5
      have h6 := hψ (l w) (by rw [e1]; exact t4)
      rw [e1] at h6
      have hdi : (diagonal fun k => Complex.exp (te z k * w))⁻¹ = diagonal fun k => Complex.exp (-(te z k * w)) := by
        refine Matrix.inv_eq_left_inv ?_
        rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
        rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      have h7 : ψ (p y) k = ∑ i, (φ z (p y))⁻¹ k i * (Complex.exp (-(te z i * w)) * ((Ce z)⁻¹ *ᵥ g (l w)) i) := by
        rw [h6, c3 w hw, h5, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hdi, ← mulVec_mulVec, ← mulVec_mulVec]
        simp only [Matrix.mulVec, dotProduct, diagonal_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1; simp
      have h8 : ‖(p y : ℂ) - z‖ = r * Real.exp w.re := by
        rw [← h5, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hd.pos.le, Complex.norm_exp]
      have h9 : ‖g (l w)‖ ≤ C := by have := t3 (l w) e1 1; rwa [mat_one, one_mulVec] at this
      rw [h7, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul, norm_mul, norm_mul, h8, Complex.norm_exp, mul_div_cancel_left₀ _ hd.pos.ne', ← Real.exp_mul]
      have e2 : (-((te z i : ℂ) * w)).re = -(te z i * w.re) := by simp
      rw [e2]
      calc ‖(φ z (p y))⁻¹ k i‖ * (Real.exp (-(te z i * w.re)) * ‖((Ce z)⁻¹ *ᵥ g (l w)) i‖) * (r * Real.exp w.re)
          ≤ ‖(φ z (p y))⁻¹ k i‖ * (Real.exp (-(te z i * w.re)) * (B * C)) * (r * Real.exp w.re) := by
            have := hd.pos.le
            gcongr
            exact (hB _ i).trans (mul_le_mul_of_nonneg_left h9 hB0.le)
        _ = ‖(φ z (p y))⁻¹ k i‖ * (B * C) * (r * (Real.exp (-(te z i * w.re)) * Real.exp w.re)) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 3; ring
    let a : Fin n → ℂ → ℂ := fun k t => if t ∈ Z then limUnder (𝓝[≠] t) (fun t => ψ t k) else ψ t k
    have hap : ∀ y, (p y : ℂ) ∈ fp O → (fun k => a k (p y)) = (F y)⁻¹ *ᵥ g y := fun y hy => by
      rw [← hψ y hy]; funext k; exact if_neg (p y).2
    refine ⟨a, fun k => ⟨fun t ht => DifferentiableAt.differentiableWithinAt ?_, fun hinf => ?_⟩, fun y hy => by rw [hap y hy, mulVec_mulVec, mul_nonsing_inv _ (hF y), one_mulVec]⟩
    · by_cases hz : t ∈ Z
      · obtain ⟨r, hr, hr'⟩ := loop_rad Z t
        have hs : Metric.ball t r ∩ fp O ∈ 𝓝 t := inter_mem (Metric.ball_mem_nhds _ hr) ((fp_open hO).mem_nhds ht)
        have hZ : ∀ u ∈ (Metric.ball t r ∩ fp O) \ {t}, u ∉ Z := fun u hu hu' => by
          have h1 := hr' u hu' hu.2
          have h2 := Metric.mem_ball.mp hu.1.1
          rw [dist_eq_norm] at h2; linarith
        have h1 := Complex.differentiableOn_update_limUnder_of_isLittleO (f := fun t => ψ t k) hs (fun u hu => (hψa u hu.1.2 (hZ u hu) k).differentiableWithinAt) (weak_sing (hsing t hz ht k))
        refine (h1.differentiableAt hs).congr_of_eventuallyEq ?_
        filter_upwards [hs] with u hu
        by_cases h2 : u = t
        · subst h2; simp only [a, if_pos hz, Function.update_self]
        · simp only [a, if_neg (hZ u ⟨hu, h2⟩), Function.update_of_ne h2]
      · refine (hψa t ht hz k).congr_of_eventuallyEq ?_
        filter_upwards [(bs_open Z).mem_nhds hz] with u hu
        exact if_neg hu
    · -- infinity
      choose KK RR hKR using hg.gr hinf
      obtain ⟨R2, -, hR2⟩ := ((atTop_basis_Ioi).comap Complex.re).eventually_iff.mp ((log_tendsto.eventually (out_ev (RZ Z))).and (fp_inf hO hinf) |> fun h => (show ∀ᶠ w in comap Complex.re atTop, Complex.exp w ∈ fp O from by
        have h1 : Tendsto Complex.exp (comap Complex.re atTop) (Bornology.cobounded ℂ) := by
          rw [← comap_norm_atTop, tendsto_comap_iff]
          refine ((Real.tendsto_exp_atTop).comp tendsto_comap).congr fun w => ?_
          rw [Function.comp, Function.comp, Complex.norm_exp]
        exact h1.eventually (fp_inf hO hinf)))
      set R3 := max (max R1 R2) (Finset.univ.sup' ⟨k, Finset.mem_univ k⟩ RR) with hR3
      have q1 : ∀ w : ℂ, R3 < w.re → w ∈ Out (RZ Z) := fun w hw => Q.out w (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hw)
      have q2 : ∀ w : ℂ, R3 < w.re → (p (j w) : ℂ) ∈ fp O := fun w hw => by
        rw [hj.2 w (q1 w hw)]; exact hR2 (x := w) (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hw)
      have q3 : ∀ i, ∀ w : ℂ, R3 < w.re → RR i < w.re := fun i w hw => lt_of_le_of_lt ((Finset.le_sup' RR (Finset.mem_univ i)).trans (le_max_right _ _)) hw
      have := fun i => inf_form (D := rpG Γ) (g := g) H hj hδi (R1 := R3) (K := KK i) (fun w hw => hg.rf.hol _ ⟨q2 w hw, (p _).2⟩) (fun w hw => hg.rf.eqv δi _ ⟨q2 w hw, (p _).2⟩) hCc hsc q1 i (fun w hw => hKR i w (q3 i w hw))
      choose P hP1 hP2 using this
      refine ⟨fun u => ∑ i, (K u)⁻¹ k i * P i u, Finset.analyticAt_fun_sum _ fun i _ => ((Q.an.inv Q.det) k i).mul (hP1 i), ?_⟩
      have hlog : ∀ᶠ t in Bornology.cobounded ℂ, R3 < (Complex.log t).re := log_tendsto.eventually ((eventually_gt_atTop R3).comap Complex.re)
      filter_upwards [hlog, tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with t ht ht0
      have ht0' : t ≠ 0 := norm_pos_iff.mp ht0
      set w := Complex.log t with hw
      have het : Complex.exp w = t := Complex.exp_log ht0'
      have e1 : (p (j w) : ℂ) = t := by rw [hj.2 w (q1 w ht), het]
      have h1 := congrFun (hap (j w) (q2 w ht)) k
      rw [e1] at h1
      have hd1 : ∀ c : Fin n → ℂ, (diagonal fun k => Complex.exp (c k * w))⁻¹ = diagonal fun k => Complex.exp (-(c k * w)) := fun c => by
        refine Matrix.inv_eq_left_inv ?_
        rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
        rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      rw [h1, Q.inf w (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) ht), Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hd1 (fun k => (e k : ℂ)), hd1 (fun k => (β k : ℂ)), ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_diagonal,
        _root_.zpow_neg, ← het, ← Complex.exp_int_mul, ← Complex.exp_neg, ← Complex.exp_neg]
      congr 1
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mulVec_diagonal, show (Cc⁻¹ *ᵥ g (j w)) i = crd Cc (g (j w)) i from rfl, hP2 i w ht, ← mul_assoc (Complex.exp _), ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  · -- each combination is a section
    rintro ⟨a, ha, hga⟩
    have hdK := act_bd (rpG Γ)
    obtain ⟨A, hA, hA'⟩ := hdK
    refine ⟨⟨fun y hy => ?_, fun δ y hy => ?_⟩, fun z hz hzO => ?_, fun hinf k => ?_⟩
    · have h1 : HolAt p (fun y => F y *ᵥ fun k => a k (p y)) y := (Q.fr y (p y).2).2.1.mulVec ⟨fun t k => a k t, analyticAt_pi_iff.mpr fun k => (((ha k).hol.analyticOnNhd (fp_open hO)) _ hy.1), Eventually.of_forall fun _ => rfl⟩
      obtain ⟨G', b1, b2⟩ := h1
      refine ⟨G', b1, ?_⟩
      filter_upwards [b2, (pcont H).continuousAt ((fp_open hO).mem_nhds hy.1)] with y' e1 e2
      rw [← e1, hga y' e2]
    · have e1 : p (δ • y) = p y := deck.proj_smul δ y
      rw [hga (δ • y) (by rw [e1]; exact hy.1), hga y hy.1, e1, (Q.fr y (p y).2).1, rpG_R, mulVec_mulVec]
    · have h1 : ∀ i, ∃ C, ∀ᶠ t in 𝓝[≠] z, ∀ y, (p y : ℂ) = t → ‖(fun k => F y k i)‖ ≤ C := fun i => (Q.col H (fun z hz k => (hte z hz k).1) i).2.1 z hz
      choose C hC using h1
      have h2 : ∀ i, ContinuousAt (a i) z := fun i => ((ha i).hol.differentiableAt ((fp_open hO).mem_nhds hzO)).continuousAt
      refine ⟨A * ∑ i, (‖a i z‖ + 1) * C i, ?_⟩
      filter_upwards [eventually_all.mpr hC, eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds ((h2 i).norm.eventually_lt_const (lt_add_one _)), mem_nhdsWithin_of_mem_nhds ((fp_open hO).mem_nhds hzO)] with t t1 t2 t3 y hy w
      subst hy
      refine (hA' w (g y)).trans (mul_le_mul_of_nonneg_left ?_ hA.le)
      rw [hga y t3]
      have h3 : (F y *ᵥ fun k => a k (p y)) = ∑ i, a i (p y) • fun k => F y k i := by
        funext k; rw [Finset.sum_apply, Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [h3]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul]
      have h4 := t2 i
      exact mul_le_mul (le_of_lt h4) (t1 i y rfl) (norm_nonneg _) (by positivity)
    · choose Ψ hΨ1 hΨ2 using fun k => (ha k).inf hinf
      have hc : ContinuousAt (fun u => ∑ i, K u k i * Ψ i u) 0 := (Finset.analyticAt_fun_sum _ fun i _ => (Q.an k i).mul (hΨ1 i)).continuousAt
      have h1 := (hc.tendsto.comp eln).norm.eventually_lt_const (lt_add_one _)
      have hex : Tendsto Complex.exp (comap Complex.re atTop) (Bornology.cobounded ℂ) := by
        rw [← comap_norm_atTop, tendsto_comap_iff]
        refine ((Real.tendsto_exp_atTop).comp tendsto_comap).congr fun w => ?_
        rw [Function.comp, Function.comp, Complex.norm_exp]
      have h2 := hex.eventually ((eventually_all.mpr hΨ2).and (fp_inf hO hinf))
      obtain ⟨R2, -, hR2⟩ := ((atTop_basis_Ioi).comap Complex.re).eventually_iff.mp (h1.and h2)
      refine ⟨‖∑ i, K 0 k i * Ψ i 0‖ + 1, max R1 R2, fun w hw _ _ => ?_⟩
      obtain ⟨h3, h4, h5⟩ := hR2 (x := w) (lt_of_le_of_lt (le_max_right _ _) hw)
      have hw1 : R1 < w.re := lt_of_le_of_lt (le_max_left _ _) hw
      have e1 : (p (j w) : ℂ) = Complex.exp w := hj.2 w (Q.out w hw1)
      have h6 : crd Cc (g (j w)) k = Complex.exp (β k * w) * ∑ i, K (Complex.exp (-w)) k i * Ψ i (Complex.exp (-w)) := by
        rw [hga (j w) (by rw [e1]; exact h5), e1, Q.inf w hw1, crd, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ hCc, Matrix.one_mul, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_diagonal]
        congr 1
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mulVec_diagonal, h4 i, _root_.zpow_neg, ← Complex.exp_int_mul, ← Complex.exp_neg, ← Complex.exp_neg, ← mul_assoc (Complex.exp _), ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
      rw [h6, norm_mul, mul_comm, Complex.norm_exp]
      have e2 : ((β k : ℂ) * w).re = β k * w.re := by simp
      rw [e2]
      exact mul_le_mul_of_nonneg_right (le_of_lt h3) (Real.exp_pos _).le

end bun

/-! ## from a splitting to local bases; the degree is well defined -/
theorem isO_shift {O : Set (OnePoint ℂ)} (h0 : (0 : ℂ) ∉ fp O) {m m' : ℤ} {a : ℂ → ℂ} (ha : IsO m O a) : IsO (m + m') O fun t => t ^ m' * a t := by
  refine ⟨fun t ht => ?_, fun hi => ?_⟩
  · have ht0 : t ≠ 0 := fun h => h0 (h ▸ ht)
    exact ((differentiableAt_zpow.mpr (Or.inl ht0)).differentiableWithinAt).mul (ha.hol t ht)
  · obtain ⟨Ψ, h1, h2⟩ := ha.inf hi
    refine ⟨Ψ, h1, ?_⟩
    filter_upwards [h2, tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with t e1 e2
    rw [e1, ← mul_assoc, ← zpow_add₀ (norm_pos_iff.mp e2), add_comm]

theorem isO_const {O : Set (OnePoint ℂ)} (hi : ∞ ∉ O) (m : ℤ) (c : ℂ) : IsO m O fun _ => c := ⟨differentiableOn_const c, fun h => absurd h hi⟩

theorem isO_iff {O : Set (OnePoint ℂ)} (hi : ∞ ∉ O) (m m' : ℤ) {a : ℂ → ℂ} (h : IsO m O a) : IsO m' O a := ⟨h.hol, fun h => absurd h hi⟩

theorem split_vb (H : IsUCov Z p) {Sec : Set (OnePoint ℂ) → (Y → Fin n → ℂ) → Prop} {m : Fin n → ℤ} {F : Y → MM} (Q : IsSplit p Sec m F) : IsVB p Sec := by
  classical
  have hsum : ∀ y (x : Fin n → ℂ), F y *ᵥ x = ∑ k, x k • fun i => F y i k := fun y x => by
    funext i; rw [Finset.sum_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  intro x
  by_cases hx : x = ∞
  · subst hx
    -- near infinity the basis is `t^(m_k) F_k`
    refine ⟨{((0 : ℂ) : OnePoint ℂ)}ᶜ, nz_open, by simp, fun k y => (p y : ℂ) ^ m k • fun i => F y i k, fun k => ?_, fun O hO hOU => ?_⟩
    · refine (Q.iff _ nz_open _).mpr ⟨fun l t => if l = k then t ^ m k else 0, fun l => ?_, fun y _ => ?_⟩
      · by_cases hl : l = k
        · subst hl; simp only [if_true]
          have h1 : IsO 0 ({((0 : ℂ) : OnePoint ℂ)}ᶜ) fun _ => (1 : ℂ) := ⟨differentiableOn_const _, fun _ => ⟨fun _ => 1, analyticAt_const, Eventually.of_forall fun t => by simp⟩⟩
          simpa using isO_shift (m' := m l) (by simp [fp]) h1
        · simp only [if_neg hl]
          exact ⟨differentiableOn_const _, fun _ => ⟨fun _ => 0, analyticAt_const, Eventually.of_forall fun t => by simp⟩⟩
      · rw [hsum]; simp
    have h0 : (0 : ℂ) ∉ fp O := fun h => hOU h rfl
    have hne : ∀ y, (p y : ℂ) ∈ fp O → (p y : ℂ) ≠ 0 := fun y hy h => h0 (h ▸ hy)
    refine ⟨fun g => (Q.iff O hO g).trans ⟨?_, ?_⟩, fun a a' ha ha' he k t ht => ?_⟩
    · rintro ⟨a, ha, hg⟩
      refine ⟨fun k t => t ^ (-m k) * a k t, fun k => by simpa using isO_shift (m' := -m k) h0 (ha k), fun y hy => ?_⟩
      rw [hg y hy, hsum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul]; congr 1
      rw [mul_right_comm, ← zpow_add₀ (hne y hy), neg_add_cancel, zpow_zero, one_mul]
    · rintro ⟨a, ha, hg⟩
      refine ⟨fun k t => t ^ m k * a k t, fun k => by simpa using isO_shift (m' := m k) h0 (ha k), fun y hy => ?_⟩
      rw [hg y hy, hsum]
      exact Finset.sum_congr rfl fun k _ => by rw [smul_smul, mul_comm]
    · have h1 := Q.uniq O hO (fun k t => t ^ m k * a k t) (fun k t => t ^ m k * a' k t) (fun k => by simpa using isO_shift (m' := m k) h0 (ha k)) (fun k => by simpa using isO_shift (m' := m k) h0 (ha' k)) (fun y hy => by
        have := he y hy
        simp only [smul_smul] at this
        rw [hsum, hsum]
        simpa only [mul_comm] using this) k t ht
      exact mul_left_cancel₀ (zpow_ne_zero _ fun h => h0 (h ▸ ht)) h1
  · -- on the finite part the basis is `F_k`
    refine ⟨{∞}ᶜ, fin_open, hx, fun k y i => F y i k, fun k => ?_, fun O hO hOU => ?_⟩
    · refine (Q.iff _ fin_open _).mpr ⟨fun l _ => if l = k then 1 else 0, fun l => isO_const (by simp) _ _, fun y _ => ?_⟩
      rw [hsum]; simp
    have hi : ∞ ∉ O := fun h => hOU h rfl
    refine ⟨fun g => (Q.iff O hO g).trans ⟨?_, ?_⟩, fun a a' ha ha' he => ?_⟩
    · rintro ⟨a, ha, hg⟩; exact ⟨a, fun k => isO_iff hi _ _ (ha k), fun y hy => by rw [hg y hy, hsum]⟩
    · rintro ⟨a, ha, hg⟩; exact ⟨a, fun k => isO_iff hi _ _ (ha k), fun y hy => by rw [hg y hy, hsum]⟩
    · exact Q.uniq O hO a a' (fun k => isO_iff hi _ _ (ha k)) (fun k => isO_iff hi _ _ (ha' k)) fun y hy => by rw [hsum, hsum]; exact he y hy

theorem split_le (H : IsUCov Z p) {Sec : Set (OnePoint ℂ) → (Y → Fin n → ℂ) → Prop} {m m' : Fin n → ℤ} {F F' : Y → MM} (Q : IsSplit p Sec m F) (Q' : IsSplit p Sec m' F') : ∑ k, m' k ≤ ∑ k, m k := by
  classical
  haveI := H.sc
  have hcol : ∀ (F : Y → MM) y (l : Fin n), (F y *ᵥ fun k => if k = l then (1 : ℂ) else 0) = fun i => F y i l := fun F y l => by
    funext i; simp [Matrix.mulVec, dotProduct]
  -- `F' = F A` with `A` entire
  have h1 : ∀ l, ∃ a : Fin n → ℂ → ℂ, (∀ k, IsO (m k) {∞}ᶜ (a k)) ∧ ∀ y, (p y : ℂ) ∈ fp {∞}ᶜ → (fun i => F' y i l) = F y *ᵥ fun k => a k (p y) := fun l =>
    (Q.iff _ fin_open _).mp ((Q'.iff _ fin_open _).mpr ⟨fun k _ => if k = l then 1 else 0, fun k => isO_const (by simp) _ _, fun y _ => (hcol F' y l).symm⟩)
  choose A hA1 hA2 using h1
  have hfin : ∀ t : ℂ, t ∈ fp {∞}ᶜ := fun t => by simp [fp]
  have hFA : ∀ y, F' y = F y * Matrix.of fun k l => A l k (p y) := fun y => by
    ext i l; exact congrFun (hA2 l y (hfin _)) i
  have hAd : Differentiable ℂ fun t => (Matrix.of fun k l => A l k t : MM).det := by
    simp only [Matrix.det_apply']
    refine Differentiable.fun_sum fun σ _ => (differentiable_const _).mul (Differentiable.fun_finsetProd fun i _ => ?_)
    exact fun t => ((hA1 _ _).hol.differentiableAt ((fp_open fin_open).mem_nhds (hfin t)))
  -- at infinity
  have h2 : ∀ l, ∃ a : Fin n → ℂ → ℂ, (∀ k, IsO (m k) {((0 : ℂ) : OnePoint ℂ)}ᶜ (a k)) ∧ ∀ y, (p y : ℂ) ∈ fp {((0 : ℂ) : OnePoint ℂ)}ᶜ → ((p y : ℂ) ^ m' l • fun i => F' y i l) = F y *ᵥ fun k => a k (p y) := fun l => by
    refine (Q.iff _ nz_open _).mp ((Q'.iff _ nz_open _).mpr ⟨fun k t => if k = l then t ^ m' l else 0, fun k => ?_, fun y _ => ?_⟩)
    · by_cases hl : k = l
      · subst hl; simp only [if_true]
        have h1 : IsO 0 ({((0 : ℂ) : OnePoint ℂ)}ᶜ) fun _ => (1 : ℂ) := ⟨differentiableOn_const _, fun _ => ⟨fun _ => 1, analyticAt_const, Eventually.of_forall fun t => by simp⟩⟩
        simpa using isO_shift (m' := m' k) (by simp [fp]) h1
      · simp only [if_neg hl]
        exact ⟨differentiableOn_const _, fun _ => ⟨fun _ => 0, analyticAt_const, Eventually.of_forall fun t => by simp⟩⟩
    · rw [← hcol F' y l, ← mulVec_smul]; congr 1; funext k; simp
  choose B hB1 hB2 using h2
  choose Ψ hΨ1 hΨ2 using fun l k => (hB1 l k).inf (by simp)
  have hAB : ∀ y, (p y : ℂ) ≠ 0 → ∀ k l, (p y : ℂ) ^ m' l * A l k (p y) = B l k (p y) := fun y hy k l => by
    have e1 := hB2 l y (by simpa [fp] using hy)
    rw [hA2 l y (hfin _), ← mulVec_smul] at e1
    have e2 := congrArg (fun u => (F y)⁻¹ *ᵥ u) e1
    simp only [mulVec_mulVec, nonsing_inv_mul _ (Q.unit y), one_mulVec] at e2
    exact congrFun e2 k
  by_contra hcon
  push Not at hcon
  have hdc : ContinuousAt (fun u => (Matrix.of fun k l => Ψ l k u : MM).det) 0 := (AnM.det (F := fun u => (Matrix.of fun k l => Ψ l k u : MM)) fun k l => hΨ1 l k).continuousAt
  have h3 : ∀ᶠ t in Bornology.cobounded ℂ, (Matrix.of fun k l => A l k t : MM).det = t ^ (∑ k, m k - ∑ k, m' k) * (Matrix.of fun k l => Ψ l k t⁻¹ : MM).det := by
    filter_upwards [eventually_all.mpr fun l => eventually_all.mpr fun k => hΨ2 l k, tendsto_norm_cobounded_atTop.eventually_gt_atTop (max (RZ Z) 0)] with t t1 t2
    have ht0 : t ≠ 0 := norm_pos_iff.mp ((le_max_right _ _).trans_lt t2)
    obtain ⟨y, hy⟩ := H.surj ⟨t, fun ht => absurd ((le_max_left _ _).trans_lt t2) (not_lt.mpr (le_RZ ht))⟩
    obtain rfl : (p y : ℂ) = t := congrArg Subtype.val hy
    have h4 : (Matrix.of fun k l => A l k (p y) : MM) = diagonal (fun k => (p y : ℂ) ^ m k) * (Matrix.of fun k l => Ψ l k (p y : ℂ)⁻¹) * diagonal fun l => (p y : ℂ) ^ (-m' l) := by
      ext k l
      rw [mul_diagonal, diagonal_mul, Matrix.of_apply, Matrix.of_apply, ← t1 l k, ← hAB y ht0, mul_right_comm, ← zpow_add₀ ht0, add_neg_cancel, zpow_zero, one_mul]
    have hpr : ∀ m : Fin n → ℤ, ∏ k, (p y : ℂ) ^ m k = (p y : ℂ) ^ ∑ k, m k := fun m => by
      have : ∀ s : Finset (Fin n), ∏ k ∈ s, (p y : ℂ) ^ m k = (p y : ℂ) ^ ∑ k ∈ s, m k := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ ht0]
      exact this _
    rw [h4, det_mul, det_mul, det_diagonal, det_diagonal, hpr, hpr, Finset.sum_neg_distrib, mul_right_comm, ← zpow_add₀ ht0, sub_eq_add_neg]
  have h5 : Tendsto (fun t : ℂ => t ^ (∑ k, m k - ∑ k, m' k)) (Bornology.cobounded ℂ) (𝓝 0) := by
    obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (a := ∑ k, m' k - ∑ k, m k) (by omega)
    have hN0 : N ≠ 0 := by omega
    have : ∀ t : ℂ, t ^ (∑ k, m k - ∑ k, m' k) = (t⁻¹) ^ N := fun t => by
      rw [show ∑ k, m k - ∑ k, m' k = -(N : ℤ) by omega, _root_.zpow_neg, zpow_natCast, inv_pow]
    simp only [this]
    have := (tendsto_inv₀_cobounded (α := ℂ)).pow N
    rwa [zero_pow hN0] at this
  have h6 := h5.mul (hdc.tendsto.comp (tendsto_inv₀_cobounded (α := ℂ)))
  rw [zero_mul] at h6
  obtain ⟨y0⟩ : Nonempty Y := inferInstance
  have h7 := entire_zero hAd (h6.congr' (h3.mono fun t ht => ht.symm)) (p y0)
  have h8 := (Q'.unit y0).ne_zero
  rw [hFA y0, det_mul, h7, mul_zero] at h8
  exact h8 rfl

/-- the degree does not depend on the splitting -/
theorem split_deg (H : IsUCov Z p) {Sec : Set (OnePoint ℂ) → (Y → Fin n → ℂ) → Prop} {N N' : ℤ} (h : IsDeg p Sec N) (h' : IsDeg p Sec N') : N = N' := by
  obtain ⟨m, F, Q, rfl⟩ := h
  obtain ⟨m', F', Q', rfl⟩ := h'
  exact le_antisymm (split_le H Q' Q) (split_le H Q Q')

/-- **Lemma 7.1 (spine:lem:bundle)** for a general finite set `Z`. Let `Γ ⊆ GL(V)` be finite, `ρ : Π_Z → Γ`, let `1` not be an eigenvalue of `ρ(δ_∞)`, let the columns `y_i` of `Cc` be an eigenbasis of `ρ(δ_∞)` and `β_i ∈ κ_i + ℤ`, that is, `ρ(δ_∞) y_i = e^(2πi β_i) y_i`.
The sheaf `ℰ_β` is a holomorphic vector bundle of rank `n` and of degree `∑ β_i - ∑_z α(ρ(δ_z))`. If all `β_i` are negative, then `H⁰(ℰ_β) = 0`. -/
theorem lemma_bundle (H : IsUCov Z p) (hj : IsEnd p j) {δi : deck p} (hδi : IsDinf p j δi) {dz : ℂ → deck p} (hdz : ∀ z ∈ Z, IsLoop p z (dz z)) {Γ : Subgroup (GL (Fin n) ℂ)} [Finite Γ] (ρ : deck p →* Γ)
    (_h1 : ∀ x : Fin n → ℂ, mat (ρ δi) *ᵥ x = x → x = 0) {Cc : MM} (hCc : IsUnit Cc.det) {β : Fin n → ℝ} (hβ : mat (ρ δi) * Cc = Cc * diagonal fun k => Complex.exp (2 * Real.pi * Complex.I * β k)) :
    IsVB p (IsSec ρ j Cc β) ∧ (∃ N : ℤ, IsDeg p (IsSec ρ j Cc β) N ∧ (N : ℝ) = ∑ k, β k - ∑ z ∈ Z, alph (mat (ρ (dz z)))) ∧
    ((∀ k, β k < 0) → ∀ g : Y → Fin n → ℂ, IsSec ρ j Cc β Set.univ g → ∀ y, g y = 0) := by
  haveI := Fintype.ofFinite Γ
  choose Ce te hCe hte hse hce using fun z : ℂ => (rpG Γ).spec (ρ (dz z))
  obtain ⟨e, F, φ, K, R1, y1, y2, y3, y4, y5, y6⟩ := yglue (D := rpG Γ) NCL.bgSplit H hj hδi hdz (fun z _ => hCe z) (fun z _ => hse z) hCc hβ
  have Q : GF (rpG Γ) ρ j dz Ce te Cc β e F φ K R1 := ⟨y1, y2, y3, y4, y5, y6⟩
  have hs := sec_split H hj hδi (fun z _ => hCe z) (fun z _ => hte z) hCc hβ Q
  refine ⟨split_vb H hs, ⟨_, ⟨_, F, hs, rfl⟩, ?_⟩, fun hneg g hg => ?_⟩
  · have hdeg := ydeg H hj (fun z _ => hCe z) (fun z _ k => (hte z k).1) (fun z _ => hse z) hCc Q
    have h2 : ∑ z ∈ Z, alph (mat (ρ (dz z))) = ∑ z ∈ Z, ∑ k, te z k := Finset.sum_congr rfl fun z _ => alph_eq (hCe z) (hte z) (hse z)
    rw [h2, ← hdeg]; push_cast; rw [Finset.sum_neg_distrib]; ring
  · have hfu : ∀ t : ℂ, t ∈ fp Set.univ := fun t => trivial
    have hg' : IsRF ρ {t | t ∉ Z} g := ⟨fun y hy => hg.rf.hol y ⟨hfu _, hy⟩, fun δ y hy => hg.rf.eqv δ y ⟨hfu _, hy⟩⟩
    refine zero_one H hg'.toEqv (bdd_of fun z hz => hg.bd z hz (hfu z)) (inf_small H hj hg'.toEqv.eqv ?_)
    have hc : Tendsto (fun w => crd Cc (g (j w))) (comap Complex.re atTop) (𝓝 0) := by
      refine tendsto_pi_nhds.mpr fun k => ?_
      obtain ⟨KK, RR, hK⟩ := hg.gr trivial k
      obtain ⟨P, p1, p2⟩ := inf_form (D := rpG Γ) (g := g) H hj hδi (R1 := max R1 RR) (K := KK) (fun w _ => hg'.toEqv.hol _) (fun w _ => hg'.toEqv.eqv δi _) hCc hβ (fun w hw => y5 w (lt_of_le_of_lt (le_max_left _ _) hw)) k
        fun w hw => hK w (lt_of_le_of_lt (le_max_right _ _) hw)
      have h3 := (el (hneg k)).mul (p1.continuousAt.tendsto.comp eln)
      rw [zero_mul] at h3
      refine h3.congr' ?_
      filter_upwards [preimage_mem_comap (Ioi_mem_atTop (max R1 RR))] with w hw
      exact (p2 w hw).symm
    have h2 : Continuous fun x : Fin n → ℂ => Cc *ᵥ x := by fun_prop
    have h3 := (h2.tendsto 0).comp hc
    rw [mulVec_zero] at h3
    exact h3.congr fun w => crd_eq hCc _

end Printed

end ComplexParking
