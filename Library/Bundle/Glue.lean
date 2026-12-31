/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Bundle.ZeroSections

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. Z is a finite set of complex numbers and p : Y -> C minus Z is the universal covering (Y simply connected, p a covering map). Its deck group consists of the homeomorphisms delta of Y with p o delta = p; it acts simply transitively on each fibre. A map Phi from Y to the n x n complex matrices is holomorphic at y (HolM) if near y it has the form F o p, where all entries of F are analytic at the point p(y); AnM F t means that all entries of F are analytic at t; HolAt is the same notion for vector-valued maps. G is a finite group with a representation R on C^n, and rho : deck group -> G is a homomorphism. A frame over a set U (FrO) is a map Phi from Y to matrices such that at each y with p(y) in U: Phi(delta y) = R(rho(delta)) Phi(y) for every deck transformation delta, Phi is holomorphic at y, and det Phi(y) is not 0. IsDisc p z delta r g says: r > 0, r separates z from the other points of Z, g is a continuous lift of w -> z + r e^w from the half plane Re w < 0 to Y, and g(w + 2 pi i) = delta g(w). The map j is a lift of e^w over the region {Re w large}, i.e. where e^{Re w} is greater than all |z|, z in Z; delta_inf is the deck transformation with delta_inf j(w) = j(w + 2 pi i); delta_z is a loop transformation at z.

The rules for HolM. If Phi = F o p and Psi = G o p near y, then Phi Psi = (F G) o p near y, and the entries of F G are analytic; this is HolM.mul. If det Phi(y) is not 0, then the entries of F^-1 are quotients of analytic functions with a denominator that is not 0 at p(y); this is HolM.inv. HolM.bs, HolM.congr, HolM.col and HolM.det are direct from the definition: the pull-back of an analytic map, a change that is not visible near y, one column, and the determinant as a polynomial in the entries.

pcont and push. A covering map is continuous (pcont). It is a local homeomorphism, so the image of a neighbourhood of y is a neighbourhood of p(y). If Phi = F o p near y and phi(p y') = Phi(y') near y, then phi = F near p(y), so phi is analytic at p(y) (push). Hence an invariant holomorphic map on Y descends to an analytic map below.

IsDisc.cov. Let p(y) be in the ball of radius r about z, p(y) not z. Take w = log((p(y) - z)/r). Then |p(y) - z| < r gives Re w < 0, and z + r e^w = p(y) = p(g(w)). So g(w) and y are in one fibre, and one deck transformation carries g(w) to y.

chart. Let z be a point of C. If z is not in Z, take a ball about z that contains no point of Z; over it the covering is trivial, and the constant frame on one sheet, transported to the other sheets by R(rho(delta)), is an equivariant frame. If z is in Z, a loop at z gives a disc (disc_ex): a number r and a lift g with g(w + 2 pi i) = delta_z g(w). Put Phi(g(w)) = Ce_z diag(e^{te_k w}). This is compatible with the period, because R(rho(delta_z)) Ce_z = Ce_z diag(e^{2 pi i te_k}). By IsDisc.cov each point over the punctured ball is delta' g(w), and the rule Phi(delta' g(w)) = R(rho(delta')) Phi(g(w)) defines Phi there without contradiction, since delta' g(w) = delta'' g(w') forces w' - w = 2 pi i m and delta' = delta'' delta_z^m by simple transitivity (mkframe, mkexp). Locally w is a branch of log((t - z)/r), so Phi is holomorphic, and its determinant is not 0.

yglue. Use one chart Phi_i over a ball for each point of C and one chart at infinity over {|t| > R}, where R = max |z| + 1, with Phi(j(w)) = Cc diag(e^{b_k w}) there. On the intersection of two chart regions Phi_i^{-1} Phi_k is invariant under the deck group and holomorphic, so by push it is an analytic invertible matrix function of t. These matrices form a cocycle on a cover of the projective line. The hypothesis BGSplit, the splitting theorem of Birkhoff and Grothendieck, gives analytic invertible phi_i on the regions, with the only remaining factor diag(t^{e_k}) at infinity, such that F = Phi_i phi_i does not depend on i. So F is a frame over the complement of Z. Near z in Z the chart formula gives F(g(w)) = Ce_z diag(e^{te_k w}) phi_z(z + r e^w), and near infinity it gives F(j(w)) = Cc diag(e^{b_k w}) K(e^{-w}) diag(e^{e_k w}), where K is analytic and invertible at 0.

In this file BGSplit is a hypothesis. It is proved in another file of the library and is supplied where yglue is applied.

=== STATEMENTS
* HolM.mul : Let p : Y -> C minus Z be any map from a topological space Y (Z finite) and Phi, Psi maps from Y to the complex n x n matrices. If both are holomorphic at y (each is F o p near y with all entries of F analytic at p(y)), then y -> Phi(y) Psi(y) is holomorphic at y.
  Reader verdict: FAITHFUL
* HolM.inv : If Phi is holomorphic at y and det Phi(y) is a unit (not 0), then y -> Phi(y)^{-1} is holomorphic at y.
  Reader verdict: FAITHFUL
* HolM.bs : If F is a map from C to the n x n matrices with all entries analytic at the point p(y), then F o p is holomorphic at y.
  Reader verdict: FAITHFUL
* HolM.congr : If Phi is holomorphic at y and Phi = Psi on a neighbourhood of y, then Psi is holomorphic at y.
  Reader verdict: FAITHFUL
* HolM.col : If Phi is holomorphic at y, then for each index m the vector-valued map y -> (column m of Phi(y)) is holomorphic at y in the sense HolAt.
  Reader verdict: FAITHFUL
* HolM.det : If Phi is holomorphic at y, then the scalar function y -> det Phi(y) is holomorphic at y in the sense HolAt.
  Reader verdict: FAITHFUL
* pcont : If p : Y -> C minus Z is the universal covering (Y simply connected, p a covering map), then y -> p(y), as a map to C, is continuous.
  Reader verdict: FAITHFUL
* push : Let p be the universal covering of C minus Z, phi : C -> matrices, Phi : Y -> matrices, and y in Y. If Phi is holomorphic at y and phi(p(y')) = Phi(y') for all y' near y, then all entries of phi are analytic at p(y).
  Reader verdict: FAITHFUL
* IsDisc.cov : Let p be the universal covering of C minus Z and let (z, delta, r, g) satisfy IsDisc: r > 0 separates z from the other points of Z, g lifts w -> z + r e^w on Re w < 0, and g(w + 2 pi i) = delta g(w). If y in Y has p(y) in the open ball of radius r about z and p(y) is not z, then there are a deck transformation delta' and a complex number w with Re w < 0, delta' g(w) = y and z + r e^w = p(y).
  Reader verdict: FAITHFUL
* chart : Let p be the universal covering of C minus Z, rho a homomorphism from its deck group to a finite group G with representation R on C^n. For each z in Z let d_z be a loop transformation at z, Ce_z a matrix with determinant not 0 and te_z real numbers with R(rho(d_z)) Ce_z = Ce_z diag(e^{2 pi i te_z(k)}). Then for every complex z (in Z or not) there are r, Phi : Y -> matrices and g : C -> Y such that r > 0; each point of Z in the open ball of radius r about z is equal to z; Phi is an equivariant holomorphic invertible frame over that ball (at the points of Y above it); and, if z is in Z, then IsDisc p z d_z r g holds and Phi(g(w)) = Ce_z diag(e^{te_z(k) w}) for all w with Re w < 0.
  Reader verdict: FAITHFUL
* yglue : Assume the splitting statement BGSplit (Birkhoff and Grothendieck), as a hypothesis. Let p be the universal covering of C minus Z with an end j at infinity and d_inf the deck transformation of that end (d_inf j(w) = j(w + 2 pi i)); for each z in Z let d_z be a loop transformation, Ce_z a matrix with determinant not 0 and te_z real numbers with R(rho(d_z)) Ce_z = Ce_z diag(e^{2 pi i te_z(k)}); let Cc be a matrix with determinant not 0 and b real numbers with R(rho(d_inf)) Cc = Cc diag(e^{2 pi i b_k}). Then there are integers e_1..e_n, a map F : Y -> matrices, matrix functions phi_z and K on C and a real R1 such that: F is an equivariant holomorphic invertible frame over the complement of Z; for each z in Z there are r and g with IsDisc p z d_z r g, phi_z has analytic entries at z, det phi_z(z) is not 0, and F(g(w)) = Ce_z diag(e^{te_z(k) w}) phi_z(z + r e^w) for Re w < 0; K has analytic entries at 0 and det K(0) is not 0; each w with Re w > R1 lies in the region where e^{Re w} is greater than max of |z| over Z; and F(j(w)) = Cc diag(e^{b_k w}) K(e^{-w}) diag(e^{e_k w}) for Re w > R1.
  Reader verdict: FAITHFUL
-/

/-! # Gluing holomorphic frames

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

/-! ## matrices of holomorphic functions on the covering -/
def HolM (p : Y → Bs Z) (Φ : Y → MM) (y : Y) : Prop := ∃ F : ℂ → MM, AnM F (p y) ∧ ∀ᶠ y' in 𝓝 y, Φ y' = F (p y')

theorem HolM.mul {Φ Ψ : Y → MM} {y : Y} (h1 : HolM p Φ y) (h2 : HolM p Ψ y) : HolM p (fun y => Φ y * Ψ y) y := by
  obtain ⟨F, a1, a2⟩ := h1
  obtain ⟨F', b1, b2⟩ := h2
  exact ⟨_, a1.mul b1, by filter_upwards [a2, b2] with y' e e'; rw [e, e']⟩

theorem HolM.inv {Φ : Y → MM} {y : Y} (h1 : HolM p Φ y) (h : IsUnit (Φ y).det) : HolM p (fun y => (Φ y)⁻¹) y := by
  obtain ⟨F, a1, a2⟩ := h1
  exact ⟨_, a1.inv (by rw [← a2.self_of_nhds]; exact h), by filter_upwards [a2] with y' e; rw [e]⟩

theorem HolM.bs {F : ℂ → MM} {y : Y} (h : AnM F (p y)) : HolM p (fun y => F (p y)) y := ⟨F, h, Eventually.of_forall fun _ => rfl⟩

theorem HolM.congr {Φ Ψ : Y → MM} {y : Y} (h1 : HolM p Φ y) (h : Φ =ᶠ[𝓝 y] Ψ) : HolM p Ψ y := by
  obtain ⟨F, a1, a2⟩ := h1
  exact ⟨F, a1, by filter_upwards [a2, h] with y' e e'; rw [← e', e]⟩

theorem HolM.col {Φ : Y → MM} {y : Y} (h1 : HolM p Φ y) (m : Fin n) : HolAt p (fun y i => Φ y i m) y := by
  obtain ⟨F, a1, a2⟩ := h1
  exact ⟨fun t i => F t i m, analyticAt_pi_iff.mpr fun i => a1 i m, a2.mono fun y' e => by beta_reduce; rw [e]⟩

theorem HolM.det {Φ : Y → MM} {y : Y} (h1 : HolM p Φ y) : HolAt p (fun y => (Φ y).det) y := by
  obtain ⟨F, a1, a2⟩ := h1
  exact ⟨fun t => (F t).det, a1.det, a2.mono fun y' e => by beta_reduce; rw [e]⟩

theorem pcont (H : IsUCov Z p) : Continuous fun y => (p y : ℂ) := continuous_subtype_val.comp H.cov.continuous

/-- a function of `t` that is holomorphic upstairs is holomorphic -/
theorem push (H : IsUCov Z p) {φ : ℂ → MM} {Φ : Y → MM} {y : Y} (h1 : HolM p Φ y) (h2 : ∀ᶠ y' in 𝓝 y, φ (p y') = Φ y') : AnM φ (p y) := by
  obtain ⟨F, a1, a2⟩ := h1
  refine a1.congr ?_
  obtain ⟨U, hU, hUo, hyU⟩ := mem_nhds_iff.mp (a2.and h2)
  have h3 : IsOpen (Subtype.val '' (p '' U)) := (bs_open Z).isOpenMap_subtype_val _ (H.cov.isLocalHomeomorph.isOpenMap U hUo)
  filter_upwards [h3.mem_nhds ⟨p y, ⟨y, hyU, rfl⟩, rfl⟩] with t' ht'
  obtain ⟨-, ⟨y', hy', rfl⟩, rfl⟩ := ht'
  rw [(hU hy').2, (hU hy').1]

section fr

variable {G : Type} [Group G] [Fintype G] {D : Rp (Fin n) G} {ρ : deck p →* G}

/-- `Φ` is an equivariant holomorphic frame over `U` -/
def FrO (D : Rp (Fin n) G) (ρ : deck p →* G) (U : Set ℂ) (Φ : Y → MM) : Prop := ∀ y, (p y : ℂ) ∈ U → (∀ δ : deck p, Φ (δ • y) = D.R (ρ δ) * Φ y) ∧ HolM p Φ y ∧ IsUnit (Φ y).det

/-- a parametrization of a part of the covering, with holomorphic local inverses -/
structure Par (p : Y → Bs Z) (Ω : Set ℂ) (q : ℂ → ℂ) (l : ℂ → Y) : Prop where
  op : IsOpen Ω
  lft : Lft p Ω q l
  inv : ∀ u ∈ Ω, ∃ g : ℂ → ℂ, AnalyticAt ℂ g (q u) ∧ g (q u) = u ∧ ∀ᶠ t in 𝓝 (q u), q (g t) = t

theorem mkframe (H : IsUCov Z p) {Ω : Set ℂ} {q : ℂ → ℂ} {l : ℂ → Y} (P : Par p Ω q l) {E : ℂ → MM} (hE : ∀ u ∈ Ω, AnM E u ∧ IsUnit (E u).det)
    (hc : ∀ u ∈ Ω, ∀ u' ∈ Ω, ∀ δ : deck p, l u' = δ • l u → E u' = D.R (ρ δ) * E u) : ∃ Φ : Y → MM, (∀ u ∈ Ω, Φ (l u) = E u) ∧ FrO D ρ (q '' Ω) Φ := by
  classical
  let Φ : Y → MM := fun y => if h : ∃ δ : deck p, ∃ u, u ∈ Ω ∧ δ • l u = y then D.R (ρ h.choose) * E h.choose_spec.choose else 1
  have hΦ : ∀ (δ : deck p), ∀ u ∈ Ω, Φ (δ • l u) = D.R (ρ δ) * E u := fun δ u hu => by
    have h : ∃ δ' : deck p, ∃ u', u' ∈ Ω ∧ δ' • l u' = δ • l u := ⟨δ, u, hu, rfl⟩
    have h1 := h.choose_spec.choose_spec
    have h2 : Φ (δ • l u) = D.R (ρ h.choose) * E h.choose_spec.choose := dif_pos h
    rw [h2, hc u hu _ h1.1 (h.choose⁻¹ * δ) ((inv_smul_smul h.choose _).symm.trans ((congrArg (fun y => h.choose⁻¹ • y) h1.2).trans (mul_smul _ _ _).symm)), ← Matrix.mul_assoc, ← Rp.R_mul, ← map_mul, mul_inv_cancel_left]
  refine ⟨Φ, fun u hu => ?_, fun y hy => ?_⟩
  · have := hΦ 1 u hu
    rwa [one_smul, map_one, R_one, Matrix.one_mul] at this
  · obtain ⟨u, hu, hq⟩ := hy
    obtain ⟨δ, hδ⟩ := H.trans (y := l u) (y' := y) (Subtype.ext ((P.lft.2 u hu).trans hq))
    subst hδ
    refine ⟨fun δ' => by rw [← mul_smul, hΦ _ u hu, hΦ _ u hu, map_mul, Rp.R_mul, Matrix.mul_assoc], ?_, by rw [hΦ _ u hu, det_mul]; exact (D.R_det _).mul (hE u hu).2⟩
    obtain ⟨g, g1, g2, g3⟩ := P.inv u hu
    rw [hq] at g1 g2 g3
    have hp := (pcont H).continuousAt (x := δ • l u)
    have hg : ContinuousAt (fun y' : Y => g (p y')) (δ • l u) := ContinuousAt.comp (f := fun y' : Y => (p y' : ℂ)) g1.continuousAt hp
    have hl : ContinuousAt l u := P.lft.1.continuousAt (P.op.mem_nhds hu)
    refine ⟨fun t => D.R (ρ δ) * E (g t), (AnM.const _ _).mul (AnM.comp (by rw [g2]; exact (hE u hu).1) g1), ?_⟩
    obtain ⟨V, hVo, hyV, hV⟩ := H.cov.isLocalHomeomorph.isLocallyInjective (δ • l u)
    have h1 : ContinuousAt (fun y' : Y => δ • l (g (p y'))) (δ • l u) := by
      refine (smul_cont δ).continuousAt.comp ?_
      exact ContinuousAt.comp (f := fun y' : Y => g (p y')) (by beta_reduce; rw [g2]; exact hl) hg
    have h2 : ∀ᶠ y' in 𝓝 (δ • l u), δ • l (g (p y')) ∈ V := h1 (by beta_reduce; rw [g2]; exact hVo.mem_nhds hyV)
    have h3 : ∀ᶠ y' in 𝓝 (δ • l u), g (p y') ∈ Ω := hg (by beta_reduce; rw [g2]; exact P.op.mem_nhds hu)
    filter_upwards [h2, h3, hVo.mem_nhds hyV, hp.eventually g3] with y' a1 a2 a3 a4
    have h4 : δ • l (g (p y')) = y' := hV a1 a3 (Subtype.ext ((congrArg Subtype.val (deck.proj_smul δ _)).trans ((P.lft.2 _ a2).trans a4)))
    conv_lhs => rw [← h4]
    exact hΦ δ _ a2

/-- the frame `C diag(e^(t_k w))` in the variable `w = log((t - a)/r)` -/
theorem mkexp (H : IsUCov Z p) {Ω : Set ℂ} (ho : IsOpen Ω) (hΩ : ∀ w ∈ Ω, ∀ w' : ℂ, w'.re = w.re → w' ∈ Ω) {a r : ℂ} (hr : r ≠ 0) {l : ℂ → Y} (hl : Lft p Ω (fun w => a + r * Complex.exp w) l) {Δ : deck p}
    (hΔ : ∀ w ∈ Ω, l (w + 2 * Real.pi * Complex.I) = Δ • l w) {C : MM} (hC : IsUnit C.det) {t : Fin n → ℝ} (hs : D.R (ρ Δ) * C = C * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * t k))) :
    ∃ Φ : Y → MM, (∀ w ∈ Ω, Φ (l w) = C * diagonal fun k => Complex.exp (t k * w)) ∧ FrO D ρ ((fun w => a + r * Complex.exp w) '' Ω) Φ := by
  let E : ℂ → MM := fun w => C * diagonal fun k => Complex.exp (t k * w)
  have hE1 : ∀ w, E (w + 2 * Real.pi * Complex.I) = D.R (ρ Δ) * E w := fun w => by
    simp only [E]
    rw [← Matrix.mul_assoc, hs, Matrix.mul_assoc, diagonal_mul_diagonal]
    congr 2; funext k
    rw [← Complex.exp_add]; congr 1; ring
  have hz : ∀ m : ℤ, ∀ w ∈ Ω, l (w + m * (2 * Real.pi * Complex.I)) = Δ ^ m • l w ∧ E (w + m * (2 * Real.pi * Complex.I)) = D.R (ρ (Δ ^ m)) * E w := by
    intro m
    induction m with
    | zero => intro w _; simp [R_one]
    | succ m ih =>
      intro w hw
      obtain ⟨i1, i2⟩ := ih w hw
      have e : w + ((m + 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) = (w + (m : ℤ) * (2 * Real.pi * Complex.I)) + 2 * Real.pi * Complex.I := by push_cast; ring
      rw [e, hΔ _ (hΩ w hw _ (by simp)), hE1, i1, i2, add_comm (m : ℤ) 1, _root_.zpow_add, zpow_one, mul_smul, map_mul, Rp.R_mul, Matrix.mul_assoc]
      exact ⟨rfl, rfl⟩
    | pred m ih =>
      intro w hw
      obtain ⟨i1, i2⟩ := ih w hw
      set v := w + ((-(m : ℤ) - 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) with hv
      have e : w + ((-(m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) = v + 2 * Real.pi * Complex.I := by rw [hv]; push_cast; ring
      have hvΩ : v ∈ Ω := hΩ w hw _ (by rw [hv]; simp)
      rw [e, hΔ v hvΩ] at i1
      rw [e, hE1] at i2
      have e2 : Δ ^ (-(m : ℤ) - 1) = Δ⁻¹ * Δ ^ (-(m : ℤ)) := by rw [sub_eq_neg_add, _root_.zpow_add, _root_.zpow_neg_one]
      refine ⟨by rw [e2, mul_smul, ← i1, inv_smul_smul], ?_⟩
      rw [e2, map_mul, Rp.R_mul, Matrix.mul_assoc, ← i2, ← Matrix.mul_assoc, ← Rp.R_mul, ← map_mul, inv_mul_cancel, map_one, R_one, Matrix.one_mul]
  refine mkframe H (l := l) (E := E) ⟨ho, hl, fun u hu => ?_⟩ (fun u _ => ⟨?_, ?_⟩) fun u hu u' hu' δ hδ => ?_
  · refine ⟨fun t => u + Complex.log ((t - a) / (r * Complex.exp u)), ?_, ?_, ?_⟩
    · have h1 : (a + r * Complex.exp u - a) / (r * Complex.exp u) = 1 := by rw [add_sub_cancel_left, div_self (mul_ne_zero hr (Complex.exp_ne_zero _))]
      refine analyticAt_const.add (AnalyticAt.clog (by fun_prop) ?_)
      rw [h1]; exact Complex.one_mem_slitPlane
    · beta_reduce
      rw [add_sub_cancel_left, div_self (mul_ne_zero hr (Complex.exp_ne_zero _)), Complex.log_one, add_zero]
    · have h1 : a + r * Complex.exp u ≠ a := by simp [hr]
      filter_upwards [isOpen_ne.mem_nhds h1] with t ht
      rw [Complex.exp_add, Complex.exp_log (div_ne_zero (sub_ne_zero.mpr ht) (mul_ne_zero hr (Complex.exp_ne_zero _)))]
      have := Complex.exp_ne_zero u
      field_simp; ring
  · exact (AnM.const _ _).mul (AnM.diag fun k => by fun_prop)
  · simp only [E]
    rw [det_mul, det_diagonal]
    exact hC.mul (isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun k _ => Complex.exp_ne_zero _))
  · have h1 : a + r * Complex.exp u' = a + r * Complex.exp u := by
      refine (hl.2 u' hu').symm.trans (Eq.trans ?_ (hl.2 u hu))
      rw [hδ]; exact congrArg Subtype.val (deck.proj_smul δ _)
    have h2 := mul_left_cancel₀ hr (add_left_cancel h1)
    obtain ⟨m, rfl⟩ := Complex.exp_eq_exp_iff_exists_int.mp h2
    obtain ⟨i1, i2⟩ := hz m u hu
    rw [i2, H.free (i1.symm.trans hδ)]

end fr

/-! ## the punctured disc at a point -/
/-- `g` parametrizes a component of the covering over the punctured disc of radius `r` at `z` by `w`, `t = z + r e^w`, `Re w < 0`; `δ` is the turn -/
structure IsDisc (p : Y → Bs Z) (z : ℂ) (δ : deck p) (r : ℝ) (g : ℂ → Y) : Prop where
  pos : 0 < r
  sep : ∀ z' ∈ Z, z' ≠ z → r < ‖z' - z‖
  lft : Lft p {w : ℂ | w.re < 0} (fun w => z + r * Complex.exp w) g
  per : ∀ w : ℂ, w.re < 0 → g (w + 2 * Real.pi * Complex.I) = δ • g w

theorem disc_ex (H : IsUCov Z p) {z : ℂ} {δ : deck p} (h : IsLoop p z δ) : ∃ r g, IsDisc p z δ r g := by
  obtain ⟨r, hr, hz, l, hl, a1, a2⟩ := h
  obtain ⟨g, hg, hg1, -⟩ := loop_disc H hr hz hl a1 a2
  exact ⟨r, g, hr, hz, ⟨hg.1.mono (Set.subset_univ _), fun w hw => by rw [hg.2 w trivial]; beta_reduce; rw [lam_eq (le_of_lt hw)]⟩, fun w _ => hg1 w⟩

/-- all points of the covering over the punctured disc -/
theorem IsDisc.cov (H : IsUCov Z p) {z : ℂ} {δ : deck p} {r : ℝ} {g : ℂ → Y} (h : IsDisc p z δ r g) {y : Y} (h1 : (p y : ℂ) ∈ Metric.ball z r) (h2 : (p y : ℂ) ≠ z) :
    ∃ (δ' : deck p) (w : ℂ), w.re < 0 ∧ δ' • g w = y ∧ z + r * Complex.exp w = p y := by
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
  have h3 : ((p y : ℂ) - z) / r ≠ 0 := div_ne_zero (sub_ne_zero.mpr h2) hr
  have h4 : z + r * Complex.exp (Complex.log (((p y : ℂ) - z) / r)) = p y := by rw [Complex.exp_log h3]; field_simp; ring
  have h5 : (Complex.log (((p y : ℂ) - z) / r)).re < 0 := by
    rw [Complex.log_re]
    refine Real.log_neg (norm_pos_iff.mpr h3) ?_
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h.pos.le, div_lt_one h.pos]
    rw [Metric.mem_ball, dist_eq_norm] at h1; exact h1
  obtain ⟨δ', hδ⟩ := H.trans (y := g (Complex.log (((p y : ℂ) - z) / r))) (y' := y) (Subtype.ext ((h.lft.2 _ h5).trans h4))
  exact ⟨δ', _, h5, hδ, h4⟩

section gl

variable {G : Type} [Group G] [Fintype G] {D : Rp (Fin n) G} {ρ : deck p →* G}

/-- the chart frame at a point of the plane -/
theorem chart (H : IsUCov Z p) {dz : ℂ → deck p} (hdz : ∀ z ∈ Z, IsLoop p z (dz z)) {Ce : ℂ → MM} {te : ℂ → Fin n → ℝ} (hCe : ∀ z ∈ Z, IsUnit (Ce z).det)
    (hse : ∀ z ∈ Z, D.R (ρ (dz z)) * Ce z = Ce z * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * te z k))) (z : ℂ) :
    ∃ (r : ℝ) (Φ : Y → MM) (g : ℂ → Y), 0 < r ∧ (∀ z' ∈ Z, z' ∈ Metric.ball z r → z' = z) ∧ FrO D ρ (Metric.ball z r) Φ ∧
      (z ∈ Z → IsDisc p z (dz z) r g ∧ ∀ w : ℂ, w.re < 0 → Φ (g w) = Ce z * diagonal fun k => Complex.exp (te z k * w)) := by
  by_cases hz : z ∈ Z
  · obtain ⟨r, g, hg⟩ := disc_ex H (hdz z hz)
    have hr : (r : ℂ) ≠ 0 := by exact_mod_cast hg.pos.ne'
    obtain ⟨Φ, h1, h2⟩ := mkexp (D := D) (ρ := ρ) H (isOpen_lt Complex.continuous_re continuous_const) (fun w hw w' h => by change w'.re < 0; rw [h]; exact hw) hr hg.lft hg.per (hCe z hz) (hse z hz)
    refine ⟨r, Φ, g, hg.pos, fun z' hz' hb => ?_, fun y hy => ?_, fun _ => ⟨hg, h1⟩⟩
    · by_contra hne
      have := hg.sep z' hz' hne
      rw [Metric.mem_ball, dist_eq_norm] at hb; linarith
    · obtain ⟨-, w, hw, -, hw'⟩ := hg.cov H hy (fun h => (p y).2 (by rw [h]; exact hz))
      exact h2 y ⟨w, hw, hw'⟩
  · obtain ⟨y0, hy0⟩ := H.surj ⟨z, hz⟩
    obtain rfl : (p y0 : ℂ) = z := congrArg Subtype.val hy0
    obtain ⟨r, g, hr, hb, hg, h0, -⟩ := sect H y0
    obtain ⟨Φ, h1, h2⟩ := mkframe (D := D) (ρ := ρ) (E := fun _ => 1) H (Ω := Metric.ball (p y0 : ℂ) r) ⟨Metric.isOpen_ball, hg, fun u hu => ⟨id, analyticAt_id, rfl, Eventually.of_forall fun _ => rfl⟩⟩
      (fun u _ => ⟨AnM.const _ _, by rw [det_one]; exact isUnit_one⟩) (fun u hu u' hu' δ hδ => by
        have h3 : u' = u := by
          have e1 : u' = p (g u') := (hg.2 u' hu').symm
          have e2 : u = p (g u) := (hg.2 u hu).symm
          rw [e1, e2, hδ]; exact congrArg Subtype.val (deck.proj_smul δ _)
        subst h3
        have h4 : δ = 1 := H.free (y := g u') (by rw [one_smul]; exact hδ.symm)
        rw [h4, map_one, R_one, Matrix.one_mul])
    refine ⟨r, Φ, g, hr, fun z' hz' hb' => absurd hz' (hb hb'), ?_, fun h => absurd h hz⟩
    rwa [Set.image_id] at h2

/-- **the global frame.** There is an equivariant holomorphic frame `F` on the covering that has the prescribed exponents at each point of `Z` and at infinity, up to the powers `t^(e_k)` at infinity -/
theorem yglue (hBG : BGSplit) (H : IsUCov Z p) (hj : IsEnd p j) {δi : deck p} (hδi : IsDinf p j δi) {dz : ℂ → deck p} (hdz : ∀ z ∈ Z, IsLoop p z (dz z)) {Ce : ℂ → MM} {te : ℂ → Fin n → ℝ} {Cc : MM} {b : Fin n → ℝ}
    (hCe : ∀ z ∈ Z, IsUnit (Ce z).det) (hse : ∀ z ∈ Z, D.R (ρ (dz z)) * Ce z = Ce z * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * te z k)))
    (hCc : IsUnit Cc.det) (hsc : D.R (ρ δi) * Cc = Cc * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * b k))) :
    ∃ (e : Fin n → ℤ) (F : Y → MM) (φ : ℂ → ℂ → MM) (K : ℂ → MM) (R1 : ℝ), FrO D ρ {t | t ∉ Z} F ∧
      (∀ z ∈ Z, ∃ r g, IsDisc p z (dz z) r g ∧ AnM (φ z) z ∧ IsUnit (φ z z).det ∧ ∀ w : ℂ, w.re < 0 → F (g w) = Ce z * diagonal (fun k => Complex.exp (te z k * w)) * φ z (z + r * Complex.exp w)) ∧
      AnM K 0 ∧ IsUnit (K 0).det ∧ (∀ w : ℂ, R1 < w.re → w ∈ Out (RZ Z)) ∧
      ∀ w : ℂ, R1 < w.re → F (j w) = Cc * diagonal (fun k => Complex.exp (b k * w)) * K (Complex.exp (-w)) * diagonal (fun k => Complex.exp (e k * w)) := by
  classical
  choose r Φ g hr hsep hΦ hg using chart (D := D) (ρ := ρ) H hdz hCe hse
  -- the chart at infinity
  set R : ℝ := max (RZ Z) 0 + 1 with hRd
  have hR0 : 0 < R := by have := le_max_right (RZ Z) 0; linarith
  have hRZ : RZ Z < R := by have := le_max_left (RZ Z) 0; linarith
  have hOut : ∀ w ∈ Out R, w ∈ Out (RZ Z) := fun w hw => hRZ.trans hw
  obtain ⟨Φi, i1, i2⟩ := mkexp (D := D) (ρ := ρ) (a := 0) (r := 1) (l := j) H (out_open R) (fun w hw w' h => by change R < _; rw [h]; exact hw) one_ne_zero
    ⟨hj.1.mono hOut, fun w hw => by rw [hj.2 w (hOut w hw)]; ring⟩ (Δ := δi) (fun w hw => (hδi w (hOut w hw)).symm) hCc hsc
  have hi : FrO D ρ {t | R < ‖t‖} Φi := fun y hy => by
    refine i2 y ⟨Complex.log (p y), ?_, ?_⟩
    · have h0 : (p y : ℂ) ≠ 0 := fun h => by rw [Set.mem_ofPred_eq, h, norm_zero] at hy; linarith
      change R < _
      rw [Complex.log_re, Real.exp_log (norm_pos_iff.mpr h0)]; exact hy
    · have h0 : (p y : ℂ) ≠ 0 := fun h => by rw [Set.mem_ofPred_eq, h, norm_zero] at hy; linarith
      beta_reduce; rw [Complex.exp_log h0]; ring
  let U : Option ℂ → Set ℂ := fun i => i.elim {t | R < ‖t‖} fun z => Metric.ball z (r z)
  let Ψ : Option ℂ → Y → MM := fun i => i.elim Φi Φ
  have hU : ∀ i, IsOpen (U i) := fun i => by
    cases i with
    | none => exact isOpen_lt continuous_const continuous_norm
    | some z => exact Metric.isOpen_ball
  have hΨ : ∀ i, FrO D ρ (U i) (Ψ i) := fun i => by
    cases i with
    | none => exact hi
    | some z => exact hΦ z
  have hov : ∀ i k t, t ∈ U i → t ∈ U k → i ≠ k → t ∉ Z := by
    have hn : ∀ t ∈ Z, ¬ R < ‖t‖ := fun t ht h => by have := le_RZ ht; linarith
    intro i k t h1 h2 hne ht
    cases i with
    | none => exact hn t ht h1
    | some z =>
      cases k with
      | none => exact hn t ht h2
      | some z' => exact hne (by rw [← hsep z t ht h1, ← hsep z' t ht h2])
  let c : Option ℂ → Option ℂ → ℂ → MM := fun i k t => if i = k then 1 else if ht : t ∉ Z then (Ψ i (H.surj ⟨t, ht⟩).choose)⁻¹ * Ψ k (H.surj ⟨t, ht⟩).choose else 1
  have hc : ∀ i k y, (p y : ℂ) ∈ U i → (p y : ℂ) ∈ U k → c i k (p y) = (Ψ i y)⁻¹ * Ψ k y := by
    intro i k y h1 h2
    by_cases hik : i = k
    · subst hik; simp only [c, if_true]; exact (nonsing_inv_mul _ (hΨ i y h1).2.2).symm
    · have h3 : c i k (p y) = (Ψ i (H.surj ⟨p y, (p y).2⟩).choose)⁻¹ * Ψ k (H.surj ⟨p y, (p y).2⟩).choose := by
        simp only [c, if_neg hik]; exact dif_pos (p y).2
      obtain ⟨δ, h4⟩ := H.trans (y := y) (y' := (H.surj ⟨p y, (p y).2⟩).choose) (H.surj ⟨p y, (p y).2⟩).choose_spec.symm
      rw [h3, ← h4, (hΨ i y h1).1, (hΨ k y h2).1, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (D.R _)⁻¹, nonsing_inv_mul _ (D.R_det _), Matrix.one_mul]
  have hc1 : ∀ i t, c i i t = 1 := fun i t => if_pos rfl
  have hex : ∀ t ∉ Z, ∃ y, (p y : ℂ) = t := fun t ht => (H.surj ⟨t, ht⟩).imp fun y hy => congrArg Subtype.val hy
  obtain ⟨e, φ, K, h1, h2, h3, h4, h5⟩ := hBG (Fin n) (Option ℂ) U none R c hR0 hU (fun z => ⟨some z, Metric.mem_ball_self (hr z)⟩) rfl (by
    intro i k t h1 h2
    by_cases hik : i = k
    · subst hik; exact (AnM.const 1 t).congr (Eventually.of_forall fun u => (hc1 i u).symm)
    · obtain ⟨y, rfl⟩ := hex t (hov i k t h1 h2 hik)
      refine push H (((hΨ i y h1).2.1.inv (hΨ i y h1).2.2).mul (hΨ k y h2).2.1) ?_
      filter_upwards [(pcont H).continuousAt ((hU i).mem_nhds h1), (pcont H).continuousAt ((hU k).mem_nhds h2)] with y' e1 e2
      exact hc i k y' e1 e2) (fun i t _ => hc1 i t) (by
    intro i k m t h1 h2 h3
    by_cases hik : i = k
    · subst hik; rw [hc1, Matrix.one_mul]
    by_cases hkm : k = m
    · subst hkm; rw [hc1, Matrix.mul_one]
    obtain ⟨y, rfl⟩ := hex t (hov i k t h1 h2 hik)
    rw [hc i k y h1 h2, hc k m y h2 h3, hc i m y h1 h3, Matrix.mul_assoc, ← Matrix.mul_assoc (Ψ k y), mul_nonsing_inv _ (hΨ k y h2).2.2, Matrix.one_mul])
  let F : Y → MM := fun y => Ψ (some (p y)) y * φ (some (p y)) (p y)
  have hself : ∀ t : ℂ, t ∈ U (some t) := fun t => Metric.mem_ball_self (hr t)
  have hF : ∀ i y, (p y : ℂ) ∈ U i → F y = Ψ i y * φ i (p y) := by
    intro i y hy
    have := h2 (some (p y)) i _ (hself _) hy
    simp only [F]
    rw [← this, hc _ _ y (hself _) hy, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ (hΨ _ y (hself _)).2.2, Matrix.one_mul]
  refine ⟨e, F, fun z => φ (some z), K, Real.log R, fun y _ => ⟨fun δ => ?_, ?_, ?_⟩, fun z hz => ⟨r z, g z, (hg z hz).1, (h1 (some z) z (hself z)).1, (h1 (some z) z (hself z)).2, fun w hw => ?_⟩, h3, h4, fun w hw => ?_, fun w hw => ?_⟩
  · have e1 : p (δ • y) = p y := deck.proj_smul δ y
    rw [hF (some (p y)) (δ • y) (by rw [e1]; exact hself _), hF (some (p y)) y (hself _), e1, (hΨ _ y (hself _)).1, Matrix.mul_assoc]
  · refine ((hΨ _ y (hself _)).2.1.mul (HolM.bs (h1 _ _ (hself (p y))).1)).congr ?_
    filter_upwards [(pcont H).continuousAt ((hU (some (p y))).mem_nhds (hself (p y)))] with y' hy'
    exact (hF (some (p y)) y' hy').symm
  · rw [hF _ y (hself _), det_mul]; exact (hΨ _ y (hself _)).2.2.mul (h1 _ _ (hself _)).2
  · have hd := (hg z hz).1
    have e1 : (p (g z w) : ℂ) = z + r z * Complex.exp w := hd.lft.2 w hw
    rw [hF (some z) (g z w), e1]
    · congr 1; exact (hg z hz).2 w hw
    · change _ ∈ Metric.ball z (r z)
      rw [e1, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hd.pos.le, Complex.norm_exp]
      have := Real.exp_lt_one_iff.mpr hw
      nlinarith [hd.pos]
  · exact hOut w ((Real.log_lt_iff_lt_exp hR0).mp hw)
  · have hw' : w ∈ Out R := (Real.log_lt_iff_lt_exp hR0).mp hw
    have e1 : (p (j w) : ℂ) = Complex.exp w := hj.2 w (hOut w hw')
    have e2 : Complex.exp w ∈ U none := by change R < ‖_‖; rw [Complex.norm_exp]; exact hw'
    rw [hF none (j w) (by rw [e1]; exact e2), e1, h5 _ e2, ← Matrix.mul_assoc, Complex.exp_neg]
    have e3 : Ψ none (j w) = Cc * diagonal fun k => Complex.exp (b k * w) := i1 w hw'
    rw [e3]
    congr 2; funext k
    rw [← Complex.exp_int_mul]

end gl

end Printed

end ComplexParking
