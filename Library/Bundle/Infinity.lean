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
Written from the Lean proof.

Objects. Z is a finite set of complex numbers and p : Y -> C \ Z a map from a topological space Y. IsUCov Z p says that Y is simply connected and p is a covering map. deck p is the group of the homeomorphisms delta of Y with p o delta = p. Lft p Omega q l says that l : C -> Y is continuous on Omega and p(l(u)) = q(u) for u in Omega. A parametrized piece Par p Omega q l consists of an open set Omega in C and a lift l of q on Omega such that q has a holomorphic local inverse at each u in Omega: there is a function g that is analytic at q(u), with g(q(u)) = u and q(g(t)) = t for all t near q(u). R_Z is the maximum of the |z|, z in Z, Out(R_Z) = { w : R_Z < e^(Re w) }, and IsDinf p j delta says delta . j(w) = j(w + 2 pi i) for all w in Out(R_Z).

par_nhds. Let u be in Omega and y = delta . l(u). Then p(y) = p(l(u)) = q(u). Let g be the local inverse of q at u. For y' near y put u' = g(p(y')). p is continuous at y and g is continuous at q(u) = p(y), so u' is near g(q(u)) = u. As Omega is open, u' is in Omega for y' near y. As l is continuous at u and delta is continuous, delta . l(u') is near y. A covering map is locally injective: there is an open set V that contains y on which p is injective. For y' near y, both y' and delta . l(u') are in V, and p(delta . l(u')) = p(l(u')) = q(u') = q(g(p(y'))) = p(y'). So delta . l(u') = y'.

par_exp. Let l be a lift of e^w on an open set Omega and u in Omega. The function g(t) = u + log(t / e^u), with the principal logarithm, is analytic at t = e^u, because e^u / e^u = 1 is not on the cut. We have g(e^u) = u + log 1 = u. For each t that is not 0, e^(g(t)) = e^u t / e^u = t, and all t near e^u are not 0. So l is a parametrized piece.

dinf_zpow. Let delta . j(w) = j(w + 2 pi i) on Out(R_Z). Membership in Out(R_Z) depends only on the real part, so all w + 2 pi i m are in Out(R_Z) when w is. The claim is shown by induction on the integer m, in both directions from 0. The case m = 0 is trivial. For m >= 0, j(w + 2 pi i (m + 1)) = delta . j(w + 2 pi i m) = delta . delta^m . j(w) = delta^(m+1) . j(w). For the step from -m to -m - 1 put v = w + 2 pi i (-m - 1). Then delta . j(v) = j(v + 2 pi i) = j(w - 2 pi i m) = delta^(-m) . j(w), so j(v) = delta^(-1) delta^(-m) . j(w) = delta^(-m-1) . j(w).

=== STATEMENTS
* par_nhds : Let Z be a finite set of complex numbers, Y simply connected and p : Y -> C \ Z a covering map. Let Omega be an open subset of C, and let l : C -> Y be continuous on Omega with p(l(u)) = q(u) for u in Omega, where q : C -> C has at each u in Omega a local right inverse g that is analytic at q(u) with g(q(u)) = u and q(g(t)) = t for all t near q(u). Then for every deck transformation delta of p and every u in Omega, all points y' of some neighbourhood of delta . l(u) in Y have the form y' = delta . l(u') with u' in Omega.
  Reader verdict: FAITHFUL
* par_exp : Let p : Y -> C \ Z be any map from a topological space Y, Omega an open subset of C, and l : C -> Y a lift of w -> e^w on Omega (l is continuous on Omega and p(l(w)) = e^w there). Then (Omega, exp, l) is a parametrized piece: Omega is open, l is a lift of exp on Omega, and for each u in Omega there is g : C -> C, analytic at e^u, with g(e^u) = u and e^(g(t)) = t for all t near e^u.
  Reader verdict: FAITHFUL
* dinf_zpow : Let p : Y -> C \ Z be any map from a topological space Y, j : C -> Y any function, and delta a deck transformation of p with delta . j(w) = j(w + 2 pi i) for all w with R_Z < e^(Re w). Then for every integer m and every w with R_Z < e^(Re w), j(w + m (2 pi i)) = delta^m . j(w). Here R_Z is the maximum of the absolute values of the elements of Z, and 0 if Z is empty.
  Reader verdict: FAITHFUL
-/

/-! # The end at infinity

-/

set_option linter.unusedSectionVars false

set_option linter.style.haveILetI false

set_option linter.deprecated false

set_option autoImplicit false

open Topology Filter

namespace ComplexParking

namespace Printed

variable {Z : Finset ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Bs Z} {j : ℂ → Y}

/-- the translates of a parametrized piece are open -/
theorem par_nhds (H : IsUCov Z p) {Ω : Set ℂ} {q : ℂ → ℂ} {l : ℂ → Y} (P : Par p Ω q l) (δ : deck p) {u : ℂ} (hu : u ∈ Ω) : ∀ᶠ y' in 𝓝 (δ • l u), ∃ u' ∈ Ω, y' = δ • l u' := by
  have hq : q u = p (δ • l u) := ((congrArg Subtype.val (deck.proj_smul δ (l u))).trans (P.lft.2 u hu)).symm
  obtain ⟨g, g1, g2, g3⟩ := P.inv u hu
  rw [hq] at g1 g2 g3
  have hp := (pcont H).continuousAt (x := δ • l u)
  have hg : ContinuousAt (fun y' : Y => g (p y')) (δ • l u) := ContinuousAt.comp (f := fun y' : Y => (p y' : ℂ)) g1.continuousAt hp
  have hl : ContinuousAt l u := P.lft.1.continuousAt (P.op.mem_nhds hu)
  obtain ⟨V, hVo, hyV, hV⟩ := H.cov.isLocalHomeomorph.isLocallyInjective (δ • l u)
  have h1 : ContinuousAt (fun y' : Y => δ • l (g (p y'))) (δ • l u) := by
    refine (smul_cont δ).continuousAt.comp ?_
    exact ContinuousAt.comp (f := fun y' : Y => g (p y')) (by beta_reduce; rw [g2]; exact hl) hg
  have h2 : ∀ᶠ y' in 𝓝 (δ • l u), δ • l (g (p y')) ∈ V := h1 (by beta_reduce; rw [g2]; exact hVo.mem_nhds hyV)
  have h3 : ∀ᶠ y' in 𝓝 (δ • l u), g (p y') ∈ Ω := hg (by beta_reduce; rw [g2]; exact P.op.mem_nhds hu)
  filter_upwards [h2, h3, hVo.mem_nhds hyV, hp.eventually g3] with y' a1 a2 a3 a4
  exact ⟨_, a2, (hV a1 a3 (Subtype.ext ((congrArg Subtype.val (deck.proj_smul δ _)).trans ((P.lft.2 _ a2).trans a4)))).symm⟩

/-- lifts of the exponential map have holomorphic local inverses -/
theorem par_exp {Ω : Set ℂ} (ho : IsOpen Ω) {l : ℂ → Y} (hl : Lft p Ω Complex.exp l) : Par p Ω Complex.exp l := ⟨ho, hl, fun u _ => by
  refine ⟨fun t => u + Complex.log (t / Complex.exp u), analyticAt_const.add (AnalyticAt.clog (by fun_prop) ?_), ?_, ?_⟩
  · rw [div_self (Complex.exp_ne_zero _)]; exact Complex.one_mem_slitPlane
  · beta_reduce; rw [div_self (Complex.exp_ne_zero _), Complex.log_one, add_zero]
  · filter_upwards [isOpen_ne.mem_nhds (Complex.exp_ne_zero u)] with t ht
    rw [Complex.exp_add, Complex.exp_log (div_ne_zero ht (Complex.exp_ne_zero _)), mul_div_cancel₀ _ (Complex.exp_ne_zero _)]⟩

/-- the powers of `δ_∞` -/
theorem dinf_zpow {δ : deck p} (hδ : IsDinf p j δ) (m : ℤ) : ∀ w ∈ Out (RZ Z), j (w + m * (2 * Real.pi * Complex.I)) = δ ^ m • j w := by
  have hΩ : ∀ w ∈ Out (RZ Z), ∀ w' : ℂ, w'.re = w.re → w' ∈ Out (RZ Z) := fun w hw w' h => by change RZ Z < _; rw [h]; exact hw
  induction m with
  | zero => intro w _; simp
  | succ m ih =>
    intro w hw
    have e : w + ((m + 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) = (w + (m : ℤ) * (2 * Real.pi * Complex.I)) + 2 * Real.pi * Complex.I := by push_cast; ring
    rw [e, ← hδ _ (hΩ w hw _ (by simp)), ih w hw, add_comm (m : ℤ) 1, zpow_add, zpow_one, mul_smul]
  | pred m ih =>
    intro w hw
    set v := w + ((-(m : ℤ) - 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) with hv
    have e : w + ((-(m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) = v + 2 * Real.pi * Complex.I := by rw [hv]; push_cast; ring
    have h1 := ih w hw
    rw [e, ← hδ v (hΩ w hw _ (by rw [hv]; simp))] at h1
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, mul_smul, ← h1, inv_smul_smul]

end Printed

end ComplexParking
