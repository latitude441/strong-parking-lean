/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Bundle.Rays

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: the generation part of Lemma 6.5(1) of 'The Strong Parking Conjecture for reflection groups'. The Lean proof differs from the printed proof: it uses an open and closed set in the place of a path that crosses the rays finitely often. Freeness is not in this file.

Objects. Let k >= 1, let Sigma be the finite set of 0 and the k-th roots of unity, and let p : Y -> C \ Sigma be a universal covering (IsUCov) with deck group Pi. We use the coordinate w with exp(w) = t. The ray number i (i any integer) is the line Im w = a_i, where a_i = 2 pi i/k. The open strip S_i = {w : a_i < Im w < a_(i+1)} is the sector number i (Sct). The map j is a lift of exp on the half-plane Re w > 0 (the end at infinity). The deck transformation d (named delta_infinity, IsDinf) satisfies j(w + 2 pi I) = d j(w) far out. The map L_i (IsDel) is the lift of exp on the whole strip S_i that agrees with j where Re w > 0. The deck transformation nu_i (IsNu) describes the passage across the ray i inside the unit disk: there is a lift g of exp on {Re w < 0, a_(i-1) < Im w < a_(i+1)} that equals L_(i-1) below the ray i and nu_i L_i above it.

1. Shift (sct_shiftm). Im(w + 2 pi I m) = Im w + 2 pi m and a_(i+mk) = a_i + 2 pi m. So w + 2 pi I m lies in S_(i+mk) exactly when w lies in S_i.

2. Strips are disjoint (sct_uniq). If w lies in S_i and in S_i', then a_i < a_(i'+1) and a_i' < a_(i+1). As a is strictly increasing in i (sa_lt), i < i'+1 and i' < i+1, so i = i'.

3. Powers of d (del_zpow). For w in S_i, L_(i+mk)(w + 2 pi I m) = d^m L_i(w). Both sides are lifts of exp on the convex, so connected, set S_i. At a point of S_i with real part 1 both sides are values of j, and dinf_zpow gives equality there. Two lifts on a connected set that agree at one point are equal (Lft.eq).

4. Cosets (coset). Let w be in S_i, w' in S_i', and let alpha L_i(w) = beta L_i'(w') with deck transformations alpha, beta. Apply p: exp(w) = exp(w'), so w' = w + 2 pi I m for an integer m. By 1 and 2, i' = i + mk. By 3, alpha L_i(w) = beta d^m L_i(w). The deck group acts freely, so alpha = beta d^m.

5. Generic points. Gn is the set of the w on no ray. It is dense, because its complement is the inverse image under Im of a countable set and Im is open (gn_dense). Each w in Gn lies in some S_i, with i the integer part of Im w/(2 pi/k) (gn_sct).

6. Generation (gen_top). Let S be a subgroup of Pi that contains d and all nu_i. A chart (Cht) is a local homeomorphism l : Omega -> Y with p l = exp on an open set Omega such that for each generic u in Omega, l(u) = s L_i(u) for some s in S and some i with u in S_i.
(a) The charts and their deck translates cover Y. Let y be in Y, t = p(y), u = log t. If |t| < 1, then u lies in the region of the function g of some nu_i, and g is a chart, because its generic values are 1 L_(i-1) and nu_i L_i. If |t| = 1, then u is on no ray, because t is not a k-th root of unity; so u is in some S_i, and L_i is a chart. If |t| > 1, then j is a chart, because it equals L_i on S_i. In each case l(u) and y have the same image under p, so y = mu l(u) for a deck transformation mu.
(b) If mu l(u) = mu' l'(u') for two charts and mu lies in S, then mu' lies in S. The point has a neighbourhood that is covered by both translates (par_nhds), and Gn is dense. So there are a generic v near u and a v' in Omega' with mu l(v) = mu' l'(v'). Then exp(v) = exp(v'), so v' is also generic. Write l(v) = s L_i(v) and l'(v') = s' L_i'(v') with s, s' in S. By 4, mu s = mu' s' d^n. So mu' = mu s d^(-n) s'^(-1) lies in S.
(c) Let A be the set of the points mu l(u) with mu in S, and B the set of those with mu not in S. Both sets are open by par_nhds, they cover Y by (a), and they are disjoint by (b). A is not empty. Y is connected, so A = Y.
(d) Let delta be any deck transformation and x a point of S_0. The point delta L_0(x) lies in A, so it has a representation with a factor in S. By (b), delta lies in S. So S = Pi.

7. Finitely many generators (gen_closure). Assume only that S contains d and nu_1, ..., nu_k. The rule nu_(i+k) = d nu_i d^(-1) (nu_shift) and induction on n give: if nu_i is in S, then nu_(i+nk) and nu_(i-nk) are in S. Each integer i is r + 1 + qk with 0 <= r < k, so all nu_i lie in S, and 6 applies.

=== STATEMENTS
* sct_shiftm : For a natural number k >= 1, integers i and m, and a complex number w: w + m (2 pi I) lies in the open strip number i + m k if and only if w lies in the open strip number i. The strip number i is {w : 2 pi i/k < Im w < 2 pi (i+1)/k}.
  Reader verdict: FAITHFUL
* sct_uniq : For k >= 1, integers i and i', and a complex number w: if w lies in the open strips number i and number i', then i = i'.
  Reader verdict: FAITHFUL
* coset : Let k >= 1, let p : Y -> C \ Sigma be a universal covering (Sigma = {0} and the k-th roots of unity) with an end map j : C -> Y, let d be the deck transformation at infinity for p and j, and for each integer i let L_i be the lift on the strip number i that agrees with j where Re w > 0. Let w lie in the strip i and w' in the strip i', and let alpha and beta be deck transformations with alpha L_i(w) = beta L_i'(w'). Then there is an integer m with alpha = beta d^m.
  Reader verdict: FAITHFUL
* gen_top : Let k >= 1, let p : Y -> C \ Sigma be a universal covering, let j satisfy the end condition at infinity (IsEnd), let d be the deck transformation at infinity, let L_i (all integers i) be the sector lifts and nu_i (all integers i) deck transformations with the crossing property IsNu for the ray i. If a subgroup S of the deck group contains d and nu_i for every integer i, then S is the whole deck group.
  Reader verdict: FAITHFUL
* gen_closure : Under the same hypotheses as gen_top on k, p, j, d, L_i and nu_i: if a subgroup S of the deck group contains d and nu_1, ..., nu_k, then S is the whole deck group. (The statement is about every such subgroup S; it does not say that the generators are free.)
  Reader verdict: FAITHFUL
-/

/-! # Generators of the fundamental group of a finite complement in the plane

-/

set_option linter.unusedSectionVars false

set_option linter.style.haveILetI false

set_option linter.deprecated false

set_option autoImplicit false

open Topology Filter

namespace ComplexParking

namespace Printed

variable {k : ℕ} {Y : Type} [TopologicalSpace Y] {p : Y → Bs (Sig k)} {j : ℂ → Y}

theorem sct_shiftm (hk : 1 ≤ k) {i : ℤ} (m : ℤ) {w : ℂ} : w + m * (2 * Real.pi * Complex.I) ∈ Sct k (i + m * k) ↔ w ∈ Sct k i := by
  have h1 : (w + m * (2 * Real.pi * Complex.I)).im = w.im + m * (2 * Real.pi) := by simp
  have h2 : ∀ i : ℤ, sa k (i + m * k) = sa k i + m * (2 * Real.pi) := fun i => by
    rw [sa_add]; congr 1; rw [sa]; have := (kpos hk).ne'; push_cast; field_simp
  change (_ < (_ : ℂ).im ∧ (_ : ℂ).im < _) ↔ _
  rw [h1, add_right_comm i, h2, h2, add_lt_add_iff_right, add_lt_add_iff_right]; rfl

theorem sct_uniq (hk : 1 ≤ k) {i i' : ℤ} {w : ℂ} (h : w ∈ Sct k i) (h' : w ∈ Sct k i') : i = i' := by
  have h1 := (sa_lt hk).mp (h.1.trans h'.2); have h2 := (sa_lt hk).mp (h'.1.trans h.2); omega

theorem exp_shiftm (m : ℤ) (w : ℂ) : Complex.exp (w + m * (2 * Real.pi * Complex.I)) = Complex.exp w := by rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `δ_∞^m Δ_i = Δ_(i+mk)` -/
theorem del_zpow (hk : 1 ≤ k) (H : IsUCov (Sig k) p) {δi : deck p} (hδi : IsDinf p j δi) {L : ℤ → ℂ → Y} (hL : ∀ i, IsDel p j i (L i)) (i m : ℤ) : ∀ w ∈ Sct k i, L (i + m * k) (w + m * (2 * Real.pi * Complex.I)) = δi ^ m • L i w := by
  obtain ⟨m1, m2⟩ := sa_mid hk i
  have h1 : Lft p (Sct k i) Complex.exp fun w => L (i + m * k) (w + m * (2 * Real.pi * Complex.I)) :=
    ⟨(hL _).1.1.comp (by fun_prop) fun w hw => (sct_shiftm hk m).mpr hw, fun w hw => ((hL _).1.2 _ ((sct_shiftm hk m).mpr hw)).trans (exp_shiftm m w)⟩
  have hw : (⟨1, sa k i + Real.pi / k⟩ : ℂ) ∈ Sct k i := ⟨m1, m2⟩
  refine Lft.eq H h1 ((hL i).1.smul (δi ^ m)) (sct_convex i).isPreconnected hw ?_
  have h0 : (0 : ℝ) < (⟨1, sa k i + Real.pi / k⟩ : ℂ).re := one_pos
  rw [(hL _).2 _ ((sct_shiftm hk m).mpr hw) (by simp), (hL i).2 _ hw h0, dinf_zpow hδi m _ ((out_iff hk).mpr h0)]

/-- two translates of sectors that meet differ by a power of `δ_∞` -/
theorem coset (hk : 1 ≤ k) (H : IsUCov (Sig k) p) {δi : deck p} (hδi : IsDinf p j δi) {L : ℤ → ℂ → Y} (hL : ∀ i, IsDel p j i (L i)) {i i' : ℤ} {w w' : ℂ} (hw : w ∈ Sct k i) (hw' : w' ∈ Sct k i') {α β : deck p} (h : α • L i w = β • L i' w') : ∃ m : ℤ, α = β * δi ^ m := by
  have h1 : Complex.exp w' = Complex.exp w := by
    rw [← (hL i').1.2 w' hw', ← (hL i).1.2 w hw]
    have h2 := congrArg (fun y => (p y : ℂ)) h
    beta_reduce at h2
    rw [show p (α • L i w) = p (L i w) from deck.proj_smul α _, show p (β • L i' w') = p (L i' w') from deck.proj_smul β _] at h2
    exact h2.symm
  obtain ⟨m, rfl⟩ := Complex.exp_eq_exp_iff_exists_int.mp h1
  obtain rfl := sct_uniq hk hw' ((sct_shiftm hk m).mpr hw)
  rw [del_zpow hk H hδi hL i m w hw, ← mul_smul] at h
  exact ⟨m, H.free h⟩

/-- the points of the `w`-plane that lie on no ray -/
def Gn (k : ℕ) : Set ℂ := {w | ∀ i : ℤ, w.im ≠ sa k i}

theorem gn_dense : Dense (Gn k) := by
  have h1 : (Set.range fun i : ℤ => sa k i).Countable := Set.countable_range _
  have h2 : Dense (Complex.im ⁻¹' (Set.range fun i : ℤ => sa k i)ᶜ) := (h1.dense_compl ℝ).preimage Complex.isOpenMap_im
  have h3 : Complex.im ⁻¹' (Set.range fun i : ℤ => sa k i)ᶜ ⊆ Gn k := by
    intro w hw i h; exact hw ⟨i, h.symm⟩
  exact h2.mono h3

theorem gn_sct (hk : 1 ≤ k) {w : ℂ} (hw : w ∈ Gn k) : ∃ i : ℤ, w ∈ Sct k i := by
  have hp := wpos hk
  refine ⟨⌊w.im / (2 * Real.pi / k)⌋, lt_of_le_of_ne ?_ (hw _).symm, ?_⟩
  · rw [sa_eq]; exact (le_div_iff₀ hp).mp (Int.floor_le _)
  · rw [sa_eq]; push_cast; exact (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)

/-- a chart of `𝒴_Σ` whose generic points lie in the translates of the sectors under `S` -/
structure Cht (p : Y → Bs (Sig k)) (L : ℤ → ℂ → Y) (S : Subgroup (deck p)) (Ω : Set ℂ) (l : ℂ → Y) : Prop where
  par : Par p Ω Complex.exp l
  gen : ∀ u ∈ Ω, u ∈ Gn k → ∃ σ ∈ S, ∃ i : ℤ, u ∈ Sct k i ∧ l u = σ • L i u

/-- **generation**: a subgroup of `Π_Σ` that contains `δ_∞` and all `ν_i` is the whole group -/
theorem gen_top (hk : 1 ≤ k) (H : IsUCov (Sig k) p) (hj : IsEnd p j) {δi : deck p} (hδi : IsDinf p j δi) {L : ℤ → ℂ → Y} (hL : ∀ i, IsDel p j i (L i)) {ν : ℤ → deck p} (hν : ∀ i, IsNu p L i (ν i))
    (S : Subgroup (deck p)) (h1 : δi ∈ S) (h2 : ∀ i, ν i ∈ S) : S = ⊤ := by
  haveI := H.sc
  -- every point lies in a chart
  have cover : ∀ y : Y, ∃ (μ : deck p) (Ω : Set ℂ) (l : ℂ → Y) (u : ℂ), Cht p L S Ω l ∧ u ∈ Ω ∧ y = μ • l u := by
    intro y
    have ht : (p y : ℂ) ≠ 0 := fun h => (p y).2 (by rw [h]; exact Finset.mem_insert_self _ _)
    set u := Complex.log (p y) with hu
    have hex : Complex.exp u = p y := Complex.exp_log ht
    have key : ∀ (Ω : Set ℂ) (l : ℂ → Y), Cht p L S Ω l → u ∈ Ω → ∃ (μ : deck p) (Ω : Set ℂ) (l : ℂ → Y) (u : ℂ), Cht p L S Ω l ∧ u ∈ Ω ∧ y = μ • l u := fun Ω l hl hu' => by
      obtain ⟨μ, h⟩ := H.trans (y := l u) (y' := y) (Subtype.ext ((hl.par.lft.2 u hu').trans hex))
      exact ⟨μ, Ω, l, u, hl, hu', h.symm⟩
    rcases lt_trichotomy u.re 0 with hr | hr | hr
    · -- inner part
      obtain ⟨i, hi⟩ : ∃ i : ℤ, u ∈ Inn k i := by
        have hp := wpos hk
        refine ⟨⌊u.im / (2 * Real.pi / k)⌋, hr, ?_, ?_⟩
        · refine lt_of_lt_of_le ((sa_lt hk).mpr (sub_one_lt _)) ?_
          rw [sa_eq]; exact (le_div_iff₀ hp).mp (Int.floor_le _)
        · rw [sa_eq]; push_cast; exact (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
      obtain ⟨g, g1, g2, g3⟩ := hν i
      refine key _ g ⟨par_exp (inn_open i) g1, fun v hv hg => ?_⟩ hi
      rcases lt_or_gt_of_ne (hg i) with h | h
      · exact ⟨1, S.one_mem, i - 1, inn_low hv h, by rw [one_smul]; exact g2 v hv h⟩
      · exact ⟨ν i, h2 i, i, inn_up hv h, g3 v hv h⟩
    ·
      have hg : u ∈ Gn k := fun i hi => (p y).2 (by
        rw [← hex, show u = sa k i * Complex.I from Complex.ext (by simpa using hr) (by simpa using hi)]; exact mem_sig hk i)
      obtain ⟨i, hi⟩ := gn_sct hk hg
      exact key _ (L i) ⟨par_exp (sct_open i) (hL i).1, fun v hv _ => ⟨1, S.one_mem, i, hv, (one_smul _ _).symm⟩⟩ hi
    · -- outer part
      refine key _ j ⟨par_exp (isOpen_lt continuous_const Complex.continuous_re) (jl hk hj), fun v hv hg => ?_⟩ hr
      obtain ⟨i, hi⟩ := gn_sct hk hg
      exact ⟨1, S.one_mem, i, hi, by rw [one_smul]; exact ((hL i).2 v hi hv).symm⟩
  -- two charts at one point
  have uniq : ∀ {μ μ' : deck p} {Ω Ω' : Set ℂ} {l l' : ℂ → Y} {u u' : ℂ}, Cht p L S Ω l → Cht p L S Ω' l' → u ∈ Ω → u' ∈ Ω' → μ • l u = μ' • l' u' → μ ∈ S → μ' ∈ S := by
    intro μ μ' Ω Ω' l l' u u' hl hl' hu hu' he hμ
    have a1 := par_nhds H hl'.par μ' hu'
    rw [← he] at a1
    have a2 : ContinuousAt (fun v => μ • l v) u := (smul_cont μ).continuousAt.comp (hl.par.lft.1.continuousAt (hl.par.op.mem_nhds hu))
    obtain ⟨v, ⟨⟨v', hv', hvv⟩, hv⟩, hg⟩ := mem_closure_iff_nhds.mp (gn_dense (k := k) u) _ ((a2.eventually a1).and (hl.par.op.mem_nhds hu))
    obtain ⟨σ, hσ, i, hi, e1⟩ := hl.gen v hv hg
    have h3 : Complex.exp v' = Complex.exp v := by
      rw [← hl'.par.lft.2 v' hv', ← hl.par.lft.2 v hv]
      have h4 := congrArg (fun y => (p y : ℂ)) hvv
      beta_reduce at h4
      rw [show p (μ • l v) = p (l v) from deck.proj_smul μ _, show p (μ' • l' v') = p (l' v') from deck.proj_smul μ' _] at h4
      exact h4.symm
    obtain ⟨m, rfl⟩ := Complex.exp_eq_exp_iff_exists_int.mp h3
    have hg' : v + m * (2 * Real.pi * Complex.I) ∈ Gn k := fun n hn => by
      have h5 := (sct_shiftm hk m).mpr hi
      have h6 := (sa_lt hk).mp (hn ▸ h5.1); have h7 := (sa_lt hk).mp (hn ▸ h5.2); omega
    obtain ⟨σ', hσ', i', hi', e2⟩ := hl'.gen _ hv' hg'
    rw [e1, e2, ← mul_smul, ← mul_smul] at hvv
    obtain ⟨n, hn⟩ := coset hk H hδi hL hi hi' hvv
    have h8 : μ' = μ * σ * (δi ^ n)⁻¹ * σ'⁻¹ := by rw [hn]; group
    rw [h8]
    exact S.mul_mem (S.mul_mem (S.mul_mem hμ hσ) (S.inv_mem (S.zpow_mem h1 n))) (S.inv_mem hσ')
  -- the open and closed set
  let A : Set Y := {y | ∃ (μ : deck p) (Ω : Set ℂ) (l : ℂ → Y) (u : ℂ), Cht p L S Ω l ∧ u ∈ Ω ∧ y = μ • l u ∧ μ ∈ S}
  let B : Set Y := {y | ∃ (μ : deck p) (Ω : Set ℂ) (l : ℂ → Y) (u : ℂ), Cht p L S Ω l ∧ u ∈ Ω ∧ y = μ • l u ∧ μ ∉ S}
  have hA : IsOpen A := isOpen_iff_mem_nhds.mpr fun y ⟨μ, Ω, l, u, hl, hu, e, hμ⟩ => by
    subst e; exact (par_nhds H hl.par μ hu).mono fun y' ⟨u', hu', e⟩ => ⟨μ, Ω, l, u', hl, hu', e, hμ⟩
  have hB : IsOpen B := isOpen_iff_mem_nhds.mpr fun y ⟨μ, Ω, l, u, hl, hu, e, hμ⟩ => by
    subst e; exact (par_nhds H hl.par μ hu).mono fun y' ⟨u', hu', e⟩ => ⟨μ, Ω, l, u', hl, hu', e, hμ⟩
  have hAB : Aᶜ = B := by
    ext y; constructor
    · intro hy
      obtain ⟨μ, Ω, l, u, hl, hu, e⟩ := cover y
      exact ⟨μ, Ω, l, u, hl, hu, e, fun h => hy ⟨μ, Ω, l, u, hl, hu, e, h⟩⟩
    · rintro ⟨μ, Ω, l, u, hl, hu, e, hμ⟩ ⟨μ', Ω', l', u', hl', hu', e', hμ'⟩
      exact hμ (uniq hl' hl hu' hu (e'.symm.trans e) hμ')
  obtain ⟨m1, m2⟩ := sa_mid hk 0
  have hw : (⟨1, sa k 0 + Real.pi / k⟩ : ℂ) ∈ Sct k 0 := ⟨m1, m2⟩
  have hc0 : Cht p L S (Sct k 0) (L 0) := ⟨par_exp (sct_open 0) (hL 0).1, fun v hv _ => ⟨1, S.one_mem, 0, hv, (one_smul _ _).symm⟩⟩
  have hU : A = Set.univ := IsClopen.eq_univ ⟨⟨by rw [hAB]; exact hB⟩, hA⟩ ⟨L 0 _, 1, _, L 0, _, hc0, hw, (one_smul _ _).symm, S.one_mem⟩
  refine (Subgroup.eq_top_iff' S).mpr fun δ => ?_
  obtain ⟨μ, Ω, l, u, hl, hu, e, hμ⟩ : δ • L 0 (⟨1, sa k 0 + Real.pi / k⟩ : ℂ) ∈ A := hU ▸ Set.mem_univ _
  exact uniq hl hc0 hu hw e.symm hμ

/-- `δ_∞, ν_1, ..., ν_k` generate `Π_Σ` -/
theorem gen_closure (hk : 1 ≤ k) (H : IsUCov (Sig k) p) (hj : IsEnd p j) {δi : deck p} (hδi : IsDinf p j δi) {L : ℤ → ℂ → Y} (hL : ∀ i, IsDel p j i (L i)) {ν : ℤ → deck p} (hν : ∀ i, IsNu p L i (ν i))
    (S : Subgroup (deck p)) (h1 : δi ∈ S) (h2 : ∀ i : Fin k, ν ((i : ℕ) + 1) ∈ S) : S = ⊤ := by
  refine gen_top hk H hj hδi hL hν S h1 fun i => ?_
  have sh : ∀ i : ℤ, ν (i + k) = δi * ν i * δi⁻¹ := nu_shift hk H hδi hL hν
  have up : ∀ (n : ℕ) (i : ℤ), ν i ∈ S → ν (i + n * k) ∈ S ∧ ν (i - n * k) ∈ S := fun n => by
    induction n with
    | zero => intro i hi; simpa using hi
    | succ n ih =>
      intro i hi
      obtain ⟨a, b⟩ := ih i hi
      constructor
      · rw [show i + ((n + 1 : ℕ) : ℤ) * k = i + n * k + k by push_cast; ring, sh]
        exact S.mul_mem (S.mul_mem h1 a) (S.inv_mem h1)
      · have h3 := sh (i - ((n + 1 : ℕ) : ℤ) * k)
        rw [show i - ((n + 1 : ℕ) : ℤ) * k + k = i - n * k by push_cast; ring] at h3
        have h4 : ν (i - ((n + 1 : ℕ) : ℤ) * k) = δi⁻¹ * ν (i - n * k) * δi := by rw [h3]; group
        rw [h4]; exact S.mul_mem (S.mul_mem (S.inv_mem h1) b) h1
  have hk0 : (0 : ℤ) < k := by exact_mod_cast hk
  have a1 := Int.emod_nonneg (i - 1) hk0.ne'
  have a2 := Int.emod_lt_of_pos (i - 1) hk0
  have a3 := h2 ⟨((i - 1) % k).toNat, by omega⟩
  have a4 : i = (((i - 1) % k).toNat : ℤ) + 1 + ((i - 1) / k) * k := by
    rw [Int.toNat_of_nonneg a1]; linarith [Int.emod_add_mul_ediv (i - 1) k, mul_comm (k : ℤ) ((i - 1) / k)]
  rw [a4]
  rcases Int.eq_nat_or_neg ((i - 1) / k) with ⟨n, h | h⟩
  · rw [h]; exact (up n _ a3).1
  · rw [h, neg_mul, ← sub_eq_add_neg]; exact (up n _ a3).2

end Printed

end ComplexParking
