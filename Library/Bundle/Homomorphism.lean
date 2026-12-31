/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Bundle.Generators

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: a part of Lemma 6.5(1), The Strong Parking Conjecture for reflection groups (the existence half of the statement that delta_infinity, nu_1, ..., nu_k is a basis of the free group Pi_Sigma).

Objects. k >= 1. Sigma is the set of 0 and the k-th roots of unity. p : Y -> C \ Sigma is a universal covering, and Pi is its deck group. We use the coordinate w = log R + i phi for the point R e^(i phi). j is a fixed continuous lift of w -> e^w over the part R > 1, and delta_infinity is the deck transformation with delta_infinity j(w) = j(w + 2 pi i). For an integer i the sector S_i is the strip 2 pi i/k < phi < 2 pi (i+1)/k, and L_i : S_i -> Y is the lift of w -> e^w that agrees with j for R > 1. nu_i is the deck transformation such that, over the ray phi = 2 pi i/k and for R < 1, L_(i-1) continues into nu_i L_i.

Statement (hom_exists). For every group G, every a in G and all b_1, ..., b_k in G there is a homomorphism phi : Pi -> G with phi(delta_infinity) = a and phi(nu_i) = b_i for i = 1, ..., k.

Proof.
Step 1: cut systems (Cut). A cut system on C \ Z with values in G consists of open sets U_i that cover C \ Z and functions s_i : C \ Z -> G such that for t in the intersection of U_i and U_i' the quotient s_i(t')^(-1) s_i'(t') is constant for t' near t. The functions g_(i i')(t) = s_i(t)^(-1) s_i'(t) are locally constant transition functions. They satisfy the cocycle rule, and they act on G by right multiplication. So they glue a covering of C \ Z with the discrete fibre G (Cut.core).
Step 2: a function on Y (cut_fun). Y is simply connected and locally path connected, so the map p lifts to this covering. In a local trivialization i the second coordinate of the lift is locally constant. This gives a function Psi : Y -> G such that Psi(y) s_i(p(y)) is locally constant in y on the preimage of U_i, for every i.
Step 3: a homomorphism (cut_hom). For a deck transformation delta the function y -> Psi(delta y) Psi(y)^(-1) is locally constant, because the factors s_i(p(y)) cancel. Y is connected, so this function has one value phi(delta). Then Psi(delta y) = phi(delta) Psi(y) for all y, and phi(delta delta') = phi(delta) phi(delta'). So phi is a homomorphism.
Step 4: constancy (strip_const). Let l be continuous on a connected set Omega with values in the preimage of U_i. Then Psi(l(u)) s_i(p(l(u))) has one value on Omega.
Step 5: the cut system of the data (cutS, with sf, Us, jmp, eo). For m = 1, ..., k let ray m be the half line through e^(2 pi i m/k). Put eo_m = a if m = k and eo_m = 1 otherwise. The jump over the outer part (R > 1) of ray m is eo_m. The jump over the inner part (R < 1) is b_m eo_m. The first open set is the complement of all rays, with the function 1. For each m and each of the two parts there is one more open set: the points with R > 1 (or R < 1) that are not on the negative half line of ray m and not on another ray. Its function is (jump)^(-1) on the side where the imaginary part of t e^(-2 pi i m/k) is positive, and 1 elsewhere. These sets are open. They cover C \ Sigma: a point on a ray lies on exactly one ray m (ray_iff, fin_uniq), it is not 0, and it does not have the absolute value 1, because then it would be the root of unity e^(2 pi i m/k). The functions of two different open sets are locally constant at a common point, because such a point lies on neither of the two lines where a function could change (im_ne, sf_loc). The outer and the inner set of one ray are disjoint. So the quotients are locally constant.
Step 6: crossing a ray. Take Psi and phi of Steps 2 and 3 for this cut system. By Step 4 for the first open set, Psi is constant on L_i(S_i); call the value P_i. Take a small strip around the ray m in the coordinate w, on the side R > 1 or R < 1, and a lift l of w -> e^w on it. By Step 4 for the open set of this part, the value of Psi just below the ray is the value just above the ray times (jump)^(-1) (the function is 1 below and (jump)^(-1) above).
Outer part: with l = j we get P_m = P_(m-1) eo_m.
Inner part: the continuation g of L_(m-1) is nu_m L_m above the ray. So phi(nu_m) P_m = P_(m-1) b_m eo_m.
Step 7: the values. For m < k, eo_m = 1. So P_0 = P_1 = ... = P_(k-1) =: x. For m = k, P_k = x a. Also L_k(w + 2 pi i) = delta_infinity L_0(w) (del_shift), so P_k = phi(delta_infinity) x. Hence phi(delta_infinity) x = x a. From the outer and the inner equation, phi(nu_m) x eo_m = x b_m eo_m, so phi(nu_m) x = x b_m for m = 1, ..., k.
Step 8. The homomorphism delta -> x^(-1) phi(delta) x maps delta_infinity to a and nu_m to b_m.

=== STATEMENTS
* hom_exists : Let k >= 1, let p : Y -> C \ Sigma be a universal covering (Y simply connected, p a covering map), where Sigma is the set of 0 and the k-th roots of unity. Let j be a continuous lift of the exponential function on the set of the w with e^(Re w) greater than the largest absolute value of a point of Sigma. Let delta_infinity be a deck transformation with delta_infinity j(w) = j(w + 2 pi i) on this set. For every integer i let L_i be a continuous lift of the exponential function on the strip 2 pi i/k < Im w < 2 pi (i+1)/k that agrees with j where Re w > 0, and let nu_i be a deck transformation for which there is a continuous lift g of the exponential function on the set {Re w < 0, 2 pi (i-1)/k < Im w < 2 pi (i+1)/k} with g = L_(i-1) below the line Im w = 2 pi i/k and g = nu_i L_i above it. Then for every group G (in the lowest universe of types), every a in G and every b : {0, ..., k-1} -> G there is a group homomorphism phi from the deck group of p to G with phi(delta_infinity) = a and phi(nu_(m+1)) = b_m for every m in {0, ..., k-1}. The uniqueness of phi is not part of the statement.
  Reader verdict: FAITHFUL
-/

/-! # The homomorphism of the fundamental group

-/

set_option linter.unusedSectionVars false

set_option linter.style.haveILetI false

set_option linter.deprecated false

set_option autoImplicit false

open Topology Filter

namespace ComplexParking

namespace Printed

section cut

variable {Z : Finset ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Bs Z} {G : Type} [Group G] {ι : Type}

/-- open sets `U i` that cover `ℂ ∖ Z`, and functions `s i` whose quotients are locally constant -/
structure Cut (Z : Finset ℂ) (G : Type) [Group G] (ι : Type) where
  U : ι → Set (Bs Z)
  s : ι → Bs Z → G
  op : ∀ i, IsOpen (U i)
  cov : ∀ b, ∃ i, b ∈ U i
  loc : ∀ i i' b, b ∈ U i → b ∈ U i' → ∀ᶠ b' in 𝓝 b, (s i b')⁻¹ * s i' b' = (s i b)⁻¹ * s i' b

/-- the covering of `ℂ ∖ Z` with the fibre `G` that is glued by the quotients of the functions `s i` -/
noncomputable def Cut.core [TopologicalSpace G] [DiscreteTopology G] (C : Cut Z G ι) : FiberBundleCore ι (Bs Z) G where
  baseSet := C.U
  isOpen_baseSet := C.op
  indexAt b := (C.cov b).choose
  mem_baseSet_at b := (C.cov b).choose_spec
  coordChange i i' b v := v * ((C.s i b)⁻¹ * C.s i' b)
  coordChange_self i b _ v := by simp
  continuousOn_coordChange i i' := by
    rintro ⟨b, v⟩ ⟨⟨h1, h2⟩, -⟩
    refine ContinuousAt.continuousWithinAt ?_
    have h3 : ∀ᶠ q : Bs Z × G in 𝓝 (b, v), q.2 * ((C.s i q.1)⁻¹ * C.s i' q.1) = v * ((C.s i b)⁻¹ * C.s i' b) := by
      rw [nhds_prod_eq, nhds_discrete G]
      filter_upwards [(C.loc i i' b h1 h2).prod_mk (show ∀ᶠ v' in pure v, v' = v from rfl)] with q hq
      rw [hq.1, hq.2]
    exact (continuousAt_const (y := v * ((C.s i b)⁻¹ * C.s i' b))).congr (h3.mono fun _ h => h.symm)
  coordChange_comp i i' i'' b _ v := by group

theorem cut_fun (H : IsUCov Z p) (C : Cut Z G ι) : ∃ Ψ : Y → G, ∀ i y, p y ∈ C.U i → ∀ᶠ y' in 𝓝 y, Ψ y' * C.s i (p y') = Ψ y * C.s i (p y) := by
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  haveI := H.sc
  haveI := H.lpc
  let F := C.core
  have cov : IsCoveringMap (Bundle.TotalSpace.proj : Bundle.TotalSpace G F.Fiber → Bs Z) := FiberBundle.isCoveringMap
  obtain ⟨y0⟩ : Nonempty Y := inferInstance
  let q : C(Y, Bs Z) := ⟨p, H.cov.continuous⟩
  obtain ⟨f, ⟨-, hf⟩, -⟩ := cov.existsUnique_continuousMap_lifts q y0 (⟨p y0, (1 : G)⟩ : Bundle.TotalSpace G F.Fiber) rfl
  have hf : ∀ y, (f y).1 = p y := fun y => congrFun hf y
  let v : Y → G := fun y => (f y).2
  refine ⟨fun y => v y * (C.s (F.indexAt (f y).1) (f y).1)⁻¹, fun i y hy => ?_⟩
  have h0 : f y ∈ (F.localTriv i).source := by rw [FiberBundleCore.mem_localTriv_source, hf]; exact hy
  have h1 : ContinuousAt (fun y' => (F.localTriv i (f y')).2) y :=
    continuousAt_snd.comp (((F.localTriv i).continuousAt h0).comp f.continuous.continuousAt)
  have h2 : ∀ᶠ y' in 𝓝 y, (F.localTriv i (f y')).2 = (F.localTriv i (f y)).2 := by
    have := h1.eventually (show ∀ᶠ g in 𝓝 (F.localTriv i (f y)).2, g = (F.localTriv i (f y)).2 by rw [nhds_discrete]; exact rfl)
    exact this
  refine h2.mono fun y' h => ?_
  have h3 : ∀ y', (F.localTriv i (f y')).2 = v y' * (C.s (F.indexAt (f y').1) (f y').1)⁻¹ * C.s i (p y') := fun y' => by
    rw [FiberBundleCore.localTriv_apply, mul_assoc, ← hf y']; rfl
  rw [h3, h3] at h; exact h

/-- the homomorphism of a cut system -/
theorem cut_hom (H : IsUCov Z p) (C : Cut Z G ι) {Ψ : Y → G} (hΨ : ∀ i y, p y ∈ C.U i → ∀ᶠ y' in 𝓝 y, Ψ y' * C.s i (p y') = Ψ y * C.s i (p y)) :
    ∃ φ : deck p →* G, ∀ δ y, Ψ (δ • y) = φ δ * Ψ y := by
  haveI := H.sc
  obtain ⟨y0⟩ : Nonempty Y := inferInstance
  have h1 : ∀ δ : deck p, IsLocallyConstant fun y => Ψ (δ • y) * (Ψ y)⁻¹ := fun δ => by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun y => ?_
    obtain ⟨i, hi⟩ := C.cov (p y)
    have a1 := hΨ i y hi
    have a2 := (smul_cont δ).continuousAt.eventually (hΨ i (δ • y) (by rw [show p (δ • y) = p y from deck.proj_smul δ y]; exact hi))
    filter_upwards [a1, a2] with y' b1 b2
    rw [show p (δ • y') = p y' from deck.proj_smul δ y', show p (δ • y) = p y from deck.proj_smul δ y] at b2
    have e : ∀ a b c : G, a * b⁻¹ = (a * c) * (b * c)⁻¹ := fun a b c => by group
    rw [e _ _ (C.s i (p y')), b1, b2, ← e]
  have h2 : ∀ δ y, Ψ (δ • y) * (Ψ y)⁻¹ = Ψ (δ • y0) * (Ψ y0)⁻¹ := fun δ y => (h1 δ).apply_eq_of_preconnectedSpace y y0
  refine ⟨MonoidHom.mk' (fun δ => Ψ (δ • y0) * (Ψ y0)⁻¹) fun δ δ' => ?_, fun δ y => ?_⟩
  · beta_reduce
    rw [← h2 δ (δ' • y0), ← mul_smul]; group
  · change _ = Ψ (δ • y0) * (Ψ y0)⁻¹ * Ψ y
    rw [← h2 δ y]; group

theorem strip_const (C : Cut Z G ι) {Ψ : Y → G} (hΨ : ∀ i y, p y ∈ C.U i → ∀ᶠ y' in 𝓝 y, Ψ y' * C.s i (p y') = Ψ y * C.s i (p y))
    {Ω : Set ℂ} {l : ℂ → Y} (hl : ContinuousOn l Ω) (hc : IsPreconnected Ω) (i : ι) (hU : ∀ u ∈ Ω, p (l u) ∈ C.U i) {u v : ℂ} (hu : u ∈ Ω) (hv : v ∈ Ω) : Ψ (l u) * C.s i (p (l u)) = Ψ (l v) * C.s i (p (l v)) := by
  haveI : PreconnectedSpace Ω := isPreconnected_iff_preconnectedSpace.mp hc
  have h1 : IsLocallyConstant fun x : Ω => Ψ (l x) * C.s i (p (l x)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
    exact (continuousOn_iff_continuous_restrict.mp hl).continuousAt.eventually (hΨ i (l x) (hU x x.2))
  exact h1.apply_eq_of_preconnectedSpace ⟨u, hu⟩ ⟨v, hv⟩

end cut

variable {k : ℕ}

theorem zr_ne (i : ℤ) : zr k i ≠ 0 := Complex.exp_ne_zero _

theorem zr_div (w : ℂ) (i : ℤ) : Complex.exp w / zr k i = Complex.exp (w - sa k i * Complex.I) := by rw [zr, Complex.exp_sub]

theorem sub_im' (w : ℂ) (i : ℤ) : (w - sa k i * Complex.I).im = w.im - sa k i ∧ (w - sa k i * Complex.I).re = w.re := by simp

theorem not_slit {z : ℂ} (h : -z ∉ Complex.slitPlane) : z.im = 0 ∧ 0 ≤ z.re := by
  rw [Complex.mem_slitPlane_iff, not_or, not_not, Complex.neg_re, Complex.neg_im, neg_eq_zero] at h
  exact ⟨h.2, by linarith [h.1]⟩

/-- a point of the `w`-plane over a ray -/
theorem ray_iff (hk : 1 ≤ k) {w : ℂ} {i : ℤ} (h : -(Complex.exp w / zr k i) ∉ Complex.slitPlane) : ∃ m : ℤ, w.im = sa k (i + m * k) := by
  obtain ⟨h1, h2⟩ := not_slit h
  rw [zr_div] at h1 h2
  rw [Complex.exp_im, mul_eq_zero, or_iff_right (Real.exp_pos _).ne'] at h1
  rw [Complex.exp_re] at h2
  have h3 : 0 ≤ Real.cos (w - sa k i * Complex.I).im := nonneg_of_mul_nonneg_right h2 (Real.exp_pos _)
  have h4 : Real.cos (w - sa k i * Complex.I).im = 1 := by
    have := Real.sin_sq_add_cos_sq (w - sa k i * Complex.I).im
    rw [h1] at this; nlinarith
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).mp h4
  refine ⟨m, ?_⟩
  rw [(sub_im' w i).1] at hm
  have h5 : sa k (m * k) = m * (2 * Real.pi) := by rw [sa]; have := (kpos hk).ne'; push_cast; field_simp
  rw [sa_add, h5]; linarith

theorem fin_uniq {m m' : Fin k} {n : ℤ} (h : ((m : ℕ) : ℤ) + 1 = (m' : ℕ) + 1 + n * k) : m = m' := by
  have h1 : ((m : ℕ) : ℤ) = (m' : ℕ) + n * k := by linarith
  have h2 := congrArg (· % (k : ℤ)) h1
  simp only [Int.add_mul_emod_self_right] at h2
  rw [Int.emod_eq_of_lt (by omega) (by have := m.2; omega), Int.emod_eq_of_lt (by omega) (by have := m'.2; omega)] at h2
  exact Fin.ext (by exact_mod_cast h2)

theorem im_ne {z : ℂ} (h1 : z ∈ Complex.slitPlane) (h2 : -z ∈ Complex.slitPlane) : z.im ≠ 0 := fun h => by
  rw [Complex.mem_slitPlane_iff] at h1 h2
  rw [Complex.neg_re, Complex.neg_im, h, neg_zero] at h2
  rw [h] at h1
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · linarith
    · exact h2 rfl
  · exact h1 rfl

section data

variable {G : Type} [Group G] (a : G) (b : Fin k → G)

/-- the jump over the outer part of the ray `m + 1` -/
def eo (m : Fin k) : G := if (m : ℕ) + 1 = k then a else 1

/-- the jump over the ray `m + 1`: outer part (`true`), inner part (`false`) -/
def jmp (q : Fin k × Bool) : G := if q.2 then eo a q.1 else b q.1 * eo a q.1

/-- the quotient `t / e^(2πi (m+1)/k)` -/
noncomputable def qu (m : Fin k) (t : Bs (Sig k)) : ℂ := (t : ℂ) / zr k ((m : ℕ) + 1)

theorem qu_cont (m : Fin k) : Continuous (qu m) := continuous_subtype_val.div_const _

open Classical in
/-- the functions of the cut system -/
noncomputable def sf : Option (Fin k × Bool) → Bs (Sig k) → G
  | none, _ => 1
  | some q, t => if 0 < (qu q.1 t).im then (jmp a b q)⁻¹ else 1

/-- the open sets of the cut system -/
def Us : Option (Fin k × Bool) → Set (Bs (Sig k))
  | none => {t | ∀ m, -(qu m t) ∈ Complex.slitPlane}
  | some q => {t | (if q.2 then 1 < ‖(t : ℂ)‖ else ‖(t : ℂ)‖ < 1) ∧ qu q.1 t ∈ Complex.slitPlane ∧ ∀ m, m ≠ q.1 → -(qu m t) ∈ Complex.slitPlane}

theorem sf_loc {q : Fin k × Bool} {t : Bs (Sig k)} (h : (qu q.1 t).im ≠ 0) : ∀ᶠ t' in 𝓝 t, sf a b (some q) t' = sf a b (some q) t := by
  have hc : ContinuousAt (fun t' => (qu q.1 t').im) t := (Complex.continuous_im.comp (qu_cont q.1)).continuousAt
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [hc.eventually_lt_const h] with t' h'
    simp only [sf]; rw [if_neg (not_lt.mpr h.le), if_neg (not_lt.mpr h'.le)]
  · filter_upwards [hc.eventually_const_lt h] with t' h'
    simp only [sf]; rw [if_pos h, if_pos h']

/-- the cut system of the data `a, b_1, ..., b_k` -/
noncomputable def cutS (hk : 1 ≤ k) : Cut (Sig k) G (Option (Fin k × Bool)) where
  U := Us
  s := sf a b
  op i := by
    match i with
    | none =>
      simp only [Us, Set.setOf_forall]
      exact isOpen_iInter_of_finite fun m => Complex.isOpen_slitPlane.preimage (qu_cont m).neg
    | some (m, o) =>
      refine IsOpen.and ?_ (IsOpen.and (Complex.isOpen_slitPlane.preimage (qu_cont m)) ?_)
      · cases o
        · simpa using isOpen_lt (continuous_subtype_val.norm) continuous_const
        · simpa using isOpen_lt continuous_const (continuous_subtype_val.norm)
      · simp only [Set.setOf_forall]
        exact isOpen_iInter_of_finite fun m' => isOpen_iInter_of_finite fun _ => Complex.isOpen_slitPlane.preimage (qu_cont m').neg
  cov t := by
    by_cases h : ∀ m, -(qu m t) ∈ Complex.slitPlane
    · exact ⟨none, h⟩
    push Not at h
    obtain ⟨m, hm⟩ := h
    have ht : (t : ℂ) ≠ 0 := fun h => t.2 (by rw [h]; exact Finset.mem_insert_self _ _)
    have hex : Complex.exp (Complex.log t) = t := Complex.exp_log ht
    obtain ⟨h1, h2⟩ := not_slit hm
    have hq0 : qu m t ≠ 0 := div_ne_zero ht (zr_ne _)
    have h3 : 0 < (qu m t).re := lt_of_le_of_ne h2 fun h => hq0 (Complex.ext h.symm h1)
    have h4 : ‖(t : ℂ)‖ ≠ 1 := fun h => t.2 (by
      have h5 : ‖qu m t‖ = 1 := by rw [qu, norm_div, h, zr, Complex.norm_exp_ofReal_mul_I, div_one]
      have h6 : qu m t = 1 := by
        have h7 : qu m t = ((qu m t).re : ℂ) := Complex.ext rfl (by rw [h1, Complex.ofReal_im])
        rw [h7, Complex.norm_real, Real.norm_of_nonneg h2] at h5
        rw [h7, h5, Complex.ofReal_one]
      rw [qu, div_eq_one_iff_eq (zr_ne _)] at h6
      rw [h6]; exact mem_sig hk _)
    have h5 : ∀ m', m' ≠ m → -(qu m' t) ∈ Complex.slitPlane := fun m' hne => by
      by_contra hcon
      rw [qu, ← hex] at hm hcon
      obtain ⟨n, hn⟩ := ray_iff hk hm
      obtain ⟨n', hn'⟩ := ray_iff hk hcon
      have h6 : ((m : ℕ) : ℤ) + 1 + n * k = (m' : ℕ) + 1 + n' * k :=
        le_antisymm ((sa_le hk).mp (hn.symm.trans hn').le) ((sa_le hk).mp (hn'.symm.trans hn).le)
      exact hne (fin_uniq (n := n - n') (by linarith))
    rcases lt_or_gt_of_ne h4 with h | h
    · exact ⟨some (m, false), by simpa using h, Or.inl h3, h5⟩
    · exact ⟨some (m, true), by simpa using h, Or.inl h3, h5⟩
  loc i i' t hi hi' := by
    have one : ∀ m o, t ∈ Us (some (m, o)) → t ∈ Us none → ∀ᶠ t' in 𝓝 t, sf a b (some (m, o)) t' = sf a b (some (m, o)) t := fun m o h1 h2 => sf_loc a b (im_ne h1.2.1 (h2 m))
    match i, i' with
    | none, none => exact Eventually.of_forall fun _ => rfl
    | none, some (m, o) => exact (one m o hi' hi).mono fun t' h => by rw [h]; rfl
    | some (m, o), none => exact (one m o hi hi').mono fun t' h => by rw [h]; rfl
    | some (m, o), some (m', o') =>
      by_cases hm : m = m'
      · subst hm
        by_cases ho : o = o'
        · subst ho; exact Eventually.of_forall fun _ => by rw [inv_mul_cancel, inv_mul_cancel]
        · exfalso
          have a1 := hi.1; have a2 := hi'.1
          cases o <;> cases o' <;> simp at a1 a2 ho <;> linarith
      · filter_upwards [sf_loc a b (q := (m, o)) (im_ne hi.2.1 (hi'.2.2 m hm)), sf_loc a b (q := (m', o')) (im_ne hi'.2.1 (hi.2.2 m' (Ne.symm hm)))] with t' h1 h2
        rw [h1, h2]

end data

variable {Y : Type} [TopologicalSpace Y] {p : Y → Bs (Sig k)} {j : ℂ → Y}

/-- **the universal property**: for each group `G` and all `a, b_1, ..., b_k` there is a homomorphism `Π_Σ → G` with `δ_∞ ↦ a`, `ν_i ↦ b_i` -/
theorem hom_exists (hk : 1 ≤ k) (H : IsUCov (Sig k) p) (hj : IsEnd p j) {δi : deck p} (hδi : IsDinf p j δi) {L : ℤ → ℂ → Y} (hL : ∀ i, IsDel p j i (L i)) {ν : ℤ → deck p} (hν : ∀ i, IsNu p L i (ν i))
    {G : Type} [Group G] (a : G) (b : Fin k → G) : ∃ φ : deck p →* G, φ δi = a ∧ ∀ m : Fin k, φ (ν ((m : ℕ) + 1)) = b m := by
  have hpi := Real.pi_pos
  have hw := wpos hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let C := cutS a b hk
  obtain ⟨Ψ, hΨ⟩ := cut_fun H C
  obtain ⟨φ, hφ⟩ := cut_hom H C hΨ
  set e : ℝ := Real.pi / (2 * k) with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ Real.pi / 2 := by
    rw [he]; exact div_le_div_of_nonneg_left hpi.le two_pos (by linarith)
  have he2 : 4 * e = 2 * Real.pi / k := by rw [he]; have := (kpos hk).ne'; field_simp; ring
  -- the function `Ψ` on the sector `i`
  let c : ℤ → ℂ := fun i => ⟨1, sa k i + e⟩
  have hs1 : ∀ i : ℤ, sa k (i + 1) = sa k i + 4 * e := fun i => by rw [sa_add, sa_one, he2]
  have hc : ∀ i, c i ∈ Sct k i := fun i => ⟨by change sa k i < sa k i + e; linarith, by change sa k i + e < _; rw [hs1]; linarith⟩
  have hpL : ∀ i w, w ∈ Sct k i → ((p (L i w) : Bs (Sig k)) : ℂ) = Complex.exp w := fun i w hw => (hL i).1.2 w hw
  have onS : ∀ i w, w ∈ Sct k i → Ψ (L i w) = Ψ (L i (c i)) := fun i w hw => by
    have := strip_const C hΨ (hL i).1.1 (sct_convex i).isPreconnected none (fun u hu m => by
      by_contra hcon
      rw [qu, hpL i u hu] at hcon
      obtain ⟨n, hn⟩ := ray_iff hk hcon
      have h1 := (sa_lt hk).mp (hn ▸ hu.1); have h2 := (sa_lt hk).mp (hn ▸ hu.2); omega) hw (hc i)
    simpa [C, cutS, sf] using this
  -- the strips over the rays
  have strip : ∀ (m : Fin k) (o : Bool) (w : ℂ), (if o then 0 < w.re else w.re < 0) → |w.im - sa k ((m : ℕ) + 1)| < e → ∀ t : Bs (Sig k), (t : ℂ) = Complex.exp w → t ∈ Us (some (m, o)) := by
    intro m o w h1 h2 t ht
    have h2' := abs_lt.mp h2
    refine ⟨?_, ?_, fun m' hne => ?_⟩
    · cases o
      · simp only [Bool.false_eq_true, if_false] at h1 ⊢; rw [ht, Complex.norm_exp]; rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr h1
      · simp only [if_true] at h1 ⊢; rw [ht, Complex.norm_exp]; exact Real.one_lt_exp_iff.mpr h1
    · refine Or.inl ?_
      rw [qu, ht, zr_div, Complex.exp_re, (sub_im' _ _).1]
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith [h2'.1], by linarith [h2'.2]⟩)
    · by_contra hcon
      rw [qu, ht] at hcon
      obtain ⟨n, hn⟩ := ray_iff hk hcon
      rw [hn] at h2'
      have h3 : ((m' : ℕ) : ℤ) + 1 + n * k < (m : ℕ) + 1 + 1 := (sa_lt hk).mp (by rw [hs1]; linarith [h2'.2])
      have h4 : ((m : ℕ) : ℤ) + 1 < (m' : ℕ) + 1 + n * k + 1 := (sa_lt hk).mp (by rw [hs1 (((m' : ℕ) : ℤ) + 1 + n * k)]; linarith [h2'.1])
      have h5 : m = m' := fin_uniq (n := n) (by omega)
      exact hne h5.symm
  have hs : ∀ (m : Fin k) (o : Bool) (w : ℂ), |w.im - sa k ((m : ℕ) + 1)| < e → ∀ t : Bs (Sig k), (t : ℂ) = Complex.exp w →
      (sa k ((m : ℕ) + 1) < w.im → sf a b (some (m, o)) t = (jmp a b (m, o))⁻¹) ∧ (w.im < sa k ((m : ℕ) + 1) → sf a b (some (m, o)) t = 1) := by
    intro m o w h2 t ht
    have h2' := abs_lt.mp h2
    have h3 : (qu m t).im = Real.exp (w - sa k ((m : ℕ) + 1) * Complex.I).re * Real.sin (w.im - sa k ((m : ℕ) + 1)) := by rw [qu, ht, zr_div, Complex.exp_im, (sub_im' _ _).1]
    constructor
    · intro h
      simp only [sf]
      rw [if_pos]
      rw [h3]; exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [h2'.2]))
    · intro h
      simp only [sf]
      rw [if_neg]
      rw [h3, not_lt]; exact (mul_neg_of_pos_of_neg (Real.exp_pos _) (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [h2'.1]))).le
  -- the two jumps
  have cross : ∀ (m : Fin k) (o : Bool) (l : ℂ → Y), Lft p {w : ℂ | (if o then 0 < w.re else w.re < 0) ∧ |w.im - sa k ((m : ℕ) + 1)| < e} Complex.exp l → ∀ x : ℝ, (if o then 0 < x else x < 0) →
      Ψ (l ⟨x, sa k ((m : ℕ) + 1) - e / 2⟩) = Ψ (l ⟨x, sa k ((m : ℕ) + 1) + e / 2⟩) * (jmp a b (m, o))⁻¹ := by
    intro m o l hl x hx
    have a1 : |(⟨x, sa k ((m : ℕ) + 1) - e / 2⟩ : ℂ).im - sa k ((m : ℕ) + 1)| < e := by change |sa k ((m : ℕ) + 1) - e / 2 - sa k ((m : ℕ) + 1)| < e; rw [abs_lt]; constructor <;> linarith
    have a2 : |(⟨x, sa k ((m : ℕ) + 1) + e / 2⟩ : ℂ).im - sa k ((m : ℕ) + 1)| < e := by change |sa k ((m : ℕ) + 1) + e / 2 - sa k ((m : ℕ) + 1)| < e; rw [abs_lt]; constructor <;> linarith
    have hcv : IsPreconnected {w : ℂ | (if o then 0 < w.re else w.re < 0) ∧ |w.im - sa k ((m : ℕ) + 1)| < e} := by
      have h1 : {w : ℂ | |w.im - sa k ((m : ℕ) + 1)| < e} = {w : ℂ | sa k ((m : ℕ) + 1) - e < w.im} ∩ {w : ℂ | w.im < sa k ((m : ℕ) + 1) + e} := by
        ext w; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, abs_lt]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      have h2 : Convex ℝ {w : ℂ | |w.im - sa k ((m : ℕ) + 1)| < e} := by rw [h1]; exact (convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)
      cases o
      · simp only [Bool.false_eq_true, if_false]; exact ((convex_halfSpace_re_lt 0).inter h2).isPreconnected
      · simp only [if_true]; exact ((convex_halfSpace_re_gt 0).inter h2).isPreconnected
    have h3 := strip_const C hΨ hl.1 hcv (some (m, o)) (fun u hu => strip m o u hu.1 hu.2 _ (hl.2 u hu)) (u := ⟨x, sa k ((m : ℕ) + 1) - e / 2⟩) (v := ⟨x, sa k ((m : ℕ) + 1) + e / 2⟩) ⟨hx, a1⟩ ⟨hx, a2⟩
    have hCs : ∀ i t, C.s i t = sf a b i t := fun _ _ => rfl
    rw [hCs, hCs] at h3
    rw [(hs m o _ a1 _ (hl.2 _ ⟨hx, a1⟩)).2 (by change sa k ((m : ℕ) + 1) - e / 2 < _; linarith), (hs m o _ a2 _ (hl.2 _ ⟨hx, a2⟩)).1 (by change _ < sa k ((m : ℕ) + 1) + e / 2; linarith), mul_one] at h3
    exact h3
  have lo : ∀ (i : ℤ) (x : ℝ), (⟨x, sa k (i + 1) - e / 2⟩ : ℂ) ∈ Sct k i := fun i x => ⟨by change _ < sa k (i + 1) - e / 2; rw [hs1]; linarith, by change sa k (i + 1) - e / 2 < _; linarith⟩
  have hi : ∀ (i : ℤ) (x : ℝ), (⟨x, sa k i + e / 2⟩ : ℂ) ∈ Sct k i := fun i x => ⟨by change _ < sa k i + e / 2; linarith, by change sa k i + e / 2 < _; rw [hs1]; linarith⟩
  have outer : ∀ m : Fin k, Ψ (L ((m : ℕ) + 1) (c ((m : ℕ) + 1))) = Ψ (L (m : ℕ) (c (m : ℕ))) * eo a m := fun m => by
    have h1 := cross m true j ((jl hk hj).mono fun w hw => by simpa using hw.1) 1 (by simp)
    rw [← (hL (m : ℕ)).2 _ (lo _ _) one_pos, ← (hL ((m : ℕ) + 1)).2 _ (hi _ _) one_pos, onS _ _ (lo _ _), onS _ _ (hi _ _)] at h1
    rw [h1, jmp, if_pos rfl, inv_mul_cancel_right]
  have inner : ∀ m : Fin k, φ (ν ((m : ℕ) + 1)) * Ψ (L ((m : ℕ) + 1) (c ((m : ℕ) + 1))) = Ψ (L (m : ℕ) (c (m : ℕ))) * (b m * eo a m) := fun m => by
    obtain ⟨g, g1, g2, g3⟩ := hν ((m : ℕ) + 1)
    have hin : ∀ w : ℂ, w.re < 0 → |w.im - sa k ((m : ℕ) + 1)| < e → w ∈ Inn k ((m : ℕ) + 1) := fun w h1 h2 => by
      have h2' := abs_lt.mp h2
      refine ⟨h1, ?_, by rw [hs1]; linarith [h2'.2]⟩
      have := hs1 (((m : ℕ) : ℤ) + 1 - 1); rw [sub_add_cancel] at this; linarith [h2'.1]
    have h1 := cross m false g (g1.mono fun w hw => hin w (by simpa using hw.1) hw.2) (-1) (by simp)
    have hn : (-1 : ℝ) < 0 := by norm_num
    rw [g2 _ (hin _ hn (by change |sa k ((m : ℕ) + 1) - e / 2 - sa k ((m : ℕ) + 1)| < e; rw [abs_lt]; constructor <;> linarith)) (by change sa k ((m : ℕ) + 1) - e / 2 < _; linarith),
      g3 _ (hin _ hn (by change |sa k ((m : ℕ) + 1) + e / 2 - sa k ((m : ℕ) + 1)| < e; rw [abs_lt]; constructor <;> linarith)) (by change _ < sa k ((m : ℕ) + 1) + e / 2; linarith),
      hφ, add_sub_cancel_right, onS _ _ (lo _ _), onS _ _ (hi _ _)] at h1
    rw [h1, jmp, if_neg (by simp), inv_mul_cancel_right]
  have flat : ∀ n : ℕ, n < k → Ψ (L (n : ℤ) (c n)) = Ψ (L 0 (c 0)) := fun n => by
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have h1 := outer ⟨n, by omega⟩
      rw [eo, if_neg (by simp only []; omega), mul_one] at h1
      push_cast
      exact h1.trans (ih (by omega))
  set x := Ψ (L 0 (c 0)) with hx
  refine ⟨(MulAut.conj x⁻¹).toMonoidHom.comp φ, ?_, fun m => ?_⟩
  · have h1 := outer ⟨k - 1, by omega⟩
    have h2 : (((k - 1 : ℕ) : ℤ) + 1) = 0 + k := by omega
    rw [eo, if_pos (by simp only []; omega)] at h1
    simp only [] at h1
    rw [flat (k - 1) (by omega), h2, ← onS (0 + k) _ ((sct_shift hk).mpr (hc 0)), del_shift hk H hδi hL 0 _ (hc 0), hφ] at h1
    change x⁻¹ * φ δi * x⁻¹⁻¹ = a
    rw [inv_inv, mul_assoc, h1, inv_mul_cancel_left]
  · have h1 := inner m
    rw [outer m, flat m m.2] at h1
    change x⁻¹ * φ _ * x⁻¹⁻¹ = b m
    have h2 : φ (ν ((m : ℕ) + 1)) * x = x * b m := by
      have := congrArg (· * (eo a m)⁻¹) h1
      simpa [mul_assoc] using this
    rw [inv_inv, mul_assoc, h2, inv_mul_cancel_left]

end Printed

end ComplexParking
