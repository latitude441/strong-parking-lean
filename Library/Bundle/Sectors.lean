/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Bundle.Infinity

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Lemma 6.5 of "The Strong Parking Conjecture for reflection groups", part (2), first statement, and the preparations for that lemma.

Objects. k is a natural number and Sig = {0} together with all e^{2 pi i j / k}. For an integer i, sa(i) = 2 pi i / k (a real number); Sct(i) = {w : sa(i) < Im w < sa(i+1)}; Inn(i) = {w : Re w < 0, sa(i-1) < Im w < sa(i+1)}. p : Y -> C minus Sig is the universal covering, j is a lift of e^w over the end at infinity, i.e. over the set of w with e^{Re w} greater than max |z| (z in Sig), and delta_inf is the deck transformation with delta_inf j(w) = j(w + 2 pi i). IsDel p j i L says that L is a lift of e^w on the strip Sct(i) and L = j at the points of Sct(i) with Re w > 0. IsNu p L i nu says that there is a lift g of e^w on Inn(i) with g = L(i-1) on the part below the line Im w = sa(i) and g = nu L(i) on the part above it. All lifts are continuous on the named region.

The strips. kpos, wpos, sa_eq, sa_add, sa_one, sa_zero, sa_lt, sa_le and sa_mid are arithmetic with sa(i) = i (2 pi / k). A strip and the set Inn(i) are given by strict inequalities for Re w and Im w, so they are open (sct_open, inn_open), and a strip is convex (sct_convex). inn_low and inn_up are immediate from the definitions. Since e^w is never 0, e^w in Sig means that e^w is a k-th root of unity; so Re w = 0 and Im w is a multiple of 2 pi / k (sig_mem). Conversely e^{i sa(i)} is a k-th root of unity (mem_sig). The maximum of |z| over Sig is 1, so the end region is Re w > 0 (out_iff). If w is in a strip, then Im w is strictly between two consecutive multiples, so e^w is not in Sig (sct_nmem). If Re w < 0, then 0 < |e^w| < 1, so e^w is not in Sig (neg_nmem). Hence e^w maps the strips and the left half plane into C minus Sig. By out_iff, j is a lift on Re w > 0 (jl).

del_exists. The strip Sct(i) is convex and e^w maps it into C minus Sig, so e^w has a lift L with any given start value. Take the start value j(w1) at a point w1 of the strip with Re w1 > 0. On the convex set of points of the strip with Re w > 0 both L and j are lifts of the same map, and they agree at w1; so they agree there.

nu_exists. The set Inn(i) is convex, and e^w maps it into C minus Sig by neg_nmem. Let g be the lift on Inn(i) that agrees with L(i-1) at one point below the line. By uniqueness on the convex lower part, g = L(i-1) there. On the upper part, which is convex, g and L(i) are lifts of the same map. At one point they differ by exactly one deck transformation nu, and then g = nu L(i) on the whole upper part. If nu' also works with a lift g', then g' = L(i-1) = g below, so g' = g, so nu L(i) = nu' L(i) at a point, and nu = nu', because the action is free.

Shift. Im(w + 2 pi i) = Im w + 2 pi = Im w + sa(k) (im_shift'), so w + 2 pi i is in Sct(i+k) exactly when w is in Sct(i) (sct_shift), and e^{w + 2 pi i} = e^w (exp_shift). For del_shift: w -> L(i+k)(w + 2 pi i) and w -> delta_inf L(i)(w) are lifts of e^w on Sct(i). For Re w > 0 the first is j(w + 2 pi i) = delta_inf j(w), which is the second. So they are equal on the strip. For nu_shift: if g is the lift for nu_i on Inn(i), then w -> delta_inf g(w - 2 pi i) is a lift on Inn(i+k); below the line it is delta_inf L(i-1)(w - 2 pi i) = L(i+k-1)(w), and above it is delta_inf nu_i L(i)(w - 2 pi i) = delta_inf nu_i delta_inf^{-1} L(i+k)(w). The uniqueness in nu_exists gives nu_{i+k} = delta_inf nu_i delta_inf^{-1}.

disc_zero. The left half plane is convex, so e^w has a lift g on it with g = L(0) at a point of Sct(0). Then g = L(0) on the part of Sct(0) with Re w < 0. Assume g = nu_1 ... nu_m L(m) on the part of Sct(m) with Re w < 0. The lift on Inn(m+1) that belongs to nu_{m+1}, multiplied by nu_1 ... nu_m, agrees with g below the line Im w = sa(m+1), so it agrees with g on Inn(m+1). Above the line this says g = nu_1 ... nu_m nu_{m+1} L(m+1). This is the induction step.

circ_zero. Let w0 be in Sct(0) with Re w0 < 0 and put l(phi) = g(w0 + i phi). It is continuous and p(l(phi)) = e^{w0} e^{i phi}. l(0) = L(0)(w0). For phi = 2 pi, sct_shift, disc_zero with m = k, and del_shift give l(2 pi) = nu_1 ... nu_k L(k)(w0 + 2 pi i) = nu_1 ... nu_k delta_inf L(0)(w0). So the loop around 0 is nu_1 ... nu_k delta_inf.

=== STATEMENTS
* kpos : For a natural number k >= 1, the real number k is positive.
  Reader verdict: FAITHFUL
* wpos : For k >= 1, 0 < 2 pi / k.
  Reader verdict: FAITHFUL
* sa_eq : For every natural k and integer i, sa(i) = i * (2 pi / k) (for k = 0 the quotient is 0 by the convention x/0 = 0).
  Reader verdict: FAITHFUL
* sa_add : For every natural k and integers i, m: sa(i + m) = sa(i) + sa(m).
  Reader verdict: FAITHFUL
* sa_one : For every natural k: sa(1) = 2 pi / k.
  Reader verdict: FAITHFUL
* sa_zero : For every natural k: sa(0) = 0.
  Reader verdict: FAITHFUL
* sa_lt : For k >= 1 and integers i, m: sa(i) < sa(m) if and only if i < m.
  Reader verdict: FAITHFUL
* sa_le : For k >= 1 and integers i, m: sa(i) <= sa(m) if and only if i <= m.
  Reader verdict: FAITHFUL
* sct_convex : For every natural k and integer i, the strip Sct(i) = {w : sa(i) < Im w < sa(i+1)} is a convex subset of C over R.
  Reader verdict: FAITHFUL
* sct_open : For every natural k and integer i, the strip Sct(i) is open.
  Reader verdict: FAITHFUL
* inn_open : For every natural k and integer i, the set Inn(i) = {w : Re w < 0, sa(i-1) < Im w < sa(i+1)} is open.
  Reader verdict: FAITHFUL
* sig_mem : Let k >= 1. If e^w is in Sig = {0} union {e^{2 pi i j / k}}, then Re w = 0 and there is an integer i with Im w = sa(i).
  Reader verdict: FAITHFUL
* mem_sig : Let k >= 1. For each integer i the number e^{i sa(i)} (imaginary unit times the real number sa(i)) is in Sig.
  Reader verdict: FAITHFUL
* out_iff : Let k >= 1. A complex w is in the end region of Sig (e^{Re w} greater than the maximum of |z| over z in Sig) if and only if 0 < Re w.
  Reader verdict: FAITHFUL
* sct_nmem : Let k >= 1 and w in Sct(i) for an integer i. Then e^w is not in Sig.
  Reader verdict: FAITHFUL
* neg_nmem : Let k >= 1 and Re w < 0. Then e^w is not in Sig.
  Reader verdict: FAITHFUL
* im_shift' : For every complex w: Im(w + 2 pi i) = Im w + 2 pi, and Re(w + 2 pi i) = Re w.
  Reader verdict: FAITHFUL
* inn_low : For every natural k: if w is in Inn(i) and Im w < sa(i), then w is in Sct(i - 1).
  Reader verdict: FAITHFUL
* inn_up : For every natural k: if w is in Inn(i) and sa(i) < Im w, then w is in Sct(i).
  Reader verdict: FAITHFUL
* sa_mid : For k >= 1 and an integer i: sa(i) < sa(i) + pi/k and sa(i) + pi/k < sa(i+1).
  Reader verdict: FAITHFUL
* jl : Let k >= 1 and let j be an end of p : Y -> C minus Sig (a continuous lift of e^w over the end region). Then j is a lift of e^w on {w : Re w > 0}.
  Reader verdict: FAITHFUL
* del_exists : Let k >= 1, p : Y -> C minus Sig the universal covering, j an end of p, and i an integer. Then there is a map L : C -> Y that is a lift of e^w on Sct(i) and equals j at the points of Sct(i) with Re w > 0.
  Reader verdict: FAITHFUL
* nu_exists : Let k >= 1, p the universal covering of C minus Sig, and let L(i), for all integers i, be maps with IsDel p j i L(i) for one map j. (It is not a hypothesis that j is an end.) Then for each integer i there is exactly one deck transformation nu for which some lift g of e^w on Inn(i) equals L(i-1) where Im w < sa(i) and equals nu L(i) where Im w > sa(i).
  Reader verdict: FAITHFUL
* sct_shift : Let k >= 1 and i an integer. Then w + 2 pi i is in Sct(i + k) if and only if w is in Sct(i) (in the first expression i is the imaginary unit).
  Reader verdict: FAITHFUL
* exp_shift : For every complex w: exp(w + 2 pi i) = exp(w).
  Reader verdict: FAITHFUL
* del_shift : Let k >= 1, p the universal covering, delta_inf the deck transformation with delta_inf j(w) = j(w + 2 pi i) on the end region, and IsDel p j i L(i) for all integers i. Then for each integer i and each w in Sct(i): L(i+k)(w + 2 pi i) = delta_inf L(i)(w).
  Reader verdict: FAITHFUL
* nu_shift : Under the hypotheses of del_shift, let nu_i satisfy IsNu p L i nu_i for all integers i. Then nu_{i+k} = delta_inf nu_i delta_inf^{-1} for each integer i.
  Reader verdict: FAITHFUL
* disc_zero : Let k >= 1, p the universal covering, IsDel p j i L(i) and IsNu p L i nu_i for all integers i. Then there is a lift g of e^w on {Re w < 0} such that for every natural number m (not only m <= k) and every w in Sct(m) with Re w < 0: g(w) = nu_1 nu_2 ... nu_m L(m)(w).
  Reader verdict: FAITHFUL
* circ_zero : Under the hypotheses of nu_shift, let w0 be in Sct(0) with Re w0 < 0. Then there is a continuous map l from R to Y with p(l(phi)) = e^{w0} e^{i phi} for all real phi, l(0) = L(0)(w0), and l(2 pi) = (nu_1 nu_2 ... nu_k delta_inf) L(0)(w0).
  Reader verdict: FAITHFUL
-/

/-! # Sectors and shifts

-/

set_option linter.unusedSectionVars false

set_option linter.style.haveILetI false

set_option linter.deprecated false

set_option autoImplicit false

open Topology Filter

namespace ComplexParking

namespace Printed

/-! ## the set `Σ` and the sectors -/
/-- `Σ = {0} ∪ {e^(2πi j/k)}` -/
noncomputable def Sig (k : ℕ) : Finset ℂ := insert 0 (Finset.univ.image fun i : Fin k => Complex.exp (2 * Real.pi * Complex.I * (i : ℕ) / k))

/-- the angle `2π i/k` of the ray `i` -/
noncomputable def sa (k : ℕ) (i : ℤ) : ℝ := 2 * Real.pi * i / k

variable {k : ℕ}

theorem kpos (hk : 1 ≤ k) : (0 : ℝ) < k := by exact_mod_cast hk

theorem wpos (hk : 1 ≤ k) : 0 < 2 * Real.pi / k := div_pos Real.two_pi_pos (kpos hk)

theorem sa_eq (i : ℤ) : sa k i = i * (2 * Real.pi / k) := by rw [sa]; ring

theorem sa_add (i m : ℤ) : sa k (i + m) = sa k i + sa k m := by simp only [sa_eq]; push_cast; ring

theorem sa_one : sa k 1 = 2 * Real.pi / k := by rw [sa_eq]; simp

theorem sa_zero : sa k 0 = 0 := by rw [sa_eq]; simp

theorem sa_k (hk : 1 ≤ k) : sa k k = 2 * Real.pi := by rw [sa]; have := (kpos hk).ne'; push_cast; field_simp

theorem sa_lt (hk : 1 ≤ k) {i m : ℤ} : sa k i < sa k m ↔ i < m := by
  rw [sa_eq, sa_eq, mul_lt_mul_iff_of_pos_right (wpos hk)]; exact Int.cast_lt

theorem sa_le (hk : 1 ≤ k) {i m : ℤ} : sa k i ≤ sa k m ↔ i ≤ m := by
  rw [sa_eq, sa_eq, mul_le_mul_iff_of_pos_right (wpos hk)]; exact Int.cast_le

/-- the sector `Δ_i`: `2π i/k < φ < 2π (i+1)/k`, `w = log R + iφ` -/
def Sct (k : ℕ) (i : ℤ) : Set ℂ := {w | sa k i < w.im ∧ w.im < sa k (i + 1)}

/-- the inner part of `Δ_(i-1)`, `Δ_i` and of the ray between them, `R < 1` -/
def Inn (k : ℕ) (i : ℤ) : Set ℂ := {w | w.re < 0 ∧ sa k (i - 1) < w.im ∧ w.im < sa k (i + 1)}

theorem sct_convex (i : ℤ) : Convex ℝ (Sct k i) := (convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)

theorem sct_open (i : ℤ) : IsOpen (Sct k i) := (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)

theorem inn_convex (i : ℤ) : Convex ℝ (Inn k i) := (convex_halfSpace_re_lt _).inter ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))

theorem inn_open (i : ℤ) : IsOpen (Inn k i) := (isOpen_lt Complex.continuous_re continuous_const).inter ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const))

/-- the points of the `w`-plane over `Σ` -/
theorem sig_mem (hk : 1 ≤ k) {w : ℂ} (h : Complex.exp w ∈ Sig k) : w.re = 0 ∧ ∃ i : ℤ, w.im = sa k i := by
  rw [Sig, Finset.mem_insert] at h
  rcases h with h | h
  · exact absurd h (Complex.exp_ne_zero _)
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hi.symm
  have h1 : w = ((sa k ((i : ℕ) + m * k) : ℝ) : ℂ) * Complex.I := by
    rw [hm, sa]; have := (kpos hk).ne'; have : (k : ℂ) ≠ 0 := by exact_mod_cast this
    push_cast; field_simp
  refine ⟨by rw [h1]; simp, (i : ℕ) + m * k, by rw [h1]; simp⟩

theorem mem_sig (hk : 1 ≤ k) (i : ℤ) : Complex.exp (sa k i * Complex.I) ∈ Sig k := by
  have hk0 : (0 : ℤ) < k := by exact_mod_cast hk
  refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨(i % k).toNat, ?_⟩, Finset.mem_univ _, ?_⟩)
  · have h1 := Int.emod_nonneg i hk0.ne'; have h2 := Int.emod_lt_of_pos i hk0; omega
  · rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-(i / k), ?_⟩
    have h1 := Int.emod_nonneg i hk0.ne'
    have h2 : (((i % k).toNat : ℕ) : ℂ) = i - k * (i / k : ℤ) := by
      have h3 : (((i % k).toNat : ℕ) : ℤ) = i - k * (i / k) := by rw [Int.toNat_of_nonneg h1, Int.emod_def]
      exact_mod_cast congrArg (Int.cast : ℤ → ℂ) h3
    have h3 : (k : ℂ) ≠ 0 := by exact_mod_cast (kpos hk).ne'
    simp only []
    rw [h2, sa]; push_cast; field_simp; ring

theorem sig_norm {z : ℂ} (h : z ∈ Sig k) : ‖z‖ ≤ 1 := by
  rw [Sig, Finset.mem_insert] at h
  rcases h with h | h
  · rw [h, norm_zero]; exact zero_le_one
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
  rw [← hi, Complex.norm_exp]
  have : (2 * Real.pi * Complex.I * (i : ℕ) / k : ℂ) = ((2 * Real.pi * (i : ℕ) / k : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this]; simp

theorem out_iff (hk : 1 ≤ k) {w : ℂ} : w ∈ Out (RZ (Sig k)) ↔ 0 < w.re := by
  have h1 : RZ (Sig k) = 1 := by
    refine le_antisymm ?_ ?_
    · have : (Sig k).sup (fun z => ‖z‖₊) ≤ 1 := Finset.sup_le fun z hz => by exact_mod_cast sig_norm hz
      exact_mod_cast this
    · have := le_RZ (mem_sig hk 0)
      rwa [sa_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, norm_one] at this
  change RZ (Sig k) < _ ↔ _
  rw [h1]; exact Real.one_lt_exp_iff

theorem sct_nmem (hk : 1 ≤ k) {i : ℤ} {w : ℂ} (hw : w ∈ Sct k i) : Complex.exp w ∉ Sig k := fun h => by
  obtain ⟨-, m, hm⟩ := sig_mem hk h
  have h1 := (sa_lt hk).mp (hm ▸ hw.1); have h2 := (sa_lt hk).mp (hm ▸ hw.2); omega

theorem neg_nmem (hk : 1 ≤ k) {w : ℂ} (hw : w.re < 0) : Complex.exp w ∉ Sig k := fun h => by linarith [(sig_mem hk h).1]

theorem im_shift' (w : ℂ) : (w + 2 * Real.pi * Complex.I).im = w.im + 2 * Real.pi ∧ (w + 2 * Real.pi * Complex.I).re = w.re := by simp

section sec

variable {Y : Type} [TopologicalSpace Y] {p : Y → Bs (Sig k)} {j : ℂ → Y}

/-- `Δ_i → 𝒴_Σ`: the lift of `(R, φ) ↦ R e^(iφ)` that extends the inclusion of the part `R > 1` -/
def IsDel (p : Y → Bs (Sig k)) (j : ℂ → Y) (i : ℤ) (L : ℂ → Y) : Prop := Lft p (Sct k i) Complex.exp L ∧ ∀ w ∈ Sct k i, 0 < w.re → L w = j w

/-- `Δ_(i-1)` continues into `ν Δ_i` over the ray `φ = 2π i/k`, `R < 1` -/
def IsNu (p : Y → Bs (Sig k)) (L : ℤ → ℂ → Y) (i : ℤ) (ν : deck p) : Prop := ∃ g, Lft p (Inn k i) Complex.exp g ∧ (∀ w ∈ Inn k i, w.im < sa k i → g w = L (i - 1) w) ∧ ∀ w ∈ Inn k i, sa k i < w.im → g w = ν • L i w

theorem inn_low {i : ℤ} {w : ℂ} (hw : w ∈ Inn k i) (h : w.im < sa k i) : w ∈ Sct k (i - 1) := ⟨hw.2.1, by rwa [sub_add_cancel]⟩

theorem inn_up {i : ℤ} {w : ℂ} (hw : w ∈ Inn k i) (h : sa k i < w.im) : w ∈ Sct k i := ⟨h, hw.2.2⟩

theorem sa_mid (hk : 1 ≤ k) (i : ℤ) : sa k i < sa k i + Real.pi / k ∧ sa k i + Real.pi / k < sa k (i + 1) := by
  have h1 := wpos hk
  have h2 : 2 * Real.pi / k = Real.pi / k + Real.pi / k := by ring
  rw [sa_add, sa_one]; constructor <;> linarith

theorem jl (hk : 1 ≤ k) (hj : IsEnd p j) : Lft p {w : ℂ | 0 < w.re} Complex.exp j := hj.mono fun _ hw => (out_iff hk).mpr hw

theorem del_exists (hk : 1 ≤ k) (H : IsUCov (Sig k) p) (hj : IsEnd p j) (i : ℤ) : ∃ L, IsDel p j i L := by
  obtain ⟨m1, m2⟩ := sa_mid hk i
  set w1 : ℂ := ⟨1, sa k i + Real.pi / k⟩ with hw1
  have hw : w1 ∈ Sct k i := ⟨m1, m2⟩
  have hw0 : (0 : ℝ) < w1.re := by rw [hw1]; exact one_pos
  obtain ⟨L, h1, h2⟩ := Lft.exists H (sct_convex i) (sct_open i) Complex.continuous_exp.continuousOn (fun w hw => sct_nmem hk hw) hw (y0 := j w1) ((jl hk hj).2 w1 hw0)
  refine ⟨L, h1, fun w hw' hw'' => ?_⟩
  exact Lft.eq H (h1.mono Set.inter_subset_left) ((jl hk hj).mono Set.inter_subset_right) ((sct_convex i).inter (convex_halfSpace_re_gt 0)).isPreconnected ⟨hw, hw0⟩ h2 w ⟨hw', hw''⟩

theorem nu_exists (hk : 1 ≤ k) (H : IsUCov (Sig k) p) {L : ℤ → ℂ → Y} (hL : ∀ i, IsDel p j i (L i)) (i : ℤ) : ∃! ν : deck p, IsNu p L i ν := by
  obtain ⟨m1, m2⟩ := sa_mid hk (i - 1)
  obtain ⟨m3, m4⟩ := sa_mid hk i
  rw [sub_add_cancel] at m2
  have hlt : sa k i < sa k (i + 1) := m3.trans m4
  set w1 : ℂ := ⟨-1, sa k (i - 1) + Real.pi / k⟩ with hw1
  set w2 : ℂ := ⟨-1, sa k i + Real.pi / k⟩ with hw2
  have h1 : w1 ∈ Inn k i := ⟨by rw [hw1]; exact neg_one_lt_zero, m1, m2.trans hlt⟩
  have h2 : w2 ∈ Inn k i := ⟨by rw [hw2]; exact neg_one_lt_zero, (m1.trans m2).trans m3, m4⟩
  obtain ⟨g, g1, g2⟩ := Lft.exists H (inn_convex i) (inn_open i) Complex.continuous_exp.continuousOn (fun w hw => neg_nmem hk hw.1) h1 (y0 := L (i - 1) w1) ((hL _).1.2 w1 (inn_low h1 m2))
  have low : ∀ g', Lft p (Inn k i) Complex.exp g' → g' w1 = L (i - 1) w1 → ∀ w ∈ Inn k i, w.im < sa k i → g' w = L (i - 1) w := fun g' hg' h w hw hw' =>
    Lft.eq H (hg'.mono (Ω' := Inn k i ∩ {w | w.im < sa k i}) Set.inter_subset_left) ((hL (i - 1)).1.mono fun w hw => inn_low hw.1 hw.2) ((inn_convex i).inter (convex_halfSpace_im_lt _)).isPreconnected ⟨h1, m2⟩ h w ⟨hw, hw'⟩
  obtain ⟨ν, hν⟩ := Lft.deck H ((hL i).1.mono (Ω' := Inn k i ∩ {w | sa k i < w.im}) fun w hw => inn_up hw.1 hw.2) (g1.mono Set.inter_subset_left) ((inn_convex i).inter (convex_halfSpace_im_gt _)).isPreconnected ⟨w2, h2, m3⟩
  refine ⟨ν, ⟨g, g1, low g g1 g2, fun w hw hw' => hν w ⟨hw, hw'⟩⟩, fun ν' ⟨g', a1, a2, a3⟩ => ?_⟩
  have h3 := Lft.eq H a1 g1 (inn_convex i).isPreconnected h1 ((a2 w1 h1 m2).trans g2.symm) w2 h2
  rw [a3 w2 h2 m3, hν w2 ⟨h2, m3⟩] at h3
  exact H.free h3

theorem sct_shift (hk : 1 ≤ k) {i : ℤ} {w : ℂ} : w + 2 * Real.pi * Complex.I ∈ Sct k (i + k) ↔ w ∈ Sct k i := by
  change (_ < (_ : ℂ).im ∧ (_ : ℂ).im < _) ↔ _
  rw [(im_shift' w).1, add_right_comm i, sa_add, sa_add (i + 1), sa_k hk, add_lt_add_iff_right, add_lt_add_iff_right]; rfl

theorem inn_shift (hk : 1 ≤ k) {i : ℤ} {w : ℂ} : w + 2 * Real.pi * Complex.I ∈ Inn k (i + k) ↔ w ∈ Inn k i := by
  change ((_ : ℂ).re < _ ∧ _ < (_ : ℂ).im ∧ (_ : ℂ).im < _) ↔ _
  rw [(im_shift' w).1, (im_shift' w).2, add_right_comm i, add_sub_right_comm i, sa_add, sa_add (i + 1), sa_k hk, add_lt_add_iff_right, add_lt_add_iff_right]; rfl

theorem exp_shift (w : ℂ) : Complex.exp (w + 2 * Real.pi * Complex.I) = Complex.exp w := by rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- `δ_∞ Δ_i = Δ_(i+k)` -/
theorem del_shift (hk : 1 ≤ k) (H : IsUCov (Sig k) p) {δi : deck p} (hδi : IsDinf p j δi) {L : ℤ → ℂ → Y} (hL : ∀ i, IsDel p j i (L i)) (i : ℤ) : ∀ w ∈ Sct k i, L (i + k) (w + 2 * Real.pi * Complex.I) = δi • L i w := by
  obtain ⟨m1, m2⟩ := sa_mid hk i
  have h1 : Lft p (Sct k i) Complex.exp fun w => L (i + k) (w + 2 * Real.pi * Complex.I) :=
    ⟨(hL (i + k)).1.1.comp (by fun_prop) fun w hw => (sct_shift hk).mpr hw, fun w hw => ((hL (i + k)).1.2 _ ((sct_shift hk).mpr hw)).trans (exp_shift w)⟩
  have hw : (⟨1, sa k i + Real.pi / k⟩ : ℂ) ∈ Sct k i := ⟨m1, m2⟩
  refine Lft.eq H h1 ((hL i).1.smul δi) (sct_convex i).isPreconnected hw ?_
  have h0 : (0 : ℝ) < (⟨1, sa k i + Real.pi / k⟩ : ℂ).re := one_pos
  rw [(hL (i + k)).2 _ ((sct_shift hk).mpr hw) (by rw [(im_shift' _).2]; exact h0), (hL i).2 _ hw h0, hδi _ ((out_iff hk).mpr h0)]

/-- `ν_(i+k) = δ_∞ ν_i δ_∞⁻¹` -/
theorem nu_shift (hk : 1 ≤ k) (H : IsUCov (Sig k) p) {δi : deck p} (hδi : IsDinf p j δi) {L : ℤ → ℂ → Y} (hL : ∀ i, IsDel p j i (L i)) {ν : ℤ → deck p} (hν : ∀ i, IsNu p L i (ν i)) (i : ℤ) : ν (i + k) = δi * ν i * δi⁻¹ := by
  refine (nu_exists hk H hL (i + k)).unique (hν _) ?_
  obtain ⟨g, g1, g2, g3⟩ := hν i
  have hb : ∀ w : ℂ, w - 2 * Real.pi * Complex.I + 2 * Real.pi * Complex.I = w := fun w => sub_add_cancel _ _
  have hi : ∀ w ∈ Inn k (i + k), w - 2 * Real.pi * Complex.I ∈ Inn k i := fun w hw => (inn_shift hk).mp (by rw [hb]; exact hw)
  have him : ∀ w : ℂ, (w - 2 * Real.pi * Complex.I).im = w.im - 2 * Real.pi := fun w => by simp
  refine ⟨fun w => δi • g (w - 2 * Real.pi * Complex.I), ⟨(smul_cont δi).comp_continuousOn (g1.1.comp (by fun_prop) hi), fun w hw => ?_⟩, fun w hw hw' => ?_, fun w hw hw' => ?_⟩
  · refine (congrArg Subtype.val (deck.proj_smul δi _)).trans ((g1.2 _ (hi w hw)).trans ?_)
    rw [← exp_shift, hb]
  · rw [sa_add, sa_k hk] at hw'
    have h1 : (w - 2 * Real.pi * Complex.I).im < sa k i := by rw [him]; linarith
    have h2 := del_shift hk H hδi hL (i - 1) _ (inn_low (hi w hw) h1)
    rw [hb] at h2
    beta_reduce
    rw [g2 _ (hi w hw) h1, ← h2]
    congr 1; ring
  · rw [sa_add, sa_k hk] at hw'
    have h1 : sa k i < (w - 2 * Real.pi * Complex.I).im := by rw [him]; linarith
    have h2 := del_shift hk H hδi hL i _ (inn_up (hi w hw) h1)
    rw [hb] at h2
    beta_reduce
    rw [g3 _ (hi w hw) h1, h2, ← mul_smul, ← mul_smul, inv_mul_cancel_right]

/-- ν_m Δ_m` over the sector `m` -/
theorem disc_zero (hk : 1 ≤ k) (H : IsUCov (Sig k) p) {L : ℤ → ℂ → Y} (hL : ∀ i, IsDel p j i (L i)) {ν : ℤ → deck p} (hν : ∀ i, IsNu p L i (ν i)) :
    ∃ g, Lft p {w : ℂ | w.re < 0} Complex.exp g ∧ ∀ m : ℕ, ∀ w ∈ Sct k m, w.re < 0 → g w = (List.ofFn fun i : Fin m => ν (i + 1)).prod • L m w := by
  obtain ⟨m1, m2⟩ := sa_mid hk 0
  set w1 : ℂ := ⟨-1, sa k 0 + Real.pi / k⟩ with hw1
  have h0 : w1 ∈ Sct k 0 := ⟨m1, m2⟩
  have h1 : w1 ∈ {w : ℂ | w.re < 0} := by change (-1 : ℝ) < 0; norm_num
  obtain ⟨g, g1, g2⟩ := Lft.exists H (convex_halfSpace_re_lt 0) (isOpen_lt Complex.continuous_re continuous_const) Complex.continuous_exp.continuousOn (fun w hw => neg_nmem hk hw) h1 (y0 := L 0 w1) ((hL 0).1.2 w1 h0)
  refine ⟨g, g1, fun m => ?_⟩
  induction m with
  | zero =>
    intro w hw hw'
    rw [List.ofFn_zero, List.prod_nil, one_smul]
    exact Lft.eq H (g1.mono (Ω' := Sct k 0 ∩ {w | w.re < 0}) Set.inter_subset_right) ((hL 0).1.mono Set.inter_subset_left) ((sct_convex 0).inter (convex_halfSpace_re_lt 0)).isPreconnected ⟨h0, h1⟩ g2 w ⟨hw, hw'⟩
  | succ m ih =>
    intro w hw hw'
    obtain ⟨g', a1, a2, a3⟩ := hν (m + 1)
    obtain ⟨n1, n2⟩ := sa_mid hk m
    have hlt : sa k ((m : ℤ) + 1) < sa k ((m : ℤ) + 1 + 1) := (sa_lt hk).mpr (lt_add_one _)
    have e1 : ((m : ℤ) + 1 - 1) = m := add_sub_cancel_right _ _
    have b1 : (⟨-1, sa k m + Real.pi / k⟩ : ℂ) ∈ Inn k (m + 1) := ⟨by change (-1 : ℝ) < 0; norm_num, by rw [e1]; exact n1, n2.trans hlt⟩
    have b2 : w ∈ Inn k (m + 1) := ⟨hw', ((sa_lt hk).mpr (by omega)).trans hw.1, hw.2⟩
    have h3 := Lft.eq H (g1.mono (Ω' := Inn k (m + 1)) fun w hw => hw.1) (a1.smul (List.ofFn fun i : Fin m => ν (i + 1)).prod) (inn_convex _).isPreconnected b1 (by
      rw [ih _ ⟨n1, n2⟩ b1.1, a2 _ b1 n2, e1]) w b2
    rw [h3, a3 w b2 hw.1, ← mul_smul, List.ofFn_succ', List.prod_concat]
    simp

/-- **Lemma 6.5 (2), first part**: a positive circle around `0` with `R < 1` that starts at `y ∈ Δ_0` lifts to a path from `y` to `ν_1 ... ν_k δ_∞ y` -/
theorem circ_zero (hk : 1 ≤ k) (H : IsUCov (Sig k) p) {δi : deck p} (hδi : IsDinf p j δi) {L : ℤ → ℂ → Y} (hL : ∀ i, IsDel p j i (L i)) {ν : ℤ → deck p} (hν : ∀ i, IsNu p L i (ν i)) {w0 : ℂ} (h0 : w0 ∈ Sct k 0) (h1 : w0.re < 0) :
    ∃ l : ℝ → Y, Continuous l ∧ (∀ φ : ℝ, (p (l φ) : ℂ) = Complex.exp w0 * Complex.exp (φ * Complex.I)) ∧ l 0 = L 0 w0 ∧ l (2 * Real.pi) = ((List.ofFn fun i : Fin k => ν (i + 1)).prod * δi) • L 0 w0 := by
  obtain ⟨g, g1, g2⟩ := disc_zero hk H hL hν
  have hre : ∀ φ : ℝ, (w0 + φ * Complex.I).re < 0 := fun φ => by simpa using h1
  refine ⟨fun φ => g (w0 + φ * Complex.I), g1.1.comp_continuous (by fun_prop) hre, fun φ => by rw [g1.2 _ (hre φ), Complex.exp_add], ?_, ?_⟩
  · beta_reduce
    rw [Complex.ofReal_zero, zero_mul, add_zero, g2 0 w0 h0 h1]; simp
  · beta_reduce
    have e1 : w0 + ((2 * Real.pi : ℝ) : ℂ) * Complex.I = w0 + 2 * Real.pi * Complex.I := by push_cast; rfl
    have h2 : w0 + 2 * Real.pi * Complex.I ∈ Sct k (0 + k) := (sct_shift hk).mpr h0
    have h3 := del_shift hk H hδi hL 0 w0 h0
    rw [e1, mul_smul, ← h3, g2 k _ (by rwa [zero_add] at h2) (by rw [(im_shift' _).2]; exact h1), zero_add]

end sec

end Printed

end ComplexParking
