/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Bundle.Cover

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof. The file is used in Sections 6 and 7 of "The Strong Parking Conjecture for reflection groups": the loop at infinity is a product of conjugates of the loops around the points of Z.

Objects. Z is a finite set of complex numbers and p: Y -> C - Z is a universal covering (Y simply connected, p a covering map). The deck group acts freely on Y and transitively on each fibre. A lift of a function q on a set Omega is a continuous g on Omega with p(g(t)) = q(t) for t in Omega; two lifts on a connected set that agree at one point are equal (Lft.eq), and on a convex open set that avoids Z lifts of the identity exist with any prescribed value at one point (Lft.exists). R_Z is the largest absolute value of a point of Z. The end at infinity is a lift j of w -> e^w on the half plane e^(Re w) > R_Z (IsEnd). An element d of the deck group belongs to the loop at infinity if d j(w) = j(w + 2 pi i) there (IsDinf). It belongs to a loop at z (IsLoop) if for some r > 0, smaller than the distance from z to the other points of Z, the circle z + r e^(i phi) has a continuous lift l with l(2 pi) = d l(0). Let u be a complex number with |u| = 1. The numbers Re(tu) and Im(tu) are used as coordinates of t, and "strip" means a set a < Re(tu) < b. Let K be larger than all |z|, z in Z, and let gm and gp be lifts of the identity on the half planes Im(tu) < -K and Im(tu) > K. A strip lift (Str) with the element G is a lift g of the identity on the strip a < Re(tu) < b, which contains no point of Z, with g = gm in the lower half plane and g = G gp in the upper one.

quad. The circle z + r u e^(i th) is cut into four arcs of length pi/2 around th = 0, pi/2, pi, 3 pi/2, which lie in the sets R, T, L, B. On the first arc the lift l and the lift gR differ by a deck element: l = a gR. At pi/4 we have gR = GR gT, so on the second arc l = a GR gT. At 3 pi/4 we have gL = Gl gT, so gT = Gl^(-1) gL and on the third arc l = a GR Gl^(-1) gL. At 5 pi/4 the lifts gL and gB agree, and at 7 pi/4 the lifts gB and gR agree; so after a full turn l = a GR Gl^(-1) gR = a GR Gl^(-1) a^(-1) times the first value. As the action is free, d = a GR Gl^(-1) a^(-1).
pt: multiply out, with u u^(-1) = 1. agree: the box is convex, so it is connected, and Lft.eq applies.
jump. Let z be the only point of Z with a < Re(zu) < c. Take a small circle around z inside the strip (the same element d belongs to a loop on each small circle around z, with any starting direction, lemma loop_all). On its right arc use the lift of the right strip, on its left arc the lift of the left strip, on its upper arc a lift on the part of the full strip (a,c) above z, chosen equal to gp in the upper half plane, and on its lower arc a lift on the part below z, chosen equal to gm in the lower half plane. By agree, the comparisons at the four points between the arcs are those of the upper and lower half planes, so quad gives d = a' Gr Gl^(-1) a'^(-1) for some a'. This is Gr = e d e^(-1) Gl with e = a'^(-1).
gap: the finitely many numbers |Re(zu) - y| that are not 0 have a positive minimum; if there are none, take 1.
chain. Induction on the number N of points of Z between x and x'. If N = 0, the two strips can be joined by a strip without points of Z, and by uniqueness the elements G and G' are equal; the list is empty. If N > 0, let z be the point between x and x' with the largest coordinate; by injectivity of the coordinates it is alone on its line. Choose x'' just left of it, with gap. The induction for x'' gives the list for the other points and the element G'' of a strip at x''. The step over z is jump, so G' = e dz(z) e^(-1) G''. Put (z, e) in front of the list.
dinf_prod. Choose u with |u| = 1 such that the coordinates Re(zu) of the points of Z are different (lemma dir_ex: only finitely many directions are bad). Let K be larger than all |z|. The strips around the coordinates -2K and 2K have elements Gl and Gr, and chain gives Gr = (product of conjugates of the dz(z), each z once) Gl. The circle of radius 2K has its four arcs in the right strip side, the upper half plane, the left strip side and the lower half plane, so quad gives d = a Gr Gl^(-1) a^(-1) for the element d of the loop at infinity. The conjugate of a product of conjugates is again such a product (lemma conj_prod).

=== STATEMENTS
* quad : Let p: Y -> C - Z be a universal covering, z, u complex, r real, l a lift of th -> z + r u e^(i th) on all of R, d a deck element with l(th + 2 pi) = d l(th) for all th. Let gR, gT, gL, gB be lifts of the identity on sets R, T, L, B that contain the arcs [-pi/4, pi/4], [pi/4, 3pi/4], [3pi/4, 5pi/4], [5pi/4, 7pi/4] of this circle, and let gR = GR gT at the point of pi/4, gL = Gl gT at 3pi/4, gL = gB at 5pi/4 and gR = gB at 7pi/4, with deck elements GR, Gl. Then d = a (GR Gl^(-1)) a^(-1) for some deck element a.
  Reader verdict: FAITHFUL
* pt : For |u| = 1 and real x, y: the number t = (x + i y) u^(-1) has Re(t u) = x and Im(t u) = y.
  Reader verdict: FAITHFUL
* agree : Let |u| = 1, p a universal covering of C - Z, g and g' lifts of the identity on sets X and X', and let the open box a < Re(tu) < b, c < Im(tu) < d lie in X and in X'. If g and g' agree at one point of the box, they agree at all its points.
  Reader verdict: FAITHFUL
* jump : Let |u| = 1, |z'| < K for all z' in Z, p a universal covering of C - Z, gm and gp lifts of the identity on Im(tu) < -K and Im(tu) > K, z in Z, d a loop element at z, a < Re(zu) < c, and z the only point of Z with coordinate between a and c. If the strip (a, Re(zu)) has a strip lift with the element Gl and the strip (Re(zu), c) one with the element Gr, then Gr = e d e^(-1) Gl for some deck element e.
  Reader verdict: FAITHFUL
* gap : For a finite set Z of complex numbers, a complex u and a real y there is eta > 0 with |Re(zu) - y| >= eta for all z in Z with Re(zu) not equal to y.
  Reader verdict: FAITHFUL
* chain : Let |u| = 1, |z| < K on Z, p a universal covering, gm, gp as in jump, z -> Re(zu) injective on Z, dz(z) a loop element at z for each z in Z, and let the strip (a,b) have a strip lift with the element G; let a < x < b with x not a coordinate of a point of Z. For each N, each x' > x that is not a coordinate of a point of Z and has exactly N points of Z with x < Re(zu) < x', and each strip (a',b') containing x' with a strip lift with the element G': there is a finite list of pairs (z_i, e_i) of a complex number and a deck element, with different first entries, which are exactly the points of Z with x < Re(zu) < x', such that G' = (product of e_i dz(z_i) e_i^(-1) in the order of the list) G.
  Reader verdict: FAITHFUL
* dinf_prod : Let p: Y -> C - Z be a universal covering, j an end at infinity, d a deck element of the loop at infinity for j, and dz(z) a loop element at z for each z in Z. Then there is a finite list of pairs (z_i, e_i) with different first entries, which are exactly the points of Z, such that d is the product of the e_i dz(z_i) e_i^(-1) in the order of the list.
  Reader verdict: FAITHFUL
-/

/-! # Products of loops

-/

set_option linter.unusedSectionVars false

set_option linter.style.haveILetI false

set_option linter.deprecated false

set_option autoImplicit false

open Topology Filter

namespace ComplexParking

namespace Printed

section quad

variable {Z : Finset ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Bs Z}

/-- the point of angle `θ` on the circle -/
noncomputable def cp (z u : ℂ) (r θ : ℝ) : ℂ := z + r * (u * Complex.exp (θ * Complex.I))

/-- the four-region lemma: a lift of a circle that passes through four regions -/
theorem quad (H : IsUCov Z p) {z u : ℂ} {r : ℝ} {l : ℝ → Y} (hl : Lft p Set.univ (cp z u r) l) {δ : deck p} (hδ : ∀ θ, l (θ + 2 * Real.pi) = δ • l θ)
    {R T L B : Set ℂ} {gR gT gL gB : ℂ → Y} (hR : Lft p R id gR) (hT : Lft p T id gT) (hL : Lft p L id gL) (hB : Lft p B id gB)
    (mR : ∀ θ : ℝ, -(Real.pi / 4) ≤ θ → θ ≤ Real.pi / 4 → cp z u r θ ∈ R) (mT : ∀ θ : ℝ, Real.pi / 4 ≤ θ → θ ≤ 3 * Real.pi / 4 → cp z u r θ ∈ T)
    (mL : ∀ θ : ℝ, 3 * Real.pi / 4 ≤ θ → θ ≤ 5 * Real.pi / 4 → cp z u r θ ∈ L) (mB : ∀ θ : ℝ, 5 * Real.pi / 4 ≤ θ → θ ≤ 7 * Real.pi / 4 → cp z u r θ ∈ B)
    {GR Gl : deck p} (h1 : gR (cp z u r (Real.pi / 4)) = GR • gT (cp z u r (Real.pi / 4))) (h2 : gL (cp z u r (3 * Real.pi / 4)) = Gl • gT (cp z u r (3 * Real.pi / 4)))
    (h3 : gL (cp z u r (5 * Real.pi / 4)) = gB (cp z u r (5 * Real.pi / 4))) (h4 : gR (cp z u r (7 * Real.pi / 4)) = gB (cp z u r (7 * Real.pi / 4))) :
    ∃ a : deck p, δ = a * (GR * Gl⁻¹) * a⁻¹ := by
  have hpi := Real.pi_pos
  have hcc : Continuous (cp z u r) := by unfold cp; fun_prop
  have hper : ∀ θ, cp z u r (θ + 2 * Real.pi) = cp z u r θ := fun θ => by
    unfold cp; push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have comp : ∀ {X : Set ℂ} {g : ℂ → Y} (a b : ℝ), Lft p X id g → (∀ θ, a ≤ θ → θ ≤ b → cp z u r θ ∈ X) → Lft p (Set.Icc a b) (cp z u r) (fun θ => g (cp z u r θ)) := fun a b h h' =>
    ⟨h.1.comp hcc.continuousOn fun θ hθ => h' θ hθ.1 hθ.2, fun θ hθ => h.2 _ (h' θ hθ.1 hθ.2)⟩
  have go : ∀ {X : Set ℂ} {g : ℂ → Y} (a b : ℝ), a ≤ b → Lft p X id g → (∀ θ, a ≤ θ → θ ≤ b → cp z u r θ ∈ X) → ∀ e : deck p, l a = e • g (cp z u r a) → l b = e • g (cp z u r b) :=
    fun a b hab h h' e h0 => Lft.eq H (hl.mono (Set.subset_univ _)) ((comp a b h h').smul e) isPreconnected_Icc (Set.left_mem_Icc.mpr hab) h0 b (Set.right_mem_Icc.mpr hab)
  obtain ⟨a, ha⟩ := H.trans (y := gR (cp z u r (Real.pi / 4))) (y' := l (Real.pi / 4)) (Subtype.ext (by
    rw [hR.2 _ (mR _ (by linarith) le_rfl), hl.2 _ trivial]; rfl))
  have s1 : l (3 * Real.pi / 4) = (a * GR) • gT (cp z u r (3 * Real.pi / 4)) := go _ _ (by linarith) hT mT _ (by rw [← ha, h1, mul_smul])
  have s2 : l (5 * Real.pi / 4) = (a * GR * Gl⁻¹) • gL (cp z u r (5 * Real.pi / 4)) := go _ _ (by linarith) hL mL _ (by rw [s1, h2, ← mul_smul]; congr 1; group)
  have s3 : l (7 * Real.pi / 4) = (a * GR * Gl⁻¹) • gB (cp z u r (7 * Real.pi / 4)) := go _ _ (by linarith) hB mB _ (by rw [s2, h3])
  have mR' : ∀ θ, 7 * Real.pi / 4 ≤ θ → θ ≤ Real.pi / 4 + 2 * Real.pi → cp z u r θ ∈ R := fun θ e1 e2 => by
    have := mR (θ - 2 * Real.pi) (by linarith) (by linarith)
    rwa [← hper, sub_add_cancel] at this
  have s4 := go _ _ (by linarith) hR mR' (a * GR * Gl⁻¹) (by rw [s3, h4])
  rw [hδ, hper, ← ha, ← mul_smul] at s4
  have s5 := H.free s4
  exact ⟨a, by rw [eq_mul_inv_iff_mul_eq, s5]; group⟩

end quad

section prod

variable {Z : Finset ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Bs Z}

theorem loop_all (H : IsUCov Z p) {z : ℂ} {δ : deck p} (hδ : IsLoop p z δ) (u : ℂ) (hu : ‖u‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ r, 0 < r ∧ r < ε ∧ ∃ l : ℝ → Y, Lft p Set.univ (cp z u r) l ∧ ∀ θ, l (θ + 2 * Real.pi) = δ • l θ := by
  obtain ⟨r, hr, hz, l, hl, h1, h2⟩ := hδ
  obtain ⟨g, hg, hg1, -⟩ := loop_disc H hr hz hl h1 h2
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  let m : ℝ := min 0 (Real.log (ε / r) - 1)
  have hm0 : m ≤ 0 := min_le_left _ _
  have hm1 : r * Real.exp m < ε := by
    have : m < Real.log (ε / r) := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have := (Real.lt_log_iff_exp_lt (by positivity)).mp this
    rw [lt_div_iff₀ hr] at this; linarith
  let b : ℂ := m + Complex.log u
  have hb : b.re = m := by simp [b, Complex.log_re, hu]
  refine ⟨r * Real.exp m, by positivity, hm1, fun θ => g (b + θ * Complex.I), ⟨((continuousOn_univ.mp hg.1).comp (by fun_prop)).continuousOn, fun θ _ => ?_⟩, fun θ => ?_⟩
  · rw [hg.2 _ trivial]; beta_reduce
    rw [lam_eq (by rw [Complex.add_re, hb]; simpa using hm0), cp, Complex.exp_add, Complex.exp_add, Complex.exp_log hu0]
    push_cast; ring
  · rw [← hg1]; congr 1; push_cast; ring

/-- the lift over a vertical strip: it is `gm` far below, and `G gp` far above -/
structure Str (p : Y → Bs Z) (u : ℂ) (K : ℝ) (gm gp : ℂ → Y) (a b : ℝ) (g : ℂ → Y) (G : deck p) : Prop where
  lft : Lft p {t : ℂ | a < (t * u).re ∧ (t * u).re < b} id g
  low : ∀ t : ℂ, a < (t * u).re → (t * u).re < b → (t * u).im < -K → g t = gm t
  up : ∀ t : ℂ, a < (t * u).re → (t * u).re < b → K < (t * u).im → g t = G • gp t

variable {u : ℂ} (hu : ‖u‖ = 1) {K : ℝ} (hK : ∀ z ∈ Z, ‖z‖ < K) {gm gp : ℂ → Y}

include hu hK

omit hK in
theorem conv_half (L : ℂ → ℝ) (hL : ∀ x y : ℂ, L (x + y) = L x + L y) (hL' : ∀ (c : ℝ) (x : ℂ), L (c • x) = c * L x) (I : Set ℝ) (hI : Convex ℝ I) : Convex ℝ {t : ℂ | L t ∈ I} := by
  intro x hx y hy a b ha hb hab
  change L _ ∈ I
  rw [hL, hL', hL']; exact hI hx hy ha hb hab

omit hK in
theorem conv_re (I : Set ℝ) (hI : Convex ℝ I) : Convex ℝ {t : ℂ | (t * u).re ∈ I} := conv_half hu (fun t => (t * u).re) (fun x y => by simp [add_mul]) (fun c x => by simp only [Complex.real_smul, mul_assoc, Complex.re_ofReal_mul, Complex.im_ofReal_mul]) I hI

omit hK in
theorem conv_im (I : Set ℝ) (hI : Convex ℝ I) : Convex ℝ {t : ℂ | (t * u).im ∈ I} := conv_half hu (fun t => (t * u).im) (fun x y => by simp [add_mul]) (fun c x => by simp only [Complex.real_smul, mul_assoc, Complex.re_ofReal_mul, Complex.im_ofReal_mul]) I hI

omit hK in
/-- the point with given coordinates -/
theorem pt (x y : ℝ) : ((((x : ℂ) + y * Complex.I) * u⁻¹) * u).re = x ∧ ((((x : ℂ) + y * Complex.I) * u⁻¹) * u).im = y := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  rw [inv_mul_cancel_right₀ hu0]; simp

theorem zim {z : ℂ} (hz : z ∈ Z) : |(z * u).re| < K ∧ |(z * u).im| < K := by
  have h1 : ‖z * u‖ < K := by rw [norm_mul, hu, mul_one]; exact hK z hz
  exact ⟨(Complex.abs_re_le_norm _).trans_lt h1, (Complex.abs_im_le_norm _).trans_lt h1⟩

theorem str_ex (H : IsUCov Z p) (hgm : Lft p {t : ℂ | (t * u).im < -K} id gm) (hgp : Lft p {t : ℂ | K < (t * u).im} id gp) {a b : ℝ} (hab : a < b) (hn : ∀ z ∈ Z, ¬ (a < (z * u).re ∧ (z * u).re < b)) :
    ∃ g G, Str p u K gm gp a b g G := by
  have c1 : Convex ℝ {t : ℂ | a < (t * u).re ∧ (t * u).re < b} := conv_re hu (Set.Ioo a b) (convex_Ioo a b)
  have o1 : IsOpen {t : ℂ | a < (t * u).re ∧ (t * u).re < b} := isOpen_Ioo.preimage (by fun_prop : Continuous fun t : ℂ => (t * u).re)
  have c2 : Convex ℝ {t : ℂ | (t * u).im < -K} := conv_im hu (Set.Iio (-K)) (convex_Iio _)
  have c3 : Convex ℝ {t : ℂ | K < (t * u).im} := conv_im hu (Set.Ioi K) (convex_Ioi _)
  let x0 := (a + b) / 2
  have hx0 : a < x0 ∧ x0 < b := ⟨by simp only [x0]; linarith, by simp only [x0]; linarith⟩
  let t1 : ℂ := ((x0 : ℂ) + ((-K - 1 : ℝ) : ℂ) * Complex.I) * u⁻¹
  let t2 : ℂ := ((x0 : ℂ) + ((K + 1 : ℝ) : ℂ) * Complex.I) * u⁻¹
  have e1 := pt hu x0 (-K - 1)
  have e2 := pt hu x0 (K + 1)
  have m1 : t1 ∈ {t : ℂ | a < (t * u).re ∧ (t * u).re < b} := by change a < (t1 * u).re ∧ (t1 * u).re < b; rw [e1.1]; exact hx0
  have m1' : t1 ∈ {t : ℂ | (t * u).im < -K} := by change (t1 * u).im < -K; rw [e1.2]; linarith
  have m2 : t2 ∈ {t : ℂ | a < (t * u).re ∧ (t * u).re < b} := by change a < (t2 * u).re ∧ (t2 * u).re < b; rw [e2.1]; exact hx0
  have m2' : t2 ∈ {t : ℂ | K < (t * u).im} := by change K < (t2 * u).im; rw [e2.2]; linarith
  obtain ⟨g, hg, hg0⟩ := Lft.exists H c1 o1 continuousOn_id (fun t ht h => hn t h ht) m1 (hgm.2 t1 m1')
  obtain ⟨G, hG⟩ := Lft.deck H (hgp.mono (Set.inter_subset_right (s := {t : ℂ | a < (t * u).re ∧ (t * u).re < b}))) (hg.mono Set.inter_subset_left) (c1.inter c3).isPreconnected ⟨t2, m2, m2'⟩
  refine ⟨g, G, hg, fun t h1 h2 h3 => ?_, fun t h1 h2 h3 => hG t ⟨⟨h1, h2⟩, h3⟩⟩
  exact Lft.eq H (hg.mono Set.inter_subset_left) (hgm.mono Set.inter_subset_right) (c1.inter c2).isPreconnected ⟨m1, m1'⟩ hg0 t ⟨⟨h1, h2⟩, h3⟩

theorem str_uniq (H : IsUCov Z p) {a b a' b' : ℝ} {g g' : ℂ → Y} {G G' : deck p} (h : Str p u K gm gp a b g G) (h' : Str p u K gm gp a' b' g' G') {x : ℝ} (h1 : a < x) (h2 : x < b) (h1' : a' < x) (h2' : x < b') : G = G' := by
  have c1 : Convex ℝ {t : ℂ | (t * u).re ∈ ({x} : Set ℝ)} := conv_re hu {x} (convex_singleton x)
  have m : ∀ y : ℝ, ((x : ℂ) + y * Complex.I) * u⁻¹ ∈ {t : ℂ | (t * u).re ∈ ({x} : Set ℝ)} := fun y => (pt hu x y).1
  have e1 := pt hu x (-K - 1)
  have e2 := pt hu x (K + 1)
  have s1 : {t : ℂ | (t * u).re ∈ ({x} : Set ℝ)} ⊆ {t : ℂ | a < (t * u).re ∧ (t * u).re < b} := fun t (ht : (t * u).re = x) => by change a < (t * u).re ∧ _; rw [ht]; exact ⟨h1, h2⟩
  have s2 : {t : ℂ | (t * u).re ∈ ({x} : Set ℝ)} ⊆ {t : ℂ | a' < (t * u).re ∧ (t * u).re < b'} := fun t (ht : (t * u).re = x) => by change a' < (t * u).re ∧ _; rw [ht]; exact ⟨h1', h2'⟩
  have h3 := Lft.eq H (h.lft.mono s1) (h'.lft.mono s2) c1.isPreconnected (m (-K - 1)) (by
    rw [h.low _ (by rw [e1.1]; exact h1) (by rw [e1.1]; exact h2) (by rw [e1.2]; linarith), h'.low _ (by rw [e1.1]; exact h1') (by rw [e1.1]; exact h2') (by rw [e1.2]; linarith)]) _ (m (K + 1))
  rw [h.up _ (by rw [e2.1]; exact h1) (by rw [e2.1]; exact h2) (by rw [e2.2]; linarith), h'.up _ (by rw [e2.1]; exact h1') (by rw [e2.1]; exact h2') (by rw [e2.2]; linarith)] at h3
  exact H.free h3

omit hu hK in
/-- coordinates of the points of the circle -/
theorem cp_co (hu : ‖u‖ = 1) (z : ℂ) (r θ : ℝ) : (cp z u⁻¹ r θ * u).re = (z * u).re + r * Real.cos θ ∧ (cp z u⁻¹ r θ * u).im = (z * u).im + r * Real.sin θ := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have : cp z u⁻¹ r θ * u = z * u + r * Complex.exp (θ * Complex.I) := by unfold cp; field_simp
  rw [this]
  simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

omit hK in
theorem agree (H : IsUCov Z p) {a b c d : ℝ} {X X' : Set ℂ} {g g' : ℂ → Y} (h : Lft p X id g) (h' : Lft p X' id g')
    (s : ∀ t : ℂ, a < (t * u).re → (t * u).re < b → c < (t * u).im → (t * u).im < d → t ∈ X ∧ t ∈ X') {t0 : ℂ}
    (m : a < (t0 * u).re ∧ (t0 * u).re < b ∧ c < (t0 * u).im ∧ (t0 * u).im < d) (h0 : g t0 = g' t0) {t : ℂ}
    (m1 : a < (t * u).re ∧ (t * u).re < b ∧ c < (t * u).im ∧ (t * u).im < d) : g t = g' t := by
  have c1 : Convex ℝ ({t : ℂ | (t * u).re ∈ Set.Ioo a b} ∩ {t : ℂ | (t * u).im ∈ Set.Ioo c d}) := (conv_re hu _ (convex_Ioo a b)).inter (conv_im hu _ (convex_Ioo c d))
  have s1 : ({t : ℂ | (t * u).re ∈ Set.Ioo a b} ∩ {t : ℂ | (t * u).im ∈ Set.Ioo c d}) ⊆ X := fun t ht => (s t ht.1.1 ht.1.2 ht.2.1 ht.2.2).1
  have s2 : ({t : ℂ | (t * u).re ∈ Set.Ioo a b} ∩ {t : ℂ | (t * u).im ∈ Set.Ioo c d}) ⊆ X' := fun t ht => (s t ht.1.1 ht.1.2 ht.2.1 ht.2.2).2
  exact Lft.eq H (h.mono s1) (h'.mono s2) c1.isPreconnected ⟨⟨m.1, m.2.1⟩, m.2.2.1, m.2.2.2⟩ h0 t ⟨⟨m1.1, m1.2.1⟩, m1.2.2.1, m1.2.2.2⟩

/-- crossing the line through one point of `Z` multiplies the comparison element by a conjugate of `δ_z` -/
theorem jump (H : IsUCov Z p) (hgm : Lft p {t : ℂ | (t * u).im < -K} id gm) (hgp : Lft p {t : ℂ | K < (t * u).im} id gp) {z : ℂ} (hz : z ∈ Z) {δ : deck p} (hδ : IsLoop p z δ)
    {a c : ℝ} (hac : a < (z * u).re ∧ (z * u).re < c) (hn : ∀ z' ∈ Z, a < (z' * u).re → (z' * u).re < c → z' = z) {gl gr : ℂ → Y} {Gl Gr : deck p}
    (hL : Str p u K gm gp a (z * u).re gl Gl) (hR : Str p u K gm gp (z * u).re c gr Gr) : ∃ e : deck p, Gr = e * δ * e⁻¹ * Gl := by
  have hpi := Real.pi_pos
  obtain ⟨-, hzK⟩ := zim hu hK hz
  rw [abs_lt] at hzK
  set X := (z * u).re with hX
  set V := (z * u).im with hV
  have hu' : ‖u⁻¹‖ = 1 := by rw [norm_inv, hu, inv_one]
  obtain ⟨r, hr, hr1, l, hl, hl1⟩ := loop_all H hδ u⁻¹ hu' (ε := min (X - a) (c - X)) (lt_min (by linarith [hac.1]) (by linarith [hac.2]))
  have hr2 := hr1.trans_le (min_le_left _ _)
  have hr3 := hr1.trans_le (min_le_right _ _)
  have cT : Convex ℝ ({t : ℂ | (t * u).re ∈ Set.Ioo a c} ∩ {t : ℂ | (t * u).im ∈ Set.Ioi V}) := (conv_re hu _ (convex_Ioo a c)).inter (conv_im hu _ (convex_Ioi V))
  have cB : Convex ℝ ({t : ℂ | (t * u).re ∈ Set.Ioo a c} ∩ {t : ℂ | (t * u).im ∈ Set.Iio V}) := (conv_re hu _ (convex_Ioo a c)).inter (conv_im hu _ (convex_Iio V))
  have oT : IsOpen ({t : ℂ | (t * u).re ∈ Set.Ioo a c} ∩ {t : ℂ | (t * u).im ∈ Set.Ioi V}) := (isOpen_Ioo.preimage (by fun_prop : Continuous fun t : ℂ => (t * u).re)).inter (isOpen_Ioi.preimage (by fun_prop : Continuous fun t : ℂ => (t * u).im))
  have oB : IsOpen ({t : ℂ | (t * u).re ∈ Set.Ioo a c} ∩ {t : ℂ | (t * u).im ∈ Set.Iio V}) := (isOpen_Ioo.preimage (by fun_prop : Continuous fun t : ℂ => (t * u).re)).inter (isOpen_Iio.preimage (by fun_prop : Continuous fun t : ℂ => (t * u).im))
  -- base points
  let q : ℝ → ℝ → ℂ := fun x y => ((x : ℂ) + y * Complex.I) * u⁻¹
  have q1 : ∀ x y, (q x y * u).re = x := fun x y => (pt hu x y).1
  have q2 : ∀ x y, (q x y * u).im = y := fun x y => (pt hu x y).2
  have nZ : ∀ t : ℂ, a < (t * u).re → (t * u).re < c → (t * u).im ≠ V → t ∉ Z := fun t h1 h2 h3 h4 => h3 (by rw [hn t h4 h1 h2])
  let x1 := (X + c) / 2
  let x2 := (a + X) / 2
  have hx1 : X < x1 ∧ x1 < c := ⟨by simp only [x1]; linarith [hac.2], by simp only [x1]; linarith [hac.2]⟩
  have hx2 : a < x2 ∧ x2 < X := ⟨by simp only [x2]; linarith [hac.1], by simp only [x2]; linarith [hac.1]⟩
  obtain ⟨gT, hT, hT0⟩ := Lft.exists H cT oT continuousOn_id (fun t ht => nZ t ht.1.1 ht.1.2 (ne_of_gt ht.2)) (u0 := q x1 (K + 1)) ⟨by change _ ∈ Set.Ioo a c; rw [q1]; exact ⟨by linarith, hx1.2⟩, by change _ ∈ Set.Ioi V; rw [q2]; change V < _; linarith⟩ (y0 := gp (q x1 (K + 1))) (hgp.2 _ (by change K < _; rw [q2]; linarith))
  obtain ⟨gB, hB, hB0⟩ := Lft.exists H cB oB continuousOn_id (fun t ht => nZ t ht.1.1 ht.1.2 (ne_of_lt ht.2)) (u0 := q x1 (-K - 1)) ⟨by change _ ∈ Set.Ioo a c; rw [q1]; exact ⟨by linarith, hx1.2⟩, by change _ ∈ Set.Iio V; rw [q2]; change _ < V; linarith⟩ (y0 := gm (q x1 (-K - 1))) (hgm.2 _ (by change _ < -K; rw [q2]; linarith))
  have aT : gT (q x2 (K + 1)) = gp (q x2 (K + 1)) := agree hu H (a := a) (b := c) (c := K) (d := K + 2) hT hgp (fun t h1 h2 h3 h4 => ⟨⟨⟨h1, h2⟩, by change V < _; linarith⟩, h3⟩) (t0 := q x1 (K + 1)) (by rw [q1, q2]; exact ⟨by linarith, hx1.2, by linarith, by linarith⟩) hT0 (by rw [q1, q2]; exact ⟨hx2.1, by linarith, by linarith, by linarith⟩)
  have aB : gB (q x2 (-K - 1)) = gm (q x2 (-K - 1)) := agree hu H (a := a) (b := c) (c := -K - 2) (d := -K) hB hgm (fun t h1 h2 h3 h4 => ⟨⟨⟨h1, h2⟩, by change _ < V; linarith⟩, h4⟩) (t0 := q x1 (-K - 1)) (by rw [q1, q2]; exact ⟨by linarith, hx1.2, by linarith, by linarith⟩) hB0 (by rw [q1, q2]; exact ⟨hx2.1, by linarith, by linarith, by linarith⟩)
  have cs : ∀ θ, (cp z u⁻¹ r θ * u).re = X + r * Real.cos θ := fun θ => (cp_co hu z r θ).1
  have sn : ∀ θ, (cp z u⁻¹ r θ * u).im = V + r * Real.sin θ := fun θ => (cp_co hu z r θ).2
  have bd : ∀ θ, a < X + r * Real.cos θ ∧ X + r * Real.cos θ < c ∧ V - r ≤ V + r * Real.sin θ ∧ V + r * Real.sin θ ≤ V + r := fun θ => by
    have := Real.neg_one_le_cos θ; have := Real.cos_le_one θ; have := Real.neg_one_le_sin θ; have := Real.sin_le_one θ
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have p1 : ∀ θ, -(Real.pi / 2) < θ → θ < Real.pi / 2 → X < X + r * Real.cos θ := fun θ h1 h2 => by have := Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩; nlinarith
  have p2 : ∀ θ, 0 < θ → θ < Real.pi → V < V + r * Real.sin θ := fun θ h1 h2 => by have := Real.sin_pos_of_pos_of_lt_pi h1 h2; nlinarith
  have p3 : ∀ θ, Real.pi / 2 < θ → θ < 3 * Real.pi / 2 → X + r * Real.cos θ < X := fun θ h1 h2 => by
    have := Real.cos_neg_of_pi_div_two_lt_of_lt h1 (by linarith); nlinarith
  have p4 : ∀ θ, Real.pi < θ → θ < 2 * Real.pi → V + r * Real.sin θ < V := fun θ h1 h2 => by
    have h5 := Real.sin_neg_of_neg_of_neg_pi_lt (x := θ - 2 * Real.pi) (by linarith) (by linarith)
    rw [Real.sin_sub_two_pi] at h5; nlinarith
  have p5 : ∀ θ, 3 * Real.pi / 2 < θ → θ < 5 * Real.pi / 2 → X < X + r * Real.cos θ := fun θ h1 h2 => by
    have h5 := p1 (θ - 2 * Real.pi) (by linarith) (by linarith)
    rwa [Real.cos_sub_two_pi] at h5
  obtain ⟨e, he⟩ := quad H hl hl1 (R := {t : ℂ | X < (t * u).re ∧ (t * u).re < c}) (L := {t : ℂ | a < (t * u).re ∧ (t * u).re < X}) hR.lft hT hL.lft hB
    (fun θ h1 h2 => by change X < _ ∧ _ < c; rw [cs]; exact ⟨p1 θ (by linarith) (by linarith), (bd θ).2.1⟩)
    (fun θ h1 h2 => ⟨by change _ ∈ Set.Ioo a c; rw [cs]; exact ⟨(bd θ).1, (bd θ).2.1⟩, by change V < _; rw [sn]; exact p2 θ (by linarith) (by linarith)⟩)
    (fun θ h1 h2 => by change a < _ ∧ _ < X; rw [cs]; exact ⟨(bd θ).1, p3 θ (by linarith) (by linarith)⟩)
    (fun θ h1 h2 => ⟨by change _ ∈ Set.Ioo a c; rw [cs]; exact ⟨(bd θ).1, (bd θ).2.1⟩, by change _ < V; rw [sn]; exact p4 θ (by linarith) (by linarith)⟩)
    (GR := Gr) (Gl := Gl)
    (agree hu H (a := X) (b := c) (c := V) (d := V + r + K + 2 - V) hR.lft (hT.smul Gr) (fun t h1 h2 h3 h4 => ⟨⟨h1, h2⟩, ⟨⟨by linarith, h2⟩, h3⟩⟩) (t0 := q x1 (K + 1))
      (by rw [q1, q2]; exact ⟨hx1.1, hx1.2, by linarith, by linarith⟩) (by beta_reduce; rw [hT0]; exact hR.up _ (by rw [q1]; exact hx1.1) (by rw [q1]; exact hx1.2) (by rw [q2]; linarith))
      (by rw [cs, sn]; exact ⟨p1 _ (by linarith) (by linarith), (bd _).2.1, p2 _ (by linarith) (by linarith), by linarith [(bd (Real.pi / 4)).2.2.2]⟩))
    (agree hu H (a := a) (b := X) (c := V) (d := V + r + K + 2 - V) hL.lft (hT.smul Gl) (fun t h1 h2 h3 h4 => ⟨⟨h1, h2⟩, ⟨⟨h1, by linarith⟩, h3⟩⟩) (t0 := q x2 (K + 1))
      (by rw [q1, q2]; exact ⟨hx2.1, hx2.2, by linarith, by linarith⟩) (by beta_reduce; rw [aT]; exact hL.up _ (by rw [q1]; exact hx2.1) (by rw [q1]; exact hx2.2) (by rw [q2]; linarith))
      (by rw [cs, sn]; exact ⟨(bd _).1, p3 _ (by linarith) (by linarith), p2 _ (by linarith) (by linarith), by linarith [(bd (3 * Real.pi / 4)).2.2.2]⟩))
    (agree hu H (a := a) (b := X) (c := V - r - K - 2 - V) (d := V) hL.lft hB (fun t h1 h2 h3 h4 => ⟨⟨h1, h2⟩, ⟨⟨h1, by linarith⟩, h4⟩⟩) (t0 := q x2 (-K - 1))
      (by rw [q1, q2]; exact ⟨hx2.1, hx2.2, by linarith, by linarith⟩) (by rw [aB]; exact hL.low _ (by rw [q1]; exact hx2.1) (by rw [q1]; exact hx2.2) (by rw [q2]; linarith))
      (by rw [cs, sn]; exact ⟨(bd _).1, p3 _ (by linarith) (by linarith), by linarith [(bd (5 * Real.pi / 4)).2.2.1], p4 _ (by linarith) (by linarith)⟩))
    (agree hu H (a := X) (b := c) (c := V - r - K - 2 - V) (d := V) hR.lft hB (fun t h1 h2 h3 h4 => ⟨⟨h1, h2⟩, ⟨⟨by linarith, h2⟩, h4⟩⟩) (t0 := q x1 (-K - 1))
      (by rw [q1, q2]; exact ⟨hx1.1, hx1.2, by linarith, by linarith⟩) (by rw [hB0]; exact hR.low _ (by rw [q1]; exact hx1.1) (by rw [q1]; exact hx1.2) (by rw [q2]; linarith))
      (by rw [cs, sn]; exact ⟨p5 _ (by linarith) (by linarith), (bd _).2.1, by linarith [(bd (7 * Real.pi / 4)).2.2.1], p4 _ (by linarith) (by linarith)⟩))
  exact ⟨e⁻¹, by rw [he]; group⟩

omit hu hK in
theorem gap (Z : Finset ℂ) (u : ℂ) (y : ℝ) : ∃ η : ℝ, 0 < η ∧ ∀ z ∈ Z, (z * u).re ≠ y → η ≤ |(z * u).re - y| := by
  classical
  rcases (Z.filter fun z => (z * u).re ≠ y).eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, fun z hz hne => by have : z ∈ Z.filter fun z => (z * u).re ≠ y := Finset.mem_filter.mpr ⟨hz, hne⟩; rw [h] at this; simp at this⟩
  · obtain ⟨z0, h0, h1⟩ := Finset.exists_min_image _ (fun z => |(z * u).re - y|) h
    exact ⟨_, abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp h0).2), fun z hz hne => h1 z (Finset.mem_filter.mpr ⟨hz, hne⟩)⟩

/-- the comparison elements of two strips differ by a product of conjugates of the `δ_z`, one for each `z` between them -/
theorem chain (H : IsUCov Z p) (hgm : Lft p {t : ℂ | (t * u).im < -K} id gm) (hgp : Lft p {t : ℂ | K < (t * u).im} id gp) (hinj : ∀ z ∈ Z, ∀ z' ∈ Z, (z * u).re = (z' * u).re → z = z')
    {dz : ℂ → deck p} (hdz : ∀ z ∈ Z, IsLoop p z (dz z)) {x : ℝ} {a b : ℝ} {g : ℂ → Y} {G : deck p} (h : Str p u K gm gp a b g G) (hx : a < x ∧ x < b) (hxZ : ∀ z ∈ Z, (z * u).re ≠ x) :
    ∀ (N : ℕ) (x' : ℝ), x < x' → (∀ z ∈ Z, (z * u).re ≠ x') → (Z.filter fun z => x < (z * u).re ∧ (z * u).re < x').card = N →
      ∀ {a' b' : ℝ} {g' : ℂ → Y} {G' : deck p}, Str p u K gm gp a' b' g' G' → a' < x' → x' < b' →
      ∃ L : List (ℂ × deck p), (L.map Prod.fst).Nodup ∧ (∀ z, z ∈ L.map Prod.fst ↔ z ∈ Z ∧ x < (z * u).re ∧ (z * u).re < x') ∧ G' = (L.map fun q => q.2 * dz q.1 * q.2⁻¹).prod * G := by
  classical
  intro N
  induction N with
  | zero =>
    intro x' hxx hx' hN a' b' g' G' h' h1 h2
    have hem : ∀ z ∈ Z, ¬ (x < (z * u).re ∧ (z * u).re < x') := fun z hz hc => by
      have : z ∈ Z.filter fun z => x < (z * u).re ∧ (z * u).re < x' := Finset.mem_filter.mpr ⟨hz, hc⟩
      rw [Finset.card_eq_zero.mp hN] at this; simp at this
    refine ⟨[], by simp, fun z => by simpa using fun hz h3 => not_lt.mp fun h4 => hem z hz ⟨h3, h4⟩, ?_⟩
    obtain ⟨η, h3, h4⟩ := gap Z u x
    obtain ⟨η', h3', h4'⟩ := gap Z u x'
    obtain ⟨g2, G2, h5⟩ := str_ex hu hK H hgm hgp (a := x - η) (b := x' + η') (by linarith) (fun z hz hc => by
      rcases lt_trichotomy (z * u).re x with e | e | e
      · have := h4 z hz e.ne; rw [abs_of_neg (by linarith)] at this; linarith [hc.1]
      · exact hxZ z hz e
      · rcases lt_trichotomy (z * u).re x' with e' | e' | e'
        · exact hem z hz ⟨e, e'⟩
        · exact hx' z hz e'
        · have := h4' z hz e'.ne'; rw [abs_of_pos (by linarith)] at this; linarith [hc.2])
    have e1 := str_uniq hu hK H h h5 hx.1 hx.2 (by linarith) (by linarith)
    have e2 := str_uniq hu hK H h' h5 h1 h2 (by linarith) (by linarith)
    rw [e1, e2]; simp
  | succ N ih =>
    intro x' hxx hx' hN a' b' g' G' h' h1 h2
    set S := Z.filter fun z => x < (z * u).re ∧ (z * u).re < x' with hS
    obtain ⟨z0, h0, hmax⟩ := Finset.exists_max_image S (fun z => (z * u).re) (Finset.card_pos.mp (by omega))
    obtain ⟨hz0, h3, h4⟩ := Finset.mem_filter.mp h0
    obtain ⟨η, e1, e2⟩ := gap Z u (z0 * u).re
    obtain ⟨η', e1', e2'⟩ := gap Z u x'
    set A := max x ((z0 * u).re - η) with hA
    have hA1 : A < (z0 * u).re := max_lt h3 (by linarith)
    have nl : ∀ z ∈ Z, ¬ (A < (z * u).re ∧ (z * u).re < (z0 * u).re) := fun z hz hc => by
      have := e2 z hz hc.2.ne; rw [abs_of_neg (by linarith [hc.2])] at this
      linarith [hc.1, le_max_right x ((z0 * u).re - η)]
    have nr : ∀ z ∈ Z, ¬ ((z0 * u).re < (z * u).re ∧ (z * u).re < x' + η') := fun z hz hc => by
      rcases lt_trichotomy (z * u).re x' with e' | e' | e'
      · exact absurd (hmax z (Finset.mem_filter.mpr ⟨hz, by linarith [hc.1], e'⟩)) (not_le.mpr hc.1)
      · exact hx' z hz e'
      · have := e2' z hz e'.ne'; rw [abs_of_pos (by linarith)] at this; linarith [hc.2]
    obtain ⟨gl, Gl, hl⟩ := str_ex hu hK H hgm hgp hA1 nl
    obtain ⟨gr, Gr, hr⟩ := str_ex hu hK H hgm hgp (a := (z0 * u).re) (b := x' + η') (by linarith) nr
    obtain ⟨e, he⟩ := jump hu hK H hgm hgp hz0 (hdz z0 hz0) (a := A) (c := x' + η') ⟨hA1, by linarith⟩ (fun z hz c1 c2 => by
      refine hinj z hz z0 hz0 ?_
      rcases lt_trichotomy (z * u).re (z0 * u).re with e' | e' | e'
      · exact absurd ⟨c1, e'⟩ (nl z hz)
      · exact e'
      · exact absurd ⟨e', c2⟩ (nr z hz)) hl hr
    have e3 := str_uniq hu hK H h' hr h1 h2 h4 (by linarith)
    set x2 := (A + (z0 * u).re) / 2 with hx2
    have hx2a : A < x2 ∧ x2 < (z0 * u).re := ⟨by linarith, by linarith⟩
    have hxA : x ≤ A := le_max_left _ _
    have hS2 : (Z.filter fun z => x < (z * u).re ∧ (z * u).re < x2) = S.erase z0 := by
      ext z
      simp only [hS, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hz, c1, c2⟩; exact ⟨fun hc => by rw [hc] at c2; linarith, hz, c1, by linarith⟩
      · rintro ⟨hne, hz, c1, c2⟩
        refine ⟨hz, c1, ?_⟩
        have c3 := hmax z (Finset.mem_filter.mpr ⟨hz, c1, c2⟩)
        by_contra c4
        rcases lt_or_eq_of_le c3 with c5 | c5
        · exact nl z hz ⟨by linarith, c5⟩
        · exact hne (hinj z hz z0 hz0 c5)
    obtain ⟨L, l1, l2, l3⟩ := ih x2 (by linarith) (fun z hz hc => nl z hz ⟨by linarith, by linarith⟩) (by rw [hS2, Finset.card_erase_of_mem h0, hN]; rfl) hl hx2a.1 hx2a.2
    refine ⟨(z0, e) :: L, ?_, fun z => ?_, ?_⟩
    · rw [List.map_cons, List.nodup_cons]
      exact ⟨fun hc => by have := ((l2 z0).mp hc).2.2; linarith, l1⟩
    · rw [List.map_cons, List.mem_cons, l2]
      have := Finset.ext_iff.mp hS2 z
      simp only [hS, Finset.mem_filter, Finset.mem_erase] at this
      constructor
      · rintro (rfl | hz)
        · exact ⟨hz0, h3, h4⟩
        · exact (this.mp hz).2
      · intro hz
        by_cases hc : z = z0
        · exact Or.inl hc
        · exact Or.inr (this.mpr ⟨hc, hz⟩)
    · rw [e3, he, l3, List.map_cons, List.prod_cons]; group

end prod

theorem conj_prod {G : Type} [Group G] (a : G) (dz : ℂ → G) (L : List (ℂ × G)) :
    a * (L.map fun q => q.2 * dz q.1 * q.2⁻¹).prod * a⁻¹ = ((L.map fun q => (q.1, a * q.2)).map fun q => q.2 * dz q.1 * q.2⁻¹).prod := by
  induction L with
  | nil => simp
  | cons q L ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [← ih]; group

/-- a direction in which the points of `Z` have different coordinates -/
theorem dir_ex (Z : Finset ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z ∈ Z, ∀ z' ∈ Z, (z * u).re = (z' * u).re → z = z' := by
  let BB : Set ℝ := ⋃ q ∈ (Z ×ˢ Z).filter (fun q : ℂ × ℂ => q.1 ≠ q.2), {θ : ℝ | Real.cos (Complex.arg (q.1 - q.2) + θ) = 0}
  have hc : BB.Countable := by
    refine Set.Countable.biUnion (Finset.countable_toSet _) fun q _ => ?_
    refine (Set.countable_range fun k : ℤ => (2 * k + 1) * Real.pi / 2 - Complex.arg (q.1 - q.2)).mono fun θ hθ => ?_
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hθ
    exact ⟨k, by beta_reduce; rw [← hk]; ring⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ ∉ BB := by
    by_contra h; push Not at h
    exact Set.not_countable_univ (α := ℝ) (hc.mono fun θ _ => h θ)
  refine ⟨Complex.exp (θ * Complex.I), Complex.norm_exp_ofReal_mul_I θ, fun z hz z' hz' h => ?_⟩
  by_contra hne
  refine hθ (Set.mem_biUnion (x := (z, z')) (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz, hz'⟩, hne⟩)) ?_)
  have h1 : ((z - z') * Complex.exp (θ * Complex.I)).re = 0 := by rw [sub_mul, Complex.sub_re, h, sub_self]
  have h2 : (z - z') * Complex.exp (θ * Complex.I) = ‖z - z'‖ * Complex.exp (((Complex.arg (z - z') + θ : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (z - z')]
    rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [h2, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at h1
  exact (mul_eq_zero.mp h1).resolve_left (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))

/-- **`δ_∞` is a product of conjugates of the elements `δ_z`, one for each `z ∈ Z`, in some order.** -/
theorem dinf_prod {Z : Finset ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Bs Z} (H : IsUCov Z p) {j : ℂ → Y} (hj : IsEnd p j) {δ : deck p} (hδ : IsDinf p j δ)
    {dz : ℂ → deck p} (hdz : ∀ z ∈ Z, IsLoop p z (dz z)) :
    ∃ L : List (ℂ × deck p), (L.map Prod.fst).Nodup ∧ (∀ z, z ∈ L.map Prod.fst ↔ z ∈ Z) ∧ δ = (L.map fun q => q.2 * dz q.1 * q.2⁻¹).prod := by
  have hpi := Real.pi_pos
  obtain ⟨u, hu, hinj⟩ := dir_ex Z
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hR0 : 0 ≤ RZ Z := NNReal.coe_nonneg _
  set K : ℝ := RZ Z + 1 with hKd
  have hK : ∀ z ∈ Z, ‖z‖ < K := fun z hz => by have := le_RZ hz; linarith
  have hK0 : 0 < K := by linarith
  have zb : ∀ z ∈ Z, |(z * u).re| < K ∧ |(z * u).im| < K := fun z hz => zim hu hK hz
  have q1 : ∀ x y : ℝ, (((x : ℂ) + y * Complex.I) * u⁻¹ * u).re = x := fun x y => (pt hu x y).1
  have q2 : ∀ x y : ℝ, (((x : ℂ) + y * Complex.I) * u⁻¹ * u).im = y := fun x y => (pt hu x y).2
  obtain ⟨gm, hgm⟩ := Lft.exists' H (q := id) (Ω := {t : ℂ | (t * u).im < -K}) (conv_im hu (Set.Iio (-K)) (convex_Iio _)) (isOpen_Iio.preimage (by fun_prop : Continuous fun t : ℂ => (t * u).im)) continuousOn_id
    (fun t (ht : (t * u).im < -K) hc => by have := (abs_lt.mp (zb t hc).2).1; linarith) ⟨(((0 : ℝ) : ℂ) + ((-K - 1 : ℝ) : ℂ) * Complex.I) * u⁻¹, by change (_ : ℝ) < -K; rw [q2 0 (-K - 1)]; linarith⟩
  obtain ⟨gp, hgp⟩ := Lft.exists' H (q := id) (Ω := {t : ℂ | K < (t * u).im}) (conv_im hu (Set.Ioi K) (convex_Ioi _)) (isOpen_Ioi.preimage (by fun_prop : Continuous fun t : ℂ => (t * u).im)) continuousOn_id
    (fun t (ht : K < (t * u).im) hc => by have := (abs_lt.mp (zb t hc).2).2; linarith) ⟨(((0 : ℝ) : ℂ) + ((K + 1 : ℝ) : ℂ) * Complex.I) * u⁻¹, by change K < (_ : ℝ); rw [q2 0 (K + 1)]; linarith⟩
  obtain ⟨gl, Gl, hl⟩ := str_ex hu hK H hgm hgp (a := -3 * K) (b := -K) (by linarith) (fun z hz hc => by have := (abs_lt.mp (zb z hz).1).1; linarith [hc.2])
  obtain ⟨gr, Gr, hr⟩ := str_ex hu hK H hgm hgp (a := K) (b := 3 * K) (by linarith) (fun z hz hc => by have := (abs_lt.mp (zb z hz).1).2; linarith [hc.1])
  obtain ⟨L, l1, l2, l3⟩ := chain hu hK H hgm hgp hinj hdz hl (x := -2 * K) ⟨by linarith, by linarith⟩ (fun z hz hc => by have := (abs_lt.mp (zb z hz).1).1; linarith) _ (2 * K) (by linarith)
    (fun z hz hc => by have := (abs_lt.mp (zb z hz).1).2; linarith) rfl hr (by linarith) (by linarith)
  let b : ℂ := ((Real.log (2 * K) : ℝ) : ℂ) + Complex.log u⁻¹
  have hu' : ‖u⁻¹‖ = 1 := by rw [norm_inv, hu, inv_one]
  have hb : b.re = Real.log (2 * K) := by simp [b, Complex.log_re, hu]
  have hout : ∀ θ : ℝ, b + θ * Complex.I ∈ Out (RZ Z) := fun θ => by
    change RZ Z < Real.exp _
    have : (b + θ * Complex.I).re = Real.log (2 * K) := by rw [Complex.add_re, hb]; simp
    rw [this, Real.exp_log (by linarith)]; linarith
  have hexp : ∀ θ : ℝ, Complex.exp (b + θ * Complex.I) = cp 0 u⁻¹ (2 * K) θ := fun θ => by
    rw [cp, Complex.exp_add, Complex.exp_add, Complex.exp_log (inv_ne_zero hu0), ← Complex.ofReal_exp, Real.exp_log (by linarith)]; push_cast; ring
  have cs : ∀ θ, (cp 0 u⁻¹ (2 * K) θ * u).re = 2 * K * Real.cos θ := fun θ => by rw [(cp_co hu 0 (2 * K) θ).1]; simp
  have sn : ∀ θ, (cp 0 u⁻¹ (2 * K) θ * u).im = 2 * K * Real.sin θ := fun θ => by rw [(cp_co hu 0 (2 * K) θ).2]; simp
  -- cos and sin on the arcs
  have hs2 : (1 : ℝ) / 2 < Real.sqrt 2 / 2 := by
    have : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt] <;> norm_num
    linarith
  have c1 : ∀ θ, |θ| ≤ Real.pi / 4 → 1 / 2 < Real.cos θ := fun θ h => by
    refine lt_of_lt_of_le hs2 ?_
    rw [← Real.cos_pi_div_four, ← Real.cos_abs θ]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) h
  have s1 : ∀ θ, |θ - Real.pi / 2| ≤ Real.pi / 4 → 1 / 2 < Real.sin θ := fun θ h => by
    have := c1 _ h; rwa [Real.cos_sub_pi_div_two] at this
  have c2 : ∀ θ, |θ - Real.pi| ≤ Real.pi / 4 → Real.cos θ < -(1 / 2) := fun θ h => by
    have := c1 _ h; rw [Real.cos_sub_pi] at this; linarith
  have s2 : ∀ θ, |θ - Real.pi - Real.pi / 2| ≤ Real.pi / 4 → Real.sin θ < -(1 / 2) := fun θ h => by
    have := s1 (θ - Real.pi) h; rw [Real.sin_sub_pi] at this; linarith
  have c3 : ∀ θ, |θ - 2 * Real.pi| ≤ Real.pi / 4 → 1 / 2 < Real.cos θ := fun θ h => by
    have := c1 _ h; rwa [Real.cos_sub_two_pi] at this
  have ub : ∀ θ, -1 ≤ Real.cos θ ∧ Real.cos θ ≤ 1 := fun θ => ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  obtain ⟨a, ha⟩ := quad H (z := 0) (u := u⁻¹) (r := 2 * K) (l := fun θ => j (b + θ * Complex.I)) ⟨(hj.1.comp (by fun_prop) fun θ _ => hout θ), fun θ _ => by rw [hj.2 _ (hout θ)]; exact hexp θ⟩ (δ := δ)
    (fun θ => by beta_reduce; rw [hδ _ (hout θ)]; congr 1; push_cast; ring) hr.lft hgp hl.lft hgm
    (fun θ h1 h2 => by change K < _ ∧ _ < 3 * K; rw [cs]; have := c1 θ (abs_le.mpr ⟨h1, h2⟩); have := ub θ; constructor <;> nlinarith)
    (fun θ h1 h2 => by change K < _; rw [sn]; have := s1 θ (abs_le.mpr ⟨by linarith, by linarith⟩); nlinarith)
    (fun θ h1 h2 => by change -3 * K < _ ∧ _ < -K; rw [cs]; have := c2 θ (abs_le.mpr ⟨by linarith, by linarith⟩); have := ub θ; constructor <;> nlinarith)
    (fun θ h1 h2 => by change _ < -K; rw [sn]; have := s2 θ (abs_le.mpr ⟨by linarith, by linarith⟩); nlinarith)
    (GR := Gr) (Gl := Gl)
    (by
      have e1 := c1 (Real.pi / 4) (abs_le.mpr ⟨by linarith, le_rfl⟩); have e2 := s1 (Real.pi / 4) (abs_le.mpr ⟨by linarith, by linarith⟩); have := ub (Real.pi / 4)
      exact hr.up _ (by rw [cs]; nlinarith) (by rw [cs]; nlinarith) (by rw [sn]; nlinarith))
    (by
      have e1 := c2 (3 * Real.pi / 4) (abs_le.mpr ⟨by linarith, by linarith⟩); have e2 := s1 (3 * Real.pi / 4) (abs_le.mpr ⟨by linarith, by linarith⟩); have := ub (3 * Real.pi / 4)
      exact hl.up _ (by rw [cs]; nlinarith) (by rw [cs]; nlinarith) (by rw [sn]; nlinarith))
    (by
      have e1 := c2 (5 * Real.pi / 4) (abs_le.mpr ⟨by linarith, by linarith⟩); have e2 := s2 (5 * Real.pi / 4) (abs_le.mpr ⟨by linarith, by linarith⟩); have := ub (5 * Real.pi / 4)
      exact hl.low _ (by rw [cs]; nlinarith) (by rw [cs]; nlinarith) (by rw [sn]; nlinarith))
    (by
      have e1 := c3 (7 * Real.pi / 4) (abs_le.mpr ⟨by linarith, by linarith⟩); have e2 := s2 (7 * Real.pi / 4) (abs_le.mpr ⟨by linarith, by linarith⟩); have := ub (7 * Real.pi / 4)
      exact hr.low _ (by rw [cs]; nlinarith) (by rw [cs]; nlinarith) (by rw [sn]; nlinarith))
  refine ⟨L.map fun q => (q.1, a * q.2), ?_, fun z => ?_, ?_⟩
  · rw [List.map_map]; exact l1
  · rw [List.map_map]
    refine (l2 z).trans ⟨fun h => h.1, fun hz => ⟨hz, ?_, ?_⟩⟩
    · have := (abs_lt.mp (zb z hz).1).1; linarith
    · have := (abs_lt.mp (zb z hz).1).2; linarith
  · rw [← conj_prod, ha, l3]; group

end Printed

end ComplexParking
