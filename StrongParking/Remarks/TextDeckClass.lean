/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Statements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Place: the paper "The Strong Parking Conjecture for reflection groups", Section 6.2.

=== HAND PROOF
Let z be a complex number. Call t near z if t is not z and |t - z| < |z' - z| for each z' in Z other than z. Write p(y) = z + e^a.

turn_unique. The circle phi -> z + (p(y) - z) e^(i phi) does not meet Z, so it has exactly one lift from y. Its end point and y lie over the same point. The deck group acts freely and transitively on the fibres, so there is exactly one delta.

turn_smul. If l is the lift from y with the end point delta y, then a l is the lift from a y, and its end point is a delta y = (a delta a^-1)(a y).

turn_move. Let y and y' lie over points z + e^a and z + e^b near z, and let M be the larger one of Re a and Re b. Put m(w) = min(Re w, M) + i Im w. The function w -> z + e^(m(w)) is continuous on C, and it has no value in Z, because its values are near z. So it has a lift g on C with g(a) = y. The function phi -> g(a + i phi) is the lift of the circle from y. So g(a + 2 pi i) = delta y. The functions g(w + 2 pi i) and delta g(w) lift the same function and agree at w = a, so they are equal. The points g(b) and y' lie over the same point, so y' = e g(b) for one deck transformation e. Then e g(b + i phi) is the lift of the circle from y', and its end point is e delta g(b) = (e delta e^-1) y'. So the element of y' is e delta e^-1.

turn_class. (1) and (2): there are points near z, and p is surjective. (3) By turn_move the elements of any two points are conjugate. By turn_smul each conjugate a delta a^-1 of the element of y is the element of a y, and a y lies over the same point as y. So already the points of one fibre give the whole class. (4) is (3) in another form. (5) The relation IsLoop says that delta is the element of some y over a point z + r with r > 0 real and z + r near z. By (3), for the fibre over such a point, these elements are the same class.

=== PRINTED TEXT (Section 6.2)
"Let $z \in Z$. A lift of a small positive circle around $z$ that starts at $y$ ends at $\delta y$ for one $\delta \in \Pi_Z$. The elements $\delta$ for the different $y$ are a conjugacy class, and we choose one of them and call it $\delta_z$."

=== STATEMENTS
Near Z z t : t is not z, and |t - z| < |z' - z| for each z' in Z other than z. So the circle with centre z through t goes through no point of Z and has no point of Z in its disc other than, possibly, z.
Turn p z y delta : there is a continuous l : R -> Y with l(0) = y and p(l(phi)) = z + (p(y) - z) e^(i phi) for all real phi, and l(2 pi) = delta y.
* turn_class : Let p : Y -> C - Z be a universal covering (IsUCov) with deck group Pi_Z = deck p, and let z be a complex number.
(1) There is a y in Y with p(y) near z.
(2) For each y with p(y) near z there is exactly one delta in Pi_Z with Turn p z y delta.
(3) Let delta be the element of one such y, and let t be any point of C - Z near z. Then the set of the elements of the points y' with p(y') = t is the conjugacy class of delta.
(4) The set of the elements delta for all y with p(y) near z is one conjugacy class of Pi_Z.
(5) If delta is one of these elements, then IsLoop p z delta' holds if and only if delta' is conjugate to delta. IsLoop is the relation that the other theorems on Section 6 use for the choice of delta_z.

Differences. (1) The theorem holds for each complex z; the paper takes z in Z. For z not in Z the elements are 1 (a remark, not stated in Lean). (2) "Small" is made exact by Near. (3) and (5) say more than the paper.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed sentence.
* turn_class : STRONGER: it gives the first two printed sentences. It adds the points z outside Z and the case that Z is empty; the points over one t already give the whole class; and the class is the set of the elements with IsLoop. Not in this theorem: Pi_Z is free of rank |Z|, and the conjugates of the elements delta_z generate Pi_Z. TextSection6.deck_free states both.
-/

namespace StrongParking.TextDeckClass

open Topology Filter
open ComplexParking
open Printed

variable {Z : Finset ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Bs Z}

/-- `t` is near `z`: `t ≠ z`, and `t` is nearer to `z` than each other point of `Z` -/
def Near (Z : Finset ℂ) (z t : ℂ) : Prop := t ≠ z ∧ ∀ z' ∈ Z, z' ≠ z → ‖t - z‖ < ‖z' - z‖

/-- the lift of the positive circle around `z` that starts at `y` ends at `δ y` -/
def Turn (p : Y → Bs Z) (z : ℂ) (y : Y) (δ : deck p) : Prop :=
  ∃ l : ℝ → Y, Continuous l ∧ l 0 = y ∧ (∀ φ : ℝ, (p (l φ) : ℂ) = z + ((p y : ℂ) - z) * Complex.exp (φ * Complex.I)) ∧ l (2 * Real.pi) = δ • y

/-- a point near `z` is not in `Z` -/
theorem Near.nmem {z t : ℂ} (h : Near Z z t) : t ∉ Z := fun ht => lt_irrefl _ (h.2 t ht h.1)

/-- each nonzero number that is not larger gives a point near `z` -/
theorem Near.le {z t s : ℂ} (h : Near Z z t) (h0 : s ≠ 0) (hs : ‖s‖ ≤ ‖t - z‖) : Near Z z (z + s) :=
  ⟨by simpa using h0, fun z' hz' hne => by rw [add_sub_cancel_left]; exact hs.trans_lt (h.2 z' hz' hne)⟩

theorem proj (δ : deck p) (y : Y) : (p (δ • y) : ℂ) = p y := congrArg Subtype.val (deck.proj_smul δ y)

theorem turn_unique (H : IsUCov Z p) {z : ℂ} {y : Y} (hy : Near Z z (p y)) : ∃! δ : deck p, Turn p z y δ := by
  have hq : Continuous fun φ : ℝ => z + ((p y : ℂ) - z) * Complex.exp (φ * Complex.I) := by fun_prop
  have hZ : ∀ φ : ℝ, z + ((p y : ℂ) - z) * Complex.exp (φ * Complex.I) ∉ Z := fun φ =>
    (hy.le (mul_ne_zero (sub_ne_zero.mpr hy.1) (Complex.exp_ne_zero _)) (by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one])).nmem
  obtain ⟨l, hl, hl0⟩ := Lft.exists (E := ℝ) (Ω := Set.univ) H convex_univ isOpen_univ hq.continuousOn (fun φ _ => hZ φ) (Set.mem_univ 0) (y0 := y) (by simp)
  obtain ⟨δ, hδ⟩ := H.trans (y := y) (y' := l (2 * Real.pi)) (Subtype.ext (by rw [hl.2 _ trivial]; simp [Complex.exp_two_pi_mul_I]))
  refine ⟨δ, ⟨l, continuousOn_univ.mp hl.1, hl0, fun φ => hl.2 φ trivial, hδ.symm⟩, ?_⟩
  rintro δ' ⟨l', h1, h2, h3, h4⟩
  have h5 := Lft.eq H (g := l') (g' := l) ⟨h1.continuousOn, fun φ _ => h3 φ⟩ hl isPreconnected_univ (Set.mem_univ 0) (h2.trans hl0.symm) (2 * Real.pi) trivial
  exact H.free (y := y) (by rw [← h4, h5, hδ])

theorem turn_smul {z : ℂ} {y : Y} {δ : deck p} (h : Turn p z y δ) (a : deck p) : Turn p z (a • y) (a * δ * a⁻¹) := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  exact ⟨fun φ => a • l φ, (smul_cont a).comp h1, congrArg _ h2, fun φ => by rw [proj, proj]; exact h3 φ,
    by change a • l (2 * Real.pi) = _; rw [h4, ← mul_smul, ← mul_smul]; congr 1; group⟩

theorem turn_move (H : IsUCov Z p) {z : ℂ} {y y' : Y} {δ : deck p} (hy : Near Z z (p y)) (hy' : Near Z z (p y')) (h : Turn p z y δ) :
    ∃ e : deck p, Turn p z y' (e * δ * e⁻¹) := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  obtain ⟨a, ha⟩ : ∃ a, Complex.exp a = (p y : ℂ) - z := ⟨_, Complex.exp_log (sub_ne_zero.mpr hy.1)⟩
  obtain ⟨b, hb⟩ : ∃ b, Complex.exp b = (p y' : ℂ) - z := ⟨_, Complex.exp_log (sub_ne_zero.mpr hy'.1)⟩
  let M : ℝ := max a.re b.re
  let m : ℂ → ℂ := fun w => (min w.re M : ℝ) + w.im * Complex.I
  have hm : Continuous m := by fun_prop
  have m1 : ∀ w, w.re ≤ M → m w = w := fun w hw => by
    change ((min w.re M : ℝ) : ℂ) + w.im * Complex.I = w
    rw [min_eq_left hw]; exact Complex.re_add_im w
  have m2 : ∀ w, m (w + 2 * Real.pi * Complex.I) = m w + 2 * Real.pi * Complex.I := fun w => by simp [m]; ring
  have hr : ∀ w, (m w).re ≤ M := fun w => by simp [m]
  have hZ : ∀ w, z + Complex.exp (m w) ∉ Z := fun w => by
    rcases le_total a.re b.re with hab | hab
    · refine (hy'.le (Complex.exp_ne_zero _) ?_).nmem
      rw [← hb, Complex.norm_exp, Complex.norm_exp]; exact Real.exp_le_exp.mpr ((hr w).trans (max_le hab le_rfl))
    · refine (hy.le (Complex.exp_ne_zero _) ?_).nmem
      rw [← ha, Complex.norm_exp, Complex.norm_exp]; exact Real.exp_le_exp.mpr ((hr w).trans (max_le le_rfl hab))
  have hc : Continuous fun w => z + Complex.exp (m w) := by fun_prop
  have ma : m a = a := m1 a (le_max_left _ _)
  have mb : m b = b := m1 b (le_max_right _ _)
  obtain ⟨g, hg, hg0⟩ := Lft.exists (E := ℂ) (Ω := Set.univ) H convex_univ isOpen_univ hc.continuousOn (fun w _ => hZ w) (Set.mem_univ a) (y0 := y) (by rw [ma, ha]; ring)
  have gc : Continuous g := continuousOn_univ.mp hg.1
  have hg2 : ∀ w, (p (g w) : ℂ) = z + Complex.exp (m w) := fun w => hg.2 w trivial
  have line : ∀ c : ℂ, c.re ≤ M → ∀ φ : ℝ, (p (g (c + φ * Complex.I)) : ℂ) = z + Complex.exp c * Complex.exp (φ * Complex.I) := fun c hc φ => by
    rw [hg2 _, m1 _ (by simpa using hc), Complex.exp_add]
  -- the lift of the circle from `y` is the restriction of `g`
  have e1 : g (a + (2 * Real.pi : ℝ) * Complex.I) = l (2 * Real.pi) := by
    refine Lft.eq H (Ω := Set.univ) (q := fun φ : ℝ => z + ((p y : ℂ) - z) * Complex.exp (φ * Complex.I)) (g := fun φ : ℝ => g (a + φ * Complex.I)) (g' := l)
      ⟨(gc.comp (by fun_prop)).continuousOn, fun φ _ => ?_⟩ ⟨h1.continuousOn, fun φ _ => h3 φ⟩ isPreconnected_univ (Set.mem_univ 0) ?_ (2 * Real.pi) trivial
    · beta_reduce; rw [line a (le_max_left _ _), ha]
    · simp [hg0, h2]
  -- the turn acts on `g` by `δ`
  have e2 : ∀ w, g (w + 2 * Real.pi * Complex.I) = δ • g w := fun w => by
    refine Lft.eq H (Ω := Set.univ) (q := fun w => z + Complex.exp (m w)) (g := fun w => g (w + 2 * Real.pi * Complex.I))
      ⟨(gc.comp (by fun_prop)).continuousOn, fun w _ => ?_⟩ (hg.smul δ) isPreconnected_univ (Set.mem_univ a) ?_ w trivial
    · beta_reduce; rw [hg2 _, m2, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    · beta_reduce; rw [hg0, ← h4, ← e1]; push_cast; rfl
  obtain ⟨e, he⟩ := H.trans (y := g b) (y' := y') (Subtype.ext (by rw [hg2 _, mb, hb]; ring))
  refine ⟨e, fun φ => e • g (b + φ * Complex.I), (smul_cont e).comp (gc.comp (by fun_prop)), by simpa using he, fun φ => ?_, ?_⟩
  · rw [proj, line b (le_max_right _ _), hb]
  · beta_reduce
    rw [show b + ((2 * Real.pi : ℝ) : ℂ) * Complex.I = b + 2 * Real.pi * Complex.I by push_cast; ring, e2, ← he, ← mul_smul, ← mul_smul]
    congr 1; group

/-! ## Section 6.2: the elements for the different starting points are one conjugacy class -/
theorem turn_class (H : IsUCov Z p) (z : ℂ) :
    (∃ y, Near Z z (p y)) ∧
    (∀ y, Near Z z (p y) → ∃! δ : deck p, Turn p z y δ) ∧
    (∀ (y : Y) (δ : deck p), Near Z z (p y) → Turn p z y δ → ∀ t : Bs Z, Near Z z t → {δ' : deck p | ∃ y', p y' = t ∧ Turn p z y' δ'} = {δ' | IsConj δ δ'}) ∧
    (∃ C : ConjClasses (deck p), {δ : deck p | ∃ y, Near Z z (p y) ∧ Turn p z y δ} = C.carrier) ∧
    ∀ (y : Y) (δ : deck p), Near Z z (p y) → Turn p z y δ → ∀ δ' : deck p, IsLoop p z δ' ↔ IsConj δ δ' := by
  have fib : ∀ (y : Y) (δ : deck p), Near Z z (p y) → Turn p z y δ → ∀ y', Near Z z (p y') → ∀ δ', Turn p z y' δ' → IsConj δ δ' := fun y δ hy h y' hy' δ' h' => by
    obtain ⟨e, he⟩ := turn_move H hy hy' h
    exact isConj_iff.mpr ⟨e, (turn_unique H hy').unique he h'⟩
  have all : ∀ (y : Y) (δ : deck p), Near Z z (p y) → Turn p z y δ → ∀ t : Bs Z, Near Z z t → {δ' : deck p | ∃ y', p y' = t ∧ Turn p z y' δ'} = {δ' | IsConj δ δ'} := fun y δ hy h t ht => by
    ext δ'
    constructor
    · rintro ⟨y', rfl, h'⟩; exact fib y δ hy h y' ht δ' h'
    · intro hc
      obtain ⟨y', rfl⟩ := H.surj t
      obtain ⟨e, he⟩ := turn_move H hy ht h
      obtain ⟨c, rfl⟩ := isConj_iff.mp hc
      refine ⟨(c * e⁻¹) • y', deck.proj_smul _ _, ?_⟩
      have h5 := turn_smul he (c * e⁻¹)
      rwa [show c * e⁻¹ * (e * δ * e⁻¹) * (c * e⁻¹)⁻¹ = c * δ * c⁻¹ by group] at h5
  obtain ⟨r, hr, hz⟩ := loop_rad Z z
  have hn : Near Z z (z + r) := ⟨by simpa using hr.ne', fun z' h1 h2 => by rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr.le]; exact hz z' h1 h2⟩
  obtain ⟨y0, hy0⟩ := H.surj ⟨z + r, hn.nmem⟩
  have hn0 : Near Z z (p y0) := by rw [hy0]; exact hn
  obtain ⟨δ0, hδ0, -⟩ := turn_unique H hn0
  refine ⟨⟨y0, hn0⟩, fun y hy => turn_unique H hy, all, ⟨ConjClasses.mk δ0, ?_⟩, fun y δ hy h δ' => ⟨?_, fun hc => ?_⟩⟩
  · ext δ
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
    constructor
    · rintro ⟨y, hy, h⟩; exact (fib y0 δ0 hn0 hδ0 y hy δ h).symm
    · intro hc
      obtain ⟨y, hy, h⟩ : δ ∈ {δ' : deck p | ∃ y', p y' = p y0 ∧ Turn p z y' δ'} := by rw [all y0 δ0 hn0 hδ0 _ hn0]; exact hc.symm
      exact ⟨y, by rw [hy]; exact hn0, h⟩
  · rintro ⟨s, hs, hsz, l, l1, l2, l3⟩
    have h0 : (p (l 0) : ℂ) = z + s := by rw [l2]; simp
    refine fib y δ hy h (l 0) ?_ δ' ⟨l, l1, rfl, fun φ => ?_, l3⟩
    · rw [h0]; exact ⟨by simpa using hs.ne', fun z' h1 h2 => by rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hs.le]; exact hsz z' h1 h2⟩
    · rw [l2, h0]; ring
  · obtain ⟨y', hy', l, l1, l2, l3, l4⟩ : δ' ∈ {δ' : deck p | ∃ y', p y' = p y0 ∧ Turn p z y' δ'} := by rw [all y δ hy h _ hn0]; exact hc
    refine ⟨r, hr, hz, l, l1, fun φ => ?_, by rw [l4, l2]⟩
    rw [l3, hy', hy0]; simp

end StrongParking.TextDeckClass
