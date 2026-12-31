/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.ReducedSystemsCovering

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Place: Remark 8.10.

=== PRINTED TEXT, IN A LONGER FORM THAN IN THE PAPER
"The isomorphisms V^T -> Park_c(k) cannot be chosen continuously on the space of all reduced systems T if kh >= 2. Let T be a reduced system, and put T_t = e^{2 pi i t} T for 0 <= t <= 1. This is a closed path of reduced systems. Let y not 0 be a fixed point of T. Then y_t = e^{-2 pi i t/(kh)} y is a fixed point of T_t, because T is homogeneous of degree kh+1. The path y_t begins at y and ends at e^{-2 pi i/(kh)} y, which is not y. So for omega = e^{2 pi i/(kh)} this closed path acts on the labels as g^{-1}."

=== HAND PROOF
Put N = kh, r = e^{-2 pi i t/N} and a = e^{2 pi i t}, so a r^N = 1. As T is homogeneous of degree N+1, a T(r y) = a r^{N+1} T(y) = r T(y). So x = r y is a fixed point of a T if and only if y is one of T. The derivatives of T are homogeneous of degree N, so d(aT)(r y) = a r^N dT(y) = dT(y), and a T is reduced. The path (T_t, y_t) is continuous in the space of the pairs. The fixed points form a covering of the space of the reduced systems, so each lift of the closed path T_t that begins at y is this one, and it ends at omega^{-1} y. An isomorphism Phi with Phi(omega x) = g Phi(x) gives g Phi(omega^{-1} y) = Phi(y).
Suppose that labels F(T, y) are chosen, locally constant on the space of the pairs, and different for two fixed points of one T. A reduced system T has (N+1)^n > 1 fixed points, so there is one y not 0. On the path (T_t, y_t) the label is constant. So F(T, y) = F(T, omega^{-1} y), but omega^{-1} y is not y since N >= 2.

=== STATEMENTS (D = N + 1, N = (m+1) h, the space Family of the pairs (T, x) as in ReducedSystemsCovering)
* loop_action : hypotheses of Theorem 8.7. For each reduced system T there is a closed path l : [0,1] -> RedSys from T to T with l(t) = e^{2 pi i t} T, it is continuous, and for each fixed point y of T there is a continuous path in Family over l that begins at (T, y); each such path ends at (T, omega^{-1} y). If Phi satisfies Phi(omega x) = g Phi(x) on V^T, then g Phi(omega^{-1} y) = Phi(y) for y in V^T.
* no_choice : hypotheses of Theorem 8.7 and N >= 2. For each set X there is no function F : Family -> X that is locally constant and injective on the fixed points of each reduced system T. In particular (X = the set of the parking functions) the isomorphisms cannot be chosen continuously.

Difference. "Chosen continuously" is made precise as: the label F(T, x) is a locally constant function of the pair (T, x).
The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed text.
* loop_action : WEAKER than Remark 8.10: only for reduced systems. The module `LoopGradientMilnor` has the whole remark.
* no_choice : the paper prints no such statement, so there is no comparison and `CLAIMS.tsv` has no row.
-/

set_option autoImplicit false

open MvPolynomial Module Matrix Topology
open ComplexParking (mat IsFinIrr IsCRG IsDuality IsEquiv IsGoodMap VT LPark Rgen IsRefl IsDegrees IsCodegrees)
open PARKDEGEN
open StrongParking.GapCovering

namespace StrongParking.GapLoop

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {N : ℕ}

theorem fixed_scale {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : ∀ i, (T i).IsHomogeneous (N + 1)) {a r : ℂ} (har : a * r ^ N = 1) {y : Fin n → ℂ} (hy : y ∈ VT T) :
    r • y ∈ VT (a • T) := fun i => by
  change eval (r • y) (a • T i) = r * y i
  rw [smul_eval, NCL.Dat.hom_eval (hT i) r y, hy i]
  linear_combination (r * y i) * har

/-- a multiple of a reduced system is reduced -/
theorem scale_red {T : EqMaps W (N + 1)} (hT : T ∈ RedSys W (N + 1)) {a r : ℂ} (har : a * r ^ N = 1) : a • T ∈ RedSys W (N + 1) := by
  have ha : a ≠ 0 := by rintro rfl; simp at har
  obtain ⟨⟨h1, h2⟩, h3⟩ := hT
  refine ⟨⟨(a • T).2, fun x hx => h2 x fun i => ?_⟩, fun x hx u hu => ?_⟩
  · have := hx i
    change eval x (a • T.1 i) = 0 at this
    rw [smul_eval] at this
    exact (mul_eq_zero.mp this).resolve_left ha
  · have h4 : r⁻¹ • x ∈ VT T.1 := by
      have h5 := fixed_scale (a • T).2.1 (a := a⁻¹) (r := r⁻¹) (by rw [inv_pow, ← mul_inv, har, inv_one]) hx
      have h6 : a⁻¹ • (a • T).1 = T.1 := by change a⁻¹ • a • T.1 = T.1; rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
      rwa [h6] at h5
    refine h3 _ h4 u ?_
    have h5 : (Matrix.of fun i j => eval (r⁻¹ • x) (pderiv j (T.1 i))) = Matrix.of fun i j => eval x (pderiv j ((a • T).1 i)) := by
      ext i j
      change eval (r⁻¹ • x) (pderiv j (T.1 i)) = eval x (pderiv j (a • T.1 i))
      have h6 : (pderiv j (T.1 i)).IsHomogeneous N := (T.2.1 i).pderiv
      rw [Derivation.map_smul, smul_eval, NCL.Dat.hom_eval h6 r⁻¹ x, inv_pow, eq_inv_of_mul_eq_one_left har]
    rw [h5]; exact hu

/-- the factor `e^(2 π i t)` -/
noncomputable def ea (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

/-- the factor `e^(-2 π i t / N)` -/
noncomputable def er (N : ℕ) (t : ℝ) : ℂ := Complex.exp (-(2 * Real.pi * Complex.I * t / N))

theorem ea_er (hN : N ≠ 0) (t : ℝ) : ea t * er N t ^ N = 1 := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  rw [ea, er, ← Complex.exp_nat_mul, ← Complex.exp_add, show 2 * Real.pi * Complex.I * t + N * -(2 * Real.pi * Complex.I * t / N) = 0 by field_simp; ring, Complex.exp_zero]

theorem ea_zero : ea 0 = 1 := by simp [ea]
theorem ea_one : ea 1 = 1 := by simp [ea]
theorem er_zero : er N 0 = 1 := by simp [er]
theorem er_one : er N 1 = (Complex.exp (2 * Real.pi * Complex.I / N))⁻¹ := by rw [← Complex.exp_neg]; simp [er]

/-- the closed path `T_t = e^(2 π i t) T` -/
noncomputable def path (hN : N ≠ 0) (T : RedSys W (N + 1)) (t : ℝ) : RedSys W (N + 1) := ⟨ea t • T.1, scale_red T.2 (ea_er hN t)⟩

/-- the path `(T_t, y_t)`, `y_t = e^(-2 π i t / N) y` -/
noncomputable def lift (hN : N ≠ 0) (T : RedSys W (N + 1)) {y : Fin n → ℂ} (hy : y ∈ VT T.1.1) (t : ℝ) : Family W (N + 1) :=
  ⟨(path hN T t, er N t • y), fixed_scale T.1.2.1 (ea_er hN t) hy⟩

theorem ea_cont : Continuous ea := Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
theorem er_cont : Continuous (er N) := Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).div_const _).neg

theorem path_cont (hN : N ≠ 0) (T : RedSys W (N + 1)) : Continuous (path hN T) := by
  refine Continuous.subtype_mk (continuous_induced_rng.mpr ?_) _
  have h1 : coefs W (N + 1) ∘ (fun t => ea t • T.1) = fun t => ea t • coefs W (N + 1) T.1 := funext fun t => map_smul _ _ _
  rw [h1]
  exact ea_cont.smul continuous_const

theorem lift_cont (hN : N ≠ 0) (T : RedSys W (N + 1)) {y : Fin n → ℂ} (hy : y ∈ VT T.1.1) : Continuous (lift hN T hy) :=
  Continuous.subtype_mk ((path_cont hN T).prodMk (er_cont.smul continuous_const)) _

theorem path_zero (hN : N ≠ 0) (T : RedSys W (N + 1)) : path hN T 0 = T := Subtype.ext (by change ea 0 • T.1 = T.1; rw [ea_zero, one_smul])
theorem path_one (hN : N ≠ 0) (T : RedSys W (N + 1)) : path hN T 1 = T := Subtype.ext (by change ea 1 • T.1 = T.1; rw [ea_one, one_smul])

/-- **the closed path `e^(2 π i t) T` acts on the fixed points as the multiplication by `ω⁻¹`, and on the labels as `g⁻¹`.** -/
theorem loop_action (hW : IsCRG W) {h : ℕ} (hh : 0 < h) {d ds : Fin n → ℕ} (hd : IsDegrees W d) (hds : IsCodegrees W ds)
    (hD : ∃ σ : Equiv.Perm (Fin n), ∀ i, d i + ds (σ i) = h) (m : ℕ) (T : RedSys W ((m + 1) * h + 1)) :
    (∃ l : unitInterval → RedSys W ((m + 1) * h + 1), Continuous l ∧ (∀ t, (l t).1 = Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)) • T.1) ∧ l 0 = T ∧ l 1 = T ∧
      ∀ y ∈ VT T.1.1, (∃ γ : unitInterval → Family W ((m + 1) * h + 1), Continuous γ ∧ proj W _ ∘ γ = l ∧ (γ 0).1.2 = y) ∧
        ∀ γ : unitInterval → Family W ((m + 1) * h + 1), Continuous γ → proj W _ ∘ γ = l → (γ 0).1.2 = y →
          (γ 1).1.2 = (Complex.exp (2 * Real.pi * Complex.I / ((m + 1) * h : ℕ)))⁻¹ • y) ∧
    ∀ (c : W) (Φ : (Fin n → ℂ) → Set W × (Fin (m + 2) → W)),
      (∀ x ∈ VT T.1.1, Complex.exp (2 * Real.pi * Complex.I / ((m + 1) * h : ℕ)) • x ∈ VT T.1.1 ∧ Φ (Complex.exp (2 * Real.pi * Complex.I / ((m + 1) * h : ℕ)) • x) = Rgen c (Φ x)) →
      ∀ y ∈ VT T.1.1, (Complex.exp (2 * Real.pi * Complex.I / ((m + 1) * h : ℕ)))⁻¹ • y ∈ VT T.1.1 ∧ Rgen c (Φ ((Complex.exp (2 * Real.pi * Complex.I / ((m + 1) * h : ℕ)))⁻¹ • y)) = Φ y := by
  have hN : (m + 1) * h ≠ 0 := by positivity
  obtain ⟨-, hcov, -⟩ := reduced_family hW hh hd hds hD m
  refine ⟨⟨fun t => path hN T t, (path_cont hN T).comp continuous_subtype_val, fun t => rfl, path_zero hN T, path_one hN T, fun y hy => ?_⟩, fun c Φ hΦ y hy => ?_⟩
  · have g1 : Continuous fun t : unitInterval => lift hN T hy t := (lift_cont hN T hy).comp continuous_subtype_val
    have g2 : (lift hN T hy (0 : unitInterval)).1.2 = y := by change er _ 0 • y = y; rw [er_zero, one_smul]
    refine ⟨⟨_, g1, rfl, g2⟩, fun γ hγ h1 h2 => ?_⟩
    have h3 : γ 0 = lift hN T hy (0 : unitInterval) := Subtype.ext (Prod.ext (congrFun h1 0) (h2.trans g2.symm))
    have h4 := hcov.eq_of_comp_eq hγ g1 h1 0 h3
    rw [h4]
    change er _ 1 • y = _
    rw [er_one]
  · have h1 : (Complex.exp (2 * Real.pi * Complex.I / ((m + 1) * h : ℕ)))⁻¹ • y ∈ VT T.1.1 := by
      have h2 := (lift hN T hy 1).2
      have h3 : (lift hN T hy 1).1.1.1.1 = T.1.1 := by change (path hN T 1).1.1 = _; rw [path_one]
      rw [h3] at h2
      rw [← er_one]; exact h2
    refine ⟨h1, ?_⟩
    rw [← (hΦ _ h1).2, smul_smul, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_smul]

/-- **the isomorphisms from the fixed points to the parking functions cannot be chosen continuously on the space of all reduced systems, if `k h ≥ 2`.** -/
theorem no_choice (hW : IsCRG W) {h : ℕ} (hh : 0 < h) {d ds : Fin n → ℕ} (hd : IsDegrees W d) (hds : IsCodegrees W ds)
    (hD : ∃ σ : Equiv.Perm (Fin n), ∀ i, d i + ds (σ i) = h) (m : ℕ) (hN2 : 2 ≤ (m + 1) * h) (X : Type*) :
    ¬ ∃ F : Family W ((m + 1) * h + 1) → X, IsLocallyConstant F ∧ ∀ T : RedSys W ((m + 1) * h + 1), Set.InjOn F (proj W ((m + 1) * h + 1) ⁻¹' {T}) := by
  rintro ⟨F, hF, hinj⟩
  have hN : (m + 1) * h ≠ 0 := by omega
  obtain ⟨-, T0, hT0⟩ := theorem_generic hW hh hd hds hD m
  let T : RedSys W ((m + 1) * h + 1) := ⟨T0, hT0⟩
  have hn : n ≠ 0 := by
    rintro rfl
    obtain ⟨w, hw⟩ := hW.nontriv
    exact hw (Subtype.ext (Units.ext (Matrix.ext fun i => i.elim0)))
  obtain ⟨h1, h2⟩ := card_fixed (by omega) T
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ VT T.1.1, y ≠ 0 := by
    by_contra hc
    push Not at hc
    have h3 : (VT T.1.1).ncard ≤ 1 := (Set.ncard_le_ncard (t := {0}) (fun y hy => hc y hy) (Set.finite_singleton _)).trans (Set.ncard_singleton _).le
    have h4 : 1 < ((m + 1) * h + 1) ^ n := Nat.one_lt_pow hn (by omega)
    omega
  have h3 : F (lift hN T hy 0) = F (lift hN T hy 1) := (hF.comp_continuous (lift_cont hN T hy)).apply_eq_of_isPreconnected isPreconnected_univ trivial trivial
  have h4 := hinj T (show lift hN T hy 0 ∈ _ from path_zero hN T) (show lift hN T hy 1 ∈ _ from path_one hN T) h3
  have h5 : er ((m + 1) * h) 0 • y = er ((m + 1) * h) 1 • y := congrArg (fun q : Family W ((m + 1) * h + 1) => q.1.2) h4
  rw [er_zero, one_smul, er_one] at h5
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy0
  have h6 := congrFun h5.symm i
  rw [Pi.smul_apply, smul_eq_mul, mul_eq_right₀ hi, inv_eq_one] at h6
  exact (Complex.isPrimitiveRoot_exp ((m + 1) * h) hN).ne_one (by omega) h6

end StrongParking.GapLoop
