/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ComplexReflection.Groups.Part1
public import Mathlib
public import Library.Noncrossing.InvariantTheory
public import Library.Noncrossing.RotationNumbers
public import Library.RootSystem.FormB
public import Mathlib.Order.Sigma
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Library.RootSystem.FormBBridge
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Data.Finset.Sum
public import Mathlib.Order.Sum.Order
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Logic.Relation
public import Mathlib.GroupTheory.Coxeter.Basic
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.GroupTheory.Coxeter.Length
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.Coxeter.Inversion
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Algebra.Group.Conj
public import Library.CoxeterGroups.GeometricRepresentation
public import Library.RootSystem.FormABridge
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.GroupTheory.CosetCover
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Library.CoxeterGroups.ParabolicCosets
public import Library.CoxeterGroups.ExchangeCondition
public import Library.CoxeterGroups.ParabolicMembership
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Library.RootSystem.Main
public import Library.RootSystem.Bridge
public import Mathlib.GroupTheory.NoncommPiCoprod
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Function.Iterate
public import Mathlib.SetTheory.Cardinal.Order
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.Data.Set.Card
public import Library.RootSystem.Interfaces
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Library.RootSystem.Fixer
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Int.Order.Units
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.Tactic.Abel
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Tactic.Group
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Order.Hom.Basic
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Even
public import Library.RootSystem.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.GroupTheory.Perm.List
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.LinearAlgebra.Trace
public import Library.RootSystem.PositiveDefinite
public import Mathlib.Algebra.Group.Int.Even
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearMap

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder

namespace NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

/-! ### a direction in the plane -/
noncomputable def Xc (θ : ℝ) (s : ℂ) : ℝ := Real.cos θ * s.re + Real.sin θ * s.im

noncomputable def Yc (θ : ℝ) (s : ℂ) : ℝ := Real.cos θ * s.im - Real.sin θ * s.re

noncomputable def pt (θ x y : ℝ) : ℂ := ⟨x * Real.cos θ - y * Real.sin θ, x * Real.sin θ + y * Real.cos θ⟩

theorem Xc_pt (θ x y : ℝ) : Xc θ (pt θ x y) = x := by simp only [Xc, pt]; linear_combination x * Real.sin_sq_add_cos_sq θ

theorem Yc_pt (θ x y : ℝ) : Yc θ (pt θ x y) = y := by simp only [Yc, pt]; linear_combination y * Real.sin_sq_add_cos_sq θ

theorem rot_eq (θ : ℝ) (s : ℂ) : Complex.exp (-(θ * Complex.I)) * s = ⟨Xc θ s, Yc θ s⟩ := by
  apply Complex.ext
  · simp [Complex.exp_re, Complex.exp_im, Xc]
  · simp [Complex.exp_re, Complex.exp_im, Yc]; ring

theorem Xc_lin (θ : ℝ) : IsLinearMap ℝ (Xc θ) := ⟨fun s t => by simp [Xc]; ring, fun c s => by simp [Xc]; ring⟩

theorem Yc_lin (θ : ℝ) : IsLinearMap ℝ (Yc θ) := ⟨fun s t => by simp [Yc]; ring, fun c s => by simp [Yc]; ring⟩

theorem Yc_cont (θ : ℝ) : Continuous (Yc θ) := by unfold Yc; fun_prop

theorem norm_XY (θ : ℝ) (s : ℂ) : ‖s‖ = ‖(⟨Xc θ s, Yc θ s⟩ : ℂ)‖ := by
  rw [← rot_eq, norm_mul]
  have : ‖Complex.exp (-(θ * Complex.I))‖ = 1 := by rw [Complex.norm_exp]; simp
  rw [this, one_mul]

theorem Xc_le (θ : ℝ) (s : ℂ) : |Xc θ s| ≤ ‖s‖ := by rw [norm_XY θ s]; exact Complex.abs_re_le_norm ⟨Xc θ s, Yc θ s⟩

theorem Yc_le (θ : ℝ) (s : ℂ) : |Yc θ s| ≤ ‖s‖ := by rw [norm_XY θ s]; exact Complex.abs_im_le_norm ⟨Xc θ s, Yc θ s⟩

theorem Xc_pi (θ : ℝ) (s : ℂ) : Xc (θ + Real.pi) s = -Xc θ s := by simp [Xc, Real.cos_add_pi, Real.sin_add_pi]; ring

theorem Xc_up (θ : ℝ) (s : ℂ) : Xc (θ + Real.pi / 2) s = Yc θ s := by simp [Xc, Yc, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; ring

theorem Xc_down (θ : ℝ) (s : ℂ) : Xc (θ - Real.pi / 2) s = -Yc θ s := by simp [Xc, Yc, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]; ring

/-- change of direction -/
theorem Yc_change (θ θ' : ℝ) (s : ℂ) : Yc θ s = Real.sin (θ' - θ) * Xc θ' s + Real.cos (θ' - θ) * Yc θ' s := by
  simp only [Xc, Yc, Real.sin_sub, Real.cos_sub]
  linear_combination (Real.sin θ * s.re - Real.cos θ * s.im) * Real.sin_sq_add_cos_sq θ'

theorem half_convex (θ R : ℝ) : Convex ℝ {s : ℂ | R < Xc θ s} := convex_halfSpace_gt (Xc_lin θ) R

theorem half_convex' (θ R : ℝ) : Convex ℝ {s : ℂ | Xc θ s < R} := convex_halfSpace_lt (Xc_lin θ) R

theorem up_convex (θ R : ℝ) : Convex ℝ {s : ℂ | R < Yc θ s} := convex_halfSpace_gt (Yc_lin θ) R

theorem down_convex (θ R : ℝ) : Convex ℝ {s : ℂ | Yc θ s < R} := convex_halfSpace_lt (Yc_lin θ) R

theorem up_open (θ R : ℝ) : IsOpen {s : ℂ | R < Yc θ s} := isOpen_lt continuous_const (Yc_cont θ)

theorem down_open (θ R : ℝ) : IsOpen {s : ℂ | Yc θ s < R} := isOpen_lt (Yc_cont θ) continuous_const

/-- the logarithm near the direction `θ` -/
noncomputable def lm (θ : ℝ) (s : ℂ) : ℂ := Complex.log (Complex.exp (-(θ * Complex.I)) * s) + θ * Complex.I

theorem lm_exp (θ : ℝ) {s : ℂ} (h : s ≠ 0) : Complex.exp (lm θ s) = s := by
  rw [lm, Complex.exp_add, Complex.exp_log (mul_ne_zero (Complex.exp_ne_zero _) h), mul_right_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

theorem lm_re (θ : ℝ) (s : ℂ) : (lm θ s).re = Real.log ‖s‖ := by
  rw [lm, Complex.add_re, Complex.log_re, norm_mul]
  have : ‖Complex.exp (-(θ * Complex.I))‖ = 1 := by rw [Complex.norm_exp]; simp
  rw [this, one_mul]; simp

theorem ne_of_X {θ : ℝ} {s : ℂ} (h : 0 < Xc θ s) : s ≠ 0 := by rintro rfl; simp [Xc] at h

theorem lm_im {θ : ℝ} {s : ℂ} (h : 0 < Xc θ s) : |(lm θ s).im - θ| < Real.pi / 2 := by
  have h1 : (lm θ s).im - θ = Complex.arg (Complex.exp (-(θ * Complex.I)) * s) := by simp [lm, Complex.log_im]
  rw [h1, Complex.abs_arg_lt_pi_div_two_iff]
  left; rw [rot_eq]; exact h

theorem lm_cont (θ : ℝ) : ContinuousOn (lm θ) {s | 0 < Xc θ s} := by
  unfold lm
  refine ContinuousOn.add (ContinuousOn.clog (by fun_prop) fun s hs => ?_) continuousOn_const
  left; rw [rot_eq]; exact hs

theorem log_eq {w w' : ℂ} (h : Complex.exp w = Complex.exp w') (h1 : |w.im - w'.im| < 2 * Real.pi) : w = w' := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have h2 : w.im - w'.im = n * (2 * Real.pi) := by rw [hn]; simp
  have hpi := Real.pi_pos
  rw [h2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h1
  have h3 : |(n : ℝ)| < 1 := by by_contra hc; push Not at hc; nlinarith
  have h4 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast h3
    exact Int.abs_lt_one_iff.mp this
  rw [hn, h4]; simp

theorem lm_eq {θ θ' : ℝ} (h : |θ - θ'| < Real.pi) {s : ℂ} (h1 : 0 < Xc θ s) (h2 : 0 < Xc θ' s) : lm θ s = lm θ' s := by
  refine log_eq (by rw [lm_exp θ (ne_of_X h1), lm_exp θ' (ne_of_X h2)]) ?_
  have e1 := abs_lt.mp (lm_im h1); have e2 := abs_lt.mp (lm_im h2); have e3 := abs_lt.mp h
  rw [abs_lt]; constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

theorem lm_turn (θ : ℝ) {s : ℂ} (h : 0 < Xc (θ - Real.pi) s) : lm (θ + Real.pi) s = lm (θ - Real.pi) s + 2 * Real.pi * Complex.I := by
  have h1 : 0 < Xc (θ + Real.pi) s := by
    have e : θ + Real.pi = (θ - Real.pi) + 2 * Real.pi := by ring
    simp only [Xc] at h ⊢; rw [e, Real.cos_add_two_pi, Real.sin_add_two_pi]; exact h
  refine log_eq ?_ ?_
  · rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, lm_exp _ (ne_of_X h1), lm_exp _ (ne_of_X h)]
  · have e1 := abs_lt.mp (lm_im h1); have e2 := abs_lt.mp (lm_im h)
    have e3 : (lm (θ - Real.pi) s + 2 * Real.pi * Complex.I).im = (lm (θ - Real.pi) s).im + 2 * Real.pi := by simp
    rw [e3, abs_lt]; constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, Real.pi_pos]

/-- the line at the height `y` -/
def Ln (θ y : ℝ) : Set ℂ := {s | Yc θ s = y}

theorem Ln_convex (θ y : ℝ) : Convex ℝ (Ln θ y) := convex_hyperplane (Yc_lin θ) y

theorem gap {F : Set ℝ} (hF : F.Finite) {y : ℝ} (hy : y ∉ F) : ∃ ε > 0, ∀ t ∈ F, ε < |t - y| := by
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.mp hF.isClosed.isOpen_compl y hy
  refine ⟨ε / 2, by positivity, fun t ht => ?_⟩
  by_contra hc; push Not at hc
  exact h (Metric.mem_ball.mpr (show dist t y < ε by rw [Real.dist_eq]; linarith)) ht

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace CDat

open Rp

variable {W : Type} [Group W] [Fintype W] {D : CDat σ W}

theorem roots_fin (z : σ → ℂ) : {s | D.ql z s ∉ D.Q}.Finite := by
  have hfin : {s | D.K z s ≠ ⊥}.Finite := End.finite_hasEigenvalue ((D.U z).mulVecLin : End ℂ (σ → ℂ))
  exact hfin.subset fun s hs h => hs ((D.mem_Q_iff_K z s).mpr h)

theorem IsCh.far {z : σ → ℂ} {ρ : ℝ} {ξ : ℂ → σ → ℂ} (h : D.IsCh z ρ ξ) {s : ℂ} (hs : Real.exp ρ < ‖s‖) : D.ql z s ∈ D.Q := by
  have h0 : s ≠ 0 := fun h' => by rw [h', norm_zero] at hs; exact absurd hs (not_lt.mpr (Real.exp_pos ρ).le)
  have h1 := h.reg (Complex.log s) (by rw [Complex.log_re, Real.lt_log_iff_exp_lt (norm_pos_iff.mpr h0)]; exact hs)
  rwa [Complex.exp_log h0] at h1

theorem lm_big {ρ θ : ℝ} {s : ℂ} (hs : Real.exp ρ < Xc θ s) : ρ < (lm θ s).re := by
  have h0 : 0 < Xc θ s := (Real.exp_pos ρ).trans hs
  rw [lm_re, Real.lt_log_iff_exp_lt (norm_pos_iff.mpr (ne_of_X h0))]
  exact hs.trans_le ((le_abs_self _).trans (Xc_le θ s))

/-- the chart on a half plane -/
theorem IsCh.half {z : σ → ℂ} {ρ : ℝ} {ξ : ℂ → σ → ℂ} (h : D.IsCh z ρ ξ) {R : ℝ} (hR : Real.exp ρ ≤ R) (θ : ℝ) :
    D.LiftOn {s | R < Xc θ s} (D.ql z) (fun s => ξ (lm θ s)) := by
  have hR0 : 0 < R := (Real.exp_pos ρ).trans_le hR
  refine ⟨h.cont.comp ((lm_cont θ).mono fun s hs => hR0.trans hs) fun s hs => lm_big (hR.trans_lt hs), fun s hs => ?_⟩
  rw [h.lift _ (lm_big (hR.trans_lt hs)), lm_exp θ (ne_of_X (hR0.trans hs))]

theorem IsCh.halfQ {z : σ → ℂ} {ρ : ℝ} {ξ : ℂ → σ → ℂ} (h : D.IsCh z ρ ξ) {R : ℝ} (hR : Real.exp ρ ≤ R) {θ : ℝ} {s : ℂ} (hs : R < Xc θ s) : D.ql z s ∈ D.Q :=
  h.far (hR.trans_lt (hs.trans_le ((le_abs_self _).trans (Xc_le θ s))))

variable (D)

/-- `f` is the lift over the line at height `y`, normalized at the end in the direction `θ`; `w` compares it with the chart at the other end -/
structure OmF (z : σ → ℂ) (ξ : ℂ → σ → ℂ) (R θ y : ℝ) (w : W) (f : ℂ → σ → ℂ) : Prop where
  lift : D.LiftOn (Ln θ y) (D.ql z) f
  right : ∀ s ∈ Ln θ y, R < Xc θ s → f s = ξ (lm θ s)
  left : ∀ s ∈ Ln θ y, Xc θ s < -R → f s = D.act w (ξ (lm (θ + Real.pi) s))

/-- the monodromy element of the line -/
def Om (z : σ → ℂ) (θ y : ℝ) (w : W) : Prop := ∃ (ρ : ℝ) (ξ : ℂ → σ → ℂ) (R : ℝ) (f : ℂ → σ → ℂ), D.IsCh z ρ ξ ∧ Real.exp ρ ≤ R ∧ D.OmF z ξ R θ y w f

/-- no root on the line -/
def Free (z : σ → ℂ) (θ y : ℝ) : Prop := ∀ s ∈ Ln θ y, D.ql z s ∈ D.Q

variable {D}

theorem mem_left {R θ : ℝ} {s : ℂ} (h : Xc θ s < -R) : R < Xc (θ + Real.pi) s := by rw [Xc_pi]; linarith

/-- change of the chart and of the bound -/
theorem Om.with {z : σ → ℂ} {θ y : ℝ} {w : W} (h : D.Om z θ y w) {ρ : ℝ} {ξ : ℂ → σ → ℂ} (hc : D.IsCh z ρ ξ) {R : ℝ} (hR : Real.exp ρ ≤ R) :
    ∃ f, D.OmF z ξ R θ y w f := by
  obtain ⟨ρ', ξ', R', f, hc', hR', hf⟩ := h
  have hR0 : 0 < R := (Real.exp_pos ρ).trans_le hR
  have hR0' : 0 < R' := (Real.exp_pos ρ').trans_le hR'
  set B := max R R' + 1 with hB
  have hB1 : R < B := by linarith [le_max_left R R']
  have hB2 : R' < B := by linarith [le_max_right R R']
  have agree : ∀ (φ : ℝ) (s : ℂ), B ≤ Xc φ s → ξ (lm φ s) = ξ' (lm φ s) := fun φ s hs =>
    ch_uniq hc hc' _ (max_lt (lm_big (hR.trans_lt (hB1.trans_le hs))) (lm_big (hR'.trans_lt (hB2.trans_le hs))))
  refine ⟨f, hf.lift, fun s hs hsR => ?_, fun s hs hsR => ?_⟩
  · have hconv : Convex ℝ (Ln θ y ∩ {s | R < Xc θ s}) := (Ln_convex θ y).inter (half_convex θ R)
    refine lift_eqE (D := D) hconv.isPreconnected (fun u hu => hc.halfQ hR hu.2) (hf.lift.mono Set.inter_subset_left) ((hc.half hR θ).mono Set.inter_subset_right)
      (u0 := pt θ B y) ⟨Yc_pt _ _ _, by rw [Set.mem_setOf_eq, Xc_pt]; exact hB1⟩ ?_ s ⟨hs, hsR⟩
    rw [hf.right _ (Yc_pt _ _ _) (by rw [Xc_pt]; exact hB2), agree θ _ (by rw [Xc_pt])]
  · have hconv : Convex ℝ (Ln θ y ∩ {s | Xc θ s < -R}) := (Ln_convex θ y).inter (half_convex' θ (-R))
    have hL : D.LiftOn (Ln θ y ∩ {s | Xc θ s < -R}) (D.ql z) (fun s => ξ (lm (θ + Real.pi) s)) := (hc.half hR (θ + Real.pi)).mono fun u hu => mem_left hu.2
    refine lift_eqE (D := D) hconv.isPreconnected (fun u hu => hc.halfQ hR (mem_left hu.2)) (hf.lift.mono Set.inter_subset_left) (hL.act w)
      (u0 := pt θ (-B) y) ⟨Yc_pt _ _ _, by rw [Set.mem_setOf_eq, Xc_pt]; linarith⟩ ?_ s ⟨hs, hsR⟩
    rw [hf.left _ (Yc_pt _ _ _) (by rw [Xc_pt]; linarith), agree (θ + Real.pi) _ (by rw [Xc_pi, Xc_pt]; linarith)]

theorem Om.uniq {z : σ → ℂ} {θ y : ℝ} {w w' : W} (h : D.Om z θ y w) (h' : D.Om z θ y w') (hF : D.Free z θ y) : w = w' := by
  obtain ⟨ρ, ξ, R, f, hc, hR, hf⟩ := h
  obtain ⟨f', hf'⟩ := h'.with hc hR
  have hR0 : 0 < R := (Real.exp_pos ρ).trans_le hR
  have h1 := lift_eqE (D := D) (Ln_convex θ y).isPreconnected hF hf.lift hf'.lift (u0 := pt θ (R + 1) y) (Yc_pt _ _ _) (by
    rw [hf.right _ (Yc_pt _ _ _) (by rw [Xc_pt]; linarith), hf'.right _ (Yc_pt _ _ _) (by rw [Xc_pt]; linarith)])
  have hs : pt θ (-(R + 1)) y ∈ Ln θ y := Yc_pt _ _ _
  have h2 := h1 _ hs
  have hX : Xc θ (pt θ (-(R + 1)) y) < -R := by rw [Xc_pt]; linarith
  rw [hf.left _ hs hX, hf'.left _ hs hX] at h2
  exact reg_unique (hF _ hs) ((hc.half hR (θ + Real.pi)).2 _ (mem_left hX)) h2

/-- the lift over a strip without roots -/
theorem strip_lift {z : σ → ℂ} {ρ : ℝ} {ξ : ℂ → σ → ℂ} (hc : D.IsCh z ρ ξ) {R : ℝ} (hR : Real.exp ρ ≤ R) {θ : ℝ} {Ω : Set ℂ} (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω)
    (hQ : ∀ s ∈ Ω, D.ql z s ∈ D.Q) (hne : ∃ s ∈ Ω, R < Xc θ s) : ∃ f, D.LiftOn Ω (D.ql z) f ∧ ∀ s ∈ Ω, R < Xc θ s → f s = ξ (lm θ s) := by
  obtain ⟨s0, h0, h1⟩ := hne
  obtain ⟨f, hf, hf0⟩ := D.exists_liftE hΩ hΩo (D.ql_cont z).continuousOn hQ h0 ((hc.half hR θ).2 s0 h1)
  exact ⟨f, hf, fun s hs hsR => lift_eqE (D := D) (hΩ.inter (half_convex θ R)).isPreconnected (fun u hu => hQ u hu.1) (hf.mono Set.inter_subset_left)
    ((hc.half hR θ).mono Set.inter_subset_right) ⟨h0, h1⟩ hf0 s ⟨hs, hsR⟩⟩

theorem Om_strip (z : σ → ℂ) {θ a b : ℝ} (hab : a < b) (hQ : ∀ s, a < Yc θ s → Yc θ s < b → D.ql z s ∈ D.Q) : ∃ w, ∀ y, a < y → y < b → D.Om z θ y w := by
  obtain ⟨ρ, ξ, hξ, -⟩ := D.inftyU z
  have hc := hξ z (Metric.mem_ball_self one_pos)
  have hR0 := Real.exp_pos ρ
  let Ω : Set ℂ := {s | a < Yc θ s} ∩ {s | Yc θ s < b}
  have hΩ : Convex ℝ Ω := (up_convex θ a).inter (down_convex θ b)
  have hm : a < (a + b) / 2 ∧ (a + b) / 2 < b := by constructor <;> linarith
  have hQ' : ∀ s ∈ Ω, D.ql z s ∈ D.Q := fun s hs => hQ s hs.1 hs.2
  have mem : ∀ x y, a < y → y < b → pt θ x y ∈ Ω := fun x y h1 h2 => ⟨by rw [Set.mem_setOf_eq, Yc_pt]; exact h1, by rw [Set.mem_setOf_eq, Yc_pt]; exact h2⟩
  obtain ⟨f, hf, hf1⟩ := strip_lift hc le_rfl (θ := θ) hΩ ((up_open θ a).inter (down_open θ b)) hQ' ⟨pt θ (Real.exp ρ + 1) ((a + b) / 2), mem _ _ hm.1 hm.2, by rw [Xc_pt]; linarith⟩
  obtain ⟨w, hw⟩ := D.lift_uniqueE (hΩ.inter (half_convex' θ (-Real.exp ρ))).isPreconnected ⟨pt θ (-(Real.exp ρ + 1)) ((a + b) / 2), mem _ _ hm.1 hm.2, by rw [Set.mem_setOf_eq, Xc_pt]; linarith⟩
    (fun u hu => hQ' u hu.1) ((hc.half le_rfl (θ + Real.pi)).mono fun u hu => mem_left hu.2) (hf.mono Set.inter_subset_left)
  refine ⟨w, fun y h1 h2 => ⟨ρ, ξ z, _, f, hc, le_rfl, ⟨hf.mono fun s hs => ?_, fun s hs => hf1 s ?_, fun s hs hsR => hw s ⟨?_, hsR⟩⟩⟩⟩
  all_goals
    have hs : Yc θ s = y := hs
    exact ⟨by rw [Set.mem_setOf_eq, hs]; exact h1, by rw [Set.mem_setOf_eq, hs]; exact h2⟩

theorem Om_bot {z : σ → ℂ} {ρ : ℝ} {ξ : ℂ → σ → ℂ} (hc : D.IsCh z ρ ξ) {θ y : ℝ} (hy : y < -Real.exp ρ) : D.Om z θ y D.c⁻¹ := by
  have hR0 := Real.exp_pos ρ
  have hpi := Real.pi_pos
  have dn : ∀ s ∈ Ln θ y, Real.exp ρ < Xc (θ - Real.pi / 2) s := fun s hs => by rw [Xc_down]; have hs : Yc θ s = y := hs; rw [hs]; linarith
  refine ⟨ρ, ξ, _, _, hc, le_rfl, ⟨(hc.half le_rfl (θ - Real.pi / 2)).mono dn, fun s hs h1 => ?_, fun s hs h1 => ?_⟩⟩
  · beta_reduce; rw [lm_eq (by rw [abs_lt]; constructor <;> linarith) (hR0.trans (dn s hs)) (hR0.trans h1)]
  · have h2 : Real.exp ρ < Xc (θ - Real.pi) s := by
      have := mem_left h1
      have e : θ + Real.pi = (θ - Real.pi) + 2 * Real.pi := by ring
      simp only [Xc] at this ⊢; rwa [e, Real.cos_add_two_pi, Real.sin_add_two_pi] at this
    beta_reduce
    rw [lm_turn θ (hR0.trans h2), hc.per _ (lm_big h2), act_inv_act, lm_eq (by rw [abs_lt]; constructor <;> linarith) (hR0.trans (dn s hs)) (hR0.trans h2)]

/-- the charts as lifts on products -/
theorem half_prod {A : Set (σ → ℂ)} {ρ R : ℝ} {ξ : (σ → ℂ) → ℂ → σ → ℂ} (hR : Real.exp ρ ≤ R) (h1 : ∀ z ∈ A, D.IsCh z ρ (ξ z))
    (hc : ContinuousOn (fun x : (σ → ℂ) × ℂ => ξ x.1 x.2) (A ×ˢ {w : ℂ | ρ < w.re})) (φ : ℝ) :
    D.LiftOn (A ×ˢ {s | R < Xc φ s}) (fun x => D.ql x.1 x.2) (fun x => ξ x.1 (lm φ x.2)) := by
  have hR0 : 0 < R := (Real.exp_pos ρ).trans_le hR
  constructor
  · have e0 : ContinuousOn (lm φ) {s | R < Xc φ s} := (lm_cont φ).mono fun s hs => hR0.trans hs
    have e1 : ContinuousOn (fun x : (σ → ℂ) × ℂ => lm φ x.2) (A ×ˢ {s | R < Xc φ s}) := ContinuousOn.comp e0 continuousOn_snd fun x hx => hx.2
    have e2 : ContinuousOn (fun x : (σ → ℂ) × ℂ => (x.1, lm φ x.2)) (A ×ˢ {s | R < Xc φ s}) := continuousOn_fst.prodMk e1
    have e3 : Set.MapsTo (fun x : (σ → ℂ) × ℂ => (x.1, lm φ x.2)) (A ×ˢ {s | R < Xc φ s}) (A ×ˢ {w : ℂ | ρ < w.re}) := fun x hx => ⟨hx.1, lm_big (hR.trans_lt hx.2)⟩
    exact ContinuousOn.comp hc e2 e3
  · intro x hx; exact ((h1 x.1 hx.1).half hR φ).2 x.2 hx.2

theorem tube_Q {z0 : σ → ℂ} {K : Set ℂ} (hK : IsCompact K) (h : ∀ s ∈ K, D.ql z0 s ∈ D.Q) : ∃ δ > 0, ∀ z ∈ Metric.ball z0 δ, ∀ s ∈ K, D.ql z s ∈ D.Q := by
  have hg : Continuous fun x : (σ → ℂ) × ℂ => D.ql x.1 x.2 := by unfold ql; fun_prop
  have h1 : ∀ s ∈ K, ∀ᶠ x : (σ → ℂ) × ℂ in 𝓝 (z0, s), D.ql x.1 x.2 ∈ D.Q := fun s hs =>
    hg.continuousAt.eventually_mem (D.isOpen_Q.mem_nhds (h s hs))
  have h2 := hK.eventually_forall_of_forall_eventually (P := fun z s => D.ql z s ∈ D.Q) h1
  exact Metric.eventually_nhds_iff_ball.mp h2

/-- the element is locally constant in the base point -/
theorem Om_near {z0 : σ → ℂ} {θ y : ℝ} (h : D.Free z0 θ y) : ∃ w, ∀ᶠ z in 𝓝 z0, D.Free z θ y ∧ D.Om z θ y w := by
  obtain ⟨ρ, ξ, hξ, hξc⟩ := D.inftyU z0
  have hR0 := Real.exp_pos ρ
  set R := Real.exp ρ with hRdef
  obtain ⟨ε, hε, hgap⟩ := gap ((roots_fin (D := D) z0).image (Yc θ)) (y := y) (by rintro ⟨s, hs, hsy⟩; exact hs (h s hsy))
  let K : Set ℂ := {s | |Yc θ s - y| ≤ ε} ∩ Metric.closedBall 0 (R + 1)
  have hK : IsCompact K := (isCompact_closedBall 0 (R + 1)).inter_left (isClosed_le ((Yc_cont θ).sub continuous_const).abs continuous_const)
  have hKc : Continuous fun x : (σ → ℂ) × ℂ => D.ql x.1 x.2 := by unfold ql; fun_prop
  obtain ⟨δ, hδ, hδK⟩ := tube_Q (D := D) (z0 := z0) hK (fun s hs => by
    by_contra hcon
    exact absurd (hgap _ ⟨s, hcon, rfl⟩) (not_lt.mpr hs.1))
  let δ' := min δ 1
  have hδ' : 0 < δ' := lt_min hδ one_pos
  have ball1 : ∀ z ∈ Metric.ball z0 δ', z ∈ Metric.ball z0 1 := fun z hz => Metric.ball_subset_ball (min_le_right _ _) hz
  let S : Set ℂ := {s | y - ε < Yc θ s} ∩ {s | Yc θ s < y + ε}
  have hS : Convex ℝ S := (up_convex θ _).inter (down_convex θ _)
  have hSo : IsOpen S := (up_open θ _).inter (down_open θ _)
  have hQ : ∀ z ∈ Metric.ball z0 δ', ∀ s ∈ S, D.ql z s ∈ D.Q := by
    intro z hz s hs
    by_cases hsR : ‖s‖ ≤ R + 1
    · have h1 : |Yc θ s - y| ≤ ε := by
        have h2 : y - ε < Yc θ s := hs.1
        have h3 : Yc θ s < y + ε := hs.2
        rw [abs_le]; constructor <;> linarith
      have h4 : s ∈ K := ⟨h1, mem_closedBall_zero_iff.mpr hsR⟩
      exact hδK z (Metric.ball_subset_ball (min_le_left _ _) hz) s h4
    · exact (hξ z (ball1 z hz)).far (by push Not at hsR; linarith)
  let 𝒯 : Set ((σ → ℂ) × ℂ) := Metric.ball z0 δ' ×ˢ S
  have h𝒯 : Convex ℝ 𝒯 := (convex_ball z0 δ').prod hS
  have h𝒯o : IsOpen 𝒯 := Metric.isOpen_ball.prod hSo
  have hz0 : z0 ∈ Metric.ball z0 δ' := Metric.mem_ball_self hδ'
  have memS : ∀ x, pt θ x y ∈ S := fun x => ⟨by rw [Set.mem_setOf_eq, Yc_pt]; linarith, by rw [Set.mem_setOf_eq, Yc_pt]; linarith⟩
  -- the charts as lifts on products
  have half : ∀ φ : ℝ, D.LiftOn (Metric.ball z0 δ' ×ˢ {s | R < Xc φ s}) (fun x => D.ql x.1 x.2) (fun x => ξ x.1 (lm φ x.2)) := fun φ =>
    half_prod (D := D) (A := Metric.ball z0 δ') le_rfl (fun z hz => hξ z (ball1 z hz)) (hξc.mono (Set.prod_mono_left fun z hz => ball1 z hz)) φ
  obtain ⟨f, hf, hf0⟩ := D.exists_liftE h𝒯 h𝒯o hKc.continuousOn (fun x hx => hQ x.1 hx.1 x.2 hx.2) (u0 := (z0, pt θ (R + 1) y)) ⟨hz0, memS _⟩
    (x0 := ξ z0 (lm θ (pt θ (R + 1) y))) ((half θ).2 (z0, pt θ (R + 1) y) ⟨hz0, by rw [Set.mem_setOf_eq, Xc_pt]; linarith⟩)
  have hr := lift_eqE (D := D) (Ω := Metric.ball z0 δ' ×ˢ (S ∩ {s | R < Xc θ s})) ((convex_ball z0 δ').prod (hS.inter (half_convex θ R))).isPreconnected
    (fun x hx => hQ x.1 hx.1 x.2 hx.2.1) (hf.mono fun x hx => ⟨hx.1, hx.2.1⟩) ((half θ).mono fun x hx => ⟨hx.1, hx.2.2⟩)
    (u0 := (z0, pt θ (R + 1) y)) ⟨hz0, memS _, by rw [Set.mem_setOf_eq, Xc_pt]; linarith⟩ hf0
  obtain ⟨w, hw⟩ := D.lift_uniqueE (Ω := Metric.ball z0 δ' ×ˢ (S ∩ {s | Xc θ s < -R})) ((convex_ball z0 δ').prod (hS.inter (half_convex' θ (-R)))).isPreconnected
    ⟨(z0, pt θ (-(R + 1)) y), hz0, memS _, by rw [Set.mem_setOf_eq, Xc_pt]; linarith⟩ (fun x hx => hQ x.1 hx.1 x.2 hx.2.1)
    ((half (θ + Real.pi)).mono fun x hx => ⟨hx.1, mem_left hx.2.2⟩) (hf.mono fun x hx => ⟨hx.1, hx.2.1⟩)
  refine ⟨w, ?_⟩
  filter_upwards [Metric.ball_mem_nhds z0 hδ'] with z hz
  have hLS : ∀ s ∈ Ln θ y, s ∈ S := fun s hs => by
    have hs : Yc θ s = y := hs
    exact ⟨by rw [Set.mem_setOf_eq, hs]; linarith, by rw [Set.mem_setOf_eq, hs]; linarith⟩
  refine ⟨fun s hs => hQ z hz s (hLS s hs), ρ, ξ z, R, fun s => f (z, s), hξ z (ball1 z hz), le_rfl, ⟨⟨?_, fun s hs => hf.2 (z, s) ⟨hz, hLS s hs⟩⟩, fun s hs h1 => hr (z, s) ⟨hz, hLS s hs, h1⟩,
    fun s hs h1 => hw (z, s) ⟨hz, hLS s hs, h1⟩⟩⟩
  exact hf.1.comp (continuousOn_const.prodMk continuousOn_id) fun s hs => ⟨hz, hLS s hs⟩

end CDat

end NCL.CRG

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder

namespace NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

/-- the point of the line `Y_θ = y` at the height `t` in the direction `θ'` -/
noncomputable def ip (θ θ' y t : ℝ) : ℂ := pt θ' ((y - Real.cos (θ' - θ) * t) / Real.sin (θ' - θ)) t

theorem ip_Y' (θ θ' y t : ℝ) : Yc θ' (ip θ θ' y t) = t := Yc_pt _ _ _

theorem ip_Y {θ θ' : ℝ} (h : 0 < Real.sin (θ' - θ)) (y t : ℝ) : Yc θ (ip θ θ' y t) = y := by
  rw [Yc_change θ θ', ip, Xc_pt, Yc_pt]; field_simp; ring

theorem Ypt {θ θ' : ℝ} (x t : ℝ) : Yc θ (pt θ' x t) = Real.sin (θ' - θ) * x + Real.cos (θ' - θ) * t := by
  rw [Yc_change θ θ', Xc_pt, Yc_pt]

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace CDat

open Rp

variable {W : Type} [Group W] [Fintype W] {D : CDat σ W}

theorem IsCh.half0 {z : σ → ℂ} {ρ : ℝ} {ξ : ℂ → σ → ℂ} (h : D.IsCh z ρ ξ) (θ : ℝ) :
    D.LiftOn {s | Real.exp ρ < Xc θ s} (D.ql z) (fun s => ξ (lm θ s)) := h.half le_rfl θ

/-- the roots in the band lie above the line -/
theorem kap_above {z : σ → ℂ} {ρ : ℝ} {ξ : ℂ → σ → ℂ} (hc : D.IsCh z ρ ξ) {θ θ' y a b : ℝ} (hs : 0 < Real.sin (θ' - θ)) {wA : W} {fA : ℂ → σ → ℂ}
    (hA : D.OmF z ξ (Real.exp ρ) θ y wA fA) (hFA : D.Free z θ y)
    (hroot : ∀ s, D.ql z s ∉ D.Q → a < Yc θ' s → Yc θ' s < b → y < Yc θ s) {t1 t2 : ℝ} (a1 : a < t1) (b1 : t1 < b) (a2 : a < t2) (b2 : t2 < b)
    {w1 w2 : W} {φ1 φ2 : ℂ → σ → ℂ} (h1 : D.OmF z ξ (Real.exp ρ) θ' t1 w1 φ1) (h2 : D.OmF z ξ (Real.exp ρ) θ' t2 w2 φ2)
    {k1 k2 : W} (e1 : fA (ip θ θ' y t1) = D.act k1 (φ1 (ip θ θ' y t1))) (e2 : fA (ip θ θ' y t2) = D.act k2 (φ2 (ip θ θ' y t2))) : k2 = k1 * (w1 * w2⁻¹) := by
  have hR0 := Real.exp_pos ρ
  set R := Real.exp ρ
  obtain ⟨ε, hε, hgap⟩ := gap ((roots_fin (D := D) z).image (Yc θ)) (y := y) (by rintro ⟨s, hs, hsy⟩; exact hs (hFA s hsy))
  let G : Set ℂ := {s | Yc θ s < y + ε} ∩ ({s | a < Yc θ' s} ∩ {s | Yc θ' s < b})
  have hG : Convex ℝ G := (down_convex θ _).inter ((up_convex θ' a).inter (down_convex θ' b))
  have hGo : IsOpen G := (down_open θ _).inter ((up_open θ' a).inter (down_open θ' b))
  have hGQ : ∀ s ∈ G, D.ql z s ∈ D.Q := by
    intro s hs
    by_contra hcon
    have g1 := hroot s hcon hs.2.1 hs.2.2
    have g2 := hgap _ ⟨s, hcon, rfl⟩
    have g3 : Yc θ s < y + ε := hs.1
    rw [abs_of_pos (by linarith)] at g2; linarith
  -- far points
  obtain ⟨X, hX, hX1, hX2⟩ : ∃ X : ℝ, R < X ∧ -Real.sin (θ' - θ) * X + Real.cos (θ' - θ) * t1 < y ∧ -Real.sin (θ' - θ) * X + Real.cos (θ' - θ) * t2 < y := by
    have q1 := abs_nonneg ((Real.cos (θ' - θ) * t1 - y) / Real.sin (θ' - θ))
    have q2 := abs_nonneg ((Real.cos (θ' - θ) * t2 - y) / Real.sin (θ' - θ))
    refine ⟨R + 1 + |(Real.cos (θ' - θ) * t1 - y) / Real.sin (θ' - θ)| + |(Real.cos (θ' - θ) * t2 - y) / Real.sin (θ' - θ)|, by linarith, ?_, ?_⟩
    · have := le_abs_self ((Real.cos (θ' - θ) * t1 - y) / Real.sin (θ' - θ))
      have h3 := abs_nonneg ((Real.cos (θ' - θ) * t2 - y) / Real.sin (θ' - θ))
      have h4 : (Real.cos (θ' - θ) * t1 - y) / Real.sin (θ' - θ) < R + 1 + |(Real.cos (θ' - θ) * t1 - y) / Real.sin (θ' - θ)| + |(Real.cos (θ' - θ) * t2 - y) / Real.sin (θ' - θ)| := by linarith
      rw [div_lt_iff₀ hs] at h4; linarith
    · have := le_abs_self ((Real.cos (θ' - θ) * t2 - y) / Real.sin (θ' - θ))
      have h3 := abs_nonneg ((Real.cos (θ' - θ) * t1 - y) / Real.sin (θ' - θ))
      have h4 : (Real.cos (θ' - θ) * t2 - y) / Real.sin (θ' - θ) < R + 1 + |(Real.cos (θ' - θ) * t1 - y) / Real.sin (θ' - θ)| + |(Real.cos (θ' - θ) * t2 - y) / Real.sin (θ' - θ)| := by linarith
      rw [div_lt_iff₀ hs] at h4; linarith
  have far : ∀ t, a < t → t < b → -Real.sin (θ' - θ) * X + Real.cos (θ' - θ) * t < y → pt θ' (-X) t ∈ G := fun t i1 i2 i3 =>
    ⟨by rw [Set.mem_setOf_eq, Ypt]; linarith, by rw [Set.mem_setOf_eq, Yc_pt]; exact i1, by rw [Set.mem_setOf_eq, Yc_pt]; exact i2⟩
  have farX : ∀ t, Xc θ' (pt θ' (-X) t) < -R := fun t => by rw [Xc_pt]; linarith
  have hL : D.LiftOn (G ∩ {s | Xc θ' s < -R}) (D.ql z) (fun s => ξ (lm (θ' + Real.pi) s)) := (hc.half0 (θ' + Real.pi)).mono fun u hu => mem_left hu.2
  obtain ⟨g, hg, hg0⟩ := D.exists_liftE hG hGo (D.ql_cont z).continuousOn hGQ (far t1 a1 b1 hX1) (hL.2 _ ⟨far t1 a1 b1 hX1, farX t1⟩)
  have hgL := lift_eqE (D := D) (hG.inter (half_convex' θ' (-R))).isPreconnected (fun u hu => hGQ u hu.1) (hg.mono Set.inter_subset_left) hL ⟨far t1 a1 b1 hX1, farX t1⟩ hg0
  have ipG : ∀ t, a < t → t < b → ip θ θ' y t ∈ G := fun t i1 i2 => ⟨by rw [Set.mem_setOf_eq, ip_Y hs]; linarith, by rw [Set.mem_setOf_eq, ip_Y']; exact i1, by rw [Set.mem_setOf_eq, ip_Y']; exact i2⟩
  have line : ∀ t, a < t → t < b → -Real.sin (θ' - θ) * X + Real.cos (θ' - θ) * t < y → ∀ (w : W) (φ : ℂ → σ → ℂ), D.OmF z ξ R θ' t w φ → φ (ip θ θ' y t) = D.act w (g (ip θ θ' y t)) := by
    intro t i1 i2 i3 w φ h
    refine lift_eqE (D := D) ((Ln_convex θ' t).inter hG).isPreconnected (fun u hu => hGQ u hu.2) (h.lift.mono Set.inter_subset_left) ((hg.mono Set.inter_subset_right).act w)
      (u0 := pt θ' (-X) t) ⟨Yc_pt _ _ _, far t i1 i2 i3⟩ ?_ _ ⟨ip_Y' _ _ _ _, ipG t i1 i2⟩
    rw [h.left _ (Yc_pt _ _ _) (farX t), ← hgL _ ⟨far t i1 i2 i3, farX t⟩]
  let S : Set ℂ := Ln θ y ∩ G
  have hS : Convex ℝ S := (Ln_convex θ y).inter hG
  have ipS : ∀ t, a < t → t < b → ip θ θ' y t ∈ S := fun t i1 i2 => ⟨ip_Y hs _ _, ipG t i1 i2⟩
  obtain ⟨u, hu⟩ := D.lift_uniqueE hS.isPreconnected ⟨_, ipS t1 a1 b1⟩ (fun s hs => hGQ s hs.2) (hg.mono Set.inter_subset_right) (hA.lift.mono Set.inter_subset_left)
  have key : ∀ t, a < t → t < b → -Real.sin (θ' - θ) * X + Real.cos (θ' - θ) * t < y → ∀ (w k : W) (φ : ℂ → σ → ℂ), D.OmF z ξ R θ' t w φ →
      fA (ip θ θ' y t) = D.act k (φ (ip θ θ' y t)) → u = k * w := by
    intro t i1 i2 i3 w k φ h he
    rw [hu _ (ipS t i1 i2), line t i1 i2 i3 w φ h, ← act_mul] at he
    exact reg_unique (hGQ _ (ipG t i1 i2)) (hg.2 _ (ipG t i1 i2)) he
  have r1 := key t1 a1 b1 hX1 w1 k1 φ1 h1 e1
  have r2 := key t2 a2 b2 hX2 w2 k2 φ2 h2 e2
  rw [← mul_assoc, ← r1, r2]; group

/-- the roots in the band lie below the line -/
theorem kap_below {z : σ → ℂ} {ρ : ℝ} {ξ : ℂ → σ → ℂ} (hc : D.IsCh z ρ ξ) {θ θ' y a b : ℝ} (hs : 0 < Real.sin (θ' - θ)) {wA : W} {fA : ℂ → σ → ℂ}
    (hA : D.OmF z ξ (Real.exp ρ) θ y wA fA) (hFA : D.Free z θ y)
    (hroot : ∀ s, D.ql z s ∉ D.Q → a < Yc θ' s → Yc θ' s < b → Yc θ s < y) {t1 t2 : ℝ} (a1 : a < t1) (b1 : t1 < b) (a2 : a < t2) (b2 : t2 < b)
    {w1 w2 : W} {φ1 φ2 : ℂ → σ → ℂ} (h1 : D.OmF z ξ (Real.exp ρ) θ' t1 w1 φ1) (h2 : D.OmF z ξ (Real.exp ρ) θ' t2 w2 φ2)
    {k1 k2 : W} (e1 : fA (ip θ θ' y t1) = D.act k1 (φ1 (ip θ θ' y t1))) (e2 : fA (ip θ θ' y t2) = D.act k2 (φ2 (ip θ θ' y t2))) : k2 = k1 := by
  have hR0 := Real.exp_pos ρ
  set R := Real.exp ρ
  obtain ⟨ε, hε, hgap⟩ := gap ((roots_fin (D := D) z).image (Yc θ)) (y := y) (by rintro ⟨s, hs, hsy⟩; exact hs (hFA s hsy))
  let G : Set ℂ := {s | y - ε < Yc θ s} ∩ ({s | a < Yc θ' s} ∩ {s | Yc θ' s < b})
  have hG : Convex ℝ G := (up_convex θ _).inter ((up_convex θ' a).inter (down_convex θ' b))
  have hGo : IsOpen G := (up_open θ _).inter ((up_open θ' a).inter (down_open θ' b))
  have hGQ : ∀ s ∈ G, D.ql z s ∈ D.Q := by
    intro s hs
    by_contra hcon
    have g1 := hroot s hcon hs.2.1 hs.2.2
    have g2 := hgap _ ⟨s, hcon, rfl⟩
    have g3 : y - ε < Yc θ s := hs.1
    rw [abs_of_neg (by linarith)] at g2; linarith
  obtain ⟨X, hX, hX1, hX2⟩ : ∃ X : ℝ, R < X ∧ y < Real.sin (θ' - θ) * X + Real.cos (θ' - θ) * t1 ∧ y < Real.sin (θ' - θ) * X + Real.cos (θ' - θ) * t2 := by
    have q1 := abs_nonneg ((y - Real.cos (θ' - θ) * t1) / Real.sin (θ' - θ))
    have q2 := abs_nonneg ((y - Real.cos (θ' - θ) * t2) / Real.sin (θ' - θ))
    refine ⟨R + 1 + |(y - Real.cos (θ' - θ) * t1) / Real.sin (θ' - θ)| + |(y - Real.cos (θ' - θ) * t2) / Real.sin (θ' - θ)|, by linarith, ?_, ?_⟩
    · have := le_abs_self ((y - Real.cos (θ' - θ) * t1) / Real.sin (θ' - θ))
      have h4 : (y - Real.cos (θ' - θ) * t1) / Real.sin (θ' - θ) < R + 1 + |(y - Real.cos (θ' - θ) * t1) / Real.sin (θ' - θ)| + |(y - Real.cos (θ' - θ) * t2) / Real.sin (θ' - θ)| := by linarith
      rw [div_lt_iff₀ hs] at h4; linarith
    · have := le_abs_self ((y - Real.cos (θ' - θ) * t2) / Real.sin (θ' - θ))
      have h4 : (y - Real.cos (θ' - θ) * t2) / Real.sin (θ' - θ) < R + 1 + |(y - Real.cos (θ' - θ) * t1) / Real.sin (θ' - θ)| + |(y - Real.cos (θ' - θ) * t2) / Real.sin (θ' - θ)| := by linarith
      rw [div_lt_iff₀ hs] at h4; linarith
  have far : ∀ t, a < t → t < b → y < Real.sin (θ' - θ) * X + Real.cos (θ' - θ) * t → pt θ' X t ∈ G := fun t i1 i2 i3 =>
    ⟨by rw [Set.mem_setOf_eq, Ypt]; linarith, by rw [Set.mem_setOf_eq, Yc_pt]; exact i1, by rw [Set.mem_setOf_eq, Yc_pt]; exact i2⟩
  have farX : ∀ t, R < Xc θ' (pt θ' X t) := fun t => by rw [Xc_pt]; linarith
  have hL : D.LiftOn (G ∩ {s | R < Xc θ' s}) (D.ql z) (fun s => ξ (lm θ' s)) := (hc.half0 θ').mono fun u hu => hu.2
  obtain ⟨g, hg, hg0⟩ := D.exists_liftE hG hGo (D.ql_cont z).continuousOn hGQ (far t1 a1 b1 hX1) (hL.2 _ ⟨far t1 a1 b1 hX1, farX t1⟩)
  have hgL := lift_eqE (D := D) (hG.inter (half_convex θ' R)).isPreconnected (fun u hu => hGQ u hu.1) (hg.mono Set.inter_subset_left) hL ⟨far t1 a1 b1 hX1, farX t1⟩ hg0
  have ipG : ∀ t, a < t → t < b → ip θ θ' y t ∈ G := fun t i1 i2 => ⟨by rw [Set.mem_setOf_eq, ip_Y hs]; linarith, by rw [Set.mem_setOf_eq, ip_Y']; exact i1, by rw [Set.mem_setOf_eq, ip_Y']; exact i2⟩
  have line : ∀ t, a < t → t < b → y < Real.sin (θ' - θ) * X + Real.cos (θ' - θ) * t → ∀ (w : W) (φ : ℂ → σ → ℂ), D.OmF z ξ R θ' t w φ → φ (ip θ θ' y t) = g (ip θ θ' y t) := by
    intro t i1 i2 i3 w φ h
    refine lift_eqE (D := D) ((Ln_convex θ' t).inter hG).isPreconnected (fun u hu => hGQ u hu.2) (h.lift.mono Set.inter_subset_left) (hg.mono Set.inter_subset_right)
      (u0 := pt θ' X t) ⟨Yc_pt _ _ _, far t i1 i2 i3⟩ ?_ _ ⟨ip_Y' _ _ _ _, ipG t i1 i2⟩
    rw [h.right _ (Yc_pt _ _ _) (farX t), ← hgL _ ⟨far t i1 i2 i3, farX t⟩]
  let S : Set ℂ := Ln θ y ∩ G
  have hS : Convex ℝ S := (Ln_convex θ y).inter hG
  have ipS : ∀ t, a < t → t < b → ip θ θ' y t ∈ S := fun t i1 i2 => ⟨ip_Y hs _ _, ipG t i1 i2⟩
  obtain ⟨u, hu⟩ := D.lift_uniqueE hS.isPreconnected ⟨_, ipS t1 a1 b1⟩ (fun s hs => hGQ s hs.2) (hg.mono Set.inter_subset_right) (hA.lift.mono Set.inter_subset_left)
  have key : ∀ t, a < t → t < b → y < Real.sin (θ' - θ) * X + Real.cos (θ' - θ) * t → ∀ (w k : W) (φ : ℂ → σ → ℂ), D.OmF z ξ R θ' t w φ →
      fA (ip θ θ' y t) = D.act k (φ (ip θ θ' y t)) → u = k := by
    intro t i1 i2 i3 w k φ h he
    rw [hu _ (ipS t i1 i2), line t i1 i2 i3 w φ h] at he
    exact reg_unique (hGQ _ (ipG t i1 i2)) (hg.2 _ (ipG t i1 i2)) he
  rw [← key t1 a1 b1 hX1 w1 k1 φ1 h1 e1, ← key t2 a2 b2 hX2 w2 k2 φ2 h2 e2]

/-- far below in the direction `θ'` the comparison is trivial -/
theorem kap_bot {z : σ → ℂ} {ρ : ℝ} {ξ : ℂ → σ → ℂ} (hc : D.IsCh z ρ ξ) {θ θ' y : ℝ} (h0 : θ < θ') (h1 : θ' < θ + Real.pi) {wA : W} {fA : ℂ → σ → ℂ}
    (hA : D.OmF z ξ (Real.exp ρ) θ y wA fA) {t : ℝ} (ht : t < -Real.exp ρ) {w k : W} {φ : ℂ → σ → ℂ} (h : D.OmF z ξ (Real.exp ρ) θ' t w φ)
    (e : fA (ip θ θ' y t) = D.act k (φ (ip θ θ' y t))) : k = 1 := by
  have hR0 := Real.exp_pos ρ
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin (θ' - θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  set R := Real.exp ρ
  have hH := hc.half0 (θ' - Real.pi / 2)
  have mem : ∀ s, Yc θ' s < -R → R < Xc (θ' - Real.pi / 2) s := fun s hs => by rw [Xc_down]; linarith
  have f1 : ∀ s ∈ Ln θ y ∩ {s | Yc θ' s < -R}, fA s = ξ (lm (θ' - Real.pi / 2) s) := by
    let x : ℝ := R + 1 + |(R + Real.cos (θ' - θ) * y) / Real.sin (θ' - θ)|
    have hx : R < x := by have := abs_nonneg ((R + Real.cos (θ' - θ) * y) / Real.sin (θ' - θ)); simp only [x]; linarith
    have hx1 : Yc θ' (pt θ x y) < -R := by
      rw [Ypt, ← neg_sub θ' θ, Real.sin_neg, Real.cos_neg]
      have := le_abs_self ((R + Real.cos (θ' - θ) * y) / Real.sin (θ' - θ))
      have h4 : (R + Real.cos (θ' - θ) * y) / Real.sin (θ' - θ) < x := by simp only [x]; linarith
      rw [div_lt_iff₀ hs] at h4; linarith
    refine lift_eqE (D := D) ((Ln_convex θ y).inter (down_convex θ' (-R))).isPreconnected (fun u hu => hc.halfQ le_rfl (mem u hu.2)) (hA.lift.mono Set.inter_subset_left)
      (hH.mono fun u (hu : u ∈ Ln θ y ∩ {s | Yc θ' s < -R}) => mem u hu.2) (u0 := pt θ x y) ⟨Yc_pt _ _ _, hx1⟩ ?_
    rw [hA.right _ (Yc_pt _ _ _) (by rw [Xc_pt]; exact hx), lm_eq (by rw [abs_lt]; constructor <;> linarith) (by rw [Xc_pt]; linarith) (hR0.trans (mem _ hx1))]
  have f2 : ∀ s ∈ Ln θ' t, φ s = ξ (lm (θ' - Real.pi / 2) s) := by
    have m2 : ∀ s ∈ Ln θ' t, R < Xc (θ' - Real.pi / 2) s := fun s hs => mem s (by have hs : Yc θ' s = t := hs; rw [hs]; exact ht)
    refine lift_eqE (D := D) (Ln_convex θ' t).isPreconnected (fun u hu => hc.halfQ le_rfl (m2 u hu)) h.lift (hH.mono fun u hu => m2 u hu) (u0 := pt θ' (R + 1) t) (Yc_pt _ _ _) ?_
    rw [h.right _ (Yc_pt _ _ _) (by rw [Xc_pt]; linarith), lm_eq (by rw [abs_lt]; constructor <;> linarith) (by rw [Xc_pt]; linarith) (hR0.trans (m2 _ (Yc_pt _ _ _)))]
  have hm : Yc θ' (ip θ θ' y t) < -R := by rw [ip_Y']; exact ht
  rw [f1 _ ⟨ip_Y hs _ _, hm⟩, f2 _ (ip_Y' _ _ _ _)] at e
  refine (reg_unique (hc.halfQ le_rfl (mem _ hm)) (hH.2 _ (mem _ hm)) (w := 1) (w' := k) ?_).symm
  rw [act_one]; exact e

/-- far above in the direction `θ'` the comparison is the element of the line -/
theorem kap_top {z : σ → ℂ} {ρ : ℝ} {ξ : ℂ → σ → ℂ} (hc : D.IsCh z ρ ξ) {θ θ' y : ℝ} (h0 : θ < θ') (h1 : θ' < θ + Real.pi) {wA : W} {fA : ℂ → σ → ℂ}
    (hA : D.OmF z ξ (Real.exp ρ) θ y wA fA) {t : ℝ} (ht : Real.exp ρ < t) {w k : W} {φ : ℂ → σ → ℂ} (h : D.OmF z ξ (Real.exp ρ) θ' t w φ)
    (e : fA (ip θ θ' y t) = D.act k (φ (ip θ θ' y t))) : k = wA := by
  have hR0 := Real.exp_pos ρ
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin (θ' - θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  set R := Real.exp ρ
  have hH := hc.half0 (θ' + Real.pi / 2)
  have mem : ∀ s, R < Yc θ' s → R < Xc (θ' + Real.pi / 2) s := fun s hs => by rw [Xc_up]; exact hs
  have f1 : ∀ s ∈ Ln θ y ∩ {s | R < Yc θ' s}, fA s = D.act wA (ξ (lm (θ' + Real.pi / 2) s)) := by
    let x : ℝ := R + 1 + |(R - Real.cos (θ' - θ) * y) / Real.sin (θ' - θ)|
    have hx : R < x := by have := abs_nonneg ((R - Real.cos (θ' - θ) * y) / Real.sin (θ' - θ)); simp only [x]; linarith
    have hx1 : R < Yc θ' (pt θ (-x) y) := by
      rw [Ypt, ← neg_sub θ' θ, Real.sin_neg, Real.cos_neg]
      have := le_abs_self ((R - Real.cos (θ' - θ) * y) / Real.sin (θ' - θ))
      have h4 : (R - Real.cos (θ' - θ) * y) / Real.sin (θ' - θ) < x := by simp only [x]; linarith
      rw [div_lt_iff₀ hs] at h4; linarith
    have hx2 : Xc θ (pt θ (-x) y) < -R := by rw [Xc_pt]; linarith
    refine lift_eqE (D := D) ((Ln_convex θ y).inter (up_convex θ' R)).isPreconnected (fun u hu => hc.halfQ le_rfl (mem u hu.2)) (hA.lift.mono Set.inter_subset_left)
      ((hH.mono fun u (hu : u ∈ Ln θ y ∩ {s | R < Yc θ' s}) => mem u hu.2).act wA) (u0 := pt θ (-x) y) ⟨Yc_pt _ _ _, hx1⟩ ?_
    rw [hA.left _ (Yc_pt _ _ _) hx2, lm_eq (by rw [abs_lt]; constructor <;> linarith) (hR0.trans (mem_left hx2)) (hR0.trans (mem _ hx1))]
  have f2 : ∀ s ∈ Ln θ' t, φ s = ξ (lm (θ' + Real.pi / 2) s) := by
    have m2 : ∀ s ∈ Ln θ' t, R < Xc (θ' + Real.pi / 2) s := fun s hs => mem s (by have hs : Yc θ' s = t := hs; rw [hs]; exact ht)
    refine lift_eqE (D := D) (Ln_convex θ' t).isPreconnected (fun u hu => hc.halfQ le_rfl (m2 u hu)) h.lift (hH.mono fun u hu => m2 u hu) (u0 := pt θ' (R + 1) t) (Yc_pt _ _ _) ?_
    rw [h.right _ (Yc_pt _ _ _) (by rw [Xc_pt]; linarith), lm_eq (by rw [abs_lt]; constructor <;> linarith) (by rw [Xc_pt]; linarith) (hR0.trans (m2 _ (Yc_pt _ _ _)))]
  have hm : R < Yc θ' (ip θ θ' y t) := by rw [ip_Y']; exact ht
  rw [f1 _ ⟨ip_Y hs _ _, hm⟩, f2 _ (ip_Y' _ _ _ _)] at e
  exact (reg_unique (hc.halfQ le_rfl (mem _ hm)) (hH.2 _ (mem _ hm)) e).symm

end CDat

end NCL.CRG

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder Classical

namespace NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

section HM

variable {W : Type} [Group W]

/-- a Hurwitz move -/
def HM (l l' : List W) : Prop := ∃ (l1 : List W) (a b : W) (l2 : List W), l = l1 ++ a :: b :: l2 ∧ l' = l1 ++ (a * b * a⁻¹) :: a :: l2

/-- Hurwitz equivalence -/
def HE : List W → List W → Prop := Relation.EqvGen HM

theorem HE.refl (l : List W) : HE l l := Relation.EqvGen.refl l

theorem HE.symm {l l' : List W} (h : HE l l') : HE l' l := Relation.EqvGen.symm _ _ h

theorem HE.trans {l l' l'' : List W} (h : HE l l') (h' : HE l' l'') : HE l l'' := Relation.EqvGen.trans _ _ _ h h'

theorem HE.app {l l' : List W} (h : HE l l') (u v : List W) : HE (u ++ l ++ v) (u ++ l' ++ v) := by
  induction h with
  | rel x y h =>
    obtain ⟨l1, a, b, l2, rfl, rfl⟩ := h
    exact Relation.EqvGen.rel _ _ ⟨u ++ l1, a, b, l2 ++ v, by simp, by simp⟩
  | refl x => exact HE.refl _
  | symm x y _ ih => exact ih.symm
  | trans x y w _ _ ih1 ih2 => exact ih1.trans ih2

theorem slide (x : W) (B : List W) : HE (B ++ [B.prod⁻¹ * x * B.prod]) (x :: B) := by
  induction B using List.reverseRecOn with
  | nil => simpa using HE.refl [x]
  | append_singleton B b ih =>
    have h1 : HE (B ++ [b] ++ [(B ++ [b]).prod⁻¹ * x * (B ++ [b]).prod]) (B ++ [B.prod⁻¹ * x * B.prod] ++ [b]) := by
      refine Relation.EqvGen.rel _ _ ⟨B, b, (B ++ [b]).prod⁻¹ * x * (B ++ [b]).prod, [], by simp, ?_⟩
      have : b * ((B ++ [b]).prod⁻¹ * x * (B ++ [b]).prod) * b⁻¹ = B.prod⁻¹ * x * B.prod := by
        rw [List.prod_append, List.prod_singleton]; group
      rw [this]; simp
    have h2 := HE.app ih [] [b]
    simp only [List.nil_append] at h2
    exact h1.trans (by simpa using h2)

/-- the combinatorial comparison -/
theorem comb {α : Type} (L' L : List α) (ρ ρ' : α → W) (g : α → ℝ) (hnd : L'.Nodup) (hmem : ∀ x, x ∈ L ↔ x ∈ L')
    (hs : L.Pairwise fun r s => g s < g r)
    (h : ∀ r ∈ L, ρ r = (((L'.filter fun x => decide (g r < g x)).map ρ').prod)⁻¹ * ((L'.filter fun x => decide (g r ≤ g x)).map ρ').prod) :
    HE (L.map ρ) (L'.map ρ') := by
  have key : ∀ l u : List α, L = l ++ u → HE (l.map ρ) ((L'.filter fun x => decide (x ∈ l)).map ρ') := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro u _; simpa using HE.refl ([] : List W)
    | append_singleton l0 r ih =>
      intro u hL
      have ih := ih (r :: u) (by rw [hL]; simp)
      have hrL : r ∈ L := by rw [hL]; simp
      obtain ⟨A, B, hAB⟩ := List.append_of_mem ((hmem r).mp hrL)
      have hs' := hs
      rw [hL, List.append_assoc, List.pairwise_append] at hs'
      have g1 : ∀ x ∈ l0, g r < g x := fun x hx => hs'.2.2 x hx r (by simp)
      have g2 : ∀ x ∈ u, g x < g r := fun x hx => (List.pairwise_cons.mp hs'.2.1).1 x hx
      have hr0 : r ∉ l0 := fun hr => lt_irrefl _ (g1 r hr)
      have hmem' : ∀ x ∈ L', x ∈ l0 ∨ x = r ∨ x ∈ u := fun x hx => by
        have := (hmem x).mpr hx; rw [hL] at this; simpa [or_assoc] using this
      have c1 : ∀ x ∈ L', (g r < g x ↔ x ∈ l0) := fun x hx => ⟨fun hg => by
        rcases hmem' x hx with h1 | h1 | h1
        · exact h1
        · rw [h1] at hg; exact absurd hg (lt_irrefl _)
        · exact absurd hg (not_lt.mpr (g2 x h1).le), g1 x⟩
      have c2 : ∀ x ∈ L', (g r ≤ g x ↔ x ∈ l0 ++ [r]) := fun x hx => ⟨fun hg => by
        rcases hmem' x hx with h1 | h1 | h1
        · simp [h1]
        · simp [h1]
        · exact absurd hg (not_le.mpr (g2 x h1)), fun hx => by
        rcases List.mem_append.mp hx with h1 | h1
        · exact (g1 x h1).le
        · rw [List.mem_singleton.mp h1]⟩
      have hr := h r hrL
      rw [List.filter_congr (fun x hx => decide_eq_decide.mpr (c1 x hx)), List.filter_congr (fun x hx => decide_eq_decide.mpr (c2 x hx))] at hr
      have hnd' := hnd
      rw [hAB, List.nodup_append] at hnd'
      have rA : r ∉ A := fun h => hnd'.2.2 r h r (by simp) rfl
      have rB : r ∉ B := (List.nodup_cons.mp hnd'.2.1).1
      have d1 : (L'.filter fun x => decide (x ∈ l0)) = (A.filter fun x => decide (x ∈ l0)) ++ (B.filter fun x => decide (x ∈ l0)) := by
        rw [hAB, List.filter_append, List.filter_cons_of_neg (by simpa using hr0)]
      have cg : ∀ C : List α, r ∉ C → (C.filter fun x => decide (x ∈ l0 ++ [r])) = (C.filter fun x => decide (x ∈ l0)) := fun C hC =>
        List.filter_congr fun x hx => decide_eq_decide.mpr (by
          have : x ≠ r := fun h => hC (h ▸ hx)
          simp [this])
      have d2 : (L'.filter fun x => decide (x ∈ l0 ++ [r])) = (A.filter fun x => decide (x ∈ l0)) ++ r :: (B.filter fun x => decide (x ∈ l0)) := by
        rw [hAB, List.filter_append, List.filter_cons_of_pos (by simp), cg A rA, cg B rB]
      rw [d1, d2] at hr
      rw [d1] at ih
      rw [d2]
      set A0 := (A.filter fun x => decide (x ∈ l0)).map ρ' with hA0
      set B0 := (B.filter fun x => decide (x ∈ l0)).map ρ' with hB0
      simp only [List.map_append, List.map_cons, List.map_nil, ← hA0, ← hB0, List.prod_append, List.prod_cons] at hr ih ⊢
      have e1 : ρ r = B0.prod⁻¹ * ρ' r * B0.prod := by rw [hr]; group
      have h1 := HE.app ih [] [ρ r]
      have h2 := HE.app (slide (ρ' r) B0) A0 []
      rw [← e1] at h2
      simp only [List.nil_append, List.append_nil, List.append_assoc] at h1 h2 ⊢
      exact h1.trans h2
  have := key L [] (by simp)
  rwa [List.filter_eq_self.mpr (fun x hx => by simpa using (hmem x).mpr hx)] at this

end HM

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace CDat

open Rp

variable {W : Type} [Group W] [Fintype W] {D : CDat σ W}

theorem Om_ex {z : σ → ℂ} {θ y : ℝ} (h : D.Free z θ y) : ∃ w, D.Om z θ y w := by
  obtain ⟨w, hw⟩ := Om_near h; exact ⟨w, hw.self_of_nhds.2⟩

theorem gapR (z : σ → ℂ) (θ t : ℝ) : ∃ ε > 0, ∀ s, D.ql z s ∉ D.Q → Yc θ s ≠ t → ε < |Yc θ s - t| := by
  obtain ⟨ε, hε, h⟩ := gap (((roots_fin (D := D) z).image (Yc θ)).diff (t := {t})) (y := t) (by simp)
  exact ⟨ε, hε, fun s hs hst => h _ ⟨⟨s, hs, rfl⟩, hst⟩⟩

theorem wa_ex (z : σ → ℂ) (θ t : ℝ) : ∃ w : W, ∃ ε > 0, ∀ y, t < y → y < t + ε → D.Free z θ y ∧ D.Om z θ y w := by
  obtain ⟨ε, hε, h⟩ := gapR (D := D) z θ t
  have hQ : ∀ s, t < Yc θ s → Yc θ s < t + ε → D.ql z s ∈ D.Q := fun s h1 h2 => by
    by_contra hc
    have := h s hc h1.ne'
    rw [abs_of_pos (by linarith)] at this; linarith
  obtain ⟨w, hw⟩ := D.Om_strip z (by linarith : t < t + ε) hQ
  exact ⟨w, ε, hε, fun y h1 h2 => ⟨fun s hs => hQ s (by have hs : Yc θ s = y := hs; rw [hs]; exact h1) (by have hs : Yc θ s = y := hs; rw [hs]; exact h2), hw y h1 h2⟩⟩

theorem wb_ex (z : σ → ℂ) (θ t : ℝ) : ∃ w : W, ∃ ε > 0, ∀ y, t - ε < y → y < t → D.Free z θ y ∧ D.Om z θ y w := by
  obtain ⟨ε, hε, h⟩ := gapR (D := D) z θ t
  have hQ : ∀ s, t - ε < Yc θ s → Yc θ s < t → D.ql z s ∈ D.Q := fun s h1 h2 => by
    by_contra hc
    have := h s hc h2.ne
    rw [abs_of_neg (by linarith)] at this; linarith
  obtain ⟨w, hw⟩ := D.Om_strip z (by linarith : t - ε < t) hQ
  exact ⟨w, ε, hε, fun y h1 h2 => ⟨fun s hs => hQ s (by have hs : Yc θ s = y := hs; rw [hs]; exact h1) (by have hs : Yc θ s = y := hs; rw [hs]; exact h2), hw y h1 h2⟩⟩

variable (D)

/-- the element just above and just below the height `t` -/
noncomputable def wa (z : σ → ℂ) (θ t : ℝ) : W := (wa_ex (D := D) z θ t).choose

noncomputable def wb (z : σ → ℂ) (θ t : ℝ) : W := (wb_ex (D := D) z θ t).choose

/-- the element of a root -/
noncomputable def rho (z : σ → ℂ) (θ : ℝ) (r : ℂ) : W := D.wa z θ (Yc θ r) * (D.wb z θ (Yc θ r))⁻¹

variable {D}

theorem wa_eq {z : σ → ℂ} {θ t y : ℝ} (hy : t < y) (h : ∀ s, D.ql z s ∉ D.Q → t < Yc θ s → y < Yc θ s) {w : W} (hw : D.Om z θ y w) : w = D.wa z θ t := by
  obtain ⟨ε, hε, h1⟩ := (wa_ex (D := D) z θ t).choose_spec
  obtain ⟨δ, hδ, h2⟩ := gapR (D := D) z θ y
  have hQ : ∀ s, t < Yc θ s → Yc θ s < y + δ → D.ql z s ∈ D.Q := fun s h3 h4 => by
    by_contra hc
    have h5 := h s hc h3
    have := h2 s hc h5.ne'
    rw [abs_of_pos (by linarith)] at this; linarith
  obtain ⟨w', hw'⟩ := D.Om_strip z (by linarith : t < y + δ) hQ
  have e1 : w = w' := hw.uniq (hw' y hy (by linarith)) fun s hs => hQ s (by have hs : Yc θ s = y := hs; rw [hs]; exact hy) (by have hs : Yc θ s = y := hs; rw [hs]; linarith)
  obtain ⟨m, m1, m2⟩ := exists_between (show t < min y (t + ε) from lt_min hy (by linarith))
  have m3 := h1 m m1 (m2.trans_le (min_le_right _ _))
  rw [e1]; exact (hw' m m1 (by have := m2.trans_le (min_le_left _ _); linarith)).uniq m3.2 m3.1

theorem wb_eq {z : σ → ℂ} {θ t y : ℝ} (hy : y < t) (h : ∀ s, D.ql z s ∉ D.Q → Yc θ s < t → Yc θ s < y) {w : W} (hw : D.Om z θ y w) : w = D.wb z θ t := by
  obtain ⟨ε, hε, h1⟩ := (wb_ex (D := D) z θ t).choose_spec
  obtain ⟨δ, hδ, h2⟩ := gapR (D := D) z θ y
  have hQ : ∀ s, y - δ < Yc θ s → Yc θ s < t → D.ql z s ∈ D.Q := fun s h3 h4 => by
    by_contra hc
    have h5 := h s hc h4
    have := h2 s hc h5.ne
    rw [abs_of_neg (by linarith)] at this; linarith
  obtain ⟨w', hw'⟩ := D.Om_strip z (by linarith : y - δ < t) hQ
  have e1 : w = w' := hw.uniq (hw' y (by linarith) hy) fun s hs => hQ s (by have hs : Yc θ s = y := hs; rw [hs]; linarith) (by have hs : Yc θ s = y := hs; rw [hs]; exact hy)
  obtain ⟨m, m1, m2⟩ := exists_between (show max y (t - ε) < t from max_lt hy (by linarith))
  have m3 := h1 m ((le_max_right _ _).trans_lt m1) m2
  rw [e1]; exact (hw' m (by have := (le_max_left y (t - ε)).trans_lt m1; linarith) m2).uniq m3.2 m3.1

variable (D)

/-- `L` lists the roots in descending order in the direction `θ` -/
def Srt (z : σ → ℂ) (θ : ℝ) (L : List ℂ) : Prop := (L.Pairwise fun r s => Yc θ s < Yc θ r) ∧ ∀ s, s ∈ L ↔ D.ql z s ∉ D.Q

variable {D}

theorem lift_rel {z s0 : σ → ℂ} {x y : σ → ℂ} (hx : D.P x = s0) (hy : D.P y = s0) : ∃ k, x = D.act k y := by
  obtain ⟨k, hk⟩ := D.orbit (hy.trans hx.symm); exact ⟨k, hk.symm⟩

theorem prodX {z : σ → ℂ} {ρ : ℝ} {ξ : ℂ → σ → ℂ} (hc : D.IsCh z ρ ξ) {θ θ' y : ℝ} (h0 : θ < θ') (h1 : θ' < θ + Real.pi) {wA : W} {fA : ℂ → σ → ℂ}
    (hA : D.OmF z ξ (Real.exp ρ) θ y wA fA) (hFA : D.Free z θ y) : ∀ l u : List ℂ, D.Srt z θ' (u ++ l) → ∀ t, D.Free z θ' t → (∀ r ∈ l, Yc θ' r < t) → (∀ r ∈ u, t < Yc θ' r) →
      ∀ (w k : W) (φ : ℂ → σ → ℂ), D.OmF z ξ (Real.exp ρ) θ' t w φ → fA (ip θ θ' y t) = D.act k (φ (ip θ θ' y t)) →
      k⁻¹ = ((l.filter fun r => decide (y < Yc θ r)).map (D.rho z θ')).prod := by
  have hs : 0 < Real.sin (θ' - θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have rel : ∀ (t : ℝ) (w : W) (φ : ℂ → σ → ℂ), D.OmF z ξ (Real.exp ρ) θ' t w φ → ∃ k, fA (ip θ θ' y t) = D.act k (φ (ip θ θ' y t)) := fun t w φ h =>
    lift_rel (z := z) (hA.lift.2 _ (ip_Y hs y t)) (h.lift.2 _ (ip_Y' θ θ' y t))
  intro l
  induction l with
  | nil =>
    intro u hS t hF _ hu w k φ h e
    rw [List.append_nil] at hS
    let t1 := min (-Real.exp ρ) t - 1
    have ht1 : t1 < -Real.exp ρ := by have := min_le_left (-Real.exp ρ) t; simp only [t1]; linarith
    have ht2 : t1 < t := by have := min_le_right (-Real.exp ρ) t; simp only [t1]; linarith
    have hF1 : D.Free z θ' t1 := fun s hs => by
      by_contra hcon
      have h3 := hu s ((hS.2 s).mpr hcon)
      have hs : Yc θ' s = t1 := hs
      linarith
    obtain ⟨w1, hw1⟩ := Om_ex hF1
    obtain ⟨φ1, hφ1⟩ := hw1.with hc le_rfl
    obtain ⟨k1, hk1⟩ := rel t1 w1 φ1 hφ1
    have e1 := kap_bot hc h0 h1 hA ht1 hφ1 hk1
    obtain ⟨δ, hδ, hg⟩ := gapR (D := D) z θ' t
    have e2 := kap_below hc hs hA hFA (a := t1 - 1) (b := t + δ) (fun s h3 h4 h5 => by
      have h6 := hu s ((hS.2 s).mpr h3)
      have := hg s h3 h6.ne'
      rw [abs_of_pos (by linarith)] at this; linarith) (t1 := t1) (t2 := t) (by linarith) (by linarith) (by linarith) (by linarith) hφ1 h hk1 e
    rw [e2, e1]; simp
  | cons r l ih =>
    intro u hS t hF hl hu w k φ h e
    have hrt : Yc θ' r < t := hl r (by simp)
    have hrQ : D.ql z r ∉ D.Q := (hS.2 r).mp (by simp)
    have hS1 := hS.1
    rw [List.pairwise_append] at hS1
    have hlr : ∀ s ∈ l, Yc θ' s < Yc θ' r := (List.pairwise_cons.mp hS1.2.1).1
    have mem : ∀ s, D.ql z s ∉ D.Q → s ∈ u ∨ s = r ∨ s ∈ l := fun s hs => by simpa using (hS.2 s).mpr hs
    obtain ⟨ε, hε, hg1⟩ := gapR (D := D) z θ' (Yc θ' r)
    have hl2 : ∀ s ∈ l, Yc θ' s < Yc θ' r - ε := fun s hs => by
      have h3 := hlr s hs
      have := hg1 s ((hS.2 s).mp (by simp [hs])) h3.ne
      rw [abs_of_neg (by linarith)] at this; linarith
    let t' := Yc θ' r - ε / 2
    have ht' : t' < Yc θ' r := by simp only [t']; linarith
    have hF' : D.Free z θ' t' := fun s hs => by
      by_contra hcon
      have hs : Yc θ' s = t' := hs
      rcases mem s hcon with h3 | h3 | h3
      · have := hu s h3; linarith
      · rw [h3] at hs; linarith
      · have := hl2 s h3; simp only [t'] at hs; linarith
    obtain ⟨w', hw'⟩ := Om_ex hF'
    obtain ⟨φ', hφ'⟩ := hw'.with hc le_rfl
    obtain ⟨k', hk'⟩ := rel t' w' φ' hφ'
    have IH := ih (u ++ [r]) (by simpa using hS) t' hF' (fun s hs => by have := hl2 s hs; simp only [t']; linarith) (fun s hs => by
      rcases List.mem_append.mp hs with h3 | h3
      · have := hu s h3; linarith
      · rw [List.mem_singleton.mp h3]; exact ht') w' k' φ' hφ' hk'
    obtain ⟨δ, hδ, hg2⟩ := gapR (D := D) z θ' t
    have band : ∀ s, D.ql z s ∉ D.Q → Yc θ' r - ε < Yc θ' s → Yc θ' s < t + δ → s = r := fun s h3 h4 h5 => by
      rcases mem s h3 with h6 | h6 | h6
      · have h7 := hu s h6
        have := hg2 s h3 h7.ne'
        rw [abs_of_pos (by linarith)] at this; linarith
      · exact h6
      · have := hl2 s h6; linarith
    have ew : w = D.wa z θ' (Yc θ' r) := wa_eq hrt (fun s h3 h4 => by
      rcases mem s h3 with h6 | h6 | h6
      · exact hu s h6
      · rw [h6] at h4; exact absurd h4 (lt_irrefl _)
      · exact absurd h4 (not_lt.mpr (hlr s h6).le)) ⟨ρ, ξ, _, φ, hc, le_rfl, h⟩
    have ew' : w' = D.wb z θ' (Yc θ' r) := wb_eq ht' (fun s h3 h4 => by
      rcases mem s h3 with h6 | h6 | h6
      · have := hu s h6; linarith
      · rw [h6] at h4; exact absurd h4 (lt_irrefl _)
      · have := hl2 s h6; simp only [t']; linarith) hw'
    by_cases hy : y < Yc θ r
    · have h3 := kap_above hc hs hA hFA (a := Yc θ' r - ε) (b := t + δ) (fun s h4 h5 h6 => by rw [band s h4 h5 h6]; exact hy) (t1 := t') (t2 := t)
        (by simp only [t']; linarith) (by linarith) (by linarith) (by linarith) hφ' h hk' e
      rw [List.filter_cons_of_pos (by simpa using hy), List.map_cons, List.prod_cons, ← IH, h3, rho, ← ew, ← ew']; group
    · have hy' : Yc θ r < y := lt_of_le_of_ne (not_lt.mp hy) fun h4 => hrQ (hFA r h4)
      have h3 := kap_below hc hs hA hFA (a := Yc θ' r - ε) (b := t + δ) (fun s h4 h5 h6 => by rw [band s h4 h5 h6]; exact hy') (t1 := t') (t2 := t)
        (by simp only [t']; linarith) (by linarith) (by linarith) (by linarith) hφ' h hk' e
      rw [List.filter_cons_of_neg (by simpa using hy), ← IH, h3]

/-- the product rule -/
theorem prodY {z : σ → ℂ} {θ θ' y : ℝ} (h0 : θ < θ') (h1 : θ' < θ + Real.pi) {w : W} (hw : D.Om z θ y w) (hF : D.Free z θ y) {L : List ℂ} (hL : D.Srt z θ' L) :
    w⁻¹ = ((L.filter fun r => decide (y < Yc θ r)).map (D.rho z θ')).prod := by
  have hs : 0 < Real.sin (θ' - θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  obtain ⟨ρ, ξ, hξ, -⟩ := D.inftyU z
  have hc := hξ z (Metric.mem_ball_self one_pos)
  obtain ⟨fA, hA⟩ := hw.with hc le_rfl
  have hR := Real.exp_pos ρ
  have far : ∀ s, D.ql z s ∉ D.Q → Yc θ' s < Real.exp ρ + 1 := fun s hs => by
    by_contra hcon
    push Not at hcon
    exact hs (hc.far (by have := (le_abs_self _).trans (Yc_le θ' s); linarith))
  have hF' : D.Free z θ' (Real.exp ρ + 1) := fun s hs => by
    by_contra hcon
    have := far s hcon; have hs : Yc θ' s = _ := hs; linarith
  obtain ⟨w', hw'⟩ := Om_ex hF'
  obtain ⟨φ, hφ⟩ := hw'.with hc le_rfl
  obtain ⟨k, hk⟩ := lift_rel (z := z) (hA.lift.2 _ (ip_Y hs y (Real.exp ρ + 1))) (hφ.lift.2 _ (ip_Y' θ θ' y (Real.exp ρ + 1)))
  have := prodX hc h0 h1 hA hF L [] (by simpa using hL) (Real.exp ρ + 1) hF' (fun r hr => far r ((hL.2 r).mp hr)) (by simp) w' k φ hφ hk
  rwa [kap_top hc h0 h1 hA (by linarith) hφ hk] at this

theorem Srt.nodup {z : σ → ℂ} {θ : ℝ} {L : List ℂ} (h : D.Srt z θ L) : L.Nodup := h.1.imp fun hab e => by rw [e] at hab; exact lt_irrefl _ hab

/-- two directions give Hurwitz-equivalent tuples -/
theorem cmp {z : σ → ℂ} {θ θ' : ℝ} (h0 : θ < θ') (h1 : θ' < θ + Real.pi) {L L' : List ℂ} (hL : D.Srt z θ L) (hL' : D.Srt z θ' L') :
    HE (L.map (D.rho z θ)) (L'.map (D.rho z θ')) := by
  refine comb L' L _ _ (Yc θ) hL'.nodup (fun x => (hL.2 x).trans (hL'.2 x).symm) hL.1 fun r _ => ?_
  obtain ⟨ε, hε, ha⟩ := (wa_ex (D := D) z θ (Yc θ r)).choose_spec
  obtain ⟨δ, hδ, hb⟩ := (wb_ex (D := D) z θ (Yc θ r)).choose_spec
  have ga : Yc θ r < Yc θ r + ε / 2 ∧ Yc θ r + ε / 2 < Yc θ r + ε := ⟨by linarith, by linarith⟩
  have gb : Yc θ r - δ < Yc θ r - δ / 2 ∧ Yc θ r - δ / 2 < Yc θ r := ⟨by linarith, by linarith⟩
  have e1 := prodY h0 h1 (ha _ ga.1 ga.2).2 (ha _ ga.1 ga.2).1 hL'
  have e2 := prodY h0 h1 (hb _ gb.1 gb.2).2 (hb _ gb.1 gb.2).1 hL'
  have f1 : (L'.filter fun s => decide (Yc θ r + ε / 2 < Yc θ s)) = L'.filter fun s => decide (Yc θ r < Yc θ s) := List.filter_congr fun s hs => decide_eq_decide.mpr
    ⟨fun h => by linarith, fun h => by
      by_contra hc
      push Not at hc
      exact (hL'.2 s).mp hs ((ha (Yc θ s) h (by linarith)).1 s rfl)⟩
  have f2 : (L'.filter fun s => decide (Yc θ r - δ / 2 < Yc θ s)) = L'.filter fun s => decide (Yc θ r ≤ Yc θ s) := List.filter_congr fun s hs => decide_eq_decide.mpr
    ⟨fun h => by
      by_contra hc
      push Not at hc
      exact (hL'.2 s).mp hs ((hb (Yc θ s) (by linarith) hc).1 s rfl), fun h => by linarith⟩
  rw [f1] at e1; rw [f2] at e2
  rw [← e1, ← e2, inv_inv]; rfl

end CDat

end NCL.CRG

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder Classical

namespace NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

theorem heights : ∀ (n : ℕ) (f : Fin n → ℝ), StrictAnti f → ∀ B : ℝ, (∀ i, f i < B) → ∃ t : Fin (n + 1) → ℝ, StrictAnti t ∧ t 0 < B ∧ ∀ i : Fin n, t i.succ < f i ∧ f i < t i.castSucc := by
  intro n
  induction n with
  | zero => intro f _ B _; exact ⟨fun _ => B - 1, fun i j h => absurd h (by omega), by linarith, fun i => i.elim0⟩
  | succ n ih =>
    intro f hf B hB
    obtain ⟨t, ht, h0, h1⟩ := ih (fun i => f i.succ) (fun i j h => hf (Fin.succ_lt_succ_iff.mpr h)) (f 0) (fun i => hf (Fin.succ_pos i))
    obtain ⟨m, m1, m2⟩ := exists_between (hB 0)
    refine ⟨Fin.cons m t, ?_, by simpa using m2, fun i => ?_⟩
    · have hle : ∀ j, t j < m := fun j => (ht.antitone (Fin.zero_le j)).trans_lt (h0.trans m1)
      intro i j hij
      induction i using Fin.cases with
      | zero => induction j using Fin.cases with
        | zero => exact absurd hij (lt_irrefl _)
        | succ j => simpa using hle j
      | succ i => induction j using Fin.cases with
        | zero => exact absurd hij (by simp)
        | succ j => simpa using ht (Fin.succ_lt_succ_iff.mp hij)
    · induction i using Fin.cases with
      | zero => simpa using ⟨h0, m1⟩
      | succ i => have := h1 i; rw [← Fin.succ_castSucc]; simpa using this

/-- all but finitely many directions separate a finite set -/
theorem gen_ex (F : Set ℂ) (hF : F.Finite) {a b : ℝ} (hab : a < b) (hb : b ≤ a + Real.pi) : ∃ θ, a < θ ∧ θ < b ∧ ∀ s ∈ F, ∀ s' ∈ F, Yc θ s = Yc θ s' → s = s' := by
  let Bad : ℂ × ℂ → Set ℝ := fun x => {θ | (a < θ ∧ θ < b) ∧ x.1 ≠ x.2 ∧ Yc θ x.1 = Yc θ x.2}
  have h1 : ∀ x, (Bad x).Subsingleton := by
    rintro x θ ⟨⟨h1, h2⟩, h3, h4⟩ θ' ⟨⟨h1', h2'⟩, -, h4'⟩
    have e1 := Yc_change θ θ' x.1
    have e2 := Yc_change θ θ' x.2
    have e3 : Real.sin (θ' - θ) * (Xc θ' x.1 - Xc θ' x.2) = 0 := by rw [h4, h4'] at e1; linarith
    rcases mul_eq_zero.mp e3 with h | h
    · by_contra hne
      rcases lt_or_gt_of_ne hne with h5 | h5
      · exact absurd h (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
      · have := Real.sin_pos_of_pos_of_lt_pi (x := θ - θ') (by linarith) (by linarith)
        rw [← neg_sub, Real.sin_neg, h] at this; simp at this
    · refine absurd ?_ h3
      have r1 := rot_eq θ' x.1
      have r2 := rot_eq θ' x.2
      rw [sub_eq_zero] at h
      rw [h, h4', ← r2] at r1
      exact mul_left_cancel₀ (Complex.exp_ne_zero _) r1
  have h2 : (⋃ x ∈ F ×ˢ F, Bad x).Finite := (hF.prod hF).biUnion fun x _ => (h1 x).finite
  obtain ⟨θ, hθ, hθ'⟩ := (Set.Ioo_infinite hab).exists_notMem_finite h2
  refine ⟨θ, hθ.1, hθ.2, fun s hs s' hs' h => ?_⟩
  by_contra hne
  exact hθ' (Set.mem_biUnion (x := (s, s')) ⟨hs, hs'⟩ ⟨⟨hθ.1, hθ.2⟩, hne, h⟩)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace CDat

open Rp

variable {W : Type} [Group W] [Fintype W] {D : CDat σ W}

theorem Srt_ex {z : σ → ℂ} {θ : ℝ} (h : ∀ s ∈ {s | D.ql z s ∉ D.Q}, ∀ s' ∈ {s | D.ql z s ∉ D.Q}, Yc θ s = Yc θ s' → s = s') : ∃ L, D.Srt z θ L := by
  have key : ∀ F : Finset ℂ, (∀ s ∈ F, ∀ s' ∈ F, Yc θ s = Yc θ s' → s = s') → ∃ L : List ℂ, (L.Pairwise fun r s => Yc θ s < Yc θ r) ∧ ∀ s, s ∈ L ↔ s ∈ F := by
    intro F
    induction F using Finset.induction_on_max_value (Yc θ) with
    | empty => intro _; exact ⟨[], List.Pairwise.nil, by simp⟩
    | insert a F ha hm ih =>
      intro hinj
      obtain ⟨L, h1, h2⟩ := ih fun s hs s' hs' => hinj s (Finset.mem_insert_of_mem hs) s' (Finset.mem_insert_of_mem hs')
      refine ⟨a :: L, List.pairwise_cons.mpr ⟨fun s hs => ?_, h1⟩, fun s => by simp [h2]⟩
      have hs := (h2 s).mp hs
      refine lt_of_le_of_ne (hm s hs) fun he => ha ?_
      rw [← hinj s (Finset.mem_insert_of_mem hs) a (Finset.mem_insert_self _ _) he]; exact hs
  obtain ⟨L, h1, h2⟩ := key (roots_fin (D := D) z).toFinset (fun s hs s' hs' => h s (by simpa using hs) s' (by simpa using hs'))
  exact ⟨L, h1, fun s => by rw [h2]; simp⟩

theorem root_K {z : σ → ℂ} {s : ℂ} (h : D.ql z s ∉ D.Q) : 1 ≤ finrank ℂ (D.K z s) := by
  rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
  exact fun h' => h ((D.mem_Q_iff_K z s).mpr h')

theorem roots_card {z : σ → ℂ} (S : Finset ℂ) (h : ∀ s ∈ S, D.ql z s ∉ D.Q) : S.card ≤ Fintype.card σ := by
  refine le_trans ?_ (D.K_sum_le z S)
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun s hs => root_K (h s hs)

theorem Om_const {z : σ → ℂ} {θ y1 y2 : ℝ} (h : y1 < y2) (hn : ∀ s, D.ql z s ∉ D.Q → ¬ (y1 < Yc θ s ∧ Yc θ s < y2)) (h1 : D.Free z θ y1) (h2 : D.Free z θ y2) {w1 w2 : W}
    (o1 : D.Om z θ y1 w1) (o2 : D.Om z θ y2 w2) : w1 = w2 := by
  obtain ⟨δ, hδ, hg⟩ := gapR (D := D) z θ y1
  have a1 : ∀ s, D.ql z s ∉ D.Q → y1 - δ < Yc θ s → y1 < Yc θ s := fun s hs h3 => by
    by_contra hc
    have h4 : Yc θ s ≠ y1 := fun h5 => hs (h1 s h5)
    have := hg s hs h4
    have h5 : Yc θ s < y1 := lt_of_le_of_ne (not_lt.mp hc) h4
    rw [abs_of_neg (by linarith)] at this; linarith
  rw [wa_eq (t := y1 - δ) (by linarith) a1 o1, wa_eq (t := y1 - δ) (by linarith) (fun s hs h3 => by
    have h4 := a1 s hs h3
    by_contra hc
    exact hn s hs ⟨h4, lt_of_le_of_ne (not_lt.mp hc) fun h5 => hs (h2 s h5)⟩) o2]

/-- the tuple is read off from separating heights -/
theorem recog {z : σ → ℂ} {θ : ℝ} {n : ℕ} (hn : n = Fintype.card σ) {t : Fin (n + 1) → ℝ} (ht : StrictAnti t) {w : Fin (n + 1) → W} (hF : ∀ i, D.Free z θ (t i))
    (hO : ∀ i, D.Om z θ (t i) (w i)) (hne : ∀ i : Fin n, w i.castSucc ≠ w i.succ) :
    ∃ L, D.Srt z θ L ∧ L.length = n ∧ L.map (D.rho z θ) = List.ofFn fun i : Fin n => w i.castSucc * (w i.succ)⁻¹ := by
  have h1 : ∀ i : Fin n, ∃ r, D.ql z r ∉ D.Q ∧ t i.succ < Yc θ r ∧ Yc θ r < t i.castSucc := by
    intro i
    by_contra hcon
    push Not at hcon
    exact hne i (Om_const (ht (Fin.castSucc_lt_succ)) (fun s hs h => absurd h.2 (not_lt.mpr (hcon s hs h.1))) (hF _) (hF _) (hO _) (hO _)).symm
  choose r hr1 hr2 hr3 using h1
  have hanti : ∀ i j : Fin n, i < j → Yc θ (r j) < Yc θ (r i) := fun i j hij =>
    ((hr3 j).trans_le (ht.antitone (show i.succ ≤ j.castSucc from Fin.succ_le_castSucc_iff.mpr hij))).trans (hr2 i)
  have hinj : Function.Injective r := fun i j h => by
    rcases lt_trichotomy i j with h' | h' | h'
    · have := hanti i j h'; rw [h] at this; exact absurd this (lt_irrefl _)
    · exact h'
    · have := hanti j i h'; rw [h] at this; exact absurd this (lt_irrefl _)
  have hall : ∀ s, D.ql z s ∉ D.Q → ∃ i, r i = s := by
    intro s hs
    let S : Finset ℂ := (roots_fin (D := D) z).toFinset
    have hS : S.card ≤ n := by rw [hn]; exact roots_card S fun s hs => by simpa [S] using hs
    have hsub : Finset.univ.image r ⊆ S := fun x hx => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; simpa [S] using hr1 i
    have hcard : (Finset.univ.image r).card = n := by rw [Finset.card_image_of_injective _ hinj]; simp
    have := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact hS)
    have h3 : s ∈ S := by simpa [S] using hs
    rw [← this] at h3
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h3; exact ⟨i, hi⟩
  refine ⟨List.ofFn r, ⟨List.pairwise_ofFn.mpr fun i j hij => hanti i j hij, fun s => ?_⟩, by simp, ?_⟩
  · rw [List.mem_ofFn]; exact ⟨fun ⟨i, hi⟩ => hi ▸ hr1 i, fun hs => hall s hs⟩
  · rw [List.map_ofFn]
    congr 1; funext i
    simp only [Function.comp, rho]
    rw [← wa_eq (hr3 i) (fun s hs h3 => ?_) (hO i.castSucc), ← wb_eq (hr2 i) (fun s hs h3 => ?_) (hO i.succ)]
    · obtain ⟨j, rfl⟩ := hall s hs
      have : i < j := by
        by_contra hc
        rcases eq_or_lt_of_le (not_lt.mp hc) with h4 | h4
        · rw [h4] at h3; exact lt_irrefl _ h3
        · exact absurd h3 (not_lt.mpr (hanti j i h4).le)
      exact (hr3 j).trans_le (ht.antitone (Fin.succ_le_castSucc_iff.mpr this))
    · obtain ⟨j, rfl⟩ := hall s hs
      have : j < i := by
        by_contra hc
        rcases eq_or_lt_of_le (not_lt.mp hc) with h4 | h4
        · rw [h4] at h3; exact lt_irrefl _ h3
        · exact absurd h3 (not_lt.mpr (hanti i j h4).le)
      exact (ht.antitone (Fin.succ_le_castSucc_iff.mpr this)).trans_lt (hr2 j)

/-! ### ranks -/
theorem rot_Y (θ : ℝ) (u : ℂ) : Yc θ (Complex.exp (θ * Complex.I) * u) = u.im ∧ Xc θ (Complex.exp (θ * Complex.I) * u) = u.re := by
  have h := rot_eq θ (Complex.exp (θ * Complex.I) * u)
  rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul] at h
  exact ⟨(congrArg Complex.im h).symm, (congrArg Complex.re h).symm⟩

theorem rot_back (θ : ℝ) (s : ℂ) : Complex.exp (θ * Complex.I) * (Complex.exp (-(θ * Complex.I)) * s) = s := by
  rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

theorem Ends_ex {z : σ → ℂ} {ρ : ℝ} {ξ : ℂ → σ → ℂ} (hc : D.IsCh z ρ ξ) {θ : ℝ}
    (hg : ∀ s, D.ql z s ∉ D.Q → ∀ s', D.ql z s' ∉ D.Q → Yc θ s = Yc θ s' → s = s') :
    D.Ends (fun u => D.ql z (Complex.exp (θ * Complex.I) * u)) (fun u => ξ (lm (θ + Real.pi) (Complex.exp (θ * Complex.I) * u))) (fun u => ξ (lm θ (Complex.exp (θ * Complex.I) * u)))
      (Real.exp ρ + 1) ((roots_fin (D := D) z).toFinset.image fun s => Complex.exp (-(θ * Complex.I)) * s) := by
  have hR := Real.exp_pos ρ
  have bd : ∀ s, D.ql z s ∉ D.Q → ‖s‖ < Real.exp ρ + 1 := fun s hs => by
    by_contra hcon
    push Not at hcon
    exact hs (hc.far (by linarith))
  refine ⟨by linarith, (D.ql_cont z).comp (by fun_prop), fun u => ?_, fun u hu => ?_, fun u hu u' hu' h => ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · constructor
    · intro h hu
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
      beta_reduce at h; rw [rot_back] at h
      exact (by simpa using hs : D.ql z s ∉ D.Q) h
    · intro h
      by_contra hcon
      refine h (Finset.mem_image.mpr ⟨Complex.exp (θ * Complex.I) * u, by simpa using hcon, ?_⟩)
      rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
    have hs : D.ql z s ∉ D.Q := by simpa using hs
    rw [rot_eq]
    exact ⟨(Xc_le θ s).trans_lt (bd s hs), (Yc_le θ s).trans_lt (bd s hs)⟩
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hu'
    beta_reduce at h; rw [rot_eq, rot_eq] at h
    beta_reduce; rw [hg s (by simpa using hs) s' (by simpa using hs') h]
  · have e1 := (hc.half0 (θ + Real.pi)).1
    exact ContinuousOn.comp e1 (f := fun u : ℂ => Complex.exp (θ * Complex.I) * u) (by fun_prop) fun u hu => by
      have hu : u.re < -(Real.exp ρ + 1) := hu
      rw [Set.mem_setOf_eq, Xc_pi, (rot_Y θ u).2]; linarith
  · intro u hu
    have hu : u.re < -(Real.exp ρ + 1) := hu
    exact (hc.half0 (θ + Real.pi)).2 _ (by rw [Set.mem_setOf_eq, Xc_pi, (rot_Y θ u).2]; linarith)
  · have e1 := (hc.half0 θ).1
    exact ContinuousOn.comp e1 (f := fun u : ℂ => Complex.exp (θ * Complex.I) * u) (by fun_prop) fun u hu => by
      have hu : Real.exp ρ + 1 < u.re := hu
      rw [Set.mem_setOf_eq, (rot_Y θ u).2]; linarith
  · intro u hu
    have hu : Real.exp ρ + 1 < u.re := hu
    exact (hc.half0 θ).2 _ (by rw [Set.mem_setOf_eq, (rot_Y θ u).2]; linarith)

theorem Ml_Om {z : σ → ℂ} {ρ : ℝ} {ξ : ℂ → σ → ℂ} (hc : D.IsCh z ρ ξ) {θ a b y : ℝ} {w : W}
    (h : D.Ml (fun u => D.ql z (Complex.exp (θ * Complex.I) * u)) (fun u => ξ (lm (θ + Real.pi) (Complex.exp (θ * Complex.I) * u))) (fun u => ξ (lm θ (Complex.exp (θ * Complex.I) * u)))
      (Real.exp ρ + 1) a b w) (h1 : a < y) (h2 : y < b) : D.Om z θ y w⁻¹ := by
  obtain ⟨f, hf, hl, hr⟩ := h
  have mem : ∀ s ∈ Ln θ y, Complex.exp (-(θ * Complex.I)) * s ∈ strip a b := fun s hs => by
    have hs : Yc θ s = y := hs
    rw [rot_eq]; exact ⟨by change a < Yc θ s; rw [hs]; exact h1, by change Yc θ s < b; rw [hs]; exact h2⟩
  have hL : D.LiftOn (Ln θ y) (D.ql z) (fun s => f (Complex.exp (-(θ * Complex.I)) * s)) :=
    ⟨ContinuousOn.comp hf.1 (f := fun s : ℂ => Complex.exp (-(θ * Complex.I)) * s) (by fun_prop) mem, fun s hs => by
      have := hf.2 _ (mem s hs); beta_reduce at this ⊢; rw [this, rot_back]⟩
  refine ⟨ρ, ξ, Real.exp ρ + 1, _, hc, by linarith, ⟨hL.act w⁻¹, fun s hs hX => ?_, fun s hs hX => ?_⟩⟩
  · have := hr _ (mem s hs) (by rw [rot_eq]; exact hX)
    beta_reduce at this ⊢; rw [this, act_inv_act, rot_back]
  · have := hl _ (mem s hs) (by rw [rot_eq]; exact hX)
    beta_reduce at this ⊢; rw [this, rot_back]

/-- the rank of the element of a root is at most the multiplicity of the root -/
theorem cod_rho {z : σ → ℂ} {θ : ℝ} (hg : ∀ s, D.ql z s ∉ D.Q → ∀ s', D.ql z s' ∉ D.Q → Yc θ s = Yc θ s' → s = s') {r : ℂ} (hr : D.ql z r ∉ D.Q) :
    D.cod (D.rho z θ r) ≤ finrank ℂ (D.K z r) := by
  obtain ⟨ρ, ξ, hξ, -⟩ := D.inftyU z
  have hc := hξ z (Metric.mem_ball_self one_pos)
  have E := Ends_ex hc hg
  obtain ⟨δ, hδ, hgap⟩ := gapR (D := D) z θ (Yc θ r)
  set S := (roots_fin (D := D) z).toFinset.image fun s => Complex.exp (-(θ * Complex.I)) * s with hS
  have hSm : ∀ u ∈ S, ∃ s, D.ql z s ∉ D.Q ∧ u.im = Yc θ s := fun u hu => by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨s, by simpa using hs, by rw [rot_eq]⟩
  let u0 : ℂ := Complex.exp (-(θ * Complex.I)) * r
  have hu0 : u0 ∈ S := Finset.mem_image.mpr ⟨r, by simpa using hr, rfl⟩
  have hu0i : u0.im = Yc θ r := by simp only [u0]; rw [rot_eq]
  have n1 : ∀ u ∈ S, ¬ (Yc θ r - δ < u.im ∧ u.im < u0.im) := fun u hu h => by
    obtain ⟨s, hs, hsi⟩ := hSm u hu
    rw [hsi, hu0i] at h
    have := hgap s hs h.2.ne
    rw [abs_of_neg (by linarith [h.2])] at this; linarith [h.1]
  have n2 : ∀ u ∈ S, ¬ (u0.im < u.im ∧ u.im < Yc θ r + δ) := fun u hu h => by
    obtain ⟨s, hs, hsi⟩ := hSm u hu
    rw [hsi, hu0i] at h
    have := hgap s hs h.1.ne'
    rw [abs_of_pos (by linarith [h.1])] at this; linarith [h.2]
  obtain ⟨w, hw⟩ := E.ex (a := Yc θ r - δ) (b := u0.im) (by rw [hu0i]; linarith) n1
  obtain ⟨w', hw'⟩ := E.ex (a := u0.im) (b := Yc θ r + δ) (by rw [hu0i]; linarith) n2
  obtain ⟨y, hy, hfix⟩ := E.jump hu0 (by rw [hu0i]; linarith) (by rw [hu0i]; linarith) n1 n2 hw hw'
  have e1 : w'⁻¹ = D.wa z θ (Yc θ r) := wa_eq (y := Yc θ r + δ / 2) (by linarith) (fun s hs h => by
    have := hgap s hs h.ne'
    rw [abs_of_pos (by linarith)] at this; linarith) (Ml_Om hc hw' (by rw [hu0i]; linarith) (by linarith))
  have e2 : w⁻¹ = D.wb z θ (Yc θ r) := wb_eq (y := Yc θ r - δ / 2) (by linarith) (fun s hs h => by
    have := hgap s hs h.ne
    rw [abs_of_neg (by linarith)] at this; linarith) (Ml_Om hc hw (by linarith) (by rw [hu0i]; linarith))
  have hy' : D.P y = z - r • D.e := by
    rw [hy]; simp only [u0]; rw [rot_back]; rfl
  have e3 : D.rho z θ r = w'⁻¹ * (w' * w⁻¹)⁻¹ * (w'⁻¹)⁻¹ := by rw [rho, ← e1, ← e2]; group
  rw [e3, cod_conj, cod_inv, D.K_finrank hy', cod]
  have : D.Fx y ≤ D.fixS (w' * w⁻¹) := fun x hx => D.mem_fixS.mpr (hx _ hfix)
  exact Nat.sub_le_sub_left (Submodule.finrank_mono this) _

theorem cod_list (l : List W) : D.cod l.prod ≤ (l.map D.cod).sum := by
  induction l with
  | nil => simp [cod_one]
  | cons a l ih => rw [List.prod_cons, List.map_cons, List.sum_cons]; exact (D.cod_mul a _).trans (by omega)

theorem Srt.gen {z : σ → ℂ} {θ : ℝ} {L : List ℂ} (h : D.Srt z θ L) : ∀ s, D.ql z s ∉ D.Q → ∀ s', D.ql z s' ∉ D.Q → Yc θ s = Yc θ s' → s = s' := by
  intro s hs s' hs' he
  haveI : Std.Symm (fun a b : ℂ => Yc θ a = Yc θ b → a = b) := ⟨fun a b hab h => (hab h.symm).symm⟩
  exact List.Pairwise.forall_of_forall (R := fun a b => Yc θ a = Yc θ b → a = b) (fun x _ _ => rfl)
    (h.1.imp fun hab h => absurd h hab.ne') ((h.2 s).mpr hs) ((h.2 s').mpr hs') he

/-- the product of the tuple is the Coxeter element -/
theorem rho_prod {z : σ → ℂ} {θ : ℝ} {L : List ℂ} (h : D.Srt z θ L) : (L.map (D.rho z θ)).prod = D.c := by
  obtain ⟨ρ, ξ, hξ, -⟩ := D.inftyU z
  have hc := hξ z (Metric.mem_ball_self one_pos)
  have hR := Real.exp_pos ρ
  have far : ∀ s, D.ql z s ∉ D.Q → -Real.exp ρ - 1 < Yc (θ - 1) s := fun s hs => by
    by_contra hcon
    push Not at hcon
    exact hs (hc.far (by have := (neg_abs_le (Yc (θ - 1) s)); have := Yc_le (θ - 1) s; linarith))
  have hF : D.Free z (θ - 1) (-Real.exp ρ - 1) := fun s hs => by
    by_contra hcon
    have := far s hcon; have hs : Yc (θ - 1) s = _ := hs; linarith
  have h1 := prodY (by linarith) (by linarith [Real.pi_gt_three]) (Om_bot hc (θ := θ - 1) (by linarith)) hF h
  rw [inv_inv, List.filter_eq_self.mpr (fun r hr => by simpa using far r ((h.2 r).mp hr))] at h1
  exact h1.symm

/-- at a point with `n` distinct roots each root element has rank 1 -/
theorem rho_refl {z : σ → ℂ} {θ : ℝ} {L : List ℂ} (h : D.Srt z θ L) (hn : L.length = Fintype.card σ) : ∀ r ∈ L, D.cod (D.rho z θ r) = 1 := by
  have h1 : ∀ r ∈ L, D.cod (D.rho z θ r) ≤ 1 := by
    intro r hr
    refine (cod_rho h.gen ((h.2 r).mp hr)).trans ?_
    by_contra hcon
    push Not at hcon
    have h2 := D.K_sum_le z L.toFinset
    have h3 : L.toFinset.card < ∑ s ∈ L.toFinset, finrank ℂ (D.K z s) := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_lt_sum (fun s hs => root_K ((h.2 s).mp (by simpa using hs))) ⟨r, by simpa using hr, hcon⟩
    rw [List.toFinset_card_of_nodup h.nodup] at h3; omega
  have h2 := cod_list (D := D) (L.map (D.rho z θ))
  rw [rho_prod h, D.cod_c, ← hn, List.map_map] at h2
  have key : ∀ l : List ℂ, (∀ r ∈ l, D.cod (D.rho z θ r) ≤ 1) → l.length ≤ (l.map (D.cod ∘ D.rho z θ)).sum → ∀ r ∈ l, D.cod (D.rho z θ r) = 1 := by
    intro l
    induction l with
    | nil => intro _ _ r hr; simp at hr
    | cons a l ih =>
      intro h3 h4 r hr
      have h5 : (l.map (D.cod ∘ D.rho z θ)).sum ≤ l.length := by
        have := List.sum_le_card_nsmul (l.map (D.cod ∘ D.rho z θ)) 1 (fun x hx => by
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; exact h3 s (List.mem_cons_of_mem _ hs))
        simpa using this
      have h6 := h3 a (by simp)
      rw [List.map_cons, List.sum_cons, List.length_cons, Function.comp] at h4
      rcases List.mem_cons.mp hr with rfl | hr
      · omega
      · exact ih (fun s hs => h3 s (List.mem_cons_of_mem _ hs)) (by omega) r hr
  exact key L h1 h2

/-- the tuple is locally constant -/
theorem tup_near {z0 : σ → ℂ} {θ : ℝ} {L : List ℂ} (h : D.Srt z0 θ L) (hn : L.length = Fintype.card σ) :
    ∀ᶠ z in 𝓝 z0, ∃ L', D.Srt z θ L' ∧ L'.length = Fintype.card σ ∧ L'.map (D.rho z θ) = L.map (D.rho z0 θ) := by
  obtain ⟨r, hr⟩ : ∃ r : Fin L.length → ℂ, L = List.ofFn r := ⟨L.get, (List.ofFn_get L).symm⟩
  generalize L.length = n at hn r hr
  subst hr
  have hanti : StrictAnti fun i => Yc θ (r i) := fun i j hij => (List.pairwise_ofFn.mp h.1) hij
  have hroot : ∀ s, D.ql z0 s ∉ D.Q ↔ ∃ i, r i = s := fun s => by rw [← h.2 s, List.mem_ofFn]
  obtain ⟨B, hB⟩ : ∃ B, ∀ i, Yc θ (r i) < B := by
    obtain ⟨B, hB⟩ := (Set.finite_range fun i => Yc θ (r i)).bddAbove
    exact ⟨B + 1, fun i => by have := hB ⟨i, rfl⟩; linarith⟩
  obtain ⟨t, ht, -, hti⟩ := heights n _ hanti B hB
  have hF : ∀ i, D.Free z0 θ (t i) := by
    intro i s hs
    by_contra hcon
    obtain ⟨j, rfl⟩ := (hroot s).mp hcon
    have hs : Yc θ (r j) = t i := hs
    have h1 := hti j
    rw [hs] at h1
    have h2 := ht.lt_iff_gt.mp h1.1
    have h3 := ht.lt_iff_gt.mp h1.2
    rw [Fin.lt_def] at h2 h3; simp at h2 h3; omega
  choose w hw using fun i => Om_near (hF i)
  have hw0 : ∀ i, D.Om z0 θ (t i) (w i) := fun i => (hw i).self_of_nhds.2
  have h1 : ∀ i : Fin n, D.rho z0 θ (r i) = w i.castSucc * (w i.succ)⁻¹ := by
    intro i
    rw [rho, ← wa_eq (hti i).2 (fun s hs h3 => ?_) (hw0 i.castSucc), ← wb_eq (hti i).1 (fun s hs h3 => ?_) (hw0 i.succ)]
    · obtain ⟨j, rfl⟩ := (hroot s).mp hs
      exact (hti j).2.trans_le (ht.antitone (Fin.succ_le_castSucc_iff.mpr (hanti.lt_iff_gt.mp h3)))
    · obtain ⟨j, rfl⟩ := (hroot s).mp hs
      exact (ht.antitone (Fin.succ_le_castSucc_iff.mpr (hanti.lt_iff_gt.mp h3))).trans_lt (hti j).1
  have hne : ∀ i : Fin n, w i.castSucc ≠ w i.succ := fun i he => by
    have h2 := rho_refl h (by simpa using hn) (r i) (by simp)
    rw [h1 i, he, mul_inv_cancel, cod_one] at h2; exact absurd h2 (by norm_num)
  filter_upwards [eventually_all.mpr hw] with z hz
  obtain ⟨L', a1, a2, a3⟩ := recog hn ht (fun i => (hz i).1) (fun i => (hz i).2) hne
  refine ⟨L', a1, a2.trans hn, ?_⟩
  rw [a3, List.map_ofFn]
  congr 1; funext i; exact (h1 i).symm

end CDat

end NCL.CRG

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder Classical

namespace NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace CDat

open Rp

variable {W : Type} [Group W] [Fintype W] {D : CDat σ W}

/-- `z` has `n` distinct roots -/
def Good (D : CDat σ W) (z : σ → ℂ) : Prop := ∃ S : Finset ℂ, S.card = Fintype.card σ ∧ ∀ s ∈ S, D.ql z s ∉ D.Q

theorem eig_basis (z : σ → ℂ) : ∃ (b : Basis (Fin (Fintype.card σ)) ℂ (σ → ℂ)) (μ : Fin (Fintype.card σ) → ℂ), ∀ i, b i ∈ D.K z (μ i) := by
  have h1 : Submodule.span ℂ (⋃ s, (D.K z s : Set (σ → ℂ))) = ⊤ := by rw [← Submodule.iSup_eq_span, D.diagonalizable z]
  obtain ⟨B, hB1, hB2, hB3⟩ := exists_linearIndependent ℂ (⋃ s, (D.K z s : Set (σ → ℂ)))
  let b0 : Basis B ℂ (σ → ℂ) := Basis.mk hB3 (by rw [Subtype.range_coe, hB2, h1])
  haveI : Fintype B := FiniteDimensional.fintypeBasisIndex b0
  have hcard : Fintype.card B = Fintype.card σ := by rw [← Module.finrank_eq_card_basis b0]; simp
  let e : B ≃ Fin (Fintype.card σ) := Fintype.equivFinOfCardEq hcard
  have h2 : ∀ i, ∃ s, (b0.reindex e) i ∈ D.K z s := fun i => by
    have h3 : (b0.reindex e) i = ((e.symm i : B) : σ → ℂ) := by simp [b0]
    rw [h3]; exact Set.mem_iUnion.mp (hB1 (e.symm i).2)
  choose μ hμ using h2
  exact ⟨_, μ, hμ⟩

theorem trace_pow_U {z : σ → ℂ} {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ (σ → ℂ)) {μ : ι → ℂ} (h : ∀ i, b i ∈ D.K z (μ i)) (k : ℕ) :
    (D.U z ^ k).trace = ∑ i, μ i ^ k := by
  have h1 : (D.U z ^ k).trace = LinearMap.trace ℂ (σ → ℂ) (Matrix.toLin' (D.U z ^ k)) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ σ), LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
  rw [h1, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Matrix.toLin'_apply, D.K_pow (h i) k, map_smul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]

variable (D)

noncomputable def gd (z : σ → ℂ) : ℂ := (Matrix.of fun i j : Fin (Fintype.card σ) => (D.U z ^ ((i : ℕ) + (j : ℕ))).trace).det

variable {D}

theorem gd_iff (z : σ → ℂ) : D.gd z ≠ 0 ↔ D.Good z := by
  obtain ⟨b, μ, hb⟩ := eig_basis (D := D) z
  have h1 : D.gd z = (Matrix.vandermonde μ).det * (Matrix.vandermonde μ).det := by
    have e : (Matrix.vandermonde μ).det * (Matrix.vandermonde μ).det = ((Matrix.vandermonde μ)ᵀ * Matrix.vandermonde μ).det := by rw [Matrix.det_mul, Matrix.det_transpose]
    rw [gd, e]
    congr 1
    ext i j
    rw [Matrix.of_apply, trace_pow_U b hb, Matrix.vandermonde_transpose_mul_vandermonde]
  have h2 : D.gd z ≠ 0 ↔ Function.Injective μ := by
    rw [h1, mul_self_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
  rw [h2]
  constructor
  · intro hinj
    refine ⟨Finset.univ.image μ, by rw [Finset.card_image_of_injective _ hinj]; simp, fun s hs => ?_⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs
    intro hQ
    have := (D.mem_Q_iff_K z (μ i)).mp hQ
    have h3 := hb i
    rw [this, Submodule.mem_bot] at h3
    exact b.ne_zero i h3
  · rintro ⟨S, hS, hr⟩
    have hsub : S ⊆ Finset.univ.image μ := by
      intro s hs
      have h3 : D.K z s ≠ ⊥ := fun h => hr s hs ((D.mem_Q_iff_K z s).mpr h)
      obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
      obtain ⟨i, hi⟩ : ∃ i, b.repr a i ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact ha0 (b.repr.map_eq_zero_iff.mp (Finsupp.ext hcon))
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
      have h4 : (D.U z).mulVecLin a = ∑ j, (b.repr a j * μ j) • b j := by
        conv_lhs => rw [← b.sum_repr a]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, Matrix.mulVecLin_apply, D.mem_K.mp (hb j), smul_smul]
      have h5 := congrArg (fun v => b.repr v i) h4
      beta_reduce at h5
      rw [Matrix.mulVecLin_apply, D.mem_K.mp ha, map_smul, Finsupp.smul_apply, b.repr_sum_self, smul_eq_mul, mul_comm] at h5
      exact (mul_left_cancel₀ hi h5).symm
    have hc : (Finset.univ.image μ).card = (Finset.univ : Finset (Fin (Fintype.card σ))).card :=
      le_antisymm Finset.card_image_le (by rw [Finset.card_univ, Fintype.card_fin]; exact hS.symm.le.trans (Finset.card_le_card hsub))
    have := Finset.card_image_iff.mp hc
    exact fun i j h => this (by simp) (by simp) h

/-- on a complex line through a good point all but finitely many points are good -/
theorem bad_finite {z v : σ → ℂ} (h : D.Good z) : {t : ℂ | ¬ D.Good (z + t • v)}.Finite := by
  let Gp : MvPolynomial σ ℂ := (Matrix.of fun i j : Fin (Fintype.card σ) => (D.Up ^ ((i : ℕ) + (j : ℕ))).trace).det
  have hG : ∀ x, eval x Gp = D.gd x := by
    intro x
    simp only [Gp, gd]
    rw [RingHom.map_det]
    congr 1
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, ← D.ev_Up x]
    have : ev x D.Up = (eval x : MvPolynomial σ ℂ →+* ℂ).mapMatrix D.Up := rfl
    rw [this, ← map_pow, Matrix.trace, Matrix.trace, map_sum]; rfl
  let q : Polynomial ℂ := aeval (fun i => Polynomial.C (z i) + Polynomial.X * Polynomial.C (v i)) Gp
  have hq : ∀ t, q.eval t = eval (z + t • v) Gp := by
    intro t
    have : ∀ F : MvPolynomial σ ℂ, (aeval (fun i => Polynomial.C (z i) + Polynomial.X * Polynomial.C (v i)) F : Polynomial ℂ).eval t = eval (z + t • v) F := by
      intro F
      induction F using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
      | mul_X p i hp => rw [map_mul, Polynomial.eval_mul, hp, map_mul, aeval_X, eval_X]; simp; exact Or.inl (mul_comm _ _)
    exact this Gp
  have hq0 : q ≠ 0 := by
    intro h0
    have h1 := hq 0
    rw [h0, Polynomial.eval_zero, zero_smul, add_zero, hG] at h1
    exact (gd_iff z).mpr h h1.symm
  refine (Polynomial.finite_setOf_isRoot hq0).subset fun t ht => ?_
  rw [Set.mem_setOf_eq, Polynomial.IsRoot.def, hq, hG]
  by_contra hc
  exact ht ((gd_iff _).mp hc)

variable (D)

/-- `l` lies in the Hurwitz class of the base point `z` -/
def Cl (z : σ → ℂ) (l : List W) : Prop := ∃ θ L, 0 < θ ∧ θ < Real.pi ∧ D.Srt z θ L ∧ HE l (L.map (D.rho z θ))

variable {D}

theorem Srt_ex' (z : σ → ℂ) {a b : ℝ} (hab : a < b) (hb : b ≤ a + Real.pi) : ∃ θ L, a < θ ∧ θ < b ∧ D.Srt z θ L := by
  obtain ⟨θ, h1, h2, h3⟩ := gen_ex _ (roots_fin (D := D) z) hab hb
  obtain ⟨L, hL⟩ := Srt_ex (D := D) h3
  exact ⟨θ, L, h1, h2, hL⟩

/-- any two directions in the open half turn give the same class -/
theorem cmp' {z : σ → ℂ} {θ θ' : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) (h0' : 0 < θ') (h1' : θ' < Real.pi) {L L' : List ℂ} (hL : D.Srt z θ L) (hL' : D.Srt z θ' L') :
    HE (L.map (D.rho z θ)) (L'.map (D.rho z θ')) := by
  obtain ⟨θ2, L2, a1, a2, a3⟩ := Srt_ex' (D := D) z (a := max θ θ') (b := Real.pi) (max_lt h1 h1') (by linarith [le_max_left θ θ'])
  have b1 := (le_max_left θ θ').trans_lt a1
  have b2 := (le_max_right θ θ').trans_lt a1
  exact (cmp b1 (by linarith) hL a3).trans (cmp b2 (by linarith) hL' a3).symm

theorem Good.len {z : σ → ℂ} (h : D.Good z) {θ : ℝ} {L : List ℂ} (hL : D.Srt z θ L) : L.length = Fintype.card σ := by
  obtain ⟨S, h1, h2⟩ := h
  refine le_antisymm ?_ ?_
  · rw [← List.toFinset_card_of_nodup hL.nodup]
    exact roots_card _ fun s hs => (hL.2 s).mp (by simpa using hs)
  · rw [← h1, ← List.toFinset_card_of_nodup hL.nodup]
    exact Finset.card_le_card fun s hs => by simpa using (hL.2 s).mpr (h2 s hs)

theorem Cl_near {z0 : σ → ℂ} (h : D.Good z0) : ∀ᶠ z in 𝓝 z0, ∀ l, D.Cl z0 l ↔ D.Cl z l := by
  obtain ⟨θ, L, h1, h2, h3⟩ := Srt_ex' (D := D) z0 Real.pi_pos (by linarith)
  filter_upwards [tup_near h3 (h.len h3)] with z hz
  obtain ⟨L', a1, -, a3⟩ := hz
  intro l
  constructor
  · rintro ⟨θ', L2, b1, b2, b3, b4⟩
    exact ⟨θ, L', h1, h2, a1, by rw [a3]; exact b4.trans (cmp' b1 b2 h1 h2 b3 h3)⟩
  · rintro ⟨θ', L2, b1, b2, b3, b4⟩
    exact ⟨θ, L, h1, h2, h3, by rw [← a3]; exact b4.trans (cmp' b1 b2 h1 h2 b3 a1)⟩

/-- the class is the same at all good points -/
theorem Cl_const {z1 z2 : σ → ℂ} (h1 : D.Good z1) (h2 : D.Good z2) (l : List W) : D.Cl z1 l ↔ D.Cl z2 l := by
  let S : Set ℂ := {t | ¬ D.Good (z1 + t • (z2 - z1))}ᶜ
  have hS : IsPreconnected S := by
    refine (Set.Countable.isPathConnected_compl_of_one_lt_rank ?_ (bad_finite h1).countable).isConnected.isPreconnected
    rw [Complex.rank_real_complex]; norm_num
  have hc : Continuous fun t : ℂ => z1 + t • (z2 - z1) := by fun_prop
  have key := hS.induction₂ (fun x y => ∀ l, D.Cl (z1 + x • (z2 - z1)) l ↔ D.Cl (z1 + y • (z2 - z1)) l)
    (fun x hx => ((hc.tendsto x).eventually (Cl_near (D := D) (by simpa [S] using hx))).filter_mono nhdsWithin_le_nhds)
    (fun x y w _ _ _ a b l => (a l).trans (b l)) (fun x y _ _ a l => (a l).symm)
    (x := 0) (y := 1) (by simpa [S] using h1) (by simpa [S] using h2) l
  simpa using key

end CDat

end NCL.CRG

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder Classical

namespace NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace CDat

open Rp

variable {W : Type} [Group W] [Fintype W] {D : CDat σ W}

noncomputable def NN (D : CDat σ W) (M n : ℕ) (a : ℤ → W) (f : ℂ → σ → ℂ) : ℕ → ℂ → σ → ℂ
  | 0 => f
  | m + 1 => fun w => if w.im < st M (n - m) then f w else D.act (a (n - m)) (NN D M n a f m w)

def AA (n : ℕ) (a : ℤ → W) : ℕ → W
  | 0 => 1
  | m + 1 => a (n - m) * AA n a m

theorem NN_low {M n : ℕ} {a : ℤ → W} {f : ℂ → σ → ℂ} (m : ℕ) {w : ℂ} (h : w.im < st M (n - m + 1)) : D.NN M n a f m w = f w := by
  cases m with
  | zero => rfl
  | succ m => simp only [NN]; rw [if_pos]; convert h using 2; push_cast; ring

theorem NN_high {M n : ℕ} (hM : 1 ≤ M) {a : ℤ → W} {f : ℂ → σ → ℂ} (m : ℕ) {w : ℂ} (h : st M n < w.im) : D.NN M n a f m w = D.act (AA n a m) (f w) := by
  induction m with
  | zero => rw [NN, AA, act_one]
  | succ m ih =>
    have h1 : st M (n - m) ≤ st M n := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0]; simp
      · exact (st_lt hM (by omega)).le
    simp only [NN, AA]; rw [if_neg (by linarith), ih, act_mul]

theorem fcont {M n : ℕ} (hM : 1 ≤ M) {a : ℤ → W} {p : σ → ℂ} {f : ℂ → σ → ℂ} (h : D.WL M a p f) (ha : ∀ j : ℤ, (n : ℤ) < j → st M j < Real.pi → a j = 1) {w : ℂ}
    (hw : 0 < w.re ∨ (∀ j, w.im ≠ st M j) ∨ (st M n < w.im ∧ w.im < Real.pi ∧ w.re < 0)) : ContinuousAt f w := by
  rcases hw with h1 | h1 | ⟨h1, h2, h3⟩
  · exact (h.an2 w h1).continuousAt
  · exact (h.an1 w h1).continuousAt
  · by_cases hs : ∀ j, w.im ≠ st M j
    · exact (h.an1 w hs).continuousAt
    · push Not at hs
      obtain ⟨j, hj⟩ := hs
      have hj1 : (n : ℤ) < j := by
        by_contra hc
        rcases eq_or_lt_of_le (not_lt.mp hc) with h4 | h4
        · rw [hj, h4] at h1; exact lt_irrefl _ h1
        · have := st_lt hM h4; linarith
      have h5 := (h.an3 j w hj h3).continuousAt
      rw [ha j hj1 (by rw [← hj]; exact h2)] at h5
      simpa only [act_one, ite_self] using h5

/-- continuity of the continuation -/
theorem NN_cont {M n : ℕ} (hM : 1 ≤ M) {a : ℤ → W} {p : σ → ℂ} {f : ℂ → σ → ℂ} (h : D.WL M a p f) (ha : ∀ j : ℤ, (n : ℤ) < j → st M j < Real.pi → a j = 1) :
    ∀ (m : ℕ) (w : ℂ), w.im < Real.pi → (w.im < st M (n - m + 1) → 0 < w.re ∨ ∀ j, w.im ≠ st M j) → (st M (n - m + 1) ≤ w.im → w.im ≤ st M n → w.re < 0 ∨ ∀ j, w.im ≠ st M j) →
      (st M n < w.im → w.re ≠ 0 ∨ ∀ j, w.im ≠ st M j) → ContinuousAt (D.NN M n a f m) w := by
  have hi : ∀ w : ℂ, st M n < w.im → w.im < Real.pi → (w.re ≠ 0 ∨ ∀ j, w.im ≠ st M j) → ContinuousAt f w := fun w h1 h2 h3 => by
    rcases h3 with h3 | h3
    · rcases lt_or_gt_of_ne h3 with h4 | h4
      · exact fcont hM h ha (Or.inr (Or.inr ⟨h1, h2, h4⟩))
      · exact fcont hM h ha (Or.inl h4)
    · exact fcont hM h ha (Or.inr (Or.inl h3))
  intro m
  induction m with
  | zero =>
    intro w h1 h2 h3 h4
    change ContinuousAt f w
    by_cases h5 : w.im < st M (n - (0 : ℕ) + 1)
    · rcases h2 h5 with h6 | h6
      · exact fcont hM h ha (Or.inl h6)
      · exact fcont hM h ha (Or.inr (Or.inl h6))
    · have h6 : st M n < w.im := (st_lt hM (by push_cast; omega)).trans_le (not_lt.mp h5)
      exact hi w h6 h1 (h4 h6)
  | succ m ih =>
    intro w h1 h2 h3 h4
    have e : ((n : ℤ) - ((m + 1 : ℕ) : ℤ) + 1) = (n : ℤ) - m := by push_cast; ring
    rw [e] at h2 h3
    rcases lt_trichotomy w.im (st M (n - m)) with h5 | h5 | h5
    · have h6 : ContinuousAt f w := by
        rcases h2 h5 with h6 | h6
        · exact fcont hM h ha (Or.inl h6)
        · exact fcont hM h ha (Or.inr (Or.inl h6))
      refine h6.congr ?_
      filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds h5] with u hu
      simp only [NN]; rw [if_pos hu]
    · have h7 : w.re < 0 := by
        rcases h3 h5.ge (by
          rw [h5]
          rcases Nat.eq_zero_or_pos m with h0 | h0
          · rw [h0]; simp
          · exact (st_lt hM (by omega)).le) with h6 | h6
        · exact h6
        · exact absurd h5 (h6 _)
      refine (h.an3 _ w h5 h7).continuousAt.congr ?_
      filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds (show w.im < st M (n - m + 1) by rw [h5]; exact st_lt hM (by omega))] with u hu
      simp only [NN]
      rw [NN_low m hu]
    · have h6 := ih w h1 (fun h7 => Or.inr fun j hj => by
        rw [hj] at h5 h7
        rcases lt_trichotomy j (n - m) with h8 | h8 | h8
        · exact absurd (st_lt hM h8) (not_lt.mpr h5.le)
        · rw [h8] at h5; exact lt_irrefl _ h5
        · rcases eq_or_lt_of_le (Int.add_one_le_iff.mpr h8) with h9 | h9
          · rw [← h9] at h7; exact lt_irrefl _ h7
          · exact absurd (st_lt hM h9) (not_lt.mpr h7.le)) (fun h7 h8 => h3 h5.le h8) h4
      have h7 : ContinuousAt (fun u => D.act (a (n - m)) (D.NN M n a f m u)) w :=
        ((D.act (a (n - m))).continuous_of_finiteDimensional).continuousAt.comp h6
      refine h7.congr ?_
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds h5] with u hu
      have hu : st M (n - m) < u.im := hu
      simp only [NN]; rw [if_neg (by linarith)]

theorem NN_P {M n : ℕ} {a : ℤ → W} {p : σ → ℂ} {f : ℂ → σ → ℂ} (h : D.WL M a p f) (m : ℕ) {w : ℂ} (hw : w.re ≠ 0 ∨ ∀ j, w.im ≠ st M j) :
    D.P (D.NN M n a f m w) = D.qe p w := by
  induction m with
  | zero => exact h.lift w hw
  | succ m ih =>
    simp only [NN]
    split_ifs
    · exact h.lift w hw
    · rw [P_act]; exact ih

/-- the angles of the heights -/
noncomputable def al (M : ℕ) (k : ℕ) : ℝ := (2 * k + 1) * Real.pi / M

theorem al_pos {M : ℕ} (hM : 1 ≤ M) (k : ℕ) : 0 < al M k := by
  have : (0 : ℝ) < M := by exact_mod_cast hM
  unfold al; have := Real.pi_pos; positivity

theorem al_lt {n k : ℕ} (hk : k ≤ n) : al (4 * n + 4) k < Real.pi / 2 := by
  have h1 : (k : ℝ) ≤ n := by exact_mod_cast hk
  have := Real.pi_pos
  unfold al; push_cast
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith

theorem st_al {M : ℕ} (hM : 1 ≤ M) (k : ℕ) : st M k < al M k ∧ al M k < st M (k + 1) := by
  have : (0 : ℝ) < M := by exact_mod_cast hM
  have := Real.pi_pos
  unfold al st; push_cast
  exact ⟨div_lt_div_of_pos_right (by nlinarith) (by assumption), div_lt_div_of_pos_right (by nlinarith) (by assumption)⟩

theorem st_half (n : ℕ) : st (4 * n + 4) n < Real.pi / 2 := (st_al (by omega) n).1.trans (al_lt le_rfl)

theorem not_slot {n k : ℕ} {φ : ℝ} (h : Real.sin φ = Real.sin (al (4 * n + 4) k)) (j : ℤ) : φ ≠ st (4 * n + 4) j := by
  rintro rfl
  have hM : ((4 * n + 4 : ℕ) : ℝ) ≠ 0 := by positivity
  have hpi := Real.pi_pos.ne'
  obtain ⟨m, hm⟩ := Real.sin_eq_sin_iff.mp h
  unfold al st at hm
  have key : ∀ x y : ℝ, x * Real.pi / ((4 * n + 4 : ℕ) : ℝ) = y * Real.pi / ((4 * n + 4 : ℕ) : ℝ) → x = y := fun x y e => by
    have := mul_right_cancel₀ (inv_ne_zero hM) (by simpa only [div_eq_mul_inv] using e)
    exact mul_right_cancel₀ hpi this
  rcases hm with hm | hm
  · have e1 : (2 * (k : ℝ) + 1) * Real.pi / ((4 * n + 4 : ℕ) : ℝ) = (2 * m * ((4 * n + 4 : ℕ) : ℝ) + 2 * j) * Real.pi / ((4 * n + 4 : ℕ) : ℝ) := by
      rw [hm]; field_simp
    have e2 := key _ _ e1
    have e3 : (2 * (k : ℤ) + 1) = 2 * m * ((4 * n + 4 : ℕ) : ℤ) + 2 * j := by exact_mod_cast e2
    have e4 : (2 * (k : ℤ) + 1) = 2 * (m * ((4 * n + 4 : ℕ) : ℤ) + j) := by rw [e3]; ring
    omega
  · have e1 : (2 * (k : ℝ) + 1) * Real.pi / ((4 * n + 4 : ℕ) : ℝ) = ((2 * m + 1) * ((4 * n + 4 : ℕ) : ℝ) - 2 * j) * Real.pi / ((4 * n + 4 : ℕ) : ℝ) := by
      rw [hm]; field_simp
    have e2 := key _ _ e1
    have e3 : (2 * (k : ℤ) + 1) = (2 * m + 1) * ((4 * n + 4 : ℕ) : ℤ) - 2 * j := by exact_mod_cast e2
    have e4 : (2 * (k : ℤ) + 1) = 2 * ((2 * m + 1) * (2 * n + 2) - j) := by rw [e3]; push_cast; ring
    omega

/-- the element of the line at the height `sin (al (n-m))` -/
theorem web_Om {n : ℕ} {a : ℤ → W} {p : σ → ℂ} {f : ℂ → σ → ℂ} (h : D.WL (4 * n + 4) a p f) (hp : D.Rts (4 * n + 4) p)
    (ha : ∀ j : ℤ, (n : ℤ) < j → st (4 * n + 4) j < Real.pi → a j = 1) {m : ℕ} (hm : m ≤ n) :
    D.Free p 0 (Real.sin (al (4 * n + 4) (n - m))) ∧ D.Om p 0 (Real.sin (al (4 * n + 4) (n - m))) (AA n a m) := by
  have hM : 1 ≤ 4 * n + 4 := by omega
  have hpi := Real.pi_pos
  set k := n - m with hk
  have hkn : ((n : ℤ) - m) = (k : ℤ) := by omega
  set M := 4 * n + 4 with hMdef
  set α := al M k with hα
  have a0 : 0 < α := al_pos hM k
  have a1 : α < Real.pi / 2 := al_lt (by omega)
  have a2 := st_al hM k
  set y := Real.sin α with hy
  have hy0 : 0 < y := Real.sin_pos_of_pos_of_lt_pi a0 (by linarith)
  -- points of the line
  have pt1 : ∀ s ∈ Ln 0 y, s.im = y := fun s hs => by have hs : Yc 0 s = y := hs; simpa [Yc] using hs
  have ptX : ∀ s : ℂ, Xc 0 s = s.re := fun s => by simp [Xc]
  have ne0 : ∀ s : ℂ, s.im = y → s ≠ 0 := fun s hs h0 => by rw [h0] at hs; simp at hs; linarith
  have arg1 : ∀ s : ℂ, s.im = y → 0 < s.arg ∧ s.arg < Real.pi := fun s hs => by
    have h1 : 0 ≤ s.arg := Complex.arg_nonneg_iff.mpr (by linarith)
    have h2 := Complex.arg_le_pi s
    refine ⟨lt_of_le_of_ne h1 fun h3 => ?_, lt_of_le_of_ne h2 fun h3 => ?_⟩
    · have := Complex.arg_eq_zero_iff.mp h3.symm; linarith [this.2]
    · have := Complex.arg_eq_pi_iff.mp h3; linarith [this.2]
  have sin1 : ∀ s : ℂ, s.im = y → ‖s‖ * Real.sin s.arg = y := fun s hs => by rw [Complex.norm_mul_sin_arg, hs]
  have re1 : ∀ s : ℂ, (Complex.log s).re = Real.log ‖s‖ := Complex.log_re
  have im1 : ∀ s : ℂ, (Complex.log s).im = s.arg := Complex.log_im
  have big : ∀ s : ℂ, s.im = y → Real.sin s.arg < y → 0 < (Complex.log s).re := fun s hs h1 => by
    rw [re1]; apply Real.log_pos
    by_contra hc
    push Not at hc
    have h2 := sin1 s hs
    have h3 := Real.sin_pos_of_pos_of_lt_pi (arg1 s hs).1 (arg1 s hs).2
    nlinarith
  have small : ∀ s : ℂ, s.im = y → y < Real.sin s.arg → (Complex.log s).re < 0 := fun s hs h1 => by
    rw [re1]
    refine Real.log_neg (norm_pos_iff.mpr (ne0 s hs)) ?_
    by_contra hc
    push Not at hc
    have h2 := sin1 s hs
    have h3 := Real.sin_pos_of_pos_of_lt_pi (arg1 s hs).1 (arg1 s hs).2
    nlinarith
  have c1 : ∀ s : ℂ, s.im = y → s.arg < st M (k + 1) → 0 < (Complex.log s).re ∨ ∀ j, s.arg ≠ st M j := fun s hs h1 => by
    by_contra hc
    push Not at hc
    obtain ⟨h2, j, hj⟩ := hc
    have h3 : j ≤ k := by
      by_contra h4
      rcases eq_or_lt_of_le (Int.add_one_le_iff.mpr (not_le.mp h4)) with h5 | h5
      · rw [hj, ← h5] at h1; exact lt_irrefl _ h1
      · have := st_lt hM h5; linarith
    have h4 : st M j ≤ st M k := by
      rcases eq_or_lt_of_le h3 with h5 | h5
      · rw [h5]
      · exact (st_lt hM h5).le
    have h5 : s.arg < α := by rw [hj]; linarith [a2.1]
    exact absurd (big s hs (Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [(arg1 s hs).1]) a1.le h5)) (not_lt.mpr h2)
  have c2 : ∀ s : ℂ, s.im = y → st M (k + 1) ≤ s.arg → s.arg ≤ st M n → (Complex.log s).re < 0 := fun s hs h1 h2 =>
    small s hs (Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (h2.trans (st_half n).le) (a2.2.trans_le h1))
  have c3 : ∀ s : ℂ, s.im = y → (Complex.log s).re ≠ 0 ∨ ∀ j, s.arg ≠ st M j := fun s hs => by
    by_cases h1 : (Complex.log s).re = 0
    · right
      have h2 : ‖s‖ = 1 := by
        rw [re1] at h1
        exact Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.mpr (ne0 s hs)) h1
      have h3 := sin1 s hs
      rw [h2, one_mul] at h3
      exact not_slot h3
    · exact Or.inl h1
  have hL : D.LiftOn (Ln 0 y) (D.ql p) (fun s => D.NN M n a f m (Complex.log s)) := by
    constructor
    · intro s hs
      have hs' := pt1 s hs
      have h1 : ContinuousAt (D.NN M n a f m) (Complex.log s) := by
        refine NN_cont hM h ha m _ ?_ ?_ ?_ ?_
        · rw [im1]; exact (arg1 s hs').2
        · rw [im1, hkn]; exact c1 s hs'
        · rw [im1, hkn]; exact fun h1 h2 => Or.inl (c2 s hs' h1 h2)
        · rw [im1]; exact fun _ => c3 s hs'
      have h2 : ContinuousAt Complex.log s := continuousAt_clog (Or.inr (by rw [hs']; exact hy0.ne'))
      exact (ContinuousAt.comp (g := D.NN M n a f m) h1 h2).continuousWithinAt
    · intro s hs
      have hs' := pt1 s hs
      rw [NN_P h m (by rw [im1]; exact c3 s hs'), qe, Complex.exp_log (ne0 s hs')]; rfl
  refine ⟨fun s hs => ?_, 0, f, Real.exp 0, _, h.ch hM hp, le_rfl, hL, fun s hs hX => ?_, fun s hs hX => ?_⟩
  · have hs' := pt1 s hs
    have := qe_Q hM hp (w := Complex.log s) (by rw [im1]; exact c3 s hs')
    rwa [qe, Complex.exp_log (ne0 s hs')] at this
  · have hs' := pt1 s hs
    rw [ptX, Real.exp_zero] at hX
    have h1 : lm 0 s = Complex.log s := by simp [lm]
    rw [h1]
    refine NN_low m ?_
    rw [im1, hkn]
    have h2 : s.arg < Real.pi / 2 := (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith)))).2
    have h3 : 1 < ‖s‖ := hX.trans_le ((le_abs_self _).trans (Complex.abs_re_le_norm s))
    have h4 := sin1 s hs'
    have h5 : Real.sin s.arg < y := by
      have h6 := Real.sin_pos_of_pos_of_lt_pi (arg1 s hs').1 (arg1 s hs').2
      nlinarith
    refine lt_trans ?_ a2.2
    by_contra hc
    exact absurd h5 (not_lt.mpr (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h2.le (not_lt.mp hc)))
  · have hs' := pt1 s hs
    rw [ptX, Real.exp_zero] at hX
    have h2 : Real.pi / 2 < s.arg := by
      by_contra hc
      have h3 : 0 ≤ Real.cos s.arg := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [(arg1 s hs').1]) (not_lt.mp hc)
      have h4 := Complex.norm_mul_cos_arg s
      have := mul_nonneg (norm_nonneg s) h3
      linarith
    beta_reduce
    rw [NN_high hM m (by rw [im1]; exact (st_half n).trans h2)]
    congr 2
    have h3 : 0 < Xc (0 + Real.pi) s := by rw [Xc_pi, ptX]; linarith
    refine log_eq (by rw [lm_exp _ (ne0 s hs'), Complex.exp_log (ne0 s hs')]) ?_
    have h4 := abs_lt.mp (lm_im h3)
    have h5 := arg1 s hs'
    rw [im1, abs_lt]; constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]

/-- a factorization with additive ranks is realized by a base point: the elements of `n+1` parallel lines -/
theorem web_lines (hBG : BGSplit) {n : ℕ} (r : Fin n → W) (hr : ∑ i, D.cod (r i) = Fintype.card σ) (hc : (List.ofFn r).prod = D.c) :
    ∃ (p : σ → ℂ) (t : Fin (n + 1) → ℝ) (w : Fin (n + 1) → W), StrictAnti t ∧ (∀ i, D.Free p 0 (t i) ∧ D.Om p 0 (t i) (w i)) ∧ w 0 = 1 ∧ ∀ i : Fin n, w i.succ = (r i)⁻¹ * w i.castSucc := by
  have hM : 1 ≤ n + (3 * n + 4) := by omega
  let Y : Fin (n + (3 * n + 4)) → W := Fin.append (fun j => r (Fin.rev j)) (fun _ => 1)
  have hY1 : ∀ j : Fin n, Y (Fin.castAdd _ j) = r (Fin.rev j) := fun j => by simp [Y]
  have hY2 : ∀ j, Y (Fin.natAdd n j) = 1 := fun j => by simp [Y]
  have hrp : rp Y = D.c := by
    rw [rp]
    have e1 : List.ofFn Y = List.ofFn (fun j => r (Fin.rev j)) ++ List.ofFn (fun _ : Fin (3 * n + 4) => (1 : W)) := List.ofFn_fin_append _ _
    have e2 : (List.ofFn (fun j => r (Fin.rev j))) = (List.ofFn r).reverse := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2; simp [Fin.rev]; congr 1; ext; simp; omega
    rw [e1, e2, List.reverse_append, List.reverse_reverse, List.prod_append, hc]
    simp
  have hlen : D.cod (pr (D.lab hM Y) (n + (3 * n + 4)) * D.c) + ∑ i ∈ Finset.range (n + (3 * n + 4)), D.cod (D.lab hM Y (i + 1)) = Fintype.card σ := by
    rw [pr_lab, sum_lab, hrp, inv_mul_cancel, cod_one, Fin.sum_univ_add]
    simp only [hY1, hY2, cod_one]
    have e3 : ∑ j : Fin n, D.cod (r (Fin.rev j)) = Fintype.card σ := by rw [← hr]; exact Equiv.sum_comp Fin.revPerm (fun j => D.cod (r j))
    rw [e3]; simp
  obtain ⟨p, f, hf, hp⟩ := sur hBG hM (D.lab_per hM Y) hlen
  set a := D.lab hM Y with ha
  have ha1 : ∀ j : Fin n, a ((j : ℕ) + 1) = (r (Fin.rev j))⁻¹ := fun j => by
    have := D.lab_succ hM Y (Fin.castAdd _ j)
    rw [hY1] at this; simpa using this
  have hMM : n + (3 * n + 4) = 4 * n + 4 := by ring
  have ha2 : ∀ j : ℤ, (n : ℤ) < j → st (n + (3 * n + 4)) j < Real.pi → a j = 1 := by
    intro j h1 h2
    have h3 : j < n + (3 * n + 4) := by
      by_contra hc
      push Not at hc
      have h4 : (0 : ℝ) < ((n + (3 * n + 4) : ℕ) : ℝ) := by positivity
      have h5 : ((n + (3 * n + 4) : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hc
      rw [st, div_lt_iff₀ h4] at h2
      nlinarith [Real.pi_pos]
    have := D.lab_succ hM Y (Fin.natAdd n ⟨(j - 1 - n).toNat, by omega⟩)
    rw [hY2] at this
    rw [inv_one] at this
    rw [ha, ← this]; congr 1; simp; omega
  clear_value a
  clear hlen hrp ha hY1 hY2 hM
  rw [hMM] at hf hp ha2
  have key := fun i : Fin (n + 1) => web_Om hf hp ha2 (m := i) (by omega)
  have ht : StrictAnti fun i : Fin (n + 1) => Real.sin (al (4 * n + 4) (n - (i : ℕ))) := by
    intro i j hij
    refine Real.sin_lt_sin_of_lt_of_le_pi_div_two ?_ (al_lt (by omega)).le ?_
    · linarith [al_pos (show 1 ≤ 4 * n + 4 by omega) (n - (j : ℕ)), Real.pi_pos]
    · have h1 : ((n - (j : ℕ) : ℕ) : ℝ) < ((n - (i : ℕ) : ℕ) : ℝ) := by exact_mod_cast (by have := Fin.lt_def.mp hij; omega : n - (j : ℕ) < n - (i : ℕ))
      have := Real.pi_pos
      unfold al; gcongr
  have hAA : ∀ i : Fin n, AA n a ((i : ℕ) + 1) = (r i)⁻¹ * AA n a i := fun i => by
    rw [AA]
    have h1 := ha1 (Fin.rev i)
    rw [Fin.rev_rev] at h1
    rw [← h1]; congr 2; rw [Fin.val_rev]; omega
  exact ⟨p, _, fun i => AA n a (i : ℕ), ht, key, rfl, fun i => by beta_reduce; rw [Fin.val_castSucc, Fin.val_succ, hAA]⟩

/-- each factorization in `n` elements of rank 1 is the tuple of a good base point -/
theorem web_tup (hBG : BGSplit) {n : ℕ} (hn : n = Fintype.card σ) (r : Fin n → W) (hr : ∀ i, D.cod (r i) = 1) (hc : (List.ofFn r).prod = D.c) :
    ∃ p, D.Good p ∧ D.Cl p (List.ofFn r) := by
  obtain ⟨p, t, w, ht, key, -, hw⟩ := web_lines hBG r (by simp [hr, hn]) hc
  have hne : ∀ i : Fin n, w i.castSucc ≠ w i.succ := fun i he => by
    rw [hw] at he
    have h1 : (r i)⁻¹ = 1 := right_eq_mul.mp he
    have h2 := hr i
    rw [inv_eq_one.mp h1, cod_one] at h2; exact absurd h2 (by norm_num)
  obtain ⟨L, h1, h2, h3⟩ := recog hn ht (fun i => (key i).1) (fun i => (key i).2) hne
  have h4 : L.map (D.rho p 0) = List.ofFn r := by
    rw [h3]; congr 1; funext i
    rw [hw]; group
  refine ⟨p, ⟨L.toFinset, by rw [List.toFinset_card_of_nodup h1.nodup, h2, hn], fun s hs => (h1.2 s).mp (by simpa using hs)⟩, ?_⟩
  obtain ⟨θ, L', b1, b2, b3⟩ := Srt_ex' (D := D) p Real.pi_pos (by linarith)
  exact ⟨θ, L', b1, b2, b3, by rw [← h4]; exact cmp b1 (by linarith) h1 b3⟩

/-- **Hurwitz transitivity** on the factorizations of `c` into `n` elements of rank 1 -/
theorem hurwitz (hBG : BGSplit) {n : ℕ} (hn : n = Fintype.card σ) (r r' : Fin n → W) (hr : ∀ i, D.cod (r i) = 1) (hc : (List.ofFn r).prod = D.c)
    (hr' : ∀ i, D.cod (r' i) = 1) (hc' : (List.ofFn r').prod = D.c) : HE (List.ofFn r) (List.ofFn r') := by
  obtain ⟨p, h1, h2⟩ := web_tup hBG hn r hr hc
  obtain ⟨p', h1', h2'⟩ := web_tup hBG hn r' hr' hc'
  obtain ⟨θ, L, a1, a2, a3, a4⟩ := h2
  obtain ⟨θ', L', b1, b2, b3, b4⟩ := (Cl_const h1 h1' _).mpr h2'
  exact (a4.trans (cmp' a1 a2 b1 b2 a3 b3)).trans b4.symm

end CDat

end NCL.CRG

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder Classical

namespace NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace CDat

open Rp

variable {W : Type} [Group W] [Fintype W] {D : CDat σ W}

theorem cod_rest (L : List ℂ) (Q : ℂ → Prop) (g : ℂ → W) (h : ∀ x ∈ L, D.cod (g x) ≤ 1) :
    D.cod (((L.filter fun x => decide (Q x)).map g).prod⁻¹ * (L.map g).prod) + (L.filter fun x => decide (Q x)).length ≤ L.length := by
  induction L with
  | nil => simp [cod_one]
  | cons x L ih =>
    have ih := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x (by simp)
    by_cases hQ : Q x
    · rw [List.filter_cons_of_pos (by simpa using hQ), List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, List.length_cons, List.length_cons]
      have e : (g x * ((L.filter fun x => decide (Q x)).map g).prod)⁻¹ * (g x * (L.map g).prod) = ((L.filter fun x => decide (Q x)).map g).prod⁻¹ * (L.map g).prod := by group
      rw [e]; omega
    · rw [List.filter_cons_of_neg (by simpa using hQ), List.map_cons, List.prod_cons, List.length_cons]
      set S := ((L.filter fun x => decide (Q x)).map g).prod
      have e : S⁻¹ * (g x * (L.map g).prod) = (S⁻¹ * g x * (S⁻¹)⁻¹) * (S⁻¹ * (L.map g).prod) := by group
      have := D.cod_mul (S⁻¹ * g x * (S⁻¹)⁻¹) (S⁻¹ * (L.map g).prod)
      rw [← e, cod_conj] at this
      omega

/-- `c` is a product of `n` elements of rank 1 -/
theorem c_fact (hBG : BGSplit) : ∃ r : Fin (Fintype.card σ) → W, (∀ i, D.cod (r i) = 1) ∧ (List.ofFn r).prod = D.c := by
  by_contra hcon
  push Not at hcon
  have h1 := red_count (D := D) hBG
  have h2 : cT (fun g => D.cod g = 1) (Fintype.card σ) (Fintype.card σ) D.c = 0 := by
    refine Finset.sum_eq_zero fun y _ => if_neg ?_
    rintro ⟨h3, h4, h5⟩
    have h6 : ∀ i, D.cod (y i) = 1 := by
      intro i
      refine (h3 i).resolve_left fun h7 => ?_
      have h8 : sz y < Fintype.card σ := by
        rw [sz]
        calc ∑ i, (if y i = 1 then 0 else 1) < ∑ _i : Fin (Fintype.card σ), 1 := Finset.sum_lt_sum (fun i _ => by split_ifs <;> omega) ⟨i, Finset.mem_univ _, by rw [if_pos h7]; omega⟩
          _ = Fintype.card σ := by simp
      omega
    refine hcon (fun i => y (Fin.rev i)) (fun i => h6 _) ?_
    rw [← h5, rp]; congr 1
    refine List.ext_getElem (by simp) fun i a1 a2 => ?_
    rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_ofFn]
    congr 1; apply Fin.ext
    simp only [List.length_ofFn, Fin.val_rev]; omega
  rw [h2, zero_mul] at h1
  exact (mul_ne_zero (Nat.factorial_ne_zero _) (pow_ne_zero _ D.h_pos.ne')) h1.symm

theorem good_ex (hBG : BGSplit) : ∃ z, D.Good z := by
  obtain ⟨r, h1, h2⟩ := c_fact (D := D) hBG
  obtain ⟨p, hp, -⟩ := web_tup hBG rfl r h1 h2
  exact ⟨p, hp⟩

/-- the good points are dense -/
theorem good_dense (hBG : BGSplit) (p : σ → ℂ) {N : Set (σ → ℂ)} (hN : N ∈ 𝓝 p) : ∃ z ∈ N, D.Good z := by
  obtain ⟨z1, h1⟩ := good_ex (D := D) hBG
  have hf := bad_finite (v := p - z1) h1
  have hc : Continuous fun t : ℂ => z1 + t • (p - z1) := by fun_prop
  have e1 : z1 + (1 : ℂ) • (p - z1) = p := by rw [one_smul]; abel
  have h2 : ∀ᶠ t in 𝓝[≠] (1 : ℂ), z1 + t • (p - z1) ∈ N := (hc.tendsto 1).eventually (by rw [e1]; exact hN) |>.filter_mono nhdsWithin_le_nhds
  have h3 : ∀ᶠ t in 𝓝[≠] (1 : ℂ), D.Good (z1 + t • (p - z1)) := by
    have h4 : {t : ℂ | ¬ D.Good (z1 + t • (p - z1))}ᶜ ∈ 𝓝[≠] (1 : ℂ) := by
      have h5 : ({t : ℂ | ¬ D.Good (z1 + t • (p - z1))} \ {1})ᶜ ∈ 𝓝 (1 : ℂ) := (hf.subset Set.diff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
      filter_upwards [mem_nhdsWithin_of_mem_nhds h5, self_mem_nhdsWithin] with t a1 a2
      exact fun a3 => a1 ⟨a3, a2⟩
    filter_upwards [h4] with t ht
    by_contra h5; exact ht h5
  obtain ⟨t, a1, a2⟩ := (h2.and h3).exists
  exact ⟨_, a1, a2⟩

/-- a factor with additive ranks is a product of as many elements of rank 1 as its rank -/
theorem rank_len (hBG : BGSplit) {w : W} (h : D.cod w + D.cod (w⁻¹ * D.c) = Fintype.card σ) : ∃ l : List W, (∀ x ∈ l, D.cod x = 1) ∧ l.length = D.cod w ∧ l.prod = w := by
  obtain ⟨p, t, u, -, key, h0, hu⟩ := web_lines (D := D) hBG (n := 2) ![w, w⁻¹ * D.c] (by rw [Fin.sum_univ_two]; exact h) (by simp [List.ofFn_succ])
  have hu1 : u 1 = w⁻¹ := by
    have := hu 0
    rw [show (Fin.succ (0 : Fin 2)) = 1 from rfl, show (Fin.castSucc (0 : Fin 2)) = 0 from rfl, h0] at this
    simpa using this
  obtain ⟨hF, hO⟩ := key 1
  rw [hu1] at hO
  obtain ⟨w', hw'⟩ := Om_near hF
  have e1 : w' = w⁻¹ := (hw'.self_of_nhds.2).uniq hO hF
  rw [e1] at hw'
  obtain ⟨z, hz, hg⟩ := good_dense (D := D) hBG p hw'
  obtain ⟨θ, L, a1, a2, a3⟩ := Srt_ex' (D := D) z Real.pi_pos (by linarith)
  have h1 := prodY a1 (by linarith) hz.2 hz.1 a3
  rw [inv_inv] at h1
  have hc1 := rho_refl a3 (hg.len a3)
  have h2 := cod_rest (D := D) L (fun r => t 1 < Yc 0 r) (D.rho z θ) (fun x hx => (hc1 x hx).le)
  rw [← h1, rho_prod a3, hg.len a3] at h2
  set l := (L.filter fun r => decide (t 1 < Yc 0 r)).map (D.rho z θ) with hl
  have h3 : ∀ x ∈ l, D.cod x = 1 := fun x hx => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    exact hc1 s (List.mem_of_mem_filter hs)
  have h4 := cod_list (D := D) l
  have h5 : (l.map D.cod).sum = l.length := by
    rw [List.map_congr_left (g := fun _ => 1) h3]; simp
  rw [h5, ← h1] at h4
  have h6 : l.length = (L.filter fun r => decide (t 1 < Yc 0 r)).length := by rw [hl, List.length_map]
  exact ⟨l, h3, by omega, h1.symm⟩

end CDat

end NCL.CRG

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

open scoped ComplexOrder

namespace NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace CDat

open Rp

variable {W : Type} [Group W] [Fintype W] {D : CDat σ W}

/-- each factor of a rank-additive factorization of `c` is a product of as many elements of rank 1 as its rank -/
theorem factor_len (hBG : BGSplit) {L : List W} (hL : L.prod = D.c) (h : (L.map D.cod).sum = Fintype.card σ) :
    ∀ v ∈ L, ∃ l : List W, (∀ x ∈ l, D.cod x = 1) ∧ l.length = D.cod v ∧ l.prod = v := by
  intro v hv
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hv
  rw [List.prod_append, List.prod_cons] at hL
  rw [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at h
  have h1 := cod_list (D := D) A
  have h2 := cod_list (D := D) B
  have e1 : (A.prod * v * A.prod⁻¹)⁻¹ * D.c = A.prod * B.prod := by rw [← hL]; group
  have h3 := D.cod_mul A.prod B.prod
  have h4 := D.cod_mul (A.prod * v * A.prod⁻¹) (A.prod * B.prod)
  have e2 : A.prod * v * A.prod⁻¹ * (A.prod * B.prod) = D.c := by rw [← hL]; group
  rw [e2, D.cod_c, cod_conj] at h4
  obtain ⟨l, a1, a2, a3⟩ := rank_len (D := D) hBG (w := A.prod * v * A.prod⁻¹) (by rw [e1, cod_conj]; omega)
  have hp : ∀ l : List W, (l.map fun x => A.prod⁻¹ * x * A.prod).prod = A.prod⁻¹ * l.prod * A.prod := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih => rw [List.map_cons, List.prod_cons, ih, List.prod_cons]; group
  refine ⟨l.map fun x => A.prod⁻¹ * x * A.prod, fun x hx => ?_, by rw [List.length_map, a2, cod_conj], ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := D.cod_conj A.prod⁻¹ y
    rw [inv_inv] at this; rw [this]; exact a1 y hy
  · rw [hp, a3]; group

end CDat

end NCL.CRG

namespace ComplexParking

open NCL NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

/-- a braid (Hurwitz) move: `(…, a, b, …) ↦ (…, a b a⁻¹, a, …)` -/
def BraidMove {G : Type} [Group G] (l l' : List G) : Prop :=
  ∃ (l1 : List G) (a b : G) (l2 : List G), l = l1 ++ a :: b :: l2 ∧ l' = l1 ++ (a * b * a⁻¹) :: a :: l2

/-- the orbits of the braid group: the equivalence relation generated by the moves -/
def BraidEq {G : Type} [Group G] : List G → List G → Prop := Relation.EqvGen BraidMove

/-- **the orbit of Corollary 12**: the braid group acts transitively on the factorizations of `c` in `n` reflections -/
theorem single_orbit (hW : IsFinIrr W) {h : ℕ} (hD : IsDuality W h) {c : W} (hc : IsRegFor W c (Complex.exp (2 * Real.pi * Complex.I / h)))
    {t t' : Fin n → W} (ht : ∀ i, IsRefl (t i)) (htc : (List.ofFn t).prod = c) (ht' : ∀ i, IsRefl (t' i)) (htc' : (List.ofFn t').prod = c) :
    BraidEq (List.ofFn t) (List.ofFn t') := by
  classical
  haveI := hW.finite
  haveI := Fintype.ofFinite W
  obtain ⟨D, hDh, hDc, hR⟩ := exists_datum hW hD hc
  exact CDat.hurwitz (D := D) bgSplit (by simp) t t' (fun i => (cod_rank hR _).trans (ht i)) (htc.trans hDc.symm) (fun i => (cod_rank hR _).trans (ht' i)) (htc'.trans hDc.symm)

/-- `c` is a product of `n` reflections and of no fewer: duality and a regular element give the hypothesis (C) -/
theorem coxeter_length (hW : IsFinIrr W) {h : ℕ} (hD : IsDuality W h) {c : W} (hc : IsRegFor W c (Complex.exp (2 * Real.pi * Complex.I / h))) :
    (∃ t : Fin n → W, (∀ i, IsRefl (t i)) ∧ (List.ofFn t).prod = c) ∧ ∀ l : List W, (∀ x ∈ l, IsRefl x) → l.prod = c → n ≤ l.length := by
  classical
  haveI := hW.finite
  haveI := Fintype.ofFinite W
  obtain ⟨D, hDh, hDc, hR⟩ := exists_datum hW hD hc
  constructor
  · obtain ⟨r, h1, h2⟩ := CDat.c_fact (D := D) bgSplit
    have e : Fintype.card (Fin n) = n := Fintype.card_fin n
    refine ⟨fun i => r (Fin.cast e.symm i), fun i => (cod_rank hR _).symm.trans (h1 _), ?_⟩
    rw [← hDc, ← h2]; congr 1
    refine List.ext_getElem (by simp) fun i a1 a2 => ?_
    rw [List.getElem_ofFn, List.getElem_ofFn]; rfl
  · intro l h1 h2
    have h3 := CDat.cod_list (D := D) l
    rw [h2, ← hDc, D.cod_c, Fintype.card_fin, List.map_congr_left (g := fun _ => 1) (fun x hx => (cod_rank hR x).trans (h1 x hx))] at h3
    simpa using h3

/-- the reflection length (`⊤` for an element that is not a product of reflections) -/
noncomputable def rlen (w : W) : ℕ∞ := ⨅ l : {l : List W // (∀ x ∈ l, IsRefl x) ∧ l.prod = w}, (l.1.length : ℕ∞)

theorem rlen_le {w : W} {l : List W} (h1 : ∀ x ∈ l, IsRefl x) (h2 : l.prod = w) : rlen w ≤ l.length := iInf_le (fun l : {l : List W // (∀ x ∈ l, IsRefl x) ∧ l.prod = w} => (l.1.length : ℕ∞)) ⟨l, h1, h2⟩

theorem rank_inv [Finite W] (w : W) : (1 - mat w⁻¹).rank = (1 - mat w).rank := by
  have h1 : mat w⁻¹ * mat w = 1 := by
    change (((w⁻¹ * w : W) : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = 1
    rw [inv_mul_cancel]; rfl
  have h2 : mat w * mat w⁻¹ = 1 := by
    change (((w * w⁻¹ : W) : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = 1
    rw [mul_inv_cancel]; rfl
  have h3 : IsUnit (-mat w⁻¹).det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    exact ⟨⟨-mat w⁻¹, -mat w, by simp [h1], by simp [h2]⟩, rfl⟩
  have h4 : 1 - mat w⁻¹ = (-mat w⁻¹) * (1 - mat w) := by rw [mul_sub, mul_one, neg_mul, h1]; abel
  rw [h4, Matrix.rank_mul_eq_right_of_isUnit_det _ _ h3]

theorem rlen_inv_le [Finite W] (w : W) : rlen w⁻¹ ≤ rlen w := by
  refine le_iInf fun l => ?_
  have := rlen_le (w := w⁻¹) (l := (l.1.map fun x => x⁻¹).reverse) (fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
    rw [IsRefl, rank_inv]; exact l.2.1 y hy) (by rw [← List.prod_inv_reverse, l.2.2])
  simpa using this

theorem rlen_inv [Finite W] (w : W) : rlen w⁻¹ = rlen w := le_antisymm (rlen_inv_le w) (by have := rlen_inv_le w⁻¹; rwa [inv_inv] at this)

/-- additive lengths are the same as additive ranks for the factorizations of `c` -/
theorem rlen_add (hW : IsFinIrr W) {h : ℕ} (hD : IsDuality W h) {c : W} (hc : IsRegFor W c (Complex.exp (2 * Real.pi * Complex.I / h))) {k : ℕ} {v : Fin k → W}
    (hv : (List.ofFn v).prod = c) : ∑ i, rlen (v i) = n ↔ ∑ i, (1 - mat (v i)).rank = n := by
  classical
  haveI := hW.finite
  haveI := Fintype.ofFinite W
  obtain ⟨D, hDh, hDc, hR⟩ := exists_datum hW hD hc
  have low : ∀ w : W, ((1 - mat w).rank : ℕ∞) ≤ rlen w := fun w => le_iInf fun l => by
    have h3 := CDat.cod_list (D := D) l.1
    rw [l.2.2, cod_rank hR, List.map_congr_left (g := fun _ => 1) (fun x hx => (cod_rank hR x).trans (l.2.1 x hx))] at h3
    exact_mod_cast (by simpa using h3)
  have sum1 : ((List.ofFn v).map D.cod).sum = ∑ i, (1 - mat (v i)).rank := by
    rw [List.map_ofFn, List.sum_ofFn]; exact Finset.sum_congr rfl fun i _ => cod_rank hR _
  have h1 : n ≤ ∑ i, (1 - mat (v i)).rank := by
    have h3 := CDat.cod_list (D := D) (List.ofFn v)
    rwa [hv, ← hDc, D.cod_c, Fintype.card_fin, sum1] at h3
  constructor
  · intro h2
    refine le_antisymm ?_ h1
    have h3 : ((∑ i, (1 - mat (v i)).rank : ℕ) : ℕ∞) ≤ n := by
      rw [← h2, Nat.cast_sum]; exact Finset.sum_le_sum fun i _ => low _
    exact_mod_cast h3
  · intro h2
    have h3 := CDat.factor_len (D := D) bgSplit (L := List.ofFn v) (hv.trans hDc.symm) (by rw [sum1, h2, Fintype.card_fin])
    have h4 : ∀ i, rlen (v i) = ((1 - mat (v i)).rank : ℕ∞) := fun i => by
      refine le_antisymm ?_ (low _)
      obtain ⟨l, a1, a2, a3⟩ := h3 (v i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
      have := rlen_le (fun x hx => (cod_rank hR x).symm.trans (a1 x hx)) a3
      rwa [a2, cod_rank hR] at this
    rw [Finset.sum_congr rfl fun i _ => h4 i, ← Nat.cast_sum, h2]

/-- the same for an element that is regular for the inverse root of unity -/
theorem rlen_add' (hW : IsFinIrr W) {h : ℕ} (hD : IsDuality W h) {c : W} (hc : IsRegFor W c (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹) {k : ℕ} {v : Fin k → W}
    (hv : (List.ofFn v).prod = c) : ∑ i, rlen (v i) = n ↔ ∑ i, (1 - mat (v i)).rank = n := by
  haveI := hW.finite
  have h1 : IsRegFor W c⁻¹ (Complex.exp (2 * Real.pi * Complex.I / h)) := by
    obtain ⟨x, h2, h3⟩ := hc
    refine ⟨x, h2, ?_⟩
    have h4 : mat c⁻¹ * mat c = 1 := by
      change (((c⁻¹ * c : W) : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = 1
      rw [inv_mul_cancel]; rfl
    have h5 : mat c⁻¹ *ᵥ (mat c *ᵥ x) = x := by rw [mulVec_mulVec, h4, one_mulVec]
    rw [h3, mulVec_smul] at h5
    rw [← h5, smul_smul, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_smul, h5]
  have h2 := rlen_add hW hD h1 (v := fun i => (v (Fin.rev i))⁻¹) (by
    have e : (List.ofFn fun i => (v (Fin.rev i))⁻¹) = ((List.ofFn v).map fun x => x⁻¹).reverse := by
      rw [List.map_ofFn, rev_ofFn]; rfl
    rw [e, ← List.prod_inv_reverse, hv])
  simp only [rlen_inv, rank_inv] at h2
  have e1 : ∑ i, rlen (v (Fin.rev i)) = ∑ i, rlen (v i) := Equiv.sum_comp Fin.revPerm fun i => rlen (v i)
  have e2 : ∑ i, (1 - mat (v (Fin.rev i))).rank = ∑ i, (1 - mat (v i)).rank := Equiv.sum_comp Fin.revPerm fun i => (1 - mat (v i)).rank
  rwa [e1, e2] at h2

/-- the parking functions with the reflection length, as in the source -/
def LPark (c : W) (k : ℕ) : Set (Set W × (Fin (k + 1) → W)) :=
  {a | (∃ u, a.1 = cosetFix u (a.2 0)) ∧ (List.ofFn a.2).prod = c ∧ ∑ i, rlen (a.2 i) = n}

theorem LPark_eq (hW : IsFinIrr W) {h : ℕ} (hD : IsDuality W h) {c : W} (hc : IsRegFor W c (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹) (k : ℕ) : LPark c k = RPark c k := by
  ext a
  exact and_congr_right fun _ => and_congr_right fun h1 => rlen_add' hW hD hc h1

/-- **Theorem B (2)** with reflection lengths -/
theorem parking_len (hW : IsFinIrr W) {h : ℕ} (hh : 1 ≤ h) (hD : IsDuality W h) {c : W} (hc : IsRegFor W c (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹) (m : ℕ)
    {θ' : Fin n → MvPolynomial (Fin n) ℂ} (hθ' : IsGoodMap W ((m + 1) * h + 1) θ') :
    ∃ Φ : (Fin n → ℂ) → Set W × (Fin (m + 2) → W), Set.BijOn Φ (VT θ') (LPark c (m + 1)) ∧
        (∀ w : W, ∀ x ∈ VT θ', mat w *ᵥ x ∈ VT θ' ∧ Φ (mat w *ᵥ x) = Ract w (Φ x)) ∧
        (∀ x ∈ VT θ', om (m + 1) h • x ∈ VT θ' ∧ Φ (om (m + 1) h • x) = Rgen c (Φ x)) := by
  rw [LPark_eq hW hD hc]; exact parking_all hW hh hD hc m hθ'

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

open scoped ComplexOrder

namespace NCAut

/-- an isomorphism of subfields extends to algebraically closed fields of the same uncountable cardinality -/
theorem ext_iso (K E F : Type) [Field K] [Countable K] [Field E] [Field F] [IsAlgClosed E] [IsAlgClosed F] [Algebra K E] [Algebra K F]
    (hE : Cardinal.aleph0 < Cardinal.mk E) (hEF : Cardinal.mk E = Cardinal.mk F) : ∃ τ : E ≃+* F, ∀ k, τ (algebraMap K E k) = algebraMap K F k := by
  obtain ⟨ι, v, hv⟩ := exists_isTranscendenceBasis' K E
  obtain ⟨κ, w, hw⟩ := exists_isTranscendenceBasis' K F
  have hK : Cardinal.mk K ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  have c1 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt v hv hK hE
  have c2 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt w hw hK (hEF ▸ hE)
  simp only [Cardinal.lift_id] at c1 c2
  obtain ⟨e⟩ := Cardinal.eq.mp (c1.symm.trans (hEF.trans c2))
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis w hw
  let e' : Algebra.adjoin K (Set.range v) ≃ₐ[K] Algebra.adjoin K (Set.range w) := (hv.1.aevalEquiv.symm.trans (MvPolynomial.renameEquiv K e)).trans hw.1.aevalEquiv
  refine ⟨IsAlgClosure.equivOfEquiv E F e'.toRingEquiv, fun k => ?_⟩
  have h1 := IsAlgClosure.equivOfEquiv_algebraMap E F e'.toRingEquiv (algebraMap K _ k)
  have h2 : e'.toRingEquiv (algebraMap K _ k) = algebraMap K _ k := e'.commutes k
  rw [h2] at h1; exact h1

/-- two primitive roots of unity of the same order are related by a field automorphism -/
theorem exists_aut {N : ℕ} (hN : 0 < N) {ω lam : ℂ} (h1 : IsPrimitiveRoot ω N) (h2 : IsPrimitiveRoot lam N) : ∃ τ : ℂ ≃+* ℂ, τ ω = lam := by
  haveI : Fact (Irreducible (Polynomial.cyclotomic N ℚ)) := ⟨Polynomial.cyclotomic.irreducible_rat hN⟩
  have hr : ∀ {x : ℂ}, IsPrimitiveRoot x N → Polynomial.eval₂ (algebraMap ℚ ℂ) x (Polynomial.cyclotomic N ℚ) = 0 := fun {x} hx => by
    rw [Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact hx.isRoot_cyclotomic hN
  let K := AdjoinRoot (Polynomial.cyclotomic N ℚ)
  let i1 : K →+* ℂ := AdjoinRoot.lift (algebraMap ℚ ℂ) ω (hr h1)
  let i2 : K →+* ℂ := AdjoinRoot.lift (algebraMap ℚ ℂ) lam (hr h2)
  haveI : Countable K := by
    have hs : Function.Surjective (AdjoinRoot.mk (Polynomial.cyclotomic N ℚ)) := AdjoinRoot.mk_surjective
    haveI : Countable (Polynomial ℚ) := by
      rw [← Cardinal.mk_le_aleph0_iff]
      exact (Polynomial.cardinalMk_le_max).trans (by simp)
    exact hs.countable
  have hc : Cardinal.aleph0 < Cardinal.mk ℂ := by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  obtain ⟨τ, hτ⟩ := @ext_iso K ℂ ℂ _ _ _ _ _ _ i1.toAlgebra i2.toAlgebra hc rfl
  refine ⟨τ, ?_⟩
  have h3 := hτ (AdjoinRoot.root _)
  have e1 : (@algebraMap K ℂ _ _ i1.toAlgebra) (AdjoinRoot.root _) = ω := AdjoinRoot.lift_root (hr h1)
  have e2 : (@algebraMap K ℂ _ _ i2.toAlgebra) (AdjoinRoot.root _) = lam := AdjoinRoot.lift_root (hr h2)
  rw [e1, e2] at h3; exact h3

end NCAut

namespace ComplexParking

open NCL NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {n : ℕ}

section transport

variable (τ : ℂ ≃+* ℂ)

/-- coordinatewise -/
def tv (x : Fin n → ℂ) : Fin n → ℂ := fun i => τ (x i)

theorem tv_symm (x : Fin n → ℂ) : tv τ (tv τ.symm x) = x := funext fun i => τ.apply_symm_apply _

theorem symm_tv (x : Fin n → ℂ) : tv τ.symm (tv τ x) = x := funext fun i => τ.symm_apply_apply _

theorem tv_add (x y : Fin n → ℂ) : tv τ (x + y) = tv τ x + tv τ y := funext fun i => map_add τ _ _

theorem tv_smul (c : ℂ) (x : Fin n → ℂ) : tv τ (c • x) = τ c • tv τ x := funext fun i => map_mul τ _ _

theorem tv_zero : tv τ (0 : Fin n → ℂ) = 0 := funext fun i => map_zero τ

theorem tv_inj {x y : Fin n → ℂ} (h : tv τ x = tv τ y) : x = y := by rw [← symm_tv τ x, h, symm_tv]

theorem tv_mulVec (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) : tv τ (A *ᵥ x) = A.map τ *ᵥ tv τ x := by
  funext i; simp only [tv, mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]

/-- on the coefficients -/
noncomputable def tp (p : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℂ := MvPolynomial.map (τ : ℂ →+* ℂ) p

theorem tp_eval (p : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) : eval (tv τ x) (tp τ p) = τ (eval x p) := by
  rw [tp, eval_map]
  have := (eval₂_comp_left (τ : ℂ →+* ℂ) (RingHom.id ℂ) x p)
  rw [RingHom.comp_id] at this
  exact this.symm

theorem tp_eval' (p : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) : eval x (tp τ p) = τ (eval (tv τ.symm x) p) := by rw [← tp_eval, tv_symm]

theorem tp_symm (p : MvPolynomial (Fin n) ℂ) : tp τ (tp τ.symm p) = p := pext fun x => by
  rw [tp_eval', tp_eval', RingEquiv.apply_symm_apply]; congr 1; exact congrArg _ (tv_symm τ x)

theorem rank_le (A : Matrix (Fin n) (Fin n) ℂ) : (A.map τ).rank ≤ A.rank := by
  rw [Matrix.rank_eq_finrank_span_cols A, Matrix.rank_eq_finrank_span_cols]
  let b := Module.finBasis ℂ (Submodule.span ℂ (Set.range A.col))
  have h1 : Submodule.span ℂ (Set.range (A.map τ).col) ≤ Submodule.span ℂ (Set.range fun i => tv τ (b i : Fin n → ℂ)) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have h2 := b.sum_repr ⟨A.col j, Submodule.subset_span ⟨j, rfl⟩⟩
    have h3 : (∑ i, b.repr ⟨A.col j, Submodule.subset_span ⟨j, rfl⟩⟩ i • (b i : Fin n → ℂ)) = A.col j := by
      have := congrArg (Submodule.subtype _) h2
      rw [map_sum] at this
      exact this
    have h4 : (A.map τ).col j = ∑ i, τ (b.repr ⟨A.col j, Submodule.subset_span ⟨j, rfl⟩⟩ i) • tv τ (b i : Fin n → ℂ) := by
      funext s
      have := congrArg τ (congrFun h3 s)
      rw [Finset.sum_apply, map_sum] at this
      rw [Finset.sum_apply]
      refine Eq.trans ?_ (this.symm.trans (Finset.sum_congr rfl fun i _ => ?_))
      · rfl
      · rw [Pi.smul_apply, smul_eq_mul, map_mul]; rfl
    rw [h4]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine (Submodule.finrank_mono h1).trans ((finrank_range_le_card _).trans ?_)
  rw [Fintype.card_fin]

theorem rank_map (A : Matrix (Fin n) (Fin n) ℂ) : (A.map τ).rank = A.rank := by
  refine le_antisymm (rank_le τ A) ?_
  have := rank_le τ.symm (A.map τ)
  have e : (A.map τ).map τ.symm = A := by ext i j; simp
  rwa [e] at this

variable {W : Subgroup (GL (Fin n) ℂ)}

variable (W) in
/-- the conjugate group -/
def tW : Subgroup (GL (Fin n) ℂ) := W.map (Matrix.GeneralLinearGroup.map (τ : ℂ →+* ℂ))

theorem glmap_inj : Function.Injective (Matrix.GeneralLinearGroup.map (n := Fin n) (τ : ℂ →+* ℂ)) := fun g g' h => by
  ext i j
  have := congrFun (congrFun (congrArg (fun g : GL (Fin n) ℂ => (g : Matrix (Fin n) (Fin n) ℂ)) h) i) j
  exact τ.injective this

variable (W) in
noncomputable def ti : W ≃* tW τ W := W.equivMapOfInjective _ (glmap_inj τ)

theorem ti_mat (w : W) : mat (ti τ W w) = (mat w).map τ := rfl

theorem ti_act (w : W) (x : Fin n → ℂ) : mat (ti τ W w) *ᵥ tv τ x = tv τ (mat w *ᵥ x) := by rw [ti_mat, tv_mulVec]

theorem ti_act' (w : tW τ W) (x : Fin n → ℂ) : mat w *ᵥ x = tv τ (mat ((ti τ W).symm w) *ᵥ tv τ.symm x) := by
  rw [← ti_act, MulEquiv.apply_symm_apply, tv_symm]

theorem ti_refl (w : W) : (1 - mat (ti τ W w)).rank = (1 - mat w).rank := by
  rw [← rank_map τ (1 - mat w), ti_mat]; congr 1
  ext i j
  simp only [Matrix.map_apply, Matrix.sub_apply, map_sub, Matrix.one_apply]
  split_ifs <;> simp

theorem t_fin (h : IsFinIrr W) : IsFinIrr (tW τ W) := by
  haveI := h.finite
  refine ⟨Finite.of_equiv W (ti τ W).toEquiv, fun U hU => ?_, ?_⟩
  · let U' : Submodule ℂ (Fin n → ℂ) := ⟨⟨⟨{x | tv τ x ∈ U}, fun {a b} ha hb => by rw [Set.mem_setOf_eq, tv_add]; exact U.add_mem ha hb⟩, by rw [Set.mem_setOf_eq, tv_zero]; exact U.zero_mem⟩,
      fun c x hx => by change tv τ (c • x) ∈ U; rw [tv_smul]; exact U.smul_mem _ hx⟩
    have hm : ∀ x, x ∈ U' ↔ tv τ x ∈ U := fun _ => Iff.rfl
    rcases h.irr U' (fun w x hx => by rw [hm, ← ti_act]; exact hU _ _ hx) with h1 | h1
    · left
      rw [Submodule.eq_bot_iff]
      intro x hx
      have h2 : tv τ.symm x ∈ U' := by rw [hm, tv_symm]; exact hx
      rw [h1, Submodule.mem_bot] at h2
      rw [← tv_symm τ x, h2, tv_zero]
    · right
      rw [Submodule.eq_top_iff']
      intro x
      have h2 : tv τ.symm x ∈ U' := by rw [h1]; trivial
      rwa [hm, tv_symm] at h2
  · obtain ⟨w, hw⟩ := h.nontriv
    exact ⟨ti τ W w, fun h1 => hw ((ti τ W).map_eq_one_iff.mp h1)⟩

theorem t_equiv {F : Fin n → MvPolynomial (Fin n) ℂ} (h : IsEquiv W F) : IsEquiv (tW τ W) (fun s => tp τ (F s)) := fun w x => by
  have h1 := h ((ti τ W).symm w) (tv τ.symm x)
  have h2 : tv τ.symm (mat w *ᵥ x) = mat ((ti τ W).symm w) *ᵥ tv τ.symm x := by rw [ti_act', symm_tv]
  have h3 : (fun s => eval x (tp τ (F s))) = tv τ (fun s => eval (tv τ.symm x) (F s)) := funext fun s => tp_eval' τ _ _
  have h4 : (fun s => eval (mat w *ᵥ x) (tp τ (F s))) = tv τ (fun s => eval (tv τ.symm (mat w *ᵥ x)) (F s)) := funext fun s => tp_eval' τ _ _
  rw [h3, h4, h2, h1, ti_act', symm_tv]

theorem t_equiv_symm {F : Fin n → MvPolynomial (Fin n) ℂ} (h : IsEquiv (tW τ W) F) : IsEquiv W (fun s => tp τ.symm (F s)) := fun w x => by
  have h1 := h (ti τ W w) (tv τ x)
  have h3 : ∀ y, (fun s => eval y (tp τ.symm (F s))) = tv τ.symm (fun s => eval (tv τ y) (F s)) := fun y => funext fun s => tp_eval' τ.symm _ _
  rw [h3, h3, ← ti_act, h1]
  apply tv_inj τ
  rw [tv_symm, ← ti_act, tv_symm]

theorem tp_aeval (f : Fin n → MvPolynomial (Fin n) ℂ) (q : MvPolynomial (Fin n) ℂ) : tp τ (aeval f q) = aeval (fun i => tp τ (f i)) (tp τ q) := pext fun x => by
  rw [tp_eval', eval_aeval, eval_aeval, ← tp_eval]
  congr 1; congr 1; funext i; exact (tp_eval' τ _ _).symm

theorem t_dual {h : ℕ} (hD : IsDuality W h) : IsDuality (tW τ W) h := by
  obtain ⟨f, d, θ, ds, hf, hθ, hds⟩ := hD
  refine ⟨fun i => tp τ (f i), d, fun j s => tp τ (θ j s), ds, ⟨fun i => (hf.hom i).map _, fun i w x => ?_, fun p hp => ?_⟩, ⟨fun j s => (hθ.hom j s).map _, fun j => t_equiv τ (hθ.equiv j), fun F hF => ?_⟩, hds⟩
  · rw [tp_eval', tp_eval', ti_act', symm_tv, hf.inv]
  · obtain ⟨q, hq⟩ := hf.gen (tp τ.symm p) (fun w x => by
      rw [tp_eval', tp_eval']; congr 1
      change eval (tv τ (mat w *ᵥ x)) p = eval (tv τ x) p
      rw [← ti_act]; exact hp _ _)
    exact ⟨tp τ q, by rw [← tp_aeval, ← hq, tp_symm]⟩
  · obtain ⟨a, ha⟩ := hθ.gen (fun s => tp τ.symm (F s)) (t_equiv_symm τ hF)
    refine ⟨fun j => tp τ (a j), fun s => ?_⟩
    have h1 := congrArg (tp τ) (ha s)
    rw [tp_symm] at h1
    rw [h1, tp, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    exact congrArg (· * _) (tp_aeval τ f (a j))

theorem t_reg {c : W} {ζ : ℂ} (h : IsRegFor W c ζ) : IsRegFor (tW τ W) (ti τ W c) (τ ζ) := by
  obtain ⟨v, h1, h2⟩ := h
  refine ⟨tv τ v, fun w hw => ?_, by rw [ti_act, h2, tv_smul]⟩
  rw [ti_act', symm_tv] at hw
  exact (ti τ W).symm.map_eq_one_iff.mp (h1 _ (tv_inj τ hw))

theorem t_VT (θ : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) : tv τ x ∈ VT (fun i => tp τ (θ i)) ↔ x ∈ VT θ := by
  refine forall_congr' fun i => ?_
  rw [tp_eval]; exact τ.injective.eq_iff

theorem t_good {D : ℕ} {θ : Fin n → MvPolynomial (Fin n) ℂ} (h : IsGoodMap W D θ) : IsGoodMap (tW τ W) D (fun i => tp τ (θ i)) := by
  refine ⟨fun i => (h.hom i).map _, fun x hx => ?_, t_equiv τ h.equiv, fun x hx => ?_⟩
  · have := h.zero (tv τ.symm x) fun i => τ.injective (by rw [← tp_eval', map_zero]; exact hx i)
    rw [← tv_symm τ x, this, tv_zero]
  · have h1 := h.simple (tv τ.symm x) ((t_VT τ θ _).mp (by rw [tv_symm]; exact hx))
    have h2 : (Matrix.of fun i j => eval x (pderiv j (tp τ (θ i) - X i))) = (Matrix.of fun i j => eval (tv τ.symm x) (pderiv j (θ i - X i))).map τ := by
      ext i j
      rw [Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, ← tp_eval, tv_symm]
      congr 1
      rw [tp, tp, ← pderiv_map]; congr 1
      rw [map_sub, MvPolynomial.map_X]
    rw [h2]
    have h3 := RingHom.map_det (τ : ℂ →+* ℂ) (Matrix.of fun i j => eval (tv τ.symm x) (pderiv j (θ i - X i)))
    intro h4
    exact h1 (τ.injective (by rw [map_zero]; exact h3.trans h4))

theorem ti_refl' (w : W) : IsRefl (ti τ W w) ↔ IsRefl w := by rw [IsRefl, IsRefl, ti_refl]

theorem ti_rlen (w : W) : rlen (ti τ W w) = rlen w := by
  refine le_antisymm (le_iInf fun l => ?_) (le_iInf fun l => ?_)
  · have := rlen_le (w := ti τ W w) (l := l.1.map (ti τ W)) (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact (ti_refl' τ y).mpr (l.2.1 y hy)) (by rw [← map_list_prod, l.2.2])
    simpa using this
  · have := rlen_le (w := w) (l := l.1.map (ti τ W).symm) (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      rw [← ti_refl' τ, MulEquiv.apply_symm_apply]; exact l.2.1 y hy) (by rw [← map_list_prod, l.2.2, MulEquiv.symm_apply_apply])
    simpa using this

/-- transport of a labelled coset -/
def tl {G G' : Type} [Group G] [Group G'] (e : G ≃* G') {k : ℕ} (a : Set G × (Fin k → G)) : Set G' × (Fin k → G') := ({g | e.symm g ∈ a.1}, fun i => e (a.2 i))

theorem tl_symm {G G' : Type} [Group G] [Group G'] (e : G ≃* G') {k : ℕ} (a : Set G' × (Fin k → G')) : tl e (tl e.symm a) = a := by
  refine Prod.ext (Set.ext fun g => ?_) (funext fun i => ?_)
  · change e.symm.symm (e.symm g) ∈ a.1 ↔ _; simp
  · change e (e.symm (a.2 i)) = _; simp

theorem symm_tl {G G' : Type} [Group G] [Group G'] (e : G ≃* G') {k : ℕ} (a : Set G × (Fin k → G)) : tl e.symm (tl e a) = a := by
  refine Prod.ext (Set.ext fun g => ?_) (funext fun i => ?_)
  · change e.symm (e.symm.symm g) ∈ a.1 ↔ _; simp
  · change e.symm (e (a.2 i)) = _; simp

theorem t_coset (u x : W) (g : W) : ti τ W g ∈ cosetFix (ti τ W u) (ti τ W x) ↔ g ∈ cosetFix u x := by
  constructor
  · rintro ⟨t, h1, h2⟩
    refine ⟨(ti τ W).symm t, fun y hy => ?_, (ti τ W).injective (by rw [h2, map_mul, MulEquiv.apply_symm_apply])⟩
    have h3 := h1 (tv τ y) (by rw [ti_act, hy])
    rw [ti_act', symm_tv] at h3; exact tv_inj τ h3
  · rintro ⟨t, h1, rfl⟩
    refine ⟨ti τ W t, fun y hy => ?_, map_mul _ _ _⟩
    have h3 : mat x *ᵥ tv τ.symm y = tv τ.symm y := tv_inj τ (by rw [← ti_act, tv_symm]; exact hy)
    have h4 := h1 _ h3
    have h5 := ti_act τ t (tv τ.symm y)
    rw [tv_symm, h4, tv_symm] at h5; exact h5

theorem t_LPark {c : W} {k : ℕ} (a : Set W × (Fin (k + 1) → W)) : tl (ti τ W) a ∈ LPark (ti τ W c) k ↔ a ∈ LPark c k := by
  have e1 : (List.ofFn (tl (ti τ W) a).2).prod = ti τ W (List.ofFn a.2).prod := by
    rw [map_list_prod, List.map_ofFn]; rfl
  have e2 : ∑ i, rlen ((tl (ti τ W) a).2 i) = ∑ i, rlen (a.2 i) := Finset.sum_congr rfl fun i _ => ti_rlen τ _
  refine and_congr ?_ (and_congr ?_ ?_)
  · constructor
    · rintro ⟨u, hu⟩
      refine ⟨(ti τ W).symm u, Set.ext fun g => ?_⟩
      rw [← t_coset τ, MulEquiv.apply_symm_apply]
      have h1 : ti τ W g ∈ (tl (ti τ W) a).1 ↔ g ∈ a.1 := by change (ti τ W).symm (ti τ W g) ∈ a.1 ↔ _; rw [MulEquiv.symm_apply_apply]
      rw [← h1, hu]; rfl
    · rintro ⟨u, hu⟩
      refine ⟨ti τ W u, Set.ext fun g => ?_⟩
      obtain ⟨g, rfl⟩ := (ti τ W).surjective g
      change (ti τ W).symm (ti τ W g) ∈ a.1 ↔ ti τ W g ∈ cosetFix (ti τ W u) (ti τ W (a.2 0))
      rw [t_coset, MulEquiv.symm_apply_apply, hu]
  · rw [e1]; exact (ti τ W).injective.eq_iff
  · rw [e2]

theorem t_Ract (w : W) {k : ℕ} (a : Set W × (Fin k → W)) : tl (ti τ W) (Ract w a) = Ract (ti τ W w) (tl (ti τ W) a) := by
  refine Prod.ext (Set.ext fun g => ?_) rfl
  obtain ⟨g, rfl⟩ := (ti τ W).surjective g
  change (ti τ W).symm (ti τ W g) ∈ (Ract w a).1 ↔ ∃ t, (ti τ W).symm t ∈ a.1 ∧ ti τ W g = ti τ W w * t
  rw [MulEquiv.symm_apply_apply]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨ti τ W t, by rwa [MulEquiv.symm_apply_apply], map_mul _ _ _⟩
  · rintro ⟨t, ht, h1⟩; exact ⟨_, ht, (ti τ W).injective (by rw [h1, map_mul, MulEquiv.apply_symm_apply])⟩

theorem t_Rgen (c : W) {m : ℕ} (a : Set W × (Fin (m + 2) → W)) : tl (ti τ W) (Rgen c a) = Rgen (ti τ W c) (tl (ti τ W) a) := by
  have e1 : (List.ofFn (Fin.init (tl (ti τ W) a).2)).prod = ti τ W (List.ofFn (Fin.init a.2)).prod := by
    rw [map_list_prod, List.map_ofFn]; rfl
  refine Prod.ext (Set.ext fun g => ?_) (funext fun i => ?_)
  · obtain ⟨g, rfl⟩ := (ti τ W).surjective g
    change (ti τ W).symm (ti τ W g) ∈ (Rgen c a).1 ↔ ∃ t, (ti τ W).symm t ∈ a.1 ∧ ti τ W g = t * ((List.ofFn (Fin.init (tl (ti τ W) a).2)).prod * (ti τ W c)⁻¹)
    rw [MulEquiv.symm_apply_apply, e1]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨ti τ W t, by rwa [MulEquiv.symm_apply_apply], by simp only [map_mul, map_inv]⟩
    · rintro ⟨t, ht, h1⟩; exact ⟨_, ht, (ti τ W).injective (by rw [h1]; simp only [map_mul, map_inv, MulEquiv.apply_symm_apply])⟩
  · change ti τ W ((Rgen c a).2 i) = _
    induction i using Fin.cases with
    | zero => simp [Rgen, tl]
    | succ i => induction i using Fin.cases with
      | zero => simp [Rgen, tl]
      | succ i => simp [Rgen, tl]

end transport

variable {W : Subgroup (GL (Fin n) ℂ)}

/-- **Theorem B (1), (2)** for every primitive root of unity `ω` of order `k h`, `k = m + 1`, with reflection lengths -/
theorem parking_prim (hW : IsFinIrr W) {h : ℕ} (hh : 1 ≤ h) (hD : IsDuality W h) (m : ℕ) {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * h)) {c : W} (hc : IsRegFor W c (ω ^ (m + 1))⁻¹)
    {θ : Fin n → MvPolynomial (Fin n) ℂ} (hθ : IsGoodMap W ((m + 1) * h + 1) θ) :
    ∃ Φ : (Fin n → ℂ) → Set W × (Fin (m + 2) → W), Set.BijOn Φ (VT θ) (LPark c (m + 1)) ∧
        (∀ w : W, ∀ x ∈ VT θ, mat w *ᵥ x ∈ VT θ ∧ Φ (mat w *ᵥ x) = Ract w (Φ x)) ∧
        (∀ x ∈ VT θ, ω • x ∈ VT θ ∧ Φ (ω • x) = Rgen c (Φ x)) := by
  have hN : 0 < (m + 1) * h := by positivity
  have hom : om (m + 1) h = Complex.exp (2 * Real.pi * Complex.I / (((m + 1) * h : ℕ) : ℂ)) := by rw [om]; push_cast; rfl
  obtain ⟨τ, hτ⟩ := NCAut.exists_aut hN hω (hom ▸ Complex.isPrimitiveRoot_exp _ hN.ne')
  have hc1 := t_reg τ hc
  have e1 : τ (ω ^ (m + 1))⁻¹ = (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ := by
    rw [map_inv₀, map_pow, hτ, om, ← Complex.exp_nat_mul]
    congr 2
    have : (h : ℂ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
    have : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
    field_simp
  rw [e1] at hc1
  obtain ⟨Φ, h1, h2, h3⟩ := parking_len (t_fin τ hW) hh (t_dual τ hD) hc1 m (t_good τ hθ)
  refine ⟨fun x => tl (ti τ W).symm (Φ (tv τ x)), ⟨fun x hx => ?_, fun x hx y hy he => ?_, fun a ha => ?_⟩, fun w x hx => ⟨?_, ?_⟩, fun x hx => ⟨?_, ?_⟩⟩
  · rw [← t_LPark τ, tl_symm]; exact h1.1 ((t_VT τ θ x).mpr hx)
  · have h4 := congrArg (tl (ti τ W)) he
    beta_reduce at h4; rw [tl_symm, tl_symm] at h4
    exact tv_inj τ (h1.2.1 ((t_VT τ θ x).mpr hx) ((t_VT τ θ y).mpr hy) h4)
  · obtain ⟨y, hy, h4⟩ := h1.2.2 ((t_LPark τ a).mpr ha)
    refine ⟨tv τ.symm y, (t_VT τ θ _).mp (by rw [tv_symm]; exact hy), ?_⟩
    beta_reduce; rw [tv_symm, h4, symm_tl]
  · rw [← t_VT τ, ← ti_act]; exact (h2 _ _ ((t_VT τ θ x).mpr hx)).1
  · beta_reduce
    rw [← ti_act, (h2 _ _ ((t_VT τ θ x).mpr hx)).2]
    have h4 := t_Ract τ w (tl (ti τ W).symm (Φ (tv τ x)))
    rw [tl_symm] at h4
    rw [← h4, symm_tl]
  · rw [← t_VT τ, tv_smul, hτ]; exact (h3 _ ((t_VT τ θ x).mpr hx)).1
  · beta_reduce
    rw [tv_smul, hτ, (h3 _ ((t_VT τ θ x).mpr hx)).2]
    have h4 := t_Rgen τ c (tl (ti τ W).symm (Φ (tv τ x)))
    rw [tl_symm] at h4
    rw [← h4, symm_tl]

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

open scoped ComplexOrder

namespace ComplexParking

open NCL NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

/-- **Theorem B (1)**, the existence of a good map of the degree `k h + 1` -/
theorem good_exists (hW : IsFinIrr W) {h : ℕ} (hh : 1 ≤ h) (hD : IsDuality W h) (m : ℕ) {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * h)) {c : W} (hc : IsRegFor W c (ω ^ (m + 1))⁻¹) :
    ∃ θ, IsGoodMap W ((m + 1) * h + 1) θ := by
  have hN : 0 < (m + 1) * h := by positivity
  have hom : om (m + 1) h = Complex.exp (2 * Real.pi * Complex.I / (((m + 1) * h : ℕ) : ℂ)) := by rw [om]; push_cast; rfl
  obtain ⟨τ, hτ⟩ := NCAut.exists_aut hN hω (hom ▸ Complex.isPrimitiveRoot_exp _ hN.ne')
  have hc1 := t_reg τ hc
  have e1 : τ (ω ^ (m + 1))⁻¹ = (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ := by
    rw [map_inv₀, map_pow, hτ, om, ← Complex.exp_nat_mul]
    congr 2
    have : (h : ℂ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
    have : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
    field_simp
  rw [e1] at hc1
  obtain ⟨θ, h1, -⟩ := parking (t_fin τ hW) (t_dual τ hD) hc1 m
  have h2 := t_good τ.symm h1
  have h3 : tW τ.symm (tW τ W) = W := by
    ext g
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      have : Matrix.GeneralLinearGroup.map (n := Fin n) (τ.symm : ℂ →+* ℂ) (Matrix.GeneralLinearGroup.map (τ : ℂ →+* ℂ) g) = g := by
        ext i j; exact τ.symm_apply_apply _
      rw [this]; exact hg
    · intro hg
      refine ⟨_, ⟨g, hg, rfl⟩, ?_⟩
      ext i j; exact τ.symm_apply_apply _
  rw [h3] at h2
  exact ⟨_, h2⟩

theorem good_equiv' {N : ℕ} {ω : ℂ} (hω : ω ^ N = 1) {θ : Fin n → MvPolynomial (Fin n) ℂ} (hθ : IsGoodMap W (N + 1) θ) (w : W) (j : ℤ) (x : Fin n → ℂ) :
    (fun s => eval (ω ^ j • (mat w *ᵥ x)) (θ s)) = ω ^ j • (mat w *ᵥ fun s => eval x (θ s)) := by
  funext s
  rw [hom_eval (hθ.hom s), Pi.smul_apply, smul_eq_mul]
  have h1 : (ω ^ j) ^ (N + 1) = ω ^ j := by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, pow_succ, hω, one_mul]
  rw [h1]; congr 1
  exact congrFun (hθ.equiv w x) s

/-- **Theorem B (3)** for every primitive root of unity: the number of parking functions that a set of pairs `(w, j)` fixes is `(k h + 1)^d`,
`d` the dimension of the space of the `x` with `ω^j w x = x` for each pair -/
theorem parking_fixed_prim (hW : IsFinIrr W) {h : ℕ} (hh : 1 ≤ h) (hD : IsDuality W h) (m : ℕ) {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * h)) {c : W} (hc : IsRegFor W c (ω ^ (m + 1))⁻¹)
    (S : Set (W × ℕ)) :
    Set.ncard {a | a ∈ LPark c (m + 1) ∧ ∀ g ∈ S, Ract g.1 ((Rgen c)^[g.2] a) = a} =
      ((m + 1) * h + 1) ^ finrank ℂ (Efix ((fun g : W × ℕ => (g.1, (g.2 : ℤ))) '' S) ω) := by
  obtain ⟨θ, hθ⟩ := good_exists hW hh hD m hω hc
  obtain ⟨Φ, h1, h2, h3⟩ := parking_prim hW hh hD m hω hc hθ
  have hk : 1 ≤ (m + 1) * h := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h4 := NCBez.bez_sub θ ((m + 1) * h + 1) (by omega) hθ.hom hθ.zero (fun x hx x' h1 => of_simple (hθ.simple x hx) x' h1)
    (Efix ((fun g : W × ℕ => (g.1, (g.2 : ℤ))) '' S) ω) (fun x hx g hg => by rw [← good_equiv' hω.pow_eq_one hθ, hx g hg])
  rw [← h4]
  symm
  have it : ∀ j : ℕ, ∀ x ∈ VT θ, ω ^ j • x ∈ VT θ ∧ Φ (ω ^ j • x) = (Rgen c)^[j] (Φ x) := by
    intro j
    induction j with
    | zero => intro x hx; simpa using hx
    | succ j ih =>
      intro x hx
      obtain ⟨e1, e2⟩ := ih x hx
      obtain ⟨e3, e4⟩ := h3 _ e1
      rw [pow_succ', mul_smul, Function.iterate_succ_apply', ← e2]
      exact ⟨e3, e4⟩
  have key : ∀ x ∈ VT θ, ∀ g : W × ℕ, (Ract g.1 ((Rgen c)^[g.2] (Φ x)) = Φ x ↔ ω ^ (g.2 : ℤ) • (mat g.1 *ᵥ x) = x) := by
    intro x hx g
    obtain ⟨e1, e2⟩ := it g.2 x hx
    obtain ⟨e3, e4⟩ := h2 g.1 _ e1
    rw [← e2, ← e4, zpow_natCast, ← mulVec_smul]
    exact ⟨fun h5 => h1.2.1 e3 hx h5, fun h5 => by rw [h5]⟩
  refine Set.ncard_congr (fun x _ => Φ x) ?_ ?_ ?_
  · rintro x ⟨h5, hx⟩
    exact ⟨h1.1 hx, fun g hg => (key x hx g).mpr (h5 _ ⟨g, hg, rfl⟩)⟩
  · rintro x y ⟨-, hx⟩ ⟨-, hy⟩ h5; exact h1.2.1 hx hy h5
  · rintro a ⟨ha, h5⟩
    obtain ⟨x, hx, rfl⟩ := h1.2.2 ha
    refine ⟨x, ⟨?_, hx⟩, rfl⟩
    rintro _ ⟨g, hg, rfl⟩; exact (key x hx g).mp (h5 g hg)

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder

namespace NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace PDat

open Rp

variable {W : Type} [Group W] [Fintype W] (D : PDat σ W)

theorem integral (x : MvPolynomial σ ℂ) : (aeval D.p : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ).toRingHom.IsIntegralElem x := by
  classical
  let Q : Polynomial (MvPolynomial σ ℂ) := ∏ w : W, (Polynomial.X - Polynomial.C (sub (D.R w) x))
  have hQm : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun w _ => Polynomial.monic_X_sub_C _
  have hss : ∀ u w, sub (D.R u) (sub (D.R w) x) = sub (D.R (w * u)) x := by
    intro u w; refine pext fun z => ?_
    rw [eval_sub, eval_sub, eval_sub, Rp.R_mul, mulVec_mulVec]
  have hg : ∀ u, ∃ g : MvPolynomial σ ℂ →+* MvPolynomial σ ℂ, ∀ f, g f = sub (D.R u) f := fun u =>
    ⟨(aeval (fun i => ∑ j, C (D.R u i j) * X j) : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ).toRingHom, fun _ => rfl⟩
  have hQi : ∀ u (g : MvPolynomial σ ℂ →+* MvPolynomial σ ℂ), (∀ f, g f = sub (D.R u) f) → Q.map g = Q := by
    intro u g hg
    have key : ∀ w, (Polynomial.X - Polynomial.C (sub (D.R w) x)).map g = Polynomial.X - Polynomial.C (sub (D.R (w * u)) x) := by
      intro w
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hg, hss]
    simp only [Q, Polynomial.map_prod, key]
    exact Equiv.prod_comp (Equiv.mulRight u) (fun w => Polynomial.X - Polynomial.C (sub (D.R w) x))
  have hl : Q ∈ Polynomial.lifts (aeval D.p : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ).toRingHom := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    obtain ⟨q, hq⟩ := D.gen (Q.coeff n) (by
      intro u z
      obtain ⟨g, hg⟩ := hg u
      have h1 := congrArg (fun q => Polynomial.coeff q n) (hQi u g hg)
      simp only [Polynomial.coeff_map, hg] at h1
      rw [show D.ρ u = D.R u from rfl, ← eval_sub, h1])
    exact ⟨q, hq.symm⟩
  obtain ⟨q, hq1, -, hq2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hQm
  refine ⟨q, hq2, ?_⟩
  rw [← Polynomial.eval_map, hq1, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ 1) ?_
  have : sub (D.R 1) x = x := pext fun z => by rw [eval_sub, R_one, one_mulVec]
  simp [this]

theorem aeval_inj : Function.Injective (aeval D.p : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ) := by
  haveI : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range D.p)) (MvPolynomial σ ℂ) := by
    refine ⟨fun x => ?_⟩
    have hr : ∀ p : MvPolynomial σ ℂ, aeval D.p p ∈ Algebra.adjoin ℂ (Set.range D.p) := fun p => by
      rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩
    let ψ : MvPolynomial σ ℂ →+* Algebra.adjoin ℂ (Set.range D.p) := ((aeval D.p).codRestrict _ hr).toRingHom
    obtain ⟨q, hq, h0⟩ := D.integral x
    have : IsIntegral (Algebra.adjoin ℂ (Set.range D.p)) x := by
      refine ⟨q.map ψ, hq.map _, ?_⟩
      rw [Polynomial.eval₂_map]; exact h0
    exact this.isAlgebraic
  have := Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite ℂ D.p (by
    rw [MvPolynomial.trdeg_of_isDomain]; simp)
  exact this.1

theorem P_surj : Function.Surjective D.P := by
  intro q
  let f := (aeval D.p : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ).toRingHom
  have hI : (vanishingIdeal ℂ {q} : Ideal (MvPolynomial σ ℂ)).IsMaximal := inferInstance
  have hf : f.IsIntegral := D.integral
  letI := f.toAlgebra
  haveI : Algebra.IsIntegral (MvPolynomial σ ℂ) (MvPolynomial σ ℂ) := ⟨fun x => hf x⟩
  obtain ⟨M, hM, hMc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := MvPolynomial σ ℂ)
    (vanishingIdeal ℂ {q} : Ideal (MvPolynomial σ ℂ)) (by
      intro x hx
      have : x = 0 := D.aeval_inj (by rw [map_zero]; exact hx)
      rw [this]; exact Ideal.zero_mem _)
  obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hM
  refine ⟨x, funext fun j => ?_⟩
  have h1 : (X j - C (q j) : MvPolynomial σ ℂ) ∈ (vanishingIdeal ℂ {q} : Ideal (MvPolynomial σ ℂ)) :=
    (mem_vanishingIdeal_singleton_iff q _).mpr (by simp)
  rw [← hMc] at h1
  have h2 : f (X j - C (q j)) ∈ M := h1
  rw [hx, mem_vanishingIdeal_singleton_iff] at h2
  have h3 : f (X j - C (q j)) = D.p j - C (q j) := by simp [f, algebraMap_eq]
  rw [h3] at h2
  simpa [sub_eq_zero, P] using h2

theorem orbit {x x' : σ → ℂ} (h : D.P x = D.P x') : ∃ w, D.act w x = x' := by
  classical
  by_contra hne
  push Not at hne
  let Z := (Finset.univ.image fun w => D.act w x) ∪ (Finset.univ.image fun w => D.act w x')
  obtain ⟨f, hf⟩ := NCBez.interp' Z (fun z => if z ∈ Finset.univ.image (fun w => D.act w x) then (1 : ℂ) else 0)
  let F := ∏ w : W, sub (D.R w) f
  obtain ⟨φ, hφ⟩ := D.gen F (by
    intro u z
    simp only [F, map_prod, eval_sub]
    refine Fintype.prod_equiv (Equiv.mulRight u) _ _ fun w => ?_
    simp only [Equiv.coe_mulRight, Rp.R_mul, mulVec_mulVec]; rfl)
  have h1 : eval x F = 1 := by
    simp only [F, map_prod, eval_sub]
    refine Finset.prod_eq_one fun w _ => ?_
    have hm : D.act w x ∈ Finset.univ.image (fun w => D.act w x) := Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩
    rw [← act_apply, hf _ (Finset.mem_union_left _ hm)]; simp only [hm, if_true]
  have h2 : eval x' F = 0 := by
    simp only [F, map_prod, eval_sub]
    refine Finset.prod_eq_zero (Finset.mem_univ 1) ?_
    rw [← act_apply]
    have hm : D.act 1 x' ∉ Finset.univ.image (fun w => D.act w x) := by
      rw [D.act_one]; intro hm
      obtain ⟨w, -, hw⟩ := Finset.mem_image.mp hm
      exact hne w hw
    rw [hf _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩))]; simp only [hm, if_false]
  rw [hφ, eval_aeval] at h1 h2
  have h3 : (fun j => eval x (D.p j)) = fun j => eval x' (D.p j) := h
  rw [h3, h2] at h1
  exact zero_ne_one h1

/-- averaged fields: for a polynomial `g` and a vector `u` the field `x ↦ Σ_w g(w⁻¹ x) w u` is a combination of the basic fields -/
theorem field_avg (g : MvPolynomial σ ℂ) (u : σ → ℂ) : ∃ a : σ → MvPolynomial σ ℂ, ∀ x,
    D.Tm x *ᵥ (fun j => eval (D.P x) (a j)) = ∑ w, eval (D.act w⁻¹ x) g • D.act w u := by
  classical
  let f : σ → MvPolynomial σ ℂ := fun s => ∑ w : W, C (D.act w u s) * sub (D.R w⁻¹) g
  have hf : ∀ x s, eval x (f s) = ∑ w, D.act w u s * eval (D.act w⁻¹ x) g := by
    intro x s; simp [f, eval_sub, act_apply]
  obtain ⟨a, ha⟩ := D.qgen f (by
    intro h x; funext s
    change eval (D.act h x) (f s) = D.act h (fun s => eval x (f s)) s
    have e : (fun s => eval x (f s)) = ∑ w, eval (D.act w⁻¹ x) g • D.act w u := by
      funext s; rw [hf]; simp [Finset.sum_apply, mul_comm]
    rw [e, hf, map_sum, Finset.sum_apply]
    refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun w => ?_
    rw [Equiv.coe_mulLeft, map_smul, ← act_mul, ← act_mul, mul_inv_cancel_left, _root_.mul_inv_rev, inv_inv, Pi.smul_apply, smul_eq_mul, mul_comm])
  refine ⟨a, fun x => ?_⟩
  funext s
  have h3 := hf x s
  rw [ha s, map_sum] at h3
  rw [mulVec, dotProduct]
  have h4 : ∑ j, D.Tm x s j * eval (D.P x) (a j) = ∑ w, D.act w u s * eval (D.act w⁻¹ x) g := by
    rw [← h3]; exact Finset.sum_congr rfl fun j _ => by rw [map_mul, eval_aeval, mul_comm]; rfl
  rw [h4]; simp [Finset.sum_apply, mul_comm]

end PDat

/-- the data without the duality: `m j` is the degree of the coefficients of the field `q j` -/
structure QDat (σ : Type) [Fintype σ] [DecidableEq σ] (W : Type) [Group W] [Fintype W] extends PDat σ W where
  d : σ → ℕ
  m : σ → ℕ
  h : ℕ
  hom : ∀ j, (p j).IsHomogeneous (d j)
  inv : ∀ w x j, eval (ρ w *ᵥ x) (p j) = eval x (p j)
  qhom : ∀ j s, (q j s).IsHomogeneous (m j)
  qinv : ∀ w x j, (fun s => eval (ρ w *ᵥ x) (q j s)) = ρ w *ᵥ fun s => eval x (q j s)
  d_ge : ∀ j, 2 ≤ d j
  d_le : ∀ j, d j ≤ h
  h_ge : 2 ≤ h
  v : σ → ℂ
  cv : ρ c *ᵥ v = Complex.exp (2 * Real.pi * Complex.I / h) • v
  v_reg : ∀ w, ρ w *ᵥ v = v → w = 1

namespace QDat

open Rp

variable {W : Type} [Group W] [Fintype W] (D : QDat σ W)

theorem P_act (w : W) (x : σ → ℂ) : D.P (D.act w x) = D.P x := funext fun j => D.inv w x j

theorem inv_p (j : σ) : ∀ w x, eval (D.act w x) (D.p j) = eval x (D.p j) := fun w x => congrFun (D.P_act w x) j

theorem Tm_act (w : W) (x : σ → ℂ) : D.Tm (D.act w x) = D.R w * D.Tm x := by
  ext s j; exact congrFun (D.qinv w x j) s

theorem J_act (w : W) (x : σ → ℂ) : D.J (D.act w x) * D.R w = D.J x := by
  ext i s
  have := congrFun (D.grad_inv (D.p i) w (fun x => D.inv w x i) x) s
  rw [Matrix.mul_apply]
  refine Eq.trans ?_ this
  simp only [mulVec, dotProduct, transpose_apply]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

theorem P_smul (t : ℂ) (x : σ → ℂ) (j : σ) : D.P (t • x) j = t ^ D.d j * D.P x j := hom_eval (D.hom j) t x

theorem J_smul (t : ℂ) (x : σ → ℂ) (j s : σ) : D.J (t • x) j s = t ^ (D.d j - 1) * D.J x j s :=
  hom_eval ((D.hom j).pderiv) t x

theorem Tm_smul (t : ℂ) (x : σ → ℂ) (s j : σ) : D.Tm (t • x) s j = t ^ (D.m j) * D.Tm x s j := hom_eval (D.qhom j s) t x

theorem act_eq_all {w : W} (h : ∀ x, D.act w x = x) : w = 1 := D.v_reg w (h D.v)

/-- a non-trivial stabilizer makes the Jacobian singular -/
theorem stab_of_J {y : σ → ℂ} (h : (D.J y).det ≠ 0) : ∀ w, D.act w y = y → w = 1 := by
  intro w hw
  refine D.act_eq_all fun x => sub_eq_zero.mp ?_
  by_contra hne
  refine h (exists_mulVec_eq_zero_iff.mp ⟨_, hne, ?_⟩)
  have h1 := D.J_act w y
  rw [hw] at h1
  rw [mulVec_sub, act_apply, mulVec_mulVec, h1, sub_self]

theorem fiber_finite (z : σ → ℂ) : (D.P ⁻¹' {z}).Finite := by
  obtain ⟨x, rfl⟩ := D.P_surj z
  refine (Set.finite_range fun w => D.act w x).subset fun y hy => ?_
  obtain ⟨w, hw⟩ := D.orbit (Set.mem_singleton_iff.mp hy).symm
  exact ⟨w, hw⟩

/-- the powers of the two determinants are polynomials in the invariants -/
theorem exists_phiJ : ∃ φ : MvPolynomial σ ℂ, ∀ x, eval (D.P x) φ = (D.J x).det ^ Fintype.card W := by
  let f : MvPolynomial σ ℂ := (Matrix.of fun j s => pderiv s (D.p j) : Matrix σ σ (MvPolynomial σ ℂ)).det ^ Fintype.card W
  have hf : ∀ x, eval x f = (D.J x).det ^ Fintype.card W := fun x => by
    simp only [f]; rw [map_pow, RingHom.map_det]; rfl
  obtain ⟨φ, hφ⟩ := D.gen f (fun w x => by
    rw [show D.ρ w *ᵥ x = D.act w x from rfl, hf, hf, ← D.J_act w x, det_mul, mul_pow, D.R_det_pow, mul_one])
  exact ⟨φ, fun x => by rw [← hf, hφ, eval_aeval]; rfl⟩

theorem exists_phiT : ∃ φ : MvPolynomial σ ℂ, ∀ x, eval (D.P x) φ = (D.Tm x).det ^ Fintype.card W := by
  let f : MvPolynomial σ ℂ := (Matrix.of fun s j => D.q j s : Matrix σ σ (MvPolynomial σ ℂ)).det ^ Fintype.card W
  have hf : ∀ x, eval x f = (D.Tm x).det ^ Fintype.card W := fun x => by
    simp only [f]; rw [map_pow, RingHom.map_det]; rfl
  obtain ⟨φ, hφ⟩ := D.gen f (fun w x => by
    rw [show D.ρ w *ᵥ x = D.act w x from rfl, hf, hf, D.Tm_act w x, det_mul, mul_pow, D.R_det_pow, one_mul])
  exact ⟨φ, fun x => by rw [← hf, hφ, eval_aeval]; rfl⟩

theorem det_J_smul (t : ℂ) (x : σ → ℂ) : (D.J (t • x)).det = t ^ (∑ j, (D.d j - 1)) * (D.J x).det := by
  have : D.J (t • x) = diagonal (fun j => t ^ (D.d j - 1)) * D.J x := by
    ext j s; rw [J_smul, diagonal_mul]
  rw [this, det_mul, det_diagonal, Finset.prod_pow_eq_pow_sum]

theorem det_Tm_smul (t : ℂ) (x : σ → ℂ) : (D.Tm (t • x)).det = t ^ (∑ j, D.m j) * (D.Tm x).det := by
  have : D.Tm (t • x) = D.Tm x * diagonal (fun j => t ^ D.m j) := by
    ext j s; rw [Tm_smul, mul_diagonal, mul_comm]
  rw [this, det_mul, det_diagonal, Finset.prod_pow_eq_pow_sum, mul_comm]

/-- a value of `P` at an eigenvector is supported on the degrees that `h` divides -/
theorem P_v (j : σ) (hj : D.d j ≠ D.h) : D.P D.v j = 0 := by
  have h1 := congrFun (D.P_act D.c D.v) j
  have h2 : D.act D.c D.v = Complex.exp (2 * Real.pi * Complex.I / D.h) • D.v := D.cv
  rw [h2, P_smul] at h1
  have h3 := D.h_ge
  have h4 : Complex.exp (2 * Real.pi * Complex.I / D.h) ^ D.d j ≠ 1 :=
    (Complex.isPrimitiveRoot_exp D.h (by omega)).pow_ne_one_of_pos_of_lt (by have := D.d_ge j; omega) (lt_of_le_of_ne (D.d_le j) hj)
  have h5 : (Complex.exp (2 * Real.pi * Complex.I / D.h) ^ D.d j - 1) * D.P D.v j = 0 := by linear_combination h1
  exact (mul_eq_zero.mp h5).resolve_left (sub_ne_zero.mpr h4)

end QDat

/-- a polynomial on a line -/
noncomputable def onLine (φ : MvPolynomial σ ℂ) (b w : σ → ℂ) : Polynomial ℂ :=
  aeval (fun j => Polynomial.C (b j) + Polynomial.X * Polynomial.C (w j)) φ

theorem onLine_eval (φ : MvPolynomial σ ℂ) (b w : σ → ℂ) (t : ℂ) : (onLine φ b w).eval t = eval (b + t • w) φ := by
  have : (Polynomial.evalRingHom t).comp (aeval (fun j => Polynomial.C (b j) + Polynomial.X * Polynomial.C (w j)) : MvPolynomial σ ℂ →ₐ[ℂ] Polynomial ℂ).toRingHom
      = eval (b + t • w) := by
    ext s
    · simp
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, eval_X, Polynomial.coe_evalRingHom, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact congrArg (fun f : MvPolynomial σ ℂ →+* ℂ => f φ) this

/-- the degree of a weighted homogeneous polynomial on a line in the direction of a vector of weight `h` where it is not zero -/
theorem onLine_deg (φ : MvPolynomial σ ℂ) (b w : σ → ℂ) {d : σ → ℕ} {h N : ℕ} (hh : 0 < h) (hd : ∀ j, d j ≠ 0) (hw : ∀ j, d j ≠ h → w j = 0) (h0 : eval w φ ≠ 0)
    (hφ : ∀ (s : ℂ) z, eval (fun j => s ^ d j * z j) φ = s ^ N * eval z φ) :
    onLine φ b w ≠ 0 ∧ h * (onLine φ b w).natDegree = N := by
  set Φ := onLine φ b w with hΦ
  let G : Polynomial ℂ := aeval (fun j => Polynomial.C (b j) * Polynomial.X ^ d j + Polynomial.C (w j)) φ
  have hG : ∀ s, G.eval s = eval (fun j => s ^ d j * b j + w j) φ := by
    intro s
    have : (Polynomial.evalRingHom s).comp (aeval (fun j => Polynomial.C (b j) * Polynomial.X ^ d j + Polynomial.C (w j)) : MvPolynomial σ ℂ →ₐ[ℂ] Polynomial ℂ).toRingHom
        = eval (fun j => s ^ d j * b j + w j) := by
      ext t
      · simp
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, eval_X, Polynomial.coe_evalRingHom, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; ring
    exact congrArg (fun f : MvPolynomial σ ℂ →+* ℂ => f φ) this
  have hG1 : ∀ s : ℂ, s ≠ 0 → G.eval s = s ^ N * Φ.eval ((s ^ h)⁻¹) := by
    intro s hs
    rw [hG, hΦ, onLine_eval, ← hφ]
    congr 2; funext j
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hj : d j = h
    · rw [hj]; have : s ^ h ≠ 0 := pow_ne_zero _ hs
      field_simp
    · rw [hw j hj]; ring
  have hG0 : G.eval 0 ≠ 0 := by
    rw [hG]; convert h0 using 2; congr 1; funext j; rw [zero_pow (hd j), zero_mul, zero_add]
  have hinf : ({0}ᶜ : Set ℂ).Infinite := (Set.finite_singleton 0).infinite_compl
  have hΦ0 : Φ ≠ 0 := by
    intro h1
    apply hG0
    have : G = 0 := Polynomial.eq_of_infinite_eval_eq _ _ (hinf.mono fun s hs => by
      rw [Set.mem_setOf_eq, hG1 s hs, h1, Polynomial.eval_zero, Polynomial.eval_zero, mul_zero])
    rw [this, Polynomial.eval_zero]
  refine ⟨hΦ0, ?_⟩
  set k := Φ.natDegree with hk
  have hAB : G * Polynomial.X ^ (h * k) = (Φ.reverse.comp (Polynomial.X ^ h)) * Polynomial.X ^ N := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (hinf.mono fun s hs => ?_)
    have hs : s ≠ 0 := hs
    have hsh : s ^ h ≠ 0 := pow_ne_zero _ hs
    letI : Invertible ((s ^ h)⁻¹) := invertibleOfNonzero (inv_ne_zero hsh)
    have h2 := Polynomial.eval₂_reverse_mul_pow (RingHom.id ℂ) ((s ^ h)⁻¹) Φ
    rw [invOf_eq_inv, inv_inv, Polynomial.eval₂_id, Polynomial.eval₂_id, ← hk] at h2
    simp only [Set.mem_setOf_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_comp]
    rw [hG1 s hs, ← h2, pow_mul, inv_pow]
    have : (s ^ h) ^ k ≠ 0 := pow_ne_zero _ hsh
    field_simp
  have hz : ∀ (F : Polynomial ℂ) (l : ℕ), F.eval 0 ≠ 0 → (F * Polynomial.X ^ l).natTrailingDegree = l := by
    intro F l hF
    have hF0 : F ≠ 0 := by rintro rfl; simp at hF
    rw [Polynomial.natTrailingDegree_mul_X_pow hF0, Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (by rwa [Polynomial.coeff_zero_eq_eval_zero])), zero_add]
  have h3 := congrArg Polynomial.natTrailingDegree hAB
  rw [hz _ _ hG0, hz _ _ ?_] at h3
  · exact h3
  · rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega), ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_reverse]
    exact Polynomial.leadingCoeff_ne_zero.mpr hΦ0

end NCL.CRG

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter Asymptotics

open scoped ComplexOrder

namespace NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- order of a determinant from the orders of the columns -/
theorem det_bigO {ι : Type} {l : Filter ι} {M : ι → Matrix σ σ ℂ} {g : σ → ι → ℝ} (h : ∀ i j, (fun u => M u i j) =O[l] g j) :
    (fun u => (M u).det) =O[l] fun u => ∏ j, g j u := by
  simp only [det_apply']
  refine IsBigO.fun_sum fun π _ => ?_
  refine IsBigO.const_mul_left ?_ _
  exact IsBigO.finsetProd fun j _ => h (π j) j

theorem det_bigO1 {ι : Type} {l : Filter ι} {M : ι → Matrix σ σ ℂ} {k1 : σ} {g : ι → ℝ} (h : ∀ i j, (fun u => M u i j) =O[l] fun _ => (1 : ℝ))
    (h1 : ∀ i, (fun u => M u i k1) =O[l] g) : (fun u => (M u).det) =O[l] g := by
  have h2 := det_bigO (M := M) (l := l) (g := fun j => if j = k1 then g else fun _ => 1) (fun i j => by
    split_ifs with hj
    · subst hj; exact h1 i
    · exact h i j)
  refine h2.congr_right fun u => ?_
  rw [Finset.prod_eq_single k1 (fun j _ hj => by rw [if_neg hj]) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]

theorem det_bigO2 {ι : Type} {l : Filter ι} {M : ι → Matrix σ σ ℂ} {k1 k2 : σ} (hk : k2 ≠ k1) {g g' : ι → ℝ} (h : ∀ i j, (fun u => M u i j) =O[l] fun _ => (1 : ℝ))
    (h1 : ∀ i, (fun u => M u i k1) =O[l] g) (h2 : ∀ i, (fun u => M u i k2) =O[l] g') : (fun u => (M u).det) =O[l] fun u => g u * g' u := by
  have h3 := det_bigO (M := M) (l := l) (g := fun j => if j = k1 then g else if j = k2 then g' else fun _ => 1) (fun i j => by
    split_ifs with hj hj'
    · subst hj; exact h1 i
    · subst hj'; exact h2 i
    · exact h i j)
  refine h3.congr_right fun u => ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k1), if_pos rfl,
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k2⟩), if_neg hk, if_pos rfl, Finset.prod_eq_one, mul_one]
  intro j hj
  have h4 := Finset.mem_erase.mp hj
  rw [if_neg (Finset.mem_erase.mp h4.2).1, if_neg h4.1]

/-- the exponents of a semi-invariant polynomial -/
theorem expo {f : MvPolynomial σ ℂ} {k1 : σ} {A : ℝ} (hA : 0 < A)
    (hf : ∀ ξ : σ → ℂ, Complex.exp (2 * Real.pi * Complex.I * A) * eval (fun k => if k = k1 then Complex.exp (2 * Real.pi * Complex.I * A) * ξ k else ξ k) f = eval ξ f) :
    ∀ m ∈ f.support, 1 ≤ A * (m k1 + 1) := by
  set ζ := Complex.exp (2 * Real.pi * Complex.I * A) with hζ
  let g : MvPolynomial σ ℂ := ∑ m ∈ f.support, monomial m (f.coeff m * ζ ^ (m k1 + 1))
  have hg : g = f := by
    refine pext fun ξ => ?_
    rw [← hf ξ, eval_eq' _ f, Finset.mul_sum]
    simp only [g, map_sum, eval_monomial, Finsupp.prod_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    have : ∀ k, (if k = k1 then ζ * ξ k else ξ k) ^ m k = (if k = k1 then ζ ^ m k else 1) * ξ k ^ m k := by
      intro k; split_ifs
      · rw [mul_pow]
      · rw [one_mul]
    simp only [this, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
    ring
  intro m hm
  have h1 : g.coeff m = f.coeff m * ζ ^ (m k1 + 1) := by
    simp only [g, AddMonoidAlgebra.coeff_sum, coeff_monomial, Finsupp.coe_finsetSum, Finset.sum_apply]
    rw [Finset.sum_ite_eq', if_pos hm]
  rw [hg] at h1
  have h2 : f.coeff m ≠ 0 := mem_support_iff.mp hm
  have h3 : ζ ^ (m k1 + 1) = 1 := mul_left_cancel₀ h2 (by rw [← h1, mul_one])
  rw [hζ, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h3
  obtain ⟨n, hn⟩ := h3
  have h4 : (A * (m k1 + 1) : ℝ) = n := by
    have h5 : ((m k1 + 1 : ℕ) * A : ℂ) * (2 * Real.pi * Complex.I) = n * (2 * Real.pi * Complex.I) := by rw [← hn]; ring
    have h6 := mul_right_cancel₀ Complex.two_pi_I_ne_zero h5
    have h7 : ((m k1 + 1 : ℕ) * A : ℝ) = n := by exact_mod_cast h6
    rw [← h7]; push_cast; ring
  rw [h4]
  have h8 : (0 : ℝ) < n := by rw [← h4]; positivity
  exact_mod_cast h8

section

variable {ι : Type} {l : Filter ι} {ρ : ι → ℝ} {A : ℝ} {k1 : σ} {ξ : ι → σ → ℂ}

theorem rpow_mono (hρ : Tendsto ρ l (𝓝[>] 0)) {a b : ℝ} (h : a ≤ b) : (fun u => ρ u ^ b) =O[l] fun u => ρ u ^ a := by
  refine IsBigO.of_bound 1 ?_
  have h1 : ∀ᶠ u in l, ρ u ∈ Set.Ioc (0 : ℝ) 1 := hρ.eventually (Ioc_mem_nhdsGT one_pos)
  filter_upwards [h1] with u hu
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hu.1.le _), Real.norm_of_nonneg (Real.rpow_nonneg hu.1.le _), one_mul]
  exact Real.rpow_le_rpow_of_exponent_ge hu.1 hu.2 h

theorem rpow_not (hρ : Tendsto ρ l (𝓝[>] 0)) [l.NeBot] {a b : ℝ} (h : a < b) : ¬ (fun u => ρ u ^ a) =O[l] fun u => ρ u ^ b := by
  intro h1
  obtain ⟨K, hK⟩ := h1.bound
  have h2 : Tendsto (fun u => K * ρ u ^ (b - a)) l (𝓝 (K * 0)) := by
    refine Tendsto.const_mul K ?_
    have h3 : Tendsto (fun x : ℝ => x ^ (b - a)) (𝓝 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 (b - a) (Or.inr (by linarith))).tendsto
      rwa [Real.zero_rpow (by linarith)] at this
    exact h3.comp (hρ.mono_right nhdsWithin_le_nhds)
  rw [mul_zero] at h2
  have h1 : ∀ᶠ u in l, ρ u ∈ Set.Ioi (0 : ℝ) := hρ.eventually self_mem_nhdsWithin
  obtain ⟨u, hu1, hu2, hu3⟩ := (h1.and (hK.and (h2.eventually (gt_mem_nhds one_pos)))).exists
  have hu1 : 0 < ρ u := hu1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hu1.le _), Real.norm_of_nonneg (Real.rpow_nonneg hu1.le _)] at hu2
  have h5 : 0 < ρ u ^ a := Real.rpow_pos_of_pos hu1 _
  rw [Real.rpow_sub hu1, ← mul_div_assoc, div_lt_one h5] at hu3
  linarith

/-- the order of a semi-invariant polynomial along the section -/
theorem poly_bigO {f : MvPolynomial σ ℂ} (hf : ∀ m ∈ f.support, 1 ≤ A * (m k1 + 1)) (hρ : Tendsto ρ l (𝓝[>] 0))
    (hb : ∀ k, (fun u => ξ u k) =O[l] fun _ => (1 : ℝ)) (h1 : (fun u => ξ u k1) =O[l] fun u => ρ u ^ A) :
    (fun u => eval (ξ u) f) =O[l] fun u => ρ u ^ (1 - A) := by
  simp only [eval_eq']
  refine IsBigO.fun_sum fun m hm => ?_
  refine IsBigO.const_mul_left ?_ _
  have h2 : (fun u => ∏ k, ξ u k ^ m k) =O[l] fun u => ∏ k, (if k = k1 then ρ u ^ A else 1) ^ m k := by
    refine IsBigO.finsetProd fun k _ => IsBigO.pow ?_ _
    split_ifs with hk
    · subst hk; exact h1
    · exact hb k
  refine h2.trans ?_
  have h3 : (fun u => ∏ k, (if k = k1 then ρ u ^ A else 1) ^ m k) =ᶠ[l] fun u => ρ u ^ (A * m k1) := by
    have h1 : ∀ᶠ u in l, ρ u ∈ Set.Ioi (0 : ℝ) := hρ.eventually self_mem_nhdsWithin
    filter_upwards [h1] with u hu
    rw [Finset.prod_eq_single k1 (fun j _ hj => by rw [if_neg hj, one_pow]) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl,
      Real.rpow_mul (le_of_lt hu), Real.rpow_natCast]
  refine h3.trans_isBigO (rpow_mono hρ ?_)
  have := hf m hm; linarith

/-- the same polynomial is divisible by the coordinate `k1` when `A < 1` -/
theorem poly_bigO' {f : MvPolynomial σ ℂ} (hA : A < 1) (hA0 : 0 < A) (hf : ∀ m ∈ f.support, 1 ≤ A * (m k1 + 1)) {g : ι → ℝ}
    (hb : ∀ k, (fun u => ξ u k) =O[l] fun _ => (1 : ℝ)) (h1 : (fun u => ξ u k1) =O[l] g) :
    (fun u => eval (ξ u) f) =O[l] g := by
  simp only [eval_eq']
  refine IsBigO.fun_sum fun m hm => ?_
  refine IsBigO.const_mul_left ?_ _
  have h0 : m k1 ≠ 0 := by
    intro h; have := hf m hm; rw [h] at this; push_cast at this; linarith
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have h2 : (fun u => ∏ k, ξ u k ^ m k) = fun u => ξ u k1 * (ξ u k1 ^ r * ∏ k ∈ Finset.univ.erase k1, ξ u k ^ m k) := by
    funext u
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k1), hr, _root_.pow_succ]; ring
  rw [h2]
  have h3 : (fun u => ξ u k1 ^ r * ∏ k ∈ Finset.univ.erase k1, ξ u k ^ m k) =O[l] fun _ => (1 : ℝ) := by
    have h4 : (fun u => ∏ k ∈ Finset.univ.erase k1, ξ u k ^ m k) =O[l] fun _ => ∏ k ∈ Finset.univ.erase k1, (1 : ℝ) ^ m k :=
      IsBigO.finsetProd fun k _ => (hb k).pow _
    simpa using ((hb k1).pow r).mul h4
  simpa using h1.mul h3

end

end NCL.CRG

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter Asymptotics

open scoped ComplexOrder

namespace NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace QDat

open Rp

variable {W : Type} [Group W] [Fintype W] (D : QDat σ W)

/-- a section near a puncture with the monodromy `r`: coordinates `ξ` in an eigenbasis `C` of `r`; `r` has the eigenvalue `exp(2 pi i A)` on the column `k1`, 1 on the others -/
structure Loc {ι : Type} (l : Filter ι) (ρ : ι → ℝ) (A : ℝ) (k1 : σ) (r : W) (C : Matrix σ σ ℂ) (ξ : ι → σ → ℂ) (ξ0 : σ → ℂ) : Prop where
  A0 : 0 < A
  A1 : A < 1
  hC : IsUnit C.det
  hr : D.R r * C = C * diagonal (fun k => if k = k1 then Complex.exp (2 * Real.pi * Complex.I * A) else 1)
  hρ : Tendsto ρ l (𝓝[>] 0)
  z0 : ξ0 k1 = 0
  lim : ∀ k, (fun u => ξ u k - ξ0 k) =O[l] fun u => ρ u ^ A
  alt : ((fun u => ρ u ^ A) =O[l] fun u => ξ u k1) ∨ ((fun u => ξ u k1) =O[l] fun u => ρ u ^ (1 + A))

variable {D} {ι : Type} {l : Filter ι} {ρ : ι → ℝ} {A : ℝ} {k1 : σ} {r : W} {C : Matrix σ σ ℂ} {ξ : ι → σ → ℂ} {ξ0 : σ → ℂ}

namespace Loc

variable (L : D.Loc l ρ A k1 r C ξ ξ0)

include L

theorem zeta_ne : Complex.exp (2 * Real.pi * Complex.I * A) ≠ 1 := by
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have h1 : ((A : ℂ)) * (2 * Real.pi * Complex.I) = n * (2 * Real.pi * Complex.I) := by rw [← hn]; ring
  have h2 : A = n := by exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero h1
  have h3 := L.A0; have h4 := L.A1
  rw [h2] at h3 h4
  have h5 : (0 : ℤ) < n := by exact_mod_cast h3
  have h6 : n < (1 : ℤ) := by exact_mod_cast h4
  omega

theorem act_col (x : σ → ℂ) : D.act r (C *ᵥ x) = C *ᵥ fun k => if k = k1 then Complex.exp (2 * Real.pi * Complex.I * A) * x k else x k := by
  rw [act_apply, mulVec_mulVec, L.hr, ← mulVec_mulVec]
  congr 1; funext k; rw [mulVec_diagonal]; split_ifs <;> simp

theorem act_a : D.act r (C *ᵥ Pi.single k1 1) = Complex.exp (2 * Real.pi * Complex.I * A) • (C *ᵥ Pi.single k1 1) := by
  rw [L.act_col, ← mulVec_smul]; congr 1; funext k
  by_cases h : k = k1
  · subst h; simp
  · simp [h]

theorem rA : Tendsto (fun u => ρ u ^ A) l (𝓝 0) := by
  have := (Real.continuousAt_rpow_const 0 A (Or.inr L.A0.le)).tendsto
  rw [Real.zero_rpow L.A0.ne'] at this
  exact this.comp (L.hρ.mono_right nhdsWithin_le_nhds)

theorem tends (k : σ) : Tendsto (fun u => ξ u k) l (𝓝 (ξ0 k)) := by
  have h1 := (L.lim k).trans_tendsto L.rA
  simpa using h1.add_const (ξ0 k)

theorem tends' : Tendsto (fun u => C *ᵥ ξ u) l (𝓝 (C *ᵥ ξ0)) := by
  have hcts : Continuous fun x : σ → ℂ => C *ᵥ x := by fun_prop
  exact (hcts.tendsto ξ0).comp (tendsto_pi_nhds.mpr L.tends)

theorem bd (k : σ) : (fun u => ξ u k) =O[l] fun _ => (1 : ℝ) := (L.tends k).isBigO_one ℝ

theorem k1_bigO : (fun u => ξ u k1) =O[l] fun u => ρ u ^ A := by
  have := L.lim k1; simpa [L.z0] using this

/-- a polynomial is constant up to `ρ^A` -/
theorem poly_lip (f : MvPolynomial σ ℂ) : (fun u => eval (C *ᵥ ξ u) f - eval (C *ᵥ ξ0) f) =O[l] fun u => ρ u ^ A := by
  have h1 := (hasStrictFDerivAt_eval f (C *ᵥ ξ0)).hasFDerivAt.isBigO_sub.comp_tendsto L.tends'
  refine h1.trans ?_
  simp only [Function.comp_def]
  have h2 : (fun u => C *ᵥ ξ u - C *ᵥ ξ0) = fun u => ∑ k, (ξ u k - ξ0 k) • fun i => C i k := by
    funext u i
    rw [← mulVec_sub, Finset.sum_apply, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]
  rw [h2]
  refine IsBigO.fun_sum fun k _ => ?_
  simpa using (L.lim k).smul (isBigO_refl (fun _ : ι => (fun i => C i k : σ → ℂ)) l |>.trans (isBigO_const_const _ (one_ne_zero (α := ℝ)) l))

/-- the derivative of the invariants in the direction of the root as a semi-invariant polynomial -/
theorem root_poly (j : σ) : ∃ f : MvPolynomial σ ℂ, (∀ x, eval x f = (D.J (C *ᵥ x) *ᵥ (C *ᵥ Pi.single k1 1)) j) ∧ ∀ m ∈ f.support, 1 ≤ A * (m k1 + 1) := by
  set a := C *ᵥ Pi.single k1 1 with ha
  let f : MvPolynomial σ ℂ := ∑ s, sub C (pderiv s (D.p j)) * MvPolynomial.C (a s)
  have hf : ∀ x, eval x f = (D.J (C *ᵥ x) *ᵥ a) j := by
    intro x
    simp only [f, map_sum, map_mul, eval_sub, eval_C]; rfl
  refine ⟨f, hf, expo L.A0 fun x => ?_⟩
  rw [hf, hf, ← L.act_col]
  have h1 := D.J_act r (C *ᵥ x)
  rw [← h1, ← mulVec_mulVec, ← act_apply, L.act_a, mulVec_smul]; rfl

theorem Ja (j : σ) : (fun u => (D.J (C *ᵥ ξ u) *ᵥ (C *ᵥ Pi.single k1 1)) j) =O[l] fun u => ρ u ^ (1 - A) := by
  obtain ⟨f, hf, h1⟩ := L.root_poly j
  simp only [← hf]
  exact poly_bigO h1 L.hρ L.bd L.k1_bigO

theorem Ja' {g : ι → ℝ} (hg : (fun u => ξ u k1) =O[l] g) (j : σ) : (fun u => (D.J (C *ᵥ ξ u) *ᵥ (C *ᵥ Pi.single k1 1)) j) =O[l] g := by
  obtain ⟨f, hf, h1⟩ := L.root_poly j
  simp only [← hf]
  exact poly_bigO' L.A1 L.A0 h1 L.bd hg

theorem J_ent (i j : σ) : (fun u => D.J (C *ᵥ ξ u) i j) =O[l] fun _ => (1 : ℝ) := by
  have h1 : Tendsto (fun u => D.J (C *ᵥ ξ u) i j) l (𝓝 (D.J (C *ᵥ ξ0) i j)) :=
    ((MvPolynomial.continuous_eval (pderiv j (D.p i))).tendsto _).comp L.tends'
  exact h1.isBigO_one ℝ

theorem JE_ent (E : Matrix σ σ ℂ) (i j : σ) : (fun u => (D.J (C *ᵥ ξ u) * E) i j) =O[l] fun _ => (1 : ℝ) := by
  simp only [Matrix.mul_apply]
  refine IsBigO.fun_sum fun s _ => ?_
  simpa using (L.J_ent i s).mul (isBigO_const_const (E s j) (one_ne_zero (α := ℝ)) l)

theorem col_eq (E : Matrix σ σ ℂ) (x : σ → ℂ) (i k : σ) : (D.J x * E) i k = (D.J x *ᵥ fun s => E s k) i := rfl

theorem single_col (k : σ) : (fun s => C s k) = C *ᵥ Pi.single k 1 := by funext s; simp

theorem detE {g : ι → ℝ} {E : Matrix σ σ ℂ} (hE : E.det ≠ 0) (h : (fun u => (D.J (C *ᵥ ξ u) * E).det) =O[l] g) : (fun u => (D.J (C *ᵥ ξ u)).det) =O[l] g := by
  refine (h.const_mul_left E.det⁻¹).congr_left fun u => ?_
  rw [det_mul]; field_simp

/-- **the order of `det J` is at least `1 - A`** -/
theorem J_order : (fun u => (D.J (C *ᵥ ξ u)).det) =O[l] fun u => ρ u ^ (1 - A) := by
  refine L.detE L.hC.ne_zero (det_bigO1 (k1 := k1) (L.JE_ent C) fun i => ?_)
  simp only [L.col_eq, L.single_col]
  exact L.Ja i

variable [l.NeBot] (hJ : (fun u => ρ u ^ (1 - A)) =O[l] fun u => (D.J (C *ᵥ ξ u)).det)

include hJ

theorem k1_lower : (fun u => ρ u ^ A) =O[l] fun u => ξ u k1 := by
  refine L.alt.resolve_right fun h => ?_
  have h1 : (fun u => (D.J (C *ᵥ ξ u)).det) =O[l] fun u => ρ u ^ (1 + A) := by
    refine L.detE L.hC.ne_zero (det_bigO1 (k1 := k1) (L.JE_ent C) fun i => ?_)
    simp only [L.col_eq, L.single_col]
    exact L.Ja' h i
  exact rpow_not L.hρ (by have := L.A0; linarith) (hJ.trans h1)

/-- the kernel of `J` at the limit point is the root line -/
theorem ker_J {b : σ → ℂ} (hb : D.J (C *ᵥ ξ0) *ᵥ b = 0) : ∃ t : ℂ, b = t • (C *ᵥ Pi.single k1 1) := by
  have hCu := L.hC
  set β := C⁻¹ *ᵥ b with hβ
  have hbC : b = C *ᵥ β := by rw [hβ, mulVec_mulVec, mul_nonsing_inv _ hCu, one_mulVec]
  by_cases h0 : ∀ k, k ≠ k1 → β k = 0
  · refine ⟨β k1, ?_⟩
    rw [hbC, ← mulVec_smul]; congr 1; funext k
    by_cases hk : k = k1
    · subst hk; simp
    · simp [hk, h0 k hk]
  · exfalso
    push Not at h0
    obtain ⟨k2, hk2, hne⟩ := h0
    let E : Matrix σ σ ℂ := C.updateCol k2 b
    have hE : E.det ≠ 0 := by
      have h1 : E.det = β k2 * C.det := by
        have h2 := congrFun (Matrix.cramer_eq_adjugate_mulVec C b) k2
        rw [Matrix.cramer_apply] at h2
        change (C.updateCol k2 b).det = _
        rw [h2, hβ, Matrix.inv_def, smul_mulVec, Pi.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
        have := hCu.ne_zero
        field_simp
      rw [h1]; exact mul_ne_zero hne hCu.ne_zero
    have h1 : (fun u => (D.J (C *ᵥ ξ u)).det) =O[l] fun u => ρ u ^ (1 - A) * ρ u ^ A := by
      refine L.detE hE (det_bigO2 hk2 (L.JE_ent E) (fun i => ?_) fun i => ?_)
      · simp only [L.col_eq]
        have : (fun s => E s k1) = C *ᵥ Pi.single k1 1 := by
          rw [← L.single_col]; funext s; exact updateCol_ne hk2.symm
        rw [this]; exact L.Ja i
      · simp only [L.col_eq]
        have : (fun s => E s k2) = b := by funext s; exact updateCol_self
        rw [this]
        have h2 : (fun u => (D.J (C *ᵥ ξ u) *ᵥ b) i) = fun u => ∑ s, (D.J (C *ᵥ ξ u) i s - D.J (C *ᵥ ξ0) i s) * b s := by
          funext u
          have h3 := congrFun hb i
          simp only [sub_mul, Finset.sum_sub_distrib]
          rw [show ∑ s, D.J (C *ᵥ ξ0) i s * b s = 0 from h3, sub_zero]; rfl
        rw [h2]
        refine IsBigO.fun_sum fun s _ => ?_
        have h4 := (L.poly_lip (pderiv s (D.p i))).mul (isBigO_const_const (b s) (one_ne_zero (α := ℝ)) l)
        simp only [mul_one] at h4
        exact h4
    have h2 : (fun u => ρ u ^ (1 - A) * ρ u ^ A) =ᶠ[l] fun u => ρ u ^ (1 : ℝ) := by
      have h3 : ∀ᶠ u in l, ρ u ∈ Set.Ioi (0 : ℝ) := L.hρ.eventually self_mem_nhdsWithin
      filter_upwards [h3] with u hu
      rw [← Real.rpow_add hu]; congr 1; ring
    exact rpow_not L.hρ (by have := L.A0; linarith) (hJ.trans (h1.trans h2.isBigO))

/-- an element that fixes the limit point moves each vector along the root line -/
theorem stab_move {g : W} (hg : D.act g (C *ᵥ ξ0) = C *ᵥ ξ0) (x : σ → ℂ) : ∃ t : ℂ, D.act g x = x + t • (C *ᵥ Pi.single k1 1) := by
  obtain ⟨t, ht⟩ := L.ker_J hJ (b := D.act g x - x) (by
    have h1 := D.J_act g (C *ᵥ ξ0)
    rw [hg] at h1
    rw [mulVec_sub, act_apply, mulVec_mulVec, h1, sub_self])
  exact ⟨t, by rw [← ht]; abel⟩

theorem r_fix : D.act r (C *ᵥ ξ0) = C *ᵥ ξ0 := by
  rw [L.act_col]; congr 1; funext k; split_ifs with h
  · rw [h, L.z0, mul_zero]
  · rfl

/-- the vectors that `r` fixes are fixed by the whole stabilizer of the limit point -/
theorem fix_Fx {x : σ → ℂ} (hx : D.act r x = x) : x ∈ D.Fx (C *ᵥ ξ0) := by
  classical
  set a := C *ᵥ Pi.single k1 1 with ha
  have ha0 : a ≠ 0 := by
    intro h
    have h1 := congrArg (fun y => (C⁻¹ *ᵥ y) k1) h
    simp only [ha, mulVec_mulVec, nonsing_inv_mul _ L.hC, one_mulVec, mulVec_zero, Pi.single_eq_same, Pi.zero_apply] at h1
    exact one_ne_zero h1
  let S := Finset.univ.filter fun w : W => D.act w (C *ᵥ ξ0) = C *ᵥ ξ0
  have hS : (S.card : ℂ) ≠ 0 := by
    have : 0 < S.card := Finset.card_pos.mpr ⟨1, by simp [S, D.act_one]⟩
    exact_mod_cast this.ne'
  have hmem : ∀ {g}, g ∈ S ↔ D.act g (C *ᵥ ξ0) = C *ᵥ ξ0 := by simp [S]
  let E := ∑ g ∈ S, D.act g x
  have hE : ∀ g ∈ S, D.act g E = E := by
    intro g hg
    simp only [E, map_sum]
    refine Finset.sum_bij (fun w _ => g * w) (fun w hw => hmem.mpr ?_) (fun _ _ _ _ h => mul_left_cancel h) (fun w hw => ⟨g⁻¹ * w, hmem.mpr ?_, by group⟩) fun w _ => ?_
    · rw [act_mul, hmem.mp hw, hmem.mp hg]
    · rw [act_mul, hmem.mp hw]
      conv_lhs => rw [← hmem.mp hg]
      exact D.act_inv_act _ _
    · rw [act_mul]
  have hEx : ∃ t : ℂ, E = (S.card : ℂ) • x + t • a := by
    have h1 : ∀ g ∈ S, ∃ t : ℂ, D.act g x = x + t • a := fun g hg => L.stab_move hJ (hmem.mp hg) x
    choose! t ht using h1
    refine ⟨∑ g ∈ S, t g, ?_⟩
    simp only [E]
    rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_smul, Nat.cast_smul_eq_nsmul]
  obtain ⟨t, ht⟩ := hEx
  have h1 := hE r (hmem.mpr (L.r_fix hJ))
  rw [ht, map_add, map_smul, map_smul, hx, L.act_a, add_right_inj, smul_smul] at h1
  have h2 : t * (Complex.exp (2 * Real.pi * Complex.I * A) - 1) = 0 := by
    have h3 : (t * Complex.exp (2 * Real.pi * Complex.I * A) - t) • a = 0 := by rw [sub_smul, h1, sub_self]
    have := (smul_eq_zero.mp h3).resolve_right ha0
    rw [mul_sub, mul_one]; exact this
  have h3 : t = 0 := (mul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr L.zeta_ne)
  rw [h3, zero_smul, add_zero] at ht
  intro g hg
  have h4 := hE g (hmem.mpr hg)
  rw [ht, map_smul] at h4
  exact smul_right_injective _ hS h4

/-- **the order of the determinant of the basic fields is at most `A`** -/
theorem T_order : (fun u => ρ u ^ A) =O[l] fun u => (D.Tm (C *ᵥ ξ u)).det := by
  classical
  have hlow := L.k1_lower hJ
  set a := C *ᵥ Pi.single k1 1 with ha
  set y0 := C *ᵥ ξ0 with hy0
  have hCu := L.hC
  -- columns from the fixed space
  have hcol : ∀ k, ∃ b : σ → ℂ, k ≠ k1 → D.Tm y0 *ᵥ b = C *ᵥ Pi.single k 1 := by
    intro k
    by_cases hk : k = k1
    · exact ⟨0, fun h => absurd hk h⟩
    · obtain ⟨b, hb⟩ := D.field_span y0 (C *ᵥ Pi.single k 1) (L.fix_Fx hJ (by
        rw [L.act_col]; congr 1; funext i
        split_ifs with hi
        · subst hi; rw [Pi.single_eq_of_ne (Ne.symm hk), mul_zero]
        · rfl))
      exact ⟨b, fun _ => hb⟩
  choose b hb using hcol
  -- the averaged field with the root direction
  obtain ⟨κ, hκ1, hκ0⟩ := NCBez.interp (Finset.univ.image fun w => D.act w y0) y0 (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, D.act_one y0⟩)
  let ℓ : MvPolynomial σ ℂ := ∑ s, MvPolynomial.C (C⁻¹ k1 s) * X s
  have hℓ : ∀ x, eval x ℓ = (C⁻¹ *ᵥ x) k1 := fun x => by simp [ℓ, mulVec, dotProduct]
  have hℓC : ∀ x, eval (C *ᵥ x) ℓ = x k1 := fun x => by rw [hℓ, mulVec_mulVec, nonsing_inv_mul _ hCu, one_mulVec]
  obtain ⟨φ, hφ⟩ := D.field_avg (κ ^ 2 * ℓ) a
  let S := Finset.univ.filter fun w : W => D.act w y0 = y0
  have hS : (S.card : ℂ) ≠ 0 := by
    have : 0 < S.card := Finset.card_pos.mpr ⟨1, by simp [S, D.act_one]⟩
    exact_mod_cast this.ne'
  have hℓa : eval a ℓ = 1 := by rw [ha, hℓC, Pi.single_eq_same]
  have hℓadd : ∀ x (t : ℂ), eval (x + t • a) ℓ = eval x ℓ + t := fun x t => by
    rw [hℓ, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, ← hℓ, ← hℓ, hℓa, smul_eq_mul, mul_one]
  -- the root form and the root have opposite characters
  have hchar : ∀ g, D.act g y0 = y0 → ∀ x, eval (D.act g⁻¹ x) ℓ • D.act g a = eval x ℓ • a := by
    intro g hg x
    obtain ⟨t, ht⟩ := L.stab_move hJ hg a
    set z := D.act g⁻¹ x with hz
    have hx : x = D.act g z := (D.act_act_inv g x).symm
    -- `g` acts on `z = z' + ℓ(z) a`, `z'` fixed
    have h1 : D.act g (z - eval z ℓ • a) = z - eval z ℓ • a := by
      refine L.fix_Fx hJ ?_ g hg
      have h2 : z - eval z ℓ • a = C *ᵥ (fun k => if k = k1 then 0 else (C⁻¹ *ᵥ z) k) := by
        have h3 : z = C *ᵥ (C⁻¹ *ᵥ z) := by rw [mulVec_mulVec, mul_nonsing_inv _ hCu, one_mulVec]
        conv_lhs => rw [h3]
        rw [hℓC, ha, ← mulVec_smul, ← mulVec_sub]; congr 1; funext k
        by_cases hk : k = k1
        · subst hk; simp
        · simp [hk]
      rw [h2, L.act_col]; congr 1; funext k; split_ifs <;> simp
    have h4 : x = (z - eval z ℓ • a) + eval z ℓ • D.act g a := by
      rw [hx]; conv_lhs => rw [show z = (z - eval z ℓ • a) + eval z ℓ • a by abel]
      rw [map_add, h1, map_smul]
    have h5 : x = z + (eval z ℓ * t) • a := by
      rw [h4, ht, smul_add, smul_smul]; abel
    have h6 : eval x ℓ = eval z ℓ + eval z ℓ * t := by rw [h5, hℓadd]
    rw [h6, ht, smul_add, smul_smul, add_smul]
  have hev : ∀ f : MvPolynomial σ ℂ, Tendsto (fun u => eval (C *ᵥ ξ u) f) l (𝓝 (eval y0 f)) := fun f =>
    ((MvPolynomial.continuous_eval f).tendsto _).comp L.tends'
  have hwe : ∀ (w : W) (f : MvPolynomial σ ℂ) x, eval (D.act w x) f = eval x (sub (D.R w) f) := fun w f x => by rw [eval_sub]; rfl
  have hξ0 : ∀ᶠ u in l, ξ u k1 ≠ 0 := by
    have h3 : ∀ᶠ u in l, ρ u ∈ Set.Ioi (0 : ℝ) := L.hρ.eventually self_mem_nhdsWithin
    obtain ⟨K, hK⟩ := hlow.bound
    filter_upwards [h3, hK] with u hu h4 h5
    rw [h5, norm_zero, mul_zero, Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hu) _)] at h4
    exact absurd (Real.rpow_pos_of_pos hu A) (not_lt.mpr h4)
  -- the limit of the field in the root direction
  have hF : Tendsto (fun u => (ξ u k1)⁻¹ • (D.Tm (C *ᵥ ξ u) *ᵥ fun j => eval (D.P (C *ᵥ ξ u)) (φ j))) l (𝓝 ((S.card : ℂ) • a)) := by
    have h1 : ∀ w : W, Tendsto (fun u => (ξ u k1)⁻¹ • eval (D.act w⁻¹ (C *ᵥ ξ u)) (κ ^ 2 * ℓ) • D.act w a) l (𝓝 (if D.act w y0 = y0 then a else 0)) := by
      intro w
      split_ifs with hw
      · have hwi : D.act w⁻¹ y0 = y0 := by conv_lhs => rw [← hw]
                                           exact D.act_inv_act _ _
        have h2 : Tendsto (fun u => eval (D.act w⁻¹ (C *ᵥ ξ u)) κ ^ 2 • a) l (𝓝 ((1 : ℂ) ^ 2 • a)) := by
          refine Tendsto.smul_const (Tendsto.pow ?_ 2) a
          have := hev (sub (D.R w⁻¹) κ)
          rw [← hwe, hwi, hκ1] at this
          exact this.congr fun u => (hwe _ _ _).symm
        rw [one_pow, one_smul] at h2
        refine h2.congr' ?_
        filter_upwards [hξ0] with u hu
        rw [map_mul, map_pow, mul_smul, hchar w hw, hℓC, smul_smul, smul_smul]
        congr 1; field_simp
      · have hwi : D.act w⁻¹ y0 ≠ y0 := fun h => hw (by conv_lhs => rw [← h]
                                                        exact D.act_act_inv _ _)
        have hk0 : eval (D.act w⁻¹ y0) κ = 0 := hκ0 _ (Finset.mem_image.mpr ⟨w⁻¹, Finset.mem_univ _, rfl⟩) hwi
        have h2 : (fun u => eval (D.act w⁻¹ (C *ᵥ ξ u)) κ) =O[l] fun u => ρ u ^ A := by
          have := L.poly_lip (sub (D.R w⁻¹) κ)
          refine this.congr_left fun u => ?_
          rw [← hwe, ← hwe, hk0, sub_zero]
        have h3 : (fun u => eval (D.act w⁻¹ (C *ᵥ ξ u)) ℓ) =O[l] fun _ => (1 : ℝ) := by
          have := (hev (sub (D.R w⁻¹) ℓ)).isBigO_one ℝ
          exact this.congr_left fun u => (hwe _ _ _).symm
        have h4 : (fun u => (ξ u k1)⁻¹ * eval (D.act w⁻¹ (C *ᵥ ξ u)) (κ ^ 2 * ℓ)) =O[l] fun u => ρ u ^ A := by
          have h5 : (fun u => eval (D.act w⁻¹ (C *ᵥ ξ u)) (κ ^ 2 * ℓ)) =O[l] fun u => ξ u k1 * ((ρ u ^ A : ℝ) : ℂ) := by
            have h6 := (h2.mul h2).mul h3
            have h7 : (fun u => ρ u ^ A * ρ u ^ A * 1) =O[l] fun u => ξ u k1 * ((ρ u ^ A : ℝ) : ℂ) := by
              have h9 : (fun u => ρ u ^ A) =O[l] fun u => ((ρ u ^ A : ℝ) : ℂ) := IsBigO.of_bound 1 (Eventually.of_forall fun u => by simp)
              exact (hlow.mul h9).congr_left fun u => (mul_one _).symm
            exact (h6.congr_left fun u => by rw [map_mul, map_pow, pow_two]).trans h7
          obtain ⟨K, hK⟩ := h5.bound
          refine IsBigO.of_bound K ?_
          filter_upwards [hK, hξ0] with u hu1 hu2
          rw [norm_mul, norm_inv]
          rw [norm_mul, Complex.norm_real] at hu1
          have : 0 < ‖ξ u k1‖ := norm_pos_iff.mpr hu2
          rw [inv_mul_le_iff₀ this]; linarith
        have h5 := (h4.trans_tendsto L.rA).smul_const (D.act w a)
        rw [zero_smul] at h5
        exact h5.congr fun u => mul_smul _ _ _
    have h2 := tendsto_finsetSum Finset.univ fun w _ => h1 w
    have h3 : ∑ w : W, (if D.act w y0 = y0 then a else 0) = (S.card : ℂ) • a := by
      rw [← Finset.sum_filter, Finset.sum_const, Nat.cast_smul_eq_nsmul]
    rw [h3] at h2
    refine h2.congr fun u => ?_
    rw [hφ, Finset.smul_sum]
  -- the matrix of the columns
  let Z : ι → Matrix σ σ ℂ := fun u => Matrix.of fun i k => if k = k1 then ((ξ u k1)⁻¹ • (D.Tm (C *ᵥ ξ u) *ᵥ fun j => eval (D.P (C *ᵥ ξ u)) (φ j))) i else (D.Tm (C *ᵥ ξ u) *ᵥ b k) i
  let A' : ι → Matrix σ σ ℂ := fun u => Matrix.of fun j k => if k = k1 then eval (D.P (C *ᵥ ξ u)) (φ j) else b k j
  have hTlim : ∀ i j, Tendsto (fun u => D.Tm (C *ᵥ ξ u) i j) l (𝓝 (D.Tm y0 i j)) := fun i j => hev (D.q j i)
  have hZ : Tendsto (fun u => (Z u).det) l (𝓝 ((C * diagonal (fun k => if k = k1 then (S.card : ℂ) else 1)).det)) := by
    refine (continuous_id.matrix_det.tendsto _).comp (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun k => ?_)
    rw [mul_diagonal]
    by_cases hk : k = k1
    · subst hk
      have h1 := (tendsto_pi_nhds.mp hF) i
      simp only [Z, Matrix.of_apply, if_true, id]
      have h2 : ((S.card : ℂ) • a) i = C i k * (S.card : ℂ) := by simp [ha, mul_comm]
      rwa [h2] at h1
    · have h1 : Tendsto (fun u => (D.Tm (C *ᵥ ξ u) *ᵥ b k) i) l (𝓝 ((D.Tm y0 *ᵥ b k) i)) :=
        tendsto_finsetSum _ fun j _ => (hTlim i j).mul_const _
      rw [hb k hk] at h1
      simp only [Z, Matrix.of_apply, if_neg hk, id, mul_one]
      simpa using h1
  have hZ0 : (C * diagonal (fun k => if k = k1 then (S.card : ℂ) else 1)).det ≠ 0 := by
    rw [det_mul, det_diagonal]
    refine mul_ne_zero hCu.ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ => ?_)
    split_ifs
    · exact hS
    · exact one_ne_zero
  have hZA : ∀ u, (Z u).det = (ξ u k1)⁻¹ * ((D.Tm (C *ᵥ ξ u)).det * (A' u).det) := by
    intro u
    rw [← det_mul]
    have h1 : Z u = (D.Tm (C *ᵥ ξ u) * A' u) * diagonal (fun k => if k = k1 then (ξ u k1)⁻¹ else 1) := by
      ext i k
      rw [mul_diagonal]
      by_cases hk : k = k1
      · simp only [Z, A', Matrix.of_apply, hk, if_true, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, mulVec, dotProduct]; ring
      · simp only [Z, A', Matrix.of_apply, if_neg hk, Matrix.mul_apply, mulVec, dotProduct, mul_one]
    rw [h1, det_mul _ (diagonal _), det_diagonal, Finset.prod_ite_eq' Finset.univ k1, if_pos (Finset.mem_univ _), mul_comm]
  have hA' : (fun u => (A' u).det) =O[l] fun _ => (1 : ℝ) := by
    have h1 := det_bigO (M := A') (l := l) (g := fun _ _ => 1) (fun j k => by
      by_cases hk : k = k1
      · simp only [A', Matrix.of_apply, hk, if_true]
        have h2 : Tendsto (fun u => eval (D.P (C *ᵥ ξ u)) (φ j)) l (𝓝 (eval (D.P y0) (φ j))) :=
          ((MvPolynomial.continuous_eval (φ j)).tendsto _).comp (tendsto_pi_nhds.mpr fun i => hev (D.p i))
        exact h2.isBigO_one ℝ
      · simp only [A', Matrix.of_apply, if_neg hk]
        exact isBigO_const_const _ one_ne_zero _)
    simpa using h1
  have hone : (fun _ => (1 : ℝ)) =O[l] fun u => (Z u).det := by
    have := hZ.isBigO_one ℝ
    exact (hZ.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hZ0)))).mono (fun u hu => hu) |> fun h => by
      refine IsBigO.of_bound (2 / ‖(C * diagonal (fun k => if k = k1 then (S.card : ℂ) else 1)).det‖) ?_
      filter_upwards [h] with u hu
      have h0 : 0 < ‖(C * diagonal (fun k => if k = k1 then (S.card : ℂ) else 1)).det‖ := norm_pos_iff.mpr hZ0
      rw [norm_one, div_mul_eq_mul_div, le_div_iff₀ h0]; linarith
  have hξ1 : (fun u => ξ u k1) =O[l] fun u => (D.Tm (C *ᵥ ξ u)).det := by
    have honeC : (fun _ : ι => (1 : ℂ)) =O[l] fun u => (Z u).det := (isBigO_const_const (1 : ℂ) (one_ne_zero (α := ℝ)) l).trans hone
    have hAC : (fun u => (A' u).det) =O[l] fun _ => (1 : ℂ) := hA'.trans (isBigO_const_const (1 : ℝ) (one_ne_zero (α := ℂ)) l)
    have h1 := (isBigO_refl (fun u => ξ u k1) l).mul honeC
    have h2 : (fun u => ξ u k1 * (Z u).det) =ᶠ[l] fun u => (D.Tm (C *ᵥ ξ u)).det * (A' u).det := by
      filter_upwards [hξ0] with u hu
      rw [hZA]; field_simp
    have h3 := (isBigO_refl (fun u => (D.Tm (C *ᵥ ξ u)).det) l).mul hAC
    simp only [mul_one] at h1 h3
    exact h1.trans (h2.isBigO.trans h3)
  exact hlow.trans hξ1

end Loc

end QDat

end NCL.CRG

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder

namespace NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace QDat

open Rp

variable {W : Type} [Group W] [Fintype W] (D : QDat σ W)

theorem P_zero : D.P 0 = 0 := by
  funext j
  have := D.P_smul 0 0 j
  rw [smul_zero, zero_pow (by have := D.d_ge j; omega), zero_mul] at this
  exact this

/-- the angles of `c` -/
noncomputable def tc (j : σ) : ℝ := (D.h + 1 - D.d j) / D.h

theorem hpos : (0 : ℝ) < D.h := by have := D.h_ge; exact_mod_cast (by omega : 0 < D.h)

theorem tc_pos (j : σ) : 0 < D.tc j := by
  have h1 : (D.d j : ℝ) ≤ D.h := by exact_mod_cast D.d_le j
  exact div_pos (by linarith) D.hpos

theorem htc (j : σ) : 0 ≤ D.tc j ∧ D.tc j < 1 := by
  refine ⟨(D.tc_pos j).le, ?_⟩
  have h1 : (2 : ℝ) ≤ D.d j := by exact_mod_cast D.d_ge j
  rw [tc, div_lt_one D.hpos]; linarith

theorem hCJ : IsUnit ((D.J D.v)⁻¹).det := by
  rw [det_nonsing_inv]; exact ((isUnit_iff_ne_zero.mpr (D.det_J_ne_zero D.v D.v_reg))).ringInverse

theorem hJu : IsUnit (D.J D.v).det := isUnit_iff_ne_zero.mpr (D.det_J_ne_zero D.v D.v_reg)

theorem zeta_tc (j : σ) : Complex.exp (2 * Real.pi * Complex.I / D.h) ^ (D.d j - 1) * Complex.exp (2 * Real.pi * Complex.I * D.tc j) = 1 := by
  have h0 : (D.h : ℂ) ≠ 0 := by have := D.h_ge; exact_mod_cast (by omega : D.h ≠ 0)
  have h2 := D.d_ge j
  rw [← Complex.exp_nat_mul, ← Complex.exp_add, tc, Nat.cast_sub (by omega)]
  rw [show ((D.d j : ℂ) - (1 : ℕ)) * (2 * Real.pi * Complex.I / D.h) + 2 * Real.pi * Complex.I * (((D.h + 1 - D.d j : ℝ) / D.h : ℝ) : ℂ) = 2 * Real.pi * Complex.I by
    push_cast; field_simp; ring]
  exact Complex.exp_two_pi_mul_I

/-- the eigenvectors of `c` from the Jacobian at `v` -/
theorem hsJ : D.R D.c * (D.J D.v)⁻¹ = (D.J D.v)⁻¹ * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * D.tc k)) := by
  set Z : Matrix σ σ ℂ := diagonal fun k => Complex.exp (2 * Real.pi * Complex.I / D.h) ^ (D.d k - 1) with hZ
  set T : Matrix σ σ ℂ := diagonal fun k => Complex.exp (2 * Real.pi * Complex.I * D.tc k)
  have h1 : Z * D.J D.v * D.R D.c = D.J D.v := by
    have h2 := D.J_act D.c D.v
    have h3 : D.act D.c D.v = Complex.exp (2 * Real.pi * Complex.I / D.h) • D.v := D.cv
    rw [h3] at h2
    have h4 : D.J (Complex.exp (2 * Real.pi * Complex.I / D.h) • D.v) = Z * D.J D.v := by
      ext j s; rw [J_smul, diagonal_mul]
    rw [← h4, h2]
  have hZT : T * Z = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext k; rw [mul_comm]; exact D.zeta_tc k
  have h2 : D.J D.v * D.R D.c = T * D.J D.v := by
    conv_rhs => rw [← h1]
    rw [Matrix.mul_assoc Z, ← Matrix.mul_assoc T, hZT, Matrix.one_mul]
  calc D.R D.c * (D.J D.v)⁻¹ = (D.J D.v)⁻¹ * (D.J D.v * D.R D.c) * (D.J D.v)⁻¹ := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ D.hJu, Matrix.one_mul]
    _ = _ := by rw [h2, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ D.hJu, Matrix.mul_one]

theorem c_fix (x : σ → ℂ) (hx : D.act D.c x = x) : x = 0 := by
  have h0 : x = (D.J D.v)⁻¹ *ᵥ (D.J D.v *ᵥ x) := by rw [mulVec_mulVec, nonsing_inv_mul _ D.hJu, one_mulVec]
  set y := D.J D.v *ᵥ x with hy
  have h1 : (D.J D.v)⁻¹ *ᵥ (fun k => Complex.exp (2 * Real.pi * Complex.I * D.tc k) * y k) = (D.J D.v)⁻¹ *ᵥ y := by
    rw [← h0]; conv_rhs => rw [← hx, h0]
    rw [act_apply, mulVec_mulVec, D.hsJ, ← mulVec_mulVec]; congr 1; funext k; rw [mulVec_diagonal]
  have h2 := congrArg (fun z => D.J D.v *ᵥ z) h1
  simp only [mulVec_mulVec, mul_nonsing_inv _ D.hJu, one_mulVec] at h2
  rw [h0]
  have h3 : y = 0 := by
    funext k
    have h4 := congrFun h2 k
    have h5 : Complex.exp (2 * Real.pi * Complex.I * D.tc k) ≠ 1 := by
      intro h
      rw [Complex.exp_eq_one_iff] at h
      obtain ⟨n, hn⟩ := h
      have h6 : ((D.tc k : ℂ)) * (2 * Real.pi * Complex.I) = n * (2 * Real.pi * Complex.I) := by rw [← hn]; ring
      have h7 : D.tc k = n := by exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero h6
      have h8 := D.tc_pos k; have h9 := (D.htc k).2
      rw [h7] at h8 h9
      have h8 : (0 : ℤ) < n := by exact_mod_cast h8
      have h9 : n < (1 : ℤ) := by exact_mod_cast h9
      omega
    have h6 : (Complex.exp (2 * Real.pi * Complex.I * D.tc k) - 1) * y k = 0 := by linear_combination h4
    exact (mul_eq_zero.mp h6).resolve_left (sub_ne_zero.mpr h5)
  rw [h3, mulVec_zero]

theorem cod_c : D.cod D.c = Fintype.card σ := by
  have : D.fixS D.c = ⊥ := by rw [eq_bot_iff]; intro x hx; exact D.c_fix x (D.mem_fixS.mp hx)
  rw [cod, this, finrank_bot, Nat.sub_zero]

theorem hccJ : (D.cod D.c : ℝ) = ∑ k, if D.tc k = 0 then 0 else 1 := by
  rw [cod_c]
  have : ∀ k, (if D.tc k = 0 then (0 : ℝ) else 1) = 1 := fun k => if_neg (D.tc_pos k).ne'
  simp [this]

/-- the exponents at infinity, with the regular eigenvector as the only growing column -/
theorem specInf [Nonempty σ] : ∃ (C : Matrix σ σ ℂ) (b : σ → ℝ) (k0 : σ), IsUnit C.det ∧
    D.R D.c * C = C * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * b k)) ∧ ∑ k, b k = ∑ k, D.tc k - (Fintype.card σ - 1) ∧
    b k0 = 1 / D.h ∧ (∀ k, k ≠ k0 → b k < 0) ∧ (fun i => C i k0) = D.v := by
  classical
  have hv0 : ∃ k, (D.J D.v *ᵥ D.v) k ≠ 0 := by
    by_contra h; push Not at h
    have h1 : D.v = 0 := D.c_fix D.v (by
      have h2 : D.v = (D.J D.v)⁻¹ *ᵥ (D.J D.v *ᵥ D.v) := by rw [mulVec_mulVec, nonsing_inv_mul _ D.hJu, one_mulVec]
      rw [show D.J D.v *ᵥ D.v = 0 from funext h, mulVec_zero] at h2
      rw [h2, map_zero])
    have h2 : D.c = 1 := D.v_reg D.c (by rw [h1, mulVec_zero])
    have h3 := D.cod_c
    rw [h2, cod_one] at h3
    exact Fintype.card_ne_zero h3.symm
  obtain ⟨k0, hk0⟩ := hv0
  have hd0 : D.d k0 = D.h := by
    by_contra hne
    apply hk0
    have h1 := NCL.Dat.euler_eval (D.hom k0) D.v
    have h2 : (D.J D.v *ᵥ D.v) k0 = D.d k0 * D.P D.v k0 := by
      rw [show D.P D.v k0 = eval D.v (D.p k0) from rfl, ← h1, dotProduct_comm]; rfl
    rw [h2, D.P_v k0 hne, mul_zero]
  set C := ((D.J D.v)⁻¹).updateCol k0 D.v with hC
  have ht0 : D.tc k0 = 1 / D.h := by rw [tc, hd0]; congr 1; ring
  refine ⟨C, fun k => if k = k0 then D.tc k else D.tc k - 1, k0, ?_, ?_, ?_, by simp [ht0], fun k hk => ?_, funext fun i => updateCol_self⟩
  · have h1 : C.det = (D.J D.v *ᵥ D.v) k0 * ((D.J D.v)⁻¹).det := by
      have h2 := congrFun (Matrix.cramer_eq_adjugate_mulVec (D.J D.v)⁻¹ D.v) k0
      rw [Matrix.cramer_apply] at h2
      rw [hC, h2]
      have h3 : D.J D.v = ((D.J D.v)⁻¹.det)⁻¹ • (D.J D.v)⁻¹.adjugate := by
        conv_lhs => rw [← nonsing_inv_nonsing_inv _ D.hJu, Matrix.inv_def (D.J D.v)⁻¹, Ring.inverse_eq_inv']
      have h4 : (D.J D.v *ᵥ D.v) k0 = ((D.J D.v)⁻¹.det)⁻¹ * ((D.J D.v)⁻¹.adjugate *ᵥ D.v) k0 := by
        rw [← smul_eq_mul, ← Pi.smul_apply, ← smul_mulVec, ← h3]
      have := D.hCJ.ne_zero
      rw [h4]; field_simp
    rw [h1]; exact isUnit_iff_ne_zero.mpr (mul_ne_zero hk0 D.hCJ.ne_zero)
  · have h1 : (fun k => Complex.exp (2 * Real.pi * Complex.I * ((if k = k0 then D.tc k else D.tc k - 1 : ℝ) : ℂ))) = fun k => Complex.exp (2 * Real.pi * Complex.I * D.tc k) := by
      funext k
      split_ifs
      · rfl
      · push_cast; rw [mul_sub, Complex.exp_sub, mul_one, Complex.exp_two_pi_mul_I, div_one]
    rw [h1]
    ext i k
    rw [mul_diagonal]
    by_cases hk : k = k0
    · subst hk
      have h2 : (D.R D.c * C) i k = (D.act D.c D.v) i := by
        rw [Matrix.mul_apply, act_apply]; exact Finset.sum_congr rfl fun j _ => by rw [hC, updateCol_self]
      have h3 : D.act D.c D.v = Complex.exp (2 * Real.pi * Complex.I / D.h) • D.v := D.cv
      rw [h2, h3, hC, updateCol_self, ht0, Pi.smul_apply, smul_eq_mul, mul_comm]
      congr 2; push_cast; ring
    · have h2 : (D.R D.c * C) i k = (D.R D.c * (D.J D.v)⁻¹) i k := by
        rw [Matrix.mul_apply, Matrix.mul_apply]; exact Finset.sum_congr rfl fun j _ => by rw [hC, updateCol_ne hk]
      rw [h2, D.hsJ, mul_diagonal, hC, updateCol_ne hk]
  · have h3 : ∀ k, (if k = k0 then D.tc k else D.tc k - 1) = D.tc k - 1 + if k = k0 then 1 else 0 := fun k => by split_ifs <;> ring
    simp only [h3]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ k0]
    simp; linarith
  · simp only [if_neg hk]; linarith [(D.htc k).2]

variable {D} {M : ℕ} {a : ℤ → W}

/-- the section for a label with additive codimensions and without a puncture at 0 -/
theorem sec [Nonempty σ] (hBG : BGSplit) (hM : 1 ≤ M) (ha : ∀ j, a (j + M) = D.c * a j * D.c⁻¹) (h1a : pr a M * D.c = 1)
    (hlen : ∑ i ∈ Finset.range M, D.cod (a (i + 1)) = Fintype.card σ) :
    ∃ (f0 : ℂ → σ → ℂ) (q : σ → ℂ) (α : ℂ) (Ce : ℕ → Matrix σ σ ℂ) (te : ℕ → σ → ℝ), α ≠ 0 ∧
      (∀ w, Complex.exp w ^ M ≠ 1 → D.P (f0 w) = q + Complex.exp w • D.P (α • D.v)) ∧
      (∀ j, IsUnit (Ce j).det) ∧ (∀ j k, 0 ≤ te j k ∧ te j k < 1) ∧
      (∀ j : ℕ, D.R (a j)⁻¹ * Ce j = Ce j * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * te j k))) ∧
      (∀ j : ℕ, (D.cod (a j)⁻¹ : ℝ) = ∑ k, if te j k = 0 then 0 else 1) ∧
      ∑ k, D.tc k = ∑ j ∈ Finset.range M, ∑ k, te j k ∧
      ∀ i < M, ∃ φ : σ → ℂ → ℂ, (∀ k, AnalyticAt ℂ (φ k) (Complex.exp ⟨0, st M i⟩)) ∧
        ∀ u ∈ hs' M i, f0 u = Ce i *ᵥ fun k => Complex.exp (te i k * Complex.log (u - ⟨0, st M i⟩)) * φ k (Complex.exp u) := by
  classical
  obtain ⟨C0, t0, hC0, ht0, hs0, hc0⟩ := D.spec (pr a M * D.c)
  choose Ce te hCe hte hse hce using fun j : ℕ => D.spec (a j)⁻¹
  obtain ⟨Cc, b, k0, hCc, hsc, hb, hb0, hbn, hβ⟩ := D.specInf
  have hang := ang_eq hBG hM ha hC0 ht0 hs0 hc0 hCe hte hse hce D.hCJ D.htc D.hsJ D.hccJ D.cod_c (by rw [h1a, cod_one, zero_add]; exact hlen)
  have ht00 : ∀ k, t0 k = 0 := by
    intro k
    rw [h1a, cod_one, Nat.cast_zero] at hc0
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by split_ifs <;> norm_num)).mp hc0.symm k (Finset.mem_univ _)
    by_contra h; rw [if_neg h] at h1; exact one_ne_zero h1
  obtain ⟨e, φ0, φe, H, Y, y1, y2, y3, y4, y5, y6, y7, y8⟩ := glue hBG hM ha hC0 hs0 hCe hse hCc hsc
  have hh : (2 : ℝ) ≤ D.h := by exact_mod_cast D.h_ge
  have hh0 : (D.h : ℂ) ≠ 0 := by exact_mod_cast (by have := D.h_ge; omega : D.h ≠ 0)
  obtain ⟨l0, hl0⟩ := ang_nat hC0 (fun k => (ht0 k).1) hs0
  choose l hl using fun j => ang_nat (hCe j) (fun k => (hte j k).1) (hse j)
  have hdeg0 := deg hM (fun g => D.R_det_pow g) hC0 hCe hCc hl0 hl y1 y2 y3 y4 y5 y6 y7 y8
  have hmW : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  rw [← hl0, Finset.sum_congr rfl fun j _ => (hl j).symm, ← Finset.mul_sum, ← mul_add] at hdeg0
  have hdeg1 := le_of_mul_le_mul_left hdeg0 hmW
  have hdeg : ∑ k, e k ≤ Fintype.card σ - 1 := by
    have : (∑ k, (e k : ℝ)) ≤ Fintype.card σ - 1 := by linarith
    exact_mod_cast this
  obtain ⟨m, hm⟩ : ∃ m, e m ≤ 0 := by
    by_contra h; push Not at h
    have : (Fintype.card σ : ℤ) ≤ ∑ k, e k := by
      calc (Fintype.card σ : ℤ) = ∑ _k : σ, (1 : ℤ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun k _ => h k
    omega
  let f0 : ℂ → σ → ℂ := fun w i => Y w i m
  have hf0 : D.Web M a f0 := Web.of hM y1 y3 m
  have hne0 : ∀ w, f0 w ≠ 0 := fun w h => (y2 w).ne_zero (Matrix.det_eq_zero_of_column_eq_zero m fun i => congrFun h i)
  let gI : ℂ → σ → ℂ := fun w k => Complex.exp (b k * w) * (H (Complex.exp (-w)) k m * Complex.exp (e m * w))
  have hfI : ∀ w : ℂ, 0 < w.re → f0 w = Cc *ᵥ gI w := by
    intro w hw
    simp only [f0]
    rw [y8 w hw, PhI, Matrix.mul_assoc, colmul]
    simp only [mul_diagonal]; rfl
  let xI : σ → ℂ := fun k => if k = k0 ∧ e m = 0 then H 0 k m else 0
  have hH : ∀ k, Tendsto (fun w : ℂ => H (Complex.exp (-w)) k m) (comap Complex.re atTop) (𝓝 (H 0 k m)) := fun k =>
    ((y6 k m).continuousAt.tendsto).comp eln
  have hem : (e m : ℝ) ≤ 0 := by exact_mod_cast hm
  have hlimI : Tendsto (fun w => Complex.exp (-(w / D.h)) • f0 w) (comap Complex.re atTop) (𝓝 (Cc *ᵥ xI)) := by
    have h1 : Tendsto (fun w => fun k => Complex.exp (((b k - 1 / D.h + e m : ℝ) : ℂ) * w) * H (Complex.exp (-w)) k m) (comap Complex.re atTop) (𝓝 xI) := by
      rw [tendsto_pi_nhds]; intro k
      by_cases h : k = k0 ∧ e m = 0
      · simp only [xI, if_pos h]
        refine (hH k).congr fun w => ?_
        rw [h.1, hb0, h.2]; simp
      · simp only [xI, if_neg h]
        have hneg : b k - 1 / D.h + e m < 0 := by
          have hp : (0 : ℝ) < 1 / D.h := by positivity
          by_cases hk : k = k0
          · have : e m ≠ 0 := fun h' => h ⟨hk, h'⟩
            have h2 : (e m : ℝ) < 0 := lt_of_le_of_ne hem (by exact_mod_cast this)
            rw [hk, hb0]; linarith
          · linarith [hbn k hk]
        simpa using (el hneg).mul (hH k)
    have hcts : Continuous fun x : σ → ℂ => Cc *ᵥ x := by fun_prop
    refine ((hcts.tendsto xI).comp h1).congr' ?_
    filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with w hw
    rw [hfI w hw, ← mulVec_smul]
    simp only [Function.comp]
    congr 1; funext k
    simp only [gI, Pi.smul_apply, smul_eq_mul]
    rw [show ((b k - 1 / D.h + e m : ℝ) : ℂ) * w = -(w / D.h) + b k * w + e m * w by push_cast; ring, Complex.exp_add, Complex.exp_add]; ring
  -- the basic invariants along the section
  let γ : σ → ℂ := fun j => if D.d j = D.h then D.P (Cc *ᵥ xI) j else 0
  have key : ∀ j, ∃ q : ℂ, ∀ w, Complex.exp w ^ M ≠ 1 → eval (f0 w) (D.p j) = q + γ j * Complex.exp w := by
    intro j
    have hper : ∀ w, eval (f0 (w + 2 * Real.pi * Complex.I)) (D.p j) = eval (f0 w) (D.p j) := fun w => by rw [hf0.per]; exact D.inv_p j _ _
    obtain ⟨Φ, h1, h2⟩ := desc hM (G := fun w => eval (f0 w) (D.p j)) (hf0.inv_diff hM (D.p j) (D.inv_p j)) hper (by
      intro z0 hz0
      rcases hz0 with rfl | hz0
      · obtain ⟨B, hB⟩ := colbd y4.1 m
        obtain ⟨K, hK⟩ := pbd (D.p j) C0 B
        refine ⟨K, ?_⟩
        filter_upwards [mem_nhdsWithin_of_mem_nhds hB, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with z hz1 hz2 w hw
        have hz3 : ‖Complex.exp w‖ < 1 := by rw [hw]; simpa using hz2
        have h3 : f0 w = D.act (lam a (fl M w.im))⁻¹ (C0 *ᵥ fun k => Complex.exp (t0 k * w) * φ0 z k m) := by
          rw [← colmul, ← hw]
          simp only [f0]; rw [y4.2.2 w hz3, Ph0, Matrix.mul_assoc]; rfl
        rw [h3, D.inv_p]
        refine hK _ (hz1 _ fun k => ?_)
        rw [Complex.norm_exp] at hz3 ⊢
        have h5 : w.re < 0 := Real.exp_lt_one_iff.mp hz3
        have h6 : (t0 k * w : ℂ).re = t0 k * w.re := by simp
        rw [h6]; exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (ht0 k).1 h5.le)
      · obtain ⟨i, hi, rfl⟩ := root_cases hM hz0
        set w1 : ℂ := ⟨0, st M i⟩ with hw1
        obtain ⟨B, hB⟩ := colbd (y5 i hi).1 m
        obtain ⟨K, hK⟩ := pbd (D.p j) (Ce i) B
        refine bd_root hper w1 (C := K) ?_
        have h4 : hs' M i ∈ 𝓝 w1 := (strip_open _ _).mem_nhds ⟨by change _ < st M i; linarith [(piM hM).1], by change st M i < _; linarith [(piM hM).1]⟩
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Complex.continuous_exp.continuousAt.eventually hB), mem_nhdsWithin_of_mem_nhds h4,
          mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds w1 one_pos)] with u hu1 hu2 hu3
        have h3 : f0 u = Ce i *ᵥ fun k => Complex.exp (te i k * Complex.log (u - w1)) * φe i (Complex.exp u) k m := by
          rw [← colmul]
          simp only [f0]; rw [(y5 i hi).2.2 u hu2, PhE]
        rw [h3]
        refine hK _ (hu1 _ fun k => ?_)
        rw [Complex.norm_exp]
        have h6 : (te i k * Complex.log (u - w1) : ℂ).re = te i k * Real.log ‖u - w1‖ := by simp [Complex.log_re]
        rw [h6]
        refine Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (hte i k).1 (Real.log_nonpos (norm_nonneg _) ?_))
        rw [Metric.mem_ball, dist_eq_norm] at hu3; exact hu3.le)
    have h3 : Tendsto (fun w => (Complex.exp w)⁻¹ * eval (f0 w) (D.p j)) (comap Complex.re atTop) (𝓝 (γ j)) := by
      have h4 : Tendsto (fun w => eval (Complex.exp (-(w / D.h)) • f0 w) (D.p j)) (comap Complex.re atTop) (𝓝 (D.P (Cc *ᵥ xI) j)) :=
        ((MvPolynomial.continuous_eval (D.p j)).tendsto _).comp hlimI
      have h5 : ∀ w, (Complex.exp w)⁻¹ * eval (f0 w) (D.p j) = Complex.exp ((((D.d j : ℝ) / D.h - 1 : ℝ) : ℂ) * w) * eval (Complex.exp (-(w / D.h)) • f0 w) (D.p j) := by
        intro w
        rw [hom_eval (D.hom j), ← mul_assoc, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_neg]
        congr 2; push_cast; ring
      simp only [h5]
      by_cases hj : D.d j = D.h
      · simp only [γ, if_pos hj]
        have : ((D.d j : ℝ) / D.h - 1) = 0 := by rw [hj, div_self (by linarith), sub_self]
        simpa [this] using h4
      · simp only [γ, if_neg hj]
        have hneg : (D.d j : ℝ) / D.h - 1 < 0 := by
          have : (D.d j : ℝ) < D.h := by exact_mod_cast lt_of_le_of_ne (D.d_le j) hj
          rw [sub_neg, div_lt_one (by linarith)]; exact this
        simpa using (el hneg).mul h4
    refine ⟨Φ 0, fun w hw => ?_⟩
    have h4 := entire_affine h1 (desc_lim hM (G := fun w => (Complex.exp w)⁻¹ * eval (f0 w) (D.p j)) (Φ := fun z => z⁻¹ * Φ z) (fun w hw => by rw [h2 w hw]) h3) (Complex.exp w)
    rw [← h2 w hw]; exact h4
  choose q hq using key
  have hPf : ∀ w, Complex.exp w ^ M ≠ 1 → D.P (f0 w) = q + Complex.exp w • γ := by
    intro w hw; funext j
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    exact hq j w hw
  have hγ0 : γ ≠ 0 := by
    intro h0
    -- constant on the right half plane
    have h1 : ∀ w ∈ {u : ℂ | 0 < u.re}, f0 w ∈ D.P ⁻¹' {q} := fun w hw => by
      rw [Set.mem_preimage, hPf w ((ns_iff hM w).mp (Or.inl (ne_of_gt hw))), h0, smul_zero, add_zero]; rfl
    have h2 : ContinuousOn f0 {u : ℂ | 0 < u.re} := fun w hw => (hf0.an2 w hw).continuousAt.continuousWithinAt
    have h3 : (f0 '' {u : ℂ | 0 < u.re}).Subsingleton :=
      Set.Countable.isTotallyDisconnected ((D.fiber_finite q).subset (Set.image_subset_iff.mpr h1)).countable _ subset_rfl ((right_convex 0).isPreconnected.image _ h2)
    have h4 : (1 : ℂ) ∈ {u : ℂ | 0 < u.re} := by simp
    have h5 := h3 ⟨_, sh_pos h4, rfl⟩ ⟨_, h4, rfl⟩
    rw [hf0.per] at h5
    exact hne0 1 (D.c_fix _ h5)
  have hxI : xI ≠ 0 := by
    intro h; apply hγ0; funext j; simp only [γ, h, mulVec_zero, D.P_zero]; split_ifs <;> rfl
  have hem0 : e m = 0 := by
    by_contra h; exact hxI (funext fun k => if_neg fun h' => h h'.2)
  have hxv : Cc *ᵥ xI = H 0 k0 m • D.v := by
    have h1 : xI = Pi.single k0 (H 0 k0 m) := by
      funext k; simp only [xI, hem0, and_true]
      by_cases h : k = k0
      · subst h; simp
      · simp [h]
    rw [h1, mulVec_single, ← hβ]; funext i; simp [mul_comm]
  set α : ℂ := H 0 k0 m with hα
  have hαn : α ≠ 0 := by
    intro h; apply hxI
    funext k; simp only [xI]; split_ifs with h1
    · rw [h1.1]; exact h
    · rfl
  have hγP : γ = D.P (α • D.v) := by
    funext j; simp only [γ, hxv]
    split_ifs with hj
    · rfl
    · rw [D.P_smul, D.P_v j hj, mul_zero]
  refine ⟨f0, q, α, Ce, te, hαn, fun w hw => by rw [hPf w hw, hγP], hCe, hte, hse, hce, ?_, fun i hi => ⟨fun k z => φe i z k m, fun k => (y5 i hi).1 k m, fun u hu => ?_⟩⟩
  · rw [hang]; simp [ht00]
  · rw [← colmul]
    simp only [f0]; rw [(y5 i hi).2.2 u hu, PhE]

end QDat

end NCL.CRG

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter Asymptotics

open scoped ComplexOrder

namespace NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- a polynomial in `exp u` has the order of its root multiplicity -/
theorem root_order {Φ : Polynomial ℂ} (h0 : Φ ≠ 0) (w1 : ℂ) :
    ((fun u => Φ.eval (Complex.exp u)) =O[𝓝[≠] w1] fun u => ‖u - w1‖ ^ ((Φ.rootMultiplicity (Complex.exp w1) : ℕ) : ℝ)) ∧
    ((fun u => ‖u - w1‖ ^ ((Φ.rootMultiplicity (Complex.exp w1) : ℕ) : ℝ)) =O[𝓝[≠] w1] fun u => Φ.eval (Complex.exp u)) := by
  set x := Complex.exp w1 with hx
  set r := Φ.rootMultiplicity x with hr
  obtain ⟨Q, hQ, hQ0⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd Φ h0 x
  rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def] at hQ0
  have h1 : Tendsto (slope Complex.exp w1) (𝓝[≠] w1) (𝓝 x) := hasDerivAt_iff_tendsto_slope.mp (Complex.hasDerivAt_exp w1)
  have h2 : Tendsto (fun u => slope Complex.exp w1 u ^ r * Q.eval (Complex.exp u)) (𝓝[≠] w1) (𝓝 (x ^ r * Q.eval x)) := by
    refine (h1.pow r).mul ?_
    have : Continuous fun u => Q.eval (Complex.exp u) := Q.continuous.comp Complex.continuous_exp
    exact (this.tendsto w1).mono_left nhdsWithin_le_nhds
  have hκ : x ^ r * Q.eval x ≠ 0 := mul_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero _)) hQ0
  have h3 : (fun u => Φ.eval (Complex.exp u)) =ᶠ[𝓝[≠] w1] fun u => (u - w1) ^ r * (slope Complex.exp w1 u ^ r * Q.eval (Complex.exp u)) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu : u - w1 ≠ 0 := sub_ne_zero.mpr hu
    conv_lhs => rw [hQ]
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, ← mul_assoc, ← mul_pow, slope_def_field, ← hr]
    congr 2; field_simp; rfl
  have h4 : ∀ u : ℂ, ‖u - w1‖ ^ ((r : ℕ) : ℝ) = ‖(u - w1) ^ r‖ := fun u => by rw [Real.rpow_natCast, norm_pow]
  constructor
  · refine h3.trans_isBigO ?_
    have h5 := (isBigO_refl (fun u => (u - w1) ^ r) (𝓝[≠] w1)).mul (h2.isBigO_one ℂ)
    simp only [mul_one] at h5
    exact h5.norm_right.congr_right fun u => (h4 u).symm
  · refine IsBigO.trans ?_ h3.symm.isBigO
    have h5 : (fun _ : ℂ => (1 : ℂ)) =O[𝓝[≠] w1] fun u => slope Complex.exp w1 u ^ r * Q.eval (Complex.exp u) := by
      refine IsBigO.of_bound (2 / ‖x ^ r * Q.eval x‖) ?_
      have h0' : 0 < ‖x ^ r * Q.eval x‖ := norm_pos_iff.mpr hκ
      filter_upwards [h2.norm.eventually (lt_mem_nhds (half_lt_self h0'))] with u hu
      rw [norm_one, div_mul_eq_mul_div, le_div_iff₀ h0']; linarith
    have h6 := (isBigO_refl (fun u => (u - w1) ^ r) (𝓝[≠] w1)).mul h5
    simp only [mul_one] at h6
    exact h6.norm_left.congr_left fun u => (h4 u).symm

theorem rho_lim (w1 : ℂ) : Tendsto (fun u : ℂ => ‖u - w1‖) (𝓝[≠] w1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have : Continuous fun u : ℂ => ‖u - w1‖ := by fun_prop
    have h := this.tendsto w1
    rw [sub_self, norm_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hu)

theorem pow_order {w1 : ℂ} {f : ℂ → ℂ} {B : ℝ} {N r : ℕ} (hN : N ≠ 0) {Φ : Polynomial ℂ} (h0 : Φ ≠ 0) (hr : r = Φ.rootMultiplicity (Complex.exp w1))
    (hf : (fun u => Φ.eval (Complex.exp u)) =ᶠ[𝓝[≠] w1] fun u => f u ^ N) :
    ((f =O[𝓝[≠] w1] fun u => ‖u - w1‖ ^ B) → N * B ≤ r) ∧ (((fun u => ‖u - w1‖ ^ B) =O[𝓝[≠] w1] f) → (r : ℝ) ≤ N * B) ∧
    ((r : ℝ) = N * B → (fun u => ‖u - w1‖ ^ B) =O[𝓝[≠] w1] f) := by
  obtain ⟨h1, h2⟩ := root_order h0 w1
  rw [← hr] at h1 h2
  have hp : (fun u => ‖u - w1‖ ^ B) ^ N =ᶠ[𝓝[≠] w1] fun u => ‖u - w1‖ ^ (N * B) := by
    filter_upwards with u
    rw [Pi.pow_apply, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), mul_comm]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · by_contra hlt; push Not at hlt
    exact rpow_not (rho_lim w1) hlt (h2.trans (hf.trans_isBigO ((h.pow N).trans hp.isBigO)))
  · by_contra hlt; push Not at hlt
    exact rpow_not (rho_lim w1) hlt (hp.symm.trans_isBigO ((h.pow N).trans (hf.symm.trans_isBigO h1)))
  · refine IsBigO.of_pow hN ?_
    have h3 := h2.trans hf.isBigO
    rw [h] at h3
    exact IsBigO.trans hp.isBigO h3

namespace QDat

open Rp

variable {W : Type} [Group W] [Fintype W] (D : QDat σ W)

theorem v_smul_reg {α : ℂ} (h : α ≠ 0) : ∀ w, D.act w (α • D.v) = α • D.v → w = 1 := fun w hw => by
  rw [map_smul] at hw
  exact D.v_reg w (smul_right_injective _ h hw)

/-- the local picture at one puncture -/
theorem mk_loc {M : ℕ} {r : W} {f0 : ℂ → σ → ℂ} {w1 : ℂ} {C : Matrix σ σ ℂ} {te : σ → ℝ} {φ : σ → ℂ → ℂ} {S : Set ℂ} (hS : S ∈ 𝓝 w1)
    (hC : IsUnit C.det) (ht : ∀ k, 0 ≤ te k ∧ te k < 1) (hs : D.R r * C = C * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * te k)))
    (hcod : (D.cod r : ℝ) = ∑ k, if te k = 0 then 0 else 1) (h1 : D.cod r = 1)
    (hφ : ∀ k, AnalyticAt ℂ (φ k) (Complex.exp w1)) (hf : ∀ u ∈ S, f0 u = C *ᵥ fun k => Complex.exp (te k * Complex.log (u - w1)) * φ k (Complex.exp u)) :
    ∃ (k1 : σ) (ξ : ℂ → σ → ℂ) (ξ0 : σ → ℂ), D.Loc (𝓝[≠] w1) (fun u => ‖u - w1‖) (∑ k, te k) k1 r C ξ ξ0 ∧ f0 =ᶠ[𝓝[≠] w1] fun u => C *ᵥ ξ u := by
  classical
  -- exactly one angle is not zero
  have hcard : (Finset.univ.filter fun k => te k ≠ 0).card = 1 := by
    rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => te k = 0)] at hcod
    rw [Finset.sum_congr rfl (fun k hk => if_pos (Finset.mem_filter.mp hk).2), Finset.sum_const_zero, zero_add,
      Finset.sum_congr rfl (fun k hk => if_neg (Finset.mem_filter.mp hk).2), Finset.sum_const, nsmul_eq_mul, mul_one] at hcod
    exact_mod_cast hcod.symm
  obtain ⟨k1, hk1⟩ := Finset.card_eq_one.mp hcard
  have hk1n : te k1 ≠ 0 := (Finset.mem_filter.mp (hk1 ▸ Finset.mem_singleton_self k1 : k1 ∈ Finset.univ.filter fun k => te k ≠ 0)).2
  have hk0 : ∀ k, k ≠ k1 → te k = 0 := by
    intro k hk; by_contra h
    exact hk (Finset.mem_singleton.mp (hk1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hsum : ∑ k, te k = te k1 := Finset.sum_eq_single k1 (fun k _ hk => hk0 k hk) (fun h => absurd (Finset.mem_univ _) h)
  rw [hsum]
  set A := te k1 with hA
  have hA0 : 0 < A := lt_of_le_of_ne (ht k1).1 (Ne.symm hk1n)
  have hA1 : A < 1 := (ht k1).2
  have hρ := rho_lim w1
  let ψ : σ → ℂ → ℂ := fun k u => φ k (Complex.exp u)
  have hψ : ∀ k, (fun u => ψ k u - ψ k w1) =O[𝓝[≠] w1] fun u => ‖u - w1‖ ^ (1 : ℝ) := by
    intro k
    have h2 : DifferentiableAt ℂ (ψ k) w1 := (hφ k).differentiableAt.comp w1 Complex.differentiableAt_exp
    have h3 := h2.hasFDerivAt.isBigO_sub.mono (nhdsWithin_le_nhds (s := {w1}ᶜ))
    refine h3.norm_right.congr_right fun u => ?_
    rw [Real.rpow_one]
  have hψ1 : ∀ k, (fun u => ψ k u) =O[𝓝[≠] w1] fun _ => (1 : ℝ) := by
    intro k
    have h2 : ContinuousAt (ψ k) w1 := (hφ k).continuousAt.comp Complex.continuous_exp.continuousAt
    exact (h2.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ
  have hσ : ∀ u : ℂ, u ≠ w1 → ‖Complex.exp (A * Complex.log (u - w1))‖ = ‖u - w1‖ ^ A := by
    intro u hu
    have : 0 < ‖u - w1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu)
    rw [Complex.norm_exp, Real.rpow_def_of_pos this]; congr 1; simp [Complex.log_re, mul_comm]
  have hσO : (fun u => Complex.exp (A * Complex.log (u - w1))) =O[𝓝[≠] w1] fun u => ‖u - w1‖ ^ A := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [hσ u hu, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hσO' : (fun u => ‖u - w1‖ ^ A) =O[𝓝[≠] w1] fun u => Complex.exp (A * Complex.log (u - w1)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [hσ u hu, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  refine ⟨k1, fun u k => Complex.exp (te k * Complex.log (u - w1)) * φ k (Complex.exp u), fun k => if k = k1 then 0 else ψ k w1,
    { A0 := hA0, A1 := hA1, hC := hC, hr := ?_, hρ := hρ, z0 := by simp, lim := ?_, alt := ?_ }, ?_⟩
  · rw [hs]; congr 2; funext k
    split_ifs with h
    · rw [h]
    · rw [hk0 k h]; simp
  · intro k
    beta_reduce
    split_ifs with h
    · subst h
      simp only [sub_zero]
      simpa using hσO.mul (hψ1 k)
    · simp only [hk0 k h, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
      exact (hψ k).trans (rpow_mono hρ hA1.le)
  · by_cases h : ψ k1 w1 = 0
    · right
      have h2 := hψ k1
      simp only [h, sub_zero] at h2
      refine (hσO.mul h2).trans (EventuallyEq.isBigO ?_)
      filter_upwards [self_mem_nhdsWithin] with u hu
      have : 0 < ‖u - w1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu)
      rw [← Real.rpow_add this, add_comm]
    · left
      have h2 : ContinuousAt (ψ k1) w1 := (hφ k1).continuousAt.comp Complex.continuous_exp.continuousAt
      have h3 : (fun _ : ℂ => (1 : ℂ)) =O[𝓝[≠] w1] ψ k1 := by
        refine IsBigO.of_bound (2 / ‖ψ k1 w1‖) ?_
        have h0' : 0 < ‖ψ k1 w1‖ := norm_pos_iff.mpr h
        filter_upwards [(h2.tendsto.mono_left nhdsWithin_le_nhds).norm.eventually (lt_mem_nhds (half_lt_self h0'))] with u hu
        rw [norm_one, div_mul_eq_mul_div, le_div_iff₀ h0']; linarith
      have h4 := hσO'.trans ((isBigO_refl (fun u => Complex.exp (A * Complex.log (u - w1))) _).mul h3 |>.congr_left fun u => mul_one _)
      exact h4
  · filter_upwards [mem_nhdsWithin_of_mem_nhds hS] with u hu using hf u hu

/-- **the count**: with a label of `n` reflections the sum of the degrees and the codegrees is at most `n h` -/
theorem count_le [Nonempty σ] (hBG : BGSplit) (hM : 1 ≤ Fintype.card σ) {a : ℤ → W} (ha : ∀ j, a (j + (Fintype.card σ : ℕ)) = D.c * a j * D.c⁻¹)
    (h1a : pr a (Fintype.card σ) * D.c = 1) (hcod : ∀ j, D.cod (a j) = 1) : ∑ j, (D.d j + D.m j) ≤ Fintype.card σ * (D.h + 1) := by
  classical
  set M := Fintype.card σ with hMdef
  obtain ⟨f0, q, α, Ce, te, hα, hPf, hCe, hte, hse, hce, hsum, hloc⟩ := sec (D := D) hBG hM ha h1a (by simp [hcod, ← hMdef])
  obtain ⟨φJ, hφJ⟩ := D.exists_phiJ
  obtain ⟨φT, hφT⟩ := D.exists_phiT
  set v' := α • D.v with hv'
  have hreg := D.v_smul_reg hα
  have hNpos : 0 < Fintype.card W := Fintype.card_pos
  set N := Fintype.card W with hN
  have hh := D.h_ge
  have hdir : ∀ j, D.d j ≠ D.h → D.P v' j = 0 := fun j hj => by rw [hv', D.P_smul, D.P_v j hj, mul_zero]
  have hPs : ∀ (s : ℂ) z, (fun j => s ^ D.d j * D.P z j) = D.P (s • z) := fun s z => funext fun j => (D.P_smul s z j).symm
  obtain ⟨hJ0, hJd⟩ := onLine_deg φJ q (D.P v') (d := D.d) (h := D.h) (N := N * ∑ j, (D.d j - 1)) (by omega) (fun j => by have := D.d_ge j; omega) hdir
    (by rw [hφJ]; exact pow_ne_zero _ (D.det_J_ne_zero v' hreg)) (fun s z => by
      obtain ⟨x, rfl⟩ := D.P_surj z
      rw [hPs, hφJ, hφJ, D.det_J_smul, mul_pow, ← pow_mul, mul_comm (∑ j, (D.d j - 1))])
  obtain ⟨hT0, hTd⟩ := onLine_deg φT q (D.P v') (d := D.d) (h := D.h) (N := N * ∑ j, D.m j) (by omega) (fun j => by have := D.d_ge j; omega) hdir
    (by rw [hφT]; exact pow_ne_zero _ (D.det_Tm_ne v' hreg)) (fun s z => by
      obtain ⟨x, rfl⟩ := D.P_surj z
      rw [hPs, hφT, hφT, D.det_Tm_smul, mul_pow, ← pow_mul, mul_comm (∑ j, D.m j)])
  set ΦJ := onLine φJ q (D.P v') with hΦJ
  set ΦT := onLine φT q (D.P v') with hΦT
  let w : ℕ → ℂ := fun i => ⟨0, st M i⟩
  let A : ℕ → ℝ := fun i => ∑ k, te i k
  have hns : ∀ i < M, ∀ᶠ u in 𝓝[≠] (w i), Complex.exp u ^ M ≠ 1 := by
    intro i hi
    have h2 : (Polynomial.X ^ M - 1 : Polynomial ℂ) ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by omega) (1 : ℂ)
    obtain ⟨h3, h4⟩ := root_order h2 (w i)
    obtain ⟨K, hK⟩ := h4.bound
    filter_upwards [hK, self_mem_nhdsWithin] with u hu hu' h5
    have h6 : (Polynomial.X ^ M - 1 : Polynomial ℂ).eval (Complex.exp u) = 0 := by simp [h5]
    rw [h6, norm_zero, mul_zero] at hu
    have h7 : 0 < ‖u - w i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu')
    have h8 := Real.rpow_pos_of_pos h7 ((((Polynomial.X ^ M - 1 : Polynomial ℂ).rootMultiplicity (Complex.exp (w i)) : ℕ) : ℝ))
    rw [Real.norm_of_nonneg h8.le] at hu
    linarith
  -- the multiplicities of the roots
  have hevJ : ∀ i < M, (fun u => ΦJ.eval (Complex.exp u)) =ᶠ[𝓝[≠] (w i)] fun u => (D.J (f0 u)).det ^ N := fun i hi => by
    filter_upwards [hns i hi] with u hu
    rw [hΦJ, onLine_eval, ← hPf u hu, hφJ]
  have hevT : ∀ i < M, (fun u => ΦT.eval (Complex.exp u)) =ᶠ[𝓝[≠] (w i)] fun u => (D.Tm (f0 u)).det ^ N := fun i hi => by
    filter_upwards [hns i hi] with u hu
    rw [hΦT, onLine_eval, ← hPf u hu, hφT]
  have hL : ∀ i < M, ∃ (k1 : σ) (ξ : ℂ → σ → ℂ) (ξ0 : σ → ℂ), D.Loc (𝓝[≠] (w i)) (fun u => ‖u - w i‖) (A i) k1 (a i)⁻¹ (Ce i) ξ ξ0 ∧ f0 =ᶠ[𝓝[≠] (w i)] fun u => Ce i *ᵥ ξ u := by
    intro i hi
    obtain ⟨φ, hφ, hf⟩ := hloc i hi
    refine D.mk_loc (M := M) (S := hs' M i) ((strip_open _ _).mem_nhds ⟨?_, ?_⟩) (hCe i) (hte i) (hse i) (hce i) (by rw [cod_inv, hcod]) hφ hf
    · change _ < st M i; linarith [(piM hM).1]
    · change st M i < _; linarith [(piM hM).1]
  have hJr : ∀ i < M, (N : ℝ) * (1 - A i) ≤ ΦJ.rootMultiplicity (Complex.exp (w i)) := by
    intro i hi
    obtain ⟨k1, ξ, ξ0, L, hfξ⟩ := hL i hi
    refine (pow_order hNpos.ne' hJ0 rfl (hevJ i hi)).1 ?_
    exact (hfξ.mono fun u hu => by beta_reduce at hu ⊢; rw [hu]).trans_isBigO L.J_order
  -- the punctures are different
  have hinj : Set.InjOn (fun i => Complex.exp (w i)) (Finset.range M : Set ℕ) := by
    have h1 : ∀ i : ℕ, Complex.exp (w i) = Complex.exp (2 * Real.pi * Complex.I / M) ^ i := by
      intro i
      rw [← Complex.exp_nat_mul]; congr 1
      apply Complex.ext <;> simp [w, st]
      ring
    intro i hi j hj hij
    have h2 : Complex.exp (w i) = Complex.exp (w j) := hij
    rw [h1, h1] at h2
    exact (Complex.isPrimitiveRoot_exp M (by omega)).pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h2
  set T : Finset ℂ := (Finset.range M).image fun i => Complex.exp (w i) with hT
  have hsumT : ∀ g : ℂ → ℕ, ∑ x ∈ T, g x = ∑ i ∈ Finset.range M, g (Complex.exp (w i)) := fun g => Finset.sum_image hinj
  have hmult : ∀ (Φ : Polynomial ℂ) (T' : Finset ℂ), ∑ x ∈ T', Φ.rootMultiplicity x ≤ Φ.natDegree := by
    intro Φ T'
    have h1 : ∑ x ∈ T', Φ.rootMultiplicity x ≤ ∑ x ∈ T' ∪ Φ.roots.toFinset, Φ.roots.count x := by
      refine (Finset.sum_congr rfl fun x _ => (Polynomial.count_roots Φ).symm).le.trans (Finset.sum_le_sum_of_subset Finset.subset_union_left)
    rw [Multiset.sum_count_eq_card (fun x hx => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hx))] at h1
    exact h1.trans (Polynomial.card_roots' Φ)
  have hhR : (0 : ℝ) < D.h := D.hpos
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hAsum : ∑ i ∈ Finset.range M, A i = ∑ j, (D.h + 1 - D.d j : ℝ) / D.h := hsum.symm
  have hdegJ : (ΦJ.natDegree : ℝ) = ∑ i ∈ Finset.range M, (N : ℝ) * (1 - A i) := by
    have h1 : (D.h : ℝ) * ΦJ.natDegree = N * ∑ j, ((D.d j : ℝ) - 1) := by
      have h2 : ((D.h * ΦJ.natDegree : ℕ) : ℝ) = ((N * ∑ j, (D.d j - 1) : ℕ) : ℝ) := by rw [hJd]
      push_cast at h2
      rw [h2]; congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [Nat.cast_sub (by have := D.d_ge j; omega), Nat.cast_one]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hAsum, ← Finset.sum_div]
    refine mul_left_cancel₀ hhR.ne' (h1.trans ?_)
    have h3 : ∑ j, (D.h + 1 - D.d j : ℝ) = M * D.h - ∑ j, ((D.d j : ℝ) - 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; simp [← hMdef]; ring
    rw [h3]; simp; field_simp; ring
  have hle : ∑ i ∈ Finset.range M, (ΦJ.rootMultiplicity (Complex.exp (w i)) : ℝ) ≤ ∑ i ∈ Finset.range M, (N : ℝ) * (1 - A i) := by
    rw [← hdegJ]; have := hmult ΦJ T; rw [hsumT] at this; exact_mod_cast this
  have hJeq : ∀ i ∈ Finset.range M, (N : ℝ) * (1 - A i) = ΦJ.rootMultiplicity (Complex.exp (w i)) :=
    (Finset.sum_eq_sum_iff_of_le fun i hi => hJr i (Finset.mem_range.mp hi)).mp (le_antisymm (Finset.sum_le_sum fun i hi => hJr i (Finset.mem_range.mp hi)) hle)
  -- no other root of `det J`
  have hJT : ∀ x, ΦJ.eval x = 0 → x ∈ T := by
    intro x hx; by_contra hxT
    have h1 := hmult ΦJ (insert x T)
    rw [Finset.sum_insert hxT, hsumT] at h1
    have h2 : 0 < ΦJ.rootMultiplicity x := (Polynomial.rootMultiplicity_pos hJ0).mpr hx
    have h3 : (ΦJ.rootMultiplicity x : ℝ) + ∑ i ∈ Finset.range M, (ΦJ.rootMultiplicity (Complex.exp (w i)) : ℝ) ≤ ΦJ.natDegree := by exact_mod_cast h1
    rw [hdegJ, Finset.sum_congr rfl hJeq] at h3
    have h4 : (0 : ℝ) < ΦJ.rootMultiplicity x := by exact_mod_cast h2
    linarith
  -- the other determinant
  have hTr : ∀ i ∈ Finset.range M, (ΦT.rootMultiplicity (Complex.exp (w i)) : ℝ) ≤ N * A i := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    obtain ⟨k1, ξ, ξ0, L, hfξ⟩ := hL i hi'
    have h1 := (pow_order hNpos.ne' hJ0 rfl (hevJ i hi')).2.2 (hJeq i hi).symm
    have h2 : (fun u => (D.J (f0 u)).det) =ᶠ[𝓝[≠] (w i)] fun u => (D.J (Ce i *ᵥ ξ u)).det := hfξ.mono fun u hu => by beta_reduce at hu ⊢; rw [hu]
    have h3 := L.T_order (h1.trans h2.isBigO)
    have h4 : (fun u => (D.Tm (f0 u)).det) =ᶠ[𝓝[≠] (w i)] fun u => (D.Tm (Ce i *ᵥ ξ u)).det := hfξ.mono fun u hu => by beta_reduce at hu ⊢; rw [hu]
    exact (pow_order hNpos.ne' hT0 rfl (hevT i hi')).2.1 (h3.trans h4.symm.isBigO)
  have hTT : ∀ x, ΦT.eval x = 0 → x ∈ T := by
    intro x hx
    refine hJT x ?_
    obtain ⟨y, hy⟩ := D.P_surj (q + x • D.P v')
    rw [hΦT, onLine_eval, ← hy, hφT] at hx
    rw [hΦJ, onLine_eval, ← hy, hφJ]
    have h1 : (D.Tm y).det = 0 := by by_contra h; exact pow_ne_zero _ h hx
    have h2 : (D.J y).det = 0 := by
      by_contra h; exact D.det_Tm_ne y (D.stab_of_J h) h1
    rw [h2, zero_pow hNpos.ne']
  have hdegT : (ΦT.natDegree : ℝ) ≤ ∑ i ∈ Finset.range M, (N : ℝ) * A i := by
    have h1 : ΦT.natDegree = Multiset.card ΦT.roots := (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits ΦT)).symm
    have h2 : Multiset.card ΦT.roots = ∑ x ∈ T, ΦT.rootMultiplicity x := by
      rw [← Multiset.sum_count_eq_card (s := T) (fun x hx => hTT x (Polynomial.isRoot_of_mem_roots hx))]
      exact Finset.sum_congr rfl fun x _ => Polynomial.count_roots ΦT
    rw [h1, h2, hsumT]; push_cast
    exact Finset.sum_le_sum hTr
  have h1 : (D.h : ℝ) * ΦT.natDegree = N * ∑ j, (D.m j : ℝ) := by exact_mod_cast hTd
  rw [← Finset.mul_sum, hAsum, ← Finset.sum_div] at hdegT
  have h2 : N * ∑ j, (D.m j : ℝ) ≤ N * ∑ j, (D.h + 1 - D.d j : ℝ) := by
    rw [← h1]
    calc (D.h : ℝ) * ΦT.natDegree ≤ D.h * (N * ((∑ j, (D.h + 1 - D.d j : ℝ)) / D.h)) := mul_le_mul_of_nonneg_left hdegT hhR.le
      _ = _ := by field_simp
  have h3 := le_of_mul_le_mul_left h2 hNR
  have h4 : ∑ j, ((D.d j : ℝ) + D.m j) ≤ M * (D.h + 1) := by
    rw [Finset.sum_add_distrib]
    have h5 : ∑ j, (D.h + 1 - D.d j : ℝ) = M * (D.h + 1) - ∑ j, (D.d j : ℝ) := by
      rw [Finset.sum_sub_distrib]; simp [← hMdef]; ring
    linarith
  exact_mod_cast h4

/-- the pairing of the eigenvalues of `c` on the two frames at `v` -/
theorem pairing : ∃ s : Equiv.Perm σ, ∀ j, D.h ∣ D.d j + D.m (s j) - 1 := by
  classical
  set ζ := Complex.exp (2 * Real.pi * Complex.I / D.h) with hζ
  have hprim : IsPrimitiveRoot ζ D.h := Complex.isPrimitiveRoot_exp D.h (by have := D.h_ge; omega)
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  let e1 : σ → ℂ := fun j => Complex.exp (2 * Real.pi * Complex.I * D.tc j)
  let e2 : σ → ℂ := fun j => ζ ^ D.m j
  have hT2 : D.R D.c * D.Tm D.v = D.Tm D.v * diagonal e2 := by
    rw [← D.Tm_act]
    have h3 : D.act D.c D.v = ζ • D.v := D.cv
    ext i j
    rw [h3, D.Tm_smul, mul_diagonal, mul_comm]
  have hTu : IsUnit (D.Tm D.v).det := isUnit_iff_ne_zero.mpr (D.det_Tm_ne D.v D.v_reg)
  have hdet : ∀ (E : Matrix σ σ ℂ) (e : σ → ℂ), IsUnit E.det → D.R D.c * E = E * diagonal e → ∀ t : ℂ, (t • (1 : Matrix σ σ ℂ) - D.R D.c).det = ∏ j, (t - e j) := by
    intro E e hE h t
    have h1 : (t • (1 : Matrix σ σ ℂ) - D.R D.c) * E = E * diagonal (fun j => t - e j) := by
      rw [Matrix.sub_mul, h, smul_mul_assoc, Matrix.one_mul]
      ext i j; simp [mul_diagonal]; ring
    have h2 := congrArg Matrix.det h1
    rw [det_mul, det_mul, det_diagonal, mul_comm] at h2
    exact mul_left_cancel₀ hE.ne_zero h2
  have hpoly : (∏ j, (Polynomial.X - Polynomial.C (e1 j))) = ∏ j, (Polynomial.X - Polynomial.C (e2 j)) := by
    refine Polynomial.funext fun t => ?_
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [← hdet _ e1 D.hCJ D.hsJ, ← hdet _ e2 hTu hT2]
  have hms : Multiset.map e1 Finset.univ.val = Multiset.map e2 Finset.univ.val := by
    have h1 := congrArg Polynomial.roots hpoly
    have h2 : ∀ e : σ → ℂ, (∏ j, (Polynomial.X - Polynomial.C (e j))).roots = Multiset.map e Finset.univ.val := fun e => by
      have := Polynomial.roots_multiset_prod_X_sub_C (Multiset.map e Finset.univ.val)
      rw [Multiset.map_map] at this
      exact this
    rwa [h2, h2] at h1
  have hfib : ∀ z, Nonempty ({j // e1 j = z} ≃ {j // e2 j = z}) := by
    intro z
    refine ⟨Fintype.equivOfCardEq ?_⟩
    have h1 := congrArg (Multiset.count z) hms
    rw [Multiset.count_map, Multiset.count_map] at h1
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [Finset.card, Finset.filter_val, eq_comm] using h1
  let s : Equiv.Perm σ := Equiv.ofFiberEquiv fun z => (hfib z).some
  have hs : ∀ j, e2 (s j) = e1 j := fun j => Equiv.ofFiberEquiv_map _ j
  refine ⟨s, fun j => ?_⟩
  have h1 := D.zeta_tc j
  have h2 : ζ ^ (D.d j - 1) * ζ ^ D.m (s j) = 1 := by
    have h3 : ζ ^ D.m (s j) = Complex.exp (2 * Real.pi * Complex.I * D.tc j) := hs j
    rw [h3]; exact h1
  rw [← pow_add, hprim.pow_eq_one_iff_dvd] at h2
  have := D.d_ge j
  rwa [show D.d j + D.m (s j) - 1 = D.d j - 1 + D.m (s j) by omega]

/-- **the duality from a factorization in `n` reflections** -/
theorem duality [Nonempty σ] (hBG : BGSplit) {a : ℤ → W} (ha : ∀ j, a (j + (Fintype.card σ : ℕ)) = D.c * a j * D.c⁻¹)
    (h1a : pr a (Fintype.card σ) * D.c = 1) (hcod : ∀ j, D.cod (a j) = 1) : ∃ s : Equiv.Perm σ, ∀ j, D.d j + D.m (s j) = D.h + 1 := by
  obtain ⟨s, hs⟩ := D.pairing
  have h1 := D.count_le hBG Fintype.card_pos ha h1a hcod
  have h2 : ∀ j ∈ Finset.univ, D.h + 1 ≤ D.d j + D.m (s j) := by
    intro j _
    have h3 := D.d_ge j
    have := Nat.le_of_dvd (by omega) (hs j)
    omega
  have h3 : ∑ j, (D.d j + D.m (s j)) = ∑ j, (D.d j + D.m j) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp s D.m]
  have h4 : ∑ _j : σ, (D.h + 1) = Fintype.card σ * (D.h + 1) := by simp
  have h5 := (Finset.sum_eq_sum_iff_of_le h2).mp (le_antisymm (Finset.sum_le_sum h2) (by rw [h3, h4]; exact h1))
  exact ⟨s, fun j => (h5 j (Finset.mem_univ _)).symm⟩

end QDat

end NCL.CRG

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

open scoped ComplexOrder

open NCL.CRG NCL.CRG.Rp

open NCL.Dat (grad euler_eval)

namespace ComplexParking

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

/-- the degrees of basic invariants of an irreducible group that is not trivial are at least two -/
theorem degree_ge_two (hW : IsFinIrr W) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ}
    (hf : BasicInv W f d) (hθ : BasicFields W f θ ds) {v : Fin n → ℂ}
    (hv : ∀ w : W, mat w *ᵥ v = v → w = 1) : ∀ i, 2 ≤ d i := by
  classical
  haveI := hW.finite
  haveI := Fintype.ofFinite W
  let D0 : PDat (Fin n) W := { ρ := (Units.coeHom (Matrix (Fin n) (Fin n) ℂ)).comp W.subtype, c := 1, p := f, q := θ, gen := fun p hp => hf.gen p hp, qgen := fun F hF => hθ.gen F hF }
  have hJ : (D0.J v).det ≠ 0 := D0.det_J_ne_zero v hv
  obtain ⟨w1, hw1⟩ := hW.nontriv
  -- degrees are at least two
  have hrow : ∀ i, ∃ s, eval v (pderiv s (f i)) ≠ 0 := by
    intro i; by_contra hcon; push Not at hcon
    exact hJ (det_eq_zero_of_row_eq_zero i hcon)
  have hd2 : ∀ i, 2 ≤ d i := by
    intro i
    obtain ⟨s, hs⟩ := hrow i
    by_contra hlt
    rcases (by omega : d i = 0 ∨ d i = 1) with h0 | h1
    · have h2 := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp ((hf.hom i).totalDegree_le.trans h0.le))
      apply hs; rw [h2, pderiv_C, map_zero]
    · let ℓ : Fin n → ℂ := grad (f i) v
      have hconst : ∀ x t, eval x (pderiv t (f i)) = ℓ t := by
        intro x t
        have h2 : (pderiv t (f i)).IsHomogeneous 0 := by have := (hf.hom i).pderiv (i := t); rwa [h1] at this
        have h3 := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp h2.totalDegree_le)
        change _ = eval v (pderiv t (f i))
        rw [h3, eval_C, eval_C]
      have hfx : ∀ x, eval x (f i) = x ⬝ᵥ ℓ := by
        intro x
        have h2 := euler_eval (hf.hom i) x
        rw [h1, Nat.cast_one, one_mul] at h2
        rw [← h2]; congr 1; funext t; exact hconst x t
      let U : Submodule ℂ (Fin n → ℂ) := LinearMap.ker (dotProductBilin ℂ ℂ ℓ)
      have hU : ∀ x, x ∈ U ↔ eval x (f i) = 0 := fun x => by rw [hfx, dotProduct_comm]; exact LinearMap.mem_ker
      rcases hW.irr U (fun w x hx => (hU _).mpr (by rw [hf.inv]; exact (hU x).mp hx)) with h2 | h2
      · refine hw1 (mat_ext fun x => sub_eq_zero.mp ?_)
        have h3 : mat w1 *ᵥ x - x ∈ U := by
          rw [hU, hfx, sub_dotProduct, ← hfx, ← hfx, hf.inv, sub_self]
        rwa [h2, Submodule.mem_bot] at h3
      · have h3 : (Pi.single s 1 : Fin n → ℂ) ∈ U := by rw [h2]; trivial
        rw [hU, hfx, single_dotProduct, one_mul] at h3
        exact hs h3
  exact hd2

theorem cod_rank' [Fintype W] {D : Rp (Fin n) W} (hR : ∀ w, D.R w = mat w) (w : W) : D.cod w = (1 - mat w).rank := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (1 - mat w).mulVecLin
  have h2 : LinearMap.ker (1 - mat w).mulVecLin = D.fixS w := by
    ext x; rw [Rp.mem_fixS, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero, Rp.act_apply, hR]; exact eq_comm
  rw [h2, finrank_fintype_fun_eq_card] at h1
  rw [Matrix.rank, Rp.cod]; omega

/-- **Theorem A, (C) ⇒ (D)**: let `W` be finite irreducible with basic invariants of degrees `d i ≤ h` and basic fields of codegrees `ds i`.  If `c` has an
eigenvector with trivial stabilizer for the eigenvalue `exp(2 pi i/h)` and is a product of `n` reflections, then `d i + ds (s i) = h` for a permutation `s`. -/
theorem duality_of_length (hW : IsFinIrr W) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ}
    (hf : BasicInv W f d) (hθ : BasicFields W f θ ds) {h : ℕ} (hd : ∀ i, d i ≤ h) {c : W}
    (hc : IsRegFor W c (Complex.exp (2 * Real.pi * Complex.I / h))) (ht : ∃ t : Fin n → W, (∀ i, IsRefl (t i)) ∧ (List.ofFn t).prod = c) :
    ∃ s : Equiv.Perm (Fin n), ∀ i, d i + ds (s i) = h := by
  classical
  haveI := hW.finite
  haveI := Fintype.ofFinite W
  obtain ⟨v, hv, hcv⟩ := hc
  obtain ⟨t, ht1, ht2⟩ := ht
  have hd2 := degree_ge_two hW hf hθ hv
  obtain ⟨w1, hw1⟩ := hW.nontriv
  have hv0 : v ≠ 0 := fun h0 => hw1 (hv w1 (by rw [h0, mulVec_zero]))
  haveI hne : Nonempty (Fin n) := by
    by_contra h; rw [not_nonempty_iff] at h
    exact hv0 (Subsingleton.elim _ _)
  have hn : 1 ≤ n := by obtain ⟨i⟩ := hne; exact Nat.one_le_iff_ne_zero.mpr fun h => by subst h; exact i.elim0
  let D : QDat (Fin n) W :=
    { ρ := (Units.coeHom (Matrix (Fin n) (Fin n) ℂ)).comp W.subtype, c := c, p := f, q := θ, gen := fun p hp => hf.gen p hp, qgen := fun F hF => hθ.gen F hF,
      d := d, m := fun j => ds j + 1, h := h, hom := hf.hom, inv := fun w x j => hf.inv j w x, qhom := hθ.hom, qinv := fun w x j => hθ.equiv j w x,
      d_ge := hd2, d_le := hd, h_ge := (hd2 hne.some).trans (hd _), v := v, cv := hcv, v_reg := hv }
  have hR : ∀ w, D.R w = mat w := fun _ => rfl
  have hD : D.cod = fun w => (1 - mat w).rank := funext fun w => cod_rank' hR w
  let y : Fin (Fintype.card (Fin n)) → W := fun i => t (Fin.rev (Fin.cast (Fintype.card_fin n) i))
  have hM : 1 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hn
  have hrp : rp y = c := by
    rw [← ht2, rp]
    have : ∀ (m : ℕ) (h : m = n), (List.ofFn fun i : Fin m => t (Fin.rev (Fin.cast h i))).reverse = List.ofFn t := by
      intro m h; subst h
      rw [rev_ofFn]; congr 1; funext i; simp
    rw [this _ (Fintype.card_fin n)]
  obtain ⟨s, hs⟩ := D.duality NCL.bgSplit (a := D.lab hM y) (D.lab_per hM y) (by rw [pr_lab, hrp]; exact inv_mul_cancel c) (fun j => by
    rw [lab, cod_inv, xt, cod_conj, hD]; exact ht1 _)
  exact ⟨s, fun i => by have h1 : d i + (ds (s i) + 1) = h + 1 := hs i; omega⟩

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

open scoped ComplexOrder

namespace ComplexParking

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

/-- **condition (C)**: `ρ` is a primitive root of unity of order `h`; there are basic invariants and basic equivariant fields, the degrees of the invariants are at most `h`;
`c` has an eigenvector with trivial stabilizer for the eigenvalue `ρ`; `c` is a product of `n` reflections -/
structure CoxC (W : Subgroup (GL (Fin n) ℂ)) (h : ℕ) (ρ : ℂ) (c : W) : Prop where
  prim : IsPrimitiveRoot ρ h
  basic : ∃ f d θ ds, BasicInv W f d ∧ BasicFields W f θ ds ∧ ∀ i, d i ≤ h
  reg : IsRegFor W c ρ
  len : ∃ t : Fin n → W, (∀ i, IsRefl (t i)) ∧ (List.ofFn t).prod = c

section

variable (τ : ℂ ≃+* ℂ)

theorem t_basic {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ}
    (hf : BasicInv W f d) (hθ : BasicFields W f θ ds) :
    BasicInv (tW τ W) (fun i => tp τ (f i)) d ∧ BasicFields (tW τ W) (fun i => tp τ (f i)) (fun j s => tp τ (θ j s)) ds := by
  refine ⟨⟨fun i => (hf.hom i).map _, fun i w x => ?_, fun p hp => ?_⟩, ⟨fun j s => (hθ.hom j s).map _, fun j => t_equiv τ (hθ.equiv j), fun F hF => ?_⟩⟩
  · rw [tp_eval', tp_eval', ti_act', symm_tv, hf.inv]
  · obtain ⟨q, hq⟩ := hf.gen (tp τ.symm p) (fun w x => by
      rw [tp_eval', tp_eval']; congr 1
      change eval (tv τ (mat w *ᵥ x)) p = eval (tv τ x) p
      rw [← ti_act]; exact hp _ _)
    exact ⟨tp τ q, by rw [← tp_aeval, ← hq, tp_symm]⟩
  · obtain ⟨a, ha⟩ := hθ.gen (fun s => tp τ.symm (F s)) (t_equiv_symm τ hF)
    refine ⟨fun j => tp τ (a j), fun s => ?_⟩
    have h1 := congrArg (tp τ) (ha s)
    rw [tp_symm] at h1
    rw [h1, tp, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    exact congrArg (· * _) (tp_aeval τ f (a j))

theorem t_prod {k : ℕ} (t : Fin k → W) : (List.ofFn fun i => ti τ W (t i)).prod = ti τ W (List.ofFn t).prod := by
  rw [map_list_prod, List.map_ofFn]; rfl

end

/-- a field automorphism that carries `ρ` to `exp(2 pi i/h)` -/
theorem exists_tau {h : ℕ} (hh : 0 < h) {ρ : ℂ} (hρ : IsPrimitiveRoot ρ h) : ∃ τ : ℂ ≃+* ℂ, τ ρ = Complex.exp (2 * Real.pi * Complex.I / h) :=
  NCAut.exists_aut hh hρ (Complex.isPrimitiveRoot_exp h hh.ne')

namespace CoxC

variable {h : ℕ} {ρ : ℂ} {c : W}

/-- **Theorem A, (C) ⇒ (D)** -/
theorem dual (H : CoxC W h ρ c) (hW : IsFinIrr W) (hh : 0 < h) : IsDuality W h := by
  obtain ⟨τ, hτ⟩ := exists_tau hh H.prim
  obtain ⟨f, d, θ, ds, hf, hθ, hd⟩ := H.basic
  obtain ⟨hf', hθ'⟩ := t_basic τ hf hθ
  obtain ⟨t, ht1, ht2⟩ := H.len
  have h1 := t_reg τ H.reg
  rw [hτ] at h1
  obtain ⟨s, hs⟩ := duality_of_length (t_fin τ hW) hf' hθ' hd h1 ⟨fun i => ti τ W (t i), fun i => (ti_refl' τ _).mpr (ht1 i), by rw [t_prod, ht2]⟩
  refine ⟨f, d, fun j => θ (s j), fun j => ds (s j), hf, ⟨fun j => hθ.hom (s j), fun j => hθ.equiv (s j), fun F hF => ?_⟩, hs⟩
  obtain ⟨a, ha⟩ := hθ.gen F hF
  exact ⟨fun j => a (s j), fun i => by rw [ha]; exact (Equiv.sum_comp s fun j => aeval f (a j) * θ j i).symm⟩

/-- **Corollary 12, the count**: `n! h^n / |W|` factorizations of `c` in `n` reflections -/
theorem count (H : CoxC W h ρ c) (hW : IsFinIrr W) (hh : 0 < h) :
    Set.ncard {t : Fin n → W | (∀ i, IsRefl (t i)) ∧ (List.ofFn t).prod = c} * Nat.card W = n.factorial * h ^ n := by
  obtain ⟨τ, hτ⟩ := exists_tau hh H.prim
  have h1 := t_reg τ H.reg
  rw [hτ] at h1
  have h2 := factorization_count (t_fin τ hW) (t_dual τ (H.dual hW hh)) h1
  rw [← h2, Nat.card_congr (ti τ W).toEquiv]
  congr 1
  refine Set.ncard_congr (fun t _ => fun i => ti τ W (t i)) ?_ ?_ ?_
  · rintro t ⟨h3, h4⟩
    exact ⟨fun i => (ti_refl' τ _).mpr (h3 i), by rw [t_prod, h4]⟩
  · intro t t' _ _ h3
    funext i; exact (ti τ W).injective (congrFun h3 i)
  · rintro t ⟨h3, h4⟩
    refine ⟨fun i => (ti τ W).symm (t i), ⟨fun i => (ti_refl' τ _).mp (by rw [MulEquiv.apply_symm_apply]; exact h3 i), (ti τ W).injective ?_⟩, funext fun i => MulEquiv.apply_symm_apply _ _⟩
    rw [← t_prod, ← h4]; congr 2; funext i; exact MulEquiv.apply_symm_apply _ _

theorem t_braid (τ : ℂ ≃+* ℂ) {l l' : List (tW τ W)} (h : BraidEq l l') : BraidEq (l.map (ti τ W).symm) (l'.map (ti τ W).symm) := by
  induction h with
  | rel x y h1 =>
    obtain ⟨l1, a, b, l2, rfl, rfl⟩ := h1
    exact Relation.EqvGen.rel _ _ ⟨l1.map (ti τ W).symm, (ti τ W).symm a, (ti τ W).symm b, l2.map (ti τ W).symm, by simp, by simp⟩
  | refl x => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- **Corollary 12, transitivity**: two factorizations of `c` in `n` reflections are related by braid moves -/
theorem orbit (H : CoxC W h ρ c) (hW : IsFinIrr W) (hh : 0 < h) {t t' : Fin n → W} (ht : ∀ i, IsRefl (t i)) (htc : (List.ofFn t).prod = c)
    (ht' : ∀ i, IsRefl (t' i)) (htc' : (List.ofFn t').prod = c) : BraidEq (List.ofFn t) (List.ofFn t') := by
  obtain ⟨τ, hτ⟩ := exists_tau hh H.prim
  have h1 := t_reg τ H.reg
  rw [hτ] at h1
  have h2 := t_braid τ (single_orbit (t_fin τ hW) (t_dual τ (H.dual hW hh)) h1 (t := fun i => ti τ W (t i)) (t' := fun i => ti τ W (t' i))
    (fun i => (ti_refl' τ _).mpr (ht i)) (by rw [t_prod, htc]) (fun i => (ti_refl' τ _).mpr (ht' i)) (by rw [t_prod, htc']))
  have h3 : ∀ t : Fin n → W, (List.ofFn fun i => ti τ W (t i)).map (ti τ W).symm = List.ofFn t := fun t => by
    rw [List.map_ofFn]; congr 1; funext i; exact MulEquiv.symm_apply_apply _ _
  rwa [h3, h3] at h2

/-- `c` is not a product of fewer than `n` reflections -/
theorem rlen_c (H : CoxC W h ρ c) (hW : IsFinIrr W) (hh : 0 < h) : rlen c = n := by
  obtain ⟨τ, hτ⟩ := exists_tau hh H.prim
  have h1 := t_reg τ H.reg
  rw [hτ] at h1
  have h2 := (coxeter_length (t_fin τ hW) (t_dual τ (H.dual hW hh)) h1).2
  obtain ⟨t, ht1, ht2⟩ := H.len
  refine le_antisymm ?_ ?_
  · have := rlen_le (w := c) (l := List.ofFn t) (fun x hx => by obtain ⟨i, rfl⟩ := (List.mem_ofFn' t x).mp hx; exact ht1 i) ht2
    simpa using this
  · rw [← ti_rlen τ]
    refine le_iInf fun l => ?_
    exact_mod_cast h2 l.1 l.2.1 l.2.2

/-- in a factorization of `c` the reflection lengths add up to `n` iff the ranks do -/
theorem add_iff (H : CoxC W h ρ c) (hW : IsFinIrr W) (hh : 0 < h) {k : ℕ} {v : Fin k → W} (hv : (List.ofFn v).prod = c) :
    ∑ i, rlen (v i) = n ↔ ∑ i, (1 - mat (v i)).rank = n := by
  obtain ⟨τ, hτ⟩ := exists_tau hh H.prim
  have h1 := t_reg τ H.reg
  rw [hτ] at h1
  have h2 := rlen_add (t_fin τ hW) (t_dual τ (H.dual hW hh)) h1 (v := fun i => ti τ W (v i)) (by rw [t_prod, hv])
  simpa only [ti_rlen, ti_refl] using h2

/-- **Theorem B**: `ω` any primitive root of unity of order `k h`, `k = m + 1`; `c` satisfies (C) for `ω^(-k)`.
(1) a good map of degree `k h + 1` exists; (2) for each good map the fixed points are `Park` with the actions of `W` and of the generator; (3) the number of fixed points of each set of pairs. -/
theorem park {m : ℕ} {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * h)) (H : CoxC W h (ω ^ (m + 1))⁻¹ c) (hW : IsFinIrr W) (hh : 0 < h) :
    (∃ θ, IsGoodMap W ((m + 1) * h + 1) θ) ∧
    (∀ θ, IsGoodMap W ((m + 1) * h + 1) θ → ∃ Φ : (Fin n → ℂ) → Set W × (Fin (m + 2) → W), Set.BijOn Φ (VT θ) (LPark c (m + 1)) ∧
      (∀ w : W, ∀ x ∈ VT θ, mat w *ᵥ x ∈ VT θ ∧ Φ (mat w *ᵥ x) = Ract w (Φ x)) ∧
      (∀ x ∈ VT θ, ω • x ∈ VT θ ∧ Φ (ω • x) = Rgen c (Φ x))) ∧
    ∀ S : Set (W × ℕ), Set.ncard {a | a ∈ LPark c (m + 1) ∧ ∀ g ∈ S, Ract g.1 ((Rgen c)^[g.2] a) = a} =
      ((m + 1) * h + 1) ^ finrank ℂ (Efix ((fun g : W × ℕ => (g.1, (g.2 : ℤ))) '' S) ω) :=
  ⟨good_exists hW hh (H.dual hW hh) m hω H.reg, fun _ hθ => parking_prim hW hh (H.dual hW hh) m hω H.reg hθ, parking_fixed_prim hW hh (H.dual hW hh) m hω H.reg⟩

end CoxC

/-- **Theorem A**: for a regular element `c` of the eigenvalue `ρ` (a primitive root of unity of order `h`), and basic invariants of degrees at most `h` and basic fields,
the duality `d_i + d*_i = h` holds iff `c` is a product of `n` reflections -/
theorem theoremA (hW : IsFinIrr W) {h : ℕ} (hh : 0 < h) {ρ : ℂ} (hρ : IsPrimitiveRoot ρ h) (hb : ∃ f d θ ds, BasicInv W f d ∧ BasicFields W f θ ds ∧ ∀ i, d i ≤ h)
    {c : W} (hc : IsRegFor W c ρ) : IsDuality W h ↔ ∃ t : Fin n → W, (∀ i, IsRefl (t i)) ∧ (List.ofFn t).prod = c := by
  refine ⟨fun hD => ?_, fun ht => CoxC.dual ⟨hρ, hb, hc, ht⟩ hW hh⟩
  obtain ⟨τ, hτ⟩ := exists_tau hh hρ
  have h1 := t_reg τ hc
  rw [hτ] at h1
  obtain ⟨t, h2, h3⟩ := (coxeter_length (t_fin τ hW) (t_dual τ hD) h1).1
  refine ⟨fun i => (ti τ W).symm (t i), fun i => (ti_refl' τ _).mp (by rw [MulEquiv.apply_symm_apply]; exact h2 i), (ti τ W).injective ?_⟩
  rw [← t_prod, ← h3]; congr 2; funext i; exact MulEquiv.apply_symm_apply _ _

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open Module Matrix

namespace NCL.CRG

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace Rp

variable {W : Type} [Group W] [Fintype W] (D : Rp σ W)

theorem cod_add_fin (w : W) : D.cod w + finrank ℂ (D.fixS w) = Fintype.card σ := by
  have := D.fix_le w; rw [cod]; omega

theorem range_cod (w : W) : finrank ℂ (LinearMap.range (D.act w - LinearMap.id : (σ → ℂ) →ₗ[ℂ] (σ → ℂ))) = D.cod w := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (D.act w - LinearMap.id : (σ → ℂ) →ₗ[ℂ] (σ → ℂ))
  rw [finrank_fintype_fun_eq_card] at h1
  have h2 := D.cod_add_fin w
  rw [fixS] at h2; omega

/-- when the codimensions add up, the fixed space of the product is contained in the fixed spaces of the factors -/
theorem fix_of_add {p q : W} (h : D.cod p + D.cod (p⁻¹ * q) = D.cod q) : D.fixS q ≤ D.fixS p := by
  have h1 : D.fixS p ⊓ D.fixS (p⁻¹ * q) ≤ D.fixS q := by
    rintro x ⟨hx, hy⟩
    have hx := D.mem_fixS.mp hx; have hy := D.mem_fixS.mp hy
    rw [act_mul] at hy
    refine D.mem_fixS.mpr ?_
    have h2 := congrArg (D.act p) hy
    rwa [act_act_inv, hx] at h2
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (D.fixS p) (D.fixS (p⁻¹ * q))
  have h3 : finrank ℂ ↥(D.fixS p ⊔ D.fixS (p⁻¹ * q)) ≤ Fintype.card σ := by
    have := Submodule.finrank_le (D.fixS p ⊔ D.fixS (p⁻¹ * q)); rwa [finrank_fintype_fun_eq_card] at this
  have a1 := D.cod_add_fin p; have a2 := D.cod_add_fin (p⁻¹ * q); have a3 := D.cod_add_fin q
  have h4 : D.fixS p ⊓ D.fixS (p⁻¹ * q) = D.fixS q := Submodule.eq_of_le_of_finrank_le h1 (by omega)
  rw [← h4]; exact inf_le_left

/-- smaller fixed space, larger image -/
theorem im_le {p q : W} (h : D.fixS q ≤ D.fixS p) : LinearMap.range (D.act p - LinearMap.id : (σ → ℂ) →ₗ[ℂ] (σ → ℂ)) ≤ LinearMap.range (D.act q - LinearMap.id : (σ → ℂ) →ₗ[ℂ] (σ → ℂ)) := by
  classical
  let K := Finset.univ.filter fun g : W => ∀ x ∈ D.fixS q, D.act g x = x
  have hmem : ∀ {g}, g ∈ K ↔ ∀ x ∈ D.fixS q, D.act g x = x := by simp [K]
  have hq : q ∈ K := hmem.mpr fun x hx => D.mem_fixS.mp hx
  have hp : p ∈ K := hmem.mpr fun x hx => D.mem_fixS.mp (h hx)
  have hmul : ∀ {g g'}, g ∈ K → g' ∈ K → g * g' ∈ K := fun hg hg' => hmem.mpr fun x hx => by rw [act_mul, hmem.mp hg' x hx, hmem.mp hg x hx]
  have hinv : ∀ {g}, g ∈ K → g⁻¹ ∈ K := fun {g} hg => hmem.mpr fun x hx => by
    conv_lhs => rw [← hmem.mp hg x hx]
    exact D.act_inv_act _ _
  let E : (σ → ℂ) →ₗ[ℂ] (σ → ℂ) := ∑ g ∈ K, D.act g
  have hE : ∀ x, E x = ∑ g ∈ K, D.act g x := fun x => by simp [E]
  have hEr : ∀ g ∈ K, ∀ x, E (D.act g x) = E x := by
    intro g hg x
    rw [hE, hE]
    refine Finset.sum_bij (fun w _ => w * g) (fun w hw => hmul hw hg) (fun _ _ _ _ h => mul_right_cancel h) (fun w hw => ⟨w * g⁻¹, hmul hw (hinv hg), by group⟩) fun w _ => by rw [act_mul]
  have hEl : ∀ g ∈ K, ∀ x, D.act g (E x) = E x := by
    intro g hg x
    rw [hE, map_sum]
    refine Finset.sum_bij (fun w _ => g * w) (fun w hw => hmul hg hw) (fun _ _ _ _ h => mul_left_cancel h) (fun w hw => ⟨g⁻¹ * w, hmul (hinv hg) hw, by group⟩) fun w _ => by rw [act_mul]
  have hKc : (K.card : ℂ) ≠ 0 := by
    have : 0 < K.card := Finset.card_pos.mpr ⟨q, hq⟩
    exact_mod_cast this.ne'
  have hr : LinearMap.range E = D.fixS q := by
    refine le_antisymm ?_ fun x hx => ⟨(K.card : ℂ)⁻¹ • x, ?_⟩
    · rintro _ ⟨x, rfl⟩; exact D.mem_fixS.mpr (hEl q hq x)
    · rw [map_smul, hE, Finset.sum_congr rfl fun g hg => hmem.mp hg x hx, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hKc, one_smul]
  have hk : ∀ g ∈ K, LinearMap.range (D.act g - LinearMap.id : (σ → ℂ) →ₗ[ℂ] (σ → ℂ)) ≤ LinearMap.ker E := by
    rintro g hg _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, hEr g hg, LinearMap.id_apply, sub_self]
  have hd := LinearMap.finrank_range_add_finrank_ker E
  rw [hr, finrank_fintype_fun_eq_card] at hd
  have h1 : LinearMap.range (D.act q - LinearMap.id : (σ → ℂ) →ₗ[ℂ] (σ → ℂ)) = LinearMap.ker E := by
    refine Submodule.eq_of_le_of_finrank_le (hk q hq) ?_
    rw [range_cod]; have := D.cod_add_fin q; omega
  rw [h1]; exact hk p hp

theorem inj_of_cod {c : W} (hc : D.cod c = Fintype.card σ) : Function.Injective (D.act c - LinearMap.id : (σ → ℂ) →ₗ[ℂ] (σ → ℂ)) := by
  have h1 := D.cod_add_fin c
  have h2 : D.fixS c = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  exact LinearMap.ker_eq_bot.mp h2

/-- `im (1 - q⁻¹ c)`-form: `q (x) - c (x)` runs through `(1 - c) Fix(q)` -/
theorem range_qc {q c : W} (hc : D.cod c = Fintype.card σ) (hq : D.cod q + D.cod (q⁻¹ * c) = Fintype.card σ) :
    LinearMap.range (D.act q - D.act c) = (D.fixS q).map (D.act c - LinearMap.id : (σ → ℂ) →ₗ[ℂ] (σ → ℂ)) := by
  have hinj := D.inj_of_cod hc
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨-u, ?_⟩
    have h1 := D.mem_fixS.mp hu
    simp only [LinearMap.sub_apply, map_neg, h1, LinearMap.id_apply]; abel
  · have h2 := (Submodule.equivMapOfInjective _ hinj (D.fixS q)).finrank_eq
    rw [← h2]
    have h3 : LinearMap.range (D.act q - D.act c) = (LinearMap.range (D.act (q⁻¹ * c) - LinearMap.id : (σ → ℂ) →ₗ[ℂ] (σ → ℂ))).map (D.act q) := by
      ext y; constructor
      · rintro ⟨x, rfl⟩
        refine ⟨_, ⟨-x, rfl⟩, ?_⟩
        simp only [LinearMap.sub_apply, LinearMap.id_apply, map_neg, map_sub, act_mul, act_act_inv]; abel
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        refine ⟨-x, ?_⟩
        simp only [LinearMap.sub_apply, LinearMap.id_apply, map_neg, map_sub, act_mul, act_act_inv]; abel
    have h4 := (Submodule.equivMapOfInjective _ (D.act_injective q) (LinearMap.range (D.act (q⁻¹ * c) - LinearMap.id : (σ → ℂ) →ₗ[ℂ] (σ → ℂ)))).finrank_eq
    rw [h3, ← h4, range_cod]
    have := D.cod_add_fin q; omega

/-- **the order of the interval is the order of the fixed spaces** -/
theorem cod_between {p q c : W} (hc : D.cod c = Fintype.card σ) (hp : D.cod p + D.cod (p⁻¹ * c) = Fintype.card σ) (hq : D.cod q + D.cod (q⁻¹ * c) = Fintype.card σ)
    (h : D.fixS q ≤ D.fixS p) : D.cod p + D.cod (p⁻¹ * q) = D.cod q := by
  have him := D.im_le h
  have hS : LinearMap.range (D.act q - D.act c) ≤ LinearMap.range (D.act p - D.act c) := by
    rw [D.range_qc hc hq, D.range_qc hc hp]; exact Submodule.map_mono h
  have hpq : finrank ℂ (LinearMap.range (D.act p - D.act q)) = D.cod (p⁻¹ * q) := by
    have h3 : LinearMap.range (D.act p - D.act q) = (LinearMap.range (D.act (p⁻¹ * q) - LinearMap.id : (σ → ℂ) →ₗ[ℂ] (σ → ℂ))).map (D.act p) := by
      ext y; constructor
      · rintro ⟨x, rfl⟩
        refine ⟨_, ⟨-x, rfl⟩, ?_⟩
        simp only [LinearMap.sub_apply, LinearMap.id_apply, map_neg, map_sub, act_mul, act_act_inv]; abel
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        refine ⟨-x, ?_⟩
        simp only [LinearMap.sub_apply, LinearMap.id_apply, map_neg, map_sub, act_mul, act_act_inv]; abel
    have h4 := (Submodule.equivMapOfInjective _ (D.act_injective p) (LinearMap.range (D.act (p⁻¹ * q) - LinearMap.id : (σ → ℂ) →ₗ[ℂ] (σ → ℂ)))).finrank_eq
    rw [h3, ← h4, range_cod]
  have hpc : finrank ℂ (LinearMap.range (D.act p - D.act c)) = Fintype.card σ - D.cod p := by
    have hinj := D.inj_of_cod hc
    rw [D.range_qc hc hp, ← (Submodule.equivMapOfInjective _ hinj (D.fixS p)).finrank_eq]
    have := D.cod_add_fin p; omega
  have hI : LinearMap.range (D.act p - D.act q) ≤ LinearMap.range (D.act q - LinearMap.id : (σ → ℂ) →ₗ[ℂ] (σ → ℂ)) ⊓ LinearMap.range (D.act p - D.act c) := by
    rintro _ ⟨u, rfl⟩
    refine ⟨?_, ?_⟩
    · have : (D.act p - D.act q) u = (D.act p - LinearMap.id : (σ → ℂ) →ₗ[ℂ] (σ → ℂ)) u - (D.act q - LinearMap.id : (σ → ℂ) →ₗ[ℂ] (σ → ℂ)) u := by simp
      rw [this]; exact Submodule.sub_mem _ (him ⟨u, rfl⟩) ⟨u, rfl⟩
    · have : (D.act p - D.act q) u = (D.act p - D.act c) u - (D.act q - D.act c) u := by simp
      rw [this]; exact Submodule.sub_mem _ ⟨u, rfl⟩ (hS ⟨u, rfl⟩)
  have htop : LinearMap.range (D.act q - LinearMap.id : (σ → ℂ) →ₗ[ℂ] (σ → ℂ)) ⊔ LinearMap.range (D.act p - D.act c) = ⊤ := by
    have h1 : LinearMap.range (D.act c - LinearMap.id : (σ → ℂ) →ₗ[ℂ] (σ → ℂ)) = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [range_cod, hc, finrank_fintype_fun_eq_card])
    rw [eq_top_iff, ← h1]
    rintro _ ⟨u, rfl⟩
    have : (D.act c - LinearMap.id : (σ → ℂ) →ₗ[ℂ] (σ → ℂ)) u = (D.act p - LinearMap.id : (σ → ℂ) →ₗ[ℂ] (σ → ℂ)) u - (D.act p - D.act c) u := by simp
    rw [this]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (him ⟨u, rfl⟩)) (Submodule.mem_sup_right ⟨u, rfl⟩)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (D.act q - LinearMap.id : (σ → ℂ) →ₗ[ℂ] (σ → ℂ))) (LinearMap.range (D.act p - D.act c))
  rw [htop, finrank_top, finrank_fintype_fun_eq_card, range_cod, hpc] at hdim
  have hle := Submodule.finrank_mono hI
  rw [hpq] at hle
  have h5 := D.cod_mul p (p⁻¹ * q)
  rw [mul_inv_cancel_left] at h5
  have h6 : D.cod p ≤ Fintype.card σ := Nat.sub_le _ _
  omega

theorem eq_one_of_cod (hf : ∀ w : W, (∀ x, D.act w x = x) → w = 1) {w : W} (h : D.cod w = 0) : w = 1 := by
  refine hf w fun x => D.mem_fixS.mp ?_
  have h1 := D.cod_add_fin w
  have : D.fixS w = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [finrank_fintype_fun_eq_card]; omega)
  rw [this]; trivial

/-- **the fixed space determines the element of the interval** -/
theorem fix_inj (hf : ∀ w : W, (∀ x, D.act w x = x) → w = 1) {p q c : W} (hc : D.cod c = Fintype.card σ) (hp : D.cod p + D.cod (p⁻¹ * c) = Fintype.card σ)
    (hq : D.cod q + D.cod (q⁻¹ * c) = Fintype.card σ) (h : D.fixS q = D.fixS p) : p = q := by
  have h1 := D.cod_between hc hp hq h.le
  have h2 : D.cod p = D.cod q := by rw [cod, cod, h]
  exact inv_mul_eq_one.mp (D.eq_one_of_cod hf (by omega))

/-- partial products of an additive factorization -/
theorem partial_add {c : W} (hc : D.cod c = Fintype.card σ) {k : ℕ} {G : ℕ → W} (h0 : G 0 = 1) (h1 : G k = c)
    (h : ∑ i ∈ Finset.range k, D.cod ((G i)⁻¹ * G (i + 1)) = Fintype.card σ) :
    ∀ i j, i ≤ j → j ≤ k → D.cod (G i) + D.cod ((G i)⁻¹ * G j) = D.cod (G j) ∧ D.cod (G j) + D.cod ((G j)⁻¹ * c) = Fintype.card σ := by
  let S : ℕ → ℕ := fun j => ∑ i ∈ Finset.range j, D.cod ((G i)⁻¹ * G (i + 1))
  have hS : ∀ i l, D.cod ((G i)⁻¹ * G (i + l)) + S i ≤ S (i + l) := by
    intro i l
    induction l with
    | zero => rw [add_zero, inv_mul_cancel, cod_one, zero_add]
    | succ l ih =>
      have h2 := D.cod_mul ((G i)⁻¹ * G (i + l)) ((G (i + l))⁻¹ * G (i + l + 1))
      rw [show (G i)⁻¹ * G (i + l) * ((G (i + l))⁻¹ * G (i + l + 1)) = (G i)⁻¹ * G (i + l + 1) by group] at h2
      have h3 : S (i + (l + 1)) = S (i + l) + D.cod ((G (i + l))⁻¹ * G (i + l + 1)) := Finset.sum_range_succ _ _
      rw [show i + (l + 1) = i + l + 1 by ring] at h3 ⊢
      omega
  have hS' : ∀ i j, i ≤ j → D.cod ((G i)⁻¹ * G j) + S i ≤ S j := fun i j hij => by
    have := hS i (j - i); rwa [Nat.add_sub_cancel' hij] at this
  have hS0 : S 0 = 0 := rfl
  have hSk : S k = Fintype.card σ := h
  have key : ∀ j, j ≤ k → D.cod (G j) = S j ∧ D.cod ((G j)⁻¹ * c) + S j = Fintype.card σ := by
    intro j hj
    have h2 := hS' 0 j (Nat.zero_le _)
    have h3 := hS' j k hj
    rw [h0, inv_one, one_mul, hS0] at h2
    rw [h1, hSk] at h3
    have h4 := D.cod_mul (G j) ((G j)⁻¹ * c)
    rw [mul_inv_cancel_left, hc] at h4
    omega
  intro i j hij hj
  obtain ⟨a1, -⟩ := key i (hij.trans hj)
  obtain ⟨b1, b2⟩ := key j hj
  have h2 := hS' i j hij
  have h3 := D.cod_mul (G i) ((G i)⁻¹ * G j)
  rw [mul_inv_cancel_left] at h3
  omega

end Rp

end NCL.CRG

end

section

set_option linter.unusedSectionVars false

open Module Matrix

open NCL.CRG NCL.CRG.Rp

namespace ComplexParking

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

/-- the noncrossing partitions: the interval `[1, c]` of the absolute order -/
def NCpart (c : W) : Set W := {p | rlen p + rlen (p⁻¹ * c) = n}

/-- the absolute order -/
def absLe (p q : W) : Prop := rlen p + rlen (p⁻¹ * q) = rlen q

/-- the chains `u W_(X_1) ⊆ ... ⊆ u W_(X_k)`, `X_i = Fix(π_i)`, `π_i` noncrossing partitions; `W_X` is the pointwise stabilizer of `X` -/
def ChainPark (c : W) (k : ℕ) : Set (Fin k → Set W) :=
  {C | (∃ u : W, ∃ π : Fin k → W, (∀ i, π i ∈ NCpart c) ∧ ∀ i, C i = cosetFix u (π i)) ∧ ∀ i j, i ≤ j → C i ⊆ C j}

/-- the partial product `v_0 v_1 ... v_(j-1)` -/
def pprod {k : ℕ} (v : Fin k → W) (j : ℕ) : W := ((List.ofFn v).take j).prod

/-- the chain of a parking function in the tuple form: `C_i = C W_(Fix(v_0 ... v_i))` -/
def toChain {k : ℕ} (a : Set W × (Fin (k + 1) → W)) (i : Fin k) : Set W :=
  {g | ∃ t ∈ a.1, ∃ s : W, (∀ y : Fin n → ℂ, mat (pprod a.2 (i + 1)) *ᵥ y = y → mat s *ᵥ y = y) ∧ g = t * s}

theorem pprod_zero {k : ℕ} (v : Fin k → W) : pprod v 0 = 1 := by simp [pprod]

theorem pprod_succ {k : ℕ} (v : Fin k → W) (i : Fin k) : pprod v ((i : ℕ) + 1) = pprod v i * v i := by
  rw [pprod, List.prod_take_succ _ _ (by simp), pprod]; simp

theorem pprod_all {k : ℕ} (v : Fin k → W) : pprod v k = (List.ofFn v).prod := by
  rw [pprod, List.take_of_length_le (by simp)]

theorem pprod_inv {k : ℕ} (v : Fin k → W) (i : Fin k) : (pprod v i)⁻¹ * pprod v ((i : ℕ) + 1) = v i := by
  rw [pprod_succ]; group

theorem mem_cosetFix_self (u p : W) : u ∈ cosetFix u p := ⟨1, fun y _ => by
  change (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ y = y; exact one_mulVec y, by rw [mul_one]⟩

theorem mat_mulVec (p q : W) (y : Fin n → ℂ) : mat (p * q) *ᵥ y = mat p *ᵥ (mat q *ᵥ y) := by
  rw [mulVec_mulVec]; rfl

theorem mat_inv_mulVec {p : W} {y : Fin n → ℂ} (h : mat p *ᵥ y = y) : mat p⁻¹ *ᵥ y = y := by
  conv_lhs => rw [← h]
  rw [← mat_mulVec, inv_mul_cancel]; change (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ y = y; exact one_mulVec y

theorem coset_fix_le {u u' p p' : W} (h : cosetFix u p ⊆ cosetFix u' p') : ∀ y : Fin n → ℂ, mat p' *ᵥ y = y → mat p *ᵥ y = y := by
  intro y hy
  obtain ⟨t0, h0, h1⟩ := h (mem_cosetFix_self u p)
  obtain ⟨t1, h2, h3⟩ := h ⟨p, fun _ h => h, rfl⟩
  have h4 : p = t0⁻¹ * t1 := by
    have : u * p = u' * t1 := h3
    rw [h1] at this
    have h5 : t0 * p = t1 := mul_left_cancel (a := u') (by rw [← mul_assoc]; exact this)
    rw [← h5]; group
  rw [h4, mat_mulVec, h2 y hy, mat_inv_mulVec (h0 y hy)]

theorem coset_mono {u p p' : W} (h : ∀ y : Fin n → ℂ, mat p' *ᵥ y = y → mat p *ᵥ y = y) : cosetFix u p ⊆ cosetFix u p' := by
  rintro _ ⟨t, ht, rfl⟩; exact ⟨t, fun y hy => ht y (h y hy), rfl⟩

namespace CoxC

variable {h : ℕ} {ρ : ℂ} {c : W}

section

variable [Fintype W]

/-- the representation -/
def Rep (c : W) : Rp (Fin n) W := { ρ := (Units.coeHom (Matrix (Fin n) (Fin n) ℂ)).comp W.subtype, c := c }

theorem Rep_cod (c w : W) : (Rep c).cod w = (1 - mat w).rank := cod_rank' (fun _ => rfl) w

theorem Rep_fix (c w : W) (y : Fin n → ℂ) : y ∈ (Rep c).fixS w ↔ mat w *ᵥ y = y := (Rep c).mem_fixS

theorem Rep_one {c : W} : ∀ w : W, (∀ x, (Rep c).act w x = x) → w = 1 := fun _ hw => mat_ext hw

theorem cod_c' (H : CoxC W h ρ c) (hW : IsFinIrr W) (hh : 0 < h) : (Rep c).cod c = Fintype.card (Fin n) := by
  have h1 := H.add_iff hW hh (v := fun _ : Fin 1 => c) (by simp)
  simp only [Finset.univ_unique, Finset.sum_singleton] at h1
  rw [Rep_cod, h1.mp (H.rlen_c hW hh), Fintype.card_fin]

theorem mem_NC (H : CoxC W h ρ c) (hW : IsFinIrr W) (hh : 0 < h) (p : W) :
    p ∈ NCpart c ↔ (Rep c).cod p + (Rep c).cod (p⁻¹ * c) = Fintype.card (Fin n) := by
  have h1 := H.add_iff hW hh (v := ![p, p⁻¹ * c]) (by simp)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  rw [Rep_cod, Rep_cod, Fintype.card_fin, ← h1]; rfl

theorem mem_LPark (H : CoxC W h ρ c) (hW : IsFinIrr W) (hh : 0 < h) {k : ℕ} (a : Set W × (Fin (k + 1) → W)) :
    a ∈ LPark c k ↔ (∃ u, a.1 = cosetFix u (a.2 0)) ∧ (List.ofFn a.2).prod = c ∧ ∑ i, (Rep c).cod (a.2 i) = Fintype.card (Fin n) := by
  refine and_congr_right fun _ => and_congr_right fun h1 => ?_
  rw [H.add_iff hW hh h1, Fintype.card_fin]; simp only [Rep_cod]

end

/-- **the absolute order on the noncrossing partitions is the inclusion of the fixed spaces, and the fixed space determines the element** -/
theorem order (H : CoxC W h ρ c) (hW : IsFinIrr W) (hh : 0 < h) {p q : W} (hp : p ∈ NCpart c) (hq : q ∈ NCpart c) :
    (absLe p q ↔ ∀ y : Fin n → ℂ, mat q *ᵥ y = y → mat p *ᵥ y = y) ∧
    ((∀ y : Fin n → ℂ, mat q *ᵥ y = y ↔ mat p *ᵥ y = y) → p = q) := by
  haveI := hW.finite
  haveI := Fintype.ofFinite W
  have hc := H.cod_c' hW hh
  have hp' := (H.mem_NC hW hh p).mp hp
  have hq' := (H.mem_NC hW hh q).mp hq
  have h3 := H.add_iff hW hh (v := ![p, p⁻¹ * q, q⁻¹ * c]) (by simp [mul_assoc])
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val, ← Rep_cod c] at h3
  have hq1 : rlen q + rlen (q⁻¹ * c) = n := hq
  rw [Fintype.card_fin] at hp' hq'
  refine ⟨⟨fun h1 y hy => ?_, fun h1 => ?_⟩, fun h1 => ?_⟩
  · have h1 : rlen p + rlen (p⁻¹ * q) = rlen q := h1
    rw [h1] at h3
    have h4 := h3.mp hq1
    exact (Rep_fix c p y).mp ((Rep c).fix_of_add (p := p) (q := q) (by omega) ((Rep_fix c q y).mpr hy))
  · have h4 := (Rep c).cod_between hc (by rw [Fintype.card_fin]; exact hp') (by rw [Fintype.card_fin]; exact hq') (fun y hy => (Rep_fix c p y).mpr (h1 y ((Rep_fix c q y).mp hy)))
    have h5 := h3.mpr (by omega)
    rw [← hq1] at h5
    have hfin : rlen (q⁻¹ * c) ≠ ⊤ := fun h6 => by rw [h6, add_top] at hq1; exact ENat.top_ne_coe n hq1
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hfin
    have hfin' : rlen q ≠ ⊤ := fun h6 => by rw [h6, top_add] at hq1; exact ENat.top_ne_coe n hq1
    have hfin2 : rlen p + rlen (p⁻¹ * q) ≠ ⊤ := fun h6 => by rw [h6, top_add, hq1] at h5; exact ENat.top_ne_coe n h5
    obtain ⟨m1, hm1⟩ := ENat.ne_top_iff_exists.mp hfin'
    obtain ⟨m2, hm2⟩ := ENat.ne_top_iff_exists.mp hfin2
    change rlen p + rlen (p⁻¹ * q) = rlen q
    rw [← hm, ← hm1, ← hm2] at h5
    rw [← hm1, ← hm2]
    have : m2 + m = m1 + m := by exact_mod_cast h5
    exact_mod_cast (by omega : m2 = m1)
  · exact (Rep c).fix_inj Rep_one hc (by rw [Fintype.card_fin]; exact hp') (by rw [Fintype.card_fin]; exact hq')
      (Submodule.ext fun y => (Rep_fix c q y).trans ((h1 y).trans (Rep_fix c p y).symm))

section

variable [Fintype W]

/-- the partial products of a parking function -/
theorem pp_add (H : CoxC W h ρ c) (hW : IsFinIrr W) (hh : 0 < h) {k : ℕ} {v : Fin (k + 1) → W} (h1 : (List.ofFn v).prod = c)
    (h2 : ∑ i, (Rep c).cod (v i) = Fintype.card (Fin n)) : ∀ i j, i ≤ j → j ≤ k + 1 →
    (∀ y : Fin n → ℂ, mat (pprod v j) *ᵥ y = y → mat (pprod v i) *ᵥ y = y) ∧ pprod v j ∈ NCpart c := by
  intro i j hij hj
  obtain ⟨h3, h4⟩ := (Rep c).partial_add (H.cod_c' hW hh) (G := pprod v) (pprod_zero v) (by rw [pprod_all, h1]) (by
    rw [Finset.sum_range, ← h2]
    exact Finset.sum_congr rfl fun i _ => by rw [pprod_inv]) i j hij hj
  exact ⟨fun y hy => (Rep_fix c _ y).mp ((Rep c).fix_of_add h3 ((Rep_fix c _ y).mpr hy)), (H.mem_NC hW hh _).mpr h4⟩

end

theorem toChain_eq {k : ℕ} {a : Set W × (Fin (k + 1) → W)} {u : W} (h1 : a.1 = cosetFix u (a.2 0)) (i : Fin k)
    (h2 : ∀ y : Fin n → ℂ, mat (pprod a.2 (i + 1)) *ᵥ y = y → mat (a.2 0) *ᵥ y = y) : toChain a i = cosetFix u (pprod a.2 (i + 1)) := by
  ext g; constructor
  · rintro ⟨t, ht, s, hs, rfl⟩
    rw [h1] at ht
    obtain ⟨t', ht', rfl⟩ := ht
    exact ⟨t' * s, fun y hy => by rw [mat_mulVec, hs y hy, ht' y (h2 y hy)], by rw [mul_assoc]⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨u, by rw [h1]; exact mem_cosetFix_self _ _, s, hs, rfl⟩

theorem pprod_one {k : ℕ} (v : Fin (k + 1) → W) : pprod v 1 = v 0 := by
  have := pprod_succ v 0
  rw [Fin.val_zero, zero_add, pprod_zero, one_mul] at this; exact this

/-- **Lemma 11**: for `k ≥ 1` the parking functions in the tuple form are the chains of cosets, and the action of `W` is the left multiplication -/
theorem chains (H : CoxC W h ρ c) (hW : IsFinIrr W) (hh : 0 < h) {k : ℕ} (hk : 0 < k) :
    Set.BijOn (toChain (k := k)) (LPark c k) (ChainPark c k) ∧
    ∀ (w : W) (a : Set W × (Fin (k + 1) → W)) i, toChain (Ract w a) i = {g | ∃ t ∈ toChain a i, g = w * t} := by
  haveI := hW.finite
  haveI := Fintype.ofFinite W
  have hc := H.cod_c' hW hh
  -- the chain of a parking function
  have key : ∀ a ∈ LPark c k, ∀ u, a.1 = cosetFix u (a.2 0) → ∀ i : Fin k, toChain a i = cosetFix u (pprod a.2 (i + 1)) := by
    intro a ha u hu i
    obtain ⟨-, h1, h2⟩ := (H.mem_LPark hW hh a).mp ha
    refine toChain_eq hu i fun y hy => ?_
    have := (H.pp_add hW hh h1 h2 1 (i + 1) (by omega) (by omega)).1 y hy
    rwa [pprod_one] at this
  refine ⟨⟨fun a ha => ?_, fun a ha a' ha' he => ?_, fun C hC => ?_⟩, fun w a i => ?_⟩
  · obtain ⟨⟨u, hu⟩, h1, h2⟩ := (H.mem_LPark hW hh a).mp ha
    refine ⟨⟨u, fun i => pprod a.2 (i + 1), fun i => (H.pp_add hW hh h1 h2 (i + 1) (i + 1) le_rfl (by omega)).2, key a ha u hu⟩, fun i j hij => ?_⟩
    rw [key a ha u hu, key a ha u hu]
    exact coset_mono (H.pp_add hW hh h1 h2 (i + 1) (j + 1) (by have : (i : ℕ) ≤ j := hij; omega) (by omega)).1
  · obtain ⟨⟨u, hu⟩, h1, h2⟩ := (H.mem_LPark hW hh a).mp ha
    obtain ⟨⟨u', hu'⟩, h1', h2'⟩ := (H.mem_LPark hW hh a').mp ha'
    have h3 : ∀ i : Fin k, cosetFix u (pprod a.2 (i + 1)) = cosetFix u' (pprod a'.2 (i + 1)) := fun i => by
      rw [← key a ha u hu, ← key a' ha' u' hu', he]
    have h4 : ∀ j, j ≤ k + 1 → pprod a.2 j = pprod a'.2 j := by
      intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | h0
      · rw [pprod_zero, pprod_zero]
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
        rcases Nat.lt_or_ge i k with h5 | h5
        · have h6 := h3 ⟨i, h5⟩
          exact (H.order hW hh (H.pp_add hW hh h1 h2 (i + 1) (i + 1) le_rfl hj).2 (H.pp_add hW hh h1' h2' (i + 1) (i + 1) le_rfl hj).2).2
            fun y => ⟨fun hy => coset_fix_le h6.le y hy, fun hy => coset_fix_le h6.ge y hy⟩
        · have : i + 1 = k + 1 := by omega
          rw [Nat.succ_eq_add_one, this, pprod_all, pprod_all, h1, h1']
    have h5 : a.2 = a'.2 := funext fun i => by
      rw [← pprod_inv a.2 i, ← pprod_inv a'.2 i, h4 _ (by omega), h4 _ (by omega)]
    refine Prod.ext ?_ h5
    have h6 := h3 ⟨0, hk⟩
    simp only [zero_add, pprod_one] at h6
    rw [hu, hu', h6]
  · obtain ⟨⟨u, π, hπ, hC⟩, hm⟩ := hC
    let g : ℕ → W := fun j => if j = 0 then 1 else if h : j - 1 < k then π ⟨j - 1, h⟩ else c
    have g0 : g 0 = 1 := if_pos rfl
    have g1 : ∀ i : Fin k, g (i + 1) = π i := fun i => by simp [g]
    have g2 : g (k + 1) = c := by simp [g]
    let v : Fin (k + 1) → W := fun i => (g i)⁻¹ * g (i + 1)
    have hG : ∀ j, j ≤ k + 1 → pprod v j = g j := by
      intro j
      induction j with
      | zero => intro _; rw [pprod_zero, g0]
      | succ j ih =>
        intro hj
        have := pprod_succ v ⟨j, by omega⟩
        rw [this, ih (by omega)]; exact mul_inv_cancel_left _ _
    have hprod : (List.ofFn v).prod = c := by rw [← pprod_all, hG _ le_rfl, g2]
    have hNg : ∀ j, j ≤ k + 1 → (Rep c).cod (g j) + (Rep c).cod ((g j)⁻¹ * c) = Fintype.card (Fin n) := by
      intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | h0
      · rw [g0, inv_one, one_mul, cod_one, zero_add, hc]
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
        rcases Nat.lt_or_ge i k with h5 | h5
        · have := g1 ⟨i, h5⟩
          rw [Nat.succ_eq_add_one, show g (i + 1) = π ⟨i, h5⟩ from this]; exact (H.mem_NC hW hh _).mp (hπ _)
        · have : i + 1 = k + 1 := by omega
          rw [Nat.succ_eq_add_one, this, g2, inv_mul_cancel, cod_one, add_zero, hc]
    have hstep : ∀ j, j < k + 1 → (Rep c).cod (g j) + (Rep c).cod ((g j)⁻¹ * g (j + 1)) = (Rep c).cod (g (j + 1)) := by
      intro j hj
      refine (Rep c).cod_between hc (hNg j (by omega)) (hNg (j + 1) (by omega)) fun y hy => ?_
      rcases Nat.eq_zero_or_pos j with rfl | h0
      · rw [g0]; exact (Rep_fix c _ y).mpr (by change (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ y = y; exact one_mulVec y)
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
        have h5 : i < k := by omega
        rcases Nat.lt_or_ge (i + 1) k with h6 | h6
        · have h7 := hm ⟨i, h5⟩ ⟨i + 1, h6⟩ (Fin.mk_le_mk.mpr (by omega))
          rw [hC, hC] at h7
          have e1 := g1 ⟨i, h5⟩; have e2 := g1 ⟨i + 1, h6⟩
          have e1 : g (i + 1) = π ⟨i, h5⟩ := e1
          have e2 : g (i + 1 + 1) = π ⟨i + 1, h6⟩ := e2
          rw [Nat.succ_eq_add_one] at hy ⊢
          rw [e2] at hy; rw [e1]
          exact (Rep_fix c _ y).mpr (coset_fix_le h7 y ((Rep_fix c _ y).mp hy))
        · have : i + 1 + 1 = k + 1 := by omega
          rw [Nat.succ_eq_add_one, this, g2] at hy
          have h8 : (Rep c).fixS c = ⊥ := by
            have := (Rep c).cod_add_fin c
            exact Submodule.finrank_eq_zero.mp (by omega)
          rw [h8, Submodule.mem_bot] at hy
          rw [hy]; exact Submodule.zero_mem _
    have hsum : ∀ j, j ≤ k + 1 → ∑ i ∈ Finset.range j, (Rep c).cod ((g i)⁻¹ * g (i + 1)) = (Rep c).cod (g j) := by
      intro j
      induction j with
      | zero => intro _; rw [Finset.sum_range_zero, g0, cod_one]
      | succ j ih => intro hj; rw [Finset.sum_range_succ, ih (by omega), hstep j (by omega)]
    have hv0 : v 0 = π ⟨0, hk⟩ := by
      have := g1 ⟨0, hk⟩
      change (g 0)⁻¹ * g (0 + 1) = _
      rw [g0, inv_one, one_mul]; exact this
    have hmem : (cosetFix u (v 0), v) ∈ LPark c k := (H.mem_LPark hW hh _).mpr ⟨⟨u, rfl⟩, hprod, by
      have := hsum (k + 1) le_rfl
      rw [g2, hc, Finset.sum_range] at this; exact this⟩
    refine ⟨_, hmem, funext fun i => ?_⟩
    rw [key _ hmem u rfl i, hC i, hG _ (by omega), g1]
  · ext g; constructor
    · rintro ⟨t, ⟨t', ht', rfl⟩, s, hs, rfl⟩
      exact ⟨t' * s, ⟨t', ht', s, hs, rfl⟩, by rw [mul_assoc]⟩
    · rintro ⟨_, ⟨t', ht', s, hs, rfl⟩, rfl⟩
      exact ⟨w * t', ⟨t', ht', rfl⟩, s, hs, by rw [mul_assoc]⟩

end CoxC

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

open NCL.CRG NCL.CRG.Rp

namespace ComplexParking

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

/-- a linear form as a polynomial -/
noncomputable def lf1 (u : Fin n → ℂ) : MvPolynomial (Fin n) ℂ := ∑ s, C (u s) * X s

theorem lf1_eval (u x : Fin n → ℂ) : eval x (lf1 u) = u ⬝ᵥ x := by simp [lf1, dotProduct]

theorem lf1_deg (u : Fin n → ℂ) : (lf1 u).totalDegree ≤ 1 := by
  refine (totalDegree_finsetSum_le fun s _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, totalDegree_X]

theorem lf1_ne {u : Fin n → ℂ} (h : u ≠ 0) : lf1 u ≠ 0 := by
  obtain ⟨s, hs⟩ := Function.ne_iff.mp h
  intro h0
  have := congrArg (eval (Pi.single s 1)) h0
  rw [lf1_eval, dotProduct_single, mul_one, map_zero] at this
  exact hs this

/-- **"regular" = "on no mirror"**: under the existence of basic invariants and fields and of one vector with trivial stabilizer, a vector with a non-trivial stabilizer is on a mirror -/
theorem mirror_of_stab (hfin : Finite W) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ}
    (hf : BasicInv W f d) (hθ : BasicFields W f θ ds) {v0 : Fin n → ℂ} (hv0 : ∀ w : W, mat w *ᵥ v0 = v0 → w = 1) {v : Fin n → ℂ} {w1 : W} (hw1 : w1 ≠ 1) (hv : mat w1 *ᵥ v = v) :
    ∃ r : W, IsRefl r ∧ mat r *ᵥ v = v := by
  classical
  haveI := hfin
  haveI := Fintype.ofFinite W
  let D : PDat (Fin n) W := { ρ := (Units.coeHom (Matrix (Fin n) (Fin n) ℂ)).comp W.subtype, c := 1, p := f, q := θ, gen := fun p hp => hf.gen p hp, qgen := fun F hF => hθ.gen F hF }
  let F : MvPolynomial (Fin n) ℂ := (Matrix.of fun j s => pderiv s (f j) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)).det
  have hF : ∀ x, eval x F = (D.J x).det := fun x => by simp only [F]; rw [RingHom.map_det]; rfl
  have hF0 : F ≠ 0 := fun h => D.det_J_ne_zero v0 hv0 (by rw [← hF, h, map_zero])
  have hJs : ∀ x, (D.J x).det = 0 → ∃ w : W, w ≠ 1 ∧ mat w *ᵥ x = x := by
    intro x hx; by_contra h; push Not at h
    exact D.det_J_ne_zero x (fun w hw => by by_contra h1; exact h w h1 hw) hx
  have hsJ : ∀ (w : W) x, w ≠ 1 → mat w *ᵥ x = x → (D.J x).det = 0 := by
    intro w x hw hx
    have h1 : ∃ y, mat w *ᵥ y - y ≠ 0 := by
      by_contra h; push Not at h; exact hw (mat_ext fun y => sub_eq_zero.mp (h y))
    obtain ⟨y, hy⟩ := h1
    refine exists_mulVec_eq_zero_iff.mp ⟨_, hy, ?_⟩
    have h2 : D.J x * mat w = D.J x := by
      have h3 : D.J (mat w *ᵥ x) * mat w = D.J x := by
        ext i s
        have := congrFun (D.grad_inv (f i) w (fun x => hf.inv i w x) x) s
        rw [Matrix.mul_apply]
        refine Eq.trans ?_ this
        simp only [mulVec, dotProduct, transpose_apply]
        exact Finset.sum_congr rfl fun t _ => mul_comm _ _
      rwa [hx] at h3
    rw [mulVec_sub, mulVec_mulVec, h2, sub_self]
  -- an irreducible factor that vanishes at `v`
  obtain ⟨p, hp, hpv, hpF⟩ : ∃ p : MvPolynomial (Fin n) ℂ, Prime p ∧ eval v p = 0 ∧ p ∣ F := by
    have h1 : eval v F = 0 := by rw [hF]; exact hsJ w1 v hw1 hv
    have h2 := UniqueFactorizationMonoid.factors_prod hF0
    have h3 : eval v (UniqueFactorizationMonoid.factors F).prod = 0 := by
      obtain ⟨u, hu⟩ := h2
      have h4 := congrArg (eval v) hu
      rw [map_mul, h1] at h4
      exact (mul_eq_zero.mp h4).resolve_right ((u.isUnit.map (eval v)).ne_zero)
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff] at h3
    obtain ⟨p, hp, hp0⟩ := Multiset.mem_map.mp h3
    exact ⟨p, UniqueFactorizationMonoid.prime_of_factor p hp, hp0, (Multiset.dvd_prod hp).trans h2.dvd⟩
  -- it is a linear form of some element
  have hrow : ∀ w : W, ∃ u : Fin n → ℂ, w ≠ 1 → u ≠ 0 ∧ ∀ x, mat w *ᵥ x = x → u ⬝ᵥ x = 0 := by
    intro w
    by_cases hw : w = 1
    · exact ⟨0, fun h => absurd hw h⟩
    · have h1 : mat w - 1 ≠ 0 := fun h => hw (mat_ext fun x => by rw [sub_eq_zero.mp h, one_mulVec])
      obtain ⟨i, hi⟩ : ∃ i, (mat w - 1) i ≠ 0 := Function.ne_iff.mp h1
      refine ⟨(mat w - 1) i, fun _ => ⟨hi, fun x hx => ?_⟩⟩
      have h2 : (mat w - 1) *ᵥ x = 0 := by rw [sub_mulVec, one_mulVec, hx, sub_self]
      exact congrFun h2 i
  choose u hu using hrow
  have hdvd : p ∣ ∏ w ∈ Finset.univ.filter (fun w : W => w ≠ 1), lf1 (u w) := by
    have h1 : (∏ w ∈ Finset.univ.filter (fun w : W => w ≠ 1), lf1 (u w)) ∈ vanishingIdeal ℂ (zeroLocus ℂ (Ideal.span {p})) := by
      rw [mem_vanishingIdeal_iff]
      intro x hx
      have h2 : eval x p = 0 := by
        have := (mem_zeroLocus_iff.mp hx) p (Ideal.mem_span_singleton_self p)
        simpa using this
      obtain ⟨q, hq⟩ := hpF
      have h3 : (D.J x).det = 0 := by rw [← hF, hq, map_mul, h2, zero_mul]
      obtain ⟨w, hw, hwx⟩ := hJs x h3
      have h4 : eval x (∏ w ∈ Finset.univ.filter (fun w : W => w ≠ 1), lf1 (u w)) = 0 := by
        rw [map_prod]
        exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩) (by rw [lf1_eval]; exact (hu w hw).2 x hwx)
      simpa using h4
    rw [vanishingIdeal_zeroLocus_eq_radical, ((Ideal.span_singleton_prime hp.ne_zero).mpr hp).isRadical.radical] at h1
    exact Ideal.mem_span_singleton.mp h1
  obtain ⟨w, hw, hpw⟩ := (hp.dvd_finsetProd_iff _).mp hdvd
  have hw := (Finset.mem_filter.mp hw).2
  obtain ⟨hu0, -⟩ := hu w hw
  -- the zero set of `p` is the hyperplane of `u w`
  have hz : ∀ x, u w ⬝ᵥ x = 0 → eval x p = 0 := by
    obtain ⟨q, hq⟩ := hpw
    have hq0 : q ≠ 0 := by rintro rfl; exact lf1_ne hu0 (by rw [hq, mul_zero])
    have h1 := lf1_deg (u w)
    rw [hq, totalDegree_mul_of_isDomain hp.ne_zero hq0] at h1
    have h2 : p.totalDegree ≠ 0 := by
      intro h
      have h3 := totalDegree_eq_zero_iff_eq_C.mp h
      apply hp.not_unit
      rw [h3]
      refine (isUnit_iff_ne_zero.mpr fun h4 => hp.ne_zero ?_).map C
      rw [h3, h4, C_0]
    have h3 := totalDegree_eq_zero_iff_eq_C.mp (by omega : q.totalDegree = 0)
    intro x hx
    have h4 := congrArg (eval x) hq
    rw [lf1_eval, hx, map_mul] at h4
    refine (mul_eq_zero.mp h4.symm).resolve_right fun h5 => hq0 ?_
    rw [h3, eval_C] at h5
    rw [h3, h5, C_0]
  have hz' : ∀ x, eval x p = 0 → u w ⬝ᵥ x = 0 := fun x hx => by
    obtain ⟨q, hq⟩ := hpw
    rw [← lf1_eval, hq, map_mul, hx, zero_mul]
  let H : Submodule ℂ (Fin n → ℂ) := LinearMap.ker (dotProductBilin ℂ ℂ (u w))
  have hH : ∀ x, x ∈ H ↔ u w ⬝ᵥ x = 0 := fun x => LinearMap.mem_ker
  let R : Rp (Fin n) W := CoxC.Rep 1
  have hcov : ∃ r : W, r ≠ 1 ∧ H ≤ R.fixS r := by
    let s : Finset (Subspace ℂ H) := (Finset.univ.filter fun r : W => r ≠ 1).image fun r => (R.fixS r).comap H.subtype
    have h1 : ⊤ ∈ s := by
      refine Subspace.top_mem_of_biUnion_eq_univ (s := s) (Set.eq_univ_of_forall fun x => ?_)
      obtain ⟨r, hr, hrx⟩ := hJs x.1 (by
        obtain ⟨q, hq⟩ := hpF
        rw [← hF, hq, map_mul, hz x.1 ((hH _).mp x.2), zero_mul])
      exact Set.mem_biUnion (x := (R.fixS r).comap H.subtype) (Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩) (R.mem_fixS.mpr hrx)
    obtain ⟨r, hr, hrt⟩ := Finset.mem_image.mp h1
    refine ⟨r, (Finset.mem_filter.mp hr).2, fun x hx => ?_⟩
    have h2 : (⟨x, hx⟩ : H) ∈ (R.fixS r).comap H.subtype := by rw [hrt]; trivial
    exact h2
  obtain ⟨r, hr, hHr⟩ := hcov
  refine ⟨r, ?_, R.mem_fixS.mp (hHr ((hH v).mpr (hz' v hpv)))⟩
  have h1 : (1 - mat r).rank = R.cod r := (cod_rank' (fun _ => rfl) r).symm
  rw [IsRefl, h1]
  have h2 := R.cod_add_fin r
  have h3 := LinearMap.finrank_range_add_finrank_ker (dotProductBilin ℂ ℂ (u w))
  have h4 := Submodule.finrank_le (LinearMap.range (dotProductBilin ℂ ℂ (u w)))
  rw [finrank_self] at h4
  rw [finrank_fintype_fun_eq_card] at h3
  have h5 := Submodule.finrank_mono hHr
  have h6 : R.cod r ≠ 0 := fun h => hr (R.eq_one_of_cod CoxC.Rep_one h)
  change finrank ℂ (LinearMap.ker (dotProductBilin ℂ ℂ (u w))) ≤ _ at h5
  omega

/-- there are vectors with a trivial stabilizer -/
theorem exists_reg (hfin : Finite W) : ∃ v : Fin n → ℂ, ∀ w : W, mat w *ᵥ v = v → w = 1 := by
  classical
  haveI := hfin
  haveI := Fintype.ofFinite W
  let R : Rp (Fin n) W := CoxC.Rep 1
  by_contra h; push Not at h
  let s : Finset (Subspace ℂ (Fin n → ℂ)) := (Finset.univ.filter fun r : W => r ≠ 1).image fun r => R.fixS r
  have h1 : ⊤ ∈ s := by
    refine Subspace.top_mem_of_biUnion_eq_univ (s := s) (Set.eq_univ_of_forall fun x => ?_)
    obtain ⟨r, hrx, hr⟩ := h x
    exact Set.mem_biUnion (x := R.fixS r) (Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩) (R.mem_fixS.mpr hrx)
  obtain ⟨r, hr, hrt⟩ := Finset.mem_image.mp h1
  refine (Finset.mem_filter.mp hr).2 (mat_ext fun x => R.mem_fixS.mp ?_)
  rw [hrt]; trivial

/-- **regular vectors**: the stabilizer is trivial iff the vector is on no mirror -/
theorem reg_iff_mirror (hfin : Finite W) (hb : ∃ f d θ ds, BasicInv W f d ∧ BasicFields W f θ ds) (v : Fin n → ℂ) :
    (∀ w : W, mat w *ᵥ v = v → w = 1) ↔ ∀ r : W, IsRefl r → mat r *ᵥ v ≠ v := by
  obtain ⟨f, d, θ, ds, hf, hθ⟩ := hb
  obtain ⟨v0, hv0⟩ := exists_reg hfin
  refine ⟨fun h r hr hrv => ?_, fun h w hw => ?_⟩
  · have h1 := h r hrv
    rw [IsRefl, h1] at hr
    have h2 : 1 - mat (1 : W) = 0 := sub_self _
    rw [h2, Matrix.rank_zero] at hr; omega
  · by_contra h1
    obtain ⟨r, hr, hrv⟩ := mirror_of_stab hfin hf hθ hv0 h1 hw
    exact h r hr hrv

theorem regFor_iff_mirror (hfin : Finite W) (hb : ∃ f d θ ds, BasicInv W f d ∧ BasicFields W f θ ds) (c : W) (ζ : ℂ) :
    IsRegFor W c ζ ↔ ∃ v : Fin n → ℂ, (∀ r : W, IsRefl r → mat r *ᵥ v ≠ v) ∧ mat c *ᵥ v = ζ • v :=
  exists_congr fun v => and_congr_left fun _ => reg_iff_mirror hfin hb v

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

namespace ComplexParking

open NCL NCL.CRG NCL.CRG.Rp

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

/-- Schur: a basic field of codegree 0 is a multiple of the Euler field -/
theorem schur_field [Nontrivial (Fin n → ℂ)] (hW : IsFinIrr W) {f : Fin n → MvPolynomial (Fin n) ℂ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ}
    (hθ : BasicFields W f θ ds) (j : Fin n) (hj : ds j = 0) : ∃ l : ℂ, ∀ s, θ j s = C l * X s := by
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun s t => eval 0 (pderiv t (θ j s))
  have hA : ∀ x, (fun s => eval x (θ j s)) = A *ᵥ x := by
    intro x; funext s
    have h1 : (θ j s).IsHomogeneous 1 := by have := hθ.hom j s; rwa [hj, zero_add] at this
    have h2 := euler_eval h1 x
    rw [Nat.cast_one, one_mul] at h2
    rw [← h2, mulVec, dotProduct_comm]; congr 1; funext t
    have h3 : (pderiv t (θ j s)).IsHomogeneous 0 := h1.pderiv
    have h4 := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp h3.totalDegree_le)
    change eval x (pderiv t (θ j s)) = eval 0 (pderiv t (θ j s))
    rw [h4, eval_C, eval_C]
  obtain ⟨l, hl⟩ := Module.End.exists_eigenvalue (A.mulVecLin : Module.End ℂ (Fin n → ℂ))
  refine ⟨l, fun s => ?_⟩
  rcases hW.irr (Module.End.eigenspace (A.mulVecLin : Module.End ℂ (Fin n → ℂ)) l) (fun w x hx => by
    rw [Module.End.mem_eigenspace_iff, mulVecLin_apply] at hx ⊢
    rw [← hA, hθ.equiv j w x, hA, hx, mulVec_smul]) with h1 | h1
  · exact absurd h1 hl
  · refine pext fun x => ?_
    have h2 : x ∈ Module.End.eigenspace (A.mulVecLin : Module.End ℂ (Fin n → ℂ)) l := by rw [h1]; trivial
    rw [Module.End.mem_eigenspace_iff, mulVecLin_apply, ← hA] at h2
    have := congrFun h2 s
    rw [map_mul, eval_C, eval_X]; exact this

/-- some codegree is 0 -/
theorem exists_codeg_zero (hW : IsFinIrr W) {f : Fin n → MvPolynomial (Fin n) ℂ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ}
    (hθ : BasicFields W f θ ds) {v : Fin n → ℂ} (hv0 : v ≠ 0) : ∃ j, ds j = 0 := by
  obtain ⟨a, ha⟩ := hθ.gen (fun s => X s) (fun w x => by funext s; simp [mulVec, dotProduct])
  by_contra hcon; push Not at hcon
  have h1 : (fun t : ℂ => ∑ j, (eval (fun i => eval (t • v) (f i)) (a j) * t ^ ds j) • (fun s => eval v (θ j s))) = fun _ => v := by
    refine Continuous.ext_on (dense_compl_singleton (0 : ℂ)) ?_ continuous_const ?_
    · refine continuous_finsetSum _ fun j _ => ?_
      have e1 : Continuous fun t : ℂ => eval (fun i => eval (t • v) (f i)) (a j) :=
        (MvPolynomial.continuous_eval (a j)).comp (continuous_pi fun i => (MvPolynomial.continuous_eval (f i)).comp (continuous_id.smul continuous_const))
      exact (e1.mul (continuous_id.pow (ds j))).smul continuous_const
    · intro t ht
      have ht : t ≠ 0 := ht
      funext s
      have h2 := congrArg (eval (t • v)) (ha s)
      rw [eval_X, map_sum] at h2
      beta_reduce
      rw [Finset.sum_apply]
      refine mul_left_cancel₀ ht (Eq.trans ?_ h2.symm)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, eval_aeval, hom_eval (hθ.hom j s), Pi.smul_apply, smul_eq_mul, pow_succ]; ring
  have h3 := congrFun h1 0
  apply hv0; beta_reduce at h3
  rw [← h3]
  exact Finset.sum_eq_zero fun j _ => by rw [zero_pow (hcon j), mul_zero, zero_smul]

theorem deg_pos (hfin : Finite W) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ}
    (hf : BasicInv W f d) (hθ : BasicFields W f θ ds) (i : Fin n) : 0 < d i := by
  classical
  haveI := hfin
  haveI := Fintype.ofFinite W
  let D : PDat (Fin n) W := { ρ := (Units.coeHom (Matrix (Fin n) (Fin n) ℂ)).comp W.subtype, c := 1, p := f, q := θ, gen := fun p hp => hf.gen p hp, qgen := fun F hF => hθ.gen F hF }
  by_contra h
  obtain ⟨x, hx⟩ := D.P_surj (Pi.single i 1)
  obtain ⟨y, hy⟩ := D.P_surj 0
  have h1 : ∀ z, eval z (f i) = (f i).coeff 0 := fun z => by
    have h2 := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp ((hf.hom i).totalDegree_le.trans (by omega)))
    conv_lhs => rw [h2]
    rw [eval_C]
  have e1 : eval x (f i) = 1 := by have := congrFun hx i; rwa [Pi.single_eq_same] at this
  have e2 : eval y (f i) = 0 := congrFun hy i
  rw [h1] at e1 e2; rw [e1] at e2; exact one_ne_zero e2

/-- **Existence of regular elements from the duality**: if `d_i + d*_i = h`, then for each primitive `h`-th root of unity `ρ` some element of `W` has an eigenvector of eigenvalue `ρ` with trivial stabilizer -/
theorem exists_regular (hW : IsFinIrr W) {h : ℕ} (hD : IsDuality W h) {ρ : ℂ} (hρ : IsPrimitiveRoot ρ h) : ∃ c : W, IsRegFor W c ρ := by
  classical
  haveI := hW.finite
  haveI := Fintype.ofFinite W
  obtain ⟨f, d, θ, ds, hf, hθ, hds⟩ := hD
  let D : PDat (Fin n) W := { ρ := (Units.coeHom (Matrix (Fin n) (Fin n) ℂ)).comp W.subtype, c := 1, p := f, q := θ, gen := fun p hp => hf.gen p hp, qgen := fun F hF => hθ.gen F hF }
  obtain ⟨w0, hw0⟩ := hW.nontriv
  have hnt : ∃ x : Fin n → ℂ, x ≠ 0 := by
    by_contra h0; push Not at h0
    exact hw0 (mat_ext fun x => by rw [h0 x, mulVec_zero])
  obtain ⟨x0, hx0⟩ := hnt
  haveI : Nontrivial (Fin n → ℂ) := ⟨x0, 0, hx0⟩
  obtain ⟨last, hlast⟩ := exists_codeg_zero hW hθ hx0
  have hd0 := deg_pos hW.finite hf hθ
  have hdl : d last = h := by have := hds last; omega
  have hh : 0 < h := hdl ▸ hd0 last

  obtain ⟨v, hv⟩ := D.P_surj (Pi.single last 1)
  have hPv : ∀ i, eval v (f i) = (Pi.single last 1 : Fin n → ℂ) i := fun i => congrFun hv i
  have hv0 : v ≠ 0 := by
    rintro rfl
    have h1 := hom_eval (hf.hom last) 0 (0 : Fin n → ℂ)
    rw [smul_zero, hPv, Pi.single_eq_same, zero_pow (hd0 last).ne', zero_mul] at h1
    exact one_ne_zero h1
  have hPk : ∀ k : ℕ, D.P (ρ ^ k • v) = D.P v := fun k => funext fun i => by
    change eval (ρ ^ k • v) (f i) = eval v (f i)
    rw [hom_eval (hf.hom i), hPv]
    by_cases hi : i = last
    · rw [hi, hdl, ← pow_mul, mul_comm k h, pow_mul, hρ.pow_eq_one, one_pow, one_mul]
    · rw [Pi.single_eq_of_ne hi, mul_zero]
  have horb : ∀ k : ℕ, ∃ w : W, D.act w v = ρ ^ k • v := fun k => D.orbit (hPk k).symm
  obtain ⟨c, hc⟩ := horb 1
  rw [pow_one] at hc
  refine ⟨c, v, fun w1 hw1 => mat_ext fun x => sub_eq_zero.mp ?_, hc⟩
  -- a direction that the stabilizer moves
  let y : Fin n → ℂ := mat w1 *ᵥ x - x
  change y = 0
  have hJy : ∀ i, grad (f i) v ⬝ᵥ y = 0 := by
    intro i
    have h1 := D.grad_inv (f i) w1 (fun x => hf.inv i w1 x) v
    rw [show D.act w1 v = v from hw1] at h1
    change grad (f i) v ⬝ᵥ (mat w1 *ᵥ x - x) = 0
    rw [dotProduct_sub, dotProduct_mulVec, ← mulVec_transpose, show (mat w1)ᵀ *ᵥ grad (f i) v = grad (f i) v from h1, sub_self]
  -- the averaged field
  obtain ⟨κ, hκ1, hκ0⟩ := NCBez.interp (Finset.univ.image fun w => D.act w v) v
    (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, D.act_one v⟩)
  let g : MvPolynomial (Fin n) ℂ := C 3 * (κ * κ) - C 2 * (κ * (κ * κ))
  have hg : ∀ z, eval z g = 3 * eval z κ ^ 2 - 2 * eval z κ ^ 3 := fun z => by simp [g]; ring
  have hgg : ∀ z, (eval z κ = 0 ∨ eval z κ = 1) → grad g z = 0 := by
    intro z hz
    simp only [g, grad_sub', grad_mul, grad_C, smul_zero, add_zero, map_mul, eval_C]
    rcases hz with hz | hz <;> rw [hz] <;> module
  let F : Fin n → MvPolynomial (Fin n) ℂ := fun s => ∑ w : W, C (D.act w v s) * sub (D.R w⁻¹) g
  have hF : ∀ x s, eval x (F s) = ∑ w, D.act w v s * eval (D.act w⁻¹ x) g := by
    intro x s; simp [F, NCL.eval_sub, act_apply]
  obtain ⟨a, ha⟩ := D.qgen F (by
    intro h x; funext s
    change eval (D.act h x) (F s) = D.act h (fun s => eval x (F s)) s
    have e : (fun s => eval x (F s)) = ∑ w, eval (D.act w⁻¹ x) g • D.act w v := by
      funext s; rw [hF]; simp [Finset.sum_apply, mul_comm]
    rw [e, hF, map_sum, Finset.sum_apply]
    refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun w => ?_
    rw [Equiv.coe_mulLeft, map_smul, ← act_mul, ← act_mul, mul_inv_cancel_left, _root_.mul_inv_rev, inv_inv, Pi.smul_apply, smul_eq_mul, mul_comm])
  have hval : ∀ (k : ℕ) (w : W), D.act w v = ρ ^ k • v ∧ D.act w⁻¹ (ρ ^ k • v) = v ∨ D.act w v ≠ ρ ^ k • v ∧ eval (D.act w⁻¹ (ρ ^ k • v)) κ = 0 := by
    intro k w
    by_cases hw : D.act w v = ρ ^ k • v
    · exact Or.inl ⟨hw, by rw [← hw, act_inv_act]⟩
    · refine Or.inr ⟨hw, hκ0 _ ?_ fun h1 => hw ?_⟩
      · obtain ⟨u, hu⟩ := horb k
        exact Finset.mem_image.mpr ⟨w⁻¹ * u, Finset.mem_univ _, by rw [act_mul, hu]⟩
      · have h2 := D.act_act_inv w (ρ ^ k • v)
        rwa [h1] at h2
  -- values and derivatives of the averaged field
  let N : ℕ → ℕ := fun k => (Finset.univ.filter fun w : W => D.act w v = ρ ^ k • v).card
  have hFv : ∀ k s, eval (ρ ^ k • v) (F s) = N k * (ρ ^ k * v s) := by
    intro k s
    rw [hF]
    have h2 : ∀ w, D.act w v s * eval (D.act w⁻¹ (ρ ^ k • v)) g = if D.act w v = ρ ^ k • v then ρ ^ k * v s else 0 := by
      intro w
      rcases hval k w with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [if_pos h3, h4, h3, hg, hκ1, Pi.smul_apply, smul_eq_mul]; ring
      · rw [if_neg h3, hg, h4]; ring
    simp only [h2]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hgsum : ∀ (ι : Type) (S : Finset ι) (p : ι → MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ), grad (∑ i ∈ S, p i) z = ∑ i ∈ S, grad (p i) z := by
    intro ι S p z; funext s; simp [grad, Finset.sum_apply]
  have hFg : ∀ k s, grad (F s) (ρ ^ k • v) = 0 := by
    intro k s
    rw [hgsum]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [grad_mul, grad_C, smul_zero, add_zero, grad_sub]
    have : grad g (D.R w⁻¹ *ᵥ (ρ ^ k • v)) = 0 := by
      refine hgg _ ?_
      rcases hval k w with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · right; rw [← act_apply, h4, hκ1]
      · left; rw [← act_apply, h4]
    rw [this, mulVec_zero, smul_zero]
  -- homogeneity of the gradients
  have hgr : ∀ {p : MvPolynomial (Fin n) ℂ} {m : ℕ}, p.IsHomogeneous (m + 1) → ∀ t : ℂ, grad p (t • v) = t ^ m • grad p v := by
    intro p m hp t; funext s
    have h1 := hom_eval (hp.pderiv (i := s)) t v
    rw [Nat.add_sub_cancel] at h1; exact h1
  let A : Fin n → ℂ := fun j => eval (D.P v) (a j)
  have e1 : ∀ k s, ∑ j, A j * (ρ ^ k) ^ ds j * eval v (θ j s) * ρ ^ k = N k * (ρ ^ k * v s) := by
    intro k s
    rw [← hFv, ha, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, eval_aeval, hom_eval (hθ.hom j s), pow_succ]
    change eval (D.P v) (a j) * _ * _ * _ = eval (D.P (ρ ^ k • v)) (a j) * _
    rw [hPk]; ring
  have e2 : ∀ k s, ∑ j, A j * (ρ ^ k) ^ ds j * (grad (θ j s) v ⬝ᵥ y) = 0 := by
    intro k s
    have h1 : grad (F s) (ρ ^ k • v) ⬝ᵥ y = 0 := by rw [hFg, zero_dotProduct]
    rw [ha, hgsum, sum_dotProduct] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [grad_mul, add_dotProduct, smul_dotProduct, smul_dotProduct, hgr (hθ.hom j s), smul_dotProduct]
    have h2 : grad (aeval D.p (a j)) (ρ ^ k • v) ⬝ᵥ y = 0 := by
      rw [D.grad_comp, mulVec_transpose, ← dotProduct_mulVec]
      have : D.J (ρ ^ k • v) *ᵥ y = 0 := by
        funext i
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (hd0 i).ne'
        have h3 := hgr (p := f i) (m := m) (by have := hf.hom i; rwa [hm] at this) (ρ ^ k)
        change grad (f i) (ρ ^ k • v) ⬝ᵥ y = 0
        rw [h3, smul_dotProduct, hJy, smul_zero]
      rw [this, dotProduct_zero]
    rw [h2, smul_zero, add_zero, eval_aeval]
    change eval (D.P v) (a j) * _ * _ = eval (D.P (ρ ^ k • v)) (a j) • _
    rw [hPk, smul_eq_mul, smul_eq_mul]; ring
  -- the character sum
  have hρ0 : ρ ≠ 0 := hρ.ne_zero hh.ne'
  have hchar : ∀ j, ∑ k ∈ Finset.range h, (ρ ^ k) ^ ds j = if ds j = 0 then (h : ℂ) else 0 := by
    intro j
    split_ifs with hj
    · simp [hj]
    · have h1 : ∀ k, (ρ ^ k) ^ ds j = (ρ ^ ds j) ^ k := fun k => by rw [← pow_mul, ← pow_mul, mul_comm]
      simp only [h1]
      have h2 : ρ ^ ds j ≠ 1 := fun h3 => by
        have h4 := Nat.le_of_dvd (Nat.pos_of_ne_zero hj) ((hρ.pow_eq_one_iff_dvd _).mp h3)
        have := hds j; have := hd0 j; omega
      rw [geom_sum_eq h2, ← pow_mul, mul_comm, pow_mul, hρ.pow_eq_one, one_pow, sub_self, zero_div]
  choose! l hl using fun j hj => schur_field hW hθ j hj
  let Λ : ℂ := ∑ j, if ds j = 0 then A j * h * l j else 0
  let M : ℕ := ∑ k ∈ Finset.range h, N k
  have hM : (M : ℂ) ≠ 0 := by
    have h1 : 0 < N 0 := Finset.card_pos.mpr ⟨1, by simp [D.act_one]⟩
    have h2 : N 0 ≤ M := Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hh)
    exact_mod_cast (by omega : M ≠ 0)
  have E1 : ∀ s, Λ * v s = M * v s := by
    intro s
    have h1 : ∀ k, ∑ j, A j * (ρ ^ k) ^ ds j * eval v (θ j s) = N k * v s := fun k => by
      have h2 := e1 k s
      rw [← Finset.sum_mul] at h2
      exact mul_right_cancel₀ (pow_ne_zero k hρ0) (h2.trans (by ring))
    have h3 : ∑ k ∈ Finset.range h, ∑ j, A j * (ρ ^ k) ^ ds j * eval v (θ j s) = M * v s := by
      simp only [h1]; rw [← Finset.sum_mul, ← Nat.cast_sum]
    rw [← h3, Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, hchar]
    split_ifs with hj
    · rw [hl j hj, map_mul, eval_C, eval_X]; ring
    · ring
  have E2 : ∀ s, Λ * y s = 0 := by
    intro s
    have h3 : ∑ k ∈ Finset.range h, ∑ j, A j * (ρ ^ k) ^ ds j * (grad (θ j s) v ⬝ᵥ y) = 0 :=
      Finset.sum_eq_zero fun k _ => e2 k s
    rw [← h3, Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, hchar]
    split_ifs with hj
    · have h4 : grad (θ j s) v ⬝ᵥ y = l j * y s := by
        rw [hl j hj, grad_mul, grad_C, smul_zero, add_zero, eval_C, smul_dotProduct, smul_eq_mul]
        congr 1
        rw [show grad (X s : MvPolynomial (Fin n) ℂ) v = Pi.single s 1 from by
          funext t; simp only [grad, pderiv_X]
          by_cases h5 : t = s
          · subst h5; simp
          · simp [Pi.single_apply, h5, Ne.symm h5]]
        rw [single_dotProduct, one_mul]
      rw [h4]; ring
    · ring
  have hΛ : Λ ≠ 0 := by
    obtain ⟨s, hs⟩ := Function.ne_iff.mp hv0
    exact mul_right_cancel₀ hs (E1 s) ▸ hM
  exact funext fun s => (mul_eq_zero.mp (E2 s)).resolve_left hΛ

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

namespace ComplexParking

open NCL NCL.CRG NCL.CRG.Rp

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

theorem duality_pos (hW : IsFinIrr W) {h : ℕ} (hD : IsDuality W h) : 0 < h := by
  obtain ⟨f, d, θ, ds, hf, hθ, hds⟩ := hD
  obtain ⟨w0, hw0⟩ := hW.nontriv
  have hn : Nonempty (Fin n) := by
    by_contra h0
    haveI := not_nonempty_iff.mp h0
    exact hw0 (mat_ext fun x => Subsingleton.elim _ _)
  obtain ⟨i⟩ := hn
  have := deg_pos hW.finite hf hθ i; have := hds i; omega

/-- under the duality each regular element for a primitive `h`-th root of unity satisfies condition (C) -/
theorem coxC_of_duality (hW : IsFinIrr W) {h : ℕ} (hD : IsDuality W h) {ρ : ℂ} (hρ : IsPrimitiveRoot ρ h) {c : W} (hc : IsRegFor W c ρ) : CoxC W h ρ c := by
  have hh := duality_pos hW hD
  obtain ⟨f, d, θ, ds, hf, hθ, hds⟩ := id hD
  have hb : ∃ f d θ ds, BasicInv W f d ∧ BasicFields W f θ ds ∧ ∀ i, d i ≤ h := ⟨f, d, θ, ds, hf, hθ, fun i => by have := hds i; omega⟩
  exact ⟨hρ, hb, hc, (theoremA hW hh hρ hb hc).mp hD⟩

/-- under the duality the regular elements for `ρ` form one conjugacy class -/
theorem regular_conj (hW : IsFinIrr W) {h : ℕ} (hD : IsDuality W h) {ρ : ℂ} (hρ : IsPrimitiveRoot ρ h) {c c' : W} (hc : IsRegFor W c ρ) (hc' : IsRegFor W c' ρ) :
    ∃ w : W, c' = w * c * w⁻¹ := by
  haveI := hW.finite
  haveI := Fintype.ofFinite W
  have hh := duality_pos hW hD
  obtain ⟨c0, hc0⟩ := exists_regular hW hD (Complex.isPrimitiveRoot_exp h hh.ne')
  obtain ⟨D, hDh, -, hR⟩ := exists_datum hW hD hc0
  obtain ⟨v, hv, hcv⟩ := hc
  obtain ⟨v', hv', hcv'⟩ := hc'
  have hact : ∀ w x, D.act w x = mat w *ᵥ x := fun w x => by rw [act_apply, hR]
  obtain ⟨w0, hw0⟩ := hW.nontriv
  have hz : ∀ (u : W) (x : Fin n → ℂ), mat u *ᵥ x = ρ • x → ∀ j, j ≠ D.last → D.P x j = 0 := by
    intro u x hx j hj
    have h1 := congrFun (D.P_act u x) j
    rw [hact, hx, D.P_smul] at h1
    have h1 : ρ ^ D.d j * D.P x j = D.P x j := h1
    have h2 : ρ ^ D.d j ≠ 1 := fun h3 => by
      have h4 := Nat.le_of_dvd (by have := D.d_ge j; omega) ((hρ.pow_eq_one_iff_dvd _).mp h3)
      have := D.d_lt j hj; omega
    have h3 : (ρ ^ D.d j - 1) * D.P x j = 0 := by rw [sub_mul, h1, one_mul, sub_self]
    exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr h2)
  have hv0 : v ≠ 0 := fun h0 => hw0 (hv w0 (by rw [h0, mulVec_zero]))
  have hPl : D.P v D.last ≠ 0 := fun h0 => hv0 (D.P_eq_zero (funext fun j => by
    by_cases hj : j = D.last
    · rw [hj, h0]; rfl
    · exact hz c v hcv j hj))
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (D.P v' D.last / D.P v D.last) hh
  obtain ⟨w, hw⟩ := D.orbit (x := t • v) (x' := v') (by
    funext j; rw [D.P_smul]
    change t ^ D.d j * D.P v j = _
    by_cases hj : j = D.last
    · rw [hj, D.d_last, hDh, ht, div_mul_cancel₀ _ hPl]
    · rw [hz c v hcv j hj, hz c' v' hcv' j hj, mul_zero])
  refine ⟨w, ?_⟩
  have h1 : c' * (w * c * w⁻¹)⁻¹ = 1 := by
    refine hv' _ ?_
    rw [← hact, ← hw]
    have e1 : ∀ x : Fin n → ℂ, D.act c' (D.act w (t • v)) = ρ • D.act w (t • v) := fun _ => by rw [hw, hact, hcv']
    have e2 : D.act c⁻¹ v = ρ⁻¹ • v := by
      have h2 : D.act c v = ρ • v := by rw [hact, hcv]
      have h3 := D.act_inv_act c v
      rw [h2, map_smul] at h3
      rw [← h3, smul_smul, inv_mul_cancel₀ (hρ.ne_zero hh.ne'), one_smul]
      rw [h3]
    have e3 : (w * c * w⁻¹)⁻¹ = w * c⁻¹ * w⁻¹ := by group
    rw [act_mul, e3, act_mul, act_inv_act, act_mul, map_smul, e2, smul_comm t, map_smul, map_smul, e1 0, smul_smul, inv_mul_cancel₀ (hρ.ne_zero hh.ne'), one_smul]
  exact mul_inv_eq_one.mp h1

/-- a regular element for `ρ` has the order of `ρ` -/
theorem regular_order {h : ℕ} {ρ : ℂ} (hρ : IsPrimitiveRoot ρ h) {c : W} (hc : IsRegFor W c ρ) (hW : IsFinIrr W) : orderOf c = h := by
  obtain ⟨v, hv, hcv⟩ := hc
  obtain ⟨w0, hw0⟩ := hW.nontriv
  have hv0 : v ≠ 0 := fun h0 => hw0 (hv w0 (by rw [h0, mulVec_zero]))
  have h1 : ∀ k : ℕ, mat (c ^ k) *ᵥ v = ρ ^ k • v := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, one_smul]; change (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ v = v; exact one_mulVec v
    | succ k ih => rw [pow_succ, mat_mulVec, hcv, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (hv _ (by rw [h1, hρ.pow_eq_one, one_smul]))) ((hρ.pow_eq_one_iff_dvd _).mp ?_)
  have h2 := h1 (orderOf c)
  rw [pow_orderOf_eq_one] at h2
  have h3 : v = ρ ^ orderOf c • v := by
    refine Eq.trans ?_ h2
    change v = (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ v; rw [one_mulVec]
  obtain ⟨s, hs⟩ := Function.ne_iff.mp hv0
  have h4 := congrFun h3 s
  exact (mul_right_cancel₀ hs ((one_mul (v s)).trans h4)).symm

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

namespace ComplexParking

open NCL NCL.CRG

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

local notation "S" => MvPolynomial (Fin n) ℂ

/-- composition with an element of the group -/
noncomputable def sb (w : W) : S →ₐ[ℂ] S := aeval fun i => ∑ j, C (mat w i j) * X j

theorem eval_sb (w : W) (p : S) (x : Fin n → ℂ) : eval x (sb w p) = eval (mat w *ᵥ x) p := NCL.eval_sub (mat w) p x

theorem sb_mul (w u : W) (p : S) : sb u (sb w p) = sb (w * u) p := pext fun x => by rw [eval_sb, eval_sb, eval_sb, mat_mulVec]

theorem sb_one (p : S) : sb (1 : W) p = p := pext fun x => by
  rw [eval_sb]; congr 1; change eval ((1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ x) = _; rw [one_mulVec]

theorem sb_hom (w : W) {p : S} {m : ℕ} (hp : p.IsHomogeneous m) : (sb w p).IsHomogeneous m := by
  have := hp.aeval (fun i => ∑ j, C (mat w i j) * X j : Fin n → S) (n := 1) fun i =>
    IsHomogeneous.sum _ _ _ fun j _ => by simpa using (isHomogeneous_C (Fin n) (mat w i j)).mul (isHomogeneous_X ℂ j)
  rwa [one_mul] at this

/-- the invariants -/
def IsInv (W : Subgroup (GL (Fin n) ℂ)) (p : S) : Prop := ∀ (w : W) x, eval (mat w *ᵥ x) p = eval x p

theorem isInv_iff {p : S} : IsInv W p ↔ ∀ w : W, sb w p = p :=
  ⟨fun h w => pext fun x => by rw [eval_sb, h], fun h w x => by rw [← eval_sb, h]⟩

/-! ### homogeneous components -/
/-- the component of degree `m - d`, or 0 -/
noncomputable def hc (m d : ℕ) (g : S) : S := if d ≤ m then homogeneousComponent (m - d) g else 0

theorem hc_hom (m d : ℕ) (g : S) : (hc m d g).IsHomogeneous (m - d) := by
  unfold hc; split_ifs
  · exact homogeneousComponent_isHomogeneous _ _
  · exact isHomogeneous_zero _ _ _

theorem comp_of_hom {p : S} {d : ℕ} (hp : p.IsHomogeneous d) (m : ℕ) : homogeneousComponent m p = if m = d then p else 0 :=
  homogeneousComponent_of_mem hp

theorem comp_mul {f : S} {d : ℕ} (hf : f.IsHomogeneous d) (m : ℕ) (g : S) : homogeneousComponent m (f * g) = f * hc m d g := by
  conv_lhs => rw [← sum_homogeneousComponent g, Finset.mul_sum, map_sum]
  have h1 : ∀ i, homogeneousComponent m (f * homogeneousComponent i g) = if m = d + i then f * homogeneousComponent i g else 0 := fun i =>
    comp_of_hom (hf.mul (homogeneousComponent_isHomogeneous i g)) m
  simp only [h1]
  unfold hc
  split_ifs with h
  · rcases lt_or_ge (m - d) (g.totalDegree + 1) with h2 | h2
    · rw [Finset.sum_eq_single (m - d)]
      · rw [if_pos (by omega)]
      · intro i _ hi; rw [if_neg (by omega)]
      · intro h3; exact absurd (Finset.mem_range.mpr h2) h3
    · rw [homogeneousComponent_eq_zero _ _ (by omega), mul_zero]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [if_neg (by have := Finset.mem_range.mp hi; omega)]
  · rw [mul_zero]
    exact Finset.sum_eq_zero fun i _ => if_neg (by omega)

theorem comp_sb (w : W) (m : ℕ) (p : S) : homogeneousComponent m (sb w p) = sb w (homogeneousComponent m p) := by
  conv_lhs => rw [← sum_homogeneousComponent p, map_sum, map_sum]
  have h1 : ∀ i, homogeneousComponent m (sb w (homogeneousComponent i p)) = if m = i then sb w (homogeneousComponent i p) else 0 := fun i =>
    comp_of_hom (sb_hom w (homogeneousComponent_isHomogeneous i p)) m
  simp only [h1]
  rcases lt_or_ge m (p.totalDegree + 1) with h2 | h2
  · rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr h2)]
  · rw [Finset.sum_ite_eq, if_neg (by rw [Finset.mem_range]; omega), homogeneousComponent_eq_zero _ _ (by omega), map_zero]

theorem IsInv.comp {p : S} (hp : IsInv W p) (m : ℕ) : IsInv W (homogeneousComponent m p) :=
  isInv_iff.mpr fun w => by rw [← comp_sb, isInv_iff.mp hp]

theorem IsInv.hc {p : S} (hp : IsInv W p) (m d : ℕ) : IsInv W (hc m d p) := by
  unfold ComplexParking.hc; split_ifs
  · exact hp.comp _
  · intro w x; simp

theorem IsInv.zero : IsInv W (0 : S) := fun w x => by simp

theorem IsInv.C (a : ℂ) : IsInv W (C a : S) := fun w x => by simp

theorem IsInv.mul {p q : S} (hp : IsInv W p) (hq : IsInv W q) : IsInv W (p * q) := fun w x => by rw [map_mul, map_mul, hp, hq]

theorem IsInv.add {p q : S} (hp : IsInv W p) (hq : IsInv W q) : IsInv W (p + q) := fun w x => by rw [map_add, map_add, hp, hq]

section

variable [Fintype W]

/-- the average over the group -/
noncomputable def avg : S →ₗ[ℂ] S := (Fintype.card W : ℂ)⁻¹ • ∑ w : W, (sb w).toLinearMap

theorem avg_apply (p : S) : avg (W := W) p = C (Fintype.card W : ℂ)⁻¹ * ∑ w : W, sb w p := by
  rw [← smul_eq_C_mul]; simp [avg]

theorem sb_C (w : W) (a : ℂ) : sb w (C a : S) = C a := pext fun x => by rw [eval_sb, eval_C, eval_C]

theorem cardW : (Fintype.card W : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero

theorem avg_isInv (p : S) : IsInv W (avg (W := W) p) := isInv_iff.mpr fun u => by
  rw [avg_apply, map_mul, sb_C, map_sum]
  refine congrArg (C (Fintype.card W : ℂ)⁻¹ * ·) ?_
  exact Fintype.sum_equiv (Equiv.mulRight u) _ _ fun w => sb_mul w u p

theorem avg_mul {f : S} (hf : IsInv W f) (p : S) : avg (W := W) (f * p) = f * avg (W := W) p := by
  rw [avg_apply, avg_apply, mul_left_comm]
  refine congrArg (C (Fintype.card W : ℂ)⁻¹ * ·) ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by rw [map_mul, isInv_iff.mp hf]

theorem avg_of {f : S} (hf : IsInv W f) : avg (W := W) f = f := by
  rw [avg_apply, Finset.sum_congr rfl fun w _ => isInv_iff.mp hf w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, ← map_natCast (C : ℂ →+* S), ← C_mul, inv_mul_cancel₀ cardW, C_1, one_mul]

theorem avg_hom {p : S} {m : ℕ} (hp : p.IsHomogeneous m) : (avg (W := W) p).IsHomogeneous m := by
  rw [avg_apply]
  have := (isHomogeneous_C (Fin n) (Fintype.card W : ℂ)⁻¹).mul (IsHomogeneous.sum Finset.univ (fun w : W => sb w p) m fun w _ => sb_hom w hp)
  rwa [zero_add] at this

end

/-! ### reflections and divided differences -/
theorem lf1_hom (u : Fin n → ℂ) : (lf1 u).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun j _ => by simpa using (isHomogeneous_C (Fin n) (u j)).mul (isHomogeneous_X ℂ j)

theorem refl_form {r : W} (hr : IsRefl r) : ∃ u : Fin n → ℂ, u ≠ 0 ∧ ∀ p : S, ∃ q : S, sb r p - p = lf1 u * q := by
  obtain ⟨a, u, hau⟩ : ∃ a u : Fin n → ℂ, 1 - mat r = vecMulVec a u := by
    obtain ⟨a, -, ha⟩ := finrank_eq_one_iff'.mp (show finrank ℂ (LinearMap.range (1 - mat r).mulVecLin) = 1 from hr)
    choose u hu using fun j => ha ⟨(1 - mat r) *ᵥ Pi.single j 1, LinearMap.mem_range_self (1 - mat r).mulVecLin (Pi.single j 1)⟩
    refine ⟨a.1, u, Matrix.ext fun i j => ?_⟩
    have h1 : u j * a.1 i = ((1 - mat r) *ᵥ Pi.single j 1) i := congrFun (congrArg Subtype.val (hu j)) i
    rw [mulVec_single_one] at h1
    rw [vecMulVec_apply, mul_comm]; exact h1.symm
  refine ⟨u, ?_, fun p => ?_⟩
  · rintro rfl
    rw [IsRefl, hau, vecMulVec_zero, Matrix.rank_zero] at hr; omega
  · induction p using MvPolynomial.induction_on with
    | C c => exact ⟨0, by rw [mul_zero, sub_eq_zero]; simp [sb, algebraMap_eq]⟩
    | add p q hp hq =>
      obtain ⟨p', hp⟩ := hp; obtain ⟨q', hq⟩ := hq
      exact ⟨p' + q', by rw [map_add, mul_add, ← hp, ← hq]; ring⟩
    | mul_X p i hp =>
      obtain ⟨p', hp⟩ := hp
      have h1 : sb r (X i : S) - X i = lf1 u * C (-a i) := by
        refine pext fun x => ?_
        rw [map_sub, eval_sb, eval_X, eval_X, map_mul, lf1_eval, eval_C]
        have h2 : mat r *ᵥ x = x - (vecMulVec a u) *ᵥ x := by rw [← hau, sub_mulVec, one_mulVec]; abel
        rw [h2, Pi.sub_apply, vecMulVec_mulVec]
        simp; ring
      exact ⟨p' * sb r (X i) + p * C (-a i), by rw [map_mul, mul_add, ← mul_assoc, ← hp, mul_left_comm, ← h1]; ring⟩

/-- the ideal of the invariants of positive degree -/
def posInv (W : Subgroup (GL (Fin n) ℂ)) : Set S := {p | IsInv W p ∧ ∃ m, 0 < m ∧ p.IsHomogeneous m}

noncomputable def II (W : Subgroup (GL (Fin n) ℂ)) : Ideal S := Ideal.span (posInv W)

theorem sb_II (w : W) {p : S} (hp : p ∈ II W) : sb w p ∈ II W := by
  refine Submodule.span_induction (p := fun p _ => sb w p ∈ II W) (fun p hp => ?_) ?_ (fun p q _ _ h1 h2 => ?_) (fun a p _ h => ?_) hp
  · rw [isInv_iff.mp hp.1]; exact Ideal.subset_span hp
  · rw [map_zero]; exact Ideal.zero_mem _
  · rw [map_add]; exact Ideal.add_mem _ h1 h2
  · rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ h

/-- **Chevalley's lemma**: `f0 g0 + ∑ f_i g_i = 0` with invariants `f`, `f0` not in the ideal of the `f_i` in the invariants, `g0` homogeneous: then `g0` is in the ideal of the invariants of positive degree -/
theorem chev (hfin : Finite W) (hgen : Subgroup.closure {r : W | IsRefl r} = ⊤) {ι : Type} (T : Finset ι) {f0 : S} {f : ι → S} (h0 : IsInv W f0) (hf : ∀ i, IsInv W (f i))
    (hn : ∀ b : ι → S, (∀ i, IsInv W (b i)) → f0 ≠ ∑ i ∈ T, f i * b i) :
    ∀ (m : ℕ) (g0 : S) (g : ι → S), g0.IsHomogeneous m → f0 * g0 + ∑ i ∈ T, f i * g i = 0 → g0 ∈ II W := by
  haveI := hfin
  haveI := Fintype.ofFinite W
  intro m
  induction m with
  | zero =>
    intro g0 g hg0 h
    have h1 := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hg0.totalDegree_le)
    obtain ⟨a, h1⟩ : ∃ a, g0 = C a := ⟨_, h1⟩
    by_cases ha : a = 0
    · rw [h1, ha, C_0]; exact Ideal.zero_mem _
    · exfalso
      have h2 := congrArg (avg (W := W)) h
      rw [map_add, map_sum, map_zero, avg_mul h0, h1, avg_of (IsInv.C a), Finset.sum_congr rfl fun i _ => avg_mul (hf i) (g i)] at h2
      refine hn (fun i => avg (W := W) (g i) * C (-a⁻¹)) (fun i => (avg_isInv _).mul (IsInv.C _)) ?_
      have h3 : (C a : S) * C a⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ ha, C_1]
      simp only [← mul_assoc]
      rw [← Finset.sum_mul, C_neg]
      linear_combination (C a⁻¹) * h2 - f0 * h3
  | succ m ih =>
    intro g0 g hg0 h
    have hstep : ∀ r : W, IsRefl r → sb r g0 - g0 ∈ II W := by
      intro r hr
      obtain ⟨u, hu, hq⟩ := refl_form hr
      choose q hq using hq
      have h1 : f0 * q g0 + ∑ i ∈ T, f i * q (g i) = 0 := by
        refine (mul_eq_zero.mp ?_).resolve_left (lf1_ne hu)
        have h2 := congrArg (sb r) h
        rw [map_add, map_sum, map_zero, map_mul, isInv_iff.mp h0, Finset.sum_congr rfl fun i _ => by rw [map_mul, isInv_iff.mp (hf i)]] at h2
        rw [mul_add, Finset.mul_sum, mul_left_comm, ← hq, Finset.sum_congr rfl fun i _ => by rw [mul_left_comm, ← hq, mul_sub], Finset.sum_sub_distrib]
        linear_combination h2 - h
      have h3 : (q g0).IsHomogeneous m := by
        have h4 : (lf1 u * q g0).IsHomogeneous (m + 1) := by rw [← hq]; exact (sb_hom r hg0).sub hg0
        have h5 := comp_of_hom h4 (m + 1)
        rw [if_pos rfl, comp_mul (lf1_hom u)] at h5
        have h6 := mul_left_cancel₀ (lf1_ne hu) h5
        rw [← h6]; exact hc_hom _ _ _
      rw [hq]; exact Ideal.mul_mem_left _ _ (ih _ _ h3 h1)
    have hall : ∀ w : W, sb w g0 - g0 ∈ II W := by
      intro w
      have hw : w ∈ Subgroup.closure {r : W | IsRefl r} := by rw [hgen]; trivial
      induction hw using Subgroup.closure_induction with
      | mem r hr => exact hstep r hr
      | one => rw [sb_one, sub_self]; exact Ideal.zero_mem _
      | mul a b _ _ ha hb =>
        have : sb (a * b) g0 - g0 = sb b (sb a g0 - g0) + (sb b g0 - g0) := by rw [map_sub, sb_mul]; ring
        rw [this]; exact Ideal.add_mem _ (sb_II b ha) hb
      | inv a _ ha =>
        have : sb a⁻¹ g0 - g0 = -sb a⁻¹ (sb a g0 - g0) := by rw [map_sub, sb_mul, mul_inv_cancel, sb_one]; ring
        rw [this]; exact (Ideal.neg_mem_iff _).mpr (sb_II _ ha)
    have h1 : avg (W := W) g0 ∈ II W := Ideal.subset_span ⟨avg_isInv _, m + 1, Nat.succ_pos _, avg_hom hg0⟩
    have h2 : g0 = avg (W := W) g0 - C (Fintype.card W : ℂ)⁻¹ * ∑ w : W, (sb w g0 - g0) := by
      have h3 : (C (Fintype.card W : ℂ)⁻¹ : S) * ((Fintype.card W : ℕ) : S) = 1 := by
        rw [← map_natCast (C : ℂ →+* S), ← C_mul, inv_mul_cancel₀ cardW, C_1]
      rw [avg_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      linear_combination -g0 * h3
    rw [h2]
    exact Ideal.sub_mem _ h1 (Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun w _ => hall w))

/-- the lemma for homogeneous `f` and each `g0` -/
theorem chev' (hfin : Finite W) (hgen : Subgroup.closure {r : W | IsRefl r} = ⊤) {ι : Type} (T : Finset ι) {f0 : S} {f : ι → S} {D0 : ℕ} {D : ι → ℕ} (h0 : IsInv W f0) (hf : ∀ i, IsInv W (f i))
    (hh0 : f0.IsHomogeneous D0) (hh : ∀ i, (f i).IsHomogeneous (D i))
    (hn : ∀ b : ι → S, (∀ i, IsInv W (b i)) → f0 ≠ ∑ i ∈ T, f i * b i) {g0 : S} {g : ι → S} (h : f0 * g0 + ∑ i ∈ T, f i * g i = 0) : g0 ∈ II W := by
  rw [← sum_homogeneousComponent g0]
  refine Ideal.sum_mem _ fun m _ => chev hfin hgen T h0 hf hn m _ (fun i => hc (D0 + m) (D i) (g i)) (homogeneousComponent_isHomogeneous _ _) ?_
  have h1 := congrArg (homogeneousComponent (D0 + m)) h
  rw [map_add, map_sum, map_zero, comp_mul hh0, Finset.sum_congr rfl fun i _ => comp_mul (hh i) (D0 + m) (g i)] at h1
  rwa [show hc (D0 + m) D0 g0 = homogeneousComponent m g0 by unfold hc; rw [if_pos (by omega), Nat.add_sub_cancel_left]] at h1

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

namespace ComplexParking

open NCL NCL.CRG

open NCL.Dat (grad hom_eval euler_eval grad_sub)

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

local notation "S" => MvPolynomial (Fin n) ℂ

/-- a finite minimal subset of `X` with the same span -/
theorem min_span {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [IsNoetherian R M] (X : Set M) :
    ∃ s : Finset M, (s : Set M) ⊆ X ∧ Submodule.span R (s : Set M) = Submodule.span R X ∧ ∀ x ∈ s, x ∉ Submodule.span R ((s : Set M) \ {x}) := by
  classical
  obtain ⟨s0, h1, h2⟩ := Submodule.fg_span_iff_fg_span_finset_subset X |>.mp (IsNoetherian.noetherian (Submodule.span R X))
  let P : ℕ → Prop := fun k => ∃ s : Finset M, s.card = k ∧ (s : Set M) ⊆ X ∧ Submodule.span R (s : Set M) = Submodule.span R X
  have hP : ∃ k, P k := ⟨_, s0, rfl, h1, h2.symm⟩
  obtain ⟨s, hs1, hs2, hs3⟩ := Nat.find_spec hP
  refine ⟨s, hs2, hs3, fun x hx hmem => ?_⟩
  have h3 : P (s.erase x).card := by
    refine ⟨s.erase x, rfl, fun y hy => hs2 (Finset.mem_of_mem_erase hy), ?_⟩
    rw [← hs3]
    refine le_antisymm (Submodule.span_mono (by simp)) (Submodule.span_le.mpr fun y hy => ?_)
    rw [Finset.coe_erase]
    by_cases hyx : y = x
    · rw [hyx]; exact hmem
    · exact Submodule.subset_span ⟨hy, hyx⟩
  have h4 := Nat.find_min' hP h3
  have h5 := Finset.card_erase_lt_of_mem hx
  omega

/-- **the rank bound**: a non-trivial relation between homogeneous equivariant vectors gives a relation with one coefficient 1 modulo the ideal of the invariants of positive degree -/
theorem rel_unit (hfin : Finite W) (hgen : Subgroup.closure {r : W | IsRefl r} = ⊤) {ι : Type} [Fintype ι] [DecidableEq ι] {u : ι → Fin n → S} {e : ι → ℕ}
    (hu : ∀ i k, (u i k).IsHomogeneous (e i)) (hE : ∀ w : W, ∃ A : Matrix (Fin n) (Fin n) ℂ, ∀ i x, (A *ᵥ fun k => eval (mat w *ᵥ x) (u i k)) = fun k => eval x (u i k))
    {H : ι → S} (hH : ∃ i, H i ≠ 0) (hrel : ∀ k, ∑ i, H i * u i k = 0) :
    ∃ i0, ∃ V : ι → S, ∀ k, u i0 k + ∑ j ∈ Finset.univ.erase i0, V j * u j k ∈ II W := by
  classical
  haveI := hfin
  haveI := Fintype.ofFinite W
  -- invariant coefficients
  obtain ⟨H1, hH1i, ⟨i1, hi1⟩, hrel1⟩ : ∃ H1 : ι → S, (∀ i, IsInv W (H1 i)) ∧ (∃ i, H1 i ≠ 0) ∧ ∀ k, ∑ i, H1 i * u i k = 0 := by
    obtain ⟨i1, hi1⟩ := hH
    let p : S := ∏ w ∈ Finset.univ.erase (1 : W), sb w (H i1)
    refine ⟨fun i => avg (W := W) (p * H i), fun i => avg_isInv _, ⟨i1, ?_⟩, fun k => ?_⟩
    · have h1 : p * H i1 = ∏ w : W, sb w (H i1) := by
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (1 : W)), sb_one]
      have h2 : IsInv W (p * H i1) := isInv_iff.mpr fun v => by
        rw [h1, map_prod]
        exact Fintype.prod_equiv (Equiv.mulRight v) _ _ fun w => sb_mul w v (H i1)
      beta_reduce; rw [avg_of h2, h1]
      refine Finset.prod_ne_zero_iff.mpr fun w _ h3 => hi1 ?_
      have := congrArg (sb w⁻¹) h3
      rwa [sb_mul, mul_inv_cancel, sb_one, map_zero] at this
    · have h1 : ∀ w : W, ∑ i, sb w (p * H i) * u i k = 0 := by
        intro w
        obtain ⟨A, hA⟩ := hE w
        refine pext fun x => ?_
        rw [map_zero, map_sum]
        have h2 : ∀ i, eval x (sb w (p * H i) * u i k) = (A *ᵥ (eval (mat w *ᵥ x) (p * H i) • fun k => eval (mat w *ᵥ x) (u i k))) k := fun i => by
          rw [mulVec_smul, hA, map_mul, eval_sb]; rfl
        simp only [h2]
        rw [← Finset.sum_apply, ← mulVec_sum]
        have h3 : ∑ i, (eval (mat w *ᵥ x) (p * H i) • fun k => eval (mat w *ᵥ x) (u i k)) = 0 := by
          funext k'
          rw [Finset.sum_apply]
          have h4 := congrArg (eval (mat w *ᵥ x)) (hrel k')
          rw [map_sum, map_zero] at h4
          have h5 : ∑ i, eval (mat w *ᵥ x) p * eval (mat w *ᵥ x) (H i * u i k') = 0 := by rw [← Finset.mul_sum, h4, mul_zero]
          refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h5
          rw [Pi.smul_apply, smul_eq_mul, map_mul, map_mul, mul_assoc]
        rw [h3, mulVec_zero]; rfl
      have h6 : ∑ i, avg (W := W) (p * H i) * u i k = C (Fintype.card W : ℂ)⁻¹ * ∑ w : W, ∑ i, sb w (p * H i) * u i k := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [avg_apply, mul_assoc, Finset.sum_mul]
      rw [h6, Finset.sum_eq_zero fun w _ => h1 w, mul_zero]
  -- homogeneous coefficients
  obtain ⟨m, hm⟩ : ∃ m, homogeneousComponent m (H1 i1) ≠ 0 := by
    by_contra h; push Not at h
    exact hi1 (by rw [← sum_homogeneousComponent (H1 i1)]; exact Finset.sum_eq_zero fun i _ => h i)
  let D := e i1 + m
  let H2 : ι → S := fun i => hc D (e i) (H1 i)
  have hH2i : ∀ i, IsInv W (H2 i) := fun i => (hH1i i).hc _ _
  have hH2h : ∀ i, (H2 i).IsHomogeneous (D - e i) := fun i => hc_hom _ _ _
  have hH20 : H2 i1 ≠ 0 := by
    change hc D (e i1) (H1 i1) ≠ 0
    unfold hc; rw [if_pos (by omega), show D - e i1 = m by omega]; exact hm
  have hrel2 : ∀ k, ∑ i, H2 i * u i k = 0 := fun k => by
    have h1 := congrArg (homogeneousComponent D) (hrel1 k)
    rw [map_sum, map_zero] at h1
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h1
    rw [mul_comm (H1 i), comp_mul (hu i k), mul_comm]
  -- a minimal generating subset of the ideal of the coefficients in the invariants
  let Q : Finset ι → Prop := fun T => ∀ j, ∃ b : ι → S, (∀ i, IsInv W (b i)) ∧ H2 j = ∑ i ∈ T, H2 i * b i
  have hQ : ∃ k, ∃ T, T.card = k ∧ Q T := ⟨_, Finset.univ, rfl, fun j => ⟨Pi.single j 1, fun i => by
    by_cases h : i = j
    · subst h; rw [Pi.single_eq_same, ← C_1]; exact IsInv.C 1
    · rw [Pi.single_eq_of_ne h]; exact IsInv.zero, by
    rw [Finset.sum_eq_single j]
    · rw [Pi.single_eq_same, mul_one]
    · intro i _ hi; rw [Pi.single_eq_of_ne hi, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h⟩⟩
  obtain ⟨T, hT1, hT2⟩ := Nat.find_spec hQ
  have hTne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    obtain ⟨b, -, hb⟩ := hT2 i1
    rw [h, Finset.sum_empty] at hb; exact hH20 hb
  obtain ⟨i0, hi0⟩ := hTne
  have hnot : ∀ b : ι → S, (∀ i, IsInv W (b i)) → H2 i0 ≠ ∑ i ∈ T.erase i0, H2 i * b i := by
    intro b hb h
    have h1 : Q (T.erase i0) := by
      intro j
      obtain ⟨b', hb', h2⟩ := hT2 j
      refine ⟨fun i => b' i + b i * b' i0, fun i => (hb' i).add ((hb i).mul (hb' i0)), ?_⟩
      rw [h2, ← Finset.add_sum_erase _ _ hi0, h, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h3 := Nat.find_min' hQ ⟨_, rfl, h1⟩
    have h4 := Finset.card_erase_lt_of_mem hi0
    omega
  choose b hb hbe using hT2
  let b' : ι → ι → S := fun j => if j ∈ T then Pi.single j 1 else b j
  have hb'e : ∀ j, H2 j = ∑ i ∈ T, H2 i * b' j i := by
    intro j
    by_cases hj : j ∈ T
    · simp only [b', if_pos hj]
      rw [Finset.sum_eq_single j]
      · rw [Pi.single_eq_same, mul_one]
      · intro i _ hi; rw [Pi.single_eq_of_ne hi, mul_zero]
      · intro h; exact absurd hj h
    · simp only [b', if_neg hj]; exact hbe j
  refine ⟨i0, fun j => b' j i0, fun k => ?_⟩
  have h1 : H2 i0 * (∑ j, b' j i0 * u j k) + ∑ i ∈ T.erase i0, H2 i * (∑ j, b' j i * u j k) = 0 := by
    rw [Finset.add_sum_erase T (fun i => H2 i * ∑ j, b' j i * u j k) hi0, ← hrel2 k]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_rhs => rw [hb'e j]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 := chev' hfin hgen (T.erase i0) (hH2i i0) hH2i (hH2h i0) hH2h hnot h1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at h2
  have h3 : b' i0 i0 = 1 := by simp only [b', if_pos hi0, Pi.single_eq_same]
  rwa [h3, one_mul] at h2

/-- more than `n` vectors of length `n` over the polynomial ring have a relation -/
theorem exists_rel {ι : Type} [Fintype ι] (hc : n < Fintype.card ι) (u : ι → Fin n → S) : ∃ H : ι → S, (∃ i, H i ≠ 0) ∧ ∀ k, ∑ i, H i * u i k = 0 := by
  classical
  have h1 : ¬ LinearIndependent S u := fun h => by
    have := h.fintype_card_le_finrank
    rw [finrank_fintype_fun_eq_card, Fintype.card_fin] at this; omega
  rw [Fintype.not_linearIndependent_iff] at h1
  obtain ⟨H, h2, h3⟩ := h1
  refine ⟨H, h3, fun k => ?_⟩
  have := congrFun h2 k
  rw [Finset.sum_apply] at this; exact this

theorem mem_span_family {ι : Type} [Fintype ι] {M : Type} [AddCommGroup M] [Module S M] {f : ι → M} {x : M} (h : x ∈ Submodule.span S (Set.range f)) : ∃ c : ι → S, x = ∑ i, c i • f i := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp h
  exact ⟨c, hc.symm⟩

/-- **Basic invariants exist** for a finite group generated by reflections -/
theorem exists_basicInv (hfin : Finite W) (hgen : Subgroup.closure {r : W | IsRefl r} = ⊤) :
    ∃ (f : Fin n → S) (d : Fin n → ℕ), BasicInv W f d ∧ (∀ i, f i ≠ 0 → 0 < d i) ∧ II W = Ideal.span (Set.range f) := by
  classical
  haveI := hfin
  haveI := Fintype.ofFinite W
  obtain ⟨s, hsX, hsp, hmin⟩ := min_span (R := S) (posInv W)
  have hdeg : ∀ i : s, ∃ m, 0 < m ∧ (i : S).IsHomogeneous m := fun i => (hsX i.2).2
  choose d hd0 hd using hdeg
  have hinv : ∀ i : s, IsInv W (i : S) := fun i => (hsX i.2).1
  have hrange : Set.range (Subtype.val : s → S) = (s : Set S) := Subtype.range_coe
  have hII : II W = Submodule.span S (Set.range (Subtype.val : s → S)) := by rw [hrange, hsp]; rfl
  -- at most `n` elements
  have hcard : Fintype.card s ≤ n := by
    by_contra hlt
    obtain ⟨H, hH, hrel⟩ := exists_rel (by omega : n < Fintype.card s) fun (i : s) k => pderiv k (i : S)
    obtain ⟨i0, V, hV⟩ := rel_unit hfin hgen (u := fun (i : s) k => pderiv k (i : S)) (e := fun i => d i - 1) (fun i k => (hd i).pderiv) (fun w => ⟨(mat w)ᵀ, fun i x => by
      have h1 := grad_sub (mat w) (i : S) x
      have h2 : NCL.sub (mat w) (i : S) = i := isInv_iff.mp (hinv i) w
      rw [h2] at h1; exact h1.symm⟩) hH hrel
    have h1 : ∀ k, ∃ c : s → S, pderiv k (i0 : S) + ∑ j ∈ Finset.univ.erase i0, V j * pderiv k (j : S) = ∑ l, c l * (l : S) := fun k => by
      obtain ⟨c, hcc⟩ := mem_span_family (f := (Subtype.val : s → S)) (by rw [← hII]; exact hV k)
      exact ⟨c, hcc⟩
    choose c hcc using h1
    have heul : ∀ i : s, ∑ k, X k * pderiv k (i : S) = C (d i : ℂ) * (i : S) := fun i => pext fun x => by
      rw [map_mul, eval_C, ← euler_eval (hd i) x, map_sum]
      simp [dotProduct, grad]
    have h2 : C (d i0 : ℂ) * (i0 : S) + ∑ j ∈ Finset.univ.erase i0, V j * (C (d j : ℂ) * (j : S)) = ∑ l : s, (l : S) * ∑ k, X k * c k l := by
      calc _ = ∑ k, X k * (pderiv k (i0 : S) + ∑ j ∈ Finset.univ.erase i0, V j * pderiv k (j : S)) := by
            simp only [mul_add, Finset.sum_add_distrib, heul, Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← heul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
        _ = _ := by
            simp only [hcc, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
    have h3 := congrArg (homogeneousComponent (d i0)) h2
    have h30 : homogeneousComponent (d i0) (C (d i0 : ℂ) * (i0 : S)) = C (d i0 : ℂ) * (i0 : S) := by
      have h4 : (C (d i0 : ℂ) * (i0 : S)).IsHomogeneous (d i0) := by simpa using (isHomogeneous_C (Fin n) (d i0 : ℂ)).mul (hd i0)
      rw [comp_of_hom h4, if_pos rfl]
    rw [map_add, map_sum, map_sum, h30, Finset.sum_congr rfl fun j _ => by rw [show V j * (C (d j : ℂ) * (j : S)) = (j : S) * (V j * C (d j : ℂ)) by ring, comp_mul (hd j)],
      Finset.sum_congr rfl fun l _ => comp_mul (hd l) (d i0) _, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at h3
    have h5 : hc (d i0) (d i0) (∑ k, X k * c k i0) = 0 := by
      unfold ComplexParking.hc
      rw [if_pos le_rfl, Nat.sub_self, homogeneousComponent_zero, show ∀ p : S, p.coeff 0 = eval 0 p from fun p => by rw [eval_zero, constantCoeff_eq], map_sum]
      simp
    rw [h5, mul_zero, zero_add] at h3
    refine hmin i0 i0.2 ?_
    have h6 : (i0 : S) = C (d i0 : ℂ)⁻¹ * (∑ l ∈ Finset.univ.erase i0, (l : S) * hc (d i0) (d l) (∑ k, X k * c k l) - ∑ j ∈ Finset.univ.erase i0, (j : S) * hc (d i0) (d j) (V j * C (d j : ℂ))) := by
      rw [← h3, add_sub_cancel_right, ← mul_assoc, ← C_mul, inv_mul_cancel₀ (by exact_mod_cast (hd0 i0).ne'), C_1, one_mul]
    have h7 : ∀ g : s → S, ∑ l ∈ Finset.univ.erase i0, (l : S) * g l ∈ Submodule.span S ((s : Set S) \ {(i0 : S)}) := fun g =>
      Submodule.sum_mem _ fun l hl => by
        rw [mul_comm]
        exact Submodule.smul_mem _ (g l) (Submodule.subset_span ⟨l.2, fun h => (Finset.mem_erase.mp hl).1 (Subtype.ext h)⟩)
    have h8 := Submodule.smul_mem _ (C (d i0 : ℂ)⁻¹) (Submodule.sub_mem _ (h7 fun l => ComplexParking.hc (d i0) (d l) (∑ k, X k * c k l)) (h7 fun j => ComplexParking.hc (d i0) (d j) (V j * C (d j : ℂ))))
    rw [smul_eq_mul, ← h6] at h8; exact h8
  -- pad with zeros
  obtain ⟨φ⟩ : Nonempty (s ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hcard)
  let F : Fin n → S := fun i => if h : ∃ j, φ j = i then (h.choose : S) else 0
  let e : Fin n → ℕ := fun i => if h : ∃ j, φ j = i then d h.choose else 0
  have hφ : ∀ j : s, F (φ j) = j ∧ e (φ j) = d j := by
    intro j
    have h : ∃ j', φ j' = φ j := ⟨j, rfl⟩
    have h1 : h.choose = j := φ.injective h.choose_spec
    exact ⟨by simp only [F]; rw [dif_pos h, h1], by simp only [e]; rw [dif_pos h, h1]⟩
  have hFcase : ∀ i, (∃ j : s, φ j = i ∧ F i = j ∧ e i = d j) ∨ F i = 0 := by
    intro i
    by_cases h : ∃ j, φ j = i
    · obtain ⟨j, rfl⟩ := h; exact Or.inl ⟨j, rfl, hφ j⟩
    · exact Or.inr (by simp only [F, dif_neg h])
  have hspan : II W = Ideal.span (Set.range F) := by
    rw [hII]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨j, rfl⟩; exact Ideal.subset_span ⟨φ j, (hφ j).1⟩
    · rintro _ ⟨i, rfl⟩
      rcases hFcase i with ⟨j, -, h, -⟩ | h
      · rw [h]; exact Submodule.subset_span ⟨j, rfl⟩
      · rw [h]; exact Submodule.zero_mem _
  refine ⟨F, e, ⟨fun i => ?_, fun i => ?_, ?_⟩, fun i hi => ?_, hspan⟩
  · rcases hFcase i with ⟨j, -, h, h'⟩ | h
    · rw [h, h']; exact hd j
    · rw [h]; exact isHomogeneous_zero _ _ _
  · rcases hFcase i with ⟨j, -, h, -⟩ | h
    · rw [h]; exact hinv j
    · rw [h]; exact IsInv.zero
  · -- generation
    have hhom : ∀ m, ∀ p : S, IsInv W p → p.IsHomogeneous m → ∃ q : S, p = aeval F q := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro p hp hpm
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · have h1 := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hpm.totalDegree_le)
          exact ⟨C (p.coeff 0), by rw [aeval_C, algebraMap_eq]; exact h1⟩
        · have h1 : p ∈ II W := Ideal.subset_span ⟨hp, m, hm, hpm⟩
          rw [hII] at h1
          obtain ⟨c, hcc⟩ := mem_span_family h1
          have h2 := congrArg (avg (W := W)) hcc
          rw [avg_of hp, map_sum] at h2
          have h3 : p = ∑ i : s, (i : S) * hc m (d i) (avg (W := W) (c i)) := by
            have h4 := congrArg (homogeneousComponent m) h2
            rw [comp_of_hom hpm, if_pos rfl, map_sum] at h4
            rw [h4]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [smul_eq_mul, mul_comm, avg_mul (hinv i), comp_mul (hd i)]
          have h5 : ∀ i : s, ∃ q : S, (i : S) * hc m (d i) (avg (W := W) (c i)) = aeval F q := by
            intro i
            by_cases h6 : d i ≤ m
            · obtain ⟨q, hq⟩ := ih (m - d i) (by have := hd0 i; omega) _ ((avg_isInv (c i)).hc m (d i)) (hc_hom _ _ _)
              exact ⟨X (φ i) * q, by rw [map_mul, aeval_X, (hφ i).1, ← hq]⟩
            · exact ⟨0, by unfold ComplexParking.hc; rw [if_neg h6, mul_zero, map_zero]⟩
          choose q hq using h5
          exact ⟨∑ i, q i, by rw [map_sum, h3]; exact Finset.sum_congr rfl fun i _ => hq i⟩
    intro p hp
    choose q hq using fun m => hhom m (homogeneousComponent m p) (IsInv.comp hp m) (homogeneousComponent_isHomogeneous _ _)
    exact ⟨∑ m ∈ Finset.range (p.totalDegree + 1), q m, by
      rw [map_sum]; conv_lhs => rw [← sum_homogeneousComponent p]
      exact Finset.sum_congr rfl fun m _ => hq m⟩
  · rcases hFcase i with ⟨j, -, h, h'⟩ | h
    · rw [h']; exact hd0 j
    · exact absurd h hi

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

namespace ComplexParking

open NCL NCL.CRG

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

local notation "S" => MvPolynomial (Fin n) ℂ

theorem isEquiv_iff {F : Fin n → S} : IsEquiv W F ↔ ∀ (w : W) k, sb w (F k) = ∑ s, C (mat w k s) * F s := by
  constructor
  · intro h w k; refine pext fun x => ?_
    rw [eval_sb]; refine (congrFun (h w x) k).trans ?_
    simp [mulVec, dotProduct]
  · intro h w x; funext k
    rw [← eval_sb, h]; simp [mulVec, dotProduct]

theorem IsEquiv.comp {F : Fin n → S} (hF : IsEquiv W F) (m : ℕ) : IsEquiv W fun k => homogeneousComponent m (F k) :=
  isEquiv_iff.mpr fun w k => by
    rw [← comp_sb, isEquiv_iff.mp hF, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [comp_mul (isHomogeneous_C (Fin n) (mat w k s))]; unfold hc; rw [if_pos (Nat.zero_le _), Nat.sub_zero]

theorem IsEquiv.hc {F : Fin n → S} (hF : IsEquiv W F) (m d : ℕ) : IsEquiv W fun k => hc m d (F k) := by
  unfold ComplexParking.hc
  by_cases h : d ≤ m
  · simp only [if_pos h]; exact hF.comp _
  · simp only [if_neg h]; intro w x; funext k; simp [mulVec, dotProduct]

section

variable [Fintype W]

/-- the average of a vector field -/
noncomputable def avgV (W : Subgroup (GL (Fin n) ℂ)) [Fintype W] (F : Fin n → S) (k : Fin n) : S := C (Fintype.card W : ℂ)⁻¹ * ∑ w : W, ∑ s, C (mat w⁻¹ k s) * sb w (F s)

theorem mat_mul_apply (w u : W) (k s : Fin n) : mat (w * u) k s = ∑ t, mat w k t * mat u t s := by
  rw [ComplexParking.mat_mul, Matrix.mul_apply]

theorem avgV_equiv (F : Fin n → S) : IsEquiv W (avgV W F) := isEquiv_iff.mpr fun u k => by
  simp only [avgV]
  rw [map_mul, sb_C, map_sum]
  simp only [mul_left_comm (C (mat u k _)) (C (Fintype.card W : ℂ)⁻¹)]
  rw [← Finset.mul_sum]
  refine congrArg (C (Fintype.card W : ℂ)⁻¹ * ·) ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv (Equiv.mulRight u) _ _ fun w => ?_
  rw [Equiv.coe_mulRight, map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, sb_C, sb_mul]
  simp only [← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  simp only [← C_mul]
  rw [← map_sum, ← mat_mul_apply]
  congr 3; group

theorem avgV_of {F : Fin n → S} (hF : IsEquiv W F) : avgV W F = F := by
  funext k
  have h1 : ∀ w : W, ∑ s, C (mat w⁻¹ k s) * sb w (F s) = F k := by
    intro w
    simp only [isEquiv_iff.mp hF, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_eq_single k]
    · simp only [← mul_assoc, ← C_mul]
      rw [← Finset.sum_mul, ← map_sum, ← mat_mul_apply, inv_mul_cancel, mat_one, one_apply_eq, C_1, one_mul]
    · intro t _ ht
      simp only [← mul_assoc, ← C_mul]
      rw [← Finset.sum_mul, ← map_sum, ← mat_mul_apply, inv_mul_cancel, mat_one, one_apply_ne (Ne.symm ht), C_0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [avgV, Finset.sum_congr rfl fun w _ => h1 w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, ← map_natCast (C : ℂ →+* S), ← C_mul, inv_mul_cancel₀ cardW, C_1, one_mul]

theorem avgV_add (F G : Fin n → S) (k : Fin n) : avgV W (fun k => F k + G k) k = avgV W F k + avgV W G k := by
  simp only [avgV, map_add, mul_add, Finset.sum_add_distrib]

theorem avgV_sum {ι : Type} (T : Finset ι) (F : ι → Fin n → S) (k : Fin n) : avgV W (fun k => ∑ i ∈ T, F i k) k = ∑ i ∈ T, avgV W (F i) k := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [avgV]
  | insert a T ha ih =>
    simp only [Finset.sum_insert ha]
    rw [avgV_add (W := W) (F a) (fun k => ∑ i ∈ T, F i k), ih]

theorem avgV_inv {f : S} (hf : IsInv W f) (F : Fin n → S) (k : Fin n) : avgV W (fun k => f * F k) k = f * avgV W F k := by
  simp only [avgV, map_mul, isInv_iff.mp hf]
  rw [mul_left_comm]
  refine congrArg (C (Fintype.card W : ℂ)⁻¹ * ·) ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun s _ => by ring

theorem avgV_field (p : S) {F : Fin n → S} (hF : IsEquiv W F) (k : Fin n) : avgV W (fun k => p * F k) k = avg (W := W) p * F k := by
  have h1 : ∀ w : W, ∑ s, C (mat w⁻¹ k s) * sb w (F s) = F k := by
    intro w
    simp only [isEquiv_iff.mp hF, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_eq_single k]
    · simp only [← mul_assoc, ← C_mul]
      rw [← Finset.sum_mul, ← map_sum, ← mat_mul_apply, inv_mul_cancel, mat_one, one_apply_eq, C_1, one_mul]
    · intro t _ ht
      simp only [← mul_assoc, ← C_mul]
      rw [← Finset.sum_mul, ← map_sum, ← mat_mul_apply, inv_mul_cancel, mat_one, one_apply_ne (Ne.symm ht), C_0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [avgV, avg_apply, map_mul]
  rw [mul_assoc, Finset.sum_mul]
  refine congrArg (C (Fintype.card W : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun w _ => ?_)
  rw [← h1 w, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

end

/-- **Basic equivariant fields exist** for a finite irreducible group that is generated by reflections -/
theorem exists_basicFields (hW : IsFinIrr W) (hgen : Subgroup.closure {r : W | IsRefl r} = ⊤) {f : Fin n → S} {d : Fin n → ℕ}
    (hf : BasicInv W f d) (hpos : ∀ i, f i ≠ 0 → 0 < d i) (hII : II W = Ideal.span (Set.range f)) :
    ∃ (θ : Fin n → Fin n → S) (ds : Fin n → ℕ), BasicFields W f θ ds := by
  classical
  have hfin := hW.finite
  haveI := hfin
  haveI := Fintype.ofFinite W
  -- no constant equivariant field
  have hconst : ∀ F : Fin n → S, IsEquiv W F → ∀ k, homogeneousComponent 0 (F k) = 0 := by
    intro F hF
    let a : Fin n → ℂ := fun k => (F k).coeff 0
    have h1 : ∀ k, homogeneousComponent 0 (F k) = C (a k) := fun k => homogeneousComponent_zero _
    have h2 : ∀ w : W, mat w *ᵥ a = a := by
      intro w
      have h3 := hF.comp 0 w 0
      simp only [h1, eval_C] at h3; exact h3.symm
    have h4 : a = 0 := by
      by_contra ha
      obtain ⟨w0, hw0⟩ := hW.nontriv
      rcases hW.irr (Submodule.span ℂ {a}) (fun w x hx => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
        rw [mulVec_smul, h2]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a)) with h | h
      · exact ha (Submodule.span_singleton_eq_bot.mp h)
      · refine hw0 (mat_ext fun x => ?_)
        have hx : x ∈ Submodule.span ℂ {a} := by rw [h]; trivial
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
        rw [mulVec_smul, h2]
    intro k; rw [h1, h4]; simp
  let X : Set (Fin n → S) := {F | IsEquiv W F ∧ ∃ m, ∀ k, (F k).IsHomogeneous (m + 1)}
  obtain ⟨s, hsX, hsp, hmin⟩ := min_span (R := S) X
  have hdeg : ∀ i : s, ∃ m, ∀ k, ((i : Fin n → S) k).IsHomogeneous (m + 1) := fun i => (hsX i.2).2
  choose e he using hdeg
  have heq : ∀ i : s, IsEquiv W (i : Fin n → S) := fun i => (hsX i.2).1
  have hrange : Set.range (Subtype.val : s → (Fin n → S)) = (s : Set (Fin n → S)) := Subtype.range_coe
  -- each equivariant field is in the span
  have hall : ∀ F, IsEquiv W F → ∃ c : s → S, ∀ k, F k = ∑ i, c i * (i : Fin n → S) k := by
    intro F hF
    have h1 : F ∈ Submodule.span S X := by
      obtain ⟨M, hM⟩ : ∃ M, ∀ k, (F k).totalDegree < M := ⟨(Finset.univ.sup fun k => (F k).totalDegree) + 1, fun k => Nat.lt_succ_of_le (Finset.le_sup (f := fun k => (F k).totalDegree) (Finset.mem_univ k))⟩
      have h2 : F = ∑ m ∈ Finset.range M, fun k => homogeneousComponent (m + 1) (F k) := by
        funext k
        rw [Finset.sum_apply]
        have h3 : F k = ∑ m ∈ Finset.range (M + 1), homogeneousComponent m (F k) := by
          conv_lhs => rw [← sum_homogeneousComponent (F k)]
          refine Finset.sum_subset (Finset.range_subset_range.mpr (by have := hM k; omega)) fun m _ hm => homogeneousComponent_eq_zero _ _ ?_
          rw [Finset.mem_range] at hm; omega
        rw [Finset.sum_range_succ', hconst F hF, add_zero] at h3
        exact h3
      rw [h2]
      exact Submodule.sum_mem _ fun m _ => Submodule.subset_span ⟨hF.comp (m + 1), m, fun k => homogeneousComponent_isHomogeneous _ _⟩
    rw [← hsp, ← hrange] at h1
    obtain ⟨c, hcc⟩ := mem_span_family h1
    exact ⟨c, fun k => by rw [hcc, Finset.sum_apply]; rfl⟩
  -- at most `n` elements
  have hcard : Fintype.card s ≤ n := by
    by_contra hlt
    obtain ⟨H, hH, hrel⟩ := exists_rel (by omega : n < Fintype.card s) fun (i : s) => (i : Fin n → S)
    obtain ⟨i0, V, hV⟩ := rel_unit hfin hgen (u := fun (i : s) => (i : Fin n → S)) (e := fun i => e i + 1) he (fun w => ⟨mat w⁻¹, fun i x => by
      have h1 := heq i w x
      change mat w⁻¹ *ᵥ (fun k => eval (mat w *ᵥ x) ((i : Fin n → S) k)) = _
      rw [h1, ← mat_mulVec, inv_mul_cancel]
      change (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ _ = _
      rw [one_mulVec]⟩) hH hrel
    have h1 : ∀ k, ∃ c : Fin n → S, (i0 : Fin n → S) k + ∑ j ∈ Finset.univ.erase i0, V j * (j : Fin n → S) k = ∑ l, c l * f l := fun k => by
      obtain ⟨c, hcc⟩ := mem_span_family (f := f) (show (i0 : Fin n → S) k + ∑ j ∈ Finset.univ.erase i0, V j * (j : Fin n → S) k ∈ Submodule.span S (Set.range f) from (hII ▸ hV k : _ ∈ Ideal.span (Set.range f)))
      exact ⟨c, hcc⟩
    choose c hcc using h1
    have h2 : ∀ k, (i0 : Fin n → S) k + ∑ j ∈ Finset.univ.erase i0, avg (W := W) (V j) * (j : Fin n → S) k = ∑ l, f l * avgV W (fun k => c k l) k := by
      intro k
      have h3 := congrArg (fun G : Fin n → S => avgV W G k) (funext hcc)
      beta_reduce at h3
      rw [avgV_add (W := W) (fun k => (i0 : Fin n → S) k) (fun k => ∑ j ∈ Finset.univ.erase i0, V j * (j : Fin n → S) k), avgV_sum, avgV_sum, avgV_of (heq i0)] at h3
      rw [Finset.sum_congr rfl fun j _ => (avgV_field (V j) (heq j) k).symm, h3]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← avgV_inv (hf.inv l)]
      congr 1; funext k'; ring
    have h4 : ∀ k, (i0 : Fin n → S) k + ∑ j ∈ Finset.univ.erase i0, hc (e i0 + 1) (e j + 1) (avg (W := W) (V j)) * (j : Fin n → S) k
        = ∑ l, f l * hc (e i0 + 1) (d l) (avgV W (fun k => c k l) k) := by
      intro k
      have h5 := congrArg (homogeneousComponent (e i0 + 1)) (h2 k)
      rw [map_add, map_sum, map_sum, comp_of_hom (he i0 k), if_pos rfl, Finset.sum_congr rfl fun l _ => comp_mul (hf.hom l) (e i0 + 1) _] at h5
      rw [← h5]; congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm (avg (W := W) (V j)), comp_mul (he j k), mul_comm]

    have h6 : ∀ l, ∃ g : s → S, g i0 = 0 ∧ ∀ k, f l * hc (e i0 + 1) (d l) (avgV W (fun k => c k l) k) = ∑ i, g i * (i : Fin n → S) k := by
      intro l
      by_cases hl : f l = 0
      · exact ⟨0, rfl, fun k => by rw [hl]; simp⟩
      by_cases hdl : d l ≤ e i0 + 1
      · have hG : IsEquiv W fun k => hc (e i0 + 1) (d l) (avgV W (fun k => c k l) k) := (avgV_equiv _).hc _ _
        obtain ⟨g, hg⟩ := hall _ hG
        refine ⟨fun i => f l * hc (e i0 + 1 - d l) (e i + 1) (g i), ?_, fun k => ?_⟩
        · have := hpos l hl
          beta_reduce; unfold ComplexParking.hc; rw [if_neg (by omega), mul_zero]
        · have h7 := congrArg (homogeneousComponent (e i0 + 1 - d l)) (hg k)
          rw [comp_of_hom (hc_hom _ _ _), if_pos rfl, map_sum] at h7
          rw [h7, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_comm (g i), comp_mul (he i k)]; ring
      · exact ⟨0, rfl, fun k => by unfold ComplexParking.hc; rw [if_neg hdl]; simp⟩
    choose g hg0 hg using h6
    refine hmin i0 i0.2 ?_
    have h8 : (i0 : Fin n → S) = ∑ j ∈ Finset.univ.erase i0, ((∑ l, g l j) - hc (e i0 + 1) (e j + 1) (avg (W := W) (V j))) • (j : Fin n → S) := by
      funext k
      rw [Finset.sum_apply]
      have h9 := h4 k
      rw [Finset.sum_congr rfl fun l _ => hg l k, Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at h9
      simp only [hg0, zero_mul, Finset.sum_const_zero, zero_add] at h9
      rw [eq_sub_of_add_eq h9, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_mul]
    have h10 : ∑ j ∈ Finset.univ.erase i0, ((∑ l, g l j) - hc (e i0 + 1) (e j + 1) (avg (W := W) (V j))) • (j : Fin n → S) ∈ Submodule.span S ((s : Set (Fin n → S)) \ {(i0 : Fin n → S)}) :=
      Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.2, fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h)⟩)
    rw [← h8] at h10; exact h10
  -- pad with zeros
  obtain ⟨φ⟩ : Nonempty (s ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hcard)
  let F : Fin n → Fin n → S := fun i => if h : ∃ j, φ j = i then (h.choose : Fin n → S) else 0
  let ds : Fin n → ℕ := fun i => if h : ∃ j, φ j = i then e h.choose else 0
  have hφ : ∀ j : s, F (φ j) = j ∧ ds (φ j) = e j := by
    intro j
    have h : ∃ j', φ j' = φ j := ⟨j, rfl⟩
    have h1 : h.choose = j := φ.injective h.choose_spec
    exact ⟨by simp only [F]; rw [dif_pos h, h1], by simp only [ds]; rw [dif_pos h, h1]⟩
  have hFcase : ∀ i, (∃ j : s, φ j = i ∧ F i = j ∧ ds i = e j) ∨ ((¬ ∃ j, φ j = i) ∧ F i = 0) := by
    intro i
    by_cases h : ∃ j, φ j = i
    · obtain ⟨j, rfl⟩ := h; exact Or.inl ⟨j, rfl, hφ j⟩
    · exact Or.inr ⟨h, by simp only [F, dif_neg h]⟩
  refine ⟨F, ds, fun i k => ?_, fun i => ?_, fun G hG => ?_⟩
  · rcases hFcase i with ⟨j, -, h, h'⟩ | ⟨-, h⟩
    · rw [h, h']; exact he j k
    · rw [h]; exact isHomogeneous_zero _ _ _
  · rcases hFcase i with ⟨j, -, h, -⟩ | ⟨-, h⟩
    · rw [h]; exact heq j
    · rw [h]; intro w x; funext k; simp [mulVec, dotProduct]
  · obtain ⟨c, hcc⟩ := hall G hG
    choose q hq using fun i => hf.gen (avg (W := W) (c i)) (avg_isInv (c i))
    have h1 : ∀ k, G k = ∑ i : s, aeval f (q i) * (i : Fin n → S) k := by
      intro k
      have h3 := congrArg (fun G : Fin n → S => avgV W G k) (funext hcc)
      beta_reduce at h3
      rw [avgV_sum, avgV_of hG] at h3
      rw [h3]
      exact Finset.sum_congr rfl fun i _ => by rw [avgV_field (c i) (heq i) k, hq]
    refine ⟨fun i => if h : ∃ j, φ j = i then q h.choose else 0, fun k => ?_⟩
    rw [h1 k]
    refine Finset.sum_of_injOn φ φ.injective.injOn (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (fun i _ hi => ?_) (fun j _ => ?_)
    · have h2 : ¬ ∃ j, φ j = i := fun ⟨j, hj⟩ => hi ⟨j, Finset.mem_coe.mpr (Finset.mem_univ _), hj⟩
      beta_reduce; rw [dif_neg h2, map_zero, zero_mul]
    · have h : ∃ j', φ j' = φ j := ⟨j, rfl⟩
      have h2 : h.choose = j := φ.injective h.choose_spec
      beta_reduce; rw [dif_pos h, h2, (hφ j).1]

/-- **basic invariants and basic fields exist** for each finite irreducible group that is generated by reflections -/
theorem exists_basic (hW : IsFinIrr W) (hgen : Subgroup.closure {r : W | IsRefl r} = ⊤) :
    ∃ (f : Fin n → S) (d : Fin n → ℕ) (θ : Fin n → Fin n → S) (ds : Fin n → ℕ), BasicInv W f d ∧ BasicFields W f θ ds := by
  obtain ⟨f, d, hf, h1, h2⟩ := exists_basicInv hW.finite hgen
  obtain ⟨θ, ds, hθ⟩ := exists_basicFields hW hgen hf h1 h2
  exact ⟨f, d, θ, ds, hf, hθ⟩

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Filter Topology

namespace ComplexParking

open NCL NCL.CRG

open NCL.Dat (grad hom_eval)

variable {n : ℕ}

local notation "S" => MvPolynomial (Fin n) ℂ

/-- the invariants separate the orbits -/
theorem orbit_inv {W : Subgroup (GL (Fin n) ℂ)} (hfin : Finite W) {f : Fin n → S} {d : Fin n → ℕ} (hf : BasicInv W f d) {x x' : Fin n → ℂ} (h : ∀ i, eval x (f i) = eval x' (f i)) :
    ∃ w : W, mat w *ᵥ x = x' := by
  classical
  haveI := hfin
  haveI := Fintype.ofFinite W
  by_contra hne
  push Not at hne
  let Z := (Finset.univ.image fun w : W => mat w *ᵥ x) ∪ (Finset.univ.image fun w : W => mat w *ᵥ x')
  obtain ⟨g, hg⟩ := NCBez.interp' Z (fun z => if z ∈ Finset.univ.image (fun w : W => mat w *ᵥ x) then (1 : ℂ) else 0)
  obtain ⟨q, hq⟩ := hf.gen (avg (W := W) g) (avg_isInv g)
  have h1 : eval x (avg (W := W) g) = 1 := by
    rw [avg_apply, map_mul, eval_C, map_sum]
    have h2 : ∀ w : W, eval x (sb w g) = 1 := fun w => by
      have hm : mat w *ᵥ x ∈ Finset.univ.image (fun w : W => mat w *ᵥ x) := Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩
      rw [eval_sb, hg _ (Finset.mem_union_left _ hm), if_pos hm]
    simp only [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ cardW
  have h2 : eval x' (avg (W := W) g) = 0 := by
    rw [avg_apply, map_mul, eval_C, map_sum]
    have h2 : ∀ w : W, eval x' (sb w g) = 0 := fun w => by
      have hm : mat w *ᵥ x' ∉ Finset.univ.image (fun w : W => mat w *ᵥ x) := by
        intro hm
        obtain ⟨u, -, hu⟩ := Finset.mem_image.mp hm
        refine hne (w⁻¹ * u) ?_
        have hu : mat u *ᵥ x = mat w *ᵥ x' := hu
        rw [mat_mulVec, hu, ← mat_mulVec, inv_mul_cancel]; change (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ x' = x'; exact one_mulVec x'
      rw [eval_sb, hg _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩)), if_neg hm]
    simp only [h2, Finset.sum_const_zero, mul_zero]
  rw [hq, eval_aeval] at h1 h2
  rw [show (fun i => eval x (f i)) = fun i => eval x' (f i) from funext h, h2] at h1
  exact zero_ne_one h1

/-- the Jacobian matrix of a system of polynomials -/
noncomputable def Jac (f : Fin n → S) (x : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i s => eval x (pderiv s (f i))

theorem Jac_poly (f : Fin n → S) : ∃ F : S, ∀ x, eval x F = (Jac f x).det := by
  classical
  exact ⟨(Matrix.of fun i s => pderiv s (f i) : Matrix (Fin n) (Fin n) S).det, fun x => by rw [RingHom.map_det]; rfl⟩

theorem Jac_smul {f : Fin n → S} {d : Fin n → ℕ} (hf : ∀ i, (f i).IsHomogeneous (d i)) (t : ℂ) (x : Fin n → ℂ) : Jac f (t • x) = diagonal (fun i => t ^ (d i - 1)) * Jac f x := by
  ext i s
  rw [diagonal_mul]; exact hom_eval ((hf i).pderiv) t x

theorem hom_of_smul {F : S} {D : ℕ} (h : ∀ (t : ℂ) x, eval (t • x) F = t ^ D * eval x F) : F.IsHomogeneous D := by
  have h1 : F = homogeneousComponent D F := by
    refine pext fun x => ?_
    -- compare the coefficients of the polynomial in `t`
    let P : Polynomial ℂ := ∑ m ∈ Finset.range (F.totalDegree + 1), Polynomial.C (eval x (homogeneousComponent m F)) * Polynomial.X ^ m
    have h2 : P = Polynomial.C (eval x F) * Polynomial.X ^ D := by
      refine Polynomial.funext fun t => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm, ← h t x]
      conv_rhs => rw [← sum_homogeneousComponent F]
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [hom_eval (homogeneousComponent_isHomogeneous m F), mul_comm]
    have h3 := congrArg (fun p => Polynomial.coeff p D) h2
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_true, mul_one, mul_ite, mul_zero] at h3
    rw [← h3, Finset.sum_ite_eq]
    split_ifs with h4
    · rfl
    · rw [homogeneousComponent_eq_zero _ _ (by rw [Finset.mem_range] at h4; omega), map_zero]
  rw [h1]; exact homogeneousComponent_isHomogeneous _ _

/-- **the subgroup theorem**: `W' ≤ W` with basic invariants of both, the degrees of `W` at most `h`, and an element of `W'` that is regular in `W` for a primitive `h`-th root of unity: then `W' = W` -/
theorem subgroup_eq {W W' : Subgroup (GL (Fin n) ℂ)} (hfin : Finite W) (hle : W' ≤ W) {f f' : Fin n → S} {d d' : Fin n → ℕ} (hf : BasicInv W f d) (hf' : BasicInv W' f' d')
    {h : ℕ} (hd : ∀ i, d i ≤ h) {ρ : ℂ} (hρ : IsPrimitiveRoot ρ h) (hh : 0 < h) {v : Fin n → ℂ} (hv : ∀ w : W, mat w *ᵥ v = v → w = 1) (hJ : (Jac f v).det ≠ 0)
    {c : W'} (hc : mat c *ᵥ v = ρ • v) : W' = W := by
  classical
  have hfin' : Finite W' := Finite.of_injective _ (Subgroup.inclusion_injective hle)
  have hinv' : ∀ i, IsInv W' (f i) := fun i w x => hf.inv i ⟨w.1, hle w.2⟩ x
  choose φ hφ using fun i => hf'.gen (f i) (hinv' i)
  let P' : (Fin n → ℂ) → Fin n → ℂ := fun x i => eval x (f' i)
  let M : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ := Jac φ
  have hchain : ∀ x, Jac f x = M (P' x) * Jac f' x := by
    intro x; ext i s
    change eval x (pderiv s (f i)) = _
    rw [hφ i, NCBez.pderiv_aeval, map_sum, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun t _ => by rw [map_mul, eval_aeval]; rfl
  have hMv : (M (P' v)).det ≠ 0 := fun h0 => hJ (by rw [hchain, det_mul, h0, zero_mul])
  have hJ' : (Jac f' v).det ≠ 0 := fun h0 => hJ (by rw [hchain, det_mul, h0, mul_zero])
  -- positive degrees
  have hpos : ∀ {g : Fin n → S} {e : Fin n → ℕ}, (∀ i, (g i).IsHomogeneous (e i)) → (Jac g v).det ≠ 0 → ∀ i, 0 < e i := by
    intro g e hg hdet i
    by_contra h0
    have h1 := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp ((hg i).totalDegree_le.trans (by omega)))
    exact hdet (det_eq_zero_of_row_eq_zero i fun s => by change eval v (pderiv s (g i)) = 0; rw [h1, pderiv_C, map_zero])
  have hd0 := hpos hf.hom hJ
  have hd0' := hpos hf'.hom hJ'
  have hP's : ∀ (t : ℂ) x i, P' (t • x) i = t ^ d' i * P' x i := fun t x i => hom_eval (hf'.hom i) t x
  -- homogeneity of the entries of `M`
  have hMs : ∀ t : ℂ, t ≠ 0 → ∀ i j, M (P' (t • v)) i j * t ^ (d' j - 1) = t ^ (d i - 1) * M (P' v) i j := by
    intro t ht i j
    have h1 : M (P' (t • v)) * diagonal (fun i => t ^ (d' i - 1)) * Jac f' v = diagonal (fun i => t ^ (d i - 1)) * M (P' v) * Jac f' v := by
      rw [mul_assoc, ← Jac_smul hf'.hom, ← hchain, mul_assoc, ← hchain, Jac_smul hf.hom]
    have hu : IsUnit (Jac f' v) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hJ')
    have h2 := congrFun (congrFun (hu.mul_left_injective h1) i) j
    rwa [mul_diagonal, diagonal_mul] at h2
  -- the degrees are equal
  have hdeg : ∀ i j, M (P' v) i j ≠ 0 → d i = d' j := by
    intro i j hij
    have h1 : d' j ≤ d i := by
      by_contra hlt
      have hcont : Continuous fun t : ℂ => M (P' (t • v)) i j * t ^ (d' j - d i) := by
        have e1 : Continuous fun t : ℂ => P' (t • v) := continuous_pi fun k => (MvPolynomial.continuous_eval (f' k)).comp (continuous_id.smul continuous_const)
        exact ((MvPolynomial.continuous_eval (pderiv j (φ i))).comp e1).mul (continuous_id.pow _)
      have h2 : (fun t : ℂ => M (P' (t • v)) i j * t ^ (d' j - d i)) = fun _ => M (P' v) i j := by
        refine Continuous.ext_on (dense_compl_singleton (0 : ℂ)) hcont continuous_const fun t ht => ?_
        have ht : t ≠ 0 := ht
        have h3 := hMs t ht i j
        have h4 := hd0 i
        rw [show d' j - 1 = (d' j - d i) + (d i - 1) by omega, pow_add, ← mul_assoc, mul_comm (t ^ (d i - 1))] at h3
        exact mul_right_cancel₀ (pow_ne_zero _ ht) h3
      have h5 := congrFun h2 0
      beta_reduce at h5
      rw [zero_pow (by omega), mul_zero] at h5
      exact hij h5.symm
    have h2 := hMs ρ (hρ.ne_zero hh.ne') i j
    have h3 : P' (ρ • v) = P' v := by rw [← hc]; exact funext fun k => hf'.inv k c v
    rw [h3, mul_comm] at h2
    have h4 := mul_right_cancel₀ hij h2
    have h5 := hd0 i; have h6 := hd0' j; have h7 := hd i
    have h8 := hρ.pow_inj (by omega) (by omega) h4
    omega
  have hsum : ∑ i, (d i - 1) = ∑ j, (d' j - 1) := by
    rw [det_apply'] at hMv
    obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hMv
    have h1 : ∀ i, M (P' v) (σ i) i ≠ 0 := fun i => Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hσ) i (Finset.mem_univ i)
    rw [← Equiv.sum_comp σ]
    exact Finset.sum_congr rfl fun i _ => by rw [hdeg _ _ (h1 i)]
  -- the determinant of `M` is constant
  have hdet0 : (M 0).det ≠ 0 := by
    obtain ⟨F, hF⟩ := Jac_poly f
    obtain ⟨F', hF'⟩ := Jac_poly f'
    obtain ⟨m, hm⟩ := Jac_poly φ
    have h1 : F = F' * aeval f' m := pext fun x => by
      rw [map_mul, eval_aeval, hm, hF, hF', hchain, det_mul, mul_comm]
    have hhom : ∀ {g : Fin n → S} {e : Fin n → ℕ} {G : S}, (∀ i, (g i).IsHomogeneous (e i)) → (∀ x, eval x G = (Jac g x).det) → G.IsHomogeneous (∑ i, (e i - 1)) := by
      intro g e G hg hG
      refine hom_of_smul fun t x => ?_
      rw [hG, hG, Jac_smul hg, det_mul, det_diagonal, Finset.prod_pow_eq_pow_sum]
    have h2 := hhom hf.hom hF
    have h3 := hhom hf'.hom hF'
    have hF'0 : F' ≠ 0 := fun h0 => hJ' (by rw [← hF', h0, map_zero])
    have h4 := comp_of_hom h2 (∑ i, (d i - 1))
    rw [if_pos rfl, h1, comp_mul h3, hsum] at h4
    have h5 := mul_left_cancel₀ hF'0 h4
    unfold ComplexParking.hc at h5
    rw [if_pos le_rfl, Nat.sub_self, homogeneousComponent_zero] at h5
    have h6 : ∀ x, (M (P' x)).det = (aeval f' m).coeff 0 := fun x => by
      have h7 := congrArg (eval x) h5
      rw [eval_C, eval_aeval, hm] at h7; exact h7.symm
    have h7 : P' 0 = 0 := funext fun i => by
      have := hP's 0 0 i
      rw [smul_zero, zero_pow (hd0' i).ne', zero_mul] at this; exact this
    rw [← h7, h6, ← h6 v]; exact hMv
  -- `φ` is injective near 0
  let Φ : (Fin n → ℂ) → Fin n → ℂ := fun z i => eval z (φ i)
  have hΦP : ∀ x i, Φ (P' x) i = eval x (f i) := fun x i => by conv_rhs => rw [hφ i, eval_aeval]
  have hder : HasStrictFDerivAt Φ (LinearMap.toContinuousLinearMap (M 0).mulVecLin) 0 := by
    rw [hasStrictFDerivAt_pi']
    intro j
    refine (NCL.hasStrictFDerivAt_eval (φ j) 0).congr_fderiv ?_
    ext v
    simp [mulVec, dotProduct, M, Jac, grad]
  have hinj : ∃ U ∈ 𝓝 (0 : Fin n → ℂ), Set.InjOn Φ U := by
    let L : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) := (LinearEquiv.ofInjectiveEndo (M 0).mulVecLin (LinearMap.ker_eq_bot.mp (by
      rw [LinearMap.ker_eq_bot']; intro x hx
      exact Matrix.eq_zero_of_mulVec_eq_zero hdet0 hx))).toContinuousLinearEquiv
    have h1 : HasStrictFDerivAt Φ (L : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) 0 := hder.congr_fderiv (by ext; rfl)
    exact ⟨_, (h1.toOpenPartialHomeomorph Φ).open_source.mem_nhds h1.mem_toOpenPartialHomeomorph_source, (h1.toOpenPartialHomeomorph Φ).injOn⟩
  obtain ⟨U, hU, hUi⟩ := hinj
  have hinjP : ∀ a b : Fin n → ℂ, (∀ i, eval a (f i) = eval b (f i)) → ∀ i, P' a i = P' b i := by
    intro a b hab i
    have hto : ∀ x : Fin n → ℂ, Tendsto (fun t : ℂ => P' (t • x)) (𝓝[≠] 0) (𝓝 0) := by
      intro x
      have e1 : Continuous fun t : ℂ => P' (t • x) := continuous_pi fun k => (MvPolynomial.continuous_eval (f' k)).comp (continuous_id.smul continuous_const)
      have e2 : P' ((0 : ℂ) • x) = 0 := funext fun k => by rw [hP's, zero_pow (hd0' k).ne', zero_mul]; rfl
      have e3 := e1.tendsto 0
      rw [e2] at e3; exact e3.mono_left nhdsWithin_le_nhds
    obtain ⟨t, ⟨ha, hb⟩, ht⟩ := (((hto a).eventually hU).and ((hto b).eventually hU) |>.and self_mem_nhdsWithin).exists
    have ht : t ≠ 0 := ht
    have h1 := hUi ha hb (funext fun j => by rw [hΦP, hΦP, hom_eval (hf.hom j), hom_eval (hf.hom j), hab])
    have h2 := congrFun h1 i
    rw [hP's, hP's] at h2
    exact mul_left_cancel₀ (pow_ne_zero _ ht) h2
  refine le_antisymm hle fun g hg => ?_
  obtain ⟨w', hw'⟩ := orbit_inv hfin' hf' (x := v) (x' := mat (⟨g, hg⟩ : W) *ᵥ v) (hinjP _ _ fun i => (hf.inv i ⟨g, hg⟩ v).symm)
  have h1 : (⟨w'.1, hle w'.2⟩ : W)⁻¹ * ⟨g, hg⟩ = 1 := hv _ (by
    rw [mat_mulVec, ← hw']
    change mat (⟨w'.1, hle w'.2⟩ : W)⁻¹ *ᵥ (mat (⟨w'.1, hle w'.2⟩ : W) *ᵥ v) = v
    rw [← mat_mulVec, inv_mul_cancel]; change (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ v = v; exact one_mulVec v)
  have h2 := congrArg Subtype.val (inv_mul_eq_one.mp h1)
  have h3 : w'.1 = g := h2
  rw [← h3]; exact w'.2

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

namespace ComplexParking

open NCL NCL.CRG

open NCL.Dat (hom_eval)

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

local notation "S" => MvPolynomial (Fin n) ℂ

/-! ### uniqueness of the degrees and the codegrees -/
theorem perm_le {A : ℂ → Matrix (Fin n) (Fin n) ℂ} {a b : Fin n → ℕ} (hA : ∀ i j, Continuous fun t => A t i j) (hdet : (A 1).det ≠ 0)
    (hs : ∀ t : ℂ, t ≠ 0 → ∀ i j, A t i j * t ^ b j = t ^ a i * A 1 i j) : ∃ σ : Equiv.Perm (Fin n), ∀ j, b j ≤ a (σ j) := by
  rw [det_apply'] at hdet
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
  refine ⟨σ, fun j => ?_⟩
  have h1 : A 1 (σ j) j ≠ 0 := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hσ) j (Finset.mem_univ j)
  by_contra hlt
  have h2 : (fun t : ℂ => A t (σ j) j * t ^ (b j - a (σ j))) = fun _ => A 1 (σ j) j := by
    refine Continuous.ext_on (dense_compl_singleton (0 : ℂ)) ((hA _ _).mul (continuous_id.pow _)) continuous_const fun t ht => ?_
    have ht : t ≠ 0 := ht
    have h3 := hs t ht (σ j) j
    rw [show b j = (b j - a (σ j)) + a (σ j) by omega, pow_add, ← mul_assoc, mul_comm (t ^ a (σ j))] at h3
    exact mul_right_cancel₀ (pow_ne_zero _ ht) h3
  have h5 := congrFun h2 0
  beta_reduce at h5
  rw [zero_pow (by omega), mul_zero] at h5
  exact h1 h5.symm

theorem perm_eq {a b : Fin n → ℕ} (h1 : ∃ σ : Equiv.Perm (Fin n), ∀ j, b j ≤ a (σ j)) (h2 : ∃ σ : Equiv.Perm (Fin n), ∀ j, a j ≤ b (σ j)) : ∃ σ : Equiv.Perm (Fin n), ∀ j, b j = a (σ j) := by
  obtain ⟨σ, h1⟩ := h1; obtain ⟨τ, h2⟩ := h2
  have h3 : ∑ j, b j ≤ ∑ j, a (σ j) := Finset.sum_le_sum fun j _ => h1 j
  have h4 : ∑ j, a j ≤ ∑ j, b (τ j) := Finset.sum_le_sum fun j _ => h2 j
  rw [Equiv.sum_comp τ] at h4
  have h5 := Equiv.sum_comp σ a
  exact ⟨σ, fun j => (Finset.sum_eq_sum_iff_of_le fun j _ => h1 j).mp (by omega) j (Finset.mem_univ j)⟩

/-- the fields for one system of basic invariants serve for each other system -/
theorem fields_change {f f' : Fin n → S} {d d' : Fin n → ℕ} {θ : Fin n → Fin n → S} {ds : Fin n → ℕ} (hf : BasicInv W f d) (hf' : BasicInv W f' d') (hθ : BasicFields W f' θ ds) : BasicFields W f θ ds := by
  refine ⟨hθ.hom, hθ.equiv, fun F hF => ?_⟩
  obtain ⟨a, ha⟩ := hθ.gen F hF
  have h1 : ∀ j, ∃ b, aeval f' (a j) = aeval f b := fun j => hf.gen _ fun w x => by
    rw [eval_aeval, eval_aeval]; exact congrArg (fun y => eval y (a j)) (funext fun i => hf'.inv i w x)
  choose b hb using h1
  exact ⟨b, fun s => by rw [ha s]; exact Finset.sum_congr rfl fun j _ => by rw [hb]⟩

section

variable {f f' : Fin n → MvPolynomial (Fin n) ℂ} {d d' : Fin n → ℕ} {θ θ' : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds ds' : Fin n → ℕ}

theorem Jac_ne (hfin : Finite W) (hf : BasicInv W f d) (hθ : BasicFields W f θ ds) {v : Fin n → ℂ} (hv : ∀ w : W, mat w *ᵥ v = v → w = 1) :
    (Jac f v).det ≠ 0 ∧ (Matrix.of fun s j => eval v (θ j s)).det ≠ 0 := by
  haveI := hfin
  haveI := Fintype.ofFinite W
  let D : PDat (Fin n) W := { ρ := (Units.coeHom (Matrix (Fin n) (Fin n) ℂ)).comp W.subtype, c := 1, p := f, q := θ, gen := fun p hp => hf.gen p hp, qgen := fun F hF => hθ.gen F hF }
  exact ⟨D.det_J_ne_zero v hv, D.det_Tm_ne v hv⟩

theorem degrees_le (hfin : Finite W) (hf : BasicInv W f d) (hf' : BasicInv W f' d') (hθ : BasicFields W f θ ds) : ∃ σ : Equiv.Perm (Fin n), ∀ j, d' j ≤ d (σ j) := by
  obtain ⟨v, hv⟩ := exists_reg hfin
  have hJ := (Jac_ne hfin hf hθ hv).1
  have hJ' := (Jac_ne hfin hf' (fields_change hf' hf hθ) hv).1
  choose φ hφ using fun i => hf'.gen (f i) (hf.inv i)
  let P' : (Fin n → ℂ) → Fin n → ℂ := fun x i => eval x (f' i)
  have hchain : ∀ x, Jac f x = Jac φ (P' x) * Jac f' x := by
    intro x; ext i s
    change eval x (pderiv s (f i)) = _
    rw [hφ i, NCBez.pderiv_aeval, map_sum, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun t _ => by rw [map_mul, eval_aeval]; rfl
  have hd : ∀ i, 0 < d i := fun i => deg_pos hfin hf hθ i
  have hd' : ∀ i, 0 < d' i := fun i => deg_pos hfin hf' (fields_change hf' hf hθ) i
  obtain ⟨σ, hσ⟩ := perm_le (A := fun t => Jac φ (P' (t • v))) (a := fun i => d i - 1) (b := fun i => d' i - 1) (fun i j => by
      have e1 : Continuous fun t : ℂ => P' (t • v) := continuous_pi fun k => (MvPolynomial.continuous_eval (f' k)).comp (continuous_id.smul continuous_const)
      exact (MvPolynomial.continuous_eval (pderiv j (φ i))).comp e1)
    (by rw [one_smul]; intro h0; exact hJ (by rw [hchain, det_mul, h0, zero_mul]))
    (fun t _ i j => by
      beta_reduce
      rw [one_smul]
      have h1 : Jac φ (P' (t • v)) * diagonal (fun i => t ^ (d' i - 1)) * Jac f' v = diagonal (fun i => t ^ (d i - 1)) * Jac φ (P' v) * Jac f' v := by
        rw [mul_assoc, ← Jac_smul hf'.hom, ← hchain, mul_assoc, ← hchain, Jac_smul hf.hom]
      have hu : IsUnit (Jac f' v) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hJ')
      have h2 := congrFun (congrFun (hu.mul_left_injective h1) i) j
      rwa [mul_diagonal, diagonal_mul] at h2)
  exact ⟨σ, fun j => by have := hσ j; have := hd (σ j); have := hd' j; omega⟩

/-- **the degrees of the basic invariants are unique** -/
theorem degrees_unique (hfin : Finite W) (hf : BasicInv W f d) (hf' : BasicInv W f' d') (hθ : BasicFields W f θ ds) : ∃ σ : Equiv.Perm (Fin n), ∀ j, d' j = d (σ j) :=
  perm_eq (degrees_le hfin hf hf' hθ) (degrees_le hfin hf' hf (fields_change hf' hf hθ))

theorem codegrees_le (hfin : Finite W) (hf : BasicInv W f d) (hθ : BasicFields W f θ ds) (hθ' : BasicFields W f θ' ds') : ∃ σ : Equiv.Perm (Fin n), ∀ j, ds j ≤ ds' (σ j) := by
  obtain ⟨v, hv⟩ := exists_reg hfin
  let T : (Fin n → Fin n → S) → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ := fun θ x => Matrix.of fun s j => eval x (θ j s)
  have hT : (T θ v).det ≠ 0 := (Jac_ne hfin hf hθ hv).2
  have hT' : (T θ' v).det ≠ 0 := (Jac_ne hfin hf hθ' hv).2
  choose a ha using fun j => hθ.gen (θ' j) (hθ'.equiv j)
  let P : (Fin n → ℂ) → Fin n → ℂ := fun x i => eval x (f i)
  let A : ℂ → Matrix (Fin n) (Fin n) ℂ := fun t => Matrix.of fun i j => eval (P (t • v)) (a j i)
  have hAT : ∀ t : ℂ, T θ' (t • v) = T θ (t • v) * A t := by
    intro t; ext s j
    change eval (t • v) (θ' j s) = _
    rw [ha j s, map_sum, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, eval_aeval, mul_comm]; rfl
  have hsm : ∀ {θ : Fin n → Fin n → S} {ds : Fin n → ℕ}, (∀ j s, (θ j s).IsHomogeneous (ds j + 1)) → ∀ t : ℂ, T θ (t • v) = T θ v * diagonal fun j => t ^ (ds j + 1) := by
    intro θ ds h t; ext s j
    rw [mul_diagonal]; exact (hom_eval (h j s) t v).trans (mul_comm _ _)
  obtain ⟨σ, hσ⟩ := perm_le (A := fun t => (A t)ᵀ) (a := fun i => ds' i + 1) (b := fun i => ds i + 1) (fun i j => by
      have e1 : Continuous fun t : ℂ => P (t • v) := continuous_pi fun k => (MvPolynomial.continuous_eval (f k)).comp (continuous_id.smul continuous_const)
      exact (MvPolynomial.continuous_eval (a i j)).comp e1)
    (by rw [det_transpose]; intro h0; refine hT' ?_; have := hAT 1; rw [one_smul] at this; rw [this, det_mul, h0, mul_zero])
    (fun t _ i j => by
      have h1 : T θ v * (diagonal (fun j => t ^ (ds j + 1)) * A t) = T θ v * (A 1 * diagonal fun j => t ^ (ds' j + 1)) := by
        have h2 := hAT 1
        rw [one_smul] at h2
        rw [← mul_assoc, ← hsm hθ.hom, ← hAT, ← mul_assoc, ← h2, hsm hθ'.hom]
      have hu : IsUnit (T θ v) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hT)
      have h2 := congrFun (congrFun (hu.mul_right_injective h1) j) i
      rw [diagonal_mul, mul_diagonal] at h2
      rw [transpose_apply, transpose_apply, mul_comm, h2, mul_comm])
  exact ⟨σ, fun j => by have := hσ j; omega⟩

/-- **the codegrees are unique** -/
theorem codegrees_unique (hfin : Finite W) (hf : BasicInv W f d) (hf' : BasicInv W f' d') (hθ : BasicFields W f θ ds) (hθ' : BasicFields W f' θ' ds') : ∃ σ : Equiv.Perm (Fin n), ∀ j, ds' j = ds (σ j) :=
  perm_eq (codegrees_le hfin hf (fields_change hf hf' hθ') hθ) (codegrees_le hfin hf hθ (fields_change hf hf' hθ'))

end

/-! ### complex reflection groups -/
/-- a finite irreducible complex reflection group, not trivial -/
structure IsCRG (W : Subgroup (GL (Fin n) ℂ)) : Prop extends IsFinIrr W where
  gen : Subgroup.closure {r : W | IsRefl r} = ⊤

/-- `d` is a list of the degrees of `W` -/
def IsDegrees (W : Subgroup (GL (Fin n) ℂ)) (d : Fin n → ℕ) : Prop := ∃ f, BasicInv W f d

/-- `ds` is a list of the codegrees of `W` -/
def IsCodegrees (W : Subgroup (GL (Fin n) ℂ)) (ds : Fin n → ℕ) : Prop := ∃ f d θ, BasicInv W f d ∧ BasicFields W f θ ds

theorem exists_degrees (hW : IsCRG W) : (∃ d, IsDegrees W d) ∧ ∃ ds, IsCodegrees W ds := by
  obtain ⟨f, d, θ, ds, hf, hθ⟩ := exists_basic hW.toIsFinIrr hW.gen
  exact ⟨⟨d, f, hf⟩, ds, f, d, θ, hf, hθ⟩

theorem degrees_perm (hW : IsCRG W) {d d' : Fin n → ℕ} (h : IsDegrees W d) (h' : IsDegrees W d') : ∃ σ : Equiv.Perm (Fin n), ∀ j, d' j = d (σ j) := by
  obtain ⟨f, d0, θ, ds, hf, hθ⟩ := exists_basic hW.toIsFinIrr hW.gen
  obtain ⟨g, hg⟩ := h; obtain ⟨g', hg'⟩ := h'
  exact degrees_unique hW.finite hg hg' (fields_change hg hf hθ)

theorem codegrees_perm (hW : IsCRG W) {ds ds' : Fin n → ℕ} (h : IsCodegrees W ds) (h' : IsCodegrees W ds') : ∃ σ : Equiv.Perm (Fin n), ∀ j, ds' j = ds (σ j) := by
  obtain ⟨f, d, θ, hf, hθ⟩ := h; obtain ⟨f', d', θ', hf', hθ'⟩ := h'
  exact codegrees_unique hW.finite hf hf' hθ hθ'

/-- the duality for one list of degrees and one list of codegrees -/
theorem duality_iff_lists (hW : IsCRG W) {h : ℕ} {d ds : Fin n → ℕ} (hd : IsDegrees W d) (hds : IsCodegrees W ds) :
    IsDuality W h ↔ ∃ σ : Equiv.Perm (Fin n), ∀ i, d i + ds (σ i) = h := by
  constructor
  · rintro ⟨f, d0, θ, ds0, hf, hθ, h0⟩
    obtain ⟨σ, h1⟩ := degrees_perm hW ⟨f, hf⟩ hd
    obtain ⟨τ, h2⟩ := codegrees_perm hW hds ⟨f, d0, θ, hf, hθ⟩
    exact ⟨σ.trans τ, fun i => by rw [h1, Equiv.trans_apply, ← h2]; exact h0 _⟩
  · rintro ⟨σ, h0⟩
    obtain ⟨f, hf⟩ := hd
    obtain ⟨f', d', θ, hf', hθ⟩ := hds
    have hθ2 := fields_change hf hf' hθ
    refine ⟨f, d, fun j => θ (σ j), fun j => ds (σ j), hf, ⟨fun j => hθ2.hom (σ j), fun j => hθ2.equiv (σ j), fun F hF => ?_⟩, h0⟩
    obtain ⟨a, ha⟩ := hθ2.gen F hF
    exact ⟨fun j => a (σ j), fun i => by rw [ha]; exact (Equiv.sum_comp σ fun j => aeval f (a j) * θ j i).symm⟩

/-- **condition (C)** for a reflection group: `h` bounds the degrees, `ρ` is a primitive `h`-th root of unity, `c` has a `ρ`-eigenvector on no mirror, and `c` is a product of `n` reflections -/
structure IsCox (W : Subgroup (GL (Fin n) ℂ)) (h : ℕ) (ρ : ℂ) (c : W) : Prop where
  prim : IsPrimitiveRoot ρ h
  deg : ∃ d, IsDegrees W d ∧ ∀ i, d i ≤ h
  reg : ∃ v : Fin n → ℂ, (∀ r : W, IsRefl r → mat r *ᵥ v ≠ v) ∧ mat c *ᵥ v = ρ • v
  len : ∃ t : Fin n → W, (∀ i, IsRefl (t i)) ∧ (List.ofFn t).prod = c

theorem IsCox.toCoxC (hW : IsCRG W) {h : ℕ} {ρ : ℂ} {c : W} (H : IsCox W h ρ c) : CoxC W h ρ c := by
  obtain ⟨f, d, θ, ds, hf, hθ⟩ := exists_basic hW.toIsFinIrr hW.gen
  obtain ⟨d', ⟨f', hf'⟩, hd'⟩ := H.deg
  exact ⟨H.prim, ⟨f', d', θ, ds, hf', fields_change hf' hf hθ, hd'⟩, (regFor_iff_mirror hW.finite ⟨f, d, θ, ds, hf, hθ⟩ c ρ).mpr H.reg, H.len⟩

theorem CoxC.toIsCox (hW : IsCRG W) {h : ℕ} {ρ : ℂ} {c : W} (H : CoxC W h ρ c) : IsCox W h ρ c := by
  obtain ⟨f, d, θ, ds, hf, hθ, hd⟩ := H.basic
  exact ⟨H.prim, ⟨d, ⟨f, hf⟩, hd⟩, (regFor_iff_mirror hW.finite ⟨f, d, θ, ds, hf, hθ⟩ c ρ).mp H.reg, H.len⟩

/-- **THEOREM A** for each finite irreducible complex reflection group: `ρ` a primitive root of unity of order `h`; `d`, `ds` the degrees and the codegrees, in any order.
(D) `d_i + d*_σ(i) = h` for some pairing `σ`, if and only if (C) for some `c` -/
theorem reflection_A (hW : IsCRG W) {h : ℕ} (hh : 0 < h) {ρ : ℂ} (hρ : IsPrimitiveRoot ρ h) {d ds : Fin n → ℕ} (hd : IsDegrees W d) (hds : IsCodegrees W ds) :
    (∃ σ : Equiv.Perm (Fin n), ∀ i, d i + ds (σ i) = h) ↔ ∃ c, IsCox W h ρ c := by
  rw [← duality_iff_lists hW hd hds]
  constructor
  · intro hD
    obtain ⟨c, hc⟩ := exists_regular hW.toIsFinIrr hD hρ
    exact ⟨c, (coxC_of_duality hW.toIsFinIrr hD hρ hc).toIsCox hW⟩
  · rintro ⟨c, H⟩
    exact (H.toCoxC hW).dual hW.toIsFinIrr hh

/-- a subgroup generated by reflections has basic invariants -/
theorem closure_basic {k : ℕ} (hfin : Finite W) {t : Fin k → W} (ht : ∀ i, IsRefl (t i)) :
    ∃ f d, BasicInv (Subgroup.closure (Set.range fun i => ((t i : W) : GL (Fin n) ℂ))) f d := by
  set K : Set (GL (Fin n) ℂ) := Set.range fun i => ((t i : W) : GL (Fin n) ℂ)
  have hle : Subgroup.closure K ≤ W := (Subgroup.closure_le W).mpr (by rintro _ ⟨i, rfl⟩; exact (t i).2)
  have hfin' : Finite (Subgroup.closure K) := Finite.of_injective _ (Subgroup.inclusion_injective hle)
  obtain ⟨f, d, hf, -⟩ := exists_basicInv hfin' (top_le_iff.mp (by
    rw [← Subgroup.closure_closure_coe_preimage (k := K)]
    refine Subgroup.closure_mono ?_
    rintro ⟨x, hx⟩ ⟨i, hi⟩
    have hi : ((t i : W) : GL (Fin n) ℂ) = x := hi
    change (1 - (x : Matrix (Fin n) (Fin n) ℂ)).rank = 1
    rw [← hi]; exact ht i))
  exact ⟨f, d, hf⟩

/-- **the reflections of each shortest factorization of `c` generate `W`**; so (C) gives `n` generating reflections -/
theorem CoxC.generate (hW : IsFinIrr W) {h : ℕ} (hh : 0 < h) {ρ : ℂ} {c : W} (H : CoxC W h ρ c) {t : Fin n → W} (ht : ∀ i, IsRefl (t i)) (htc : (List.ofFn t).prod = c) :
    Subgroup.closure (Set.range t) = ⊤ := by
  obtain ⟨f, d, θ, ds, hf, hθ, hd⟩ := H.basic
  obtain ⟨v, hv, hcv⟩ := H.reg
  obtain ⟨f', d', hf'⟩ := closure_basic hW.finite ht
  set K : Set (GL (Fin n) ℂ) := Set.range fun i => ((t i : W) : GL (Fin n) ℂ)
  have hle : Subgroup.closure K ≤ W := (Subgroup.closure_le W).mpr (by rintro _ ⟨i, rfl⟩; exact (t i).2)
  have hcK : (c : GL (Fin n) ℂ) ∈ Subgroup.closure K := by
    rw [← htc, ← Subgroup.coe_subtype, map_list_prod, List.map_ofFn]
    refine Subgroup.list_prod_mem _ fun x hx => ?_
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hx
    exact Subgroup.subset_closure ⟨i, rfl⟩
  have h1 := subgroup_eq hW.finite hle hf hf' hd H.prim hh hv (Jac_ne hW.finite hf hθ hv).1 (c := ⟨c, hcK⟩) hcv
  have h2 : (Subgroup.closure (Set.range t)).map W.subtype = Subgroup.closure K := by
    rw [MonoidHom.map_closure, ← Set.range_comp]; rfl
  refine Subgroup.map_injective W.subtype_injective ?_
  rw [h2, h1, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

/-- **COROLLARY 12 AND THEOREM B** for each finite irreducible complex reflection group with (C) -/
theorem reflection_main (hW : IsCRG W) {h : ℕ} (hh : 0 < h) {ρ : ℂ} {c : W} (H : IsCox W h ρ c) :
    Set.ncard {t : Fin n → W | (∀ i, IsRefl (t i)) ∧ (List.ofFn t).prod = c} * Nat.card W = n.factorial * h ^ n ∧
    (∀ t t' : Fin n → W, (∀ i, IsRefl (t i)) → (List.ofFn t).prod = c → (∀ i, IsRefl (t' i)) → (List.ofFn t').prod = c → BraidEq (List.ofFn t) (List.ofFn t')) ∧
    (∀ t : Fin n → W, (∀ i, IsRefl (t i)) → (List.ofFn t).prod = c → Subgroup.closure (Set.range t) = ⊤) ∧
    (∀ m : ℕ, ∀ ω : ℂ, IsPrimitiveRoot ω ((m + 1) * h) → (ω ^ (m + 1))⁻¹ = ρ →
      (∃ θ, IsGoodMap W ((m + 1) * h + 1) θ) ∧
      (∀ θ, IsGoodMap W ((m + 1) * h + 1) θ → ∃ Φ : (Fin n → ℂ) → Set W × (Fin (m + 2) → W), Set.BijOn Φ (VT θ) (LPark c (m + 1)) ∧
        (∀ w : W, ∀ x ∈ VT θ, mat w *ᵥ x ∈ VT θ ∧ Φ (mat w *ᵥ x) = Ract w (Φ x)) ∧
        (∀ x ∈ VT θ, ω • x ∈ VT θ ∧ Φ (ω • x) = Rgen c (Φ x))) ∧
      ∀ G : Set (W × ℕ), Set.ncard {a | a ∈ LPark c (m + 1) ∧ ∀ g ∈ G, Ract g.1 ((Rgen c)^[g.2] a) = a} =
        ((m + 1) * h + 1) ^ finrank ℂ (Efix ((fun g : W × ℕ => (g.1, (g.2 : ℤ))) '' G) ω)) := by
  have H' := H.toCoxC hW
  refine ⟨H'.count hW.toIsFinIrr hh, fun t t' h1 h2 h3 h4 => H'.orbit hW.toIsFinIrr hh h1 h2 h3 h4, fun t h1 h2 => H'.generate hW.toIsFinIrr hh h1 h2, fun m ω hω hρ => ?_⟩
  subst hρ
  exact CoxC.park hω H' hW.toIsFinIrr hh

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Filter Topology Asymptotics

namespace ComplexParking

open NCL NCL.CRG NCL.CRG.Rp

open NCL.Dat (hom_eval grad st st_lt piM hs')

variable {n : ℕ}

local notation "S" => MvPolynomial (Fin n) ℂ

/-! ### the order of the Jacobian determinant along a section with the monodromy `r` -/
theorem multi_expo {f : S} {te : Fin n → ℝ} (ht : ∀ k, 0 ≤ te k) {k1 : Fin n} (hk1 : 0 < te k1)
    (hf : ∀ ξ : Fin n → ℂ, Complex.exp (2 * Real.pi * Complex.I * te k1) * eval (fun k => Complex.exp (2 * Real.pi * Complex.I * te k) * ξ k) f = eval ξ f) :
    ∀ m ∈ f.support, 1 ≤ te k1 + ∑ k, te k * m k := by
  let ζ : Fin n → ℂ := fun k => Complex.exp (2 * Real.pi * Complex.I * te k)
  let g : S := ∑ m ∈ f.support, monomial m (f.coeff m * (ζ k1 * ∏ k, ζ k ^ m k))
  have hg : g = f := by
    refine pext fun ξ => ?_
    rw [← hf ξ, eval_eq' _ f, Finset.mul_sum]
    simp only [g, map_sum, eval_monomial, Finsupp.prod_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [mul_pow, Finset.prod_mul_distrib, ζ]
    ring
  intro m hm
  have h1 : g.coeff m = f.coeff m * (ζ k1 * ∏ k, ζ k ^ m k) := by
    simp only [g, AddMonoidAlgebra.coeff_sum, coeff_monomial, Finsupp.coe_finsetSum, Finset.sum_apply]
    rw [Finset.sum_ite_eq', if_pos hm]
  rw [hg] at h1
  have h2 : f.coeff m ≠ 0 := mem_support_iff.mp hm
  have h3 : ζ k1 * ∏ k, ζ k ^ m k = 1 := mul_left_cancel₀ h2 (by rw [← h1, mul_one])
  have h4 : ζ k1 * ∏ k, ζ k ^ m k = Complex.exp (2 * Real.pi * Complex.I * ((te k1 + ∑ k, te k * m k : ℝ) : ℂ)) := by
    simp only [ζ, ← Complex.exp_nat_mul]
    rw [← Complex.exp_sum, ← Complex.exp_add]; congr 1
    push_cast; rw [mul_add, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h4, Complex.exp_eq_one_iff] at h3
  obtain ⟨N, hN⟩ := h3
  have h5 : (((te k1 + ∑ k, te k * m k : ℝ) : ℂ)) * (2 * Real.pi * Complex.I) = N * (2 * Real.pi * Complex.I) := by rw [← hN]; ring
  have h6 : (te k1 + ∑ k, te k * m k : ℝ) = N := by exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero h5
  have h7 : (0 : ℝ) ≤ ∑ k, te k * m k := Finset.sum_nonneg fun k _ => mul_nonneg (ht k) (Nat.cast_nonneg _)
  have h8 : (0 : ℝ) < N := by rw [← h6]; linarith
  have h9 : (1 : ℤ) ≤ N := by exact_mod_cast (Int.cast_pos.mp h8)
  rw [h6]; exact_mod_cast h9

section

variable {ι : Type} {l : Filter ι} {ρ : ι → ℝ} {te : Fin n → ℝ} {ξ : ι → Fin n → ℂ}

theorem eval_order (hρ : Tendsto ρ l (𝓝[>] 0)) (hξ : ∀ k, (fun u => ξ u k) =O[l] fun u => ρ u ^ te k) {f : S} {b : ℝ} (hb : ∀ m ∈ f.support, b ≤ ∑ k, te k * m k) :
    (fun u => eval (ξ u) f) =O[l] fun u => ρ u ^ b := by
  simp only [eval_eq']
  refine IsBigO.fun_sum fun m hm => IsBigO.const_mul_left ?_ _
  have h2 : (fun u => ∏ k, ξ u k ^ m k) =O[l] fun u => ∏ k, (ρ u ^ te k) ^ m k := IsBigO.finsetProd fun k _ => (hξ k).pow _
  refine h2.trans ?_
  have h3 : (fun u => ∏ k, (ρ u ^ te k) ^ m k) =ᶠ[l] fun u => ρ u ^ (∑ k, te k * m k) := by
    have h1 : ∀ᶠ u in l, ρ u ∈ Set.Ioi (0 : ℝ) := hρ.eventually self_mem_nhdsWithin
    filter_upwards [h1] with u hu
    have hu : 0 < ρ u := hu
    rw [Real.rpow_sum_of_pos hu]
    exact Finset.prod_congr rfl fun k _ => by rw [Real.rpow_mul hu.le, Real.rpow_natCast]
  exact h3.trans_isBigO (rpow_mono hρ (hb m hm))

/-- the order of the column -/
noncomputable def bb (te : Fin n → ℝ) (k : Fin n) : ℝ := if te k = 0 then 0 else 1 - te k

theorem jac_order {f : Fin n → S} {r C : Matrix (Fin n) (Fin n) ℂ} (hr : ∀ i x, eval (r *ᵥ x) (f i) = eval x (f i)) (hC : IsUnit C.det) (ht : ∀ k, 0 ≤ te k)
    (hs : r * C = C * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * te k))) (hρ : Tendsto ρ l (𝓝[>] 0)) (hξ : ∀ k, (fun u => ξ u k) =O[l] fun u => ρ u ^ te k) :
    (fun u => (Jac f (C *ᵥ ξ u)).det) =O[l] fun u => ρ u ^ (∑ k, bb te k) := by
  -- the entries as polynomials
  let q : Fin n → Fin n → S := fun i k => ∑ s, NCL.sub C (pderiv s (f i)) * MvPolynomial.C (C s k)
  have hq : ∀ i k x, eval x (q i k) = (Jac f (C *ᵥ x) * C) i k := by
    intro i k x
    simp only [q, map_sum, map_mul, NCL.eval_sub, eval_C]; rfl
  have hJr : ∀ x, Jac f (r *ᵥ x) * r = Jac f x := by
    intro x; ext i s
    have h1 := NCL.Dat.grad_sub r (f i) x
    have h2 : NCL.sub r (f i) = f i := pext fun x => by rw [NCL.eval_sub, hr]
    rw [h2] at h1
    have h3 := congrFun h1 s
    rw [Matrix.mul_apply]
    refine Eq.trans ?_ h3.symm
    simp only [mulVec, dotProduct, transpose_apply]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  have hent : ∀ i k, (fun u => (Jac f (C *ᵥ ξ u) * C) i k) =O[l] fun u => ρ u ^ bb te k := by
    intro i k
    simp only [← hq]
    refine eval_order hρ hξ fun m hm => ?_
    unfold bb
    split_ifs with hk
    · exact Finset.sum_nonneg fun k _ => mul_nonneg (ht k) (Nat.cast_nonneg _)
    · have := multi_expo ht (lt_of_le_of_ne (ht k) (Ne.symm hk)) (f := q i k) (fun η => by
        rw [hq, hq]
        have h1 : C *ᵥ (fun k => Complex.exp (2 * Real.pi * Complex.I * te k) * η k) = r *ᵥ (C *ᵥ η) := by
          rw [mulVec_mulVec, hs, ← mulVec_mulVec]; congr 1; funext k; rw [mulVec_diagonal]
        rw [h1, ← hJr (C *ᵥ η), Matrix.mul_assoc, hs, ← Matrix.mul_assoc, mul_diagonal, mul_comm]) m hm
      linarith
  have h1 := det_bigO hent
  have h2 : (fun u => ∏ j, ρ u ^ bb te j) =ᶠ[l] fun u => ρ u ^ (∑ k, bb te k) := by
    have h1 : ∀ᶠ u in l, ρ u ∈ Set.Ioi (0 : ℝ) := hρ.eventually self_mem_nhdsWithin
    filter_upwards [h1] with u hu
    have hu : 0 < ρ u := hu
    rw [Real.rpow_sum_of_pos hu]
  refine ((h1.trans h2.isBigO).const_mul_left C.det⁻¹).congr_left fun u => ?_
  have := hC.ne_zero
  rw [det_mul]; field_simp

end

/-! ### a section with the monodromy `p` and the exact order of the Jacobian determinant -/
theorem punct [Nonempty (Fin n)] {W : Type} [Group W] [Fintype W] (D : QDat (Fin n) W) {p : W} (hp : D.cod p + D.cod (p⁻¹ * D.c) = Fintype.card (Fin n)) :
    ∃ (w1 : ℂ) (C : Matrix (Fin n) (Fin n) ℂ) (te : Fin n → ℝ) (ξ : ℂ → Fin n → ℂ) (ξ0 : Fin n → ℂ), IsUnit C.det ∧ (∀ k, 0 ≤ te k) ∧
      D.R p * C = C * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * te k)) ∧ (∀ k, (fun u => ξ u k) =O[𝓝[≠] w1] fun u => ‖u - w1‖ ^ te k) ∧
      (∀ k, Tendsto (fun u => ξ u k) (𝓝[≠] w1) (𝓝 (ξ0 k))) ∧ (∀ k, te k ≠ 0 → ξ0 k = 0) ∧
      (fun u => ‖u - w1‖ ^ (∑ k, bb te k)) =O[𝓝[≠] w1] fun u => (D.J (C *ᵥ ξ u)).det := by
  classical
  have hM : 1 ≤ 2 := by norm_num
  let y : Fin 2 → W := ![p, D.c * p⁻¹]
  have hrp : rp y = D.c := by simp [rp, y]
  have hcy : ∑ i, D.cod (y i) = Fintype.card (Fin n) := by
    rw [Fin.sum_univ_two, ← hp]
    congr 1
    have := D.cod_conj p (p⁻¹ * D.c)
    rw [← this]; congr 1; simp [y]
  let a := D.lab hM y
  obtain ⟨f0, q, α, Ce, te, hα, hPf, hCe, hte, hse, hce, hsum, hloc⟩ := QDat.sec (D := D) NCL.bgSplit hM (a := a) (D.lab_per hM y) (by rw [pr_lab, hrp]; exact inv_mul_cancel D.c)
    (by rw [sum_lab]; exact hcy)
  have ha1 : (a (1 : ℕ))⁻¹ = p := by
    have := D.lab_succ hM y 0
    rw [Fin.val_zero, Nat.cast_zero, zero_add] at this
    change (D.lab hM y ((1 : ℕ) : ℤ))⁻¹ = p
    rw [Nat.cast_one, this, inv_inv]; rfl
  obtain ⟨φJ, hφJ⟩ := D.exists_phiJ
  set v' := α • D.v with hv'
  have hreg := D.v_smul_reg hα
  have hNpos : 0 < Fintype.card W := Fintype.card_pos
  set N := Fintype.card W with hN
  have hh := D.h_ge
  have hdir : ∀ j, D.d j ≠ D.h → D.P v' j = 0 := fun j hj => by rw [hv', D.P_smul, D.P_v j hj, mul_zero]
  have hPs : ∀ (s : ℂ) z, (fun j => s ^ D.d j * D.P z j) = D.P (s • z) := fun s z => funext fun j => (D.P_smul s z j).symm
  obtain ⟨hJ0, hJd⟩ := onLine_deg φJ q (D.P v') (d := D.d) (h := D.h) (N := N * ∑ j, (D.d j - 1)) (by omega) (fun j => by have := D.d_ge j; omega) hdir
    (by rw [hφJ]; exact pow_ne_zero _ (D.det_J_ne_zero v' hreg)) (fun s z => by
      obtain ⟨x, rfl⟩ := D.P_surj z
      rw [hPs, hφJ, hφJ, D.det_J_smul, mul_pow, ← pow_mul, mul_comm (∑ j, (D.d j - 1))])
  set ΦJ := onLine φJ q (D.P v') with hΦJ
  let w : ℕ → ℂ := fun i => ⟨0, st 2 i⟩
  have hns : ∀ i < 2, ∀ᶠ u in 𝓝[≠] (w i), Complex.exp u ^ 2 ≠ 1 := by
    intro i hi
    have h2 : (Polynomial.X ^ 2 - 1 : Polynomial ℂ) ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by omega) (1 : ℂ)
    obtain ⟨h3, h4⟩ := root_order h2 (w i)
    obtain ⟨K, hK⟩ := h4.bound
    filter_upwards [hK, self_mem_nhdsWithin] with u hu hu' h5
    have h6 : (Polynomial.X ^ 2 - 1 : Polynomial ℂ).eval (Complex.exp u) = 0 := by simp [h5]
    rw [h6, norm_zero, mul_zero] at hu
    have h7 : 0 < ‖u - w i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu')
    have h8 := Real.rpow_pos_of_pos h7 ((((Polynomial.X ^ 2 - 1 : Polynomial ℂ).rootMultiplicity (Complex.exp (w i)) : ℕ) : ℝ))
    rw [Real.norm_of_nonneg h8.le] at hu
    linarith
  have hevJ : ∀ i < 2, (fun u => ΦJ.eval (Complex.exp u)) =ᶠ[𝓝[≠] (w i)] fun u => (D.J (f0 u)).det ^ N := fun i hi => by
    filter_upwards [hns i hi] with u hu
    rw [hΦJ, onLine_eval, ← hPf u hu, hφJ]
  -- the local coordinates
  have hL : ∀ i < 2, ∃ (ξ : ℂ → Fin n → ℂ) (ξ0 : Fin n → ℂ), (∀ k, (fun u => ξ u k) =O[𝓝[≠] (w i)] fun u => ‖u - w i‖ ^ te i k) ∧
      (∀ k, Tendsto (fun u => ξ u k) (𝓝[≠] (w i)) (𝓝 (ξ0 k))) ∧ (∀ k, te i k ≠ 0 → ξ0 k = 0) ∧ f0 =ᶠ[𝓝[≠] (w i)] fun u => Ce i *ᵥ ξ u := by
    intro i hi
    obtain ⟨φ, hφ, hf⟩ := hloc i hi
    have hψ : ∀ k, Tendsto (fun u => φ k (Complex.exp u)) (𝓝[≠] (w i)) (𝓝 (φ k (Complex.exp (w i)))) := fun k => by
      have h2 : ContinuousAt (fun u => φ k (Complex.exp u)) (w i) := ContinuousAt.comp (f := Complex.exp) (g := φ k) (hφ k).continuousAt Complex.continuous_exp.continuousAt
      exact h2.tendsto.mono_left nhdsWithin_le_nhds
    have hO : ∀ k, (fun u => Complex.exp (te i k * Complex.log (u - w i)) * φ k (Complex.exp u)) =O[𝓝[≠] (w i)] fun u => ‖u - w i‖ ^ te i k := by
      intro k
      have hσO : (fun u => Complex.exp (te i k * Complex.log (u - w i))) =O[𝓝[≠] (w i)] fun u => ‖u - w i‖ ^ te i k := by
        refine IsBigO.of_bound 1 ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        have : 0 < ‖u - w i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu)
        rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Complex.norm_exp, Real.rpow_def_of_pos this]
        refine le_of_eq ?_
        congr 1; simp [Complex.log_re, mul_comm]
      simpa using hσO.mul ((hψ k).isBigO_one ℝ)
    refine ⟨fun u k => Complex.exp (te i k * Complex.log (u - w i)) * φ k (Complex.exp u), fun k => if te i k = 0 then φ k (Complex.exp (w i)) else 0, hO, fun k => ?_, fun k hk => if_neg hk, ?_⟩
    · beta_reduce
      split_ifs with hk
      · simp only [hk, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]; exact hψ k
      · refine (hO k).trans_tendsto ?_
        have h3 : 0 < te i k := lt_of_le_of_ne (hte i k).1 (Ne.symm hk)
        have h4 := (Real.continuousAt_rpow_const 0 (te i k) (Or.inr h3.le)).tendsto
        rw [Real.zero_rpow h3.ne'] at h4
        exact h4.comp ((rho_lim (w i)).mono_right nhdsWithin_le_nhds)
    · have hS : hs' 2 i ∈ 𝓝 (w i) := (strip_open _ _).mem_nhds ⟨by change _ < st 2 i; linarith [(piM hM).1], by change st 2 i < _; linarith [(piM hM).1]⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds hS] with u hu using hf u hu
  let B : ℕ → ℝ := fun i => ∑ k, bb (te i) k
  have hJr : ∀ i < 2, (N : ℝ) * B i ≤ ΦJ.rootMultiplicity (Complex.exp (w i)) := by
    intro i hi
    obtain ⟨ξ, ξ0, h1, -, -, hfξ⟩ := hL i hi
    refine (pow_order hNpos.ne' hJ0 rfl (hevJ i hi)).1 ?_
    have h2 := jac_order (f := D.p) (r := D.R (a i)⁻¹) (C := Ce i) (te := te i) (ρ := fun u => ‖u - w i‖) (l := 𝓝[≠] (w i)) (ξ := ξ) (fun j x => D.inv_p j _ x) (hCe i) (fun k => (hte i k).1) (hse i) (rho_lim _) h1
    exact (hfξ.mono fun u hu => by beta_reduce at hu ⊢; rw [hu]; rfl).trans_isBigO h2
  have hdist : Complex.exp (w 0) ≠ Complex.exp (w 1) := by
    have e0 : Complex.exp (w 0) = 1 := by
      rw [show w 0 = 0 from Complex.ext rfl (by simp [w, st])]; exact Complex.exp_zero
    have e1 : Complex.exp (w 1) = -1 := by
      rw [show w 1 = Real.pi * Complex.I from Complex.ext (by simp [w]) (by simp [w, st]), Complex.exp_pi_mul_I]
    rw [e0, e1]; norm_num
  have hmult : ΦJ.rootMultiplicity (Complex.exp (w 0)) + ΦJ.rootMultiplicity (Complex.exp (w 1)) ≤ ΦJ.natDegree := by
    have h1 : ∑ x ∈ ({Complex.exp (w 0), Complex.exp (w 1)} : Finset ℂ), ΦJ.rootMultiplicity x ≤ ∑ x ∈ {Complex.exp (w 0), Complex.exp (w 1)} ∪ ΦJ.roots.toFinset, ΦJ.roots.count x := by
      refine (Finset.sum_congr rfl fun x _ => (Polynomial.count_roots ΦJ).symm).le.trans (Finset.sum_le_sum_of_subset Finset.subset_union_left)
    rw [Multiset.sum_count_eq_card (fun x hx => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hx)), Finset.sum_pair hdist] at h1
    exact h1.trans (Polynomial.card_roots' ΦJ)
  have hhR : (0 : ℝ) < D.h := D.hpos
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hBcod : ∀ i, B i = D.cod (a i)⁻¹ - ∑ k, te i k := by
    intro i
    rw [hce i, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold bb; split_ifs with h
    · rw [h, sub_zero]
    · rfl
  have hBsum : B 0 + B 1 = (∑ j, ((D.d j : ℝ) - 1)) / D.h := by
    have h1 : D.cod (a (0 : ℕ))⁻¹ + D.cod (a (1 : ℕ))⁻¹ = Fintype.card (Fin n) := by
      have h2 := sum_lab (D := D.toRp) hM y
      rw [hcy] at h2
      have h3 := D.sum_shift (a := a) (M := 2) (D.lab_per hM y)
      have h4 : ∑ i ∈ Finset.range 2, D.cod (a ((i : ℕ) : ℤ)) = Fintype.card (Fin n) := by rw [← h3]; exact h2
      rw [Finset.sum_range_succ, Finset.sum_range_one] at h4
      rw [cod_inv, cod_inv]; exact h4
    have h2 : ∑ k, te 0 k + ∑ k, te 1 k = ∑ j, (D.h + 1 - D.d j : ℝ) / D.h := by
      have h3 := hsum
      rw [Finset.sum_range_succ, Finset.sum_range_one] at h3
      rw [← h3]; rfl
    have h5 : (D.cod (a (0 : ℕ))⁻¹ : ℝ) + D.cod (a (1 : ℕ))⁻¹ = n := by rw [← Nat.cast_add, h1, Fintype.card_fin]
    rw [hBcod, hBcod]
    have h6 : ∑ j, (D.h + 1 - D.d j : ℝ) / D.h = n - (∑ j, ((D.d j : ℝ) - 1)) / D.h := by
      rw [← Finset.sum_div, eq_sub_iff_add_eq, ← add_div, ← Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl fun j _ => show ((D.h : ℝ) + 1 - D.d j + (D.d j - 1)) = D.h by ring]
      simp; field_simp
    rw [h6] at h2; linarith
  have hdegJ : (ΦJ.natDegree : ℝ) = N * B 0 + N * B 1 := by
    have h1 : (D.h : ℝ) * ΦJ.natDegree = N * ∑ j, ((D.d j : ℝ) - 1) := by
      have h2 : ((D.h * ΦJ.natDegree : ℕ) : ℝ) = ((N * ∑ j, (D.d j - 1) : ℕ) : ℝ) := by rw [hJd]
      push_cast at h2
      rw [h2]; congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [Nat.cast_sub (by have := D.d_ge j; omega), Nat.cast_one]
    rw [← mul_add, hBsum]
    refine mul_left_cancel₀ hhR.ne' (h1.trans ?_)
    field_simp
  have heq : (ΦJ.rootMultiplicity (Complex.exp (w 1)) : ℝ) = N * B 1 := by
    have h0 := hJr 0 (by norm_num); have h1 := hJr 1 (by norm_num)
    have h2 : (ΦJ.rootMultiplicity (Complex.exp (w 0)) : ℝ) + ΦJ.rootMultiplicity (Complex.exp (w 1)) ≤ ΦJ.natDegree := by exact_mod_cast hmult
    rw [hdegJ] at h2; linarith
  obtain ⟨ξ, ξ0, h1, h2, h3, hfξ⟩ := hL 1 (by norm_num)
  refine ⟨w 1, Ce 1, te 1, ξ, ξ0, hCe 1, fun k => (hte 1 k).1, by rw [← hse 1, ha1], h1, h2, h3, ?_⟩
  have h4 := (pow_order hNpos.ne' hJ0 rfl (hevJ 1 (by norm_num))).2.2 heq
  have h5 : (fun u => (D.J (f0 u)).det) =ᶠ[𝓝[≠] (w 1)] fun u => (D.J (Ce 1 *ᵥ ξ u)).det := hfξ.mono fun u hu => by beta_reduce at hu ⊢; rw [hu]
  exact h4.trans h5.isBigO

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Filter Topology Asymptotics

namespace ComplexParking

open NCL NCL.CRG NCL.CRG.Rp

open NCL.Dat (hom_eval grad)

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

local notation "S" => MvPolynomial (Fin n) ℂ

/-- a map with an invertible Jacobian matrix is injective near the point -/
theorem inj_near (φ : Fin n → S) (z : Fin n → ℂ) (h : (Jac φ z).det ≠ 0) : ∃ V ∈ 𝓝 z, Set.InjOn (fun (y : Fin n → ℂ) (i : Fin n) => eval y (φ i)) V := by
  let Φ : (Fin n → ℂ) → Fin n → ℂ := fun z i => eval z (φ i)
  have hder : HasStrictFDerivAt Φ (LinearMap.toContinuousLinearMap (Jac φ z).mulVecLin) z := by
    rw [hasStrictFDerivAt_pi']
    intro j
    refine (NCL.hasStrictFDerivAt_eval (φ j) z).congr_fderiv ?_
    ext v
    simp [mulVec, dotProduct, Jac, grad]
  let L : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) := (LinearEquiv.ofInjectiveEndo (Jac φ z).mulVecLin (LinearMap.ker_eq_bot.mp (by
    rw [LinearMap.ker_eq_bot']; intro x hx
    exact Matrix.eq_zero_of_mulVec_eq_zero h hx))).toContinuousLinearEquiv
  have h1 : HasStrictFDerivAt Φ (L : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) z := hder.congr_fderiv (by ext; rfl)
  exact ⟨_, (h1.toOpenPartialHomeomorph Φ).open_source.mem_nhds h1.mem_toOpenPartialHomeomorph_source, (h1.toOpenPartialHomeomorph Φ).injOn⟩

/-- **the stabilizer theorem**: a subgroup `U ≤ W` with basic invariants that contains `p`, where `p` and `p⁻¹ c` have codimensions with the sum `n`, contains each element of `W` that fixes `Fix p` pointwise -/
theorem stab_in (hW : IsFinIrr W) {f : Fin n → S} {d : Fin n → ℕ} {θ : Fin n → Fin n → S} {ds : Fin n → ℕ}
    (hf : BasicInv W f d) (hθ : BasicFields W f θ ds) {h : ℕ} (hd : ∀ i, d i ≤ h) {c : W}
    (hc : IsRegFor W c (Complex.exp (2 * Real.pi * Complex.I / h))) {p : W} (hp : (1 - mat p).rank + (1 - mat (p⁻¹ * c)).rank = n)
    {U : Subgroup (GL (Fin n) ℂ)} (hle : U ≤ W) {f' : Fin n → S} {d' : Fin n → ℕ} (hf' : BasicInv U f' d') (hpU : (p : GL (Fin n) ℂ) ∈ U)
    {g : W} (hg : ∀ y : Fin n → ℂ, mat p *ᵥ y = y → mat g *ᵥ y = y) : (g : GL (Fin n) ℂ) ∈ U := by
  classical
  haveI := hW.finite
  haveI := Fintype.ofFinite W
  have hfin' : Finite U := Finite.of_injective _ (Subgroup.inclusion_injective hle)
  obtain ⟨v, hv, hcv⟩ := hc
  have hd2 := degree_ge_two hW hf hθ hv
  obtain ⟨w1, hw1⟩ := hW.nontriv
  have hv0 : v ≠ 0 := fun h0 => hw1 (hv w1 (by rw [h0, mulVec_zero]))
  haveI hne : Nonempty (Fin n) := by
    by_contra h; rw [not_nonempty_iff] at h
    exact hv0 (Subsingleton.elim _ _)
  let D : QDat (Fin n) W :=
    { ρ := (Units.coeHom (Matrix (Fin n) (Fin n) ℂ)).comp W.subtype, c := c, p := f, q := θ, gen := fun p hp => hf.gen p hp, qgen := fun F hF => hθ.gen F hF,
      d := d, m := fun j => ds j + 1, h := h, hom := hf.hom, inv := fun w x j => hf.inv j w x, qhom := hθ.hom, qinv := fun w x j => hθ.equiv j w x,
      d_ge := hd2, d_le := hd, h_ge := (hd2 hne.some).trans (hd _), v := v, cv := hcv, v_reg := hv }
  have hR : ∀ w, D.R w = mat w := fun _ => rfl
  have hD : ∀ w, D.cod w = (1 - mat w).rank := fun w => cod_rank' hR w
  obtain ⟨w1, C, te, ξ, ξ0, hC, ht, hs, hξ, hlim, hz, hord⟩ := punct D (p := p) (by rw [hD, hD, Fintype.card_fin]; exact hp)
  set l := 𝓝[≠] w1 with hl
  have hs' : mat p * C = C * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * te k)) := hs
  have hU2 := jac_order (f := f') (r := mat p) (fun i x => hf'.inv i ⟨p.1, hpU⟩ x) hC ht hs' (rho_lim w1) hξ
  -- the change of the invariants
  have hinv' : ∀ i, IsInv U (f i) := fun i w x => hf.inv i ⟨w.1, hle w.2⟩ x
  choose φ hφ using fun i => hf'.gen (f i) (hinv' i)
  let P' : (Fin n → ℂ) → Fin n → ℂ := fun x i => eval x (f' i)
  have hP'c : Continuous P' := continuous_pi fun k => MvPolynomial.continuous_eval (f' k)
  have hchain : ∀ x, Jac f x = Jac φ (P' x) * Jac f' x := by
    intro x; ext i s
    change eval x (pderiv s (f i)) = _
    rw [hφ i, NCBez.pderiv_aeval, map_sum, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun t _ => by rw [map_mul, eval_aeval]; rfl
  obtain ⟨mm, hmm⟩ := Jac_poly φ
  set y0 := C *ᵥ ξ0 with hy0
  have hx : Tendsto (fun u => C *ᵥ ξ u) l (𝓝 y0) := by
    have h1 : Tendsto ξ l (𝓝 ξ0) := tendsto_pi_nhds.mpr hlim
    have h2 : Continuous fun y : Fin n → ℂ => C *ᵥ y := Continuous.matrix_mulVec continuous_const continuous_id
    exact (h2.tendsto ξ0).comp h1
  have hy0p : mat p *ᵥ y0 = y0 := by
    rw [hy0, mulVec_mulVec, hs', ← mulVec_mulVec]; congr 1; funext k
    rw [mulVec_diagonal]
    by_cases hk : te k = 0
    · rw [hk]; simp
    · rw [hz k hk, mul_zero]
  have hpos : ∀ᶠ u in l, 0 < ‖u - w1‖ := (rho_lim w1).eventually self_mem_nhdsWithin
  have hM0 : (Jac φ (P' y0)).det ≠ 0 := by
    intro h0
    have h1 : Tendsto (fun u => (Jac φ (P' (C *ᵥ ξ u))).det) l (𝓝 0) := by
      have h2 : Continuous fun x => (Jac φ (P' x)).det := by
        have : (fun x => (Jac φ (P' x)).det) = fun x => eval (P' x) mm := funext fun x => (hmm _).symm
        rw [this]; exact (MvPolynomial.continuous_eval mm).comp hP'c
      have h3 := (h2.tendsto y0).comp hx
      rw [h0] at h3; exact h3
    have h2 : (fun u => (Jac f (C *ᵥ ξ u)).det) =o[l] fun u => ‖u - w1‖ ^ (∑ k, bb te k) := by
      have h3 := ((isLittleO_one_iff ℝ).mpr h1).mul_isBigO hU2
      simp only [one_mul] at h3
      exact h3.congr_left fun u => by rw [hchain, det_mul]
    have h3 := hord.trans_isLittleO h2
    refine isLittleO_irrefl ?_ h3
    exact (hpos.mono fun u hu => (Real.rpow_pos_of_pos hu _).ne').frequently
  obtain ⟨V, hV, hVi⟩ := inj_near φ (P' y0) hM0
  have hgc : Continuous fun y : Fin n → ℂ => mat g *ᵥ y := Continuous.matrix_mulVec continuous_const continuous_id
  have e1 : ∀ᶠ u in l, P' (C *ᵥ ξ u) ∈ V := ((hP'c.tendsto y0).comp hx).eventually hV
  have e2 : ∀ᶠ u in l, P' (mat g *ᵥ (C *ᵥ ξ u)) ∈ V := by
    have h1 := ((hP'c.comp hgc).tendsto y0).comp hx
    have h2 : (P' ∘ fun y => mat g *ᵥ y) y0 = P' y0 := by change P' (mat g *ᵥ y0) = _; rw [hg y0 hy0p]
    rw [h2] at h1; exact h1.eventually hV
  have e3 : ∀ᶠ u in l, (D.J (C *ᵥ ξ u)).det ≠ 0 := by
    obtain ⟨K, hK⟩ := hord.bound
    filter_upwards [hK, hpos] with u hu hu' h0
    rw [h0, norm_zero, mul_zero] at hu
    have := Real.rpow_pos_of_pos hu' (∑ k, bb te k)
    rw [Real.norm_of_nonneg this.le] at hu; linarith
  obtain ⟨u, ⟨h1, h2⟩, h3⟩ := ((e1.and e2).and e3).exists
  set x := C *ᵥ ξ u
  have h4 := hVi h2 h1 (funext fun i => by
    beta_reduce
    rw [show eval (P' (mat g *ᵥ x)) (φ i) = eval (mat g *ᵥ x) (f i) by conv_rhs => rw [hφ i, eval_aeval],
      show eval (P' x) (φ i) = eval x (f i) by conv_rhs => rw [hφ i, eval_aeval], hf.inv i g x])
  obtain ⟨w', hw'⟩ := orbit_inv hfin' hf' (x := x) (x' := mat g *ᵥ x) fun i => (congrFun h4 i).symm
  have h5 : (⟨w'.1, hle w'.2⟩ : W)⁻¹ * g = 1 := D.stab_of_J h3 _ (by
    change mat ((⟨w'.1, hle w'.2⟩ : W)⁻¹ * g) *ᵥ x = x
    rw [mat_mulVec, ← hw']
    change mat (⟨w'.1, hle w'.2⟩ : W)⁻¹ *ᵥ (mat (⟨w'.1, hle w'.2⟩ : W) *ᵥ x) = x
    rw [← mat_mulVec, inv_mul_cancel]; change (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ x = x; exact one_mulVec x)
  have h6 := congrArg Subtype.val (inv_mul_eq_one.mp h5)
  have h7 : w'.1 = g.1 := h6
  rw [← h7]; exact w'.2

/-- the reflections of a list generate the stabilizer, for the root of unity `exp(2 pi i/h)` -/
theorem parabolic_exp (hW : IsFinIrr W) {f : Fin n → S} {d : Fin n → ℕ} {θ : Fin n → Fin n → S} {ds : Fin n → ℕ}
    (hf : BasicInv W f d) (hθ : BasicFields W f θ ds) {h : ℕ} (hd : ∀ i, d i ≤ h) {c : W}
    (hc : IsRegFor W c (Complex.exp (2 * Real.pi * Complex.I / h))) {p : W} (hp : (1 - mat p).rank + (1 - mat (p⁻¹ * c)).rank = n)
    {k : ℕ} {t : Fin k → W} (ht : ∀ i, IsRefl (t i)) (hpt : p ∈ Subgroup.closure (Set.range t))
    {g : W} (hg : ∀ y : Fin n → ℂ, mat p *ᵥ y = y → mat g *ᵥ y = y) : g ∈ Subgroup.closure (Set.range t) := by
  obtain ⟨f', d', hf'⟩ := closure_basic hW.finite ht
  set K : Set (GL (Fin n) ℂ) := Set.range fun i => ((t i : W) : GL (Fin n) ℂ)
  have hle : Subgroup.closure K ≤ W := (Subgroup.closure_le W).mpr (by rintro _ ⟨i, rfl⟩; exact (t i).2)
  have h2 : (Subgroup.closure (Set.range t)).map W.subtype = Subgroup.closure K := by
    rw [MonoidHom.map_closure, ← Set.range_comp]; rfl
  have h3 : (p : GL (Fin n) ℂ) ∈ Subgroup.closure K := by rw [← h2]; exact ⟨p, hpt, rfl⟩
  have h4 := stab_in hW hf hθ hd hc hp hle hf' h3 hg
  rw [← h2] at h4
  obtain ⟨g', hg', hgg⟩ := h4
  rwa [← Subtype.ext hgg]

namespace CoxC

variable {h : ℕ} {ρ : ℂ} {c : W}

/-- **Lemma 11, first sentence, general form**: `p` in `[1,c]`, `t_1..t_k` reflections of `W` whose group contains `p`; then this group contains each element that fixes `Fix p` pointwise -/
theorem parabolic_le (H : CoxC W h ρ c) (hW : IsFinIrr W) (hh : 0 < h) {p : W} (hp : p ∈ NCpart c) {k : ℕ} {t : Fin k → W} (ht : ∀ i, IsRefl (t i))
    (hpt : p ∈ Subgroup.closure (Set.range t)) {g : W} (hg : ∀ y : Fin n → ℂ, mat p *ᵥ y = y → mat g *ᵥ y = y) : g ∈ Subgroup.closure (Set.range t) := by
  haveI := hW.finite
  haveI := Fintype.ofFinite W
  obtain ⟨τ, hτ⟩ := exists_tau hh H.prim
  obtain ⟨f, d, θ, ds, hf, hθ, hd⟩ := H.basic
  obtain ⟨hf', hθ'⟩ := t_basic τ hf hθ
  have h1 := t_reg τ H.reg
  rw [hτ] at h1
  have hp1 := (H.mem_NC hW hh p).mp hp
  rw [Rep_cod, Rep_cod, Fintype.card_fin] at hp1
  have hmap : (Subgroup.closure (Set.range t)).map (ti τ W).toMonoidHom = Subgroup.closure (Set.range fun i => ti τ W (t i)) := by
    rw [MonoidHom.map_closure, ← Set.range_comp]; rfl
  have h2 := parabolic_exp (t_fin τ hW) hf' hθ' hd h1 (p := ti τ W p) (by rw [← map_inv, ← map_mul, ti_refl, ti_refl]; exact hp1) (t := fun i => ti τ W (t i))
    (fun i => (ti_refl' τ _).mpr (ht i)) (by rw [← hmap]; exact ⟨p, hpt, rfl⟩) (g := ti τ W g) (fun y hy => by
      have h3 : y = tv τ (tv τ.symm y) := (tv_symm τ y).symm
      rw [h3, ti_act] at hy ⊢
      have h4 := congrArg (tv τ.symm) hy
      rw [symm_tv, symm_tv] at h4
      rw [hg _ h4])
  rw [← hmap] at h2
  obtain ⟨g', hg', hgg⟩ := h2
  rwa [← (ti τ W).injective hgg]

theorem rlen_mul (p q : W) : rlen (p * q) ≤ rlen p + rlen q := by
  unfold rlen
  rw [ENat.iInf_add]
  refine le_iInf fun l => ?_
  rw [ENat.add_iInf]
  refine le_iInf fun l' => ?_
  have h1 := rlen_le (w := p * q) (l := l.1 ++ l'.1) (fun x hx => by
    rcases List.mem_append.mp hx with h | h
    · exact l.2.1 x h
    · exact l'.2.1 x h) (by rw [List.prod_append, l.2.2, l'.2.2])
  rw [List.length_append, Nat.cast_add] at h1; exact h1

theorem isRefl_conj {t : W} (ht : IsRefl t) (g : W) : IsRefl (g * t * g⁻¹) := by
  have h1 : 1 - mat (g * t * g⁻¹) = mat g * (1 - mat t) * mat g⁻¹ := by
    rw [mul_sub, sub_mul, mul_one, ← mat_mul, ← mat_mul, ← mat_mul, mul_inv_cancel]; rfl
  have hu : ∀ g : W, IsUnit (mat g).det := fun g => by
    rw [← Matrix.isUnit_iff_isUnit_det]; exact (g : GL (Fin n) ℂ).isUnit
  rw [IsRefl, h1, Matrix.rank_mul_eq_left_of_isUnit_det _ _ (hu _), Matrix.rank_mul_eq_right_of_isUnit_det _ _ (hu _)]; exact ht

/-- each reflection of a shortest factorization of `p` is below `p` -/
theorem below_of_mem {p : W} {l : List W} (hl : ∀ x ∈ l, IsRefl x) (hp : l.prod = p) (hlen : (l.length : ℕ∞) = rlen p) {t : W} (ht : t ∈ l) : absLe t p := by
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem ht
  have htr := hl t ht
  have h1 : rlen (t⁻¹ * p) ≤ ((l1.length + l2.length : ℕ) : ℕ∞) := by
    have h2 := rlen_le (w := t⁻¹ * p) (l := l1.map (fun x => t⁻¹ * x * t⁻¹⁻¹) ++ l2) (fun x hx => by
      rcases List.mem_append.mp hx with h | h
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
        exact isRefl_conj (hl y (by simp [hy])) t⁻¹
      · exact hl x (by simp [h])) (by
      have h3 : (l1.map fun x => t⁻¹ * x * t⁻¹⁻¹).prod = t⁻¹ * l1.prod * t⁻¹⁻¹ := (map_list_prod (MulAut.conj t⁻¹) l1).symm
      rw [List.prod_append, h3, ← hp, List.prod_append, List.prod_cons]; group)
    rwa [List.length_append, List.length_map] at h2
  have h3 : rlen t ≤ 1 := by
    have := rlen_le (w := t) (l := [t]) (fun x hx => by rw [List.mem_singleton.mp hx]; exact htr) (by simp)
    simpa using this
  refine le_antisymm ?_ ?_
  · rw [← hlen]
    refine (add_le_add h3 h1).trans (le_of_eq ?_)
    simp only [List.length_append, List.length_cons]; push_cast; ring
  · have := rlen_mul t (t⁻¹ * p); rwa [mul_inv_cancel_left] at this

/-- elements below `p` in `[1,c]` are in `[1,c]` -/
theorem mem_of_below (H : CoxC W h ρ c) (hW : IsFinIrr W) (hh : 0 < h) {p t : W} (hp : p ∈ NCpart c) (ht : absLe t p) : t ∈ NCpart c := by
  have hp1 : rlen p + rlen (p⁻¹ * c) = n := hp
  have ht1 : rlen t + rlen (t⁻¹ * p) = rlen p := ht
  refine le_antisymm ?_ ?_
  · have h1 := rlen_mul (t⁻¹ * p) (p⁻¹ * c)
    rw [show t⁻¹ * p * (p⁻¹ * c) = t⁻¹ * c by group] at h1
    refine (add_le_add le_rfl h1).trans ?_
    rw [← add_assoc, ht1, hp1]
  · have := rlen_mul t (t⁻¹ * c)
    rwa [mul_inv_cancel_left, H.rlen_c hW hh] at this

/-- **Lemma 11, first sentence**: `p` in `[1,c]`; the reflections `t ≤ p` generate the pointwise stabilizer of `Fix p`; the reflections of each shortest factorization of `p` generate it already -/
theorem parabolic (H : CoxC W h ρ c) (hW : IsFinIrr W) (hh : 0 < h) {p : W} (hp : p ∈ NCpart c) :
    (∀ g : W, g ∈ Subgroup.closure {t : W | IsRefl t ∧ absLe t p} ↔ ∀ y : Fin n → ℂ, mat p *ᵥ y = y → mat g *ᵥ y = y) ∧
    ∀ {k : ℕ} {t : Fin k → W}, (∀ i, IsRefl (t i)) → (List.ofFn t).prod = p → (k : ℕ∞) = rlen p →
      ∀ g : W, g ∈ Subgroup.closure (Set.range t) ↔ ∀ y : Fin n → ℂ, mat p *ᵥ y = y → mat g *ᵥ y = y := by
  -- the elements below `p` fix `Fix p`
  have hup : ∀ T : Set W, T ⊆ {t : W | IsRefl t ∧ absLe t p} → ∀ g ∈ Subgroup.closure T, ∀ y : Fin n → ℂ, mat p *ᵥ y = y → mat g *ᵥ y = y := by
    intro T hT g hg y hy
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact (H.order hW hh (H.mem_of_below hW hh hp (hT hx).2) hp).1.mp (hT hx).2 y hy
    | one => change (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ y = y; exact one_mulVec y
    | mul a b _ _ ha hb => rw [mat_mulVec, hb, ha]
    | inv a _ ha => exact mat_inv_mulVec ha
  have hlist : ∀ {k : ℕ} {t : Fin k → W}, (∀ i, IsRefl (t i)) → (List.ofFn t).prod = p → (k : ℕ∞) = rlen p → Set.range t ⊆ {t : W | IsRefl t ∧ absLe t p} := by
    rintro k t ht htp hk _ ⟨i, rfl⟩
    exact ⟨ht i, below_of_mem (l := List.ofFn t) (fun x hx => by obtain ⟨j, rfl⟩ := (List.mem_ofFn' t x).mp hx; exact ht j) htp (by rw [List.length_ofFn, hk]) ((List.mem_ofFn' t _).mpr ⟨i, rfl⟩)⟩
  have hmem : ∀ {k : ℕ} {t : Fin k → W}, (List.ofFn t).prod = p → p ∈ Subgroup.closure (Set.range t) := by
    intro k t htp
    rw [← htp]
    exact Subgroup.list_prod_mem _ fun x hx => Subgroup.subset_closure ((List.mem_ofFn' t x).mp hx)
  refine ⟨fun g => ⟨hup _ subset_rfl g, fun hg => ?_⟩, fun {k t} ht htp hk g => ⟨hup _ (hlist ht htp hk) g, H.parabolic_le hW hh hp ht (hmem htp)⟩⟩
  -- a shortest factorization
  have hfin : rlen p ≠ ⊤ := fun h6 => by
    have hp1 : rlen p + rlen (p⁻¹ * c) = n := hp
    rw [h6, top_add] at hp1; exact ENat.top_ne_coe n hp1
  haveI : Nonempty {l : List W // (∀ x ∈ l, IsRefl x) ∧ l.prod = p} := by
    by_contra hne; rw [not_nonempty_iff] at hne
    exact hfin (by unfold rlen; exact iInf_of_empty _)
  obtain ⟨⟨l, hl1, hl2⟩, hl⟩ := ENat.exists_eq_iInf fun l : {l : List W // (∀ x ∈ l, IsRefl x) ∧ l.prod = p} => (l.1.length : ℕ∞)
  have ht : ∀ i, IsRefl (l.get i) := fun i => hl1 _ (l.get_mem i)
  have htp : (List.ofFn l.get).prod = p := by rw [List.ofFn_get]; exact hl2
  exact Subgroup.closure_mono (hlist ht htp hl) (H.parabolic_le hW hh hp ht (hmem htp) hg)

end CoxC

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

namespace ComplexParking

open NCL NCL.CRG

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

/-- **LEMMA 11** for each finite irreducible complex reflection group with (C): `[1,c]` with the absolute order.
(a) for `p` in `[1,c]` the reflections `t ≤ p` generate the pointwise stabilizer of `Fix p`; the reflections of each shortest factorization of `p` generate it already;
(b) `p ↦ Fix p` is injective on `[1,c]` and reverses the order;
(c) the parking functions are the chains of cosets, with the action of `W` -/
theorem reflection_lattice (hW : IsCRG W) {h : ℕ} (hh : 0 < h) {ρ : ℂ} {c : W} (H : IsCox W h ρ c) :
    (∀ p ∈ NCpart c, (∀ g : W, g ∈ Subgroup.closure {t : W | IsRefl t ∧ absLe t p} ↔ ∀ y : Fin n → ℂ, mat p *ᵥ y = y → mat g *ᵥ y = y) ∧
      ∀ (k : ℕ) (t : Fin k → W), (∀ i, IsRefl (t i)) → (List.ofFn t).prod = p → (k : ℕ∞) = rlen p →
        ∀ g : W, g ∈ Subgroup.closure (Set.range t) ↔ ∀ y : Fin n → ℂ, mat p *ᵥ y = y → mat g *ᵥ y = y) ∧
    (∀ p ∈ NCpart c, ∀ q ∈ NCpart c, (absLe p q ↔ ∀ y : Fin n → ℂ, mat q *ᵥ y = y → mat p *ᵥ y = y) ∧
      ((∀ y : Fin n → ℂ, mat q *ᵥ y = y ↔ mat p *ᵥ y = y) → p = q)) ∧
    (∀ k : ℕ, 0 < k → Set.BijOn (toChain (k := k)) (LPark c k) (ChainPark c k) ∧
      ∀ (w : W) (a : Set W × (Fin (k + 1) → W)) (i : Fin k), toChain (Ract w a) i = {g | ∃ t ∈ toChain a i, g = w * t}) := by
  have H' := H.toCoxC hW
  exact ⟨fun p hp => ⟨(H'.parabolic hW.toIsFinIrr hh hp).1, fun k t => (H'.parabolic hW.toIsFinIrr hh hp).2⟩, fun p hp q hq => H'.order hW.toIsFinIrr hh hp hq,
    fun k hk => H'.chains hW.toIsFinIrr hh hk⟩

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

namespace ComplexParking

open NCL NCL.CRG

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

/-- basic invariants of a finite irreducible reflection group are algebraically independent; so no `f i` is 0 and each degree is positive -/
theorem basicInv_free (hW : IsCRG W) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hf : BasicInv W f d) :
    AlgebraicIndependent ℂ f ∧ (∀ i, f i ≠ 0) ∧ ∀ i, 0 < d i := by
  haveI := hW.finite
  haveI := Fintype.ofFinite W
  obtain ⟨f0, d0, θ, ds, hf0, hθ⟩ := exists_basic hW.toIsFinIrr hW.gen
  have hθ' := fields_change hf hf0 hθ
  let D : PDat (Fin n) W := { ρ := (Units.coeHom (Matrix (Fin n) (Fin n) ℂ)).comp W.subtype, c := 1, p := f, q := θ, gen := fun p hp => hf.gen p hp, qgen := fun F hF => hθ'.gen F hF }
  have h1 : AlgebraicIndependent ℂ f := D.aeval_inj
  exact ⟨h1, fun i => h1.ne_zero i, deg_pos hW.finite hf hθ'⟩

end ComplexParking

end

section

open MvPolynomial Module Matrix

namespace ComplexParking.Fam

open NCL NCL.CRG

local notation "S" => MvPolynomial (Fin 2) ℂ

variable (m : ℕ)

/-- the monomial 2 x 2 matrices whose entries are `m`-th roots of unity -/
def G : Subgroup (GL (Fin 2) ℂ) where
  carrier := {g | ∃ a b : ℂ, a ^ m = 1 ∧ b ^ m = 1 ∧ ((g : Matrix (Fin 2) (Fin 2) ℂ) = !![a, 0; 0, b] ∨ (g : Matrix (Fin 2) (Fin 2) ℂ) = !![0, a; b, 0])}
  one_mem' := ⟨1, 1, one_pow _, one_pow _, Or.inl (by ext i j; fin_cases i <;> fin_cases j <;> simp)⟩
  mul_mem' := by
    rintro g g' ⟨a, b, ha, hb, h⟩ ⟨a', b', ha', hb', h'⟩
    rcases h with h | h <;> rcases h' with h' | h'
    · exact ⟨a * a', b * b', by rw [mul_pow, ha, ha', one_mul], by rw [mul_pow, hb, hb', one_mul], Or.inl (by rw [Units.val_mul, h, h']; ext i j; fin_cases i <;> fin_cases j <;> simp)⟩
    · exact ⟨a * a', b * b', by rw [mul_pow, ha, ha', one_mul], by rw [mul_pow, hb, hb', one_mul], Or.inr (by rw [Units.val_mul, h, h']; ext i j; fin_cases i <;> fin_cases j <;> simp)⟩
    · exact ⟨a * b', b * a', by rw [mul_pow, ha, hb', one_mul], by rw [mul_pow, hb, ha', one_mul], Or.inr (by rw [Units.val_mul, h, h']; ext i j; fin_cases i <;> fin_cases j <;> simp)⟩
    · exact ⟨a * b', b * a', by rw [mul_pow, ha, hb', one_mul], by rw [mul_pow, hb, ha', one_mul], Or.inl (by rw [Units.val_mul, h, h']; ext i j; fin_cases i <;> fin_cases j <;> simp)⟩
  inv_mem' := by
    rintro g ⟨a, b, ha, hb, h⟩
    by_cases hm : m = 0
    · subst hm
      have hu := (g : GL (Fin 2) ℂ).isUnit
      rw [Matrix.isUnit_iff_isUnit_det] at hu
      rcases h with h | h
      · rw [h, det_fin_two_of] at hu
        have ha0 : a ≠ 0 := fun h0 => by simp [h0] at hu
        have hb0 : b ≠ 0 := fun h0 => by simp [h0] at hu
        refine ⟨a⁻¹, b⁻¹, pow_zero _, pow_zero _, Or.inl ?_⟩
        rw [Matrix.coe_units_inv]; refine Matrix.inv_eq_left_inv ?_
        rw [h]; ext i j; fin_cases i <;> fin_cases j <;> simp [ha0, hb0]
      · rw [h, det_fin_two_of] at hu
        have ha0 : a ≠ 0 := fun h0 => by simp [h0] at hu
        have hb0 : b ≠ 0 := fun h0 => by simp [h0] at hu
        refine ⟨b⁻¹, a⁻¹, pow_zero _, pow_zero _, Or.inr ?_⟩
        rw [Matrix.coe_units_inv]; refine Matrix.inv_eq_left_inv ?_
        rw [h]; ext i j; fin_cases i <;> fin_cases j <;> simp [ha0, hb0]
    have ha0 : a ≠ 0 := fun h0 => by rw [h0, zero_pow hm] at ha; exact zero_ne_one ha
    have hb0 : b ≠ 0 := fun h0 => by rw [h0, zero_pow hm] at hb; exact zero_ne_one hb
    rcases h with h | h
    · refine ⟨a⁻¹, b⁻¹, by rw [inv_pow, ha, inv_one], by rw [inv_pow, hb, inv_one], Or.inl ?_⟩
      rw [Matrix.coe_units_inv]; refine Matrix.inv_eq_left_inv ?_
      rw [h]; ext i j; fin_cases i <;> fin_cases j <;> simp [ha0, hb0]
    · refine ⟨b⁻¹, a⁻¹, by rw [inv_pow, hb, inv_one], by rw [inv_pow, ha, inv_one], Or.inr ?_⟩
      rw [Matrix.coe_units_inv]; refine Matrix.inv_eq_left_inv ?_
      rw [h]; ext i j; fin_cases i <;> fin_cases j <;> simp [ha0, hb0]

variable {m}

theorem root_ne (hm : m ≠ 0) {a : ℂ} (ha : a ^ m = 1) : a ≠ 0 := fun h0 => by rw [h0, zero_pow hm] at ha; exact zero_ne_one ha

/-- the diagonal elements -/
noncomputable def dg (hm : m ≠ 0) (a b : ℂ) (ha : a ^ m = 1) (hb : b ^ m = 1) : G m :=
  ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, 0; 0, b] (by rw [det_fin_two_of]; simp [root_ne hm ha, root_ne hm hb]), a, b, ha, hb, Or.inl rfl⟩

/-- the other elements -/
noncomputable def ad (hm : m ≠ 0) (a b : ℂ) (ha : a ^ m = 1) (hb : b ^ m = 1) : G m :=
  ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, a; b, 0] (by rw [det_fin_two_of]; simp [root_ne hm ha, root_ne hm hb]), a, b, ha, hb, Or.inr rfl⟩

theorem dg_mat (hm : m ≠ 0) (a b : ℂ) (ha : a ^ m = 1) (hb : b ^ m = 1) : mat (dg hm a b ha hb) = !![a, 0; 0, b] := rfl

theorem ad_mat (hm : m ≠ 0) (a b : ℂ) (ha : a ^ m = 1) (hb : b ^ m = 1) : mat (ad hm a b ha hb) = !![0, a; b, 0] := rfl

theorem mat_inj {w w' : G m} (h : mat w = mat w') : w = w' := Subtype.ext (Units.ext h)

theorem el (hm : m ≠ 0) (w : G m) : ∃ a b, ∃ (ha : a ^ m = 1) (hb : b ^ m = 1), w = dg hm a b ha hb ∨ w = ad hm a b ha hb := by
  obtain ⟨a, b, ha, hb, h⟩ := w.2
  exact ⟨a, b, ha, hb, h.imp (fun h => mat_inj h) fun h => mat_inj h⟩

theorem dg_vec (hm : m ≠ 0) (a b : ℂ) (ha : a ^ m = 1) (hb : b ^ m = 1) (x : Fin 2 → ℂ) : mat (dg hm a b ha hb) *ᵥ x = ![a * x 0, b * x 1] := by
  rw [dg_mat]; funext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

theorem ad_vec (hm : m ≠ 0) (a b : ℂ) (ha : a ^ m = 1) (hb : b ^ m = 1) (x : Fin 2 → ℂ) : mat (ad hm a b ha hb) *ᵥ x = ![a * x 1, b * x 0] := by
  rw [ad_mat]; funext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

theorem rank_one {A : Matrix (Fin 2) (Fin 2) ℂ} (h0 : A ≠ 0) (hd : A.det = 0) : A.rank = 1 := by
  have h1 : A.rank ≠ 0 := fun h => h0 (by
    have h2 : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h
    ext i j
    have h3 : A *ᵥ Pi.single j 1 ∈ LinearMap.range A.mulVecLin := ⟨_, rfl⟩
    rw [h2, Submodule.mem_bot] at h3
    have h4 := congrFun h3 i
    rwa [mulVec_single_one] at h4)
  have h2 : A.rank ≤ 2 := by simpa using A.rank_le_width
  have h3 : A.rank ≠ 2 := fun h => by
    have h4 : IsUnit A := Matrix.mulVec_surjective_iff_isUnit.mp (Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by rw [h, Fintype.card_fin]))
    rw [Matrix.isUnit_iff_isUnit_det, hd] at h4; exact not_isUnit_zero h4
  omega

theorem dg_refl (hm : m ≠ 0) {a : ℂ} (ha : a ^ m = 1) (h1 : a ≠ 1) : IsRefl (dg hm a 1 ha (one_pow m)) := by
  refine rank_one (fun h => h1 ?_) ?_
  · have := congrFun (congrFun h 0) 0
    rw [dg_mat] at this; simp [sub_eq_zero] at this; exact this.symm
  · rw [dg_mat, det_fin_two]; simp

theorem dg_refl' (hm : m ≠ 0) {b : ℂ} (hb : b ^ m = 1) (h1 : b ≠ 1) : IsRefl (dg hm 1 b (one_pow m) hb) := by
  refine rank_one (fun h => h1 ?_) ?_
  · have := congrFun (congrFun h 1) 1
    rw [dg_mat] at this; simp [sub_eq_zero] at this; exact this.symm
  · rw [dg_mat, det_fin_two]; simp

theorem ad_refl (hm : m ≠ 0) {a b : ℂ} (ha : a ^ m = 1) (hb : b ^ m = 1) (h1 : a * b = 1) : IsRefl (ad hm a b ha hb) := by
  refine rank_one (fun h => ?_) ?_
  · have := congrFun (congrFun h 0) 0
    rw [ad_mat] at this; simp at this
  · rw [ad_mat, det_fin_two]; simp [h1]

theorem fin (hm : m ≠ 0) : Finite (G m) := by
  haveI : NeZero m := ⟨hm⟩
  have h1 : ∀ a : ℂ, a ^ m = 1 → ∃ u : rootsOfUnity m ℂ, ((u : ℂˣ) : ℂ) = a := fun a ha => ⟨rootsOfUnity.mkOfPowEq a ha, rfl⟩
  refine Finite.of_surjective (fun q : (rootsOfUnity m ℂ × rootsOfUnity m ℂ) × Bool =>
    if q.2 then dg hm (q.1.1 : ℂˣ) (q.1.2 : ℂˣ) ((mem_rootsOfUnity' _ _).mp q.1.1.2) ((mem_rootsOfUnity' _ _).mp q.1.2.2)
    else ad hm (q.1.1 : ℂˣ) (q.1.2 : ℂˣ) ((mem_rootsOfUnity' _ _).mp q.1.1.2) ((mem_rootsOfUnity' _ _).mp q.1.2.2)) fun w => ?_
  obtain ⟨a, b, ha, hb, h⟩ := el hm w
  obtain ⟨u, rfl⟩ := h1 a ha
  obtain ⟨v, rfl⟩ := h1 b hb
  rcases h with rfl | rfl
  · exact ⟨((u, v), true), rfl⟩
  · exact ⟨((u, v), false), rfl⟩

theorem irr (hm : 2 ≤ m) : IsFinIrr (G m) := by
  have hm0 : m ≠ 0 := by omega
  have hz := Complex.isPrimitiveRoot_exp m hm0
  set z := Complex.exp (2 * Real.pi * Complex.I / m)
  have hz1 : z ≠ 1 := hz.ne_one (by omega)
  have h1m : (1 : ℂ) ^ m = 1 := one_pow m
  refine ⟨fin hm0, fun U hU => ?_, ⟨ad hm0 1 1 h1m h1m, fun h => ?_⟩⟩
  · by_cases hb : U = ⊥
    · exact Or.inl hb
    right
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hb
    have key : ∀ x ∈ U, x 0 ≠ 0 → U = ⊤ := by
      intro x hx h0
      have e0 : (![1, 0] : Fin 2 → ℂ) ∈ U := by
        have h2 := U.smul_mem ((z - 1) * x 0)⁻¹ (U.sub_mem (hU (dg hm0 z 1 hz.pow_eq_one h1m) x hx) hx)
        rw [dg_vec] at h2
        have h3 : (z - 1) * x 0 ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hz1) h0
        have h4 : ((z - 1) * x 0)⁻¹ • (![z * x 0, 1 * x 1] - x) = ![1, 0] := by
          funext i; fin_cases i
          · change ((z - 1) * x 0)⁻¹ * (z * x 0 - x 0) = 1
            rw [show z * x 0 - x 0 = (z - 1) * x 0 by ring]; exact inv_mul_cancel₀ h3
          · change ((z - 1) * x 0)⁻¹ * (1 * x 1 - x 1) = 0
            rw [one_mul, sub_self, mul_zero]
        rwa [h4] at h2
      have e1 : (![0, 1] : Fin 2 → ℂ) ∈ U := by
        have h2 := hU (ad hm0 1 1 h1m h1m) _ e0
        rw [ad_vec] at h2; simpa using h2
      refine eq_top_iff.mpr fun y _ => ?_
      have : y = y 0 • ![1, 0] + y 1 • ![0, 1] := by funext i; fin_cases i <;> simp
      rw [this]; exact U.add_mem (U.smul_mem _ e0) (U.smul_mem _ e1)
    by_cases h0 : x 0 = 0
    · refine key _ (hU (ad hm0 1 1 h1m h1m) x hx) ?_
      rw [ad_vec]
      intro h1
      refine hx0 (funext fun i => ?_)
      fin_cases i
      · exact h0
      · simpa using h1
    · exact key x hx h0
  · have h1 := congrArg (fun w : G m => mat w 0 0) h
    beta_reduce at h1
    rw [ad_mat, show mat (1 : G m) = 1 from rfl] at h1
    simp at h1

theorem crg (hm : 2 ≤ m) : IsCRG (G m) := by
  have hm0 : m ≠ 0 := by omega
  refine ⟨irr hm, top_le_iff.mp fun w _ => ?_⟩
  have hd1 : ∀ a (ha : a ^ m = 1), dg hm0 a 1 ha (one_pow m) ∈ Subgroup.closure {r : G m | IsRefl r} := fun a ha => by
    by_cases h : a = 1
    · subst h
      have : dg hm0 1 1 ha (one_pow m) = 1 := mat_inj (by rw [dg_mat, show mat (1 : G m) = 1 from rfl]; ext i j; fin_cases i <;> fin_cases j <;> simp)
      rw [this]; exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (dg_refl hm0 ha h)
  have hd2 : ∀ b (hb : b ^ m = 1), dg hm0 1 b (one_pow m) hb ∈ Subgroup.closure {r : G m | IsRefl r} := fun b hb => by
    by_cases h : b = 1
    · subst h; exact hd1 1 _
    · exact Subgroup.subset_closure (dg_refl' hm0 hb h)
  obtain ⟨a, b, ha, hb, h | h⟩ := el hm0 w
  · have : w = dg hm0 a 1 ha (one_pow m) * dg hm0 1 b (one_pow m) hb := by
      rw [h]; refine mat_inj ?_
      rw [ComplexParking.mat_mul, dg_mat, dg_mat, dg_mat]; ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [this]; exact Subgroup.mul_mem _ (hd1 a ha) (hd2 b hb)
  · have hb0 := root_ne hm0 hb
    have hbi : b⁻¹ ^ m = 1 := by rw [inv_pow, hb, inv_one]
    have : w = dg hm0 (a * b) 1 (by rw [mul_pow, ha, hb, one_mul]) (one_pow m) * ad hm0 b⁻¹ b hbi hb := by
      rw [h]; refine mat_inj ?_
      rw [ComplexParking.mat_mul, dg_mat, ad_mat, ad_mat]; ext i j; fin_cases i <;> fin_cases j <;> simp [hb0]
    rw [this]; exact Subgroup.mul_mem _ (hd1 _ _) (Subgroup.subset_closure (ad_refl hm0 hbi hb (inv_mul_cancel₀ hb0)))

end ComplexParking.Fam

end

section

open MvPolynomial Module Matrix

namespace ComplexParking.Fam

open NCL NCL.CRG

variable {m : ℕ}

local notation "S" => MvPolynomial (Fin 2) ℂ

/-- `x^m + y^m` and `x^m y^m` -/
noncomputable def fi (m : ℕ) (i : Fin 2) : S := expand m (esymm (Fin 2) ℂ ((i : ℕ) + 1))

theorem perm2 : ∀ e : Equiv.Perm (Fin 2), e = 1 ∨ e = Equiv.swap 0 1 := by decide

theorem dvd_of_inv {z : ℂ} (hz : IsPrimitiveRoot z m) (i0 : Fin 2) {p : S} (hp : ∀ x : Fin 2 → ℂ, eval (fun i => (if i = i0 then z else 1) * x i) p = eval x p) :
    ∀ μ ∈ p.support, m ∣ μ i0 := by
  classical
  let q : S := ∑ μ ∈ p.support, monomial μ (p.coeff μ * z ^ μ i0)
  have hq : q = p := by
    refine pext fun x => ?_
    rw [← hp x, eval_eq' _ p]
    simp only [q, map_sum, eval_monomial, Finsupp.prod_pow]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [mul_pow, Finset.prod_mul_distrib, ite_pow, one_pow, Finset.prod_ite_eq', Finset.mem_univ, if_true]
    ring
  intro μ hμ
  have h1 : q.coeff μ = p.coeff μ * z ^ μ i0 := by
    simp only [q, AddMonoidAlgebra.coeff_sum, coeff_monomial, Finsupp.coe_finsetSum, Finset.sum_apply]
    rw [Finset.sum_ite_eq', if_pos hμ]
  rw [hq] at h1
  have h2 : z ^ μ i0 = 1 := mul_left_cancel₀ (mem_support_iff.mp hμ) (by rw [← h1, mul_one])
  exact (hz.pow_eq_one_iff_dvd _).mp h2

theorem es_hom (i : Fin 2) : (esymm (Fin 2) ℂ ((i : ℕ) + 1)).IsHomogeneous ((i : ℕ) + 1) := by
  unfold esymm
  refine IsHomogeneous.sum _ _ _ fun t ht => ?_
  have h1 := IsHomogeneous.prod t (fun j => (X j : S)) (fun _ => 1) fun j _ => isHomogeneous_X ℂ j
  rwa [Finset.sum_const, smul_eq_mul, mul_one, (Finset.mem_powersetCard.mp ht).2] at h1

theorem basicInv (hm : m ≠ 0) : BasicInv (G m) (fi m) (fun i => m * ((i : ℕ) + 1)) := by
  classical
  have hz := Complex.isPrimitiveRoot_exp m hm
  set z := Complex.exp (2 * Real.pi * Complex.I / m)
  refine ⟨fun i => hom_of_smul fun t x => ?_, fun i w x => ?_, fun p hp => ?_⟩
  · unfold fi
    rw [eval_expand, eval_expand, show (t • x) ^ m = t ^ m • x ^ m from smul_pow t x m, NCL.Dat.hom_eval (es_hom i), pow_mul]
  · unfold fi
    rw [eval_expand, eval_expand]
    obtain ⟨a, b, ha, hb, rfl | rfl⟩ := el hm w
    · congr 2; funext j
      rw [dg_vec]; fin_cases j
      · simp [mul_pow, ha]
      · simp [mul_pow, hb]
    · have h1 := esymm_isSymmetric (Fin 2) ℂ ((i : ℕ) + 1) (Equiv.swap 0 1)
      conv_rhs => rw [← h1, eval_rename]
      congr 2; funext j
      rw [ad_vec]; fin_cases j
      · simp [mul_pow, ha]
      · simp [mul_pow, hb]
  · have h0 : ∀ i, ∀ μ ∈ p.support, m ∣ μ i := by
      intro i
      refine dvd_of_inv hz i fun x => ?_
      have h1 := hp (dg hm (if (0 : Fin 2) = i then z else 1) (if (1 : Fin 2) = i then z else 1) (by split_ifs <;> simp [hz.pow_eq_one]) (by split_ifs <;> simp [hz.pow_eq_one])) x
      rw [dg_vec] at h1
      rw [← h1]; congr 2; funext j; fin_cases j <;> simp
    let Q : S := ∑ μ ∈ p.support, monomial (μ.mapRange (fun k => k / m) (Nat.zero_div m)) (p.coeff μ)
    have hQ : expand m Q = p := by
      simp only [Q, map_sum, expand_monomial]
      conv_rhs => rw [p.as_sum]
      refine Finset.sum_congr rfl fun μ hμ => ?_
      have h3 : m • μ.mapRange (fun k => k / m) (Nat.zero_div m) = μ := Finsupp.ext fun i => by
        rw [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul, Nat.mul_div_cancel' (h0 i μ hμ)]
      rw [h3]
    have hsym : Q.IsSymmetric := by
      intro e
      rcases perm2 e with rfl | rfl
      · exact congrFun (congrArg DFunLike.coe (rename_id (R := ℂ) (σ := Fin 2))) Q
      · refine expand_injective (Nat.pos_of_ne_zero hm) ?_
        rw [← rename_expand, hQ]
        refine pext fun x => ?_
        rw [eval_rename, ← hp (ad hm 1 1 (one_pow m) (one_pow m)) x, ad_vec]
        congr 2; funext j; fin_cases j <;> simp
    obtain ⟨q, hq⟩ := esymmAlgHom_surjective (σ := Fin 2) ℂ (n := 2) (by simp) ⟨Q, hsym⟩
    have h2 : aeval (fun i : Fin 2 => esymm (Fin 2) ℂ ((i : ℕ) + 1)) q = Q := by rw [← esymmAlgHom_apply, hq]
    refine ⟨q, ?_⟩
    rw [← hQ, ← h2]
    exact (comp_aeval_apply (fun i : Fin 2 => esymm (Fin 2) ℂ ((i : ℕ) + 1)) (expand m : S →ₐ[ℂ] S) q)

theorem cox (hm : 2 ≤ m) {ρ : ℂ} (hρ : IsPrimitiveRoot ρ (2 * m)) : ∃ c, IsCox (G m) (2 * m) ρ c := by
  have hm0 : m ≠ 0 := by omega
  have h2 : (ρ ^ 2) ^ m = 1 := by rw [← pow_mul, hρ.pow_eq_one]
  have h1m : (1 : ℂ) ^ m = 1 := one_pow m
  have hne : ρ ^ m ≠ 1 := hρ.pow_ne_one_of_pos_of_lt hm0 (by omega)
  have h21 : ρ ^ 2 ≠ 1 := hρ.pow_ne_one_of_pos_of_lt (by norm_num) (by omega)
  refine ⟨ad hm0 (ρ ^ 2) 1 h2 h1m, hρ, ⟨_, ⟨_, basicInv hm0⟩, fun i => ?_⟩, ⟨![ρ, 1], fun r hr hv => ?_, ?_⟩, ![dg hm0 (ρ ^ 2) 1 h2 h1m, ad hm0 1 1 h1m h1m], fun i => ?_, ?_⟩
  · fin_cases i <;> simp <;> omega
  · obtain ⟨a, b, ha, hb, rfl | rfl⟩ := el hm0 r
    · rw [dg_vec] at hv
      have e0 : a * ρ = ρ := congrFun hv 0
      have e1 : b * 1 = 1 := congrFun hv 1
      have ha1 : a = 1 := mul_right_cancel₀ (hρ.ne_zero (by omega)) (by rw [e0, one_mul])
      have hb1 : b = 1 := by rwa [mul_one] at e1
      subst ha1; subst hb1
      have h3 : 1 - mat (dg hm0 1 1 ha hb) = 0 := by rw [dg_mat]; ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [IsRefl, h3, Matrix.rank_zero] at hr; exact zero_ne_one hr
    · rw [ad_vec] at hv
      have e0 : a * 1 = ρ := congrFun hv 0
      rw [mul_one] at e0; rw [e0] at ha; exact hne ha
  · rw [ad_vec]; funext i; fin_cases i
    · change ρ ^ 2 * 1 = ρ * ρ; ring
    · change 1 * ρ = ρ * 1; ring
  · fin_cases i
    · exact dg_refl hm0 h2 h21
    · exact ad_refl hm0 h1m h1m (one_mul 1)
  · refine mat_inj ?_
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons, List.prod_nil, mul_one]
    change mat (dg hm0 (ρ ^ 2) 1 h2 h1m * ad hm0 1 1 h1m h1m) = _
    rw [ComplexParking.mat_mul, dg_mat, ad_mat, ad_mat]; ext i j; fin_cases i <;> fin_cases j <;> simp

end ComplexParking.Fam

end

