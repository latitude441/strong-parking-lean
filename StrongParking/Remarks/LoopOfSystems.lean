/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.NoContinuousChoice

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Place: Remark 8.10.

=== PRINTED TEXT
Let $T$ be a system and let $y \ne 0$ be a fixed point of $T$. For $0 \le t \le 1$ put
$$T_t := e^{2\pi it}\,T, \qquad y_t := e^{-2\pi it/(kh)}\,y .$$
As $T$ is homogeneous of degree $kh+1$, $y_t$ is a fixed point of $T_t$. The path $T_t$ begins and ends at $T$. The path $y_t$ begins at $y$ and ends at $e^{-2\pi i/(kh)}y$, and this is another fixed point of $T$, because $kh \ge 2$. So a fixed point that we follow along a loop of systems need not return to its starting point.

=== HAND PROOF
Put N = kh, a = e^{2 pi i t} and r = e^{-2 pi i t/N}. Then a r^N = 1, so a T(r y) = a r^{N+1} T(y) = r y. The map a T is equivariant and homogeneous of the same degree, and a is not 0, so 0 is its only zero: T_t is a system. Both factors are continuous in t. For t = 0 they are 1. For t = 1 they are 1 and e^{-2 pi i/N}, which is not 1 since N >= 2. The end point is fixed by T_1 = T.

=== STATEMENT
* loop_all : W a subgroup of GL_n(C), N >= 2 (N = kh), T a system of degree N + 1, reduced or not, y not 0 a fixed point of T. There are continuous paths l in the space of the equivariant maps of degree N + 1 and z in C^n, on [0,1], with the printed values l(t) = e^{2 pi i t} T and z(t) = e^{-2 pi i t/N} y; each l(t) is a system, and z(t) is a fixed point of l(t); l(0) = l(1) = T; z(0) = y; z(1) = e^{-2 pi i/N} y is a fixed point of T, and z(1) is not y.

Differences. The topology on the finite-dimensional space of the maps is the one of the coefficients (GapCovering.coefTop). The group and kh >= 2 are the only hypotheses.
No published theorem is a hypothesis.
The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed text.
* loop_all : STRONGER.
-/

set_option autoImplicit false

open MvPolynomial Module Matrix Topology
open ComplexParking (mat VT)
open PARKDEGEN
open StrongParking.GapCovering StrongParking.GapLoop

namespace StrongParking.GapLoopAll

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {N : ℕ}

/-- **the closed path of a system, reduced or not, and the path of a fixed point.** -/
theorem loop_all (hN : 2 ≤ N) (T : EqMaps W (N + 1)) (hT : IsSystem W (N + 1) T.1) {y : Fin n → ℂ} (hy : y ∈ VT T.1) (hy0 : y ≠ 0) :
    ∃ (l : unitInterval → EqMaps W (N + 1)) (z : unitInterval → Fin n → ℂ), Continuous l ∧ Continuous z ∧
      (∀ t, l t = Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)) • T) ∧ (∀ t, z t = Complex.exp (-(2 * Real.pi * Complex.I * (t : ℝ) / N)) • y) ∧
      (∀ t, IsSystem W (N + 1) (l t).1 ∧ z t ∈ VT (l t).1) ∧ l 0 = T ∧ l 1 = T ∧ z 0 = y ∧
      z 1 = Complex.exp (-(2 * Real.pi * Complex.I / N)) • y ∧ z 1 ∈ VT T.1 ∧ z 1 ≠ y := by
  have hN0 : N ≠ 0 := by omega
  have hs : ∀ t : ℝ, IsSystem W (N + 1) (ea t • T).1 := fun t => ⟨(ea t • T).2, fun x hx => hT.2 x fun i => by
    have h1 := hx i
    change eval x (ea t • T.1 i) = 0 at h1
    rw [smul_eval] at h1
    exact (mul_eq_zero.mp h1).resolve_left (Complex.exp_ne_zero _)⟩
  have hf : ∀ t : ℝ, er N t • y ∈ VT (ea t • T).1 := fun t => fixed_scale T.2.1 (ea_er hN0 t) hy
  have h1 : er N 1 = Complex.exp (-(2 * Real.pi * Complex.I / N)) := by rw [er]; simp
  have hc : Continuous fun t : ℝ => ea t • T := by
    refine continuous_induced_rng.mpr ?_
    have h2 : coefs W (N + 1) ∘ (fun t => ea t • T) = fun t => ea t • coefs W (N + 1) T := funext fun t => map_smul _ _ _
    rw [h2]
    exact ea_cont.smul continuous_const
  refine ⟨fun t => ea t • T, fun t => er N t • y, hc.comp continuous_subtype_val, (er_cont.smul continuous_const).comp continuous_subtype_val,
    fun t => rfl, fun t => rfl, fun t => ⟨hs t, hf t⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ea 0 • T = T; rw [ea_zero, one_smul]
  · change ea 1 • T = T; rw [ea_one, one_smul]
  · change er N 0 • y = y; rw [er_zero, one_smul]
  · change er N 1 • y = _; rw [h1]
  · have h2 := hf 1; rw [ea_one, one_smul] at h2; exact h2
  · change er N 1 • y ≠ y
    intro h2
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy0
    have h3 := congrFun h2 i
    rw [Pi.smul_apply, smul_eq_mul, mul_eq_right₀ hi, er_one, inv_eq_one] at h3
    exact (Complex.isPrimitiveRoot_exp N hN0).ne_one (by omega) h3

end StrongParking.GapLoopAll
