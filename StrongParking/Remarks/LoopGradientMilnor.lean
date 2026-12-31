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

Place: the paper "The Strong Parking Conjecture for reflection groups".

=== PRINTED TEXT
Remark 8.10:
Let $T$ be a system and let $y \ne 0$ be a fixed point of $T$. For $0 \le t \le 1$ put
$$T_t := e^{2\pi it}\,T, \qquad y_t := e^{-2\pi it/(kh)}\,y .$$
As $T$ is homogeneous of degree $kh+1$, $y_t$ is a fixed point of $T_t$. The path $T_t$ begins and ends at $T$. The path $y_t$ begins at $y$ and ends at $e^{-2\pi i/(kh)}y$, and this is another fixed point of $T$, because $kh \ge 2$.

Section B.3:
Let $P$ be an invariant of degree $kh+2$ whose gradient is a system. By Bézout's theorem the quotient of $\mathbb C[V]$ by the partial derivatives of $P$ has the dimension $(kh+1)^n$. The system $\Theta$ is not a gradient in general. For $W = S_3$ and $k = 1$ it is $(z^4+3zw^3,\ w^4+3z^3w)$ by Example 5.10. The invariant form is a multiple of $zw$, so a gradient has the form $(\partial P/\partial w,\ \partial P/\partial z)$ up to a factor, and the derivative of its first coordinate by $z$ is the derivative of its second coordinate by $w$. But for $\Theta$ these derivatives are $4z^3+3w^3$ and $4w^3+3z^3$.

=== HAND PROOF
(a) T(r y) = r^{N+1} T(y) = r^{N+1} y for N = kh, and for r = e^{-2 pi i t/N} we have e^{2 pi i t} r^{N+1} = r. As N >= 2, e^{2 pi i/N} is not 1.
(b) Bezout's theorem for n forms of degree D with the only common zero 0: the quotient has the dimension D^n.
(c) If T_0 = dP/dw and T_1 = dP/dz, then dT_0/dz = dT_1/dw. But 4z^3 + 3w^3 and 4w^3 + 3z^3 are different at (1,0).

=== STATEMENTS
* loop : N >= 2, T a map with coordinates homogeneous of degree N + 1, T(y) = y, y not 0. For each real t the point e^{-2 pi i t/N} y satisfies e^{2 pi i t} T(x) = x; the factors are 1 for t = 0 and t = 1; the point is y for t = 0 and e^{2 pi i/N}^{-1} y for t = 1, and this is not y.
* not_gradient : for T_0 = X_0^4 + 3 X_0 X_1^3 and T_1 = X_1^4 + 3 X_0^3 X_1 there is no polynomial P with T_0 = dP/dX_1 and T_1 = dP/dX_0.
* milnor : D >= 1, T_1, ..., T_n homogeneous of degree D with the only common zero 0. Then C[x_1, ..., x_n]/(T_1, ..., T_n) has finite dimension D^n.

Differences. (1) loop needs only the degree; that T_t is a reduced system is clear, because its fixed points are the multiples e^{-2 pi i t/N} y of those of T, and the differential there is the same. (2) milnor is stated for all forms, not only for partial derivatives. (3) A constant factor in (c) can be put into P.

No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed statement.
* loop : STRONGER: for every homogeneous T of a degree N+1 with N >= 2 and for all real t. That the two paths are continuous is clear from the formulas and is not a clause.
* milnor : STRONGER: any n forms of a degree D >= 1 with the only common zero 0; the paper needs D = kh+1 and partial derivatives.
* not_gradient : SAME. That this pair is the system Theta of S_3 is Example 5.10.
-/

set_option autoImplicit false

namespace StrongParking.NewRemarks

open MvPolynomial ComplexParking Printed ComplexParking.WBez

variable {n : ℕ}

/-- the loop `T_t = e^(2 π i t) T` -/
theorem loop {N : ℕ} (hN : 2 ≤ N) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : ∀ i, (T i).IsHomogeneous (N + 1)) {y : Fin n → ℂ} (hy : ∀ i, eval y (T i) = y i) (y0 : y ≠ 0) :
    (∀ (t : ℝ) (i : Fin n), Complex.exp (2 * Real.pi * Complex.I * t) * eval (Complex.exp (-(2 * Real.pi * Complex.I * t / N)) • y) (T i) = (Complex.exp (-(2 * Real.pi * Complex.I * t / N)) • y) i) ∧
    Complex.exp (2 * Real.pi * Complex.I * (0 : ℝ)) = 1 ∧ Complex.exp (2 * Real.pi * Complex.I * (1 : ℝ)) = 1 ∧
    Complex.exp (-(2 * Real.pi * Complex.I * (0 : ℝ) / N)) • y = y ∧
    Complex.exp (-(2 * Real.pi * Complex.I * (1 : ℝ) / N)) • y = (Complex.exp (2 * Real.pi * Complex.I / N))⁻¹ • y ∧
    (Complex.exp (2 * Real.pi * Complex.I / N))⁻¹ • y ≠ y := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  refine ⟨fun t i => ?_, by simp, by simp, by simp, by rw [← Complex.exp_neg]; simp, fun hc => ?_⟩
  · have h1 : ∀ r : ℂ, eval (r • y) (T i) = r ^ (N + 1) * eval y (T i) := fun r => NCL.Dat.hom_eval (hT i) r y
    rw [h1, hy, pow_succ, ← Complex.exp_nat_mul, show (N : ℂ) * -(2 * Real.pi * Complex.I * t / N) = -(2 * Real.pi * Complex.I * t) by field_simp, Pi.smul_apply, smul_eq_mul]
    have h2 : Complex.exp (2 * Real.pi * Complex.I * t) * Complex.exp (-(2 * Real.pi * Complex.I * t)) = 1 := by rw [← Complex.exp_add]; simp
    linear_combination (Complex.exp (-(2 * Real.pi * Complex.I * t / N)) * y i) * h2
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp y0
    have h1 := congrFun hc i
    rw [Pi.smul_apply, smul_eq_mul, mul_eq_right₀ hi, inv_eq_one] at h1
    exact (Complex.isPrimitiveRoot_exp N (by omega)).ne_one (by omega) h1

/-- the system of the parameter 1 for `S_3` in the coordinates `z, w` is not a gradient -/
theorem not_gradient {T : Fin 2 → MvPolynomial (Fin 2) ℂ} (h0 : T 0 = X 0 ^ 4 + 3 * X 0 * X 1 ^ 3) (h1 : T 1 = X 1 ^ 4 + 3 * X 0 ^ 3 * X 1) :
    ¬ ∃ P : MvPolynomial (Fin 2) ℂ, T 0 = pderiv 1 P ∧ T 1 = pderiv 0 P := by
  rintro ⟨P, a0, a1⟩
  have h2 : pderiv 0 (T 0) = pderiv 1 (T 1) := by rw [a0, a1]; exact NCL.pderiv_comm' 0 1 P
  have h3 := congrArg (eval ![1, 0]) h2
  rw [h0, h1] at h3
  simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X] at h3

/-- a homogeneous system of the degree `D ≥ 1`: the quotient has the dimension `D^n` -/
theorem milnor {D : ℕ} (hD : 1 ≤ D) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : ∀ i, (T i).IsHomogeneous D) (h0 : ∀ x, (∀ i, eval x (T i) = 0) → x = 0) :
    Module.Finite ℂ (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range T)) ∧ Module.finrank ℂ (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range T)) = D ^ n := by
  have hw : ∀ l, weightedHomogeneousComponent (fun _ : Fin n => 1) D (T l) = T l := fun l => by
    have h1 : IsWeightedHomogeneous (fun _ : Fin n => 1) (T l) D := hT l
    exact h1.weightedHomogeneousComponent_same
  obtain ⟨h1, h2⟩ := wbezout_dim (b := fun _ => 1) (D := fun _ => D) (fun _ => le_rfl) (fun _ => hD) T (fun l m hm => by
    rw [← wt_eq]; exact ((hT l) (mem_support_iff.mp hm)).le) (fun z hz => h0 z fun l => by have := hz l; rwa [hw] at this)
  exact ⟨h1, by simpa [dm] using h2⟩

end StrongParking.NewRemarks
