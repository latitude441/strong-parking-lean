/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.LoopGradientMilnor
public import StrongParking.ExampleS3

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Place: Section B.3, last paragraph.

=== PRINTED TEXT
The system $\Theta$ is not a gradient in general. For $W = S_3$ and $k = 1$ it is $(z^4+3zw^3,\ w^4+3z^3w)$ by Example 5.10. The invariant form is a multiple of $zw$, so a gradient has the form $(\partial Q/\partial w,\ \partial Q/\partial z)$ up to a factor, and the derivative of its first coordinate by $z$ is the derivative of its second coordinate by $w$. But for $\Theta$ these derivatives are $4z^3+3w^3$ and $4w^3+3z^3$.

=== HAND PROOF
Let B be the matrix of an invariant bilinear form that is not 0. The rotation (z, w) -> (zeta^{-1} z, zeta w) gives B_00 = zeta^{-2} B_00 and B_11 = zeta^2 B_11, so B_00 = B_11 = 0, since zeta^2 is not 1. The reflection (z, w) -> (w, z) gives B_01 = B_10 = b, and b is not 0. The gradient of Q for the form is the map T with B T = (dQ/dz, dQ/dw), that is, b T_1 = dQ/dz and b T_0 = dQ/dw. For Q/b in the place of Q this is NewRemarks.not_gradient: the derivatives of T_0 by z and of T_1 by w must be equal, but 4z^3+3w^3 and 4w^3+3z^3 are different at (1,0). The coordinates of Theta are those of ExampleS3.example_Theta.

=== STATEMENT
* theta_not_gradient : W = S_3 as the group Dih 3 in the coordinates (z, w), Theta the map of Proposition 5.7 for the parameter 1, in a setting with the pencil. For each invariant bilinear form B that is not 0 there is no polynomial Q such that Theta is the gradient of Q for the form B, that is, B Theta(x) = (dQ/dz, dQ/dw)(x) for all x.

Differences. The statement is for all invariant forms that are not 0, not only for one; that they are the multiples of zw is in the proof. Q is any polynomial, invariant or not.
No published theorem is a hypothesis.
The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed text.
* theta_not_gradient : SAME, for the sentences on the system of S_3. The printed formula of this system is Example 5.10; it is not a part of this statement.
-/

set_option autoImplicit false

open MvPolynomial Module Matrix
open ComplexParking ComplexParking.Printed ComplexParking.PLP8

namespace StrongParking.GapTheta

/-- **the system of `S_3` for the parameter 1 is not a gradient for an invariant form.** -/
theorem theta_not_gradient {M0 M1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℂ)} (hM : IsPencil (fD 3) (θD 3) 1 M0 M1)
    {B : Matrix (Fin 2) (Fin 2) ℂ} (hB0 : B ≠ 0) (hB : ∀ (g : Dih 3) (x y : Fin 2 → ℂ), (mat g *ᵥ x) ⬝ᵥ (B *ᵥ (mat g *ᵥ y)) = x ⬝ᵥ (B *ᵥ y)) :
    ¬ ∃ Q : MvPolynomial (Fin 2) ℂ, ∀ (x : Fin 2 → ℂ) (i : Fin 2), (B *ᵥ Theta (fD 3) (θD 3) 1 3 M0 M1 1 x) i = eval x (pderiv i Q) := by
  obtain ⟨-, hT, -⟩ := ExampleS3.example_Theta hM
  have hz1 : ze 3 ^ 2 + ze 3 + 1 = 0 := ExampleS3.ze_sq
  have hz3 : ze 3 ^ 3 = 1 := ExampleS3.ze3
  have hz : ze 3 ≠ 1 := fun h => by rw [h] at hz1; norm_num at hz1
  have hz2 : ze 3 ^ 2 ≠ 1 := fun h => hz (by linear_combination hz3 - ze 3 * h)
  have b0 : B 0 0 = 0 := by
    have h := hB (cD 3) ![1, 0] ![1, 0]
    rw [cD_mat, ExampleS3.ze_inv] at h
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
    by_contra h0
    exact hz (mul_right_cancel₀ h0 (by linear_combination h - ze 3 * B 0 0 * hz3))
  have b1 : B 1 1 = 0 := by
    have h := hB (cD 3) ![0, 1] ![0, 1]
    rw [cD_mat] at h
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
    by_contra h0
    exact hz2 (mul_right_cancel₀ h0 (by linear_combination h))
  have b2 : B 1 0 = B 0 1 := by
    have h := hB (sD 3 0) ![1, 0] ![0, 1]
    rw [sD_mat] at h
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  have hb : B 0 1 ≠ 0 := fun h => hB0 (by ext i j; fin_cases i <;> fin_cases j <;> simp [b0, b1, b2, h])
  rintro ⟨Q, hQ⟩
  have hv : ∀ x : Fin 2 → ℂ, x = ![x 0, x 1] := fun x => by ext i; fin_cases i <;> rfl
  have e : ∀ x : Fin 2 → ℂ, B 0 1 * (x 1 ^ 4 + 3 * x 0 ^ 3 * x 1) = eval x (pderiv 0 Q) ∧ B 0 1 * (x 0 ^ 4 + 3 * x 0 * x 1 ^ 3) = eval x (pderiv 1 Q) := fun x => by
    have h0 := hQ x 0; have h1 := hQ x 1
    have hx := hT (x 0) (x 1)
    rw [← hv x] at hx
    rw [hx] at h0 h1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, b0, b1, b2] at h0 h1
    exact ⟨h0, h1⟩
  refine NewRemarks.not_gradient (T := ![X 0 ^ 4 + 3 * X 0 * X 1 ^ 3, X 1 ^ 4 + 3 * X 0 ^ 3 * X 1]) rfl rfl ⟨C (B 0 1)⁻¹ * Q, ?_, ?_⟩
  · refine MvPolynomial.funext fun x => ?_
    rw [pderiv_C_mul, map_mul, eval_C, ← (e x).2, inv_mul_cancel_left₀ hb]
    simp
  · refine MvPolynomial.funext fun x => ?_
    rw [pderiv_C_mul, map_mul, eval_C, ← (e x).1, inv_mul_cancel_left₀ hb]
    simp

end StrongParking.GapTheta
