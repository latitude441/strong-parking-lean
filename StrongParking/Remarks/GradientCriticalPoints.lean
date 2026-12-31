/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.LoopGradientMilnor

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Place: Section B.3, the last paragraph (gradients).

=== PRINTED TEXT, IN A LONGER FORM THAN IN THE PAPER
"Let P be an invariant of degree kh+2 whose gradient is a system. Then the hypersurface P = 0 in P(V) is smooth, and 0 is an isolated critical point of P. The quotient of C[V] by the partial derivatives of P has the dimension (kh+1)^n by Bezout's theorem, and this is the Milnor number. So the fixed points of grad P are the critical points of P - (x,x)/2."

=== HAND PROOF
The gradient of P is a system, so its only zero is 0. This says that 0 is the only critical point of P. Let x not 0 be a zero of P with x_j not 0. In the chart x_j = 1 the hypersurface is smooth at x if and only if some derivative of P by x_i with i not j is not 0 at x. If all of these are 0, then Euler's formula sum x_i dP/dx_i = (deg P) P(x) = 0 gives x_j dP/dx_j(x) = 0, so all derivatives are 0 at x, and x = 0, a contradiction. The Milnor number is the dimension of the local ring at 0 of the quotient by the derivatives. By Bezout's theorem the local dimensions at all common zeros add up to D^n, D = deg P - 1, and 0 is the only common zero. The derivative of (x,x)/2 = sum x_i^2/2 by x_i is x_i, so grad(P - (x,x)/2)(x) = 0 if and only if grad P(x) = x.

=== STATEMENTS
* gradient : n variables over C, P homogeneous of degree D + 1 with D >= 1, and 0 is the only common zero of the partial derivatives of P. Then:
(1) for each x not 0 with P(x) = 0 and each j with x_j not 0 there is i not j with (dP/dx_i)(x) not 0 (the hypersurface is smooth at x in the chart x_j = 1);
(2) the set of the critical points of P is {0};
(3) the local ring at 0 of the quotient by the partial derivatives has the dimension D^n (mlt, the Milnor number), and this is the dimension of the whole quotient;
(4) grad P(x) = x if and only if all partial derivatives of P - (1/2) sum x_i^2 are 0 at x.

Differences. (1) The invariance of P is not needed. (2) The form (x,x) is sum x_i^2, for coordinates that are orthonormal for the real form. (3) The Milnor number is the dimension of the localization of the polynomial ring modulo the derivatives at 0. For an isolated zero this is the dimension of the quotient of the ring of convergent power series.

No published theorem is a hypothesis. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed text.
* gradient : STRONGER for the dimension of the quotient. The other parts are not printed. That the system of S_3 is not a gradient is in the module `LoopGradientMilnor`.
-/

set_option autoImplicit false

open MvPolynomial Module Matrix
open ComplexParking ComplexParking.WBez ComplexParking.Printed

namespace StrongParking.GapGradient

variable {n : ℕ}

/-- **a form whose gradient has the only zero `0`: smooth hypersurface, isolated critical point, Milnor number `D ^ n`, and the fixed points of the gradient as critical points.** -/
theorem gradient {D : ℕ} (hD : 1 ≤ D) {P : MvPolynomial (Fin n) ℂ} (hP : P.IsHomogeneous (D + 1)) (h0 : ∀ x : Fin n → ℂ, (∀ i, eval x (pderiv i P) = 0) → x = 0) :
    (∀ x : Fin n → ℂ, eval x P = 0 → ∀ j, x j ≠ 0 → ∃ i, i ≠ j ∧ eval x (pderiv i P) ≠ 0) ∧
    {x : Fin n → ℂ | ∀ i, eval x (pderiv i P) = 0} = {0} ∧
    (mlt (fun i => pderiv i P) 0 = D ^ n ∧ finrank ℂ (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range fun i => pderiv i P)) = D ^ n) ∧
    ∀ x : Fin n → ℂ, (∀ i, eval x (pderiv i P) = x i) ↔ ∀ i, eval x (pderiv i (P - C (1 / 2) * ∑ j, X j ^ 2)) = 0 := by
  classical
  have hT : ∀ i, (pderiv i P).IsHomogeneous D := fun i => hP.pderiv
  have hz : {x : Fin n → ℂ | ∀ i, eval x (pderiv i P) = 0} = {0} := by
    ext x
    refine ⟨fun hx => h0 x hx, ?_⟩
    rintro rfl i
    have := NCL.Dat.hom_eval (hT i) 0 (0 : Fin n → ℂ)
    rwa [zero_smul, zero_pow (by omega), zero_mul] at this
  refine ⟨fun x hx j hj => ?_, hz, ⟨?_, (NewRemarks.milnor hD hT h0).2⟩, fun x => ?_⟩
  · by_contra hc
    push Not at hc
    have h1 : ∑ i, x i * eval x (pderiv i P) = (D + 1 : ℕ) * eval x P := NCL.Dat.euler_eval hP x
    rw [hx, mul_zero, Finset.sum_eq_single j (fun i _ hi => by rw [hc i hi, mul_zero]) (by simp)] at h1
    have h2 := (mul_eq_zero.mp h1).resolve_left hj
    refine hj (congrFun (h0 x fun i => ?_) j)
    by_cases hi : i = j
    · rw [hi, h2]
    · exact hc i hi
  · have hw : ∀ l, weightedHomogeneousComponent (fun _ : Fin n => 1) D (pderiv l P) = pderiv l P := fun l => by
      have h1 : IsWeightedHomogeneous (fun _ : Fin n => 1) (pderiv l P) D := hT l
      exact h1.weightedHomogeneousComponent_same
    obtain ⟨-, h2⟩ := lemma_wbezout (b := fun _ : Fin n => 1) (D := fun _ : Fin n => D) (fun _ => le_rfl) (fun _ => hD) (fun i => pderiv i P)
      (fun l m hm => ((hT l) (MvPolynomial.mem_support_iff.mp hm)).le) (fun z hz => h0 z fun l => by have := hz l; rwa [hw] at this)
    rw [hz, finsum_mem_singleton] at h2
    have h3 : ((mlt (fun i => pderiv i P) 0 : ℕ) : ℚ) = (D : ℚ) ^ n := by rw [h2]; simp
    exact_mod_cast h3
  · refine forall_congr' fun i => ?_
    have h1 : eval x (pderiv i (P - C (1 / 2) * ∑ j, X j ^ 2)) = eval x (pderiv i P) - x i := by
      rw [map_sub, map_sub, pderiv_C_mul, map_sum]
      congr 1
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [Derivation.leibniz_pow, pderiv_X_of_ne hj]; simp) (by simp), Derivation.leibniz_pow, pderiv_X_self]
      simp
    rw [h1, sub_eq_zero]

end StrongParking.GapGradient
