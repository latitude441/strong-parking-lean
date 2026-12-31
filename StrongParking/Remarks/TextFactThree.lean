/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.TextFacts

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Place: the paper "The Strong Parking Conjecture for reflection groups".

=== PRINTED TEXT (Appendix B.1)
"(R3) For $y \in V$ the vectors $\grad f_1(y), \ldots, \grad f_n(y)$ span $V^{W_y}$ (Lemma 4.1(1)). So $T(y) \in V^{W_y}$ for every $T \in \mathcal A$."

=== HAND PROOF
By Section 3.3 (gradients_basis) the gradients are a basis of the module of the equivariant fields. So the first sentence is Lemma 4.1(1) for this basis. If w fixes y, then w T(y) = T(w y) = T(y).

=== STATEMENTS
* facts_three : W is a finite irreducible real reflection group with a Coxeter element, f a system of basic invariants of the complexification cx W, y a complex vector. The span of the n vectors (d f_i/d x_s (y))_s is VW (cx W) y, the space of the vectors that each element of W with w y = y fixes. For every N and every T in HomW W N (homogeneous of degree N and equivariant) T(y) lies in this space.

Differences. (1) The space A of the paper is the case N = kh + 1. (2) The rank n is any, not only n >= 3. (3) The gradient is taken in orthonormal coordinates, where the form is the sum of the x_i y_i.

No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed sentence.
* facts_three : STRONGER: T has any degree N, not only kh + 1, and the rank n is any. The hypothesis that c is a Coxeter element does not restrict W.
-/

set_option autoImplicit false

namespace StrongParking.TextFactThree

open MvPolynomial Module Matrix
open ComplexParking ComplexParking.Printed HXP6R95Aux P6R95

variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}

/-- **Appendix B, (R3)**: the gradients of the basic invariants at `y` span `V^(W_y)`, and `T(y) ∈ V^(W_y)` for each equivariant `T`, homogeneous of any degree. -/
theorem facts_three (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ}
    (hf : BasicInv (cx W) f d) (y : Fin n → ℂ) :
    Submodule.span ℂ (Set.range fun (i : Fin n) (s : Fin n) => eval y (pderiv s (f i))) = VW (cx W) y ∧
    ∀ (N : ℕ) (T : Fin n → MvPolynomial (Fin n) ℂ), T ∈ GSTRONG.HomW W N → (fun s => eval y (T s)) ∈ VW (cx W) y := by
  refine ⟨(StrongParking.lemma_average (crg hW hc).finite hf (TextGradients.gradients_basis hW hc hf).1 y).1, fun N T hT w hw => ?_⟩
  obtain ⟨w, rfl⟩ := e_surj w
  have h1 : (fun i => eval (mat (e W w) *ᵥ y) (T i)) = mat (e W w) *ᵥ fun i => eval y (T i) := funext fun i => hT.2 w y i
  rw [← h1, hw]

end StrongParking.TextFactThree
