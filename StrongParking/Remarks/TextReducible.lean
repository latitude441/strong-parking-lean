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

=== PRINTED TEXT (the infinite families, before Proposition 13.3)
"For the groups $S_h$ with $h \ge 2$, $G(d,1,n)$ with $d \ge 2$, and $G(d,d,n)$ with $d, n \ge 2$ and $(d,n) \ne (2,2)$, [...]. The group $G(2,2,2)$ is left out because it is reducible."

=== HAND PROOF
An element of G(2,2,2) permutes the two coordinates and multiplies them by signs z_1, z_2 with z_1 z_2 = 1. So z_1 = z_2, and the element maps (1,1) to (z_1, z_1). So the line of (1,1) is stable. It is not 0, and it is not the plane, because (1,0) is not in it.

=== STATEMENTS
* G222_reducible : Wg id 2 True with n = 2 is the group G(2,2,2) in the form of Proposition 13.3 (StrongParking.proposition_explicit_C writes G(e,e,n) as Wg id e True). (1) Each element maps the line of (1,1) into itself. (2) This line is not 0 and not the whole plane. (3) So the group is not irreducible (not IsFinIrr).

Differences. None in the content. That the groups with (d,n) not (2,2) are irreducible is part of Proposition 13.3 in Lean (Setting) and is not repeated here.

No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the printed sentence.
* G222_reducible : SAME.
-/

set_option autoImplicit false

namespace StrongParking.TextReducible

open Module Matrix
open ComplexParking ComplexParking.PLP8

/-- **Section 13.3**: the group `G(2,2,2)` is reducible. -/
theorem G222_reducible :
    (∀ g ∈ Wg (n := 2) (N := 2) LinearMap.id 2 True, ∀ x ∈ Submodule.span ℂ {(fun _ => 1 : Fin 2 → ℂ)}, (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x ∈ Submodule.span ℂ {(fun _ => 1 : Fin 2 → ℂ)}) ∧
    Submodule.span ℂ {(fun _ => 1 : Fin 2 → ℂ)} ≠ ⊥ ∧ Submodule.span ℂ {(fun _ => 1 : Fin 2 → ℂ)} ≠ ⊤ ∧
    ¬ IsFinIrr (Wg (n := 2) (N := 2) LinearMap.id 2 True) := by
  have h1 : ∀ g ∈ Wg (n := 2) (N := 2) LinearMap.id 2 True, ∀ x ∈ Submodule.span ℂ {(fun _ => 1 : Fin 2 → ℂ)}, (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x ∈ Submodule.span ℂ {(fun _ => 1 : Fin 2 → ℂ)} := by
    rintro g ⟨τ, z, h1, h2, h3⟩ x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    have h4 := h2 trivial
    rw [Fin.prod_univ_two] at h4
    have h5 : z 1 = z 0 := by
      have h6 := h1 0
      rw [pow_two] at h6
      exact mul_left_cancel (h4.trans h6.symm)
    refine Submodule.mem_span_singleton.2 ⟨a * z 0, funext fun i => ?_⟩
    have h7 := h3 (a • fun _ => 1) i
    simp only [LinearMap.id_apply, Pi.smul_apply, smul_eq_mul, mul_one] at h7 ⊢
    rw [h7]
    fin_cases i
    · exact mul_comm _ _
    · change a * (z 0 : ℂ) = (z 1 : ℂ) * a
      rw [h5]; exact mul_comm _ _
  have h2 : Submodule.span ℂ {(fun _ => 1 : Fin 2 → ℂ)} ≠ ⊥ := fun h => by
    rw [Submodule.span_singleton_eq_bot] at h
    exact one_ne_zero (congrFun h 0)
  have h3 : Submodule.span ℂ {(fun _ => 1 : Fin 2 → ℂ)} ≠ ⊤ := fun h => by
    have h4 : (![1, 0] : Fin 2 → ℂ) ∈ Submodule.span ℂ {(fun _ => 1 : Fin 2 → ℂ)} := by rw [h]; trivial
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h4
    have h5 := congrFun ha 0
    have h6 := congrFun ha 1
    simp at h5 h6
    rw [h5] at h6; exact one_ne_zero h6
  exact ⟨h1, h2, h3, fun h => (h.irr _ fun w x hx => h1 w.1 w.2 x hx).elim h2 h3⟩

end StrongParking.TextReducible
