/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.RootSystem.Interfaces
public import Library.RootSystem.Bridge
public import Library.CoxeterGroups.ParabolicMembership

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof. The geometric representation of a Coxeter group: the formula for a reflection, and faithfulness.

Objects. (W, S) is a Coxeter system with the Coxeter matrix M on the index set B. V is the real vector space with the basis al_i (i in B). The form is B(al_i, al_j) = -cos(pi/M(i,j)), and -1 if M(i,j) = 0 (infinity). The representation sigma of W on V has sigma(s_i) v = v - 2 B(al_i, v) al_i. It keeps the form B. TitsFacts is the hypothesis with three parts: (1) if l(w) < l(w s_i), then all coordinates of sigma(w) al_i are >= 0; (2) if l(w s_i) < l(w), then all coordinates of sigma(w) al_i are <= 0; (3) each root has all coordinates >= 0 or all coordinates <= 0, and not both. It is a hypothesis of the theorems here; it is proved in another file.

conj_apply, geometricRepresentation_conj_apply'. Put u = sigma(w^-1) v. Then sigma(w s_i w^-1) v = sigma(w)(u - 2 B(al_i, u) al_i) = v - 2 B(al_i, u) sigma(w) al_i. Since sigma(w) keeps the form, B(al_i, u) = B(sigma(w) al_i, sigma(w) u) = B(sigma(w) al_i, v). The second name is the same statement in the public form.

injective, geometricRepresentation_injective'. Let sigma(w) = 1 and suppose w != 1. Then w has a right descent: l(w s_i) < l(w) for some i. By part (2) of TitsFacts, all coordinates of sigma(w) al_i = al_i are <= 0. But the i-th coordinate of al_i is 1. This is a contradiction. So the kernel of sigma is trivial. The second name is the same statement in the public form.

=== STATEMENTS
* conj_apply : Let cs be a Coxeter system for W with the matrix M on the index set B, sigma its geometric representation on the real vector space with the basis al_i. For all w in W, i in B and v: sigma(w s_i w^-1) v = v - 2 B(sigma(w) al_i, v) sigma(w) al_i, where B(.,.) is the canonical form with B(al_i, al_j) = -cos(pi/M(i,j)) (and pi/0 = 0, so the value is -1 for the entry 0). No hypothesis on the signs of roots is used.
  Reader verdict: FAITHFUL
* injective : Let cs be a Coxeter system for W for which TitsFacts holds (sigma(w) al_i has only coordinates >= 0 if l(w) < l(w s_i), only coordinates <= 0 if l(w s_i) < l(w), and each root has exactly one of the two signs). Then the geometric representation sigma is injective.
  Reader verdict: FAITHFUL
* geometricRepresentation_injective' : The same statement as "injective": if TitsFacts holds for the Coxeter system cs, then the geometric representation of cs is injective. TitsFacts is a hypothesis of the statement.
  Reader verdict: FAITHFUL
* geometricRepresentation_conj_apply' : The same statement as "conj_apply": for all w in W, i in B and v, sigma(w s_i w^-1) v = v - 2 B(sigma(w) al_i, v) sigma(w) al_i.
  Reader verdict: FAITHFUL
-/

/-! # The geometric representation is faithful

-/

namespace F8.Roots

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `σ(w s_i w⁻¹) v = v - 2 B(σ w α_i, v) σ w α_i` (internal form of the export
`geometricRepresentation_conj_apply'`, placed here so that the earlier exports can use it). -/
theorem conj_apply (cs : CoxeterSystem M W) (w : W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * cs.simple i * w⁻¹) v =
      v - (2 * CoxeterMatrix.geometricForm M
          (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) v) •
        CoxeterSystem.geometricRepresentation cs w (simpleRoot i) := by
  have hB : CoxeterMatrix.geometricForm M (simpleRoot i)
        (CoxeterSystem.geometricRepresentation cs w⁻¹ v) =
      CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) v := by
    rw [← Bridge.geometricForm_geometricRepresentation cs w (simpleRoot i)
      (CoxeterSystem.geometricRepresentation cs w⁻¹ v), Bridge.geometricRepresentation_apply_inv_apply]
  rw [Bridge.geometricRepresentation_mul_apply, Bridge.geometricRepresentation_mul_apply,
    Bridge.geometricRepresentation_simple_apply, map_sub, map_smul,
    Bridge.geometricRepresentation_apply_inv_apply, hB]

/-- Faithfulness (internal copy of the export `geometricRepresentation_injective'`). -/
theorem injective (cs : CoxeterSystem M W) (hT : TitsFacts cs) :
    Function.Injective (CoxeterSystem.geometricRepresentation cs) := by
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra hne
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hne
  have h1 := hT.2.1 w i hi
  rw [hw, Module.End.one_apply] at h1
  have h2 := h1 i
  rw [Bridge.simpleRoot_apply_self] at h2
  linarith

/-! ### Exports -/
/-- `σ` is faithful. -/
theorem geometricRepresentation_injective' (cs : CoxeterSystem M W) (hT : TitsFacts cs) :
    Function.Injective (CoxeterSystem.geometricRepresentation cs) := by
  exact injective cs hT

/-- `σ(w s_i w⁻¹) v = v - 2 B(β, v) β`, `β = σ(w) α_i`. -/
theorem geometricRepresentation_conj_apply' (cs : CoxeterSystem M W) (w : W) (i : B)
    (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * cs.simple i * w⁻¹) v =
      v - (2 * CoxeterMatrix.geometricForm M
          (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) v) •
        CoxeterSystem.geometricRepresentation cs w (simpleRoot i) := by
  exact conj_apply cs w i v

end F8.Roots
