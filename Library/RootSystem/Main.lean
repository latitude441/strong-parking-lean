/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.RootSystem.DihedralWords
public import Library.RootSystem.TitsLemma
public import Library.RootSystem.Faithful
public import Library.RootSystem.Interfaces
public import Library.RootSystem.Bridge
public import Library.RootSystem.PositiveDefinite
public import Library.RootSystem.Chambers
public import Mathlib.Topology.Order.Compact
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

OBJECTS. (W, S) is a Coxeter system with the Coxeter matrix M on the index set B, S = {s_i}; the entry M(i,j) = 0 is read as infinity. l is the length function. V is the real vector space with the basis alpha_i (the simple roots), and B( , ) is the canonical form with B(alpha_i, alpha_j) = -cos(pi/M(i,j)), with the value -1 for M(i,j) = 0. The geometric representation sends s_i to the reflection x |-> x - 2 B(alpha_i, x) alpha_i. It preserves the form. The roots are the vectors w alpha_i. A vector is nonnegative (nonpositive) if all its coefficients in the simple roots are >= 0 (<= 0). For a set J of indices, W_J is the subgroup that the s_j, j in J, generate. The closed chamber is {x : B(alpha_i, x) >= 0 for all i}.

1. Two facts on two generators i different from j. (a) Each reduced word of an element of W_{i,j} is one of the two alternating words of its length. (b) The alternating word of length k is reduced if and only if M(i,j) = 0 or k <= M(i,j).

2. The key lemma (nonneg_of_length_lt, nonpos_of_length_gt). If l(w s_i) > l(w), then w alpha_i is nonnegative; if l(w s_i) < l(w), then w alpha_i is nonpositive. For the first part use induction on l(w). For w = 1 the vector is alpha_i. If w is not 1, take a j with l(w s_j) < l(w); then j is not i. Write w = u y with y in W_{i,j}, l(w) = l(u) + l(y) and l(u) as small as possible. Then u is shorter than w and l(u s_i) > l(u), l(u s_j) > l(u), so u alpha_i and u alpha_j are nonnegative by induction. By 1 the element y is an alternating product of a length k below M(i,j) (no bound for M(i,j) = 0) that ends in s_j. A direct computation in the plane of alpha_i and alpha_j gives y alpha_i = p alpha_i + q alpha_j with coefficients of the form sin(m th)/sin(th), th = pi/M(i,j), 0 <= m <= M(i,j) (or with the coefficients m for M(i,j) = 0). They are >= 0. So w alpha_i = p u alpha_i + q u alpha_j is nonnegative. The second part is the first part for w s_i, because w s_i alpha_i = -w alpha_i.

3. root_nonneg_or_nonpos. Each root is w alpha_i, and l(w s_i) is never l(w). So 2 gives one of the two cases. Both cannot hold, because then the root would be 0, but w is invertible and alpha_i is not 0.

4. geometricRepresentation_injective. Let w act as the identity and let w be different from 1. There is an i with l(w s_i) < l(w). By 2, w alpha_i = alpha_i is nonpositive, which is false.

5. geometricRepresentation_conj_apply. w s_i w^(-1) v = w (w^(-1) v - 2 B(alpha_i, w^(-1) v) alpha_i) = v - 2 B(w alpha_i, v) w alpha_i, because the form is invariant.

6. geometricForm_pos. Let W be finite. Then B is finite. Let Q be the sum over w in W of the standard scalar products of the coordinate vectors of w x and w y; it is invariant and positive definite. Let la be the minimum of B(v,v)/Q(v,v) over all v different from 0. It is attained at some u, by compactness. The form phi = B - la Q is invariant, is >= 0 on each v, and phi(u,u) = 0, so u is in the radical of phi. There is an i with B(alpha_i, u) different from 0: if all these values were 0, each s_k would fix u, so Q(u, alpha_k) = Q(s_k u, s_k alpha_k) = -Q(u, alpha_k) = 0 for each k, and Q(u,u) = 0, which is false. As s_i u - u is a nonzero multiple of alpha_i and the radical is invariant, alpha_i is in the radical, so 0 = phi(alpha_i, alpha_i) = 1 - la Q(alpha_i, alpha_i). So la > 0, and B(v,v) >= la Q(v,v) > 0 for v different from 0.

7. exists_mem_closedChamber. By 6 the form is not degenerate, so there is a vector r with B(r, alpha_i) = 1 for each i. Take w in the finite group W such that B(r, w x) is maximal. If B(alpha_i, w x) < 0 for some i, then B(r, s_i w x) = B(r, w x) - 2 B(alpha_i, w x) is larger, a contradiction. So w x is in the closed chamber.

8. fix_iff_mem_parabolic. Let J be the set of the i with B(alpha_i, x) = 0. Each s_i, i in J, fixes x, so W_J fixes x. For the converse show, by induction on l(w): if x and w x are in the closed chamber, then w x = x and w is in W_J. If w is not 1, take i with l(w s_i) < l(w). By 2 the vector w alpha_i is nonpositive, so 0 <= B(alpha_i, x) = B(w alpha_i, w x) <= 0. So i is in J, s_i x = x, and the induction applies to w s_i.

=== STATEMENTS
* root_nonneg_or_nonpos : For each Coxeter system (W finite or infinite, any index set) and each root b: b has all coefficients in the simple roots >= 0, or b has all coefficients <= 0; and not both.
  Reader verdict: FAITHFUL
* geometricRepresentation_injective : For each Coxeter system, finite or infinite, the geometric representation is injective as a map from W to the linear endomorphisms of the real space with the basis of the simple roots.
  Reader verdict: FAITHFUL
* geometricRepresentation_conj_apply : For each Coxeter system, each w in W, each index i and each vector v: with b = w alpha_i, the element w s_i w^(-1) sends v to v - 2 B(b,v) b.
  Reader verdict: FAITHFUL
* geometricForm_pos : Let W be finite. For each vector v different from 0 in the space of the simple roots, B(v,v) > 0. Here B(alpha_i, alpha_j) = -cos(pi/M(i,j)), with the value -1 for the entry 0.
  Reader verdict: FAITHFUL
* exists_mem_closedChamber : Let W be finite. For each vector x there is a w in W such that B(alpha_i, w x) >= 0 for all i.
  Reader verdict: FAITHFUL
* fix_iff_mem_parabolic : Let W be finite, let x satisfy B(alpha_i, x) >= 0 for all i, and let w be in W. Then w x = x if and only if w is in the subgroup that the simple reflections s_i with B(alpha_i, x) = 0 generate.
  Reader verdict: FAITHFUL
-/

/-! # The main facts on roots and chambers

-/

namespace F8

attribute [local instance high] Finset.decidableDforallFinset

section DIH

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem reducedWord_eq_alternatingWord (cs : CoxeterSystem M W) {i j : B} (hij : i ≠ j)
    {ω : List B} (hω : cs.IsReduced ω) (hW : cs.wordProd ω ∈ parabolic cs {i, j}) :
    ω = CoxeterSystem.alternatingWord i j ω.length ∨
      ω = CoxeterSystem.alternatingWord j i ω.length := by
  exact Dih.reducedWord_eq_alternatingWord' cs hij hω hW

/-- every `k` when `M i j = 0` (read as `∞`). -/
theorem isReduced_alternatingWord_iff (cs : CoxeterSystem M W) {i j : B} (hij : i ≠ j) (k : ℕ) :
    cs.IsReduced (CoxeterSystem.alternatingWord i j k) ↔ (M i j = 0 ∨ k ≤ M i j) := by
  exact Dih.isReduced_alternatingWord_iff' cs hij k

end DIH

section ROOT

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem root_nonneg_or_nonpos (cs : CoxeterSystem M W) :
    ∀ β ∈ roots cs, (IsNonneg β ∨ IsNonpos β) ∧ ¬ (IsNonneg β ∧ IsNonpos β) := by
  exact (Tits.titsFacts' cs
    ⟨fun _ _ hij _ hω hW => reducedWord_eq_alternatingWord cs hij hω hW,
      fun _ _ hij k => isReduced_alternatingWord_iff cs hij k⟩).2.2

theorem nonneg_of_length_lt (cs : CoxeterSystem M W) (w : W) (i : B)
    (h : cs.length w < cs.length (w * cs.simple i)) :
    IsNonneg (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) := by
  exact (Tits.titsFacts' cs
    ⟨fun _ _ hij _ hω hW => reducedWord_eq_alternatingWord cs hij hω hW,
      fun _ _ hij k => isReduced_alternatingWord_iff cs hij k⟩).1 w i h

theorem nonpos_of_length_gt (cs : CoxeterSystem M W) (w : W) (i : B)
    (h : cs.length (w * cs.simple i) < cs.length w) :
    IsNonpos (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) := by
  exact (Tits.titsFacts' cs
    ⟨fun _ _ hij _ hω hW => reducedWord_eq_alternatingWord cs hij hω hW,
      fun _ _ hij k => isReduced_alternatingWord_iff cs hij k⟩).2.1 w i h

theorem geometricRepresentation_injective (cs : CoxeterSystem M W) :
    Function.Injective (CoxeterSystem.geometricRepresentation cs) := by
  exact Roots.geometricRepresentation_injective' cs
    ⟨fun w i h => nonneg_of_length_lt cs w i h,
      fun w i h => nonpos_of_length_gt cs w i h, root_nonneg_or_nonpos cs⟩

/--
`v ↦ v - 2 B(β, v) β`. -/
theorem geometricRepresentation_conj_apply (cs : CoxeterSystem M W) (w : W) (i : B)
    (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * cs.simple i * w⁻¹) v =
      v - (2 * CoxeterMatrix.geometricForm M
          (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) v) •
        CoxeterSystem.geometricRepresentation cs w (simpleRoot i) := by
  exact Roots.geometricRepresentation_conj_apply' cs w i v

end ROOT

section PDFOR

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `B(v, v) > 0` for `v ≠ 0`. -/
theorem geometricForm_pos [Finite W] (cs : CoxeterSystem M W) (v : B →₀ ℝ) (hv : v ≠ 0) :
    0 < CoxeterMatrix.geometricForm M v v := by
  exact PD.geometricForm_pos' cs v hv

end PDFOR

section CH

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem exists_mem_closedChamber [Finite W] (cs : CoxeterSystem M W) (x : B →₀ ℝ) :
    ∃ w : W, CoxeterSystem.geometricRepresentation cs w x ∈ closedChamber M := by
  exact CH.exists_mem_closedChamber' cs (fun v hv => geometricForm_pos cs v hv)
    ⟨fun w i h => nonneg_of_length_lt cs w i h,
      fun w i h => nonpos_of_length_gt cs w i h, root_nonneg_or_nonpos cs⟩ x

/-- B(α_i, x) = 0}`. -/
theorem fix_iff_mem_parabolic [Finite W] (cs : CoxeterSystem M W) {x : B →₀ ℝ}
    (hx : x ∈ closedChamber M) (w : W) :
    CoxeterSystem.geometricRepresentation cs w x = x ↔ w ∈ parabolic cs (wallIndices M x) := by
  exact CH.fix_iff_mem_parabolic' cs
    ⟨fun w i h => nonneg_of_length_lt cs w i h,
      fun w i h => nonpos_of_length_gt cs w i h, root_nonneg_or_nonpos cs⟩ hx w

end CH

end F8
