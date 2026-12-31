/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.RootSystem.FormA
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.Data.Finset.Sum
public import Mathlib.Order.Sum.Order
public import Mathlib.Logic.Relation
public import Mathlib.GroupTheory.Coxeter.Inversion
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.GroupTheory.Coxeter.Basic
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Data.Fintype.EquivFin
public import Library.CoxeterGroups.ParabolicCosets
public import Library.CoxeterGroups.ExchangeCondition
public import Library.CoxeterGroups.ParabolicMembership
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.GroupTheory.Coxeter.Length
public import Library.CoxeterGroups.GeometricRepresentation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Library.RootSystem.Main
public import Library.RootSystem.Bridge

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. (W, S) is a Coxeter system with the matrix M. V is the real vector space of the finitely supported functions on the index set, with the basis of the simple roots a_i. B is the bilinear form with B(a_i, a_j) = -cos(pi / M(i, j)); an entry 0 of M stands for infinity, and then pi / 0 is 0 by convention, so B(a_i, a_j) = -1. The geometric representation s sends the generator s_i to the reflection v -> v - 2 B(a_i, v) a_i. The definitions occur a second time in the namespace of this file, and each theorem is the theorem of the first copy; the definitions of the two copies agree by unfolding.

geometricForm_simpleRoot_simpleRoot is the definition of B on the basis. geometricRepresentation_simple_apply is the definition of the representation on a generator.
geometricForm_geometricRepresentation: a reflection v -> v - 2 B(a_i, v) a_i with B(a_i, a_i) = 1 preserves B, because B(u - 2 B(a_i, u) a_i, v - 2 B(a_i, v) a_i) = B(u, v) - 4 B(a_i, u) B(a_i, v) + 4 B(a_i, u) B(a_i, v). The generators s_i generate W, so every w preserves B.
geometricRepresentation_mul_apply and geometricRepresentation_one_apply say that s is a homomorphism. The next two, geometricRepresentation_inv_apply_apply and geometricRepresentation_apply_inv_apply, follow from w^(-1) w = 1 and w w^(-1) = 1.
geometricRepresentation_injective: this uses the theorem of Tits: if l(w s_i) < l(w), then w a_i has only coefficients <= 0. Suppose that w and w' act in the same way. Then u = w^(-1) w' acts as the identity. If u were not 1, it would have a right descent i, and a_i = u a_i would have only coefficients <= 0; but the coefficient of a_i in itself is 1.
geometricRepresentation_conj_apply: put b = w a_i. Then w s_i w^(-1) v = w (w^(-1) v - 2 B(a_i, w^(-1) v) a_i) = v - 2 B(a_i, w^(-1) v) b, and B(a_i, w^(-1) v) = B(b, v) because w preserves B.

=== STATEMENTS
* geometricForm_simpleRoot_simpleRoot : For every Coxeter matrix M and all indices i, j: B(a_i, a_j) = -cos(pi / M(i, j)). For M(i, j) = 0, which stands for infinity, the quotient is 0 by convention and the value is -1.
  Reader verdict: FAITHFUL
* geometricRepresentation_simple_apply : For every Coxeter system, every index i and every v in V: the generator s_i acts by s_i v = v - 2 B(a_i, v) a_i.
  Reader verdict: FAITHFUL
* geometricForm_geometricRepresentation : For every Coxeter system, every w in W and all u, v in V: B(w u, w v) = B(u, v).
  Reader verdict: FAITHFUL
* geometricRepresentation_mul_apply : For every Coxeter system, all w, w' in W and every v in V: (w w') v = w (w' v).
  Reader verdict: FAITHFUL
* geometricRepresentation_one_apply : For every Coxeter system and every v in V: 1 v = v.
  Reader verdict: FAITHFUL
* geometricRepresentation_inv_apply_apply : For every Coxeter system, every w in W and every v in V: w^(-1) (w v) = v.
  Reader verdict: FAITHFUL
* geometricRepresentation_apply_inv_apply : For every Coxeter system, every w in W and every v in V: w (w^(-1) v) = v.
  Reader verdict: FAITHFUL
* geometricRepresentation_injective : For every Coxeter system (W finite or infinite, any index set) the geometric representation, as a map from W to the linear endomorphisms of V, is injective.
  Reader verdict: FAITHFUL
* geometricRepresentation_conj_apply : For every Coxeter system, every w in W, every index i and every v in V, with b = w a_i: (w s_i w^(-1)) v = v - 2 B(b, v) b.
  Reader verdict: FAITHFUL
-/

/-! # The second copy of the definitions agrees with the first one

-/

namespace F9

open Real

namespace Glue

section F8Lemmas

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `B(α_i, α_j) = -cos (π / M i j)`. -/
theorem geometricForm_simpleRoot_simpleRoot (i j : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -cos (π / M i j) :=
  F8.Bridge.geometricForm_simpleRoot_simpleRoot (M := M) i j

/-- `σ (s i) v = v - 2 B(α_i, v) α_i`. -/
theorem geometricRepresentation_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F8.Bridge.geometricRepresentation_simple_apply cs i v

/-- `σ` preserves `B`. -/
theorem geometricForm_geometricRepresentation (cs : CoxeterSystem M W) (w : W) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w u)
        (CoxeterSystem.geometricRepresentation cs w v) =
      CoxeterMatrix.geometricForm M u v :=
  F8.Bridge.geometricForm_geometricRepresentation cs w u v

/-- `σ` is a left action: `σ (w w') v = σ w (σ w' v)`. -/
theorem geometricRepresentation_mul_apply (cs : CoxeterSystem M W) (w w' : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * w') v =
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w' v) :=
  F8.Bridge.geometricRepresentation_mul_apply cs w w' v

theorem geometricRepresentation_one_apply (cs : CoxeterSystem M W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs 1 v = v :=
  F8.Bridge.geometricRepresentation_one_apply cs v

theorem geometricRepresentation_inv_apply_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w⁻¹ (CoxeterSystem.geometricRepresentation cs w v) = v :=
  F8.Bridge.geometricRepresentation_inv_apply_apply cs w v

theorem geometricRepresentation_apply_inv_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w⁻¹ v) = v :=
  F8.Bridge.geometricRepresentation_apply_inv_apply cs w v

theorem geometricRepresentation_injective (cs : CoxeterSystem M W) :
    Function.Injective (CoxeterSystem.geometricRepresentation cs) :=
  F8.geometricRepresentation_injective cs

/-- the root reflection `s_β` acts as `v ↦ v - 2 B(β, v) β`. -/
theorem geometricRepresentation_conj_apply (cs : CoxeterSystem M W) (w : W) (i : B)
    (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * cs.simple i * w⁻¹) v =
      v - (2 * CoxeterMatrix.geometricForm M
          (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) v) •
        CoxeterSystem.geometricRepresentation cs w (simpleRoot i) :=
  F8.geometricRepresentation_conj_apply cs w i v

end F8Lemmas

end Glue

end F9
