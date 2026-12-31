/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The definitions of the geometric representation in this file are changed copies (Section 4 (b) of the licence: another namespace, and only a part of the declarations):
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE. Authors: The Tau Ceti contributors.
Source: github.com/TauCetiProject/TauCeti, commit cebc9b6046b14d2bd8d1c1088707109cdbac3a77, file TauCeti/GroupTheory/Coxeter/Geometric.lean.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.Coxeter.Inversion
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Lattice.Nat
public import Library.CoxeterGroups.GeometricRepresentation

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof. The file has a second copy of the definitions of the geometric form and the geometric representation, and one theorem.

Objects. M is a Coxeter matrix on the index set B; the entry 0 stands for infinity. V is the real vector space of the finitely supported functions on B, with the basis al_i. geometricForm M is the bilinear form with B(al_i, al_j) = -cos(pi/M(i,j)); for M(i,j) = 0 the convention pi/0 = 0 gives -1, and for i = j it gives 1. geometricReflection M i is the linear map v -> v - 2 B(al_i, v) al_i. simpleRoot i is al_i.

isLiftable_geometricReflection. The claim is that the maps R_i = geometricReflection M i satisfy (R_i R_j)^M(i,j) = 1 for all i, j. The definitions here are equal to those of the first copy, so the theorem is the theorem of the first copy (pow_geometricReflection_mul_eq_one_iff: (R_i R_j)^k = 1 if and only if M(i,j) divides k). The reason is as follows.
- i = j: M(i,i) = 1, and R_i R_i = 1, because B(al_i, al_i) = 1 gives R_i al_i = -al_i, and R_i fixes the orthogonal space of al_i.
- i != j and M(i,j) = 0: the claim is (R_i R_j)^0 = 1.
- i != j and m = M(i,j) >= 2: on the plane spanned by al_i and al_j the form is positive definite, because |cos(pi/m)| < 1. The two lines orthogonal to al_i and al_j have the angle pi/m, so R_i R_j is a rotation by 2 pi/m on this plane. It fixes each vector that is orthogonal to the plane, and V is the direct sum of the plane and its orthogonal space. So (R_i R_j)^m = 1.
Thus the map s_i -> R_i extends to a homomorphism from the Coxeter group to the linear maps of V. This is the representation geometricRepresentation.

=== STATEMENTS
* isLiftable_geometricReflection : Let M be a Coxeter matrix on an index set B (B can be infinite). For all i, j in B, the linear maps R_i(v) = v - 2 B(al_i, v) al_i on the real vector space with the basis (al_i) satisfy (R_i R_j)^M(i,j) = 1, where B(al_i, al_j) = -cos(pi/M(i,j)). For M(i,j) = 0 (infinity) this is the empty condition (R_i R_j)^0 = 1.
  Reader verdict: FAITHFUL
-/

/-! # The geometric form, second copy of the definitions

-/

namespace F9

attribute [local instance high] Finset.decidableDforallFinset

section GeomRep

open Real

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

/-! ### The canonical bilinear form -/
/-- **The canonical bilinear form of a Coxeter matrix** on the free real vector space on the
index set: the symmetric form whose Gram matrix in the basis of simple roots has entries
`-cos (π / M i i')`. The diagonal entries are `-cos π = 1`, and a pair of indices with no
relation between them (`M i i' = 0`, read as `∞`) contributes `-cos 0 = -1`. -/
noncomputable def geometricForm : LinearMap.BilinForm ℝ (B →₀ ℝ) :=
  Finsupp.linearCombination ℝ fun i ↦
    Finsupp.linearCombination ℝ fun i' ↦ -cos (π / M i i')

/-! ### The simple reflections -/
/-- **The simple reflection of the geometric representation** attached to an index `i`: the
reflection `v ↦ v - 2 B(αᵢ, v) αᵢ` of the free real vector space on the index set in the
hyperplane orthogonal to the `i`-th simple root `αᵢ`, for the canonical form `B`. -/
noncomputable def geometricReflection (i : B) : Module.End ℝ (B →₀ ℝ) :=
  LinearMap.id -
    (LinearMap.toSpanSingleton ℝ (B →₀ ℝ) (Finsupp.single i 1)).comp
      ((2 : ℝ) • geometricForm M (Finsupp.single i 1))

/-- **The simple reflections of the geometric representation satisfy the Coxeter relations.** -/
theorem isLiftable_geometricReflection : M.IsLiftable (geometricReflection M) := by
  exact F2.CoxGeom.CoxeterMatrix.isLiftable_geometricReflection M

end CoxeterMatrix

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- **The standard geometric representation of a Coxeter system**: the representation of `W` on
the free real vector space on the index set in which the `i`-th simple reflection acts as the
reflection `v ↦ v - 2 B(αᵢ, v) αᵢ` in the hyperplane orthogonal to the `i`-th simple root, for
the canonical bilinear form `B = CoxeterMatrix.geometricForm M`.
The Coxeter relations hold, but for three different reasons. At `i = i'` the entry is `1` and the
relation says that a reflection is an involution. For `i ≠ i'` with `M i i'` nonzero, hence at least
two (an off-diagonal entry is never `1`), the plane spanned by the two simple roots is Euclidean and
the two reflections compose to the rotation through `2 π / M i i'`, whose `M i i'`-th power is the
identity. For `i ≠ i'` with
`M i i' = 0`, read as `∞`, that plane is instead degenerate and the composite is a shear, of
infinite order; there the relation to be checked is the vacuous `(σᵢ σᵢ')^0 = 1`. -/
noncomputable def geometricRepresentation : Representation ℝ W (B →₀ ℝ) :=
  cs.lift ⟨CoxeterMatrix.geometricReflection M, CoxeterMatrix.isLiftable_geometricReflection M⟩

end CoxeterSystem

end GeomRep

section Roots

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The simple root `α_i`: the `i`-th basis vector of `B →₀ ℝ`. -/
noncomputable def simpleRoot (i : B) : B →₀ ℝ :=
  Finsupp.single i 1

end Roots

end F9
