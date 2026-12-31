/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The definitions of the geometric representation in this file are changed copies (Section 4 (b) of the licence: another namespace, and only a part of the declarations):
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE. Authors: The Tau Ceti contributors.
Source: github.com/TauCetiProject/TauCeti, commit cebc9b6046b14d2bd8d1c1088707109cdbac3a77, files TauCeti/GroupTheory/Coxeter/Geometric.lean and Parabolic.lean.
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
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Library.CoxeterGroups.GeometricRepresentation

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. M is a Coxeter matrix on an index set B: M(i,i) = 1, M(i,j) = M(j,i), and M(i,j) is not 1 for i not j; the entry 0 is read as infinity. V is the real vector space with the basis alpha_i (i in B), the simple roots. The canonical bilinear form has the values B(alpha_i, alpha_j) = -cos(pi/M(i,j)) (with pi/0 = 0, so that the entry 0 gives -1). The simple reflection is s_i(v) = v - 2*B(alpha_i, v)*alpha_i. The file also defines the geometric representation, the standard parabolic subgroups W_J, the roots w(alpha_i), non-negative and non-positive vectors, the closed fundamental chamber (B(alpha_i,x) >= 0 for all i) with its walls, fundamental weights and the Coxeter graph (i and j are joined if i is not j and M(i,j) is not 2). These are definitions; they claim nothing.

isLiftable_geometricReflection. The relations (s_i*s_j)^(M(i,j)) = 1 have three cases.
For i = j the entry is 1, and s_i*s_i = 1, since B(alpha_i, alpha_i) = -cos(pi) = 1.
For i not j with m = M(i,j) not 0, m is at least 2. Put t = pi/m. The form on the plane of alpha_i and alpha_j has the matrix with diagonal 1 and other entry -cos(t); it is positive definite, as cos(t)^2 < 1. The two reflections act on this plane as reflections whose product is the rotation by 2*t. On the subspace of the vectors v with B(alpha_i,v) = B(alpha_j,v) = 0 both are the identity, and this subspace and the plane span V. So the power m of the product is the identity.
For M(i,j) = 0 the relation is (s_i*s_j)^0 = 1, and there is nothing to prove.
So the relations hold and there is a representation of the Coxeter group in which each generator acts by s_i. The Lean proof takes the theorem from the copy of the same construction in the file Library.CoxeterGroups.GeometricRepresentation, where the exact order of the product is computed (pow_geometricReflection_mul_eq_one_iff).

=== STATEMENTS
* isLiftable_geometricReflection : Let M be a Coxeter matrix on an arbitrary index set B, with the entry 0 read as infinity. Let V be the real vector space of the finitely supported functions on B, with the basis alpha_i. Let s_i(v) = v - 2*B(alpha_i,v)*alpha_i with the bilinear form B(alpha_i, alpha_j) = -cos(pi/M(i,j)), where pi/0 = 0. Then (s_i*s_j)^(M(i,j)) = 1 in the ring of linear endomorphisms of V for all i, j in B (for M(i,j) = 0 this is the empty statement on the power 0).
  Reader verdict: FAITHFUL
-/

/-! # Roots, chambers and fundamental weights of a finite Coxeter group

-/

namespace F8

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

section Parabolic

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The standard parabolic subgroup `W_J` of a Coxeter system: the subgroup generated by the simple
reflections `s_j`, `j ∈ J`. -/
def parabolic (cs : CoxeterSystem M W) (J : Set B) : Subgroup W :=
  Subgroup.closure (cs.simple '' J)

end Parabolic

section Roots

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The simple root `α_i`: the `i`-th basis vector of `B →₀ ℝ`. -/
noncomputable def simpleRoot (i : B) : B →₀ ℝ :=
  Finsupp.single i 1

/-- The roots `Φ = {σ(w) α_i : w ∈ W, i ∈ B}` of the geometric representation `σ`. -/
def roots (cs : CoxeterSystem M W) : Set (B →₀ ℝ) :=
  {β | ∃ (w : W) (i : B), CoxeterSystem.geometricRepresentation cs w (simpleRoot i) = β}

/-- `v` is nonnegative: every coefficient of `v` in the basis of simple roots is `≥ 0`. -/
def IsNonneg (v : B →₀ ℝ) : Prop :=
  ∀ i, 0 ≤ v i

/-- `v` is nonpositive: every coefficient of `v` in the basis of simple roots is `≤ 0`. -/
def IsNonpos (v : B →₀ ℝ) : Prop :=
  ∀ i, v i ≤ 0

end Roots

section Chambers

variable {B : Type*}

/-- The closed fundamental chamber `C̄ = {x : B(α_i, x) ≥ 0 for every i}`. -/
def closedChamber (M : CoxeterMatrix B) : Set (B →₀ ℝ) :=
  {x | ∀ i, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot i) x}

/-- `J(x) = {i : B(α_i, x) = 0}`: the walls of the fundamental chamber that contain `x`. -/
def wallIndices (M : CoxeterMatrix B) (x : B →₀ ℝ) : Set B :=
  {i | CoxeterMatrix.geometricForm M (simpleRoot i) x = 0}

/-- `ω` is a family of fundamental weights: `B(α_j, ω_i) = 1` if `j = i` and `0` otherwise. -/
def IsFundamentalWeights [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) : Prop :=
  ∀ i j, CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0

end Chambers

end F8
