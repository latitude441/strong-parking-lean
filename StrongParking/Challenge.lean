/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Hand proof and fidelity statement

=== HAND PROOF
This file states Theorems 1.1 to 1.5, Theorem 12.9, two facts from its proof and Corollary 12.10 of "The Strong Parking Conjecture for reflection groups". Theorems 1.6 and 1.7 appear in `Statements.lean` as `StrongParking.proposition_triv` and `StrongParking.collision_printed` (Corollary 8.9).

The file defines the objects of the theorems from the library Mathlib only: the parking functions as pairs of a coset and a tuple, the rotation, the action of W, the fixed points of a polynomial map, reduced maps, the multiplicity, real and complex reflection groups, Coxeter elements, degrees and codegrees, systems, and the bijections. In the introduction the number k of the paper is m + 1 with a natural number m.

The proofs in the file only show that the definitions make sense: the rotation of tuples, the rotation of pairs and the action of W are given with their inverse maps, so that their integral powers are defined, and some sets of maps are closed under addition and multiplication by scalars.

rightMul_one. For a set C in a group and an element x let C x be the set of the elements t x with t in C. For x = 1 an element g of C 1 is t 1 = t with t in C, so g is in C. Conversely g = g 1 for g in C. With the rule (C x) y = C (x y) (`rightMul_rightMul`, which is the associative law) this is used for the rotation of pairs: the map multiplies the coset by b^(-1) = v_0 ... v_(k-1) c^(-1) on the right, the inverse map multiplies by its inverse, and C b^(-1) b = C 1 = C.

=== STATEMENTS
* rightMul_one : For every group G and every subset C of G: the set C 1 = {g : g = t 1 for some t in C} is C.
  Reader verdict: FAITHFUL

The six propositions of the introduction, and how they differ from the print. `Solution.lean` proves each of them; the hand proofs, and the statements in words, are in its first comment. In all of them k = m + 1.
* Theorem_1_1 : the printed Theorem 1.1. It says more in one clause: the reflection length of c is n, which the print has in Theorem 1.3. The number h is the order of c. The multiplicity of an eigenvalue is its multiplicity as a root of the characteristic polynomial; for a matrix of finite order this is the dimension of the eigenspace. The last clause is the printed sentence in brackets on w^j and w^(-j).
* Theorem_1_2 : the printed Theorem 1.2 without its last sentence. Zariski open means: the set of the points at which some function of a family of polynomial functions on the vector space of the equivariant homogeneous maps is not 0. The multiplicity `mult T v` is the dimension over C of the local ring at v of the equations T(x) = x.
* Theorem_1_2_D : the last sentence of the printed Theorem 1.2, that is, (1) and (2) for the groups, the elements c and the numbers w of Theorem 1.3.
* Theorem_1_3 : the printed Theorem 1.3, with (1), (2) and (3) of Theorem 1.1 written out. `SatisfiesD` has the degrees and the codegrees as lists in an order with d_i + ds_i = h; the print orders the lists and puts h = d_n, and the condition here is not stronger. The number of the factorizations is an equation in Q. `BraidEq` is the equivalence relation that `BraidMove` generates. `BraidMove` is the inverse of the printed move, so the classes are the orbits of the braid group.
* Theorem_1_4 : the printed Theorem 1.4. The four statements are a list in `List.TFAE`. The sentence on real groups in (3) is the second clause, for each integer u; `IsRealGroup` means that a change of basis makes all matrices real. The degree of the field is the third clause, an equation in Q.
* Theorem_1_5 : the printed Theorem 1.5. That Cat^(k)(q) is a polynomial with coefficients in the natural numbers is the clause that P exists, and `IsCat` is its equation without denominators. `rotTuple` is the rotation g of the tuples, and `shiftTuple` is the second rotation.
These six propositions and the definitions they use were read and compared with the print: Theorem_1_1 and Theorem_1_5 STRONGER (the length of c, and the natural coefficients), the other four SAME. The verdicts for the theorems are in `Solution.lean` and `Statements.lean`. The seven further propositions state the unitary pair theorem, the existence conclusions from Steps 1 and 2 of its proof, and the four cases of the corollary with the degree lists and (D) as hypotheses.
-/

/-!
# Theorems 1.1 to 1.5 and 12.9 and Corollary 12.10, stated from Mathlib definitions only

This file imports only Mathlib and defines every further notion here. Each of the thirteen statements
is a definition of type `Prop`. `Solution.lean` proves each of them.

Conventions. In the introduction `k = m + 1`. In Theorem 12.9 `m` is the multiplier of `a`. The space `V` is `ℂ^n`, as `Fin n → ℂ`. A polynomial map `T : V → V`
is the family of its `n` coordinates. A real reflection group is a subgroup of the linear isometries of `ℝ^n`, and it acts on `ℂ^n` by the
same matrices. A complex reflection group is a subgroup of `GL_n(ℂ)`. The Coxeter number `h` of a real group is the order of the Coxeter
element `c`.
-/

namespace StrongParking.Challenge

open MvPolynomial Module Matrix
open scoped RealInnerProductSpace

/-! ## Pairs of a coset and a tuple, and the rotation -/
section pairs
variable {G : Type} [Group G]

/-- The rotation of tuples: `(v_0, .., v_k) ↦ (b v_0 b⁻¹, b, v_1, .., v_(k-1))` with `b = c v_k c⁻¹` and `k = m + 1`, as a permutation of all tuples. -/
def rotTuple (c : G) {m : ℕ} : Equiv.Perm (Fin (m + 2) → G) where
  toFun v := Fin.cons (c * v (Fin.last _) * c⁻¹ * v 0 * (c * v (Fin.last _) * c⁻¹)⁻¹)
    (Fin.cons (c * v (Fin.last _) * c⁻¹) (fun i : Fin m => v i.succ.castSucc))
  invFun v := Fin.cons ((v 1)⁻¹ * v 0 * v 1) (Fin.snoc (fun i : Fin m => v i.succ.succ) (c⁻¹ * v 1 * c) : Fin (m + 1) → G)
  left_inv v := by
    refine funext fun i => Fin.cases ?_ (fun i => Fin.lastCases ?_ (fun i => ?_) i) i
    · simp only [Fin.cons_zero, show (1 : Fin (m + 2)) = Fin.succ 0 from rfl, Fin.cons_succ]
      group
    · simp only [show (1 : Fin (m + 2)) = Fin.succ 0 from rfl, Fin.cons_succ, Fin.cons_zero, Fin.snoc_last]
      rw [Fin.succ_last]; group
    · simp only [Fin.cons_succ, Fin.snoc_castSucc]
      rw [Fin.succ_castSucc]
  right_inv v := by
    refine funext fun i => Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
    · simp only [Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]
      group
    · simp only [Fin.cons_succ, Fin.cons_zero, ← Fin.succ_last, Fin.snoc_last]
      change _ = v 1
      group
    · simp only [Fin.cons_succ, ← Fin.succ_castSucc, Fin.snoc_castSucc]

/-- The product `C x` of a set `C` and an element `x`. -/
def rightMul (C : Set G) (x : G) : Set G := {g | ∃ t ∈ C, g = t * x}

theorem rightMul_rightMul (C : Set G) (x y : G) : rightMul (rightMul C x) y = rightMul C (x * y) := by
  ext g; constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, mul_assoc _ _ _⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨t * x, ⟨t, ht, rfl⟩, (mul_assoc _ _ _).symm⟩

theorem rightMul_one (C : Set G) : rightMul C 1 = C := by
  ext g; constructor
  · rintro ⟨t, ht, rfl⟩; rwa [mul_one]
  · intro h; exact ⟨g, h, (mul_one g).symm⟩

/-- The rotation `g` of the paper: `(C; v_0, .., v_k) ↦ (C b⁻¹; b v_0 b⁻¹, b, v_1, .., v_(k-1))`, `b = c v_k c⁻¹`. The factor of the coset is written
`v_0 .. v_(k-1) c⁻¹`, which is `b⁻¹` when `v_0 .. v_k = c`. It is a permutation of all pairs, so `g ^ j` has a meaning for each integer `j`. -/
def rot (c : G) {m : ℕ} : Equiv.Perm (Set G × (Fin (m + 2) → G)) where
  toFun a := (rightMul a.1 ((List.ofFn (Fin.init a.2)).prod * c⁻¹), rotTuple c a.2)
  invFun a := (rightMul a.1 ((List.ofFn (Fin.init ((rotTuple c).symm a.2))).prod * c⁻¹)⁻¹, (rotTuple c).symm a.2)
  left_inv a := by
    refine Prod.ext ?_ ((rotTuple c).symm_apply_apply a.2)
    change rightMul (rightMul a.1 _) ((List.ofFn (Fin.init ((rotTuple c).symm (rotTuple c a.2)))).prod * c⁻¹)⁻¹ = a.1
    rw [(rotTuple c).symm_apply_apply, rightMul_rightMul, mul_inv_cancel, rightMul_one]
  right_inv a := by
    refine Prod.ext ?_ ((rotTuple c).apply_symm_apply a.2)
    change rightMul (rightMul a.1 _) _ = a.1
    rw [rightMul_rightMul, inv_mul_cancel, rightMul_one]

/-- The action of `w` on the pairs: left multiplication on the coset. -/
def leftAct (w : G) {k : ℕ} : Equiv.Perm (Set G × (Fin k → G)) where
  toFun a := ({g | ∃ t ∈ a.1, g = w * t}, a.2)
  invFun a := ({g | ∃ t ∈ a.1, g = w⁻¹ * t}, a.2)
  left_inv a := by
    refine Prod.ext (Set.ext fun g => ⟨?_, fun h => ⟨w * g, ⟨g, h, rfl⟩, by group⟩⟩) rfl
    rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; simpa using ht
  right_inv a := by
    refine Prod.ext (Set.ext fun g => ⟨?_, fun h => ⟨w⁻¹ * g, ⟨g, h, rfl⟩, by group⟩⟩) rfl
    rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; simpa using ht

/-- The second rotation of tuples, of Theorem 1.5 (3): `(v_0, .., v_k) ↦ (b, v_0, .., v_(k-1))`, `b = c v_k c⁻¹`. -/
def shiftTuple (c : G) {k : ℕ} : Equiv.Perm (Fin (k + 1) → G) where
  toFun v := Fin.cons (c * v (Fin.last k) * c⁻¹) (Fin.init v)
  invFun v := Fin.snoc (Fin.tail v) (c⁻¹ * v 0 * c)
  left_inv v := by
    refine funext fun i => Fin.lastCases ?_ (fun i => ?_) i
    · simp [mul_assoc]
    · simp [Fin.init]
  right_inv v := by
    refine funext fun i => Fin.cases ?_ (fun i => ?_) i
    · simp [mul_assoc]
    · simp [Fin.tail]

/-- One move of the braid group on a word: `(.., a, b, ..) ↦ (.., a b a⁻¹, a, ..)`. -/
def BraidMove (l l' : List G) : Prop :=
  ∃ (l1 : List G) (a b : G) (l2 : List G), l = l1 ++ a :: b :: l2 ∧ l' = l1 ++ (a * b * a⁻¹) :: a :: l2

/-- Two words are in one orbit of the braid group: the equivalence relation that the moves generate. -/
def BraidEq : List G → List G → Prop := Relation.EqvGen BraidMove

end pairs

/-! ## Polynomial maps -/
section maps
variable {n : ℕ}

/-- The set `V^T` of the fixed points of `T`. -/
def Fixed (T : Fin n → MvPolynomial (Fin n) ℂ) : Set (Fin n → ℂ) := {x | ∀ i, eval x (T i) = x i}

/-- `T` is reduced: each fixed point is simple, that is, `1` is not an eigenvalue of the differential of `T` at a fixed point. -/
def Reduced (T : Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ x ∈ Fixed T, ∀ u : Fin n → ℂ, (Matrix.of fun i j => eval x (pderiv j (T i))) *ᵥ u = u → u = 0

/-- The ideal of `V^T`: the coordinates of `T(x) - x` generate it. -/
noncomputable def fixedIdeal (T : Fin n → MvPolynomial (Fin n) ℂ) : Ideal (MvPolynomial (Fin n) ℂ) := Ideal.span (Set.range fun i => T i - X i)

/-- The classes, modulo the ideal of `V^T`, of the polynomials that are not `0` at `v`. -/
noncomputable def denom (T : Fin n → MvPolynomial (Fin n) ℂ) (v : Fin n → ℂ) : Submonoid (MvPolynomial (Fin n) ℂ ⧸ fixedIdeal T) :=
  Submonoid.map (Ideal.Quotient.mk (fixedIdeal T))
    { carrier := {p | eval v p ≠ 0}
      mul_mem' := fun {a b} ha hb => by
        change eval v (a * b) ≠ 0
        rw [map_mul]; exact mul_ne_zero ha hb
      one_mem' := by
        change eval v 1 ≠ 0
        rw [map_one]; exact one_ne_zero }

/-- The multiplicity of the fixed point `v` of `T`: the dimension of the local ring at `v`. -/
noncomputable def mult (T : Fin n → MvPolynomial (Fin n) ℂ) (v : Fin n → ℂ) : ℕ := finrank ℂ (Localization (denom T v))

/-- The polynomial functions on a complex vector space: the algebra that the linear forms generate. -/
noncomputable def PolyFun (E : Type*) [AddCommGroup E] [Module ℂ E] : Subalgebra ℂ (E → ℂ) :=
  Algebra.adjoin ℂ (Set.range fun φ : Module.Dual ℂ E => (φ : E → ℂ))

/-- `U` is Zariski open: it is the set of the points at which some function of a set of polynomial functions is not `0`. -/
def ZariskiOpen {E : Type*} [AddCommGroup E] [Module ℂ E] (U : Set E) : Prop :=
  ∃ S : Set (E → ℂ), (∀ f ∈ S, f ∈ PolyFun E) ∧ U = {v | ∃ f ∈ S, f v ≠ 0}

end maps

/-! ## Finite real reflection groups -/
section real

/-- `g` is the reflection in the hyperplane orthogonal to `a`. -/
def IsReflectionIn {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (a : V) (g : V ≃ₗᵢ[ℝ] V) : Prop :=
  a ≠ 0 ∧ ∀ x, g x = x - (2 * ⟪a, x⟫ / ⟪a, a⟫) • a

variable {n : ℕ} (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)))

/-- `W` is a finite irreducible real reflection group of rank `n`, and `n ≥ 1`. -/
structure IsRealReflectionGroup : Prop where
  finite : Finite W
  generated : Subgroup.closure {g | g ∈ W ∧ ∃ a, IsReflectionIn a g} = W
  nontrivial : Nontrivial (EuclideanSpace ℝ (Fin n))
  irreducible : ∀ E : Submodule ℝ (EuclideanSpace ℝ (Fin n)), (∀ g ∈ W, ∀ x ∈ E, g x ∈ E) → E = ⊥ ∨ E = ⊤

/-- `c` is a Coxeter element: the product, in some order, of the simple reflections of a simple system of `W`. -/
def IsCoxeterElement (c : W) : Prop :=
  ∃ (α : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n))) (s : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))) → W),
    (∀ i, ‖α i‖ = 1) ∧ (∀ i, IsReflectionIn (α i) (s i : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) ∧
    (∀ i j, i ≠ j → ⟪α i, α j⟫ = -Real.cos (Real.pi / orderOf (s i * s j))) ∧
    Subgroup.closure (Set.range s) = ⊤ ∧ c = (List.ofFn s).prod

/-- The reflection length. -/
noncomputable def realLength (g : W) : ℕ :=
  sInf {k | ∃ l : List W, l.length = k ∧
    (∀ t ∈ l, ∃ a, IsReflectionIn a (t : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) ∧ l.prod = g}

/-- The coset `u W_X`, where `X` is the set of the fixed points of `x` and `W_X` fixes `X` pointwise. -/
def realCoset (u x : W) : Set W :=
  {g | ∃ t : W, (∀ v : EuclideanSpace ℝ (Fin n), (x : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) v = v →
    (t : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) v = v) ∧ g = u * t}

/-- `Park_c(k)`: the pairs `(u W_X; v_0, .., v_k)` with `X = Fix(v_0)`, `v_0 .. v_k = c` and `ℓ(v_0) + .. + ℓ(v_k) = ℓ(c)`. -/
noncomputable def realPark (c : W) (k : ℕ) : Set (Set W × (Fin (k + 1) → W)) :=
  {a | (∃ u, a.1 = realCoset W u (a.2 0)) ∧ (List.ofFn a.2).prod = c ∧ ∑ i, realLength W (a.2 i) = realLength W c}

/-- The matrix of `w` on `V = ℂ^n`. -/
noncomputable def realMat (w : W) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => (((w.1 (EuclideanSpace.single j 1)) i : ℝ) : ℂ)

/-- The space of the homogeneous maps `V → V` of degree `D` that commute with `W`. -/
noncomputable def realMaps (D : ℕ) : Submodule ℂ (Fin n → MvPolynomial (Fin n) ℂ) where
  carrier := {θ | (∀ i, (θ i).IsHomogeneous D) ∧
    ∀ (w : W) (x : Fin n → ℂ) (i : Fin n), eval (realMat W w *ᵥ x) (θ i) = ∑ j, realMat W w i j * eval x (θ j)}
  add_mem' := fun {a b} ha hb => ⟨fun i => (ha.1 i).add (hb.1 i), fun w x i => by
    simp only [Pi.add_apply, map_add, ha.2, hb.2, mul_add, Finset.sum_add_distrib]⟩
  zero_mem' := ⟨fun i => isHomogeneous_zero _ _ _, fun w x i => by simp⟩
  smul_mem' := fun a θ h => ⟨fun i => by
      rw [Pi.smul_apply, smul_eq_C_mul]; simpa using (isHomogeneous_C (Fin n) a).mul (h.1 i), fun w x i => by
    simp only [Pi.smul_apply, smul_eval, h.2, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring⟩

/-- `T` is a system of degree `D`: a homogeneous map of degree `D` that commutes with `W` and has the only zero `0`. -/
def IsRealSystem (D : ℕ) (T : Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  T ∈ realMaps W D ∧ ∀ x : Fin n → ℂ, (∀ i, eval x (T i) = 0) → x = 0

variable {W}

/-- `ω = exp(2 π i / (k h))` with `k = m + 1`, where `h` is the order of `c`. -/
noncomputable def omega (c : W) (m : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (((m + 1 : ℕ) : ℂ) * orderOf c))

/-- There is a bijection `V^T → Park_c(k)`, `k = m + 1`, that commutes with `W` and carries the multiplication by `ω` to the rotation `g`. -/
def HasRealBijection (c : W) (m : ℕ) (T : Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ Φ : (Fin n → ℂ) → Set W × (Fin (m + 2) → W), Set.BijOn Φ (Fixed T) (realPark W c (m + 1)) ∧
    (∀ w : W, ∀ x ∈ Fixed T, realMat W w *ᵥ x ∈ Fixed T ∧ Φ (realMat W w *ᵥ x) = leftAct w (Φ x)) ∧
    ∀ x ∈ Fixed T, omega c m • x ∈ Fixed T ∧ Φ (omega c m • x) = rot c (Φ x)

end real

/-! ## Complex reflection groups with the condition (D) -/
section complex
variable {n : ℕ} (W : Subgroup (GL (Fin n) ℂ))

variable {W} in
/-- The matrix of an element of the group. -/
abbrev mat (w : W) : Matrix (Fin n) (Fin n) ℂ := ((w : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)

variable {W} in
/-- `w` is a complex reflection: `1 - w` has rank one. -/
def IsReflection (w : W) : Prop := (1 - mat w).rank = 1

/-- `W` is a finite irreducible group that complex reflections generate, and `W ≠ 1`. -/
structure IsComplexReflectionGroup : Prop where
  finite : Finite W
  irreducible : ∀ U : Submodule ℂ (Fin n → ℂ), (∀ w : W, ∀ x ∈ U, mat w *ᵥ x ∈ U) → U = ⊥ ∨ U = ⊤
  nontrivial : ∃ w : W, w ≠ 1
  generated : Subgroup.closure {r : W | IsReflection r} = ⊤

/-- `f` is a system of basic invariants of the degrees `d`. -/
structure IsBasicInvariants (f : Fin n → MvPolynomial (Fin n) ℂ) (d : Fin n → ℕ) : Prop where
  homogeneous : ∀ i, (f i).IsHomogeneous (d i)
  invariant : ∀ i (w : W) x, eval (mat w *ᵥ x) (f i) = eval x (f i)
  generate : ∀ p : MvPolynomial (Fin n) ℂ, (∀ (w : W) x, eval (mat w *ᵥ x) p = eval x p) → ∃ q : MvPolynomial (Fin n) ℂ, p = aeval f q

/-- The polynomial map `F` commutes with `W`. -/
def IsEquivariant (F : Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ (w : W) x, (fun s => eval (mat w *ᵥ x) (F s)) = mat w *ᵥ fun s => eval x (F s)

/-- `θ` is a basis of the module of the equivariant maps over the invariants, and `ds` lists the codegrees: `θ_j` has the degree `ds j + 1`. -/
structure IsBasicFields (f : Fin n → MvPolynomial (Fin n) ℂ) (θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ) (ds : Fin n → ℕ) : Prop where
  homogeneous : ∀ j s, (θ j s).IsHomogeneous (ds j + 1)
  equivariant : ∀ j, IsEquivariant W (θ j)
  generate : ∀ F, IsEquivariant W F → ∃ a : Fin n → MvPolynomial (Fin n) ℂ, ∀ s, F s = ∑ j, aeval f (a j) * θ j s

/-- The condition (D): `W` is a finite irreducible complex reflection group, `d` lists its degrees, `ds` lists its codegrees, and `d_i + ds_i = h` for all `i`. -/
structure SatisfiesD (d ds : Fin n → ℕ) (h : ℕ) : Prop where
  group : IsComplexReflectionGroup W
  degrees : ∃ f, IsBasicInvariants W f d
  codegrees : ∃ f d' θ, IsBasicInvariants W f d' ∧ IsBasicFields W f θ ds
  duality : ∀ i, d i + ds i = h

/-- The space of the homogeneous maps `V → V` of degree `D` that commute with `W`. -/
noncomputable def maps (D : ℕ) : Submodule ℂ (Fin n → MvPolynomial (Fin n) ℂ) where
  carrier := {T | (∀ i, (T i).IsHomogeneous D) ∧ IsEquivariant W T}
  add_mem' := fun {a b} ha hb => ⟨fun i => (ha.1 i).add (hb.1 i), fun w x => by
    have h1 := ha.2 w x; have h2 := hb.2 w x
    simp only [Pi.add_apply, map_add]
    change ((fun s => eval (mat w *ᵥ x) (a s)) + fun s => eval (mat w *ᵥ x) (b s)) = mat w *ᵥ ((fun s => eval x (a s)) + fun s => eval x (b s))
    rw [h1, h2, mulVec_add]⟩
  zero_mem' := ⟨fun i => isHomogeneous_zero _ _ _, fun w x => by
    simp only [Pi.zero_apply, map_zero]; exact (mulVec_zero _).symm⟩
  smul_mem' := fun r a ha => ⟨fun i => by
      rw [Pi.smul_apply, smul_eq_C_mul]; simpa using (isHomogeneous_C (Fin n) r).mul (ha.1 i), fun w x => by
    have h1 := ha.2 w x
    simp only [Pi.smul_apply, smul_eval]
    change (r • fun s => eval (mat w *ᵥ x) (a s)) = mat w *ᵥ (r • fun s => eval x (a s))
    rw [h1, mulVec_smul]⟩

/-- `T` is a system of degree `D`: a homogeneous map of degree `D` that commutes with `W` and has the only zero `0`. -/
def IsSystem (D : ℕ) (T : Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  T ∈ maps W D ∧ ∀ x, (∀ i, eval x (T i) = 0) → x = 0

/-- The set of the reduced systems of degree `D`. -/
def reducedSystems (D : ℕ) : Set (maps W D) := {T | IsSystem W D T.1 ∧ Reduced T.1}

/-- `W` is real: in some basis all its matrices have real entries. -/
def IsRealGroup : Prop := ∃ P : (Matrix (Fin n) (Fin n) ℂ)ˣ, ∀ w : W, ∀ i j, ((P.val * mat w * (P⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).val) i j).im = 0

/-- The field `ℚ_W` that the traces of the elements of `W` generate. -/
noncomputable def traceField : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range fun w : W => (mat w).trace)

variable {W}

/-- `μ` is an eigenvalue of `c`. -/
def HasEigenvalue (c : W) (μ : ℂ) : Prop := ∃ x : Fin n → ℂ, x ≠ 0 ∧ mat c *ᵥ x = μ • x

/-- The reflection length, with the value `⊤` for an element that is not a product of reflections. -/
noncomputable def length (w : W) : ℕ∞ := ⨅ l : {l : List W // (∀ x ∈ l, IsReflection x) ∧ l.prod = w}, (l.1.length : ℕ∞)

/-- The coset `u W_X`, where `X` is the set of the fixed points of `x` and `W_X` fixes `X` pointwise. -/
def coset (u x : W) : Set W := {g | ∃ t : W, (∀ y : Fin n → ℂ, mat x *ᵥ y = y → mat t *ᵥ y = y) ∧ g = u * t}

/-- `Park_c(k)`: the pairs `(u W_X; v_0, .., v_k)` with `X = Fix(v_0)`, `v_0 .. v_k = c` and `ℓ(v_0) + .. + ℓ(v_k) = n`. -/
noncomputable def Park (c : W) (k : ℕ) : Set (Set W × (Fin (k + 1) → W)) :=
  {a | (∃ u, a.1 = coset u (a.2 0)) ∧ (List.ofFn a.2).prod = c ∧ ∑ i, length (a.2 i) = n}

/-- `NC^(k)`: the tuples `(v_0, .., v_k)` with `v_0 .. v_k = c` and `ℓ(v_0) + .. + ℓ(v_k) = n`. -/
noncomputable def NC (c : W) (k : ℕ) : Set (Fin (k + 1) → W) := {v | (List.ofFn v).prod = c ∧ ∑ i, length (v i) = n}

/-- There is a bijection `V^T → Park_c(k)`, `k = m + 1`, that commutes with `W` and carries the multiplication by `ω` to the rotation `g`. -/
def HasBijection (c : W) (m : ℕ) (ω : ℂ) (T : Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ Φ : (Fin n → ℂ) → Set W × (Fin (m + 2) → W), Set.BijOn Φ (Fixed T) (Park c (m + 1)) ∧
    (∀ w : W, ∀ x ∈ Fixed T, mat w *ᵥ x ∈ Fixed T ∧ Φ (mat w *ᵥ x) = leftAct w (Φ x)) ∧ ∀ x ∈ Fixed T, ω • x ∈ Fixed T ∧ Φ (ω • x) = rot c (Φ x)

/-- The field `ℚ(ζ)`, `ζ = exp(2 π i / h)`, as a subfield of `ℂ`. -/
noncomputable def cyclotomic (h : ℕ) : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / h)}

/-- `ζ` as an element of `ℚ(ζ)`. -/
noncomputable def zeta (h : ℕ) : cyclotomic h := ⟨Complex.exp (2 * Real.pi * Complex.I / h), IntermediateField.mem_adjoin_simple_self ℚ _⟩

/-- `ℚ_W` lies in `ℚ(ζ)`, and the automorphism `ζ ↦ ζ^u` of `ℚ(ζ)` fixes each element of `ℚ_W`. -/
def FixesTraceField (W : Subgroup (GL (Fin n) ℂ)) (h : ℕ) (u : ℤ) : Prop :=
  traceField W ≤ cyclotomic h ∧ ∀ σ : cyclotomic h ≃ₐ[ℚ] cyclotomic h, σ (zeta h) = zeta h ^ u → ∀ x : cyclotomic h, (x : ℂ) ∈ traceField W → σ x = x

/-- The polynomial `P` is `Cat^(k)(q) = ∏ (1 - q^(k h + d_i)) / (1 - q^(d_i))`: it satisfies the equation without denominators. -/
def IsCat (d : Fin n → ℕ) (h k : ℕ) (P : Polynomial ℕ) : Prop :=
  P.map (Nat.castRingHom ℤ) * ∏ i, (1 - Polynomial.X ^ d i) = ∏ i, (1 - Polynomial.X ^ (k * h + d i))

end complex

/-! ## The theorems -/

/-- **Theorem 1.1**, for all `k = m + 1`. Its parts: `ℓ(c) = n`, as in the text before the theorem; (1); (2); (3); and the remark in (3) on `ω^j` and `ω^(-j)`. -/
def Theorem_1_1 : Prop :=
  ∀ {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W},
    IsRealReflectionGroup W → IsCoxeterElement W c → ∀ m : ℕ,
    realLength W c = n ∧
    (∃ T, IsRealSystem W ((m + 1) * orderOf c + 1) T ∧ Reduced T) ∧
    (∀ T, IsRealSystem W ((m + 1) * orderOf c + 1) T → Reduced T → HasRealBijection c m T) ∧
    (∀ (w : W) (j : ℤ), Set.ncard {a | a ∈ realPark W c (m + 1) ∧ leftAct w ((rot c ^ j) a) = a} =
      ((m + 1) * orderOf c + 1) ^ (realMat W w).charpoly.rootMultiplicity (omega c m ^ j)) ∧
    ∀ (w : W) (j : ℤ), (realMat W w).charpoly.rootMultiplicity (omega c m ^ j) = (realMat W w).charpoly.rootMultiplicity (omega c m ^ (-j))

/-- **Theorem 1.2**, for all `k = m + 1`: (1), (2), and the two statements of (3). -/
def Theorem_1_2 : Prop :=
  ∀ {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W},
    IsRealReflectionGroup W → IsCoxeterElement W c → ∀ m : ℕ,
    (ZariskiOpen {T : realMaps W ((m + 1) * orderOf c + 1) | IsRealSystem W ((m + 1) * orderOf c + 1) T.1 ∧ Reduced T.1} ∧
      {T : realMaps W ((m + 1) * orderOf c + 1) | IsRealSystem W ((m + 1) * orderOf c + 1) T.1 ∧ Reduced T.1}.Nonempty) ∧
    (∀ T, IsRealSystem W ((m + 1) * orderOf c + 1) T →
      ∃ Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ, Set.MapsTo Φ (realPark W c (m + 1)) (Fixed T) ∧ Set.SurjOn Φ (realPark W c (m + 1)) (Fixed T) ∧
        (∀ w : W, ∀ a ∈ realPark W c (m + 1), Φ (leftAct w a) = realMat W w *ᵥ Φ a) ∧ (∀ a ∈ realPark W c (m + 1), Φ (rot c a) = omega c m • Φ a) ∧
        ∀ v ∈ Fixed T, {a | a ∈ realPark W c (m + 1) ∧ Φ a = v}.ncard = mult T v) ∧
    ((∀ T, IsRealSystem W ((m + 1) * orderOf c + 1) T → HasRealBijection c m T) ↔
      n = 1 ∨ (n = 2 ∧ m + 1 = 1) ∨ (n = 2 ∧ m + 1 = 2 ∧ Odd (orderOf c))) ∧
    ((∀ T, IsRealSystem W ((m + 1) * orderOf c + 1) T → Reduced T) ↔
      n = 1 ∨ (n = 2 ∧ m + 1 = 1) ∨ (n = 2 ∧ m + 1 = 2 ∧ Odd (orderOf c)))

/-- **Theorem 1.2, last sentence:** (1) and (2) for all `W`, `c` and `ω` of Theorem 1.3. -/
def Theorem_1_2_D : Prop :=
  ∀ {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {d ds : Fin n → ℕ} {h : ℕ}, SatisfiesD W d ds h → ∀ m : ℕ,
    (ZariskiOpen (reducedSystems W ((m + 1) * h + 1)) ∧ (reducedSystems W ((m + 1) * h + 1)).Nonempty) ∧
    ∀ {ω : ℂ}, IsPrimitiveRoot ω ((m + 1) * h) → ∀ {c : W}, HasEigenvalue c (ω ^ (-((m + 1 : ℕ) : ℤ))) → ∀ T, IsSystem W ((m + 1) * h + 1) T →
      ∃ Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ, Set.MapsTo Φ (Park c (m + 1)) (Fixed T) ∧ Set.SurjOn Φ (Park c (m + 1)) (Fixed T) ∧
        (∀ w : W, ∀ a ∈ Park c (m + 1), Φ (leftAct w a) = mat w *ᵥ Φ a) ∧ (∀ a ∈ Park c (m + 1), Φ (rot c a) = ω • Φ a) ∧
        ∀ v ∈ Fixed T, {a | a ∈ Park c (m + 1) ∧ Φ a = v}.ncard = mult T v

/-- **Theorem 1.3**, for all `k = m + 1`: the elements `c` exist and are conjugate; `ℓ(c) = n`; (1), (2) and (3) of Theorem 1.1; the number of the
factorizations of `c` into `n` reflections; and the braid group permutes them transitively. -/
def Theorem_1_3 : Prop :=
  ∀ {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {d ds : Fin n → ℕ} {h : ℕ}, SatisfiesD W d ds h → ∀ (m : ℕ) {ω : ℂ}, IsPrimitiveRoot ω ((m + 1) * h) →
    (∃ c : W, HasEigenvalue c (ω ^ (-((m + 1 : ℕ) : ℤ)))) ∧
    (∀ c c' : W, HasEigenvalue c (ω ^ (-((m + 1 : ℕ) : ℤ))) → HasEigenvalue c' (ω ^ (-((m + 1 : ℕ) : ℤ))) → IsConj c c') ∧
    ∀ c : W, HasEigenvalue c (ω ^ (-((m + 1 : ℕ) : ℤ))) →
      length c = n ∧
      (∃ T : maps W ((m + 1) * h + 1), T ∈ reducedSystems W ((m + 1) * h + 1)) ∧
      (∀ T ∈ reducedSystems W ((m + 1) * h + 1), HasBijection c m ω T.1) ∧
      (∀ (w : W) (j : ℤ), Set.ncard {a | a ∈ Park c (m + 1) ∧ leftAct w ((rot c ^ j) a) = a} =
        ((m + 1) * h + 1) ^ (mat w).charpoly.rootMultiplicity (ω ^ (-j))) ∧
      (Set.ncard {t : Fin n → W | (∀ i, IsReflection (t i)) ∧ (List.ofFn t).prod = c} : ℚ) = n.factorial * h ^ n / Nat.card W ∧
      ∀ t t' : Fin n → W, (∀ i, IsReflection (t i)) → (List.ofFn t).prod = c → (∀ i, IsReflection (t' i)) → (List.ofFn t').prod = c →
        BraidEq (List.ofFn t) (List.ofFn t')

/-- **Theorem 1.4:** the four equivalent statements, for all `k = m + 1`; the exponents of a real group; and the degree of `ℚ_W`. -/
def Theorem_1_4 : Prop :=
  ∀ {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {d ds : Fin n → ℕ} {h : ℕ}, SatisfiesD W d ds h →
    (∀ {c : W}, HasEigenvalue c (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ → ∀ (m : ℕ) {u : ℤ}, IsCoprime u (((m + 1) * h : ℕ) : ℤ) →
      List.TFAE [
        ∀ T ∈ reducedSystems W ((m + 1) * h + 1), HasBijection c m (Complex.exp (2 * Real.pi * Complex.I * u / ((m + 1) * h : ℕ))) T.1,
        IsConj c (c ^ u),
        ∃ i, u ≡ (ds i : ℤ) + 1 [ZMOD (h : ℤ)],
        FixesTraceField W h u]) ∧
    (IsRealGroup W → ∀ u : ℤ, (∃ i, u ≡ (ds i : ℤ) + 1 [ZMOD (h : ℤ)]) ↔ ∃ i, u ≡ (d i : ℤ) - 1 [ZMOD (h : ℤ)]) ∧
    (finrank ℚ (traceField W) : ℚ) = h.totient / (Finset.univ.filter fun i => Nat.Coprime (d i - 1) h).card

/-- **Theorem 1.5**, for all `k = m + 1`: `Cat^(k)(q)` is a polynomial `P`; (1); (2); (3). -/
def Theorem_1_5 : Prop :=
  ∀ {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {d ds : Fin n → ℕ} {h : ℕ}, SatisfiesD W d ds h → ∀ {c : W},
    HasEigenvalue c (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ → ∀ m : ℕ,
    ∃ P : Polynomial ℕ, (∀ P' : Polynomial ℕ, IsCat d h (m + 1) P' ↔ P' = P) ∧
      ((NC c (m + 1)).ncard : ℂ) = P.eval₂ (Nat.castRingHom ℂ) 1 ∧
      (∀ j : ℤ, ({v | v ∈ NC c (m + 1) ∧ (rotTuple c ^ j) v = v}.ncard : ℂ) =
        P.eval₂ (Nat.castRingHom ℂ) (Complex.exp (2 * Real.pi * Complex.I / ((m + 1) * h : ℕ)) ^ j)) ∧
      ∀ j : ℤ, ({v | v ∈ NC c (m + 1) ∧ (shiftTuple c ^ j) v = v}.ncard : ℂ) =
        P.eval₂ (Nat.castRingHom ℂ) (Complex.exp (2 * Real.pi * Complex.I / ((m + 1 + 1) * h : ℕ)) ^ j)

/-! ## Theorem 12.9, two local facts and Corollary 12.10

The four group names stand for the degree lists and (D) in Section 12. Their Lean names retain the earlier number 12.9.
The local facts allow the degrees and codegrees to be given in any order.
-/
section four
variable {n : ℕ} (W : Subgroup (GL (Fin n) ℂ))

/-- The degrees of a system of basic invariants of W. -/
def IsDegrees (d : Fin n → ℕ) : Prop := ∃ f, IsBasicInvariants W f d

/-- The codegrees of a system of basic fields of W. -/
def IsCodegrees (ds : Fin n → ℕ) : Prop :=
  ∃ f d θ, IsBasicInvariants W f d ∧ IsBasicFields W f θ ds

/-- Condition (D) in existence form. The degree list in the theorem is specified separately. -/
def IsDuality (h : ℕ) : Prop :=
  ∃ f d θ ds, IsBasicInvariants W f d ∧ IsBasicFields W f θ ds ∧ ∀ i, d i + ds i = h

/-- The intersection of the mirrors containing v is the line spanned by v. -/
def Vertex (v : Fin n → ℂ) : Prop :=
  v ≠ 0 ∧ ∀ y : Fin n → ℂ, (∀ r : W, IsReflection r → mat r *ᵥ v = v → mat r *ᵥ y = y) →
    ∃ c : ℂ, y = c • v

/-- A degree k in the list d with k − 1 prime to h. -/
def UnitaryDegree (d : Fin n → ℕ) (h k : ℕ) : Prop :=
  (∃ i, d i = k) ∧ Nat.Coprime (k - 1) h

/-- B acts by s at v and its differential acts by t on u. -/
def Scalars (v u : Fin n → ℂ) (B : Fin n → MvPolynomial (Fin n) ℂ) (s t : ℂ) : Prop :=
  (∀ i, eval v (B i) = s * v i) ∧ (∀ i, (∑ j, eval v (pderiv j (B i)) * u j) = t * u i)

/-- An equivariant field of the complementary degree with different scalars. -/
def Column (h : ℕ) (v u : Fin n → ℂ) (k : ℕ) : Prop :=
  ∃ B ∈ maps W (h + 1 - k), ∃ s t, Scalars v u B s t ∧ s ≠ t

end four

/-- **Theorem 12.9, proof, Step 1.** A nonvanishing invariant at each vertex. -/
def Theorem_12_9_invariantValues : Prop :=
  ∀ {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {h : ℕ} {d ds : Fin n → ℕ},
    IsComplexReflectionGroup W → 0 < h → IsDegrees W d → IsCodegrees W ds →
    (∃ σ : Equiv.Perm (Fin n), ∀ i, d i + ds (σ i) = h) →
    ∀ v, Vertex W v → ∀ k, UnitaryDegree d h k → k < h →
      ∃ q : MvPolynomial (Fin n) ℂ, q.IsHomogeneous k ∧
        (∀ (w : W) x, eval (mat w *ᵥ x) q = eval x q) ∧ eval v q ≠ 0

/-- **Theorem 12.9, proof, Steps 1 and 2.** A field with different scalars for each normal direction. -/
def Theorem_12_9_normalSeparation : Prop :=
  ∀ {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {h : ℕ} {d ds : Fin n → ℕ},
    IsComplexReflectionGroup W → 0 < h → IsDegrees W d → IsCodegrees W ds →
    (∃ σ : Equiv.Perm (Fin n), ∀ i, d i + ds (σ i) = h) →
    ∀ v, Vertex W v → ∀ r : W, IsReflection r → mat r *ᵥ v = v →
      ∀ x, mat r *ᵥ x ≠ x → ∀ k, UnitaryDegree d h k → k < h →
        Column W h v (x - mat r *ᵥ x) k

/-- **Theorem 12.9.** Two unitary degrees give a system of degree h + 1 that is not reduced. -/
def Theorem_12_9 : Prop :=
  ∀ {n h a m : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {d : Fin n → ℕ},
    IsComplexReflectionGroup W → IsDegrees W d → IsDuality W h →
    UnitaryDegree d h a → 2 ≤ m → UnitaryDegree d h (m * a) → m * a < h →
    ∃ F, IsSystem W (h + 1) F ∧ ¬ Reduced F

/-- **Corollary 12.10, G29.** A system of degree 21 that is not reduced. -/
def Theorem_12_9_G29 : Prop :=
  ∀ {W : Subgroup (GL (Fin 4) ℂ)}, IsComplexReflectionGroup W →
    IsDegrees W ![4, 8, 12, 20] → IsDuality W 20 →
    ∃ F, IsSystem W 21 F ∧ ¬ Reduced F

/-- **Corollary 12.10, G32.** A system of degree 31 that is not reduced. -/
def Theorem_12_9_G32 : Prop :=
  ∀ {W : Subgroup (GL (Fin 4) ℂ)}, IsComplexReflectionGroup W →
    IsDegrees W ![12, 18, 24, 30] → IsDuality W 30 →
    ∃ F, IsSystem W 31 F ∧ ¬ Reduced F

/-- **Corollary 12.10, G33.** A system of degree 19 that is not reduced. -/
def Theorem_12_9_G33 : Prop :=
  ∀ {W : Subgroup (GL (Fin 5) ℂ)}, IsComplexReflectionGroup W →
    IsDegrees W ![4, 6, 10, 12, 18] → IsDuality W 18 →
    ∃ F, IsSystem W 19 F ∧ ¬ Reduced F

/-- **Corollary 12.10, G34.** A system of degree 43 that is not reduced. -/
def Theorem_12_9_G34 : Prop :=
  ∀ {W : Subgroup (GL (Fin 6) ℂ)}, IsComplexReflectionGroup W →
    IsDegrees W ![6, 12, 18, 24, 30, 42] → IsDuality W 42 →
    ∃ F, IsSystem W 43 F ∧ ¬ Reduced F

end StrongParking.Challenge
