/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
This file states Theorems 1.1 to 1.7, Theorem 12.9, two facts from its proof and Corollary 12.10 of "The Strong Parking Conjecture for reflection groups". For Theorems 1.6 and 1.7 it also states that the objects that the text before them introduces exist. The theorems in `Statements.lean` that belong to 1.6 and 1.7 are `StrongParking.proposition_triv` and `StrongParking.collision_printed` (Corollary 8.9).

The file defines the objects of the theorems from the library Mathlib only: the parking functions as pairs of a coset and a tuple, the rotation, the action of W, the fixed points of a polynomial map, reduced maps, the multiplicity, real and complex reflection groups, Coxeter elements, degrees and codegrees, systems, and the bijections; for Theorem 1.6 the quotient map, the roots of a point, the universal covering, the normalized lift of a line and its monodromy; for Theorem 1.7 the action of W x C_(kh), the restriction of a map to a fixed space and the constructed maps. In the introduction the number k of the paper is m + 1 with a natural number m.

The proofs in the file only show that the definitions make sense: the rotation of tuples, the rotation of pairs and the action of W are given with their inverse maps, so that their integral powers are defined, and some sets of maps and of vectors are closed under addition and multiplication by scalars.

rightMul_one. For a set C in a group and an element x let C x be the set of the elements t x with t in C. For x = 1 an element g of C 1 is t 1 = t with t in C, so g is in C. Conversely g = g 1 for g in C. With the rule (C x) y = C (x y) (`rightMul_rightMul`, which is the associative law) this is used for the rotation of pairs: the map multiplies the coset by b^(-1) = v_0 ... v_(k-1) c^(-1) on the right, the inverse map multiplies by its inverse, and C b^(-1) b = C 1 = C.

=== STATEMENTS
* rightMul_one : For every group G and every subset C of G: the set C 1 = {g : g = t 1 for some t in C} is C.
  Reader verdict: FAITHFUL

The propositions of the introduction, and how they differ from the print. `Solution.lean` proves each of them; the hand proofs, and the statements in words, are in its first comment. In all of them k = m + 1.
* Theorem_1_1 : the printed Theorem 1.1. It says more in one clause: the reflection length of c is n, which the print has in Theorem 1.3. The number h is the order of c. The multiplicity of an eigenvalue is its multiplicity as a root of the characteristic polynomial; for a matrix of finite order this is the dimension of the eigenspace. The last clause is the printed sentence in brackets on w^j and w^(-j).
* Theorem_1_2 : the printed Theorem 1.2 without its last sentence. Zariski open means: the set of the points at which some function of a family of polynomial functions on the vector space of the equivariant homogeneous maps is not 0. The multiplicity `mult T v` is the dimension over C of the local ring at v of the equations T(x) = x.
* Theorem_1_2_D : the last sentence of the printed Theorem 1.2, that is, (1) and (2) for the groups, the elements c and the numbers w of Theorem 1.3.
* Theorem_1_3 : the printed Theorem 1.3, with (1), (2) and (3) of Theorem 1.1 written out. `SatisfiesD` has the degrees and the codegrees as lists in an order with d_i + ds_i = h; the print orders the lists and puts h = d_n, and the condition here is not stronger. The number of the factorizations is an equation in Q. `BraidEq` is the equivalence relation that `BraidMove` generates. `BraidMove` is the inverse of the printed move, so the classes are the orbits of the braid group.
* Theorem_1_4 : the printed Theorem 1.4. The four statements are a list in `List.TFAE`. The sentence on real groups in (3) is the second clause, for each integer u; `IsRealGroup` means that a change of basis makes all matrices real. The degree of the field is the third clause, an equation in Q.
* Theorem_1_5 : the printed Theorem 1.5. That Cat^(k)(q) is a polynomial with coefficients in the natural numbers is the clause that P exists, and `IsCat` is its equation without denominators. `rotTuple` is the rotation g of the tuples, and `shiftTuple` is the second rotation. Theorem_1_6, Theorem_1_6_objects, Theorem_1_7 and Theorem_1_7_objects are at the end of this file. In words: Theorem_1_6 is the printed Theorem 1.6. The group Pi_Z is the group of the deck transformations of a universal covering p of C minus Z with a fixed component far out, as in Section 6.2 of the paper, in place of the fundamental group that Section 1.5 names; `StrongParking.DeckGroup.deck_fundamental` proves that the two groups are the same, with the same elements. For each s with all roots in Z there is exactly one normalized lift, and P s is its monodromy and the only one; P is the bijection. Theorem_1_6_objects: for each finite non-empty Z there are a universal covering, a component far out and the elements delta_infinity and delta_z; and for each group with (D), with the degrees in increasing order, h = d_n and there are basic invariants f, an element c and a vector v as in the theorem. Theorem_1_7 is the printed Theorem 1.7. A constructed map is a map with the data of the construction in the proof of Theorem 8.8. For each subgroup H of the stabilizer of v, in any linear coordinates of V^H, the number of the elements over v that H fixes is the multiplicity of v as a fixed point of the restriction of T to V^H; and for two constructed maps there is a bijection of the sets over v that commutes with the stabilizer. Theorem_1_7_objects: W x C_(kh) acts on Park_c(k); there is a reduced system; and each system T and each reduced system T_1 give a constructed map, which is a surjective map from Park_c(k) to V^T.
The first six propositions and the definitions they use were read and compared with the print: Theorem_1_1 and Theorem_1_5 STRONGER (the length of c, and the natural coefficients), the other four SAME. Two further readers compared Theorem_1_1 to Theorem_1_7 with the print; `READERS.md` has their verdicts. One more reader compared the two propositions on the objects with a description in words: MATCH (`READERS.md`, Section 6). The verdicts for the theorems are in `Solution.lean` and `Statements.lean`. The seven further propositions state the unitary pair theorem, the existence conclusions from Steps 1 and 2 of its proof, and the four cases of the corollary with the degree lists and (D) as hypotheses.
-/

/-!
# Theorems 1.1 to 1.7 and 12.9 and Corollary 12.10, stated from Mathlib definitions only

This file imports only Mathlib and defines every further notion here. Each of the seventeen statements
is a definition of type `Prop`. `Solution.lean` proves each of them.

Conventions. In the introduction `k = m + 1`. In Theorem 12.9 `m` is the multiplier of `a`. The space `V` is `ℂ^n`, as `Fin n → ℂ`. A polynomial map `T : V → V`
is the family of its `n` coordinates. A real reflection group is a subgroup of the linear isometries of `ℝ^n`, and it acts on `ℂ^n` by the
same matrices. A complex reflection group is a subgroup of `GL_n(ℂ)`. The Coxeter number `h` of a real group is the order of the Coxeter
element `c`. For Theorem 1.6 see also the notes at its section.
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
    have k1 : ∀ a b : G, a⁻¹ * (a * b * a⁻¹) * a = b := fun a b => by rw [mul_assoc a b, inv_mul_cancel_left, inv_mul_cancel_right]
    have h1 : (1 : Fin (m + 2)) = Fin.succ 0 := rfl
    refine funext fun i => Fin.cases ?_ (fun i => Fin.lastCases ?_ (fun i => ?_) i) i
    · simp only [Fin.cons_zero, h1, Fin.cons_succ]
      exact k1 _ _
    · simp only [h1, Fin.cons_succ, Fin.cons_zero, Fin.snoc_last]
      rw [Fin.succ_last]; exact k1 _ _
    · simp only [Fin.cons_succ, Fin.snoc_castSucc]
      rw [Fin.succ_castSucc]
  right_inv v := by
    have k2 : ∀ a b : G, a * (a⁻¹ * b * a) * a⁻¹ = b := fun a b => by rw [mul_assoc a⁻¹ b, mul_inv_cancel_left, mul_inv_cancel_right]
    have hl : ∀ n : ℕ, Fin.last (n + 1) = (Fin.last n).succ := fun n => (Fin.succ_last n).symm
    have hc : ∀ {n : ℕ} (i : Fin n), i.succ.castSucc = i.castSucc.succ := fun i => (Fin.succ_castSucc i).symm
    refine funext fun i => Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
    · simp only [Fin.cons_zero, hl, Fin.cons_succ, Fin.snoc_last]
      rw [k2 c (v 1), k2 (v 1) (v 0)]
    · simp only [Fin.cons_succ, Fin.cons_zero, hl, Fin.snoc_last]
      change _ = v 1
      exact k2 c (v 1)
    · simp only [Fin.cons_succ, hc, Fin.snoc_castSucc]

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
    refine Prod.ext (Set.ext fun g => ⟨?_, fun h => ⟨w * g, ⟨g, h, rfl⟩, (inv_mul_cancel_left w g).symm⟩⟩) rfl
    rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; simpa using ht
  right_inv a := by
    refine Prod.ext (Set.ext fun g => ⟨?_, fun h => ⟨w⁻¹ * g, ⟨g, h, rfl⟩, (mul_inv_cancel_left w g).symm⟩⟩) rfl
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

/-! ## Conventions for Theorem 1.6

A point of the universal covering of `ℂ \ {0}` is a complex number `w`; it lies over `t = exp w`, so `w = log R + i φ` is the pair `(R, φ)` of the paper, and
`t^(1/h)` is `exp (w / h)`. The group `Π_Z` is the group `deck p` of the deck transformations of a universal covering `p : Y → ℂ \ Z`, as in Section 6.2 of the
paper; `(δ δ') y = δ (δ' y)`. -/

open Topology Filter

/-! ## Theorem 1.6: the orbit space, the lifts of a line and their monodromy -/
section line
variable {n : ℕ}

/-- The quotient map `π = (f_1, .., f_n) : V → ℂ^n`. -/
noncomputable def quotientMap (f : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) : Fin n → ℂ := fun i => eval x (f i)

/-- The last vector `e_n` of the standard basis; `last` is the last index. -/
noncomputable def lastVector (last : Fin n) : Fin n → ℂ := Pi.single last 1

/-- The set `𝒟`: the image under `π` of the mirrors, that is, of the points that some reflection of `W` fixes. -/
noncomputable def discriminant (W : Subgroup (GL (Fin n) ℂ)) (f : Fin n → MvPolynomial (Fin n) ℂ) : Set (Fin n → ℂ) :=
  quotientMap f '' {x | ∃ r : W, IsReflection r ∧ mat r *ᵥ x = x}

/-- `t` is a root of the point `s`: the point `s + t e_n` is in `𝒟`. -/
def IsRootOf (W : Subgroup (GL (Fin n) ℂ)) (f : Fin n → MvPolynomial (Fin n) ℂ) (last : Fin n) (s : Fin n → ℂ) (t : ℂ) : Prop :=
  s + t • lastVector last ∈ discriminant W f

/-- The points `s` of `ℂ^n` with all roots in `Z`. -/
def pointsWithRootsIn (W : Subgroup (GL (Fin n) ℂ)) (f : Fin n → MvPolynomial (Fin n) ℂ) (last : Fin n) (Z : Finset ℂ) : Set (Fin n → ℂ) :=
  {s | ∀ t, IsRootOf W f last s t → t ∈ Z}

variable {Z : Finset ℂ} {Y : Type} [TopologicalSpace Y]

/-- `p : Y → ℂ \ Z` is a universal covering. -/
structure IsUniversalCovering (p : Y → {t : ℂ // t ∉ Z}) : Prop where
  simplyConnected : SimplyConnectedSpace Y
  covering : IsCoveringMap p

/-- The logarithms `w` of the points far out: `|exp w| > |z|` for all `z` in `Z`. -/
def farOut (Z : Finset ℂ) : Set ℂ := {w | ∀ z ∈ Z, ‖z‖ < Real.exp w.re}

/-- `j` identifies the pairs `(R, φ)` far out with one component of the part of `Y` far out: it is continuous, and `j w` lies over `exp w`. -/
def IsEnd (p : Y → {t : ℂ // t ∉ Z}) (j : ℂ → Y) : Prop :=
  ContinuousOn j (farOut Z) ∧ ∀ w ∈ farOut Z, (p (j w) : ℂ) = Complex.exp w

/-- `δ` is the element `δ_∞`, one positive turn far out on the fixed component: `δ_∞ (R, φ) = (R, φ + 2 π)`. -/
def IsLargeCircle (p : Y → {t : ℂ // t ∉ Z}) (j : ℂ → Y) (δ : deck p) : Prop :=
  ∀ w ∈ farOut Z, (δ : Y ≃ₜ Y) (j w) = j (w + 2 * Real.pi * Complex.I)

/-- `δ` is one of the elements `δ_z`: some lift of a small positive circle around `z` goes from a point `y` to `δ y`. Small means that
no other point of `Z` is in the closed disc. -/
def IsSmallCircle (p : Y → {t : ℂ // t ∉ Z}) (z : ℂ) (δ : deck p) : Prop :=
  ∃ r : ℝ, 0 < r ∧ (∀ z' ∈ Z, z' ≠ z → r < ‖z' - z‖) ∧
    ∃ l : ℝ → Y, Continuous l ∧ (∀ φ : ℝ, (p (l φ) : ℂ) = z + r * Complex.exp (φ * Complex.I)) ∧ l (2 * Real.pi) = (δ : Y ≃ₜ Y) (l 0)

/-- `x` is the lift `x_s : Y → V` of the line `s + ℂ e_n` that behaves like `t^(1/h) v` far out: `π (x y) = s + t(y) e_n`, and
`x (R, φ) = t^(1/h) (v + o(1))` for `R → ∞`, uniformly in `φ`. -/
structure IsNormalizedLift (f : Fin n → MvPolynomial (Fin n) ℂ) (last : Fin n) (h : ℕ) (v : Fin n → ℂ) (p : Y → {t : ℂ // t ∉ Z}) (j : ℂ → Y)
    (s : Fin n → ℂ) (x : Y → Fin n → ℂ) : Prop where
  continuous : Continuous x
  lies_over : ∀ y, quotientMap f (x y) = s + (p y : ℂ) • lastVector last
  far_out : Tendsto (fun w : ℂ => Complex.exp (-(w / h)) • x (j w)) (comap Complex.re atTop) (𝓝 v)

/-- `ρ : Π_Z → W` is the monodromy of `x`: `x (δ y) = ρ(δ) x(y)`. -/
def HasMonodromy {W : Subgroup (GL (Fin n) ℂ)} (p : Y → {t : ℂ // t ∉ Z}) (x : Y → Fin n → ℂ) (ρ : deck p →* W) : Prop :=
  ∀ (δ : deck p) (y : Y), x ((δ : Y ≃ₜ Y) y) = mat (ρ δ) *ᵥ x y

end line

/-- **Theorem 1.6.** `W` satisfies (D), `f` is a system of basic invariants of the degrees `d_1 ≤ .. ≤ d_n = h`, `c v = exp (-2 π i / h) v` and
`π(v) = e_n`, and `Z` is a finite set that is not empty. The first clause says that `P s` is `ρ_s`: there is exactly one lift with the behaviour far
out, and `P s` is its monodromy and the only one. The second clause is the bijection. -/
def Theorem_1_6 : Prop :=
  ∀ {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {f : Fin n → MvPolynomial (Fin n) ℂ} {d ds : Fin n → ℕ} {h : ℕ} {last : Fin n} {c : W} {v : Fin n → ℂ},
    SatisfiesD W d ds h → IsBasicInvariants W f d → Monotone d → (∀ i, i ≤ last) → h = d last →
    mat c *ᵥ v = Complex.exp (-(2 * Real.pi * Complex.I / h)) • v → quotientMap f v = lastVector last →
    ∀ {Z : Finset ℂ}, Z.Nonempty →
    ∀ {Y : Type} [TopologicalSpace Y] {p : Y → {t : ℂ // t ∉ Z}} {j : ℂ → Y} {δinf : deck p} {δ : ℂ → deck p},
      IsUniversalCovering p → IsEnd p j → IsLargeCircle p j δinf → (∀ z ∈ Z, IsSmallCircle p z (δ z)) →
      ∃ P : (Fin n → ℂ) → (deck p →* W),
        (∀ s ∈ pointsWithRootsIn W f last Z, ∃! x : Y → Fin n → ℂ, IsNormalizedLift f last h v p j s x) ∧
        (∀ s ∈ pointsWithRootsIn W f last Z, ∀ x, IsNormalizedLift f last h v p j s x → ∀ ρ : deck p →* W, HasMonodromy p x ρ ↔ ρ = P s) ∧
        Set.BijOn P (pointsWithRootsIn W f last Z) {ρ | ρ δinf = c⁻¹ ∧ ∑ z ∈ Z, (1 - mat (ρ (δ z))).rank = n}

/-- **The objects of Theorem 1.6 exist**, as the text before the theorem says: a universal covering of `ℂ \ Z`, a component far out, and the
elements `δ_∞` and `δ_z`; and, for a group with (D), basic invariants `f`, an element `c` and a vector `v`. -/
def Theorem_1_6_objects : Prop :=
  (∀ Z : Finset ℂ, Z.Nonempty →
    ∃ (Y : Type) (_ : TopologicalSpace Y) (p : Y → {t : ℂ // t ∉ Z}) (j : ℂ → Y) (δinf : deck p) (δ : ℂ → deck p),
      IsUniversalCovering p ∧ IsEnd p j ∧ IsLargeCircle p j δinf ∧ ∀ z ∈ Z, IsSmallCircle p z (δ z)) ∧
  ∀ {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {d ds : Fin n → ℕ} {h : ℕ} {last : Fin n},
    SatisfiesD W d ds h → Monotone d → (∀ i, i ≤ last) →
    h = d last ∧ ∃ (f : Fin n → MvPolynomial (Fin n) ℂ) (c : W) (v : Fin n → ℂ), IsBasicInvariants W f d ∧
      mat c *ᵥ v = Complex.exp (-(2 * Real.pi * Complex.I / h)) • v ∧ quotientMap f v = lastVector last

/-! ## Theorem 1.7: the parking functions over a multiple fixed point -/
section fibre
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

/-- The group `W × C_N`; the cyclic group `C_N` is `ℤ / N`, written multiplicatively, and its generator is the class of `1`. -/
abbrev WC (W : Subgroup (GL (Fin n) ℂ)) (N : ℕ) : Type := W × Multiplicative (ZMod N)

/-- The matrix by which an element of `W × C_N` acts on `V`: the generator of `C_N` acts as `ω`. -/
noncomputable def actV (ω : ℂ) {N : ℕ} (x : WC W N) : Matrix (Fin n) (Fin n) ℂ := ω ^ (Multiplicative.toAdd x.2).val • mat x.1

/-- The action of an element of `W × C_N` on the pairs of a coset and a tuple: the generator of `C_N` acts as the rotation `g`. -/
def actPark (c : W) {m N : ℕ} (x : WC W N) (a : Set W × (Fin (m + 2) → W)) : Set W × (Fin (m + 2) → W) :=
  leftAct x.1 ((rot c ^ (Multiplicative.toAdd x.2).val) a)

/-- The space `V^H` of the vectors that the subgroup `H` of `W × C_N` fixes. A point `v` is in `V^H` if and only if `H` is contained in the stabilizer `G_v`. -/
noncomputable def fixedSpace (ω : ℂ) {N : ℕ} (H : Subgroup (WC W N)) : Submodule ℂ (Fin n → ℂ) where
  carrier := {y | ∀ x ∈ H, actV ω x *ᵥ y = y}
  add_mem' := fun ha hb x hx => by rw [mulVec_add, ha x hx, hb x hx]
  zero_mem' := fun _ _ => mulVec_zero _
  smul_mem' := fun r y hy x hx => by rw [mulVec_smul, hy x hx]

/-- `S` is the restriction of `T` to the subspace `E`, written in the linear coordinates `e` of `E`: `e (S(y)) = T(e(y))`. -/
def IsRestriction (T : Fin n → MvPolynomial (Fin n) ℂ) (E : Submodule ℂ (Fin n → ℂ)) {r : ℕ} (e : (Fin r → ℂ) ≃ₗ[ℂ] E)
    (S : Fin r → MvPolynomial (Fin r) ℂ) : Prop :=
  ∀ y : Fin r → ℂ, ((e fun i => eval y (S i) : E) : Fin n → ℂ) = fun i => eval (e y : Fin n → ℂ) (T i)

/-- The family `T_t = (1 - t) T + t T_1`. -/
noncomputable def family (T T₁ : Fin n → MvPolynomial (Fin n) ℂ) (t : ℝ) : Fin n → MvPolynomial (Fin n) ℂ := (1 - (t : ℂ)) • T + (t : ℂ) • T₁

/-- `Φ : Park_c(k) → V^T` is constructed from the reduced system `T_1` as in the proof of Theorem 8.8: `T_t` is a reduced system for `0 < t ≤ a`; `b y` is
the path along which the fixed point `y` of `T_a` moves; `F : V^(T_a) → Park_c(k)` is an isomorphism; and `Φ(F(y))` is the limit of `b y t` for `t → 0`. -/
def IsConstructedFrom (c : W) (m h : ℕ) (ω : ℂ) (T T₁ : Fin n → MvPolynomial (Fin n) ℂ) (Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ) : Prop :=
  (IsSystem W ((m + 1) * h + 1) T₁ ∧ Reduced T₁) ∧
  ∃ (a : ℝ) (b : (Fin n → ℂ) → ℝ → Fin n → ℂ) (F : (Fin n → ℂ) → Set W × (Fin (m + 2) → W)),
    0 < a ∧ (∀ t ∈ Set.Ioc 0 a, IsSystem W ((m + 1) * h + 1) (family T T₁ t) ∧ Reduced (family T T₁ t)) ∧
    (∀ y ∈ Fixed (family T T₁ a), b y a = y ∧ ContinuousOn (b y) (Set.Ioc 0 a) ∧ ∀ t ∈ Set.Ioc 0 a, b y t ∈ Fixed (family T T₁ t)) ∧
    Set.BijOn F (Fixed (family T T₁ a)) (Park c (m + 1)) ∧
    (∀ w : W, ∀ y ∈ Fixed (family T T₁ a), F (mat w *ᵥ y) = leftAct w (F y)) ∧ (∀ y ∈ Fixed (family T T₁ a), F (ω • y) = rot c (F y)) ∧
    ∀ y ∈ Fixed (family T T₁ a), Tendsto (b y) (𝓝[>] 0) (𝓝 (Φ (F y)))

/-- `Φ` is a map constructed in the proof of Theorem 8.8, from some reduced system `T_1`. -/
def IsConstructed (c : W) (m h : ℕ) (ω : ℂ) (T : Fin n → MvPolynomial (Fin n) ℂ) (Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ) : Prop :=
  ∃ T₁, IsConstructedFrom c m h ω T T₁ Φ

/-- The set `Φ⁻¹(v)` of the parking functions over `v`. -/
def fibre (c : W) {m : ℕ} (Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ) (v : Fin n → ℂ) : Set (Set W × (Fin (m + 2) → W)) :=
  {a | a ∈ Park c (m + 1) ∧ Φ a = v}

end fibre

/-- **Theorem 1.7**, for all `k = m + 1`. `W`, `k`, `ω`, `c` are as in Theorem 1.3, `T` is a system of degree `k h + 1`, `Φ` is a constructed map and `v` is a
fixed point of `T`. First clause: for every subgroup `H` of `G_v`, that is, with `v` in `V^H`, and for all linear coordinates `e` of `V^H`, the map `T`
restricts to `V^H`, and `H` fixes exactly `mult_{V^H}(v)` elements of `Φ⁻¹(v)`. Second clause: for another constructed map `Φ'` (another `T_1`, another `a`
or another isomorphism) there is a bijection `Φ⁻¹(v) → Φ'⁻¹(v)` that commutes with `G_v`. -/
def Theorem_1_7 : Prop :=
  ∀ {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {d ds : Fin n → ℕ} {h : ℕ}, SatisfiesD W d ds h → ∀ (m : ℕ) {ω : ℂ}, IsPrimitiveRoot ω ((m + 1) * h) →
    ∀ {c : W}, HasEigenvalue c (ω ^ (-((m + 1 : ℕ) : ℤ))) → ∀ T, IsSystem W ((m + 1) * h + 1) T →
    ∀ Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ, IsConstructed c m h ω T Φ → ∀ v ∈ Fixed T,
      (∀ (H : Subgroup (WC W ((m + 1) * h))) (hv : v ∈ fixedSpace ω H) (r : ℕ) (e : (Fin r → ℂ) ≃ₗ[ℂ] fixedSpace ω H),
        (∃ S, IsRestriction T (fixedSpace ω H) e S) ∧
        ∀ S, IsRestriction T (fixedSpace ω H) e S → {a | a ∈ fibre c Φ v ∧ ∀ x ∈ H, actPark c x a = a}.ncard = mult S (e.symm ⟨v, hv⟩)) ∧
      ∀ Φ' : Set W × (Fin (m + 2) → W) → Fin n → ℂ, IsConstructed c m h ω T Φ' →
        ∃ β : Set W × (Fin (m + 2) → W) → Set W × (Fin (m + 2) → W), Set.BijOn β (fibre c Φ v) (fibre c Φ' v) ∧
          ∀ x : WC W ((m + 1) * h), actV ω x *ᵥ v = v → ∀ a ∈ fibre c Φ v, actPark c x a ∈ fibre c Φ v ∧ β (actPark c x a) = actPark c x (β a)

/-- **The objects of Theorem 1.7 exist**, as the text before the theorem says: `W × C_(kh)` acts on `Park_c(k)` (the rotation `g` maps `Park_c(k)` to itself,
commutes with `W`, and `g^(kh) = 1` there); there is a reduced system; and every system `T` and every reduced system `T_1` give a constructed map, which is a
surjective map `Park_c(k) → V^T`. -/
def Theorem_1_7_objects : Prop :=
  ∀ {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {d ds : Fin n → ℕ} {h : ℕ}, SatisfiesD W d ds h → ∀ (m : ℕ) {ω : ℂ}, IsPrimitiveRoot ω ((m + 1) * h) →
    ∀ {c : W}, HasEigenvalue c (ω ^ (-((m + 1 : ℕ) : ℤ))) →
      (∀ a ∈ Park c (m + 1), rot c a ∈ Park c (m + 1) ∧ (rot c ^ ((m + 1) * h)) a = a ∧
        ∀ w : W, leftAct w a ∈ Park c (m + 1) ∧ rot c (leftAct w a) = leftAct w (rot c a)) ∧
      (∃ T₁, IsSystem W ((m + 1) * h + 1) T₁ ∧ Reduced T₁) ∧
      ∀ T, IsSystem W ((m + 1) * h + 1) T →
        (∀ T₁, IsSystem W ((m + 1) * h + 1) T₁ → Reduced T₁ → ∃ Φ, IsConstructedFrom c m h ω T T₁ Φ) ∧
        ∀ Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ, IsConstructed c m h ω T Φ →
          Set.MapsTo Φ (Park c (m + 1)) (Fixed T) ∧ Set.SurjOn Φ (Park c (m + 1)) (Fixed T)

end StrongParking.Challenge


/-!
# Statements for the Palomar registry

The definitions above are those of `StrongParking/Challenge.lean` of this repository, from Mathlib only. Each theorem below
states one of them; its proof is deliberately left as `sorry` here and is given in `Solution.lean`.
-/

namespace Palomar

open StrongParking.Challenge

/-- The statement `StrongParking.Challenge.Theorem_1_1` above (see its description there). -/
theorem theorem_1_1 : Theorem_1_1 := sorry

/-- The statement `StrongParking.Challenge.Theorem_1_2` above (see its description there). -/
theorem theorem_1_2 : Theorem_1_2 := sorry

/-- The statement `StrongParking.Challenge.Theorem_1_2_D` above (see its description there). -/
theorem theorem_1_2_D : Theorem_1_2_D := sorry

/-- The statement `StrongParking.Challenge.Theorem_1_3` above (see its description there). -/
theorem theorem_1_3 : Theorem_1_3 := sorry

/-- The statement `StrongParking.Challenge.Theorem_1_4` above (see its description there). -/
theorem theorem_1_4 : Theorem_1_4 := sorry

/-- The statement `StrongParking.Challenge.Theorem_1_5` above (see its description there). -/
theorem theorem_1_5 : Theorem_1_5 := sorry

/-- The statement `StrongParking.Challenge.Theorem_12_9_invariantValues` above (see its description there). -/
theorem theorem_12_9_invariantValues : Theorem_12_9_invariantValues := sorry

/-- The statement `StrongParking.Challenge.Theorem_12_9_normalSeparation` above (see its description there). -/
theorem theorem_12_9_normalSeparation : Theorem_12_9_normalSeparation := sorry

/-- The statement `StrongParking.Challenge.Theorem_12_9` above (see its description there). -/
theorem theorem_12_9 : Theorem_12_9 := sorry

/-- The statement `StrongParking.Challenge.Theorem_12_9_G29` above (see its description there). -/
theorem theorem_12_9_G29 : Theorem_12_9_G29 := sorry

/-- The statement `StrongParking.Challenge.Theorem_12_9_G32` above (see its description there). -/
theorem theorem_12_9_G32 : Theorem_12_9_G32 := sorry

/-- The statement `StrongParking.Challenge.Theorem_12_9_G33` above (see its description there). -/
theorem theorem_12_9_G33 : Theorem_12_9_G33 := sorry

/-- The statement `StrongParking.Challenge.Theorem_12_9_G34` above (see its description there). -/
theorem theorem_12_9_G34 : Theorem_12_9_G34 := sorry

/-- The statement `StrongParking.Challenge.Theorem_1_6` above (see its description there). -/
theorem theorem_1_6 : Theorem_1_6 := sorry

/-- The statement `StrongParking.Challenge.Theorem_1_6_objects` above (see its description there). -/
theorem theorem_1_6_objects : Theorem_1_6_objects := sorry

/-- The statement `StrongParking.Challenge.Theorem_1_7` above (see its description there). -/
theorem theorem_1_7 : Theorem_1_7 := sorry

/-- The statement `StrongParking.Challenge.Theorem_1_7_objects` above (see its description there). -/
theorem theorem_1_7_objects : Theorem_1_7_objects := sorry

end Palomar
