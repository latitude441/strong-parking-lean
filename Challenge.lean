/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# The main theorems of "Parking functions and fixed points for real reflection groups"

This file imports only Mathlib. It defines every further notion here and states Theorems 1.1, 1.2 and 1.3 of the paper, the existence of the objects of Theorem 1.3, and the
example with 77 fixed points (introduction and Example 2.2). Each proof is deliberately left as `sorry`; `Solution.lean` has the proofs.

The question. Let `W` be a finite irreducible real reflection group of rank `n` with the Coxeter number `h`, and let `k ≥ 1`. Armstrong, Reiner and Rhoades (for `k = 1`) and Rhoades (for every `k`)
conjectured that the `k`-noncrossing parking functions of `W` (`parkingFunctions`) correspond one to one to the fixed points of each homogeneous polynomial map `T : V → V` of degree `k h + 1` that commutes with
`W` and vanishes only at `0` (`IsRealSystem`), so that the action of `W` and a rotation of order `k h` agree (`HasParkingBijection`). Theorem 1.1 proves this if all fixed points of `T` are simple. Theorem 1.2 says
what remains true for every `T`, and that the conjecture for every `T` is false in rank three and more. Theorem 1.3 is the reconstruction of a line in the orbit space from its monodromy, on which the proof rests.

Conventions. `k = m + 1` with a natural number `m`. The space `V` is `ℂ^n`, as `Fin n → ℂ`. A polynomial map `T : V → V` is the family of its `n` coordinates. A real reflection group
`W` is a subgroup of the linear isometries of `ℝ^n`, and it acts on `V` by the same matrices. The Coxeter number `h` is the order of the Coxeter element `c`. The multiplicity of an
eigenvalue is its multiplicity as a root of the characteristic polynomial; for a matrix of finite order this is the dimension of the eigenspace.

Conventions for Theorem 1.3. A point of the universal covering of `ℂ \ {0}` is a complex number `w`; it lies over `t = exp w`, and `t^(1/h)` is `exp (w / h)`. The group `Π_Z` of the paper is
the group `deck p` of the deck transformations of a universal covering `p : Y → ℂ \ Z`, with `(δ δ') y = δ (δ' y)`.

The proofs inside definitions only show that the definitions make sense: the rotation and the action of `W` are given with their inverse maps, so that integral powers are defined, and
the set of the equivariant homogeneous maps is closed under addition and multiplication by scalars.
-/

namespace StrongParking.ShortPaper.Challenge

open MvPolynomial Module Matrix
open scoped RealInnerProductSpace

/-! ## Pairs of a coset and a tuple, and the rotation -/
section pairs
variable {G : Type} [Group G]

/-- The rotation of tuples, in any group `G` with a chosen element `c`: `(v_0, .., v_k) ↦ (b v_0 b⁻¹, b, v_1, .., v_(k-1))` with `b = c v_k c⁻¹` and `k = m + 1`, as a permutation of all tuples. -/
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

end pairs

/-! ## Polynomial maps -/
section maps
variable {n : ℕ}

/-- The set `V^T` of the fixed points of the polynomial map `T`, in `V = ℂ^n`. -/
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

/-- The multiplicity of the fixed point `v` of `T`: the dimension over `ℂ` of the local ring of `V^T` at `v`. (`finrank` is `0` for an infinite dimension. This does not occur for the maps of the theorems: they have
finitely many fixed points, so the dimension is finite, and it is at least `1`.) -/
noncomputable def mult (T : Fin n → MvPolynomial (Fin n) ℂ) (v : Fin n → ℂ) : ℕ := finrank ℂ (Localization (denom T v))

/-- The polynomial functions on a complex vector space: the algebra that the linear forms generate. -/
noncomputable def PolyFun (E : Type*) [AddCommGroup E] [Module ℂ E] : Subalgebra ℂ (E → ℂ) :=
  Algebra.adjoin ℂ (Set.range fun φ : Module.Dual ℂ E => (φ : E → ℂ))

/-- `U` is Zariski open: for some set `S` of polynomial functions, `U` is the set of the points at which at least one function of `S` is not `0`. -/
def ZariskiOpen {E : Type*} [AddCommGroup E] [Module ℂ E] (U : Set E) : Prop :=
  ∃ S : Set (E → ℂ), (∀ f ∈ S, f ∈ PolyFun E) ∧ U = {v | ∃ f ∈ S, f v ≠ 0}

end maps

/-! ## Finite real reflection groups -/
section real

/-- `g` is the reflection in the hyperplane orthogonal to `a`. -/
def IsReflectionIn {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (a : V) (g : V ≃ₗᵢ[ℝ] V) : Prop :=
  a ≠ 0 ∧ ∀ x, g x = x - (2 * ⟪a, x⟫ / ⟪a, a⟫) • a

variable {n : ℕ} (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)))

/-- `W` is a finite irreducible real reflection group of rank `n`, and `n ≥ 1`: a finite group of linear isometries of `ℝ^n` that its reflections generate and that leaves no subspace invariant except `0` and `ℝ^n`. -/
structure IsRealReflectionGroup : Prop where
  finite : Finite W
  generated : Subgroup.closure {g | g ∈ W ∧ ∃ a, IsReflectionIn a g} = W
  nontrivial : Nontrivial (EuclideanSpace ℝ (Fin n))
  irreducible : ∀ E : Submodule ℝ (EuclideanSpace ℝ (Fin n)), (∀ g ∈ W, ∀ x ∈ E, g x ∈ E) → E = ⊥ ∨ E = ⊤

/-- `c` is a Coxeter element: the product, in some order, of the simple reflections of a simple system of `W`. The simple system is given by a basis of unit vectors `α i` of `ℝ^n` (`finrank` is `n`) whose reflections `s i`
generate `W` and whose angles are those of the Coxeter matrix: `⟪α i, α j⟫ = -cos (π / m)` with `m` the order of `s i * s j`. -/
def IsCoxeterElement (c : W) : Prop :=
  ∃ (α : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n))) (s : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))) → W),
    (∀ i, ‖α i‖ = 1) ∧ (∀ i, IsReflectionIn (α i) (s i : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) ∧
    (∀ i j, i ≠ j → ⟪α i, α j⟫ = -Real.cos (Real.pi / orderOf (s i * s j))) ∧
    Subgroup.closure (Set.range s) = ⊤ ∧ c = (List.ofFn s).prod

/-- The reflection length `ℓ(g)`: the least number of reflections of `W` with the product `g`. -/
noncomputable def realLength (g : W) : ℕ :=
  sInf {k | ∃ l : List W, l.length = k ∧
    (∀ t ∈ l, ∃ a, IsReflectionIn a (t : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) ∧ l.prod = g}

/-- The coset `u W_X`, where `X` is the set of the fixed points of `x` and `W_X` fixes `X` pointwise. -/
def realCoset (u x : W) : Set W :=
  {g | ∃ t : W, (∀ v : EuclideanSpace ℝ (Fin n), (x : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) v = v →
    (t : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) v = v) ∧ g = u * t}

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

/-- `T` is a system of degree `D`: a homogeneous polynomial map `V → V` of degree `D` that commutes with `W` and vanishes only at `0`. The theorems use `D = k h + 1`. -/
def IsRealSystem (D : ℕ) (T : Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  T ∈ realMaps W D ∧ ∀ x : Fin n → ℂ, (∀ i, eval x (T i) = 0) → x = 0

variable {W}

/-- `ω = exp(2 π i / (k h))` with `k = m + 1`, where `h` is the order of `c`. -/
noncomputable def omega (c : W) (m : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (((m + 1 : ℕ) : ℂ) * orderOf c))

end real

open Topology Filter

/-! ## Lines in the orbit space and their lifts (Theorem 1.3) -/
section line
variable {n : ℕ}

/-- The quotient map `π = (f_1, .., f_n) : V → ℂ^n`. -/
noncomputable def quotientMap (f : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) : Fin n → ℂ := fun i => eval x (f i)

/-- The last vector `e_n` of the standard basis; `last` is the last index. -/
noncomputable def lastVector (last : Fin n) : Fin n → ℂ := Pi.single last 1

variable {Z : Finset ℂ} {Y : Type} [TopologicalSpace Y]

/-- `p : Y → ℂ \ Z` is a universal covering. -/
structure IsUniversalCovering (p : Y → {t : ℂ // t ∉ Z}) : Prop where
  simplyConnected : SimplyConnectedSpace Y
  covering : IsCoveringMap p

/-- The logarithms `w` of the points far out: `|exp w| > |z|` for all `z` in `Z`. -/
def farOut (Z : Finset ℂ) : Set ℂ := {w | ∀ z ∈ Z, ‖z‖ < Real.exp w.re}

/-- `j` is a choice of one component of the part of `Y` far out: it is continuous, and `j w` lies over `exp w`, where `w = log R + i φ`. If `p` is a universal covering and `Z` is not empty, then it follows that `j`
identifies the pairs `(R, φ)` far out with the points of this component. -/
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

end line

/-! ## The definitions of this paper for a real reflection group -/
section real
variable {n : ℕ} (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)))

/-- `Park_c(k)`: the pairs `(C; v_0, .., v_k)` with `v_0 ⋯ v_k = c`, `ℓ(v_0) + .. + ℓ(v_k) = n` and `C` a coset of `W_X`, `X = Fix(v_0)`. -/
noncomputable def parkingFunctions (c : W) (k : ℕ) : Set (Set W × (Fin (k + 1) → W)) :=
  {a | (∃ u, a.1 = realCoset W u (a.2 0)) ∧ (List.ofFn a.2).prod = c ∧ ∑ i, realLength W (a.2 i) = n}

variable {W} in
/-- There is a bijection `V^T → Park_c(k)`, `k = m + 1`, that commutes with `W` and carries the multiplication by `ω` to the rotation `g`. -/
def HasParkingBijection (c : W) (m : ℕ) (T : Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ Φ : (Fin n → ℂ) → Set W × (Fin (m + 2) → W), Set.BijOn Φ (Fixed T) (parkingFunctions W c (m + 1)) ∧
    (∀ w : W, ∀ x ∈ Fixed T, realMat W w *ᵥ x ∈ Fixed T ∧ Φ (realMat W w *ᵥ x) = leftAct w (Φ x)) ∧
    ∀ x ∈ Fixed T, omega c m • x ∈ Fixed T ∧ Φ (omega c m • x) = rot c (Φ x)

/-- `f` is a system of basic invariants of `W` on `V = ℂ^n`, of the degrees `d`: `n` homogeneous invariant polynomials that generate all invariant polynomials. (They are then algebraically independent, as `W` is finite.) -/
structure IsRealBasicInvariants (f : Fin n → MvPolynomial (Fin n) ℂ) (d : Fin n → ℕ) : Prop where
  homogeneous : ∀ i, (f i).IsHomogeneous (d i)
  invariant : ∀ i (w : W) x, eval (realMat W w *ᵥ x) (f i) = eval x (f i)
  generate : ∀ p : MvPolynomial (Fin n) ℂ, (∀ (w : W) x, eval (realMat W w *ᵥ x) p = eval x p) → ∃ q : MvPolynomial (Fin n) ℂ, p = aeval f q

/-- The set `𝒟`: the image under `π` of the mirrors, that is, of the points of `V` that some reflection of `W` fixes. -/
noncomputable def realDiscriminant (f : Fin n → MvPolynomial (Fin n) ℂ) : Set (Fin n → ℂ) :=
  quotientMap f '' {x | ∃ r : W, (∃ a, IsReflectionIn a (r : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) ∧ realMat W r *ᵥ x = x}

/-- The points `s` of `ℂ^n` with all roots in `Z`. A number `t` is a root of `s` if the point `s + t e_n` is in `𝒟`. -/
def realPointsWithRootsIn (f : Fin n → MvPolynomial (Fin n) ℂ) (last : Fin n) (Z : Finset ℂ) : Set (Fin n → ℂ) :=
  {s | ∀ t : ℂ, s + t • lastVector last ∈ realDiscriminant W f → t ∈ Z}

variable {W} in
/-- `ρ : Π_Z → W` is the monodromy of `x`: `x (δ y) = ρ(δ) x(y)`. -/
def HasRealMonodromy {Z : Finset ℂ} {Y : Type} [TopologicalSpace Y] (p : Y → {t : ℂ // t ∉ Z}) (x : Y → Fin n → ℂ) (ρ : deck p →* W) : Prop :=
  ∀ (δ : deck p) (y : Y), x ((δ : Y ≃ₜ Y) y) = realMat W (ρ δ) *ᵥ x y

end real

/-! ## The example of rank three -/

/-- The group of the permutations and the even sign changes of the coordinates of `ℝ^3`. -/
noncomputable def evenSignedPermutations : Subgroup (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :=
  Subgroup.closure {g | ∃ (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∏ i, ε i = 1 ∧ ∀ x i, g x i = ε i * x (σ i)}

/-- The map `T(x, y, z) = (x^5 + 2 x y^2 z^2, y^5 + 2 y x^2 z^2, z^5 + 2 z x^2 y^2)`. -/
noncomputable def exampleMap : Fin 3 → MvPolynomial (Fin 3) ℂ :=
  ![X 0 ^ 5 + 2 * X 0 * X 1 ^ 2 * X 2 ^ 2, X 1 ^ 5 + 2 * X 1 * X 0 ^ 2 * X 2 ^ 2, X 2 ^ 5 + 2 * X 2 * X 0 ^ 2 * X 1 ^ 2]

end StrongParking.ShortPaper.Challenge

/-! ## The theorems -/

namespace Palomar

open MvPolynomial Module Matrix StrongParking.ShortPaper.Challenge

/-- **Theorem 1.1**, for all `k = m + 1`; `h = orderOf c` and `ω = exp(2 π i / (k h))`. (1) There is a reduced system of degree `k h + 1`. (2) For every reduced system `T` of this degree there is a
bijection from the fixed points of `T` to the `k`-noncrossing parking functions that commutes with `W` and carries the multiplication by `ω` to the rotation `g`. (3) For `w` in `W` and each integer `j`, the
element `w g^j` fixes exactly `(k h + 1)^e` parking functions, where `e` is the multiplicity of the eigenvalue `ω^j` of `w` on `V`; `e = 0` if `ω^j` is not an eigenvalue. -/
theorem theorem_1_1 {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}
    (hW : IsRealReflectionGroup W) (hc : IsCoxeterElement W c) (m : ℕ) :
    (∃ T, IsRealSystem W ((m + 1) * orderOf c + 1) T ∧ Reduced T) ∧
    (∀ T, IsRealSystem W ((m + 1) * orderOf c + 1) T → Reduced T → HasParkingBijection c m T) ∧
    ∀ (w : W) (j : ℤ), Set.ncard {a | a ∈ parkingFunctions W c (m + 1) ∧ leftAct w ((rot c ^ j) a) = a} =
      ((m + 1) * orderOf c + 1) ^ (realMat W w).charpoly.rootMultiplicity (omega c m ^ j) :=
  sorry

/-- **Theorem 1.2**, for all `k = m + 1`; `h = orderOf c` and `ω = exp(2 π i / (k h))`. (1) The reduced systems are a non-empty Zariski open subset of the space of the homogeneous equivariant maps of degree
`k h + 1`. (2) For every system `T` of this degree, reduced or not, there is a surjective map from the parking functions to the fixed points of `T` that commutes with `W` and carries the rotation `g` to the
multiplication by `ω`. The number of parking functions over a fixed point is the multiplicity of the point. (3) The statement "for every system there is a bijection as in Theorem 1.1 (2)" is true if and only if
`n = 1`, or `n = 2` and `k = 1`, or `n = 2`, `k = 2` and `h` is odd. The statement "every system is reduced" is true in the same cases and in no other case. So the conjecture for every system is false for each group
of rank at least three. -/
theorem theorem_1_2 {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}
    (hW : IsRealReflectionGroup W) (hc : IsCoxeterElement W c) (m : ℕ) :
    (ZariskiOpen {T : realMaps W ((m + 1) * orderOf c + 1) | IsRealSystem W ((m + 1) * orderOf c + 1) T.1 ∧ Reduced T.1} ∧
      {T : realMaps W ((m + 1) * orderOf c + 1) | IsRealSystem W ((m + 1) * orderOf c + 1) T.1 ∧ Reduced T.1}.Nonempty) ∧
    (∀ T, IsRealSystem W ((m + 1) * orderOf c + 1) T →
      ∃ Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ,
        Set.MapsTo Φ (parkingFunctions W c (m + 1)) (Fixed T) ∧ Set.SurjOn Φ (parkingFunctions W c (m + 1)) (Fixed T) ∧
        (∀ w : W, ∀ a ∈ parkingFunctions W c (m + 1), Φ (leftAct w a) = realMat W w *ᵥ Φ a) ∧
        (∀ a ∈ parkingFunctions W c (m + 1), Φ (rot c a) = omega c m • Φ a) ∧
        ∀ v ∈ Fixed T, {a | a ∈ parkingFunctions W c (m + 1) ∧ Φ a = v}.ncard = mult T v) ∧
    ((∀ T, IsRealSystem W ((m + 1) * orderOf c + 1) T → HasParkingBijection c m T) ↔
      n = 1 ∨ (n = 2 ∧ m + 1 = 1) ∨ (n = 2 ∧ m + 1 = 2 ∧ Odd (orderOf c))) ∧
    ((∀ T, IsRealSystem W ((m + 1) * orderOf c + 1) T → Reduced T) ↔
      n = 1 ∨ (n = 2 ∧ m + 1 = 1) ∨ (n = 2 ∧ m + 1 = 2 ∧ Odd (orderOf c))) :=
  sorry

/-- **Theorem 1.3.** `f` are basic invariants of the degrees `d_1 ≤ .. ≤ d_n`, `c v = exp (-2 π i / h) v` and `π(v) = e_n`. For each `s` with all roots in `Z` there is exactly one
lift of the line `s + ℂ e_n` with the behaviour `t^(1/h) v` far out, and `P s` is its monodromy `ρ_s`. The map `s ↦ ρ_s` is a bijection onto the homomorphisms `ρ : Π_Z → W` with
`ρ(δ_∞) = c⁻¹` and `∑ rk (1 - ρ(δ_z)) = n`. `Π_Z` is the group `deck p` of the deck transformations of a universal covering `p` of `ℂ \ Z`. -/
theorem theorem_1_3 {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}
    (hW : IsRealReflectionGroup W) (hc : IsCoxeterElement W c)
    {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hf : IsRealBasicInvariants W f d) (hd : Monotone d) {last : Fin n} (hl : ∀ i, i ≤ last)
    {v : Fin n → ℂ} (hcv : realMat W c *ᵥ v = Complex.exp (-(2 * Real.pi * Complex.I / orderOf c)) • v) (hv : quotientMap f v = lastVector last)
    {Z : Finset ℂ} (hZ : Z.Nonempty) {Y : Type} [TopologicalSpace Y] {p : Y → {t : ℂ // t ∉ Z}} {j : ℂ → Y} {δinf : deck p} {δ : ℂ → deck p}
    (hp : IsUniversalCovering p) (hj : IsEnd p j) (hinf : IsLargeCircle p j δinf) (hδ : ∀ z ∈ Z, IsSmallCircle p z (δ z)) :
    ∃ P : (Fin n → ℂ) → (deck p →* W),
      (∀ s ∈ realPointsWithRootsIn W f last Z, ∃! x : Y → Fin n → ℂ, IsNormalizedLift f last (orderOf c) v p j s x) ∧
      (∀ s ∈ realPointsWithRootsIn W f last Z, ∀ x, IsNormalizedLift f last (orderOf c) v p j s x → ∀ ρ : deck p →* W, HasRealMonodromy p x ρ ↔ ρ = P s) ∧
      Set.BijOn P (realPointsWithRootsIn W f last Z) {ρ | ρ δinf = c⁻¹ ∧ ∑ z ∈ Z, (1 - realMat W (ρ (δ z))).rank = n} :=
  sorry

/-- **The objects of Theorem 1.3 exist**, so its hypotheses can be satisfied. For each finite non-empty `Z` there are a universal covering of `ℂ \ Z`, a component far out and the elements `δ_∞` and `δ_z`. For each
`W` and `c` there are basic invariants with degrees in increasing order; and for each choice of them the last degree is `h` and there is a vector `v` with `c v = exp (-2 π i / h) v` and `π(v) = e_n`. -/
theorem theorem_1_3_objects :
    (∀ Z : Finset ℂ, Z.Nonempty →
      ∃ (Y : Type) (_ : TopologicalSpace Y) (p : Y → {t : ℂ // t ∉ Z}) (j : ℂ → Y) (δinf : deck p) (δ : ℂ → deck p),
        IsUniversalCovering p ∧ IsEnd p j ∧ IsLargeCircle p j δinf ∧ ∀ z ∈ Z, IsSmallCircle p z (δ z)) ∧
    ∀ {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}, IsRealReflectionGroup W → IsCoxeterElement W c →
      (∃ (f : Fin n → MvPolynomial (Fin n) ℂ) (d : Fin n → ℕ) (last : Fin n), IsRealBasicInvariants W f d ∧ Monotone d ∧ ∀ i, i ≤ last) ∧
      ∀ (f : Fin n → MvPolynomial (Fin n) ℂ) (d : Fin n → ℕ) (last : Fin n), IsRealBasicInvariants W f d → Monotone d → (∀ i, i ≤ last) →
        d last = orderOf c ∧
        ∃ v : Fin n → ℂ, realMat W c *ᵥ v = Complex.exp (-(2 * Real.pi * Complex.I / orderOf c)) • v ∧ quotientMap f v = lastVector last :=
  sorry

/-- **The numbers of Example 2.2** and of the example in the introduction, `k = 1`; the other sentences of Example 2.2 are not part of this statement.
The group of the permutations and the even sign changes of three coordinates is a real reflection group, isomorphic to `S_4`, with `h = 4`. The map `T` is a system of degree `5`
with `77` fixed points, `61` of multiplicity `1` and `16` of multiplicity `4`; there are `125 = 61 + 16 · 4` parking functions, so no bijection exists for this `T`. -/
theorem example_2_2 :
    IsRealReflectionGroup evenSignedPermutations ∧ Nonempty (evenSignedPermutations ≃* Equiv.Perm (Fin 4)) ∧
    (∃ c, IsCoxeterElement evenSignedPermutations c) ∧
    (∀ c, IsCoxeterElement evenSignedPermutations c → orderOf c = 4 ∧ (parkingFunctions evenSignedPermutations c 1).ncard = 125) ∧
    IsRealSystem evenSignedPermutations 5 exampleMap ∧ (Fixed exampleMap).ncard = 77 ∧
    {x | x ∈ Fixed exampleMap ∧ mult exampleMap x = 1}.ncard = 61 ∧ {x | x ∈ Fixed exampleMap ∧ mult exampleMap x = 4}.ncard = 16 :=
  sorry

end Palomar
