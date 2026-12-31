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
Written from the Lean proof. The file gives the elementary facts on factorizations and on the action of the cyclic generator that Section 1 of "The Strong Parking Conjecture for reflection groups" uses in its definitions.

Objects. V is a real inner product space of finite dimension n and W a subgroup of the group of linear isometries of V (no finiteness is needed in this file). A reflection is an isometry g with g x = x - 2 (<a, x>/<a, a>) a for some a different from 0. The length l(g) is the least number of reflections in W with the product g; it is 0 also if g is no such product. For y = (y_0, .., y_(M-1)) let R(y) = y_(M-1) ... y_1 y_0. For u in W the coset of u is {u t : t in W fixes each vector fixed by u}. A parking function of c with M free factors is a pair (C, y) for which some u in W exists with C = coset of u R(y)^(-1) c, in the sense u W_X with X the fixed space of v_0 = R(y)^(-1) c, and l(v_0) + l(y_0) + ... + l(y_(M-1)) = n. The rotation is rho(C, (y_0, .., y_(M-1))) = (C y_0^(-1), (y_1, .., y_(M-1), c y_0 c^(-1))), and w in W acts by w (C, y) = (wC, y).

isRefl_conj. If g is the reflection in a, then h g h^(-1) x = h(h^(-1) x - 2 (<a, h^(-1) x>/<a, a>) a) = x - 2 (<ha, x>/<ha, ha>) ha, because h keeps the inner product. So it is the reflection in ha, and ha is not 0.

Conjugation by h in W carries the factorizations of g into reflections of W bijectively to those of h g h^(-1), so l(h g h^(-1)) = l(g).

rho_x. Let z be the tuple of rho(C, y). Then R(z) = (c y_0 c^(-1)) y_(M-1) ... y_1 = c y_0 c^(-1) R(y) y_0^(-1). So R(z)^(-1) c = y_0 R(y)^(-1) c y_0^(-1) c^(-1) c = y_0 (R(y)^(-1) c) y_0^(-1).

rho_mem. Let (C, y) be a parking function with the element u, and v_0 = R(y)^(-1) c. By rho_x the new first factor is v_0' = y_0 v_0 y_0^(-1), whose fixed space is y_0 X. The pointwise stabilizer of y_0 X is y_0 W_X y_0^(-1). So C y_0^(-1) = u W_X y_0^(-1) = (u y_0^(-1)) W_(y_0 X), a coset of the required form. The lengths of v_0' and of c y_0 c^(-1) are l(v_0) and l(y_0), so the sum of the lengths is again n.

act_mem. The tuple is not changed, and w u W_X is the coset of wu.

=== STATEMENTS
* isRefl_conj : Let V be a real inner product space of finite dimension, g a linear isometry of V that is a reflection (g x = x - 2 (<a, x>/<a, a>) a for all x, with some a different from 0), and h any linear isometry of V. Then h g h^(-1) is a reflection in the same sense.
  Reader verdict: FAITHFUL
* rho_x : Let c be in W and let a = (C, y) be a pair of a subset C of W and a tuple y = (y_0, .., y_m) in W. Let R(y) = y_m ... y_1 y_0, and let z = (y_1, .., y_m, c y_0 c^(-1)) be the tuple of rho_c(a). Then R(z)^(-1) c = y_0 (R(y)^(-1) c) y_0^(-1).
  Reader verdict: FAITHFUL
* rho_mem : Let c be in W, m >= 0, and let (C, y) be a parking function of c with the m + 1 free factors y_0, .., y_m: with v_0 = R(y)^(-1) c, C = {u t : t in W fixes each vector fixed by v_0} for some u in W, and l(v_0) + l(y_0) + ... + l(y_m) = dim V, where l is the least number of reflections of W in a factorization (and 0 for an element that is no product of reflections of W). Then (C y_0^(-1); y_1, .., y_m, c y_0 c^(-1)) is a parking function of c with m + 1 free factors.
  Reader verdict: FAITHFUL
* act_mem : Let c and w be in W, M >= 0, and let (C, y) be a parking function of c with M free factors (as in rho_mem, with M in place of m + 1). Then (wC, y) is a parking function of c with M free factors.
  Reader verdict: FAITHFUL
-/

/-! # Reflection length and the reflection representation

-/

set_option linter.unusedSectionVars false

open scoped TensorProduct RealInnerProductSpace

open Module

namespace NCCount

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- `g` is the orthogonal reflection in the hyperplane orthogonal to `a`. -/
def IsReflIn (a : V) (g : V ≃ₗᵢ[ℝ] V) : Prop := a ≠ 0 ∧ ∀ x, g x = x - (2 * ⟪a, x⟫ / ⟪a, a⟫) • a

def IsRefl (g : V ≃ₗᵢ[ℝ] V) : Prop := ∃ a, IsReflIn a g

/-- Finite irreducible real reflection group. -/
structure IsFinIrrRefl (W : Subgroup (V ≃ₗᵢ[ℝ] V)) : Prop where
  fin : Finite W
  gen : Subgroup.closure {g | g ∈ W ∧ IsRefl g} = W
  nontriv : Nontrivial V
  irr : ∀ E : Submodule ℝ V, (∀ g ∈ W, ∀ x ∈ E, g x ∈ E) → E = ⊥ ∨ E = ⊤

/-- Coxeter element: a product, in some order, of the simple reflections of a simple system of `W`. -/
def IsCoxeterElt (W : Subgroup (V ≃ₗᵢ[ℝ] V)) (c : W) : Prop :=
  ∃ (α : Basis (Fin (finrank ℝ V)) ℝ V) (s : Fin (finrank ℝ V) → W),
    (∀ i, ‖α i‖ = 1) ∧ (∀ i, IsReflIn (α i) (s i : V ≃ₗᵢ[ℝ] V)) ∧
    (∀ i j, i ≠ j → ⟪α i, α j⟫ = -Real.cos (Real.pi / orderOf (s i * s j))) ∧
    Subgroup.closure (Set.range s) = ⊤ ∧ c = (List.ofFn s).prod

variable (W : Subgroup (V ≃ₗᵢ[ℝ] V))

/-- Reflection length. -/
noncomputable def refLen (g : W) : ℕ :=
  sInf {k | ∃ l : List W, l.length = k ∧ (∀ t ∈ l, IsRefl (t : V ≃ₗᵢ[ℝ] V)) ∧ l.prod = g}

/-- `y_(M-1) ... y_0`. -/
def revProd {G : Type*} [Group G] {M : ℕ} (y : Fin M → G) : G := (List.ofFn y).reverse.prod

/-- The coset `u W_X`, `X = Fix x`. -/
def coset (u x : W) : Set W := {g | ∃ t : W, (∀ v : V, (x : V ≃ₗᵢ[ℝ] V) v = v → (t : V ≃ₗᵢ[ℝ] V) v = v) ∧ g = u * t}

abbrev PreP (M : ℕ) := Set W × (Fin M → W)

/-- Fuss noncrossing parking functions of parameter `M` for the Coxeter element `c`. -/
def Park (c : W) (M : ℕ) : Set (PreP W M) :=
  {a | (∃ u, a.1 = coset W u ((revProd a.2)⁻¹ * c)) ∧
    refLen W ((revProd a.2)⁻¹ * c) + ∑ i, refLen W (a.2 i) = finrank ℝ V}

/-- The rotation. -/
def rho (c : W) {m : ℕ} (a : PreP W (m + 1)) : PreP W (m + 1) :=
  ({g | ∃ t ∈ a.1, g = t * (a.2 0)⁻¹}, Fin.snoc (Fin.tail a.2) (c * a.2 0 * c⁻¹))

/-- The action of `W`. -/
def act (w : W) {M : ℕ} (a : PreP W M) : PreP W M := ({g | ∃ t ∈ a.1, g = w * t}, a.2)

/-- `exp(2 π i / (M h))`. -/
noncomputable def theta (M h : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((M : ℂ) * h))

end NCCount

open scoped TensorProduct RealInnerProductSpace

open Module

namespace NCCount

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable (W : Subgroup (V ≃ₗᵢ[ℝ] V))

/-! ## The rotation is well defined -/
theorem isRefl_conj (g t : V ≃ₗᵢ[ℝ] V) (h : IsRefl t) : IsRefl (g * t * g⁻¹) := by
  obtain ⟨a, ha, hx⟩ := h
  refine ⟨g a, by simpa using ha, fun x => ?_⟩
  have h1 : ⟪g a, x⟫ = ⟪a, g⁻¹ x⟫ := by
    have := g.inner_map_map a (g⁻¹ x)
    rwa [show g (g⁻¹ x) = x from g.apply_symm_apply x] at this
  have h2 : (g * t * g⁻¹) x = g (t (g⁻¹ x)) := rfl
  rw [h2, hx, map_sub, map_smul, h1, g.inner_map_map, show g (g⁻¹ x) = x from g.apply_symm_apply x]

theorem refLen_conj_le (g x : W) : refLen W (g * x * g⁻¹) ≤ refLen W x := by
  unfold refLen
  by_cases hne : {k | ∃ l : List W, l.length = k ∧ (∀ t ∈ l, IsRefl (t : V ≃ₗᵢ[ℝ] V)) ∧ l.prod = x}.Nonempty
  · obtain ⟨l, hl, ht, hp⟩ := Nat.sInf_mem hne
    refine Nat.sInf_le ⟨l.map (MulAut.conj g), by simpa using hl, ?_, ?_⟩
    · intro t h
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
      simpa using isRefl_conj (g : V ≃ₗᵢ[ℝ] V) s (ht s hs)
    · rw [← map_list_prod, hp]; simp
  · have : {k | ∃ l : List W, l.length = k ∧ (∀ t ∈ l, IsRefl (t : V ≃ₗᵢ[ℝ] V)) ∧ l.prod = g * x * g⁻¹} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro k ⟨l, hl, ht, hp⟩
      refine hne ⟨k, l.map (MulAut.conj g⁻¹), by simpa using hl, ?_, ?_⟩
      · intro t h
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
        simpa using isRefl_conj ((g⁻¹ : W) : V ≃ₗᵢ[ℝ] V) s (ht s hs)
      · rw [← map_list_prod, hp]; simp [mul_assoc]
    rw [this]; simp

theorem refLen_conj (g x : W) : refLen W (g * x * g⁻¹) = refLen W x := by
  refine le_antisymm (refLen_conj_le W g x) ?_
  have := refLen_conj_le W g⁻¹ (g * x * g⁻¹)
  simpa [mul_assoc] using this

theorem revProd_succ {G : Type*} [Group G] {m : ℕ} (y : Fin (m + 1) → G) :
    revProd y = revProd (Fin.tail y) * y 0 := by
  simp only [revProd, List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton]; rfl

theorem revProd_snoc {G : Type*} [Group G] {m : ℕ} (t : Fin m → G) (z : G) :
    revProd (Fin.snoc t z : Fin (m + 1) → G) = z * revProd t := by
  simp only [revProd, List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
    List.prod_append, List.prod_singleton, Fin.snoc_castSucc, Fin.snoc_last]

theorem rho_x (c : W) {m : ℕ} (a : PreP W (m + 1)) :
    (revProd (rho W c a).2)⁻¹ * c = a.2 0 * ((revProd a.2)⁻¹ * c) * (a.2 0)⁻¹ := by
  simp only [rho, revProd_snoc]
  rw [revProd_succ a.2]
  group

/-- The rotation maps parking functions to parking functions. -/
theorem rho_mem (c : W) {m : ℕ} {a : PreP W (m + 1)} (ha : a ∈ Park W c (m + 1)) :
    rho W c a ∈ Park W c (m + 1) := by
  obtain ⟨⟨u, hu⟩, hl⟩ := ha
  refine ⟨⟨u * (a.2 0)⁻¹, ?_⟩, ?_⟩
  · rw [rho_x]
    generalize (revProd a.2)⁻¹ * c = x at hu
    generalize hy : a.2 0 = y
    ext g
    simp only [rho, hu, coset, Set.mem_ofPred_eq, hy]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨y * t * y⁻¹, fun v hv => ?_, by group⟩
      have h1 : (x : V ≃ₗᵢ[ℝ] V) (((y⁻¹ : W) : V ≃ₗᵢ[ℝ] V) v) = ((y⁻¹ : W) : V ≃ₗᵢ[ℝ] V) v := by
        have := congrArg (((y⁻¹ : W) : V ≃ₗᵢ[ℝ] V)) hv
        refine Eq.trans ?_ this
        change ((x * y⁻¹ : W) : V ≃ₗᵢ[ℝ] V) v = ((y⁻¹ * (y * x * y⁻¹) : W) : V ≃ₗᵢ[ℝ] V) v
        congr 2; group
      have h2 := congrArg ((y : W) : V ≃ₗᵢ[ℝ] V) (ht _ h1)
      have h3 : (y : V ≃ₗᵢ[ℝ] V) (((y⁻¹ : W) : V ≃ₗᵢ[ℝ] V) v) = v := by
        change ((y * y⁻¹ : W) : V ≃ₗᵢ[ℝ] V) v = v
        simp
      rw [h3] at h2
      exact h2
    · rintro ⟨t, ht, rfl⟩
      refine ⟨u * (y⁻¹ * t * y), ⟨y⁻¹ * t * y, fun v hv => ?_, rfl⟩, by group⟩
      have h1 : ((y * x * y⁻¹ : W) : V ≃ₗᵢ[ℝ] V) ((y : V ≃ₗᵢ[ℝ] V) v) = (y : V ≃ₗᵢ[ℝ] V) v := by
        have := congrArg ((y : W) : V ≃ₗᵢ[ℝ] V) hv
        refine Eq.trans ?_ this
        change ((y * x * y⁻¹ * y : W) : V ≃ₗᵢ[ℝ] V) v = ((y * x : W) : V ≃ₗᵢ[ℝ] V) v
        congr 2; group
      have h2 := congrArg ((y⁻¹ : W) : V ≃ₗᵢ[ℝ] V) (ht _ h1)
      have h3 : ((y⁻¹ : W) : V ≃ₗᵢ[ℝ] V) ((y : V ≃ₗᵢ[ℝ] V) v) = v := by
        change ((y⁻¹ * y : W) : V ≃ₗᵢ[ℝ] V) v = v
        simp
      rw [h3] at h2
      exact h2
  · rw [rho_x, refLen_conj, ← hl]
    congr 1
    simp only [rho]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun i => refLen W (a.2 i))]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, refLen_conj, Fin.tail]
    rw [add_comm]

theorem act_mem (c w : W) {M : ℕ} {a : PreP W M} (ha : a ∈ Park W c M) : act W w a ∈ Park W c M := by
  obtain ⟨⟨u, hu⟩, hl⟩ := ha
  refine ⟨⟨w * u, ?_⟩, hl⟩
  ext g
  simp only [act, hu, coset, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, by group⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨u * t, ⟨t, ht, rfl⟩, by group⟩

end NCCount
