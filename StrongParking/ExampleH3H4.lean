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
# Reflection groups of type H_3 and H_4 exist

A support file for Example 10.8 (file `ExampleGalois.lean`). It has no statement of the paper. `exists_H3` and `exists_H4` give a finite irreducible real reflection group with three, or four,
simple reflections whose products have the orders of the diagram 5 - 3, or 5 - 3 - 3. So the statements on these types in `ExampleGalois.lean` are not empty.

=== HAND PROOF (written after Lean, from the Lean proof)
Let φ be the golden ratio, φ^2 = φ + 1. Take the 30 vectors in R^3 that come from (±1, 0, 0) and (±φ, ±1, ±φ^(-1))/2 by cyclic permutations, and the 120 vectors in R^4 that come from (±1, 0, 0, 0) by permutations,
(±1, ±1, ±1, ±1)/2, and from (±φ, ±1, ±φ^(-1), 0)/2 by even permutations. The doubled coordinates are a + b φ with integers a, b. Take the simple roots (-1, 0, 0, 0), (φ, 1, -φ^(-1), 0)/2, (0, -1, 0, 0), (0, 1, φ, φ^(-1))/2, and the first
three without the last coordinate for H_3. They are independent unit vectors, and the products are 0, -1/2 or -φ/2, that is, -cos(π/2), -cos(π/3), -cos(π/5). A finite computation in the integers a, b shows that
the simple reflections map the list of vectors to itself, and that the products of two simple reflections to the power 2, 3 or 5 fix each vector (0, .., 1, .., 0). A product of two reflections in independent vectors is not 1. So
the orders are 2, 3, 5. The group maps the finite list to itself, and an isometry is determined by its values on the list. So the group is finite. Let E be an invariant subspace. If a simple root is in E, its neighbour in
the diagram is in E, so all simple roots are in E, and E is the space. If no simple root is in E, then x - s_i x is in E and is a multiple of the root α_i, so (x, α_i) = 0 for each x in E and each i, and E = 0. So the group is irreducible.
-/

open Module
open scoped RealInnerProductSpace

namespace StrongParking.ExampleH3H4

open NCCount

/-! ## Coordinates in `ℤ[φ]` -/
/-- `(a, b)` stands for `a + b φ`, `φ` the golden ratio -/
abbrev Zp := ℤ × ℤ

def mu (x y : Zp) : Zp := (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

noncomputable def va (x : Zp) : ℝ := x.1 + x.2 * Real.goldenRatio

theorem va_mu (x y : Zp) : va (mu x y) = va x * va y := by
  simp only [va, mu]; push_cast; linear_combination (-(x.2 * y.2 : ℝ)) * Real.goldenRatio_sq

theorem va_sub (x y : Zp) : va (x - y) = va x - va y := by simp only [va, Prod.fst_sub, Prod.snd_sub]; push_cast; ring

theorem va_zero : va 0 = 0 := by simp [va]

theorem va_add (x y : Zp) : va (x + y) = va x + va y := by simp only [va, Prod.fst_add, Prod.snd_add]; push_cast; ring

theorem va_sum {ι : Type*} (S : Finset ι) (f : ι → Zp) : va (∑ i ∈ S, f i) = ∑ i ∈ S, va (f i) :=
  map_sum (⟨⟨va, va_zero⟩, va_add⟩ : Zp →+ ℝ) f S

variable {n : ℕ}

def dt (a r : Fin n → Zp) : Zp := ∑ i, mu (a i) (r i)

def hf (x : Zp) : Zp := (x.1 / 2, x.2 / 2)

/-- the reflection of the doubled vector `r` in the doubled unit vector `a` -/
def rf (a r : Fin n → Zp) : Fin n → Zp := fun i => r i - mu (hf (dt a r)) (a i)

/-- the vector with the doubled coordinates `r` -/
noncomputable def ve (r : Fin n → Zp) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i => va (r i) / 2

theorem ve_inner (a r : Fin n → Zp) : ⟪ve a, ve r⟫ = va (dt a r) / 4 := by
  rw [PiLp.inner_apply, dt, va_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [va_mu]
  simp only [ve, RCLike.inner_apply, conj_trivial]
  ring

def e2 (k : Fin n) : Fin n → Zp := Pi.single k (2, 0)

theorem ve_e2 (k : Fin n) : ve (e2 k) = EuclideanSpace.single k (1 : ℝ) := by
  ext i
  by_cases h : i = k
  · subst h; simp [ve, e2, va]
  · simp [ve, e2, va, h]

/-- the finite data: doubled simple roots `a`, a list `L` of doubled roots, the orders `M` -/
structure Dat (a : Fin n → Fin n → Zp) (L : List (Fin n → Zp)) (M : Fin n → Fin n → ℕ) : Prop where
  unit : ∀ i, dt (a i) (a i) = (4, 0)
  std : ∀ k, e2 k ∈ L
  even : ∀ i, ∀ r ∈ L, dt (a i) r = hf (dt (a i) r) + hf (dt (a i) r)
  stab : ∀ i, ∀ r ∈ L, rf (a i) r ∈ L
  ord : ∀ i j, i ≠ j → ∀ k, (fun r => rf (a i) (rf (a j) r))^[M i j] (e2 k) = e2 k
  prime : ∀ i j, i ≠ j → (M i j).Prime
  gram : ∀ i j, i ≠ j → va (dt (a i) (a j)) / 4 = -Real.cos (Real.pi / M i j)
  li : LinearIndependent ℝ fun i => ve (a i)
  conn : ∀ i j : Fin n, j.1 = i.1 + 1 → 2 < M i j
  pos : 0 < n

variable {a : Fin n → Fin n → Zp} {L : List (Fin n → Zp)} {M : Fin n → Fin n → ℕ}

/-- the reflection in the vector `ve b` -/
noncomputable def R (b : Fin n → Zp) : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := (ℝ ∙ ve b)ᗮ.reflection

theorem R_apply {b : Fin n → Zp} (hb : dt b b = (4, 0)) (x : EuclideanSpace ℝ (Fin n)) : R b x = x - (2 * ⟪ve b, x⟫) • ve b := by
  have h1 : ‖ve b‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, ve_inner, hb]; simp [va]
  rw [R, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id, id_eq, h1, div_one]
  module

theorem R_ve {b r : Fin n → Zp} (hb : dt b b = (4, 0)) (hr : dt b r = hf (dt b r) + hf (dt b r)) : R b (ve r) = ve (rf b r) := by
  rw [R_apply hb, ve_inner]
  have h := congrArg va hr
  rw [va_add] at h
  ext i
  simp only [ve, rf, va_sub, va_mu, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (-(va (b i) / 4)) * h

/-- the group that the reflections in the simple roots generate -/
noncomputable def Wg (a : Fin n → Fin n → Zp) : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) := Subgroup.closure (Set.range fun i => R (a i))

noncomputable def sg (a : Fin n → Fin n → Zp) (i : Fin n) : Wg a := ⟨R (a i), Subgroup.subset_closure ⟨i, rfl⟩⟩

theorem Dat.map (D : Dat a L M) {g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)} (hg : g ∈ Wg a) : ∀ x ∈ ve '' {r | r ∈ L}, g x ∈ ve '' {r | r ∈ L} := by
  have hf : (ve '' {r | r ∈ L}).Finite := (List.finite_toSet L).image _
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨_, D.stab i r hr, (R_ve (D.unit i) (D.even i r hr)).symm⟩
  | one => exact fun x hx => hx
  | mul x y _ _ hx hy => exact fun z hz => hx _ (hy z hz)
  | inv x _ hx =>
    intro z hz
    have := hf.to_subtype
    obtain ⟨⟨y, hy⟩, e⟩ := Finite.surjective_of_injective (f := fun y : ve '' {r | r ∈ L} => (⟨x y.1, hx y.1 y.2⟩ : ve '' {r | r ∈ L}))
      (fun y y' h => Subtype.ext (x.injective (congrArg Subtype.val h))) ⟨z, hz⟩
    obtain rfl : x y = z := congrArg Subtype.val e
    have : x⁻¹ (x y) = y := x.symm_apply_apply y
    rw [this]; exact hy

theorem ext_std {f g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)} (h : ∀ k, f (ve (e2 k)) = g (ve (e2 k))) : f = g := by
  refine LinearIsometryEquiv.toLinearEquiv_injective (LinearEquiv.toLinearMap_injective ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext fun k => ?_))
  have := h k
  rw [ve_e2] at this
  simpa using this

theorem Dat.finite (D : Dat a L M) : Finite (Wg a) := by
  have : Finite (ve '' {r | r ∈ L}) := (List.finite_toSet L).image _
  refine Finite.of_injective (fun (g : Wg a) (x : ve '' {r | r ∈ L}) => (⟨g.1 x.1, D.map g.2 x.1 x.2⟩ : ve '' {r | r ∈ L})) fun g h H => ?_
  exact Subtype.ext (ext_std fun k => congrArg Subtype.val (congrFun H ⟨_, _, D.std k, rfl⟩))

theorem Dat.norm (D : Dat a L M) (i : Fin n) : ⟪ve (a i), ve (a i)⟫ = 1 := by rw [ve_inner, D.unit]; simp [va]

theorem Dat.iter (D : Dat a L M) (i j : Fin n) (m : ℕ) {r : Fin n → Zp} (hr : r ∈ L) :
    ((sg a i * sg a j) ^ m).1 (ve r) = ve ((fun r => rf (a i) (rf (a j) r))^[m] r) ∧ (fun r => rf (a i) (rf (a j) r))^[m] r ∈ L := by
  induction m with
  | zero => exact ⟨rfl, hr⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    refine ⟨?_, D.stab _ _ (D.stab _ _ ih.2)⟩
    change R (a i) (R (a j) (((sg a i * sg a j) ^ m).1 (ve r))) = _
    rw [ih.1, R_ve (D.unit j) (D.even j _ ih.2), R_ve (D.unit i) (D.even i _ (D.stab _ _ ih.2))]

theorem Dat.order (D : Dat a L M) {i j : Fin n} (hij : i ≠ j) : orderOf (sg a i * sg a j) = M i j := by
  have := Fact.mk (D.prime i j hij)
  refine orderOf_eq_prime (Subtype.ext (ext_std fun k => ?_)) fun h => ?_
  · rw [(D.iter i j (M i j) (D.std k)).1, D.ord i j hij]; rfl
  · have h1 : R (a i) (R (a j) (ve (a j))) = ve (a j) := congrArg (fun g : Wg a => g.1 (ve (a j))) h
    rw [R_apply (D.unit j), D.norm, R_apply (D.unit i)] at h1
    have h2 : ⟪ve (a i), ve (a j)⟫ • ve (a i) + (-1 : ℝ) • ve (a j) = 0 := by
      simp only [inner_sub_right, inner_smul_right] at h1
      rw [← sub_eq_zero] at h1
      have h5 : ⟪ve (a i), ve (a j)⟫ • ve (a i) + (-1 : ℝ) • ve (a j) = (2⁻¹ : ℝ) • (ve (a j) - ((2 : ℝ) * 1) • ve (a j) - (2 * (⟪ve (a i), ve (a j)⟫ - 2 * 1 * ⟪ve (a i), ve (a j)⟫)) • ve (a i) - ve (a j)) := by module
      rw [h5, h1, smul_zero]
    have h4 : LinearIndependent ℝ ![ve (a i), ve (a j)] := by
      have := D.li.comp ![i, j] (fun x y h => by fin_cases x <;> fin_cases y <;> first | rfl | exact absurd h hij | exact absurd h hij.symm)
      convert this using 1
      funext k; fin_cases k <;> rfl
    have h3 := LinearIndependent.pair_iff.mp h4 _ _ h2
    exact absurd h3.2 (by norm_num)

theorem Dat.neg (D : Dat a L M) {i j : Fin n} (hij : j.1 = i.1 + 1) : ⟪ve (a i), ve (a j)⟫ ≠ 0 := by
  have hne : i ≠ j := fun h => by rw [h] at hij; omega
  have h2 : (2 : ℝ) < M i j := by exact_mod_cast D.conn i j hij
  rw [ve_inner, D.gram i j hne, neg_ne_zero]
  refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'
  · have : 0 < Real.pi / M i j := by positivity
    linarith [Real.pi_pos]
  · exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) h2

theorem Dat.basis (D : Dat a L M) : ∃ α : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)), ∀ i, α i = ve (a i) := by
  have := Fin.pos_iff_nonempty.mp D.pos
  exact ⟨basisOfLinearIndependentOfCardEqFinrank D.li (by simp), fun i => by simp⟩

theorem Dat.finIrr (D : Dat a L M) : IsFinIrrRefl (Wg a) := by
  refine ⟨D.finite, le_antisymm ?_ ?_, ?_, fun E hE => ?_⟩
  · rw [Subgroup.closure_le]; exact fun g hg => hg.1
  · refine Subgroup.closure_mono ?_
    rintro _ ⟨i, rfl⟩
    refine ⟨(sg a i).2, ve (a i), fun h => ?_, fun x => ?_⟩
    · have := D.norm i; rw [h, inner_zero_left] at this; exact zero_ne_one this
    · rw [R_apply (D.unit i), D.norm, div_one]
  · exact ⟨ve (a ⟨0, D.pos⟩), 0, fun h => by have := D.norm ⟨0, D.pos⟩; rw [h, inner_zero_left] at this; exact zero_ne_one this⟩
  · obtain ⟨α, hα⟩ := D.basis
    have step : ∀ i, ∀ x ∈ E, ⟪ve (a i), x⟫ ≠ 0 → ve (a i) ∈ E := fun i x hx h => by
      have h1 := E.sub_mem hx (hE _ (sg a i).2 x hx)
      change x - R (a i) x ∈ E at h1
      rw [R_apply (D.unit i), sub_sub_cancel] at h1
      exact (E.smul_mem_iff (mul_ne_zero two_ne_zero h)).mp h1
    have nb : ∀ k (hk : k < n), ve (a ⟨k, hk⟩) ∈ E ↔ ve (a ⟨0, D.pos⟩) ∈ E := by
      intro k
      induction k with
      | zero => exact fun _ => Iff.rfl
      | succ k ih =>
        intro hk
        have h := D.neg (i := ⟨k, by omega⟩) (j := ⟨k + 1, hk⟩) rfl
        rw [← ih (by omega)]
        exact ⟨fun h1 => step _ _ h1 h, fun h1 => step _ _ h1 (by rwa [real_inner_comm])⟩
    by_cases h : ∃ i, ve (a i) ∈ E
    · right
      obtain ⟨i, hi⟩ := h
      rw [eq_top_iff, ← α.span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [hα]
      exact (nb j.1 j.2).mpr ((nb i.1 i.2).mp hi)
    · left
      rw [Submodule.eq_bot_iff]
      intro x hx
      have h0 : ∀ i, ⟪α i, x⟫ = 0 := fun i => by
        rw [hα]; by_contra h1
        exact h ⟨i, step i x hx h1⟩
      exact InnerProductSpace.ext_inner_left_basis α fun i => by rw [h0, inner_zero_right]

theorem Dat.sys (D : Dat a L M) : ∃ α : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)), NCL.Sys (Wg a) α (sg a) := by
  obtain ⟨α, hα⟩ := D.basis
  refine ⟨α, fun i => ?_, fun i => ?_, fun i j hij => ?_, ?_⟩
  · rw [hα, norm_eq_sqrt_real_inner, D.norm, Real.sqrt_one]
  · rw [hα]
    refine ⟨fun h => ?_, fun x => ?_⟩
    · have := D.norm i; rw [h, inner_zero_left] at this; exact zero_ne_one this
    · rw [D.norm, div_one]; exact R_apply (D.unit i) x
  · rw [hα, hα, ve_inner, D.gram i j hij, D.order hij]
  · rw [eq_top_iff]
    rintro ⟨g, hg⟩ -
    have h : (Subgroup.closure (Set.range (sg a))).map (Wg a).subtype = Wg a := by
      rw [MonoidHom.map_closure, ← Set.range_comp]; rfl
    rw [← h] at hg
    obtain ⟨g', hg', e⟩ := hg
    rwa [show (⟨g, _⟩ : Wg a) = g' from Subtype.ext e.symm]

/-! ## The two groups -/
/-- the eight products of the signs -/
def sgn : List (ℤ × ℤ × ℤ) := [(1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1), (-1, 1, 1), (-1, 1, -1), (-1, -1, 1), (-1, -1, -1)]

/-- the 30 doubled roots of `H_3`: `(±2, 0, 0)` and `(±φ, ±1, ±φ⁻¹)` with their cyclic permutations -/
def L3 : List (Fin 3 → Zp) :=
  [![(2, 0), 0, 0], ![(-2, 0), 0, 0], ![0, (2, 0), 0], ![0, (-2, 0), 0], ![0, 0, (2, 0)], ![0, 0, (-2, 0)]] ++
  sgn.flatMap fun s => [![(0, s.1), (s.2.1, 0), (-s.2.2, s.2.2)], ![(-s.2.2, s.2.2), (0, s.1), (s.2.1, 0)], ![(s.2.1, 0), (-s.2.2, s.2.2), (0, s.1)]]

/-- the 120 doubled roots of `H_4`: `(±2, 0, 0, 0)` with its permutations, `(±1, ±1, ±1, ±1)`, and the even permutations of `(±φ, ±1, ±φ⁻¹, 0)` -/
def L4 : List (Fin 4 → Zp) :=
  [![(2, 0), 0, 0, 0], ![(-2, 0), 0, 0, 0], ![0, (2, 0), 0, 0], ![0, (-2, 0), 0, 0], ![0, 0, (2, 0), 0], ![0, 0, (-2, 0), 0], ![0, 0, 0, (2, 0)], ![0, 0, 0, (-2, 0)]] ++
  (sgn.flatMap fun s => [![(s.1, 0), (s.2.1, 0), (s.2.2, 0), (1, 0)], ![(s.1, 0), (s.2.1, 0), (s.2.2, 0), (-1, 0)]]) ++
  sgn.flatMap fun s =>
    let p : Zp := (0, s.1); let q : Zp := (s.2.1, 0); let r : Zp := (-s.2.2, s.2.2)
    [![p, q, r, 0], ![r, p, q, 0], ![q, r, p, 0], ![p, r, 0, q], ![r, q, 0, p], ![q, p, 0, r], ![p, 0, q, r], ![q, 0, r, p], ![r, 0, p, q], ![0, p, r, q], ![0, q, p, r], ![0, r, q, p]]

def a3 : Fin 3 → Fin 3 → Zp := ![![(-2, 0), 0, 0], ![(0, 1), (1, 0), (1, -1)], ![0, (-2, 0), 0]]

def a4 : Fin 4 → Fin 4 → Zp := ![![(-2, 0), 0, 0, 0], ![(0, 1), (1, 0), (1, -1), 0], ![0, (-2, 0), 0, 0], ![0, (1, 0), (0, 1), (-1, 1)]]

def M3 : Fin 3 → Fin 3 → ℕ := ![![1, 5, 2], ![5, 1, 3], ![2, 3, 1]]

def M4 : Fin 4 → Fin 4 → ℕ := ![![1, 5, 2, 2], ![5, 1, 3, 2], ![2, 3, 1, 3], ![2, 2, 3, 1]]

theorem g2 : va (0, 0) / 4 = -Real.cos (Real.pi / (2 : ℕ)) := by simp [va]

theorem g3 : va (-2, 0) / 4 = -Real.cos (Real.pi / (3 : ℕ)) := by push_cast; rw [Real.cos_pi_div_three]; norm_num [va]

theorem g5 : va (0, -2) / 4 = -Real.cos (Real.pi / (5 : ℕ)) := by push_cast; rw [Real.cos_pi_div_five]; norm_num [va, Real.goldenRatio]; ring

theorem gram_of {a : Fin n → Fin n → Zp} {M : Fin n → Fin n → ℕ}
    (h : ∀ i j, i ≠ j → (M i j = 2 ∧ dt (a i) (a j) = (0, 0)) ∨ (M i j = 3 ∧ dt (a i) (a j) = (-2, 0)) ∨ (M i j = 5 ∧ dt (a i) (a j) = (0, -2))) :
    (∀ i j, i ≠ j → va (dt (a i) (a j)) / 4 = -Real.cos (Real.pi / M i j)) ∧ ∀ i j, i ≠ j → (M i j).Prime := by
  constructor <;> intro i j hij <;> rcases h i j hij with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1]
  · rw [h2]; exact g2
  · rw [h2]; exact g3
  · rw [h2]; exact g5
  all_goals norm_num

theorem card3 : L3.length = 30 ∧ L3.Nodup := by decide +kernel

theorem card4 : L4.length = 120 ∧ L4.Nodup := by decide +kernel

theorem D3 : Dat a3 L3 M3 where
  unit := by decide +kernel
  std := by decide +kernel
  even := by decide +kernel
  stab := by decide +kernel
  ord := by decide +kernel
  prime := (gram_of (a := a3) (M := M3) (by decide +kernel)).2
  gram := (gram_of (a := a3) (M := M3) (by decide +kernel)).1
  conn := by decide +kernel
  pos := by norm_num
  li := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h : ∀ k, ∑ i, g i * (va (a3 i k) / 2) = 0 := fun k => by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v k) hg
      simpa [ve] using this
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    simp [Fin.sum_univ_three, a3, va] at h0 h1 h2
    have hg1 : g 1 = 0 := by
      rcases h2 with h2 | h2
      · exact h2
      · exact absurd Real.one_lt_goldenRatio (by linarith)
    rw [hg1] at h0 h1
    intro i; fin_cases i
    · simp at h0 ⊢; linarith
    · exact hg1
    · simp at h1 ⊢; linarith

theorem D4 : Dat a4 L4 M4 where
  unit := by decide +kernel
  std := by decide +kernel
  even := by decide +kernel
  stab := by decide +kernel
  ord := by decide +kernel
  prime := (gram_of (a := a4) (M := M4) (by decide +kernel)).2
  gram := (gram_of (a := a4) (M := M4) (by decide +kernel)).1
  conn := by decide +kernel
  pos := by norm_num
  li := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h : ∀ k, ∑ i, g i * (va (a4 i k) / 2) = 0 := fun k => by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v k) hg
      simpa [ve] using this
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp [Fin.sum_univ_four, a4, va] at h0 h1 h2 h3
    have hp := Real.one_lt_goldenRatio
    have hg3 : g 3 = 0 := by
      rcases h3 with h3 | h3
      · exact h3
      · exact absurd hp (by linarith)
    rw [hg3] at h1 h2
    have hg1 : g 1 = 0 := by
      have : g 1 * (1 - Real.goldenRatio) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right (by linarith)
    rw [hg1] at h0 h1
    intro i; fin_cases i
    · simp at h0 ⊢; linarith
    · exact hg1
    · simp at h1 ⊢; linarith
    · exact hg3

/-- There is a finite irreducible real reflection group of type `H_3`: three simple reflections, the products have the orders 5, 3, 2. -/
theorem exists_H3 : ∃ (W : Subgroup (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))) (α : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (s : Fin 3 → W),
    IsFinIrrRefl W ∧ NCL.Sys W α s ∧ orderOf (s 0 * s 1) = 5 ∧ orderOf (s 1 * s 2) = 3 ∧ orderOf (s 0 * s 2) = 2 := by
  obtain ⟨α, h⟩ := D3.sys
  exact ⟨Wg a3, α, sg a3, D3.finIrr, h, D3.order (by decide), D3.order (by decide), D3.order (by decide)⟩

/-- There is a finite irreducible real reflection group of type `H_4`. -/
theorem exists_H4 : ∃ (W : Subgroup (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))) (α : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4))) (s : Fin 4 → W),
    IsFinIrrRefl W ∧ NCL.Sys W α s ∧ orderOf (s 0 * s 1) = 5 ∧ orderOf (s 1 * s 2) = 3 ∧ orderOf (s 2 * s 3) = 3 ∧
      orderOf (s 0 * s 2) = 2 ∧ orderOf (s 0 * s 3) = 2 ∧ orderOf (s 1 * s 3) = 2 := by
  obtain ⟨α, h⟩ := D4.sys
  exact ⟨Wg a4, α, sg a4, D4.finIrr, h, D4.order (by decide), D4.order (by decide), D4.order (by decide), D4.order (by decide), D4.order (by decide), D4.order (by decide)⟩

end StrongParking.ExampleH3H4
