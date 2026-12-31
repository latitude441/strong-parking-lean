/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Strong.ExampleStabilizer

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Example 2.1: the subgroups of S_3 and the four parking functions over (s, s, s)

* `example_subgroups` : each subgroup of S_3 of order 1, 2, 3, 6 fixes 4, 2, 1, 1 of the four parking functions, and each of the three transpositions fixes 2 of them.

=== NOTATION
The numbers of statements are the numbers of the paper "The Strong Parking Conjecture for reflection groups". W = `W4`, T = `Tex`, v = (s, s, s) with 3s^4 = 1. `S3` is the subgroup of W that the reflections s_1 and s_2 generate; they
exchange x, y and y, z. Park_c(1) = `LPark .. 1`, and `Ract` is the action of W on it. `IsDeformMap` says that Φ is a map of Theorem 8.7 from Park_c(1) onto the fixed points of T.

=== HAND PROOF
Let F be the set of the four parking functions over v. S_3 maps F to itself, one element a_0 of F is fixed by S_3, one element of F is fixed by r = s_1 s_2, and two are fixed by s_1 (`example_triple`, `example_marks`, `example_four`).
Order 1: the trivial group fixes all four.
Order 2: let the group be {1, t}. In S_3 each element of order 2 is t = g s_1 g^(-1) with g in S_3: there are three transpositions, and they are the conjugates of s_1 by 1, s_2 and s_1 s_2. The map a -> g a is a bijection from the elements of F that s_1 fixes
to those that t fixes. So their number is 2.
Order 3 or 6: by Cauchy's theorem the group H has an element of order 3. This element or its square is r, so r is in H. So an element of F that H fixes is fixed by r, and there is only one such element. It is a_0, and H fixes a_0. So the number is 1.
Transpositions: the permutation (i j) of the coordinates is the action of exactly one w in W, because the action is faithful. This w is in S_3, w ≠ 1 and w^2 = 1. So w fixes 2 of the four, as in the case of order 2.

=== FIDELITY
Fidelity (verdict of a reader who did not write the file): `example_subgroups` WEAKER than the printed paragraph on the four parking functions. The counts 4, 2, 1, 1 are all there. Missing: the stabilizer of v is S_3; S_3 permutes the other
three transitively; the fibre has 4 elements at the other 12 of the 16 points. These sentences are `StrongParking.stab_S3`, `StrongParking.example_triple` and `StrongParking.ExampleS4.example_points`, which were not a part of that reading.

The printed text (end of Example 2.1):
By Corollary~\ref{strong:cor:fibre} the subgroups of order $1$, $2$, $3$ and $6$ fix $4$, $2$, $1$ and $1$ of the four parking functions. So $S_3$ fixes one of them and permutes the other three transitively.

The Lean statement in words:
* example_subgroups : let c be a Coxeter element of W and 3s^4 = 1. A reduced system T' of degree 5 and a map Φ of Theorem 8.7 from T to T' exist. For all such T' and Φ and each subgroup H of S_3: if H has the order 1, 2, 3 or 6, then the number of the a in Park_c(1)
  with Φ(a) = (s, s, s) that all elements of H fix is 4, 2, 1 or 1. For each pair i ≠ j of coordinates exactly one w in W acts as the transposition of the coordinates i and j and fixes exactly 2 of these parking functions.
Differences: the print has the numbers for the subgroups; the sentence on each transposition is added. The last printed sentence (one fixed, the other three permuted transitively) is `StrongParking.example_triple`. The printed reason (Corollary 8.8 with the
multiplicities 2 in the plane and 1 on the line) is used in `example_marks` for s_1, s_1 s_2 and S_3; the other subgroups follow here by conjugation.
No published theorem is a hypothesis.
-/

open MvPolynomial Module Matrix

namespace StrongParking.ExampleS4

open PARKDEGEN ComplexParking PARKSTRONG PLF1

/-- the elements of `S3` come from the permutations of the four letters that fix the first letter -/
theorem S3_letters {u : W4} (hu : u ∈ S3) : ∃ τ : Equiv.Perm (Fin 4), τ 0 = 0 ∧ e4 τ = u := by
  have h : S3 ≤ (MulAction.stabilizer (Equiv.Perm (Fin 4)) (0 : Fin 4)).map e4.toMonoidHom := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro x (rfl | rfl)
    · exact ⟨Equiv.swap 1 2, by simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def]; decide, rfl⟩
    · exact ⟨Equiv.swap 2 3, by simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def]; decide, rfl⟩
  obtain ⟨τ, h1, h2⟩ := h hu
  exact ⟨τ, h1, h2⟩

theorem s1_eq : s 1 = e4 (Equiv.swap 1 2) := rfl

theorem s2_eq : s 2 = e4 (Equiv.swap 2 3) := rfl

/-- an element of order two of `S3` is conjugate in `S3` to `s_1` -/
theorem S3_two {t : W4} (ht : t ∈ S3) (h1 : t ≠ 1) (h2 : t * t = 1) : ∃ g ∈ S3, t = g * s 1 * g⁻¹ := by
  obtain ⟨τ, h0, rfl⟩ := S3_letters ht
  have d : ∀ τ : Equiv.Perm (Fin 4), τ 0 = 0 → τ ≠ 1 → τ * τ = 1 → τ = 1 * Equiv.swap 1 2 * 1⁻¹ ∨ τ = Equiv.swap 2 3 * Equiv.swap 1 2 * (Equiv.swap 2 3)⁻¹ ∨
      τ = (Equiv.swap 1 2 * Equiv.swap 2 3) * Equiv.swap 1 2 * (Equiv.swap 1 2 * Equiv.swap 2 3)⁻¹ := by decide
  have h3 : τ ≠ 1 := fun h => h1 (by rw [h, map_one])
  have h4 : τ * τ = 1 := e4.injective (by rw [map_mul, h2, map_one])
  rcases d τ h0 h3 h4 with h | h | h
  · exact ⟨1, one_mem _, by rw [s1_eq, ← map_one e4, ← map_inv, ← map_mul, ← map_mul, ← h]⟩
  · exact ⟨s 2, s2_mem, by rw [s1_eq, s2_eq, ← map_inv, ← map_mul, ← map_mul, ← h]⟩
  · exact ⟨s 1 * s 2, mul_mem s1_mem s2_mem, by rw [s1_eq, s2_eq, ← map_mul, ← map_inv, ← map_mul, ← map_mul, ← h]⟩

/-- an element of order three of `S3`, or its square, is `s_1 s_2` -/
theorem S3_three {t : W4} (ht : t ∈ S3) (h1 : t ≠ 1) (h2 : t * (t * t) = 1) : s 1 * s 2 = t ∨ s 1 * s 2 = t * t := by
  obtain ⟨τ, h0, rfl⟩ := S3_letters ht
  have d : ∀ τ : Equiv.Perm (Fin 4), τ 0 = 0 → τ ≠ 1 → τ * (τ * τ) = 1 → Equiv.swap 1 2 * Equiv.swap 2 3 = τ ∨ Equiv.swap 1 2 * Equiv.swap 2 3 = τ * τ := by decide
  have h3 : τ ≠ 1 := fun h => h1 (by rw [h, map_one])
  have h4 : τ * (τ * τ) = 1 := e4.injective (by rw [map_mul, map_mul, h2, map_one])
  rw [s1_eq, s2_eq, ← map_mul]
  rcases d τ h0 h3 h4 with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h, map_mul])

/-- **Example 2.1**, the numbers of the parking functions over `v = (s, s, s)` that the subgroups of `S_3` fix, for each subgroup, and the number for each transposition of the coordinates. -/
theorem example_subgroups {c : W4} (hc : NCCount.IsCoxeterElt W4 c) {s0 : ℂ} (hs : 3 * s0 ^ 4 = 1) :
    (∃ T' Φ, IsGoodMap (P6R95.cx W4) 5 T' ∧ IsDeformMap (HXP6R95Aux.e W4 c) 0 (om 1 4) Tex T' Φ) ∧
    ∀ T' Φ, IsGoodMap (P6R95.cx W4) 5 T' → IsDeformMap (HXP6R95Aux.e W4 c) 0 (om 1 4) Tex T' Φ →
      (∀ H : Subgroup W4, H ≤ S3 →
        (Nat.card H = 1 → {a | a ∈ LPark (HXP6R95Aux.e W4 c) 1 ∧ Φ a = ![s0, s0, s0] ∧ ∀ u ∈ H, Ract (HXP6R95Aux.e W4 u) a = a}.ncard = 4) ∧
        (Nat.card H = 2 → {a | a ∈ LPark (HXP6R95Aux.e W4 c) 1 ∧ Φ a = ![s0, s0, s0] ∧ ∀ u ∈ H, Ract (HXP6R95Aux.e W4 u) a = a}.ncard = 2) ∧
        (Nat.card H = 3 → {a | a ∈ LPark (HXP6R95Aux.e W4 c) 1 ∧ Φ a = ![s0, s0, s0] ∧ ∀ u ∈ H, Ract (HXP6R95Aux.e W4 u) a = a}.ncard = 1) ∧
        (Nat.card H = 6 → {a | a ∈ LPark (HXP6R95Aux.e W4 c) 1 ∧ Φ a = ![s0, s0, s0] ∧ ∀ u ∈ H, Ract (HXP6R95Aux.e W4 u) a = a}.ncard = 1)) ∧
      ∀ i j : Fin 3, i ≠ j → ∃! w : W4, (∀ x l, (C86.cM W4 w *ᵥ x) l = x (Equiv.swap i j l)) ∧
        {a | a ∈ LPark (HXP6R95Aux.e W4 c) 1 ∧ Φ a = ![s0, s0, s0] ∧ Ract (HXP6R95Aux.e W4 w) a = a}.ncard = 2 := by
  refine ⟨(example_marks hc hs).1, fun T' Φ hT' hΦ => ?_⟩
  obtain ⟨m1, m2, -⟩ := (example_marks hc hs).2 T' Φ hT' hΦ
  have m4 := example_four hc hs hT' hΦ
  obtain ⟨st, a0, q0, fx, -, -⟩ := example_triple hc hs hT' hΦ
  have cmp : ∀ (u u' : W4) (a : Set (P6R95.cx W4) × (Fin (0 + 2) → P6R95.cx W4)), Ract (HXP6R95Aux.e W4 u) (Ract (HXP6R95Aux.e W4 u') a) = Ract (HXP6R95Aux.e W4 (u * u')) a :=
    fun u u' a => by rw [Ract_comp, map_mul]
  have one : ∀ a : Set (P6R95.cx W4) × (Fin (0 + 2) → P6R95.cx W4), Ract (HXP6R95Aux.e W4 1) a = a := fun a => by rw [map_one, Ract_one]
  -- order two
  have two : ∀ t ∈ S3, t ≠ 1 → t * t = 1 → {a | a ∈ LPark (HXP6R95Aux.e W4 c) 1 ∧ Φ a = ![s0, s0, s0] ∧ Ract (HXP6R95Aux.e W4 t) a = a}.ncard = 2 := by
    intro t ht h1 h2
    obtain ⟨g, hg, rfl⟩ := S3_two ht h1 h2
    have inj : Function.Injective fun a : Set (P6R95.cx W4) × (Fin (0 + 2) → P6R95.cx W4) => Ract (HXP6R95Aux.e W4 g) a := fun a b h => by
      have h := congrArg (Ract (HXP6R95Aux.e W4 g⁻¹)) h
      simpa only [cmp, inv_mul_cancel, one] using h
    refine Eq.trans ?_ ((Set.ncard_image_of_injective _ inj).trans m1)
    congr 1
    ext a
    constructor
    · rintro ⟨a1, a2, a3⟩
      obtain ⟨b1, b2⟩ := st g⁻¹ (inv_mem hg) a ⟨a1, a2⟩
      refine ⟨Ract (HXP6R95Aux.e W4 g⁻¹) a, ⟨b1, b2, ?_⟩, by simp only [cmp, mul_inv_cancel, one]⟩
      have h := congrArg (Ract (HXP6R95Aux.e W4 g⁻¹)) a3
      rw [cmp] at h ⊢
      rwa [show g⁻¹ * (g * s 1 * g⁻¹) = s 1 * g⁻¹ by group] at h
    · rintro ⟨b, ⟨b1, b2, b3⟩, rfl⟩
      obtain ⟨d1, d2⟩ := st g hg b ⟨b1, b2⟩
      refine ⟨d1, d2, ?_⟩
      show Ract _ (Ract _ b) = Ract _ b
      rw [cmp, show g * s 1 * g⁻¹ * g = g * s 1 by group, ← cmp, b3]
  -- order divisible by three
  have three : ∀ H : Subgroup W4, H ≤ S3 → 3 ∣ Nat.card H → Nat.card H ≠ 0 →
      {a | a ∈ LPark (HXP6R95Aux.e W4 c) 1 ∧ Φ a = ![s0, s0, s0] ∧ ∀ u ∈ H, Ract (HXP6R95Aux.e W4 u) a = a}.ncard = 1 := by
    intro H hH h3 h0
    have : Finite H := Nat.finite_of_card_ne_zero h0
    obtain ⟨⟨t, tH⟩, ho⟩ := exists_prime_orderOf_dvd_card' 3 h3
    rw [Subgroup.orderOf_mk] at ho
    have t1 : t ≠ 1 := by rintro rfl; rw [orderOf_one] at ho; omega
    have t3 : t * (t * t) = 1 := by have := pow_orderOf_eq_one t; rwa [ho, pow_succ, pow_two, mul_assoc] at this
    have r : s 1 * s 2 ∈ H := by
      rcases S3_three (hH tH) t1 t3 with h | h <;> rw [h]
      exacts [tH, mul_mem tH tH]
    obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp m2
    have a0z : a0 ∈ ({z} : Set _) := by rw [← hz]; exact ⟨q0.1, q0.2, fx _ (mul_mem s1_mem s2_mem)⟩
    refine Set.ncard_eq_one.mpr ⟨z, Set.eq_singleton_iff_unique_mem.mpr ⟨?_, fun a ha => ?_⟩⟩
    · rw [← Set.mem_singleton_iff.mp a0z]; exact ⟨q0.1, q0.2, fun u hu => fx u (hH hu)⟩
    · have : a ∈ ({z} : Set _) := by rw [← hz]; exact ⟨ha.1, ha.2.1, ha.2.2 _ r⟩
      exact this
  refine ⟨fun H hH => ⟨fun h => ?_, fun h => ?_, fun h => three H hH (by rw [h]) (by rw [h]; norm_num), fun h => three H hH (by rw [h]; norm_num) (by rw [h]; norm_num)⟩, fun i j ij => ?_⟩
  · rw [Subgroup.card_eq_one] at h
    subst h
    refine Eq.trans ?_ m4; congr 1; ext a
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun u hu => by rw [Subgroup.mem_bot.mp hu, one]⟩⟩
  · have : Finite H := Nat.finite_of_card_ne_zero (by rw [h]; norm_num)
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨⟨t, tH⟩, ho⟩ := exists_prime_orderOf_dvd_card' (G := H) 2 (by rw [h])
    have hz : Subgroup.zpowers (⟨t, tH⟩ : H) = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, ho, h])
    rw [Subgroup.orderOf_mk] at ho
    have t1 : t ≠ 1 := by rintro rfl; rw [orderOf_one] at ho; omega
    have t2 : t * t = 1 := by have := pow_orderOf_eq_one t; rwa [ho, pow_two] at this
    refine Eq.trans ?_ (two t (hH tH) t1 t2)
    congr 1; ext a
    refine ⟨fun h => ⟨h.1, h.2.1, h.2.2 t tH⟩, fun h => ⟨h.1, h.2.1, fun u hu => ?_⟩⟩
    have hu' : (⟨u, hu⟩ : H) ∈ Subgroup.zpowers (⟨t, tH⟩ : H) := by rw [hz]; trivial
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hu'
    have hk : t ^ k = u := congrArg Subtype.val hk
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rw [← hk, _root_.zpow_mul, _root_.zpow_ofNat, pow_two, t2, _root_.one_zpow, one]
    · rw [← hk, _root_.zpow_add, _root_.zpow_mul, _root_.zpow_ofNat, pow_two, t2, _root_.one_zpow, one_mul, _root_.zpow_one]; exact h.2.2
  · obtain ⟨w, hw, a⟩ := lift (Equiv.swap i j)
    have w2 : w * w = 1 := cM_faithful fun x => funext fun l => by
      rw [cM_mul, ← mulVec_mulVec, a, a, Equiv.swap_apply_self, ← ss 1, cM_mul, ← mulVec_mulVec, vec3 x, a1, a1]
    have w1 : w ≠ 1 := by
      rintro rfl
      have h := a (Pi.single i 1) i
      rw [← ss 1, cM_mul, ← mulVec_mulVec, vec3 (Pi.single i 1), a1, a1, ← vec3, Equiv.swap_apply_left, Pi.single_eq_same, Pi.single_eq_of_ne ij.symm] at h
      exact one_ne_zero h
    exact ⟨w, ⟨a, two w hw w1 w2⟩, fun w' h => cM_faithful fun x => funext fun l => by rw [h.1, a]⟩

end StrongParking.ExampleS4
