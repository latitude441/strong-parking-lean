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
# Hand proof and fidelity statement

Place: the paper "The Strong Parking Conjecture for reflection groups".

=== PRINTED TEXT
Corollary 12.3:
Let $n = 2$ and $h \ge 3$, and let $k \ge 3$, or $k = 2$ and $h$ even. Let $\delta \in \{0,1\}$ be the parity of $(k-1)h$. The system $T$ at the end of the last proof has exactly
$$1 + kh\,\bigl(2 + (1+\delta)h\bigr)$$
fixed points.

=== HAND PROOF
A fixed point z not 0 satisfies a_2(z)(y^h - x^h) = 0. So it lies on one of the two axes or on a line y = eta x with eta^{(1+delta)h} = 1. On each of these 2 + (1+delta)h lines T(z) = lambda x^{kh} z (or lambda y^{kh} z) with lambda not 0: lambda = 2 on the axes, and |lambda| >= 4 - 2 on the other lines. So each line has exactly kh fixed points not 0.

=== STATEMENTS
* rank_two : for h >= 3 and k >= 3, or k = 2 and h even, there are e and delta with delta = (k-1)h mod 2 and 2e = 2 + (k-1-delta)h such that the map (T1, T2) is given by two homogeneous polynomials of degree kh+1, commutes with (x,y) -> (zeta x, zeta^{-1} y) for each zeta with zeta^h = 1 and with (x,y) -> (y,x), has only the zero 0, and has exactly 1 + kh(h + 2 + delta h) fixed points in C^2.

Differences. (1) The group is given by its generators in dihedral coordinates, as in the proof in the paper. (2) The number is written as h + 2 + delta h.

No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed statement.
* rank_two : SAME: the same map, the same h and k, the same number. For h = k = 3 the number is 46. The dihedral group appears only through its generators.
-/

set_option autoImplicit false

namespace StrongParking.NewRankTwo

open MvPolynomial

/-- the first coordinate: `a_1 x + a_2 y^(h-1)`, `a_1 = 2 (x^N + y^N)`, `a_2 = (x y)^e (x^h + y^h)^δ` -/
noncomputable def T1 (h N e δ : ℕ) (x y : ℂ) : ℂ := 2 * (x ^ N + y ^ N) * x + (x * y) ^ e * (x ^ h + y ^ h) ^ δ * y ^ (h - 1)
/-- the second coordinate: `a_1 y + a_2 x^(h-1)` -/
noncomputable def T2 (h N e δ : ℕ) (x y : ℂ) : ℂ := 2 * (x ^ N + y ^ N) * y + (x * y) ^ e * (x ^ h + y ^ h) ^ δ * x ^ (h - 1)

/-- the numbers `η` with `η^((δ+1) h) = 1` -/
noncomputable def E (h δ : ℕ) : Finset ℂ := Polynomial.nthRootsFinset ((δ + 1) * h) (1 : ℂ)

/-- the factor on the line `y = η x` -/
noncomputable def lam (h e δ : ℕ) (η : ℂ) : ℂ := 4 + η ^ e * (1 + η ^ h) ^ δ * η ^ (h - 1)

section
variable {h N e δ : ℕ} (hh : 3 ≤ h) (he : 1 ≤ e) (hδ : δ ≤ 1) (hN : N + 2 = 2 * e + δ * h + h) (hd : (δ + 1) * h ∣ N)
include hh he hδ hN hd

theorem N_pos : 0 < N := by omega

theorem mem_E {η : ℂ} : η ∈ E h δ ↔ η ^ ((δ + 1) * h) = 1 := Polynomial.mem_nthRootsFinset (by positivity) 1

theorem lam_ne {η : ℂ} (hη : η ∈ E h δ) : lam h e δ η ≠ 0 := by
  have h1 := (mem_E hh he hδ hN hd).mp hη
  have h2 : ‖η‖ = 1 := by
    have h3 := congrArg norm h1
    rw [norm_pow, norm_one] at h3
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by positivity)).mp h3
  intro h0
  have h3 : ‖η ^ e * (1 + η ^ h) ^ δ * η ^ (h - 1)‖ ≤ 2 := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, h2, one_pow, one_pow, one_mul, mul_one]
    have h4 : ‖1 + η ^ h‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one, norm_pow, h2, one_pow]; norm_num)
    interval_cases δ
    · simp
    · simpa using h4
  have h4 : ‖(4 : ℂ)‖ = ‖η ^ e * (1 + η ^ h) ^ δ * η ^ (h - 1)‖ := by
    rw [← norm_neg (η ^ e * _ * _)]; congr 1; exact eq_neg_of_add_eq_zero_left h0
  rw [← h4] at h3; norm_num at h3

theorem on_line {η : ℂ} (hη : η ∈ E h δ) (x : ℂ) : T1 h N e δ x (η * x) = lam h e δ η * x ^ (N + 1) ∧ T2 h N e δ x (η * x) = η * (lam h e δ η * x ^ (N + 1)) := by
  have h1 := (mem_E hh he hδ hN hd).mp hη
  have h2 : η ^ N = 1 := by obtain ⟨q, rfl⟩ := hd; rw [pow_mul, h1, one_pow]
  have h3 : η ^ h * (1 + η ^ h) ^ δ = (1 + η ^ h) ^ δ := by
    interval_cases δ
    · rw [zero_add, one_mul] at h1; rw [h1, one_mul]
    · have : (η ^ h - 1) * (1 + η ^ h) = 0 := by linear_combination (by rw [← pow_add, ← h1]; congr 1; ring : η ^ h * η ^ h = 1)
      rw [pow_one]; linear_combination this
  obtain ⟨g, rfl⟩ : ∃ g, h = g + 1 := ⟨h - 1, by omega⟩
  have h4 : x ^ (N + 1) = x ^ e * x ^ e * (x ^ (g + 1)) ^ δ * x ^ g := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]; congr 1; linarith
  have h5 : x ^ (g + 1) + (η * x) ^ (g + 1) = x ^ (g + 1) * (1 + η ^ (g + 1)) := by rw [mul_pow]; ring
  have h6 : (x * (η * x)) ^ e = η ^ e * (x ^ e * x ^ e) := by rw [mul_pow, mul_pow]; ring
  have h7 : 2 * (x ^ N + (η * x) ^ N) * x = 4 * x ^ (N + 1) := by rw [mul_pow, h2]; ring
  constructor
  · rw [T1, lam, h5, h6, h7, mul_pow (x ^ (g + 1)), Nat.add_sub_cancel, mul_pow η x g, add_mul 4, h4]; ring
  · have h8 : 2 * (x ^ N + (η * x) ^ N) * (η * x) = η * (4 * x ^ (N + 1)) := by rw [← h7]; ring
    rw [T2, lam, h5, h6, h8, mul_pow (x ^ (g + 1)), Nat.add_sub_cancel]
    have h9 : η * ((4 + η ^ e * (1 + η ^ (g + 1)) ^ δ * η ^ g) * x ^ (N + 1)) = η * (4 * x ^ (N + 1)) + η ^ e * (η ^ (g + 1) * (1 + η ^ (g + 1)) ^ δ) * x ^ (N + 1) := by rw [pow_succ η g]; ring
    rw [h9, h3, h4]; ring

theorem on_axis (x : ℂ) : (T1 h N e δ 0 x = 0 ∧ T2 h N e δ 0 x = 2 * x ^ (N + 1)) ∧ T1 h N e δ x 0 = 2 * x ^ (N + 1) ∧ T2 h N e δ x 0 = 0 := by
  have h1 : N ≠ 0 := (N_pos hh he hδ hN hd).ne'
  have h2 : e ≠ 0 := by omega
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [T1, T2, zero_mul, mul_zero, zero_pow h1, zero_pow h2, zero_add, add_zero] <;> ring

/-- the eigenlines: the two axes and the lines `y = η x` -/
theorem lines {x y : ℂ} (hxy : T1 h N e δ x y * y = T2 h N e δ x y * x) : x = 0 ∨ y = 0 ∨ ∃ η ∈ E h δ, y = η * x := by
  by_cases hx : x = 0
  · exact Or.inl hx
  by_cases hy : y = 0
  · exact Or.inr (Or.inl hy)
  refine Or.inr (Or.inr ⟨y / x, ?_, by field_simp⟩)
  rw [mem_E hh he hδ hN hd]
  obtain ⟨g, rfl⟩ : ∃ g, h = g + 1 := ⟨h - 1, by omega⟩
  have h1 : (x * y) ^ e * ((x ^ (g + 1) + y ^ (g + 1)) ^ δ * (y ^ (g + 1) - x ^ (g + 1))) = 0 := by
    simp only [T1, T2, Nat.add_sub_cancel] at hxy
    rw [pow_succ y g, pow_succ x g] at *; linear_combination hxy
  have h2 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (mul_ne_zero hx hy))
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hx)]
  interval_cases δ
  · rw [pow_zero, one_mul, sub_eq_zero] at h2; rw [zero_add, one_mul]; exact h2
  · rw [pow_one] at h2
    rw [show (1 + 1) * (g + 1) = (g + 1) + (g + 1) by ring, pow_add, pow_add]; linear_combination h2

/-- the `N`-th roots of `a` -/
noncomputable def Rt (N : ℕ) (a : ℂ) : Finset ℂ := (Polynomial.nthRoots N a).toFinset

omit hh he hδ hN hd in
theorem rt_mem (hN0 : 0 < N) {a x : ℂ} : x ∈ Rt N a ↔ x ^ N = a := by rw [Rt, Multiset.mem_toFinset, Polynomial.mem_nthRoots hN0]

omit hh he hδ hN hd in
theorem rt_card (hN0 : 0 < N) {a : ℂ} (ha : a ≠ 0) : (Rt N a).card = N := by
  have h1 := Complex.isPrimitiveRoot_exp N hN0.ne'
  rw [Rt, Multiset.toFinset_card_of_nodup (h1.nthRoots_nodup ha), h1.card_nthRoots, ite_eq_left (IsAlgClosed.exists_pow_nat_eq a hN0)]

/-- the number of the solutions of `T(x, y) = (x, y)` is `1 + N (h + 2 + δ h)` -/
theorem count : Set.ncard {z : ℂ × ℂ | T1 h N e δ z.1 z.2 = z.1 ∧ T2 h N e δ z.1 z.2 = z.2} = 1 + N * (h + 2 + δ * h) := by
  classical
  have hN0 := N_pos hh he hδ hN hd
  let A : Finset (ℂ × ℂ) := (Rt N 2⁻¹).image fun y => (0, y)
  let B : Finset (ℂ × ℂ) := (Rt N 2⁻¹).image fun x => (x, 0)
  let C : Finset (ℂ × ℂ) := ((E h δ).sigma fun η => Rt N (lam h e δ η)⁻¹).image fun p => (p.2, p.1 * p.2)
  have r0 : ∀ {a x : ℂ}, a ≠ 0 → x ∈ Rt N a → x ≠ 0 := fun ha hx h0 => ha (by rw [rt_mem hN0, h0, zero_pow hN0.ne'] at hx; exact hx.symm)
  have h2 : (2⁻¹ : ℂ) ≠ 0 := by norm_num
  have hA : A.card = N := by rw [Finset.card_image_of_injective _ fun a b h => congrArg Prod.snd h, rt_card hN0 h2]
  have hB : B.card = N := by rw [Finset.card_image_of_injective _ fun a b h => congrArg Prod.fst h, rt_card hN0 h2]
  have hC : C.card = (δ + 1) * h * N := by
    rw [Finset.card_image_of_injOn, Finset.card_sigma, Finset.sum_congr rfl fun η hη => rt_card hN0 (inv_ne_zero (lam_ne hh he hδ hN hd hη)), Finset.sum_const, smul_eq_mul]
    · congr 1
      exact (Complex.isPrimitiveRoot_exp ((δ + 1) * h) (by positivity)).card_nthRootsFinset
    · rintro ⟨η, x⟩ h3 ⟨η', x'⟩ h4 h5
      have h6 : x = x' := congrArg Prod.fst h5
      have h7 : η * x = η' * x' := congrArg Prod.snd h5
      have h3' := Finset.mem_sigma.mp (Finset.mem_coe.mp h3)
      subst h6
      have h8 := r0 (inv_ne_zero (lam_ne hh he hδ hN hd h3'.1)) h3'.2
      have h9 := mul_right_cancel₀ h8 h7
      subst h9; rfl
  have dAB : Disjoint A B := Finset.disjoint_left.mpr fun z h3 h4 => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h3
    obtain ⟨x, hx, h5⟩ := Finset.mem_image.mp h4
    exact r0 h2 hx (congrArg Prod.fst h5)
  have dABC : Disjoint (A ∪ B) C := Finset.disjoint_left.mpr fun z h3 h4 => by
    obtain ⟨⟨η, x⟩, hx, rfl⟩ := Finset.mem_image.mp h4
    have hx' := Finset.mem_sigma.mp hx
    have h5 := r0 (inv_ne_zero (lam_ne hh he hδ hN hd hx'.1)) hx'.2
    have h6 : η ≠ 0 := fun h0 => by
      have := (mem_E hh he hδ hN hd).mp hx'.1
      rw [h0, zero_pow (by positivity)] at this; exact zero_ne_one this
    rcases Finset.mem_union.mp h3 with h7 | h7
    · obtain ⟨y, -, h8⟩ := Finset.mem_image.mp h7
      exact h5 (congrArg Prod.fst h8).symm
    · obtain ⟨y, -, h8⟩ := Finset.mem_image.mp h7
      exact mul_ne_zero h6 h5 (congrArg Prod.snd h8).symm
  have d0 : (0 : ℂ × ℂ) ∉ A ∪ B ∪ C := fun h3 => by
    rcases Finset.mem_union.mp h3 with h4 | h4
    · rcases Finset.mem_union.mp h4 with h5 | h5
      · obtain ⟨y, hy, h6⟩ := Finset.mem_image.mp h5; exact r0 h2 hy (congrArg Prod.snd h6)
      · obtain ⟨y, hy, h6⟩ := Finset.mem_image.mp h5; exact r0 h2 hy (congrArg Prod.fst h6)
    · obtain ⟨⟨η, x⟩, hx, h6⟩ := Finset.mem_image.mp h4
      have hx' := Finset.mem_sigma.mp hx
      exact r0 (inv_ne_zero (lam_ne hh he hδ hN hd hx'.1)) hx'.2 (congrArg Prod.fst h6)
  have key : {z : ℂ × ℂ | T1 h N e δ z.1 z.2 = z.1 ∧ T2 h N e δ z.1 z.2 = z.2} = ↑(insert (0 : ℂ × ℂ) (A ∪ B ∪ C)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe]
    have pw : ∀ {a x : ℂ}, a ≠ 0 → x ≠ 0 → (a * x ^ (N + 1) = x ↔ x ^ N = a⁻¹) := fun {a x} ha hx => by
      rw [pow_succ]
      constructor
      · intro h3; field_simp; exact mul_right_cancel₀ hx (by linear_combination h3)
      · intro h3; rw [h3]; field_simp
    constructor
    · rintro ⟨h3, h4⟩
      rcases lines hh he hδ hN hd (x := x) (y := y) (by rw [h3, h4]; ring) with rfl | rfl | ⟨η, hη, rfl⟩
      · rw [((on_axis hh he hδ hN hd y).1).2] at h4
        by_cases hy : y = 0
        · left; rw [hy]; rfl
        · exact Or.inr (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, (rt_mem hN0).mpr ((pw two_ne_zero hy).mp h4), rfl⟩)))
      · rw [((on_axis hh he hδ hN hd x).2).1] at h3
        by_cases hx : x = 0
        · left; rw [hx]; rfl
        · exact Or.inr (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, (rt_mem hN0).mpr ((pw two_ne_zero hx).mp h3), rfl⟩)))
      · rw [(on_line hh he hδ hN hd hη x).1] at h3
        by_cases hx : x = 0
        · left; rw [hx, mul_zero]; rfl
        · exact Or.inr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨η, x⟩, Finset.mem_sigma.mpr ⟨hη, (rt_mem hN0).mpr ((pw (lam_ne hh he hδ hN hd hη) hx).mp h3)⟩, rfl⟩))
    · rintro (h3 | h3)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
        have h4 := on_axis hh he hδ hN hd 0
        exact ⟨h4.1.1, by rw [h4.1.2]; simp⟩
      · rcases Finset.mem_union.mp h3 with h4 | h4
        · rcases Finset.mem_union.mp h4 with h5 | h5
          · obtain ⟨y', hy, h6⟩ := Finset.mem_image.mp h5
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h6
            have h7 := on_axis hh he hδ hN hd y'
            exact ⟨h7.1.1, by rw [h7.1.2]; exact (pw two_ne_zero (r0 h2 hy)).mpr ((rt_mem hN0).mp hy)⟩
          · obtain ⟨y', hy, h6⟩ := Finset.mem_image.mp h5
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h6
            have h7 := on_axis hh he hδ hN hd y'
            exact ⟨by rw [h7.2.1]; exact (pw two_ne_zero (r0 h2 hy)).mpr ((rt_mem hN0).mp hy), h7.2.2⟩
        · obtain ⟨⟨η, x'⟩, hx, h6⟩ := Finset.mem_image.mp h4
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h6
          have hx' := Finset.mem_sigma.mp hx
          have h8 := lam_ne hh he hδ hN hd hx'.1
          have h9 := (pw h8 (r0 (inv_ne_zero h8) hx'.2)).mpr ((rt_mem hN0).mp hx'.2)
          have h7 := on_line hh he hδ hN hd hx'.1 x'
          exact ⟨by rw [h7.1]; exact h9, by rw [h7.2]; exact congrArg (η * ·) h9⟩
  rw [key, Set.ncard_coe_finset, Finset.card_insert_of_notMem d0, Finset.card_union_of_disjoint dABC, Finset.card_union_of_disjoint dAB, hA, hB, hC]
  ring

end

/-- **a system for each dihedral group**: `h ≥ 3`, and `k ≥ 3`, or `k = 2` and `h` even. Let `δ` be the parity of `(k-1) h` and `e = 1 + (k-1-δ) h / 2`. The map `T = (T1, T2)` is homogeneous of degree `kh + 1`, it commutes with
`(x, y) ↦ (ζ x, ζ⁻¹ y)`, `ζ^h = 1`, and with `(x, y) ↦ (y, x)`, its only zero is `0`, and it has exactly `1 + k h (h + 2 + δ h)` fixed points -/
theorem rank_two {h k : ℕ} (hh : 3 ≤ h) (hk : 3 ≤ k ∨ (k = 2 ∧ Even h)) : ∃ e δ : ℕ, δ = (k - 1) * h % 2 ∧ 2 * e = 2 + (k - 1 - δ) * h ∧
    (∃ P : Fin 2 → MvPolynomial (Fin 2) ℂ, (∀ i, (P i).IsHomogeneous (k * h + 1)) ∧ ∀ z, eval z (P 0) = T1 h (k * h) e δ (z 0) (z 1) ∧ eval z (P 1) = T2 h (k * h) e δ (z 0) (z 1)) ∧
    (∀ ζ : ℂ, ζ ^ h = 1 → ∀ x y, T1 h (k * h) e δ (ζ * x) (ζ⁻¹ * y) = ζ * T1 h (k * h) e δ x y ∧ T2 h (k * h) e δ (ζ * x) (ζ⁻¹ * y) = ζ⁻¹ * T2 h (k * h) e δ x y) ∧
    (∀ x y, T1 h (k * h) e δ y x = T2 h (k * h) e δ x y) ∧
    (∀ x y, T1 h (k * h) e δ x y = 0 → T2 h (k * h) e δ x y = 0 → x = 0 ∧ y = 0) ∧
    Set.ncard {z : ℂ × ℂ | T1 h (k * h) e δ z.1 z.2 = z.1 ∧ T2 h (k * h) e δ z.1 z.2 = z.2} = 1 + k * h * (h + 2 + δ * h) := by
  obtain ⟨δ, hδd⟩ : ∃ δ, δ = (k - 1) * h % 2 := ⟨_, rfl⟩
  have hδ : δ ≤ 1 := by omega
  have hk2 : 2 ≤ k := by omega
  have hδk : δ + 1 ≤ k := by omega
  have hev : Even ((k - 1 - δ) * h) := by
    rcases Nat.even_or_odd h with h1 | h1
    · exact h1.mul_left _
    · refine Even.mul_right ?_ h
      rcases Nat.even_or_odd (k - 1) with h2 | h2
      · have : δ = 0 := hδd.trans (Nat.even_iff.mp (h2.mul_right h))
        rw [this]; exact h2
      · have : δ = 1 := hδd.trans (Nat.odd_iff.mp (h2.mul h1))
        rw [this]; obtain ⟨q, hq⟩ := h2; exact ⟨q, by omega⟩
  obtain ⟨q, hq⟩ := hev
  have hN : k * h + 2 = 2 * (1 + q) + δ * h + h := by
    obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 + δ := ⟨k - 1 - δ, by omega⟩
    rw [show r + 1 + δ - 1 - δ = r by omega] at hq
    linear_combination hq
  have hd : (δ + 1) * h ∣ k * h := by
    refine Nat.mul_dvd_mul_right ?_ h
    rcases Nat.eq_zero_or_pos δ with h1 | h1
    · rw [h1]; exact one_dvd k
    · have h2 : δ = 1 := by omega
      have h3 : Odd ((k - 1) * h) := Nat.odd_iff.mpr (hδd.symm.trans h2)
      obtain ⟨r, hr⟩ := (Nat.odd_mul.mp h3).1
      rw [h2]; exact ⟨r + 1, by omega⟩
  have he : 1 ≤ 1 + q := by omega
  refine ⟨1 + q, δ, hδd, by rw [hq]; ring, ?_, fun ζ hζ x y => ?_, fun x y => ?_, fun x y h1 h2 => ?_, count hh he hδ hN hd⟩
  · let A : MvPolynomial (Fin 2) ℂ := C 2 * (X 0 ^ (k * h) + X 1 ^ (k * h))
    let B : MvPolynomial (Fin 2) ℂ := (X 0 * X 1) ^ (1 + q) * (X 0 ^ h + X 1 ^ h) ^ δ
    have hA : A.IsHomogeneous (k * h) := by
      have := (isHomogeneous_C (Fin 2) (2 : ℂ)).mul (((isHomogeneous_X ℂ (0 : Fin 2)).pow (k * h)).add (by simpa using (isHomogeneous_X ℂ (1 : Fin 2)).pow (k * h)))
      simpa using this
    have hB : B.IsHomogeneous (2 * (1 + q) + h * δ) := (((isHomogeneous_X ℂ (0 : Fin 2)).mul (isHomogeneous_X ℂ (1 : Fin 2))).pow (1 + q)).mul
      ((by simpa using ((isHomogeneous_X ℂ (0 : Fin 2)).pow h).add ((isHomogeneous_X ℂ (1 : Fin 2)).pow h) : (X 0 ^ h + X 1 ^ h : MvPolynomial (Fin 2) ℂ).IsHomogeneous h).pow δ)
    have hdeg : 2 * (1 + q) + h * δ + (h - 1) = k * h + 1 := by rw [mul_comm h δ]; omega
    have hX : ∀ i : Fin 2, (X i ^ (h - 1) : MvPolynomial (Fin 2) ℂ).IsHomogeneous (h - 1) := fun i => by simpa using (isHomogeneous_X ℂ i).pow (h - 1)
    refine ⟨![A * X 0 + B * X 1 ^ (h - 1), A * X 1 + B * X 0 ^ (h - 1)], fun i => ?_, fun z => ⟨?_, ?_⟩⟩
    · fin_cases i
      · exact (hA.mul (isHomogeneous_X ℂ 0)).add (hdeg ▸ hB.mul (hX 1))
      · exact (hA.mul (isHomogeneous_X ℂ 1)).add (hdeg ▸ hB.mul (hX 0))
    · simp [A, B, T1]
    · simp [A, B, T2]
  · have h0 : ζ ≠ 0 := fun h0 => by rw [h0, zero_pow (by omega)] at hζ; exact zero_ne_one hζ
    have h1 : ζ ^ (k * h) = 1 := by rw [mul_comm, pow_mul, hζ, one_pow]
    have h3 : ζ⁻¹ ^ (k * h) = 1 := by rw [inv_pow, h1, inv_one]
    have h4 : ζ⁻¹ ^ h = 1 := by rw [inv_pow, hζ, inv_one]
    have h5 : ζ⁻¹ ^ (h - 1) = ζ := by
      refine mul_right_cancel₀ (inv_ne_zero h0) ?_
      rw [← pow_succ, Nat.sub_add_cancel (by omega), h4, mul_inv_cancel₀ h0]
    have h6 : ζ ^ (h - 1) = ζ⁻¹ := by
      refine mul_right_cancel₀ h0 ?_
      rw [← pow_succ, Nat.sub_add_cancel (by omega), hζ, inv_mul_cancel₀ h0]
    have h7 : ζ * x * (ζ⁻¹ * y) = x * y := by field_simp
    refine ⟨?_, ?_⟩
    · rw [T1, T1, h7]; simp only [mul_pow _ _ (k * h), mul_pow _ _ h, mul_pow _ _ (h - 1), h1, h3, hζ, h4, h5]; ring
    · rw [T2, T2, h7]; simp only [mul_pow _ _ (k * h), mul_pow _ _ h, mul_pow _ _ (h - 1), h1, h3, hζ, h4, h6]; ring
  · rw [T1, T2, mul_comm y x, add_comm (y ^ (k * h)), add_comm (y ^ h)]
  · have hN0 := N_pos hh he hδ hN hd
    rcases lines hh he hδ hN hd (x := x) (y := y) (by rw [h1, h2]; ring) with rfl | rfl | ⟨η, hη, rfl⟩
    · rw [((on_axis hh he hδ hN hd y).1).2] at h2
      exact ⟨rfl, pow_eq_zero_iff (Nat.succ_ne_zero _) |>.mp ((mul_eq_zero.mp h2).resolve_left two_ne_zero)⟩
    · rw [((on_axis hh he hδ hN hd x).2).1] at h1
      exact ⟨pow_eq_zero_iff (Nat.succ_ne_zero _) |>.mp ((mul_eq_zero.mp h1).resolve_left two_ne_zero), rfl⟩
    · rw [(on_line hh he hδ hN hd hη x).1] at h1
      have h3 : x = 0 := pow_eq_zero_iff (Nat.succ_ne_zero _) |>.mp ((mul_eq_zero.mp h1).resolve_left (lam_ne hh he hδ hN hd hη))
      exact ⟨h3, by rw [h3, mul_zero]⟩

end StrongParking.NewRankTwo
