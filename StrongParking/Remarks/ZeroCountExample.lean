/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.ExampleS4
public import StrongParking.Remarks.OrbitMeanExample

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Example 2.1 after Proposition 9.4: the ten zeros of `G_X` and the sum 14 of their multiplicities

The paper "The Strong Parking Conjecture for reflection groups", the second paragraph after the proof of Proposition 9.4:

"We now count all zeros of `G_X` in this example. The 16 fixed points of multiplicity four form four `W`-orbits, and each of these contains exactly one point `(s,s,s)`. The other 61 fixed points are simple, also in every fixed space `Fix(w)` that
contains them, so their images are simple zeros of `G_X`. They form `1 + 2 + 3` orbits: the origin, two orbits of points with one coordinate different from 0, and three with two. So `G_X` has `1 + 2 + 3 + 4 = 10` distinct zeros. The last four have
multiplicity two and the others are simple, so the sum of the multiplicities is `1 + 2 + 3 + 4·2 = 14 = N_1`, as in Theorem 9.2 (2)."

* `sixteen_points` : the first two sentences on the 16 points.
* `simple_points` : the 61 points are simple, also in every fixed space.
* `simple_orbits` : the `1 + 2 + 3` orbits.
* `ten_zeros` : the simple zeros, the ten zeros, their multiplicities and the sum 14.

The four theorems together have the paragraph. The numbers 1, 2 and 3 in `ten_zeros` are numbers of zeros; that they are numbers of orbits is `simple_orbits`.

No published theorem is a hypothesis.
-/

set_option autoImplicit false

namespace StrongParking.ZeroCountExample

open MvPolynomial Module Matrix
open PLF1 PARKDEGEN ComplexParking PARKSTRONG
open StrongParking.ExampleS4 (sign_perm fixed_ne fixed_zero mults)
open StrongParking.OrbitMeanExample (tex_sys data_exist mean_formula)

local notation "W" => P6R95.cx W4
local notation "E" => HXP6R95Aux.e W4

/-- the invariants `x² + y² + z²`, `xyz`, `x⁴ + y⁴ + z⁴` of `W` -/
def inv3 (x : Fin 3 → ℂ) : ℂ × ℂ × ℂ := (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2, x 0 * x 1 * x 2, x 0 ^ 4 + x 1 ^ 4 + x 2 ^ 4)

theorem inv3_act (w : W) (x : Fin 3 → ℂ) : inv3 (ComplexParking.mat w *ᵥ x) = inv3 x := by
  obtain ⟨u, rfl⟩ := HXP6R95Aux.e_surj w
  obtain ⟨σ, ε, h1, h2, h3⟩ := shape u
  rw [mat_eq]
  have p2 : ∀ i, ε i ^ 2 = 1 := fun i => by rcases h1 i with h | h <;> rw [h] <;> norm_num
  have p4 : ∀ i, ε i ^ 4 = 1 := fun i => by rcases h1 i with h | h <;> rw [h] <;> norm_num
  have a : ∑ i, x (σ i) ^ 2 = ∑ i, x i ^ 2 := Equiv.sum_comp σ fun i => x i ^ 2
  have b : ∏ i, x (σ i) = ∏ i, x i := Equiv.prod_comp σ x
  have c : ∑ i, x (σ i) ^ 4 = ∑ i, x i ^ 4 := Equiv.sum_comp σ fun i => x i ^ 4
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at a c
  rw [Fin.prod_univ_three, Fin.prod_univ_three] at b
  rw [Fin.prod_univ_three] at h2
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [inv3, h3, mul_pow, p2, one_mul]; exact a
  · simp only [inv3, h3]; linear_combination (x (σ 0) * x (σ 1) * x (σ 2)) * h2 + b
  · simp only [inv3, h3, mul_pow, p4, one_mul]; exact c

theorem pair {a b c d : ℂ} (h1 : a + b = c + d) (h2 : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) : (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
  have h : (c - a) * (c - b) = 0 := by linear_combination (-c) * h1 + (a + b + c + d) / 2 * h1 - h2 / 2
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl ⟨by linear_combination h, by linear_combination -h - h1⟩
  · exact Or.inr ⟨by linear_combination h, by linear_combination -h - h1⟩

theorem perm3 {X Y : Fin 3 → ℂ} (h1 : X 0 + X 1 + X 2 = Y 0 + Y 1 + Y 2) (h2 : X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 = Y 0 ^ 2 + Y 1 ^ 2 + Y 2 ^ 2)
    (h3 : X 0 * X 1 * X 2 = Y 0 * Y 1 * Y 2) : ∃ σ : Equiv.Perm (Fin 3), ∀ i, Y i = X (σ i) := by
  have ex : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → ∃ σ : Equiv.Perm (Fin 3), σ 0 = a ∧ σ 1 = b ∧ σ 2 = c := by decide
  have fin : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → Y 0 = X a → X a + X b + X c = Y 0 + Y 1 + Y 2 → X a ^ 2 + X b ^ 2 + X c ^ 2 = Y 0 ^ 2 + Y 1 ^ 2 + Y 2 ^ 2 →
      ∃ σ : Equiv.Perm (Fin 3), ∀ i, Y i = X (σ i) := fun a b c n1 n2 n3 e g1 g2 => by
    rcases pair (a := X b) (b := X c) (c := Y 1) (d := Y 2) (by linear_combination g1 + e) (by linear_combination g2 + (Y 0 + X a) * e) with ⟨u, v⟩ | ⟨u, v⟩
    · obtain ⟨σ, s0, s1, s2⟩ := ex a b c n1 n2 n3
      exact ⟨σ, all3 (by rw [s0, e]) (by rw [s1, u]) (by rw [s2, v])⟩
    · obtain ⟨σ, s0, s1, s2⟩ := ex a c b n2 n1 n3.symm
      exact ⟨σ, all3 (by rw [s0, e]) (by rw [s1, u]) (by rw [s2, v])⟩
  have h : (Y 0 - X 0) * ((Y 0 - X 1) * (Y 0 - X 2)) = 0 := by
    linear_combination (-(Y 0) ^ 2) * h1 + Y 0 * ((X 0 + X 1 + X 2 + Y 0 + Y 1 + Y 2) / 2) * h1 - Y 0 / 2 * h2 - h3
  rcases mul_eq_zero.mp h with h | h
  · exact fin 0 1 2 (by decide) (by decide) (by decide) (sub_eq_zero.mp h) h1 h2
  · rcases mul_eq_zero.mp h with h | h
    · exact fin 1 0 2 (by decide) (by decide) (by decide) (sub_eq_zero.mp h) (by linear_combination h1) (by linear_combination h2)
    · exact fin 2 0 1 (by decide) (by decide) (by decide) (sub_eq_zero.mp h) (by linear_combination h1) (by linear_combination h2)

/-- the three invariants separate the orbits of `W` -/
theorem orbit_iff (x y : Fin 3 → ℂ) : (∃ w : W, y = ComplexParking.mat w *ᵥ x) ↔ inv3 x = inv3 y := by
  constructor
  · rintro ⟨w, rfl⟩; exact (inv3_act w x).symm
  intro h
  have h1 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := congrArg Prod.fst h
  have h2 : x 0 * x 1 * x 2 = y 0 * y 1 * y 2 := congrArg (fun p => p.2.1) h
  have h3 : x 0 ^ 4 + x 1 ^ 4 + x 2 ^ 4 = y 0 ^ 4 + y 1 ^ 4 + y 2 ^ 4 := congrArg (fun p => p.2.2) h
  obtain ⟨σ, hσ⟩ := perm3 (X := fun i => x i ^ 2) (Y := fun i => y i ^ 2) h1 (by linear_combination h3) (by linear_combination (x 0 * x 1 * x 2 + y 0 * y 1 * y 2) * h2)
  have key : ∀ i, ∃ e : ℂ, (e = 1 ∨ e = -1) ∧ y i = e * x (σ i) := fun i => by
    rcases sq_cases (hσ i) with h | h
    · exact ⟨1, Or.inl rfl, by rw [h, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
  choose ε h4 h5 using key
  have fin : ∀ ε : Fin 3 → ℂ, (∀ i, ε i = 1 ∨ ε i = -1) → ∏ i, ε i = 1 → (∀ i, y i = ε i * x (σ i)) → ∃ w : W, y = ComplexParking.mat w *ᵥ x := fun ε a b c => by
    obtain ⟨w, hw⟩ := sign_perm (σ := σ) a b
    exact ⟨E w, funext fun i => by rw [mat_eq, hw, c]⟩
  have hp : ∏ i, ε i = 1 ∨ ∏ i, ε i = -1 := by
    rw [Fin.prod_univ_three]
    rcases h4 0 with a | a <;> rcases h4 1 with b | b <;> rcases h4 2 with c | c <;> rw [a, b, c] <;> norm_num
  by_cases h0 : ∃ j, x j = 0
  · obtain ⟨j, hj⟩ := h0
    refine fin (fun i => ε i * if i = σ.symm j then ∏ k, ε k else 1) (fun i => ?_) ?_ fun i => ?_
    · split_ifs
      · rcases h4 i with a | a <;> rcases hp with b | b <;> rw [a, b] <;> norm_num
      · rw [mul_one]; exact h4 i
    · rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ (σ.symm j) fun _ => ∏ k, ε k, ite_eq_left (Finset.mem_univ _)]
      rcases hp with b | b <;> rw [b] <;> norm_num
    · split_ifs with e
      · rw [h5, e, Equiv.apply_symm_apply, hj, mul_zero, mul_zero]
      · rw [mul_one]; exact h5 i
  · refine fin ε h4 ?_ h5
    have hx : x 0 * x 1 * x 2 ≠ 0 := mul_ne_zero (mul_ne_zero (fun h => h0 ⟨0, h⟩) fun h => h0 ⟨1, h⟩) fun h => h0 ⟨2, h⟩
    have b : ∏ i, x (σ i) = ∏ i, x i := Equiv.prod_comp σ x
    rw [Fin.prod_univ_three, Fin.prod_univ_three] at b
    rw [Fin.prod_univ_three]
    refine mul_right_cancel₀ hx ?_
    rw [h5 0, h5 1, h5 2] at h2
    linear_combination -h2 - ε 0 * ε 1 * ε 2 * b

/-- the orbit of `x` under `W` -/
def orb (x : Fin 3 → ℂ) : Set (Fin 3 → ℂ) := {y | ∃ w : W, y = ComplexParking.mat w *ᵥ x}

theorem orb_iff (x y : Fin 3 → ℂ) : orb x = orb y ↔ inv3 x = inv3 y := by
  constructor
  · intro h
    have : y ∈ orb x := by rw [h]; exact (orbit_iff y y).mpr rfl
    exact (orbit_iff x y).mp this
  · intro h; ext z
    exact (orbit_iff x z).trans ((by rw [h] : inv3 x = inv3 z ↔ inv3 y = inv3 z).trans (orbit_iff y z).symm)

/-- the set of the `W`-orbits of the points of `P` -/
def Orb (P : Set (Fin 3 → ℂ)) : Set (Set (Fin 3 → ℂ)) := {O | ∃ x ∈ P, O = {y | ∃ w : W, y = ComplexParking.mat w *ᵥ x}}

theorem Orb_ncard (P : Set (Fin 3 → ℂ)) : (Orb P).ncard = (inv3 '' P).ncard := by
  rw [← LocalMultiplicity.ncard_img orb inv3 fun a _ b _ => orb_iff a b]
  congr 1; ext O
  exact ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, e.symm⟩, fun ⟨x, hx, e⟩ => ⟨x, hx, e.symm⟩⟩

/-- the fixed points without a coordinate 0; with exactly one coordinate different from 0; with exactly two -/
def P3 : Set (Fin 3 → ℂ) := {x | x ∈ VT Tex ∧ ∀ i, x i ≠ 0}
def P1 : Set (Fin 3 → ℂ) := {x | x ∈ VT Tex ∧ ∃! i, x i ≠ 0}
def P2 : Set (Fin 3 → ℂ) := {x | x ∈ VT Tex ∧ ∃! i, x i = 0}

theorem roots_four : {s : ℂ | 3 * s ^ 4 = 1}.ncard = 4 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (1 / 3 : ℂ) (n := 4) (by norm_num)
  have r0 : r ≠ 0 := by rintro rfl; norm_num at hr
  have e : {s : ℂ | 3 * s ^ 4 = 1} = (fun p => r * val p) '' {p : Fin 5 | p ≠ 0} := by
    ext s; constructor
    · intro hs
      have hs : 3 * s ^ 4 = 1 := hs
      have h : (s / r) ^ 4 = 1 := by rw [div_pow, hr]; linear_combination hs
      obtain ⟨p, hp⟩ := (val_iff _).mp (Or.inr h)
      refine ⟨p, fun h0 => ?_, ?_⟩
      · rw [(val_ne p).mpr h0] at hp; rw [← hp] at h; norm_num at h
      · change r * val p = s; rw [hp, mul_div_cancel₀ _ r0]
    · rintro ⟨p, hp, rfl⟩
      have h := ((val_iff (val p)).mpr ⟨p, rfl⟩).resolve_left fun h => hp ((val_ne p).mp h)
      change 3 * (r * val p) ^ 4 = 1
      rw [mul_pow, h, hr]; norm_num
  rw [e, Set.ncard_image_of_injective _ fun p q h => val_inj (mul_left_cancel₀ r0 h), Set.ncard_eq_toFinset_card']
  decide

theorem diag_mem {s : ℂ} (hs : 3 * s ^ 4 = 1) : ![s, s, s] ∈ P3 := by
  have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have h : ∀ i, (![s, s, s] : Fin 3 → ℂ) i ≠ 0 := all3 h0 h0 h0
  exact ⟨(fixed_ne h).mpr ⟨hs, rfl, rfl⟩, h⟩

theorem inv3_diag (s : ℂ) : inv3 ![s, s, s] = (s ^ 2 + s ^ 2 + s ^ 2, s * s * s, s ^ 4 + s ^ 4 + s ^ 4) := rfl

theorem diag_inj {s t : ℂ} (hs : s ≠ 0) (h : inv3 ![s, s, s] = inv3 ![t, t, t]) : s = t := by
  rw [inv3_diag, inv3_diag] at h
  have h2 : s * s * s = t * t * t := congrArg (fun p => p.2.1) h
  have h3 : s ^ 4 + s ^ 4 + s ^ 4 = t ^ 4 + t ^ 4 + t ^ 4 := congrArg (fun p => p.2.2) h
  exact mul_right_cancel₀ (pow_ne_zero 3 hs) (by linear_combination h3 / 3 - t * h2)

theorem to_diag {x : Fin 3 → ℂ} (hx : x ∈ P3) : ∃ s : ℂ, 3 * s ^ 4 = 1 ∧ inv3 x = inv3 ![s, s, s] := by
  obtain ⟨a, b, c⟩ := (fixed_ne hx.2).mp hx.1
  have e : (3 * x 0 ^ 3 * x 1 * x 2) ^ 2 = x 0 ^ 2 := by
    rw [show (3 * x 0 ^ 3 * x 1 * x 2) ^ 2 = 9 * x 0 ^ 6 * x 1 ^ 2 * x 2 ^ 2 by ring, b, c]
    linear_combination x 0 ^ 2 * (3 * x 0 ^ 4 + 1) * a
  generalize hs : 3 * x 0 ^ 3 * x 1 * x 2 = s at e
  have h4 : s ^ 4 = x 0 ^ 4 := by linear_combination (s ^ 2 + x 0 ^ 2) * e
  refine ⟨s, by rw [h4, a], ?_⟩
  rw [inv3_diag]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = s ^ 2 + s ^ 2 + s ^ 2; rw [b, c, e]
  · change x 0 * x 1 * x 2 = s * s * s
    linear_combination -(x 0 * x 1 * x 2) * a + x 0 ^ 2 * hs - s * e
  · change x 0 ^ 4 + x 1 ^ 4 + x 2 ^ 4 = s ^ 4 + s ^ 4 + s ^ 4
    linear_combination (x 1 ^ 2 + x 0 ^ 2) * b + (x 2 ^ 2 + x 0 ^ 2) * c - 3 * h4

theorem n3 : (inv3 '' P3).ncard = 4 := by
  have e : inv3 '' P3 = (fun s : ℂ => inv3 ![s, s, s]) '' {s : ℂ | 3 * s ^ 4 = 1} := by
    ext q; constructor
    · rintro ⟨x, hx, rfl⟩; obtain ⟨s, hs, h⟩ := to_diag hx; exact ⟨s, hs, h.symm⟩
    · rintro ⟨s, hs, rfl⟩; exact ⟨_, diag_mem hs, rfl⟩
  rw [e, Set.InjOn.ncard_image, roots_four]
  intro s hs t _ h
  exact diag_inj (by rintro rfl; have hs : 3 * (0 : ℂ) ^ 4 = 1 := hs; norm_num at hs) h

theorem sq_pm {z : ℂ} (h : z ^ 4 = 1) : z ^ 2 = 1 ∨ z ^ 2 = -1 := by
  have : (z ^ 2 - 1) * (z ^ 2 + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl (by linear_combination h)
  · exact Or.inr (by linear_combination h)

theorem im1 : inv3 '' P1 = {(1, 0, 1), (-1, 0, 1)} := by
  ext q; constructor
  · rintro ⟨x, ⟨hx, i, hi, hu⟩, rfl⟩
    have hz : ∀ j, j ≠ i → x j = 0 := fun j hj => by by_contra h; exact hj (hu j h)
    have h : ∃ z : ℂ, z ^ 4 = 1 ∧ inv3 x = (z ^ 2, 0, 1) := by
      have h0 : ∃ j, x j = 0 := by
        by_contra h; push Not at h; exact absurd ((hu 0 (h 0)).trans (hu 1 (h 1)).symm) (by decide)
      have h4 := ((fixed_zero h0).mp hx i).resolve_left hi
      refine ⟨x i, h4, ?_⟩
      fin_cases i
      · have a := hz 1 (by decide); have b := hz 2 (by decide)
        have h4 : x 0 ^ 4 = 1 := h4
        simp [inv3, a, b, h4]
      · have a := hz 0 (by decide); have b := hz 2 (by decide)
        have h4 : x 1 ^ 4 = 1 := h4
        simp [inv3, a, b, h4]
      · have a := hz 0 (by decide); have b := hz 1 (by decide)
        have h4 : x 2 ^ 4 = 1 := h4
        simp [inv3, a, b, h4]
    obtain ⟨z, hz, e⟩ := h
    rw [e]
    rcases sq_pm hz with h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr rfl
  · have mem : ∀ z : ℂ, z ^ 4 = 1 → (z ^ 2, 0, 1) ∈ inv3 '' P1 := fun z hz => by
      have z0 : z ≠ 0 := by rintro rfl; norm_num at hz
      refine ⟨![0, 0, z], ⟨(fixed_zero ⟨0, rfl⟩).mpr (all3 (Or.inl rfl) (Or.inl rfl) (Or.inr hz)), 2, z0, all3 (fun h => absurd rfl h) (fun h => absurd rfl h) fun _ => rfl⟩, ?_⟩
      simp [inv3, hz]
    rintro (rfl | rfl)
    · have := mem 1 (by norm_num); rwa [one_pow] at this
    · have := mem Complex.I Complex.I_pow_four; rwa [Complex.I_sq] at this

theorem im2 : inv3 '' P2 = {(2, 0, 2), (0, 0, 2), (-2, 0, 2)} := by
  ext q; constructor
  · rintro ⟨x, ⟨hx, i, hi, hu⟩, rfl⟩
    have h4 : ∀ j, j ≠ i → x j ^ 4 = 1 := fun j hj => ((fixed_zero ⟨i, hi⟩).mp hx j).resolve_left fun h => hj (hu j h)
    have h : ∃ y z : ℂ, y ^ 4 = 1 ∧ z ^ 4 = 1 ∧ inv3 x = (y ^ 2 + z ^ 2, 0, 2) := by
      fin_cases i
      · have a := h4 1 (by decide); have b := h4 2 (by decide); have hi : x 0 = 0 := hi
        exact ⟨x 1, x 2, a, b, by simp [inv3, a, b, hi]; norm_num⟩
      · have a := h4 0 (by decide); have b := h4 2 (by decide); have hi : x 1 = 0 := hi
        exact ⟨x 0, x 2, a, b, by simp [inv3, a, b, hi]; norm_num⟩
      · have a := h4 0 (by decide); have b := h4 1 (by decide); have hi : x 2 = 0 := hi
        exact ⟨x 0, x 1, a, b, by simp [inv3, a, b, hi]; norm_num⟩
    obtain ⟨y, z, hy, hz, e⟩ := h
    rw [e]
    rcases sq_pm hy with a | a <;> rcases sq_pm hz with b | b <;> rw [a, b] <;> norm_num
  · have mem : ∀ y z : ℂ, y ^ 4 = 1 → z ^ 4 = 1 → (y ^ 2 + z ^ 2, 0, 2) ∈ inv3 '' P2 := fun y z hy hz => by
      have y0 : y ≠ 0 := by rintro rfl; norm_num at hy
      have z0 : z ≠ 0 := by rintro rfl; norm_num at hz
      refine ⟨![0, y, z], ⟨(fixed_zero ⟨0, rfl⟩).mpr (all3 (Or.inl rfl) (Or.inr hy) (Or.inr hz)), 0, rfl, all3 (fun _ => rfl) (fun h => absurd h y0) fun h => absurd h z0⟩, ?_⟩
      simp [inv3, hy, hz]; norm_num
    rintro (rfl | rfl | rfl)
    · have := mem 1 1 (by norm_num) (by norm_num); norm_num at this; exact this
    · have := mem 1 Complex.I (by norm_num) Complex.I_pow_four; rw [Complex.I_sq] at this; norm_num at this; exact this
    · have := mem Complex.I Complex.I Complex.I_pow_four Complex.I_pow_four; rw [Complex.I_sq] at this; norm_num at this; exact this

theorem n1 : (inv3 '' P1).ncard = 2 := by
  rw [im1]; exact Set.ncard_pair fun h => by have := congrArg Prod.fst h; norm_num at this

theorem n2 : (inv3 '' P2).ncard = 3 := by
  rw [im2, Set.ncard_eq_three]
  refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;> intro h <;> have := congrArg Prod.fst h <;> norm_num at this

theorem im0 : inv3 '' {0} = {(0, 0, 0)} := by rw [Set.image_singleton]; simp [inv3]

/-- the points with a coordinate 0 -/
theorem split_zero : {x | x ∈ VT Tex ∧ ∃ i, x i = 0} = {0} ∪ P1 ∪ P2 := by
  ext x; constructor
  · rintro ⟨hx, i, hi⟩
    have key : ∀ p : Fin 3 → Prop, (∃ i, p i) → (∀ i, p i) ∨ (∃! i, ¬ p i) ∨ ∃! i, p i := by
      intro p ⟨i, hi⟩
      by_cases p0 : p 0 <;> by_cases p1 : p 1 <;> by_cases p2 : p 2
      · exact Or.inl (all3 p0 p1 p2)
      · exact Or.inr (Or.inl ⟨2, p2, all3 (fun h => absurd p0 h) (fun h => absurd p1 h) fun _ => rfl⟩)
      · exact Or.inr (Or.inl ⟨1, p1, all3 (fun h => absurd p0 h) (fun _ => rfl) fun h => absurd p2 h⟩)
      · exact Or.inr (Or.inr ⟨0, p0, all3 (fun _ => rfl) (fun h => absurd h p1) fun h => absurd h p2⟩)
      · exact Or.inr (Or.inl ⟨0, p0, all3 (fun _ => rfl) (fun h => absurd p1 h) fun h => absurd p2 h⟩)
      · exact Or.inr (Or.inr ⟨1, p1, all3 (fun h => absurd h p0) (fun _ => rfl) fun h => absurd h p2⟩)
      · exact Or.inr (Or.inr ⟨2, p2, all3 (fun h => absurd h p0) (fun h => absurd h p1) fun _ => rfl⟩)
      · exact absurd hi (all3 (P := fun i => ¬ p i) p0 p1 p2 i)
    rcases key (fun i => x i = 0) ⟨i, hi⟩ with h | h | h
    · exact Or.inl (Or.inl (funext h))
    · exact Or.inl (Or.inr ⟨hx, h⟩)
    · exact Or.inr ⟨hx, h⟩
  · rintro ((rfl | ⟨hx, i, hi, hu⟩) | ⟨hx, i, hi, -⟩)
    · exact ⟨(fixed_zero ⟨0, rfl⟩).mpr fun _ => Or.inl rfl, 0, rfl⟩
    · refine ⟨hx, ?_⟩
      by_contra h; push Not at h; exact absurd ((hu 0 (h 0)).trans (hu 1 (h 1)).symm) (by decide)
    · exact ⟨hx, i, hi⟩

theorem n_zero : (inv3 '' {x | x ∈ VT Tex ∧ ∃ i, x i = 0}).ncard = 6 := by
  have f1 : (inv3 '' P1).Finite := Set.finite_of_ncard_pos (by rw [n1]; norm_num)
  have f2 : (inv3 '' P2).Finite := Set.finite_of_ncard_pos (by rw [n2]; norm_num)
  have f0 : (inv3 '' {0}).Finite := (Set.finite_singleton _).image _
  rw [split_zero, Set.image_union, Set.image_union, Set.ncard_union_eq _ (f0.union f1) f2, Set.ncard_union_eq _ f0 f1, n1, n2, im0, Set.ncard_singleton]
  · rw [im0, im1, Set.disjoint_left]
    rintro q rfl (h | h) <;> have := congrArg (fun p => p.2.2) h <;> norm_num at this
  · rw [im0, im1, im2, Set.disjoint_left]
    rintro q (rfl | rfl | rfl) (h | h | h) <;> have := congrArg (fun p => p.2.2) h <;> norm_num at this

theorem exists_s : ∃ s : ℂ, 3 * s ^ 4 = 1 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (1 / 3 : ℂ) (show 0 < 4 by norm_num)
  exact ⟨z, by rw [hz]; norm_num⟩

/-- **"The 16 fixed points of multiplicity four form four `W`-orbits, and each of these contains exactly one point `(s,s,s)`."** The set of the fixed points of `Tex` of multiplicity 4
has 16 elements, the set of their `W`-orbits has 4 elements, and in each of these orbits there is exactly one vector of the form `(s, s, s)`.

Hand proof. The points of multiplicity 4 are the 16 points `(s, ±s, ±s)` with `3 s^4 = 1` (Example 2.1). The polynomials `x² + y² + z²`, `xyz` and `x⁴ + y⁴ + z⁴` are invariant and separate the orbits of `W` (`orbit_iff`): if they agree at two points, then
the squares of the coordinates agree up to a permutation, so the points differ by a permutation and signs; the product of the signs is 1 if `xyz ≠ 0`, and if a coordinate is 0, its sign can be changed. For `x` with `3 x_0^4 = 1` and `x_1² = x_2² = x_0²` put
`s = 3 x_0³ x_1 x_2`. Then `s² = x_0²` and `s³ = x_0 x_1 x_2`, so `(s, s, s)` is in the orbit of `x`. The invariants of `(s, s, s)` give `s³` and `s⁴`, and so `s`. So the orbits correspond to the four solutions of `3 s^4 = 1`.

Fidelity. `W` is the complex group `cx W4` of the permutations and even sign changes, `VT Tex` is the set of the fixed points, `mult Tex x` is the dimension of the local ring of `Tex - id` at `x`, and the orbit of `x` is `{w x : w in W}`. The equation `3 s^4 = 1` is
not in the statement; it follows, as the point is a fixed point without a coordinate 0. No difference from the printed sentence. No published theorem is a hypothesis. -/
theorem sixteen_points :
    {x | x ∈ VT Tex ∧ PARKDEGEN.mult Tex x = 4}.ncard = 16 ∧
    {O | ∃ x ∈ {x | x ∈ VT Tex ∧ PARKDEGEN.mult Tex x = 4}, O = {y | ∃ w : W, y = ComplexParking.mat w *ᵥ x}}.ncard = 4 ∧
    ∀ O ∈ {O | ∃ x ∈ {x | x ∈ VT Tex ∧ PARKDEGEN.mult Tex x = 4}, O = {y | ∃ w : W, y = ComplexParking.mat w *ᵥ x}}, ∃! v, v ∈ O ∧ ∃ s : ℂ, v = ![s, s, s] := by
  have e : {x | x ∈ VT Tex ∧ PARKDEGEN.mult Tex x = 4} = P3 := by
    ext x; refine and_congr_right fun hx => ⟨fun h i hi => ?_, (mults hx).2⟩
    have := (mults hx).1 ⟨i, hi⟩; omega
  rw [e]
  refine ⟨ExampleS4.example_rank_three.2.2.2.2.2.2.2.2.2.2.2.2.1, (Orb_ncard P3).trans n3, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨s, hs, h⟩ := to_diag hx
  have s0 : s ≠ 0 := by rintro rfl; norm_num at hs
  refine ⟨![s, s, s], ⟨(orbit_iff x _).mpr h, s, rfl⟩, ?_⟩
  rintro _ ⟨hv, t, rfl⟩
  rw [diag_inj s0 (h.symm.trans ((orbit_iff x _).mp hv))]

/-- the fibre of a limit map over a simple point -/
theorem fibre_one {c : W4} (hc : NCCount.IsCoxeterElt W4 c) {T' : Fin 3 → MvPolynomial (Fin 3) ℂ} {Φ} (hT' : IsGoodMap W 5 T') (hΦ : IsDeformMap (E c) 0 (om 1 4) Tex T' Φ)
    {x : Fin 3 → ℂ} (hx : x ∈ VT Tex) (h0 : ∃ i, x i = 0) : ∃ a0, {a | a ∈ LPark (E c) 1 ∧ Φ a = x} = {a0} ∧ ∀ w : W, ComplexParking.mat w *ᵥ x = x → Ract w a0 = a0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := real_setup finIrr hc 0
  rw [ord_cox hc] at h2 h3 h4 h5
  obtain ⟨-, -, p3, -, p5⟩ := deform_props h1 h2 h3 h4 h5 (T := Tex) (T' := T') (Φ := Φ) Tex_sys hT' hΦ
  obtain ⟨a0, ha⟩ := Set.ncard_eq_one.mp ((p5 x hx).trans ((mults hx).1 h0))
  have m0 : a0 ∈ {a | a ∈ LPark (E c) (0 + 1) ∧ Φ a = x} := by rw [ha]; rfl
  refine ⟨a0, ha, fun w hw => ?_⟩
  have : Ract w a0 ∈ {a | a ∈ LPark (E c) (0 + 1) ∧ Φ a = x} := ⟨LPark_stable h1 h2 h3 h4 h5 (some w) a0 m0.1, by rw [p3 w a0 m0.1, m0.2, hw]⟩
  rw [ha] at this; exact this

/-- **"The other 61 fixed points are simple, also in every fixed space `Fix(w)` that contains them."** There are 61 fixed points of multiplicity not 4. Each has the multiplicity 1, and for each `w` in `W` with
`w x = x` and all linear coordinates `B`, `A` of `Fix(w)` the multiplicity of `x` for the restriction of `Tex` to `Fix(w)` is 1.

Hand proof. The 61 points are the fixed points with a coordinate 0, and they have the multiplicity 1 (Example 2.1). Let `Φ` be a limit map from the parking functions to the fixed points. The fibre over `x` has `mult(x) = 1` element `a`. If `w x = x`, then `w a` is in the
same fibre, so `w a = a`. By Corollary 8.9 (`fix_mark`) the multiplicity of `x` in `Fix(w)` is the number of the elements of the fibre that `w` fixes, and this is 1.

Fidelity. "Simple" is stated as multiplicity 1. "The other" points are the fixed points of multiplicity different from 4. `mult (resT B A Tex) (A x)` is the multiplicity of `x` for `T` restricted to `Fix(w)` in the coordinates `B`, `A`. The words "so their images are
simple zeros of `G_X`" are in `ten_zeros`. The print has no coordinates; the statement holds for all linear coordinates of `Fix(w)`, and that each linear subspace has such coordinates is `PLF1.exists_coord`. No other
difference from the print. No published theorem is a hypothesis. -/
theorem simple_points :
    {x | x ∈ VT Tex ∧ PARKDEGEN.mult Tex x ≠ 4}.ncard = 61 ∧
    ∀ x ∈ {x | x ∈ VT Tex ∧ PARKDEGEN.mult Tex x ≠ 4}, PARKDEGEN.mult Tex x = 1 ∧
      ∀ w : W, x ∈ Printed.FixW w → ∀ (r : ℕ) (B : Matrix (Fin 3) (Fin r) ℂ) (A : Matrix (Fin r) (Fin 3) ℂ), PLF1.IsCoord (Printed.FixW w) B A →
        PARKDEGEN.mult (PLF1.resT B A Tex) (A *ᵥ x) = 1 := by
  have e : {x | x ∈ VT Tex ∧ PARKDEGEN.mult Tex x ≠ 4} = {x | x ∈ VT Tex ∧ ∃ i, x i = 0} := by
    ext x; refine and_congr_right fun hx => ⟨fun h => ?_, fun h => ?_⟩
    · by_contra h0; push Not at h0; exact h ((mults hx).2 h0)
    · rw [(mults hx).1 h]; norm_num
  rw [e]
  refine ⟨ExampleS4.example_rank_three.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fun x hx => ⟨(mults hx.1).1 hx.2, fun w hw r B A hBA => ?_⟩⟩
  have hc : NCCount.IsCoxeterElt W4 c4 := isCox
  obtain ⟨s, hs⟩ := exists_s
  obtain ⟨T', Φ, hT', hΦ⟩ := (example_marks hc hs).1
  obtain ⟨f, d, θ, ds, last, M0, M1, Y, G, S, -⟩ := data_exist
  obtain ⟨-, h2, -, h4, h5⟩ := real_setup finIrr hc 0
  rw [ord_cox hc] at h2 h4 h5
  have hw' : ComplexParking.mat w *ᵥ x = x := Printed.mem_FixW.mp hw
  rw [← LocalMultiplicity.fix_mark S (m := 0) tex_sys h4 h5 hT' hΦ hx.1 hw' hBA]
  obtain ⟨a0, ha, hf⟩ := fibre_one hc hT' hΦ hx.1 hx.2
  have : {a | a ∈ LPark (E c4) (0 + 1) ∧ Φ a = x ∧ Ract w a = a} = {a0} := by
    rw [← ha]; ext a
    refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
    rw [ha] at h; rw [Set.mem_singleton_iff.mp h]; exact hf w hw'
  rw [this, Set.ncard_singleton]

/-- **"They form `1 + 2 + 3` orbits: the origin, two orbits of points with one coordinate different from 0, and three with two."** The 61 points are the origin, the fixed points with
exactly one coordinate different from 0 and the fixed points with exactly one coordinate equal to 0. The first set is one orbit, the second has 2 orbits and the third has 3 orbits; all 61 points have `1 + 2 + 3` orbits.

Hand proof. The coordinates that are not 0 are fourth roots of unity, and their squares are 1 or -1. The invariants of `sixteen_points` have the values `(z², 0, 1)` at a point with one coordinate `z` different from 0, so two values; and `(y² + z², 0, 2)` at a point with two
such coordinates `y`, `z`, so the three values with `y² + z²` in `{2, 0, -2}`. The third invariant is the number of the coordinates different from 0, so the values of the three sets are different. The invariants separate the orbits.

Fidelity. `Orbits P` is the set of the sets `{w x : w in W}`, `x` in `P`. "With two" coordinates different from 0 is stated as "exactly one coordinate is 0" in dimension 3. No difference from the print. No published theorem is a hypothesis. -/
theorem simple_orbits :
    let Orbits (P : Set (Fin 3 → ℂ)) := {O | ∃ x ∈ P, O = {y | ∃ w : W, y = ComplexParking.mat w *ᵥ x}}
    {x | x ∈ VT Tex ∧ PARKDEGEN.mult Tex x ≠ 4} = {0} ∪ {x | x ∈ VT Tex ∧ ∃! i, x i ≠ 0} ∪ {x | x ∈ VT Tex ∧ ∃! i, x i = 0} ∧
    Orbits {0} = {{0}} ∧ (Orbits {x | x ∈ VT Tex ∧ ∃! i, x i ≠ 0}).ncard = 2 ∧ (Orbits {x | x ∈ VT Tex ∧ ∃! i, x i = 0}).ncard = 3 ∧
    (Orbits {x | x ∈ VT Tex ∧ PARKDEGEN.mult Tex x ≠ 4}).ncard = 1 + 2 + 3 := by
  intro Orbits
  have e : {x | x ∈ VT Tex ∧ PARKDEGEN.mult Tex x ≠ 4} = {x | x ∈ VT Tex ∧ ∃ i, x i = 0} := by
    ext x; refine and_congr_right fun hx => ⟨fun h => ?_, fun h => ?_⟩
    · by_contra h0; push Not at h0; exact h ((mults hx).2 h0)
    · rw [(mults hx).1 h]; norm_num
  rw [e]
  refine ⟨split_zero, ?_, (Orb_ncard P1).trans n1, (Orb_ncard P2).trans n2, (Orb_ncard _).trans n_zero⟩
  have h0 : {y : Fin 3 → ℂ | ∃ w : W, y = ComplexParking.mat w *ᵥ 0} = {0} := by
    ext y; simp only [mulVec_zero, Set.mem_ofPred_eq, exists_const, Set.mem_singleton_iff]
  ext O; constructor
  · rintro ⟨x, rfl, rfl⟩; exact h0
  · rintro rfl; exact ⟨0, rfl, h0.symm⟩

/-- **"[The other 61 fixed points are simple ...], so their images are simple zeros of `G_X`. [...] So `G_X` has `1 + 2 + 3 + 4 = 10` distinct zeros. The last four have multiplicity two and the others are simple, so the sum of the multiplicities is `1 + 2 + 3 + 4·2 = 14 = N_1`, as in Theorem 9.2 (2)."** There are basic invariants, basic
fields with `h = 4`, a pencil, `Y` in `X_1` with `T_Y = Tex` and polynomials `G` for `G_Y`. For all such data let `Z` be the set of the zeros of `G_Y`. Then `Z` is the image under `π` of the set of the fixed points; the image of a fixed point of multiplicity 4 is a zero of multiplicity
2 and the image of each other fixed point is a simple zero; the images of the four classes of points have 1, 2, 3 and 4 elements; `Z` has `1 + 2 + 3 + 4 = 10` elements, of which 6 are simple and 4 have multiplicity 2; the sum of the multiplicities over `Z` is
`1 + 2 + 3 + 4·2 = 14`; and `N_1 = ∏ (h + d_i)/d_i` is 14.

Hand proof. By Theorem 9.2 (1) the zeros of `G_Y` are the points `π(x)`, `x` a fixed point, and `π(x) = π(y)` if and only if `x` and `y` are in one orbit. So the numbers of the zeros are the numbers of the orbits of `sixteen_points` and `simple_orbits`. By
Proposition 9.4 the multiplicity of `π(x)` is the number of the orbits of `W_x` in the fibre of a limit map over `x`. For a simple point the fibre has one element, so the multiplicity is 1. A point of multiplicity 4 is in the orbit of a point `(s, s, s)`, where the
multiplicity is 2 (`OrbitMeanExample.mean_formula`). The sum is `6·1 + 4·2 = 14`, and by Theorem 9.2 (2) it is `N_1`.

Fidelity. `W` is the complex group `cx W4`, `T = Tex`, `k = 1`, `h = 4`; `GX last M0 M1 Y` is the field `G_Y`, `G` is a list of polynomials with the same values, and `mlt G s` is the dimension of the local ring at `s` of `ℂ[s]/(G)`. The values hold for every choice of the
data, and the data exist. The print says `N_1`; the statement writes it as the product over the degrees `d` of the setting. The sentence between the printed ones, "They form `1 + 2 + 3` orbits", is not in this statement: it has the numbers of the images under `π`, and `simple_orbits` has the
numbers of the `W`-orbits. No other difference from the print. No published theorem is a hypothesis. -/
theorem ten_zeros :
    (∃ (f : Fin 3 → MvPolynomial (Fin 3) ℂ) (d : Fin 3 → ℕ) (θ : Fin 3 → Fin 3 → MvPolynomial (Fin 3) ℂ) (ds : Fin 3 → ℕ) (last : Fin 3)
      (M0 M1 : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℂ)) (Y G : Fin 3 → MvPolynomial (Fin 3) ℂ), Printed.Setting W f d θ ds last 4 ∧ Printed.IsPencil f θ last M0 M1 ∧
        Y ∈ Printed.XX d 4 1 ∧ (∀ x, Printed.Pm Tex x = Printed.TX f θ 4 M1 Y x) ∧ Printed.IsPoly G (Printed.GX last M0 M1 Y)) ∧
    ∀ (f : Fin 3 → MvPolynomial (Fin 3) ℂ) (d : Fin 3 → ℕ) (θ : Fin 3 → Fin 3 → MvPolynomial (Fin 3) ℂ) (ds : Fin 3 → ℕ) (last : Fin 3)
      (M0 M1 : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℂ)) (Y G : Fin 3 → MvPolynomial (Fin 3) ℂ), Printed.Setting W f d θ ds last 4 → Printed.IsPencil f θ last M0 M1 →
        Y ∈ Printed.XX d 4 1 → (∀ x, Printed.Pm Tex x = Printed.TX f θ 4 M1 Y x) → Printed.IsPoly G (Printed.GX last M0 M1 Y) →
        let Z : Set (Fin 3 → ℂ) := {s | Printed.GX last M0 M1 Y s = 0}
        let π : (Fin 3 → ℂ) → Fin 3 → ℂ := Printed.Pm f
        Z = π '' VT Tex ∧
        (∀ x ∈ VT Tex, PARKDEGEN.mult Tex x ≠ 4 → Printed.mlt G (π x) = 1) ∧
        (∀ x ∈ VT Tex, PARKDEGEN.mult Tex x = 4 → Printed.mlt G (π x) = 2) ∧
        (π '' {0}).ncard = 1 ∧ (π '' {x | x ∈ VT Tex ∧ ∃! i, x i ≠ 0}).ncard = 2 ∧ (π '' {x | x ∈ VT Tex ∧ ∃! i, x i = 0}).ncard = 3 ∧
        (π '' {x | x ∈ VT Tex ∧ PARKDEGEN.mult Tex x = 4}).ncard = 4 ∧
        Z.ncard = 1 + 2 + 3 + 4 ∧ Z.ncard = 10 ∧
        {s ∈ Z | Printed.mlt G s = 1}.ncard = 1 + 2 + 3 ∧ {s ∈ Z | Printed.mlt G s = 2}.ncard = 4 ∧
        ∑ᶠ s ∈ Z, Printed.mlt G s = 1 + 2 + 3 + 4 * 2 ∧ ∑ᶠ s ∈ Z, Printed.mlt G s = 14 ∧
        ∏ i, ((1 * 4 + d i : ℚ) / d i) = 14 := by
  refine ⟨data_exist, fun f d θ ds last M0 M1 Y G S hM hY hT hG => ?_⟩
  intro Z π
  have hZ : Z = π '' VT Tex := by
    rw [← LocalMultiplicity.fixT_eq]; exact (Printed.zeros_img S hM hT).symm
  have hZG : Z = {s | Printed.Pm G s = 0} := by ext s; exact Eq.congr_left (hG s).symm
  have same : ∀ x y, π x = π y ↔ inv3 x = inv3 y := fun x y => by
    rw [← orbit_iff]
    constructor
    · intro h
      obtain ⟨w, hw⟩ := orbit_inv S.fin.finite S.inv (congrFun h)
      exact ⟨w, hw.symm⟩
    · rintro ⟨w, rfl⟩; exact (Printed.Pm_act S w x).symm
  have cnt : ∀ P : Set (Fin 3 → ℂ), (π '' P).ncard = (inv3 '' P).ncard := fun P => LocalMultiplicity.ncard_img π inv3 fun a _ b _ => same a b
  have hc : NCCount.IsCoxeterElt W4 c4 := isCox
  obtain ⟨s0, hs0⟩ := exists_s
  obtain ⟨T', Φ, hT', hΦ⟩ := (example_marks hc hs0).1
  obtain ⟨-, h2, -, h4, h5⟩ := real_setup finIrr hc 0
  rw [ord_cox hc] at h2 h4 h5
  have m1 : ∀ x ∈ VT Tex, (∃ i, x i = 0) → Printed.mlt G (π x) = 1 := fun x hx h0 => by
    have h := (LocalMultiplicity.local_multiplicity S hM (m := 0) hY hT hG tex_sys h4 h5 hT' hΦ (v := x) (by rw [LocalMultiplicity.fixT_eq]; exact hx)).1
    obtain ⟨a0, ha, -⟩ := fibre_one hc hT' hΦ hx h0
    refine h.trans (Set.ncard_eq_one.mpr ⟨{b | ∃ w : W, ComplexParking.mat w *ᵥ x = x ∧ b = Ract w a0}, ?_⟩)
    have hm : ∀ a, (a ∈ LPark (E c4) (0 + 1) ∧ Φ a = x) ↔ a = a0 := fun a => (Set.ext_iff.mp ha a)
    ext O; simp only [hm, Set.mem_ofPred_eq, exists_eq_left, Set.mem_singleton_iff]
  have m2 : ∀ x ∈ VT Tex, (∀ i, x i ≠ 0) → Printed.mlt G (π x) = 2 := fun x hx h0 => by
    obtain ⟨s, hs, h⟩ := to_diag ⟨hx, h0⟩
    rw [(same _ _).mpr h]
    exact ((mean_formula hs).2.2.2 f d θ ds last M0 M1 Y G S hM hY hT hG).2
  have e4 : {x | x ∈ VT Tex ∧ PARKDEGEN.mult Tex x = 4} = P3 := by
    ext x; refine and_congr_right fun hx => ⟨fun h i hi => ?_, (mults hx).2⟩
    have := (mults hx).1 ⟨i, hi⟩; omega
  have m1' : ∀ x ∈ VT Tex, PARKDEGEN.mult Tex x ≠ 4 → Printed.mlt G (π x) = 1 := fun x hx h => m1 x hx (by
    by_contra h0; push Not at h0; exact h ((mults hx).2 h0))
  have m2' : ∀ x ∈ VT Tex, PARKDEGEN.mult Tex x = 4 → Printed.mlt G (π x) = 2 := fun x hx h => m2 x hx fun i hi => by
    have := (mults hx).1 ⟨i, hi⟩; omega
  set Q := {x | x ∈ VT Tex ∧ ∃ i, x i = 0} with hQ
  have z1 : {s ∈ Z | Printed.mlt G s = 1} = π '' Q := by
    ext s; constructor
    · rintro ⟨hs, h⟩
      rw [hZ] at hs; obtain ⟨x, hx, rfl⟩ := hs
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      by_contra h0; push Not at h0; rw [m2 x hx h0] at h; norm_num at h
    · rintro ⟨x, hx, rfl⟩; exact ⟨by rw [hZ]; exact ⟨x, hx.1, rfl⟩, m1 x hx.1 hx.2⟩
  have z2 : {s ∈ Z | Printed.mlt G s = 2} = π '' P3 := by
    ext s; constructor
    · rintro ⟨hs, h⟩
      rw [hZ] at hs; obtain ⟨x, hx, rfl⟩ := hs
      exact ⟨x, ⟨hx, fun i hi => by rw [m1 x hx ⟨i, hi⟩] at h; norm_num at h⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨by rw [hZ]; exact ⟨x, hx.1, rfl⟩, m2 x hx.1 hx.2⟩
  have c1 : (π '' Q).ncard = 6 := (cnt Q).trans n_zero
  have c2 : (π '' P3).ncard = 4 := (cnt P3).trans n3
  have f1 : (π '' Q).Finite := Set.finite_of_ncard_pos (by rw [c1]; norm_num)
  have f2 : (π '' P3).Finite := Set.finite_of_ncard_pos (by rw [c2]; norm_num)
  have dis : Disjoint (π '' Q) (π '' P3) := by
    rw [← z1, ← z2, Set.disjoint_left]; rintro s ⟨-, a⟩ ⟨-, b⟩; omega
  have un : Z = π '' Q ∪ π '' P3 := by
    rw [hZ, ← Set.image_union]; congr 1; ext x; constructor
    · intro hx
      by_cases h : ∃ i, x i = 0
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, fun i hi => h ⟨i, hi⟩⟩
    · rintro (h | h) <;> exact h.1
  have c10 : Z.ncard = 10 := by rw [un, Set.ncard_union_eq dis f1 f2, c1, c2]
  have sum : ∑ᶠ s ∈ Z, Printed.mlt G s = 14 := by
    have s1 : ∑ᶠ s ∈ π '' Q, Printed.mlt G s = 6 := by
      rw [finsum_mem_congr rfl (fun s hs => (by rw [← z1] at hs; exact hs.2 : Printed.mlt G s = 1)), finsum_mem_eq_finite_toFinset_sum _ f1, Finset.sum_const, ← Set.ncard_eq_toFinset_card _ f1, c1]; rfl
    have s2 : ∑ᶠ s ∈ π '' P3, Printed.mlt G s = 8 := by
      rw [finsum_mem_congr rfl (fun s hs => (by rw [← z2] at hs; exact hs.2 : Printed.mlt G s = 2)), finsum_mem_eq_finite_toFinset_sum _ f2, Finset.sum_const, ← Set.ncard_eq_toFinset_card _ f2, c2]; rfl
    rw [un, finsum_mem_union dis f1 f2, s1, s2]
  refine ⟨hZ, m1', m2', by rw [Set.image_singleton, Set.ncard_singleton], (cnt P1).trans n1, (cnt P2).trans n2, by rw [e4]; exact c2, c10, c10, by rw [z1]; exact c1, by rw [z2]; exact c2, sum, sum, ?_⟩
  have h := ((Printed.theorem_orbit_two S hM (k := 1) le_rfl hY hT hG).2 tex_sys).2.1
  rw [← hZG, sum] at h
  rw [Nat.cast_one] at h
  exact_mod_cast h.symm

end StrongParking.ZeroCountExample
