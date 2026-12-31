/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.GramGroup

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The ring of the Eisenstein integers and its reduction modulo the prime over three

## Hand proof

Let o be a primitive third root of unity, so 1 + o + o^2 = 0 and conj(o) = o^2 = -1 - o. The numbers a + b o with integers a, b are a ring O: (a + b o)(c + d o) = (a c - b d) + (a d + b c - b d) o. The conjugate of a + b o is (a - b) - b o.
|a + b o|^2 = a^2 - a b + b^2, and this is at least (a^2 + b^2)/2. So a and b are determined by the number, and each disc has finitely many elements of O.
The map a + b o -> a + b modulo 3 is a homomorphism, because (a + b)(c + d) - (a c - b d + a d + b c - b d) = 3 b d. It has the same value at the conjugate, because a - 2 b - (a + b) = - 3 b.
If a + b = 3 k, then a + b o = 3 k - b (1 - o) = (1 - o)(k (2 + o) - b), because (1 - o)(2 + o) = 2 - o - o^2 = 3.

## Fidelity statement

* eisenstein : for each primitive third root of unity o there are a subring O of C whose elements are the a + b o with integers a, b, and a homomorphism from O to the field with three elements, with the properties that the theorem duality_of_gram (module GramCriterion) asks for: discrete, closed under the conjugation, o in O, kernel (1 - o) O, and the same value at the conjugate.
-/

set_option autoImplicit false

namespace StrongParking.EisensteinRing

open StrongParking.GramGroup (Discr)

theorem eisenstein {ω : ℂ} (hω : IsPrimitiveRoot ω 3) : ∃ (O : Subring ℂ) (hcO : ∀ z ∈ O, star z ∈ O) (red : O →+* ZMod 3), Discr O ∧ ω ∈ O ∧
    (∀ z : O, red z = 0 → ∃ z' ∈ O, (z : ℂ) = (1 - ω) * z') ∧ (∀ z : O, red ⟨star (z : ℂ), hcO z z.2⟩ = red z) ∧ ∀ z, z ∈ O ↔ ∃ a b : ℤ, z = a + b * ω := by
  classical
  have hs : 1 + ω + ω ^ 2 = 0 := by
    have := hω.geom_sum_eq_zero (by norm_num); simpa [Finset.sum_range_succ] using this
  have hc : star ω = -1 - ω := by
    have a1 : ω * star ω = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω.norm'_eq_one (by norm_num)]; norm_num
    have a4 : ω ≠ 0 := hω.ne_zero (by norm_num)
    exact mul_left_cancel₀ a4 (by rw [a1]; linear_combination hs)
  let O : Subring ℂ :=
    { carrier := {z | ∃ a b : ℤ, z = a + b * ω}
      mul_mem' := by
        rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
        exact ⟨a * c - b * d, a * d + b * c - b * d, by push_cast; linear_combination (b * d : ℂ) * hs⟩
      one_mem' := ⟨1, 0, by simp⟩
      add_mem' := by rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩; exact ⟨a + c, b + d, by push_cast; ring⟩
      zero_mem' := ⟨0, 0, by simp⟩
      neg_mem' := by rintro _ ⟨a, b, rfl⟩; exact ⟨-a, -b, by push_cast; ring⟩ }
  have hO : ∀ z, z ∈ O ↔ ∃ a b : ℤ, z = a + b * ω := fun z => Iff.rfl
  have hstar : ∀ a b : ℤ, star ((a : ℂ) + b * ω) = ((a - b : ℤ) : ℂ) + ((-b : ℤ) : ℂ) * ω := fun a b => by
    rw [star_add, star_mul', hc]
    have h1 : ∀ m : ℤ, star (m : ℂ) = m := fun m => map_intCast (starRingEnd ℂ) m
    rw [h1, h1]; push_cast; ring
  have hnorm : ∀ a b : ℤ, ‖(a : ℂ) + b * ω‖ ^ 2 = (a : ℝ) ^ 2 - a * b + b ^ 2 := fun a b => by
    have h1 : ((‖(a : ℂ) + b * ω‖ ^ 2 : ℝ) : ℂ) = (((a : ℝ) ^ 2 - a * b + b ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, ← Complex.star_def, hstar]
      push_cast; linear_combination (-(b : ℂ) ^ 2) * hs
    exact_mod_cast h1
  have huniq : ∀ a b c d : ℤ, (a : ℂ) + b * ω = c + d * ω → a = c ∧ b = d := fun a b c d h => by
    have h1 := hnorm (a - c) (b - d)
    have h2 : ((a - c : ℤ) : ℂ) + ((b - d : ℤ) : ℂ) * ω = 0 := by push_cast; linear_combination h
    rw [h2, norm_zero] at h1
    have h3 : (a - c) ^ 2 - (a - c) * (b - d) + (b - d) ^ 2 = 0 := by exact_mod_cast (by linarith : ((a - c : ℤ) : ℝ) ^ 2 - ((a - c : ℤ) : ℝ) * ((b - d : ℤ) : ℝ) + ((b - d : ℤ) : ℝ) ^ 2 = 0)
    constructor
    · have : (a - c) ^ 2 = 0 := by nlinarith [sq_nonneg (a - c), sq_nonneg (b - d), sq_nonneg (a - c - (b - d))]
      have := pow_eq_zero_iff (two_ne_zero) |>.mp this; omega
    · have : (b - d) ^ 2 = 0 := by nlinarith [sq_nonneg (a - c), sq_nonneg (b - d), sq_nonneg (a - c - (b - d))]
      have := pow_eq_zero_iff (two_ne_zero) |>.mp this; omega
  have hmem : ∀ z : O, ∃ a b : ℤ, (z : ℂ) = a + b * ω := fun z => z.2
  choose p q hpq using hmem
  have hval : ∀ (z : O) (a b : ℤ), (z : ℂ) = a + b * ω → ((p z : ZMod 3) + (q z : ZMod 3)) = a + b := fun z a b h => by
    obtain ⟨h1, h2⟩ := huniq _ _ _ _ ((hpq z).symm.trans h); rw [h1, h2]
  have h30 : (3 : ZMod 3) = 0 := by decide
  let red : O →+* ZMod 3 :=
    { toFun := fun z => p z + q z
      map_one' := by rw [hval 1 1 0 (by simp)]; simp
      map_zero' := by rw [hval 0 0 0 (by simp)]; simp
      map_add' := fun x y => by
        rw [hval (x + y) (p x + p y) (q x + q y) (by rw [Subring.coe_add, hpq x, hpq y]; push_cast; ring)]; push_cast; ring
      map_mul' := fun x y => by
        rw [hval (x * y) (p x * p y - q x * q y) (p x * q y + q x * p y - q x * q y) (by
          rw [Subring.coe_mul, hpq x, hpq y]; push_cast; linear_combination ((q x : ℂ) * q y) * hs)]
        push_cast; linear_combination (-(q x : ZMod 3) * q y) * h30 }
  have hred : ∀ (z : O) (a b : ℤ), (z : ℂ) = a + b * ω → red z = a + b := hval
  have hcO : ∀ z ∈ O, star z ∈ O := by rintro _ ⟨a, b, rfl⟩; exact ⟨_, _, hstar a b⟩
  refine ⟨O, hcO, red, fun R => ?_, ⟨0, 1, by simp⟩, fun z hz => ?_, fun z => ?_, hO⟩
  · let M : ℤ := ⌈2 * |R|⌉
    refine ((Set.finite_Icc (-M) M).prod (Set.finite_Icc (-M) M) |>.image fun x : ℤ × ℤ => (x.1 : ℂ) + x.2 * ω).subset ?_
    rintro _ ⟨⟨a, b, rfl⟩, hR⟩
    have h1 := hnorm a b
    have h2 : ‖(a : ℂ) + b * ω‖ ^ 2 ≤ |R| ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hR.trans (le_abs_self R)) 2
    have hM : 2 * |R| ≤ M := Int.le_ceil _
    have hb : ∀ x : ℤ, (x : ℝ) ^ 2 ≤ (2 * |R|) ^ 2 → x ∈ Set.Icc (-M) M := fun x hx => by
      have h3 := abs_le_of_sq_le_sq' hx (by positivity)
      constructor
      · have : ((-M : ℤ) : ℝ) ≤ x := by push_cast; linarith [h3.1]
        exact_mod_cast this
      · exact_mod_cast h3.2.trans hM
    refine ⟨(a, b), ⟨hb a ?_, hb b ?_⟩, rfl⟩
    · nlinarith [sq_nonneg ((a : ℝ) - 2 * b), sq_nonneg (a : ℝ)]
    · nlinarith [sq_nonneg ((b : ℝ) - 2 * a), sq_nonneg (b : ℝ)]
  · have h1 : ((p z + q z : ℤ) : ZMod 3) = 0 := by push_cast; exact hz
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h1
    refine ⟨((2 * k - q z : ℤ) : ℂ) + (k : ℤ) * ω, ⟨_, _, rfl⟩, ?_⟩
    have h2 : (p z : ℂ) + q z = 3 * k := by exact_mod_cast hk
    rw [hpq z]; push_cast; linear_combination h2 + (k : ℂ) * hs
  · have h1 := hred ⟨star (z : ℂ), hcO z z.2⟩ (p z - q z) (-q z) (by
      change star (z : ℂ) = _; nth_rewrite 1 [hpq z]; exact hstar _ _)
    have h2 := hred z (p z) (q z) (hpq z)
    rw [h1, h2]; push_cast; linear_combination (-(q z : ZMod 3)) * h30

end StrongParking.EisensteinRing
