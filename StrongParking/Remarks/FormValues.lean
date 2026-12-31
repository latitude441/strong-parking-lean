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
# The number of the vectors with a given value of a quadratic form over a prime field

## Hand proof

Let q be a function on a finite group V with values in F_p, q(u + v) = q(u) + q(v) + b(u, v), b additive in v, and for each u that is not 0 let b(u, v) be not 0 for some v. Let psi be the standard character of F_p, and G(t) = sum over v of psi(t q(v)).
1. For t not 0: |G(t)|^2 = sum over u, v of psi(t q(u + v) - t q(v)) = sum over u of psi(t q(u)) times the sum over v of psi(t b(u, v)). The inner sum is |V| for u = 0. For u not 0 it is 0, because v -> psi(t b(u, v)) is a character that is not trivial. As q(0) = 0, we get |G(t)|^2 = |V|.
2. p times the number of the v with q(v) = a is the sum over t of psi(-t a) G(t). The term t = 0 is |V|. The other p - 1 terms have the absolute value |V|^(1/2).

## Fidelity statement

* value_count : | p #{v : q(v) = a} - |V| | <= (p - 1) |V|^(1/2), for each prime p, each finite commutative group V, and each q and b as above. For a quadratic form over F_p with a nondegenerate polar form, b(u, v) = q(u + v) - q(u) - q(v). No published theorem is a hypothesis.
-/

set_option autoImplicit false

namespace StrongParking.FormValues

open Finset

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Fintype V]

/-- the sum of the numbers `ψ(t q(v))` over the space -/
noncomputable def gs (q : V → ZMod p) (t : ZMod p) : ℂ := ∑ v, ZMod.stdAddChar (t * q v)

/-- **The absolute value of the Gauss sum** of a function with a nondegenerate polar form -/
theorem gs_norm {q : V → ZMod p} {b : V → V →+ ZMod p} (hb : ∀ u v, q (u + v) = q u + q v + b u v) (hnd : ∀ u, u ≠ 0 → ∃ v, b u v ≠ 0) {t : ZMod p} (ht : t ≠ 0) :
    ‖gs q t‖ ^ 2 = Fintype.card V := by
  classical
  let ψ : AddChar (ZMod p) ℂ := ZMod.stdAddChar
  have hconj : ∀ x : ZMod p, starRingEnd ℂ (ψ x) = ψ (-x) := fun x => (AddChar.map_neg_eq_conj ψ x).symm
  have hq0 : q 0 = 0 := by have := hb 0 0; rw [add_zero, map_zero, add_zero] at this; simpa using this
  have h1 : gs q t * starRingEnd ℂ (gs q t) = Fintype.card V := by
    have h2 : gs q t * starRingEnd ℂ (gs q t) = ∑ u, ∑ v, ψ (t * q (u + v)) * ψ (-(t * q v)) := by
      rw [gs, map_sum, Finset.sum_mul_sum, Finset.sum_comm]
      rw [Finset.sum_comm (s := univ) (t := univ) (f := fun u v => ψ (t * q (u + v)) * ψ (-(t * q v)))]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Equiv.sum_comp (Equiv.addRight v)]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Equiv.coe_addRight]; congr 1; exact hconj _
    have h3 : ∀ u, ∑ v, ψ (t * q (u + v)) * ψ (-(t * q v)) = if u = 0 then (Fintype.card V : ℂ) else 0 := by
      intro u
      have h4 : ∀ v, ψ (t * q (u + v)) * ψ (-(t * q v)) = ψ (t * q u) * ψ (t * b u v) := fun v => by
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, hb]; congr 1; ring
      rw [Finset.sum_congr rfl fun v _ => h4 v, ← Finset.mul_sum]
      split_ifs with hu
      · subst hu
        have h5 : ∀ v, b 0 v = 0 := fun v => by have := hb 0 v; rw [zero_add, hq0, zero_add] at this; simpa using this
        simp [h5, hq0]
      · obtain ⟨v0, hv0⟩ := hnd u hu
        have h6 : ∑ v, ψ (t * b u v) = 0 := by
          have h7 : ∑ v, ψ (t * b u v) = ψ (t * b u v0) * ∑ v, ψ (t * b u v) := by
            rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addLeft v0)]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Equiv.coe_addLeft, map_add, mul_add, AddChar.map_add_eq_mul]
          have h8 : ψ (t * b u v0) ≠ 1 := fun h => mul_ne_zero ht hv0 (ZMod.injective_stdAddChar (h.trans (AddChar.map_zero_eq_one ψ).symm))
          have h9 : (1 - ψ (t * b u v0)) * ∑ v, ψ (t * b u v) = 0 := by rw [sub_mul, one_mul, ← h7, sub_self]
          exact (mul_eq_zero.mp h9).resolve_left (sub_ne_zero.mpr h8.symm)
        rw [h6, mul_zero]
    rw [h2, Finset.sum_congr rfl fun u _ => h3 u, Finset.sum_ite_eq' univ (0 : V), ite_eq_left (mem_univ _)]
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
  exact_mod_cast h1

/-- **The number of the vectors with a given value.** Let `q` be a function on a finite vector space over the field with `p` elements, with a nondegenerate polar form. For each `a` the number of the `v` with `q(v) = a` differs from `|V|/p` by at most `(p - 1) |V|^(1/2) / p`. -/
theorem value_count [DecidableEq V] {q : V → ZMod p} {b : V → V →+ ZMod p} (hb : ∀ u v, q (u + v) = q u + q v + b u v) (hnd : ∀ u, u ≠ 0 → ∃ v, b u v ≠ 0) (a : ZMod p) :
    |(p : ℝ) * (univ.filter fun v => q v = a).card - Fintype.card V| ≤ (p - 1) * Real.sqrt (Fintype.card V) := by
  classical
  let ψ : AddChar (ZMod p) ℂ := ZMod.stdAddChar
  have h1 : ((p : ℂ) * (univ.filter fun v => q v = a).card) = ∑ t : ZMod p, ψ (-(t * a)) * gs q t := by
    have h2 : ∀ v, ∑ t : ZMod p, ψ (t * (q v - a)) = if q v = a then (p : ℂ) else 0 := fun v => by
      have := AddChar.sum_mulShift (q v - a) (ZMod.isPrimitive_stdAddChar p)
      rw [ZMod.card] at this
      simp only [sub_eq_zero] at this
      exact_mod_cast this
    calc ((p : ℂ) * (univ.filter fun v => q v = a).card) = ∑ v, if q v = a then (p : ℂ) else 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ v, ∑ t : ZMod p, ψ (t * (q v - a)) := Finset.sum_congr rfl fun v _ => (h2 v).symm
      _ = ∑ t : ZMod p, ∑ v, ψ (t * (q v - a)) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun t _ => by
          rw [gs, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← AddChar.map_add_eq_mul]; congr 1; ring
  have h3 : ((p : ℂ) * (univ.filter fun v => q v = a).card) - Fintype.card V = ∑ t ∈ univ.erase (0 : ZMod p), ψ (-(t * a)) * gs q t := by
    rw [h1, ← Finset.add_sum_erase univ _ (mem_univ (0 : ZMod p))]
    have h4 : ψ (-(0 * a)) * gs q 0 = Fintype.card V := by simp [gs, ψ]
    rw [h4, add_sub_cancel_left]
  have h5 : ‖((p : ℂ) * (univ.filter fun v => q v = a).card) - Fintype.card V‖ ≤ (p - 1) * Real.sqrt (Fintype.card V) := by
    rw [h3]
    refine (norm_sum_le _ _).trans ?_
    have h6 : ∀ t ∈ univ.erase (0 : ZMod p), ‖ψ (-(t * a)) * gs q t‖ ≤ Real.sqrt (Fintype.card V) := fun t ht => by
      rw [norm_mul, AddChar.norm_apply, one_mul]
      exact Real.le_sqrt_of_sq_le (gs_norm hb hnd (Finset.ne_of_mem_erase ht)).le
    refine (Finset.sum_le_card_nsmul _ _ _ h6).trans ?_
    rw [Finset.card_erase_of_mem (mem_univ _), card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_sub (Fact.out : p.Prime).one_lt.le, Nat.cast_one]
  have h7 : ((p : ℂ) * (univ.filter fun v => q v = a).card) - Fintype.card V = (((p : ℝ) * (univ.filter fun v => q v = a).card - Fintype.card V : ℝ) : ℂ) := by push_cast; ring
  rwa [h7, Complex.norm_real, Real.norm_eq_abs] at h5

end StrongParking.FormValues
