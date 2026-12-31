/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.EndNodeHyperplane
public import StrongParking.Remarks.LineCountBound

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Proposition B.3 in one theorem

`StrongParking.EndNodeLines.hyperplane_lines` has all three parts of Proposition B.3, with the number `b` of the lines. It composes `NewHyperplane.hyperplane` and `LineBound.line_bound`.
No published theorem is a hypothesis.
-/

set_option autoImplicit false

namespace StrongParking.EndNodeLines

open Module Matrix NCCount NCL MvPolynomial NRK2 PARKRANGE AppendixB PARKDEGEN
open NewMultiplicity (orb)
open LineBound (lines)
open scoped RealInnerProductSpace

variable {n : ℕ} {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} {c : W}

/-- **Proposition B.3** (with (3) in terms of the number `b` of the lines).

PRINTED WORDS. "Let `n ≥ 3` and `k ≥ 1`. (1) The linear form `Υ` is not `0` on `𝒜`, so `ℋ_v` is a hyperplane of `𝒜`.
(2) `ℋ_v` contains a system. (3) Let `b` be the number of lines `ℂ wv` with `w ∈ W`. Then `b ≥ n`. Every system `T ∈ ℋ_v` has
a fixed point `y = sv` with `s ≠ 0`. There are exactly `bkh` distinct points `ω^j w y` with `w ∈ W` and `j ∈ ℤ`, each of
them is a fixed point of `T` of multiplicity at least `2^(n-1)`, and `|V^T| ≤ (kh+1)^n - (2^(n-1)-1) bkh`."

HAND PROOF. `NewHyperplane.hyperplane` gives the vector `v = oc α a` of the end node `a`, the form `Υ`, (1), (2), and for
each system `T` with `Υ(T) = 0` a fixed point `y = r v`, `r ≠ 0`, such that the points `ω^j w y` are fixed points of
multiplicity at least `2^(n-1)`. For such `T` one has `T(v) = l v`, and `dT(v) u = (l + Υ(T)) u = l u` for `u`
orthogonal to `v`. So `LineBound.line_bound` applies to `x = v`; it gives `b ≥ n` and `|V^T| + kh b (2^(n-1)-1) ≤ (kh+1)^n`.
For the count of the points of the given `y`: every `w y` is one of the points, so it is a fixed point of the homogeneous
map `T` of degree `kh+1`; hence each line `ℂ w y` contains exactly `kh` of the points (`LineBound.orb_card`); and
`ℂ w y = ℂ w v` because `r ≠ 0`.

FIDELITY. Differences from the print. `k = m + 1`; `h = orderOf c`. `a` is an end node with neighbour `t` (all other simple
roots are orthogonal to `α a`). The vector `v` is `oc α a`, a nonzero vector orthogonal to the simple roots of the other
nodes. The print has `(v,v) = 1`; here `v` is not normalized. This multiplies `Υ` by a number that is not `0`, and the lines,
`b` and `ℋ_v` do not change. `ℋ_v` is the set of `T` of `𝒜` (`Eqv`) with `Υ T = 0`, and `Υ`
is existentially quantified, fixed by `T(v) = λ v`, `dT(v) u = (λ + Υ T) u`. (1) is stated as: some reduced system has
`Υ T ≠ 0` (reduced: every fixed point has multiplicity `1`); "hyperplane" is the kernel of this nonzero linear form and has
no further statement. The exponent `j` runs over `ℕ` (`NewMultiplicity.orb`), which gives the same points as `ℤ` because
`ω` has finite order; `ω` is any primitive root of unity of order `kh`. The last bound is written without subtraction. No published theorem is a hypothesis. -/
theorem hyperplane_lines (hn : 3 ≤ n) (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) (m : ℕ)
    {α : Basis (Fin n) ℝ (EV n)} {s : Fin n → W} (hs : Sys W α s) {a t : Fin n} (hat : a ≠ t) (hleaf : ∀ j, j ≠ a → j ≠ t → ⟪α a, α j⟫ = 0) :
    oc α a ≠ 0 ∧ (∀ j, j ≠ a → oc α a ⬝ᵥ ac α j = 0) ∧ ∃ Υ : (Fin n → MvPolynomial (Fin n) ℂ) →ₗ[ℂ] ℂ,
      (∀ T, NewHyperplane.Eqv W ((m + 1) * orderOf c + 1) T → ∃ l : ℂ, (∀ i, eval (oc α a) (T i) = l * oc α a i) ∧ ∀ u, oc α a ⬝ᵥ u = 0 → ∀ i, de (oc α a) u (T i) = (l + Υ T) * u i) ∧
      (∃ T, PARKSTRONG.Choice W c m T ∧ (∀ v ∈ ComplexParking.VT T, PARKDEGEN.mult T v = 1) ∧ Υ T ≠ 0) ∧
      (∃ T, PARKSTRONG.Choice W c m T ∧ Υ T = 0) ∧
      ∀ T, PARKSTRONG.Choice W c m T → Υ T = 0 → ∃ r : ℂ, r ≠ 0 ∧ r • oc α a ∈ ComplexParking.VT T ∧
        n ≤ (lines W (oc α a)).ncard ∧
        (∀ ω : ℂ, IsPrimitiveRoot ω ((m + 1) * orderOf c) →
          (orb W ω (r • oc α a)).ncard = (lines W (oc α a)).ncard * (m + 1) * orderOf c ∧
          ∀ y ∈ orb W ω (r • oc α a), y ∈ ComplexParking.VT T ∧ 2 ^ (n - 1) ≤ PARKDEGEN.mult T y) ∧
        (ComplexParking.VT T).ncard + (lines W (oc α a)).ncard * (m + 1) * orderOf c * (2 ^ (n - 1) - 1) ≤ ((m + 1) * orderOf c + 1) ^ n := by
  obtain ⟨h0, h1, Υ, h2, h3, h4, h5⟩ := NewHyperplane.hyperplane hn hW hc m hs hat hleaf
  refine ⟨h0, h1, Υ, h2, h3, h4, fun T hT hΥ => ?_⟩
  obtain ⟨r, hr0, hr1, hpts, -⟩ := h5 T hT hΥ
  have hq0 : 0 < (m + 1) * orderOf c := Nat.mul_pos (Nat.succ_pos m) (HXP6R95Aux.order_pos hW c)
  obtain ⟨l, h6, h7⟩ := h2 T ⟨hT.hom, hT.equiv⟩
  have h7' : ∀ u, oc α a ⬝ᵥ u = 0 → ∀ i, de (oc α a) u (T i) = l * u i := fun u hu i => by
    rw [h7 u hu i, hΥ, add_zero]
  have hex := Complex.isPrimitiveRoot_exp _ hq0.ne'
  obtain ⟨-, hb, hbound⟩ := LineBound.line_bound hW hc hT h0 h6 h7' hex
  have hb' : (lines W (oc α a)).ncard * (m + 1) * orderOf c = (m + 1) * orderOf c * (lines W (oc α a)).ncard := by ring
  refine ⟨r, hr0, hr1, hb, fun ω hω => ⟨?_, (hpts ω hω).1⟩, by rw [hb']; exact hbound⟩
  have hlines : lines W (r • oc α a) = lines W (oc α a) := by
    ext l'
    refine exists_congr fun w => ?_
    rw [mulVec_smul, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hr0)]
  have hcard := LineBound.orb_card (W := W) hq0 hT.hom (smul_ne_zero hr0 h0)
    (fun w => ((hpts ω hω).1 _ ⟨0, w, by rw [pow_zero, one_smul]⟩).1) hω
  rw [hlines] at hcard
  rw [hcard, hb']

end StrongParking.EndNodeLines
