/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingSpace.Cherednik

@[expose] public section
set_option autoImplicit false

/-!
# The system of the rational Cherednik algebra has 0 as its only zero

Place: the paper "The Strong Parking Conjecture for reflection groups", Section 9.2, before Lemma 9.6.

## Printed text

"The image of `ϑ` generates an ideal of finite codimension in `ℂ[V]` [2, Appendix A]. Let `T_ϑ : V → V` be the polynomial map with `a(T_ϑ(x)) = ϑ(a)(x)`. It commutes with `W`, and 0 is its only zero, because the ideal has finite codimension."

The paper cites the finite codimension. This module proves that 0 is the only zero, for each finite irreducible real reflection group and each `k ≥ 0`, by one argument for all groups. The module `CherednikSystem` derives the finite codimension.

## Hand proof

Notation. `W` is real, `h ≥ 1`, `p = kh + 1`, `κ = p/h`. `α_r` is orthogonal to the mirror of the reflection `r`, with `(α_r, α_r) = 2`. `T` is an equivariant polynomial map `V → V`, homogeneous of degree `p`, not 0, and the operators of Dunkl
with the parameter `κ` kill its coordinates. Then `(α_r, T(y)) = (α_r, y) g_r(y)` with a polynomial `g_r`, and (9.4) is `∂_a T = κ ∑_r (α_r, a) g_r α_r` for all `a`.

(1) `order_step`. Let `T(x) = 0`, let `z` be any vector, and put `G(t) = T(x + tz)`. Let `t^m` divide `G`, `m ≥ 1`, and let `v` be the coefficient of `t^m` in `G`. If `(α_r, x) ≠ 0`, then `(α_r, x + tz)` is prime to `t`, so `t^m` divides
`g_r(x + tz)`. If `(α_r, x) = 0`, then `t (α_r, z) g_r(x + tz) = (α_r, G(t))`. Take the coefficient of `t^m` in `t G'(t) = κ ∑_r t (α_r, z) g_r(x + tz) α_r`. It gives `m v = κ S v` with `S = ∑ (1 - r)`, the sum over the `r` with `(α_r, x) = 0`.
(2) `eig_int`. Each eigenvalue `μ` of a sum of matrices `1 - r`, `r ∈ W`, is an algebraic integer: let `S v = μ v`, `v ≠ 0`. The additive group that the coordinates of the vectors `w v`, `w ∈ W`, generate is finitely generated and not 0,
and multiplication by `μ` maps it into itself, because `μ (w v) = w S v = ∑ (w v - w r v)`.
(3) `no_eig`, `order_ge`. Let `v ≠ 0` in (1). Then `μ = hm/p` is an algebraic integer by (2), and so is `m - kμ = m/p`. A rational algebraic integer is an integer, so `p` divides `m`. So `v = 0` for `1 ≤ m < p`, and by induction `t^p` divides `G`.
(4) `shift`. The degree of `G` is at most `p`, so `G(t) = t^p c`. For `s ≠ 0`, `T(z + sx) = s^p T(x + z/s) = c`. So the polynomial `s ↦ T(z + sx)` is constant, and `T(z + sx) = T(z)` for all `z` and `s`.
(5) `only_zero`. The vectors `u` with `T(z + su) = T(z)` for all `z` and `s` form a subspace, and it is stable under `W`, because `T` commutes with `W`. It contains `x`. If `x ≠ 0`, it is `V`, because `W` is irreducible. Then `T` is constant, so `T = T(0) = 0`, which is false.

The proof does not use the numbers `h'` of the parabolic subgroups and no list of groups.

## Fidelity

* `only_zero` : `T` is any map with the properties that `T_ϑ` has: it commutes with `W` (`hT`), its coordinates are homogeneous of degree `kh + 1` (`hhom`), the operators of Dunkl with the parameter `(kh + 1)/h` kill them (`DunklZero`, read at the points on no mirror),
and one coordinate is not 0. `h` is any natural number `≥ 1`. The other theorems are steps and are not printed.

No cited theorem. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace StrongParking.CherednikZeros

open MvPolynomial Module Matrix
open ComplexParking ComplexParking.Printed
open NCL NCL.CRG NCL.CRG.Rp ComplexParking.WellGen

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

/-- An eigenvalue of a sum of matrices `1 - r`, `r ∈ W`, is an algebraic integer. HAND PROOF: step (2) in the head of the file. FIDELITY: an auxiliary statement, not printed. -/
theorem eig_int [Fintype W] (P : Finset W) {v : Fin n → ℂ} (hv : v ≠ 0) {μ : ℂ} (h : (∑ r ∈ P, (1 - mat r)) *ᵥ v = μ • v) : IsIntegral ℤ μ := by
  let N : Submodule ℤ ℂ := Submodule.span ℤ (Set.range fun q : W × Fin n => (mat q.1 *ᵥ v) q.2)
  have key : ∀ w : W, mat w *ᵥ ((∑ r ∈ P, (1 - mat r)) *ᵥ v) = ∑ r ∈ P, (mat w *ᵥ v - mat (w * r) *ᵥ v) := fun w => by
    rw [mulVec_mulVec, Finset.mul_sum, sum_mulVec]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_sub, mul_one, sub_mulVec, mat_mul]
  refine isIntegral_of_smul_mem_submodule N ?_ ?_ μ fun z hz => ?_
  · intro h0
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have h1 : (mat (1 : W) *ᵥ v) i ∈ N := Submodule.subset_span ⟨(1, i), rfl⟩
    rw [h0, Submodule.mem_bot, mat_one, one_mulVec] at h1
    exact hi h1
  · exact Submodule.fg_span (Set.finite_range _)
  · induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨⟨w, i⟩, rfl⟩ := hz
      have h1 : μ * (mat w *ᵥ v) i = ∑ r ∈ P, ((mat w *ᵥ v) i - (mat (w * r) *ᵥ v) i) := by
        have h2 := congrFun (key w) i
        rw [h, mulVec_smul, Finset.sum_apply] at h2
        simpa using h2
      change μ • (mat w *ᵥ v) i ∈ N
      rw [smul_eq_mul, h1]
      exact Submodule.sum_mem _ fun r _ => Submodule.sub_mem _ (Submodule.subset_span ⟨(w, i), rfl⟩) (Submodule.subset_span ⟨(w * r, i), rfl⟩)
    | zero => rw [smul_zero]; exact N.zero_mem
    | add x y _ _ hx hy => rw [smul_add]; exact N.add_mem hx hy
    | smul a x _ hx => rw [smul_comm]; exact N.smul_mem a hx

/-- `m = κ μ` with `κ = (kh + 1)/h` and `1 ≤ m ≤ kh` is impossible for an algebraic integer `μ`. HAND PROOF: step (3). FIDELITY: an auxiliary statement, not printed. -/
theorem no_eig {k h m : ℕ} (hh : 0 < h) (hm : 0 < m) (hm' : m < k * h + 1) {μ : ℂ} (hμ : IsIntegral ℤ μ) (e : (m : ℂ) = ((k : ℂ) * h + 1) / h * μ) : False := by
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hp : ((k : ℂ) * h + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k * h)
  have h1 : IsIntegral ℤ ((m : ℂ) - k * μ) := (isIntegral_natCast m).sub ((isIntegral_natCast k).mul hμ)
  have h2 : (m : ℂ) - k * μ = algebraMap ℚ ℂ ((m : ℚ) / (k * h + 1)) := by
    rw [map_div₀, map_add, map_mul, map_natCast, map_natCast, map_natCast, map_one, eq_div_iff hp]
    have h3 : (m : ℂ) * h = (k * h + 1) * μ := by rw [e]; field_simp
    linear_combination (k : ℂ) * h3
  rw [h2, isIntegral_algebraMap_iff] at h1
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h1
  have hq : (0 : ℚ) < k * h + 1 := by positivity
  have h4 : (y : ℚ) = (m : ℚ) / (k * h + 1) := hy
  have h5 : (0 : ℚ) < y := by rw [h4]; exact div_pos (by exact_mod_cast hm) hq
  have h6 : (y : ℚ) < 1 := by rw [h4, div_lt_one hq]; exact_mod_cast hm'
  have h7 : (0 : ℤ) < y := by exact_mod_cast h5
  have h8 : y < 1 := by exact_mod_cast h6
  omega

variable [Fintype W] {α : W → Fin n → ℂ} {κ : ℂ} {T : Fin n → MvPolynomial (Fin n) ℂ}

open Classical in
/-- The first coefficient of `T` on the line `x + tz`: if `t^(m+1)` divides `T(x + tz)` and `v` is the coefficient of `t^(m+1)`, then `(m + 1) v = κ S v`. HAND PROOF: step (1). FIDELITY: an auxiliary statement, not printed. -/
theorem order_step (hW : RealW W) (hα : IsRoots α) (hT : ∀ (w : W) x, Pm T (mat w *ᵥ x) = mat w *ᵥ Pm T x) (hD : ∀ s, DunklZero α κ (T s))
    {x z : Fin n → ℂ} (m : ℕ) (H : ∀ i, ∀ d < m + 1, (ln x z (T i)).coeff d = 0) :
    ((m + 1 : ℕ) : ℂ) • (fun i => (ln x z (T i)).coeff (m + 1)) =
      κ • ((∑ r ∈ (Rs W).filter (fun r => α r ⬝ᵥ x = 0), (1 - mat r)) *ᵥ fun i => (ln x z (T i)).coeff (m + 1)) := by
  obtain ⟨g, hg⟩ := quot_ex hW hα hT
  have a1 : ∀ r, IsRefl r → ∑ s, Polynomial.C (α r s) * ln x z (T s) = (Polynomial.C (α r ⬝ᵥ x) + Polynomial.C (α r ⬝ᵥ z) * Polynomial.X) * ln x z (g r) := fun r hr => by
    refine Polynomial.funext fun t => ?_
    have h1 := congrArg (eval (x + t • z)) (hg r hr)
    rw [map_sum, map_mul, lf1_eval, dotProduct_add, dotProduct_smul] at h1
    rw [Polynomial.eval_finsetSum, Polynomial.eval_mul, ln_eval]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, ln_eval, Polynomial.eval_add, Polynomial.eval_X]
    simp only [map_mul, eval_C, smul_eq_mul] at h1
    rw [h1]; ring
  have a2 : ∀ i, Polynomial.derivative (ln x z (T i)) = Polynomial.C κ * ∑ r ∈ Rs W, Polynomial.C (α r ⬝ᵥ z * α r i) * ln x z (g r) := fun i => by
    refine Polynomial.funext fun t => ?_
    have h1 := congrFun (congrArg (fun M => M *ᵥ z) (dT_eq hW hα hT hD hg (x + t • z))) i
    have h2 : (dT T (x + t • z) *ᵥ z) i = ∑ j, z j * eval (x + t • z) (pderiv j (T i)) := by
      rw [mulVec, dotProduct]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    simp only [smul_mulVec, sum_mulVec, Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at h1
    rw [h2] at h1
    rw [ln_der, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, ln_eval]
    rw [h1]
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [sub_mulVec, one_mulVec, refl_eq hW hα (mem_Rs.mp hr), sub_sub_cancel, Pi.smul_apply, smul_eq_mul]; ring
  have a3 : ∀ r, IsRefl r → α r ⬝ᵥ x ≠ 0 → (ln x z (g r)).coeff m = 0 := fun r hr hx => by
    have h1 : Polynomial.X ^ (m + 1) ∣ (Polynomial.C (α r ⬝ᵥ x) + Polynomial.C (α r ⬝ᵥ z) * Polynomial.X) * ln x z (g r) := by
      rw [← a1 r hr]
      exact Finset.dvd_sum fun s _ => Dvd.dvd.mul_left (Polynomial.X_pow_dvd_iff.mpr (H s)) _
    have h2 : IsCoprime (Polynomial.X : Polynomial ℂ) (Polynomial.C (α r ⬝ᵥ x) + Polynomial.C (α r ⬝ᵥ z) * Polynomial.X) := by
      refine ⟨-Polynomial.C ((α r ⬝ᵥ x)⁻¹ * (α r ⬝ᵥ z)), Polynomial.C (α r ⬝ᵥ x)⁻¹, ?_⟩
      have h3 : Polynomial.C (α r ⬝ᵥ x)⁻¹ * Polynomial.C (α r ⬝ᵥ x) = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hx, Polynomial.C_1]
      rw [Polynomial.C_mul]; linear_combination h3
    exact Polynomial.X_pow_dvd_iff.mp ((h2.pow_left (m := m + 1)).dvd_of_dvd_mul_left h1) m (Nat.lt_succ_self m)
  have a4 : ∀ r, IsRefl r → α r ⬝ᵥ x = 0 → α r ⬝ᵥ z * (ln x z (g r)).coeff m = α r ⬝ᵥ fun i => (ln x z (T i)).coeff (m + 1) := fun r hr hx => by
    have h1 := congrArg (fun p => Polynomial.coeff p (m + 1)) (a1 r hr)
    simp only [hx, map_zero, zero_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_X_mul] at h1
    exact h1.symm
  funext i
  have h1 := congrArg (fun p => Polynomial.coeff p m) (a2 i)
  simp only [Polynomial.coeff_derivative, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff] at h1
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  push_cast
  rw [h1, sum_mulVec, Finset.sum_apply]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' := mem_Rs.mp hr
  split_ifs with hx
  · rw [sub_mulVec, one_mulVec, refl_eq hW hα hr', sub_sub_cancel, Pi.smul_apply, smul_eq_mul, ← a4 r hr' hx]; ring
  · rw [a3 r hr' hx, mul_zero]

/-- If `T(x) = 0`, then `t^(kh+1)` divides `T(x + tz)` for each `z`. HAND PROOF: step (3). FIDELITY: an auxiliary statement, not printed. -/
theorem order_ge (hW : RealW W) (hα : IsRoots α) (hT : ∀ (w : W) x, Pm T (mat w *ᵥ x) = mat w *ᵥ Pm T x) {k h : ℕ} (hh : 0 < h)
    (hD : ∀ s, DunklZero α (((k : ℂ) * h + 1) / h) (T s)) {x z : Fin n → ℂ} (hx : ∀ s, eval x (T s) = 0) :
    ∀ m ≤ k * h + 1, ∀ i, ∀ d < m, (ln x z (T i)).coeff d = 0 := by
  classical
  intro m
  induction m with
  | zero => intro _ i d hd; exact absurd hd (Nat.not_lt_zero d)
  | succ m ih =>
    intro hm i d hd
    have ih' := ih (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hd with h1 | rfl
    · exact ih' i d h1
    rcases d with - | d
    · rw [Polynomial.coeff_zero_eq_eval_zero, ln_eval, zero_smul, add_zero, hx]
    have h1 := order_step hW hα hT hD d ih'
    by_contra hne
    set v : Fin n → ℂ := fun i => (ln x z (T i)).coeff (d + 1) with hv
    have hv0 : v ≠ 0 := fun h0 => hne (congrFun h0 i)
    have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    have hp : ((k : ℂ) * h + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k * h)
    have hκ : ((k : ℂ) * h + 1) / h ≠ 0 := div_ne_zero hp hh'
    have h2 := eig_int ((Rs W).filter fun r => α r ⬝ᵥ x = 0) hv0 (μ := (((k : ℂ) * h + 1) / h)⁻¹ * ((d + 1 : ℕ) : ℂ)) (by
      rw [mul_smul, h1, smul_smul, inv_mul_cancel₀ hκ, one_smul])
    exact no_eig (k := k) hh (Nat.succ_pos d) (by omega) h2 (by rw [mul_inv_cancel_left₀ hκ])

/-- If `T(x) = 0`, then `T(z + sx) = T(z)` for all `z` and `s`. HAND PROOF: step (4). FIDELITY: an auxiliary statement, not printed. -/
theorem shift (hW : RealW W) (hα : IsRoots α) (hT : ∀ (w : W) x, Pm T (mat w *ᵥ x) = mat w *ᵥ Pm T x) {k h : ℕ} (hh : 0 < h)
    (hhom : ∀ s, (T s).IsHomogeneous (k * h + 1)) (hD : ∀ s, DunklZero α (((k : ℂ) * h + 1) / h) (T s)) {x : Fin n → ℂ} (hx : ∀ s, eval x (T s) = 0)
    (z : Fin n → ℂ) (i : Fin n) (s : ℂ) : eval (z + s • x) (T i) = eval z (T i) := by
  have h1 := order_ge (z := z) hW hα hT hh hD hx (k * h + 1) le_rfl i
  have h2 : (ln x z (T i)).natDegree ≤ k * h + 1 := by
    have := MvPolynomial.aeval_natDegree_le (T i) (hhom i).totalDegree_le (fun i => Polynomial.C (x i) + Polynomial.C (z i) * Polynomial.X) (n := 1) fun j => by
      rw [add_comm]; exact Polynomial.natDegree_linear_le
    rw [mul_one] at this; exact this
  set c := (ln x z (T i)).coeff (k * h + 1) with hc
  have h3 : ln x z (T i) = Polynomial.C c * Polynomial.X ^ (k * h + 1) := by
    ext d
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rcases lt_trichotomy d (k * h + 1) with h4 | h4 | h4
    · rw [h1 d h4, ite_eq_right h4.ne, mul_zero]
    · rw [ite_eq_left h4, mul_one, h4]
    · rw [ite_eq_right h4.ne', mul_zero]; exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h2 h4)
  have h4 : ∀ s : ℂ, s ≠ 0 → eval (z + s • x) (T i) = c := fun s hs => by
    have h5 := congrArg (Polynomial.eval s⁻¹) h3
    rw [ln_eval, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at h5
    have h6 : z + s • x = s • (x + s⁻¹ • z) := by rw [smul_add, smul_inv_smul₀ hs, add_comm]
    rw [h6, NCL.Dat.hom_eval (hhom i), h5, mul_left_comm, ← mul_pow, mul_inv_cancel₀ hs, one_pow, mul_one]
  have h5 : Polynomial.X * (ln z x (T i) - Polynomial.C c) = 0 := Polynomial.funext fun s => by
    rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub, ln_eval, Polynomial.eval_C, Polynomial.eval_zero]
    by_cases hs : s = 0
    · rw [hs, zero_mul]
    · rw [h4 s hs, sub_self, mul_zero]
  have h6 := sub_eq_zero.mp ((mul_eq_zero.mp h5).resolve_left Polynomial.X_ne_zero)
  have h7 : ∀ s : ℂ, eval (z + s • x) (T i) = c := fun s => by rw [← ln_eval, h6, Polynomial.eval_C]
  have h8 := h7 0
  rw [zero_smul, add_zero] at h8
  rw [h7, h8]

/-- **0 is the only zero of `T_ϑ`** (Section 9.2). HAND PROOF: steps (1) to (5) in the head of the file. FIDELITY. Printed: "0 is its only zero". The Lean statement is for each map `T` with the listed properties of `T_ϑ`, for each `k ≥ 0`. -/
theorem only_zero (hW : RealW W) (hα : IsRoots α) (hT : ∀ (w : W) x, Pm T (mat w *ᵥ x) = mat w *ᵥ Pm T x) {k h : ℕ} (hh : 0 < h)
    (hhom : ∀ s, (T s).IsHomogeneous (k * h + 1)) (hD : ∀ s, DunklZero α (((k : ℂ) * h + 1) / h) (T s)) {s0 : Fin n} (h0 : T s0 ≠ 0)
    (x : Fin n → ℂ) (hx : ∀ s, eval x (T s) = 0) : x = 0 := by
  let U : Submodule ℂ (Fin n → ℂ) :=
    { carrier := {u | ∀ z i (s : ℂ), eval (z + s • u) (T i) = eval z (T i)}
      add_mem' := fun {a b} ha hb z i s => by rw [smul_add, ← add_assoc, hb, ha]
      zero_mem' := fun z i s => by rw [smul_zero, add_zero]
      smul_mem' := fun c u hu z i s => by rw [smul_smul]; exact hu z i _ }
  have hU : x ∈ U := fun z i s => shift hW hα hT hh hhom hD hx z i s
  have hinv : ∀ w : W, ∀ u ∈ U, mat w *ᵥ u ∈ U := fun w u hu z i s => by
    have e1 : mat w * mat w⁻¹ = 1 := by rw [← mat_mul, mul_inv_cancel, mat_one]
    have h2 : z + s • (mat w *ᵥ u) = mat w *ᵥ (mat w⁻¹ *ᵥ z + s • u) := by rw [mulVec_add, mulVec_smul, mulVec_mulVec, e1, one_mulVec]
    have h3 : Pm T (mat w⁻¹ *ᵥ z + s • u) = Pm T (mat w⁻¹ *ᵥ z) := funext fun j => hu _ j s
    have h4 : Pm T (z + s • (mat w *ᵥ u)) = Pm T z := by
      rw [h2, hT, h3, ← hT, mulVec_mulVec, e1, one_mulVec]
    exact congrFun h4 i
  rcases hW.crg.irr U hinv with h1 | h1
  · rw [h1] at hU; exact hU
  · refine absurd (MvPolynomial.funext fun y => ?_) h0
    have h2 : y ∈ U := by rw [h1]; trivial
    have h3 := h2 0 s0 1
    have h4 := NCL.Dat.hom_eval (hhom s0) 0 y
    rw [zero_smul, pow_succ, mul_zero, zero_mul] at h4
    rw [zero_add, one_smul, h4] at h3
    rw [h3, map_zero]

end StrongParking.CherednikZeros
