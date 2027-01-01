/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.ExampleS3

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Example 2.1 of the short parking paper (spine:ex:Theta): the bijection for `S_3`

NOTATION. As in `StrongParking.ExampleS3`: `Dih 3` is `S_3` on `ℂ^2`, `ζ = ze 3`, `c = cD 3 = diag(ζ⁻¹, ζ)`, `s_l = sD 3 l`, `s_l(z,w) = (ζ^(-l) w, ζ^l z)`.
-/

open MvPolynomial Module Matrix

namespace StrongParking.ShortPaper.SThree

open ComplexParking ComplexParking.Printed ComplexParking.PLP8

/-- the number `α = 4^(-1/3)` -/
noncomputable def al : ℂ := ((4 : ℝ) ^ (-1 / 3 : ℝ) : ℝ)

/-- HAND PROOF. `c` fixes only 0, so each element of `W` fixes `Fix(c)`. FIDELITY. `W_(Fix c) = W`. -/
theorem coset_c (u : Dih 3) : cosetFix u (cD 3) = Set.univ := by
  refine Set.eq_univ_of_forall fun g => ⟨u⁻¹ * g, fun y hy => ?_, by group⟩
  have h : (1 - mat (cD 3)) *ᵥ y = 0 := by rw [sub_mulVec, one_mulVec, hy, sub_self]
  have h0 : y = 0 := Matrix.eq_zero_of_mulVec_eq_zero (det_rot (inv_mul_cancel₀ (ze_ne 3)) (cD_mat 3) (c_ne_one le_rfl)) h
  rw [h0, mulVec_zero]

/-- HAND PROOF. The unit fixes all vectors. FIDELITY. `W_(Fix 1) = 1`. -/
theorem coset_one (u : Dih 3) : cosetFix u 1 = {u} := by
  ext g
  constructor
  · rintro ⟨t, ht, rfl⟩
    have : t = 1 := mat_ext fun y => ht y (by rw [ComplexParking.mat_one, one_mulVec])
    rw [this, mul_one]; rfl
  · rintro rfl
    exact ⟨1, fun y hy => hy, (mul_one _).symm⟩

/-- HAND PROOF. `s_l` fixes the vector `(1, ζ^l)`. A rotation `diag(a, b)` that fixes it is 1, and `s_m` fixes it only if `ζ^m = ζ^l`, that is, `s_m = s_l`. FIDELITY. `W_(Fix s_l) = {1, s_l}`. -/
theorem coset_s (u : Dih 3) (l : ℤ) : cosetFix u (sD 3 l) = {u, u * sD 3 l} := by
  have hz : ze 3 ^ l ≠ 0 := zpow_ne_zero _ (ze_ne 3)
  ext g
  constructor
  · rintro ⟨t, ht, rfl⟩
    have h := ht ![1, ze 3 ^ l] (by rw [sD_vec, inv_mul_cancel₀ hz, mul_one])
    rcases el_cases le_rfl t with ⟨a, b, hab, h1⟩ | ⟨m, rfl⟩
    · rw [h1, mv2] at h
      have h2 : a = 1 := by simpa using congrFun h 0
      have h3 : t = 1 := mat_inj (by
        rw [h1, ComplexParking.mat_one, h2, show b = 1 by rw [h2, one_mul] at hab; exact hab]
        ext i j; fin_cases i <;> fin_cases j <;> rfl)
      left; rw [h3, mul_one]
    · rw [sD_vec] at h
      have h2 : ze 3 ^ m = ze 3 ^ l := by simpa using congrFun h 1
      right; rw [(sD_eq_iff m l).mpr h2]; rfl
  · rintro (rfl | rfl)
    · exact ⟨1, fun y _ => by rw [ComplexParking.mat_one, one_mulVec], (mul_one _).symm⟩
    · exact ⟨_, fun y hy => hy, rfl⟩

/-- **Example 2.1 of the short paper, "The bijection".** The rule `(W; c, 1) ↦ (0,0)`, `({u}; 1, c) ↦ u(1,0)`, `(u{1,s_l}; s_l, s_(l-1)) ↦ u(α, αζ^l)` is a well-defined bijection from the 16 parking functions of `S_3` for `k = 1` onto the fixed points of
`Θ(z,w) = (z⁴ + 3zw³, w⁴ + 3z³w)`. It commutes with `W` and carries the rotation `g` to the multiplication by `ζ`.
HAND PROOF. This is Proposition 13.2 of the long paper (`proposition_points`) for `m = 3` and `k = 1`. In this case the table has three rows: the tuple `(c,1)` with the point 0, the tuple `(1,c)` with the point `(1,0)`, and the tuples `(s_l, s_(l-1))` with the points `4^(-1/3)(1, ζ^l)`.
The three cosets are `W`, `{u}` and `{u, u s_l}`, because `c` fixes only 0, `1` fixes all, and only 1 and `s_l` fix `(1, ζ^l)`. The formula for `Θ` is `example_Theta`.
FIDELITY. The printed rule, with the cosets written out as in the print, and the printed claim: bijection, commutes with `W`, and `g ↦ ζ`. `LPark (cD 3) 1` is `Park_c(1)`, `Ract` the action of `W`, `Rgen` the generator `g` of formula (1.2), and `α = 4^(-1/3)`.
The other sentences of the example are `ExampleS3.example_Theta`, `example_roots`, `example_labels`, `example_rotation`. -/
theorem example_bijection :
    ∃ Φ : Set (Dih 3) × (Fin 2 → Dih 3) → (Fin 2 → ℂ),
      Φ (Set.univ, ![cD 3, 1]) = ![0, 0] ∧
      (∀ u : Dih 3, Φ ({u}, ![1, cD 3]) = mat u *ᵥ ![1, 0]) ∧
      (∀ (u : Dih 3) (l : ℤ), Φ ({u, u * sD 3 l}, ![sD 3 l, sD 3 (l - 1)]) = mat u *ᵥ ![al, al * ze 3 ^ l]) ∧
      Set.BijOn Φ (LPark (cD 3) 1) {x | ![x 0 ^ 4 + 3 * x 0 * x 1 ^ 3, x 1 ^ 4 + 3 * x 0 ^ 3 * x 1] = x} ∧
      (∀ a ∈ LPark (cD 3) 1, ∃ u : Dih 3, a = (Set.univ, ![cD 3, 1]) ∨ a = ({u}, ![1, cD 3]) ∨ ∃ l : ℤ, a = ({u, u * sD 3 l}, ![sD 3 l, sD 3 (l - 1)])) ∧
      (∀ w, ∀ a ∈ LPark (cD 3) 1, Ract w a ∈ LPark (cD 3) 1 ∧ Φ (Ract w a) = mat w *ᵥ Φ a) ∧
      ∀ a ∈ LPark (cD 3) 1, Rgen (cD 3) a ∈ LPark (cD 3) 1 ∧ Φ (Rgen (cD 3) a) = ze 3 • Φ a := by
  obtain ⟨M0, M1, hM⟩ : ∃ M0 M1, IsPencil (fD 3) (θD 3) 1 M0 M1 := ⟨_, _, dih_pencil le_rfl⟩
  obtain ⟨-, -, -, Φ, h1, h2, h3, h4⟩ := proposition_points (m := 3) le_rfl (K := 0) hM
  have hT := (StrongParking.ExampleS3.example_Theta hM).2.1
  have hset : {x | Theta (fD 3) (θD 3) 1 3 M0 M1 (0 + 1) x = x} = {x : Fin 2 → ℂ | ![x 0 ^ 4 + 3 * x 0 * x 1 ^ 3, x 1 ^ 4 + 3 * x 0 ^ 3 * x 1] = x} := by
    ext x
    have := hT (x 0) (x 1)
    rw [← v2 x] at this
    change Theta _ _ _ _ _ _ 1 x = x ↔ _ = x
    rw [this]
  rw [hset] at h2
  have hom : om (0 + 1) 3 = ze 3 := by rw [om, ze]; norm_num
  have t1 : one (0 + 1) 0 (cD 3) = ![cD 3, 1] := by funext i; fin_cases i <;> rfl
  have t2 : one (0 + 1) 1 (cD 3) = ![1, cD 3] := by funext i; fin_cases i <;> rfl
  have t3 : ∀ l : ℤ, two (0 + 1) 0 1 (sD 3 l) (sD 3 (l - 1)) = ![sD 3 l, sD 3 (l - 1)] := fun l => by funext i; fin_cases i <;> rfl
  have w0 : wr 3 (0 + 1) (((1 : ℕ) : ℝ) - ((0 + 1 : ℕ) : ℝ)) = 1 := by rw [wr]; simp
  have r1 : Row 3 (0 + 1) ![cD 3, 1] ![0, 0] := by rw [← t1]; exact Row.r1
  have r2 : Row 3 (0 + 1) ![1, cD 3] ![1, 0] := by
    have := Row.r2 (m := 3) (k := 0 + 1) 1 le_rfl le_rfl
    rwa [w0, one_smul, t2] at this
  have r3 : ∀ l : ℤ, Row 3 (0 + 1) ![sD 3 l, sD 3 (l - 1)] ![al, al * ze 3 ^ l] := fun l => by
    have := Row.r3 (m := 3) (k := 0 + 1) 1 l le_rfl le_rfl
    rw [w0, mul_one, t3] at this
    have h5 : (((4 : ℝ) ^ (-1 / ((3 : ℕ) : ℝ)) : ℝ) : ℂ) • ![1, ze 3 ^ l] = ![al, al * ze 3 ^ l] := by
      rw [al]; funext i; fin_cases i <;> simp
    rwa [h5] at this
  refine ⟨Φ, ?_, fun u => ?_, fun u l => ?_, h2, fun a ha => ?_, h3, fun a ha => ?_⟩
  · have := h1 1 _ _ r1
    rw [ComplexParking.mat_one, one_mulVec] at this
    rw [← this]; congr 2; exact (coset_c 1).symm
  · rw [← h1 u _ _ r2]; congr 2; exact (coset_one u).symm
  · rw [← h1 u _ _ (r3 l)]; congr 2; exact (coset_s u l).symm
  · obtain ⟨⟨u, hu⟩, p, hp⟩ := (mem_park (m := 3) le_rfl a).mp ha
    obtain ⟨S, v⟩ := a
    refine ⟨u, ?_⟩
    change S = cosetFix u (v 0) at hu
    change Row 3 1 v p at hp
    rw [hu]
    cases hp with
    | r1 => left; refine Prod.ext ?_ t1; exact coset_c u
    | r2 j j1 j2 =>
      obtain rfl : j = 1 := le_antisymm j2 j1
      right; left; refine Prod.ext ?_ t2; exact coset_one u
    | r3 j l j1 j2 =>
      obtain rfl : j = 1 := le_antisymm j2 j1
      right; right; refine ⟨l, Prod.ext ?_ (t3 l)⟩; exact coset_s u l
    | r4 i j l i1 i2 i3 => omega
  · rw [← hom]; exact h4 a ha

end StrongParking.ShortPaper.SThree
