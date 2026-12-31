/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.ExampleS4

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Place: the paper "The Strong Parking Conjecture for reflection groups".

=== PRINTED TEXT
Text after Example 2.1:
With the coefficient $1$ in place of $2$ we get the map $(x^5+xy^2z^2,\ y^5+yx^2z^2,\ z^5+zx^2y^2)$. It is also a system, and it also has exactly $77$ fixed points. But their multiplicities are different: $53$ points are simple, and $24$ points have multiplicity three. The $24$ points are those with exactly one coordinate $0$ for which the squares of the other two coordinates are equal. The two systems have the same fixed points with $xyz = 0$, and their fixed points with $xyz \ne 0$ differ by a common factor.

=== HAND PROOF
Put X = x^2, Y = y^2, Z = z^2. Zeros: if xyz is not 0, then (XYZ)^2 = -(XYZ)^2, a contradiction; if a coordinate is 0, all are 0. Fixed points with xyz not 0: X^2+YZ = Y^2+XZ = Z^2+XY = 1, with the differences (X-Y)(X+Y-Z) = 0 and (Y-Z)(Y+Z-X) = 0. If one of the second factors is 0, then one of X, Y, Z is 0. So X = Y = Z and 2X^2 = 1: 16 points. With a coordinate 0 the other coordinates are 0 or fourth roots of unity: 61 points. At the 16 points the differential has the eigenvalues 5, 2, 2. At a point (0,y,z) it is diagonal with the entries y^2z^2, 5y^4, 5z^4, and y^2z^2 = 1 if and only if y^2 = z^2 (for y, z not 0). So 24 points are not simple. A permutation and factors with one common square carry (0,1,1) to each of them and commute with T, so all have the same multiplicity m, and 53 + 24m = 125 gives m = 3.

=== STATEMENTS
* second : the values of T1 are the printed ones; T1 is a system of degree 5 for the group W4 of the paper's example; it has 77 fixed points; 24 of them are Bad (one coordinate i is 0, the next one is not 0, and the squares of the two others are equal), and each has multiplicity 3; the 53 others have multiplicity 1; a point with a coordinate 0 is a fixed point of T1 if and only if it is one of Tex, the system of Example 2.1; there is r not 0 such that a point x with no coordinate 0 is a fixed point of T1 if and only if r x is one of Tex.

Differences. The two sets of fixed points are isomorphic with the action of W x C_4, because the multiplication by r commutes with the action; this is sets_isomorphic in the module SecondSystemLocalRing.

No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed statement.
* second : WEAKER than the whole text after Example 2.1. Missing: the local ring C[x]/(x^3), the isomorphism of the two sets of fixed points with the actions, and that no isomorphism preserves the multiplicities; these are local_ring, sets_isomorphic and not_determined in the module SecondSystemLocalRing. The equation 2x^4 = 1 is fixed_ne in this module.
-/

set_option autoImplicit false

open MvPolynomial Module Matrix

namespace StrongParking.NewSecond

open PARKDEGEN ComplexParking PARKSTRONG PLF1

/-! ## The multiplicity along a symmetry -/
theorem transport {T : Fin 3 → MvPolynomial (Fin 3) ℂ} [Module.Finite ℂ (MvPolynomial (Fin 3) ℂ ⧸ PARKSTRONG.pideal T)] (σ : Equiv.Perm (Fin 3)) (η : Fin 3 → ℂ) (h0 : ∀ i, η i ≠ 0)
    (hT : ∀ (x : Fin 3 → ℂ) (i : Fin 3), eval (fun i => η i * x (σ i)) (T i) = η i * eval x (T (σ i))) (v : Fin 3 → ℂ) :
    mult T v ≤ mult T (fun i => η i * v (σ i)) := by
  let φ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ := aeval fun i => C (η i) * X (σ i)
  have he : ∀ (x : Fin 3 → ℂ) (p : MvPolynomial (Fin 3) ℂ), eval x (φ p) = eval (fun i => η i * x (σ i)) p := fun x p => by
    simp only [φ]; rw [NCL.eval_aeval]; simp
  have hI : ∀ p : MvPolynomial (Fin 3) ℂ, p ∈ PARKSTRONG.pideal T → φ p ∈ PARKSTRONG.pideal T := by
    intro p hp
    have h1 : PARKSTRONG.pideal T ≤ (PARKSTRONG.pideal T).comap φ.toRingHom := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      have h2 : φ (T i - X i) = C (η i) * (T (σ i) - X (σ i)) := MvPolynomial.funext fun x => by
        rw [he, map_sub, hT, map_mul, map_sub, eval_C, eval_X, eval_X]; ring
      change φ (T i - X i) ∈ PARKSTRONG.pideal T
      rw [h2]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨σ i, rfl⟩)
    exact h1 hp
  have hs : Function.Surjective φ := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => exact ⟨C a, by simp [φ]⟩
    | add p q hp hq => obtain ⟨p', rfl⟩ := hp; obtain ⟨q', rfl⟩ := hq; exact ⟨p' + q', map_add _ _ _⟩
    | mul_X p j hp =>
      obtain ⟨p', rfl⟩ := hp
      refine ⟨p' * (C (η (σ.symm j))⁻¹ * X (σ.symm j)), ?_⟩
      have h3 : φ (C (η (σ.symm j))⁻¹ * X (σ.symm j)) = X j := MvPolynomial.funext fun x => by
        rw [he]; simp [h0]
      rw [map_mul, h3]
  set w : Fin 3 → ℂ := fun i => η i * v (σ i) with hw
  have hk : LinearMap.ker (cl T w).toLinearMap ≤ LinearMap.ker ((cl T v).comp φ).toLinearMap := by
    intro p hp
    obtain ⟨s, h1, h2⟩ := cl_eq_zero.mp (show cl T w p = 0 from hp)
    refine (cl_eq_zero.mpr ⟨φ s, by rw [he]; exact h1, by rw [← map_mul]; exact hI _ h2⟩ : cl T v (φ p) = 0)
  have hw0 : Function.Surjective (cl T w).toLinearMap := cl_surj
  have hv0 : Function.Surjective ((cl T v).comp φ).toLinearMap := (cl_surj (T := T) (v := v)).comp hs
  have : IsArtinianRing (MvPolynomial (Fin 3) ℂ ⧸ PARKSTRONG.pideal T) := IsArtinianRing.of_finite ℂ _
  have : Module.Finite ℂ (Localization (denom T w)) :=
    Module.Finite.of_surjective (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin 3) ℂ ⧸ PARKSTRONG.pideal T) (Localization (denom T w))).toLinearMap (IsArtinianRing.localization_surjective (denom T w) (Localization (denom T w)))
  let e1 := (cl T w).toLinearMap.quotKerEquivOfSurjective hw0
  let e2 := ((cl T v).comp φ).toLinearMap.quotKerEquivOfSurjective hv0
  have : Module.Finite ℂ (MvPolynomial (Fin 3) ℂ ⧸ LinearMap.ker (cl T w).toLinearMap) := Module.Finite.equiv e1.symm
  have h1 := LinearMap.finrank_le_finrank_of_surjective (f := Submodule.factor hk) (Submodule.factor_surjective hk)
  rw [e1.finrank_eq, e2.finrank_eq] at h1
  exact h1

/-! ## The system -/
/-- the system `(x⁵ + x y² z², y⁵ + y x² z², z⁵ + z x² y²)` -/
noncomputable def T1 : Fin 3 → MvPolynomial (Fin 3) ℂ :=
  ![X 0 ^ 5 + X 0 * X 1 ^ 2 * X 2 ^ 2, X 1 ^ 5 + X 1 * X 0 ^ 2 * X 2 ^ 2, X 2 ^ 5 + X 2 * X 0 ^ 2 * X 1 ^ 2]

theorem ev1 (x : Fin 3 → ℂ) : eval x (T1 0) = x 0 ^ 5 + x 0 * x 1 ^ 2 * x 2 ^ 2 ∧ eval x (T1 1) = x 1 ^ 5 + x 1 * x 0 ^ 2 * x 2 ^ 2 ∧ eval x (T1 2) = x 2 ^ 5 + x 2 * x 0 ^ 2 * x 1 ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [T1]

theorem hom : ∀ i, (T1 i).IsHomogeneous 5 := by
  have x : ∀ i : Fin 3, ∀ k : ℕ, ((X i : MvPolynomial (Fin 3) ℂ) ^ k).IsHomogeneous k := fun i k => by simpa using (isHomogeneous_X ℂ i).pow k
  have key : ∀ i j k : Fin 3, (X i ^ 5 + X i * X j ^ 2 * X k ^ 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 5 := fun i j k =>
    (x i 5).add (by simpa using (((x i 1)).mul (x j 2)).mul (x k 2))
  exact all3 (key 0 1 2) (key 1 0 2) (key 2 0 1)

theorem zero (x : Fin 3 → ℂ) (h : ∀ i, eval x (T1 i) = 0) : x = 0 := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  rw [(ev1 x).1] at h0; rw [(ev1 x).2.1] at h1; rw [(ev1 x).2.2] at h2
  have p5 : ∀ {z : ℂ}, z ^ 5 = 0 → z = 0 := fun h => pow_eq_zero_iff (n := 5) (by norm_num) |>.mp h
  have hp : (x 0 * x 1 * x 2) ^ 5 = 0 := by
    have e0 : x 0 ^ 5 = -(x 0 * x 1 ^ 2 * x 2 ^ 2) := by linear_combination h0
    have e1 : x 1 ^ 5 = -(x 1 * x 0 ^ 2 * x 2 ^ 2) := by linear_combination h1
    have e2 : x 2 ^ 5 = -(x 2 * x 0 ^ 2 * x 1 ^ 2) := by linear_combination h2
    have h3 : (x 0 * x 1 * x 2) ^ 5 = -(x 0 * x 1 * x 2) ^ 5 := by
      calc (x 0 * x 1 * x 2) ^ 5 = x 0 ^ 5 * x 1 ^ 5 * x 2 ^ 5 := by ring
        _ = _ := by rw [e0, e1, e2]; ring
    linear_combination h3 / 2
  have hq := p5 hp
  rcases mul_eq_zero.mp hq with hq | hq
  · rcases mul_eq_zero.mp hq with hq | hq
    · exact funext (all3 hq (p5 (by rw [hq] at h1; linear_combination h1)) (p5 (by rw [hq] at h2; linear_combination h2)))
    · exact funext (all3 (p5 (by rw [hq] at h0; linear_combination h0)) hq (p5 (by rw [hq] at h2; linear_combination h2)))
  · exact funext (all3 (p5 (by rw [hq] at h0; linear_combination h0)) (p5 (by rw [hq] at h1; linear_combination h1)) hq)

/-- `T` commutes with a permutation followed by a diagonal matrix whose entries have one common square of square `1` -/
theorem comm (σ : Equiv.Perm (Fin 3)) (η : Fin 3 → ℂ) {t : ℂ} (h2 : ∀ i, η i ^ 2 = t) (ht : t ^ 2 = 1) (x : Fin 3 → ℂ) (i : Fin 3) :
    eval (fun i => η i * x (σ i)) (T1 i) = η i * eval x (T1 (σ i)) := by
  have hf : ∀ i, η i ^ 5 = η i := fun i => by linear_combination (η i ^ 3 + η i * t) * h2 i + η i * ht
  have key : ∀ σ : Equiv.Perm (Fin 3), (∀ x : Fin 3 → ℂ, ∀ i, eval (fun i => x (σ i)) (T1 i) = eval x (T1 (σ i))) := by
    have h : ∀ σ : Equiv.Perm (Fin 3), ∃ a b c : Fin 3, σ 0 = a ∧ σ 1 = b ∧ σ 2 = c ∧ ((a, b, c) = (0, 1, 2) ∨ (a, b, c) = (0, 2, 1) ∨ (a, b, c) = (1, 0, 2) ∨ (a, b, c) = (1, 2, 0) ∨ (a, b, c) = (2, 0, 1) ∨ (a, b, c) = (2, 1, 0)) := by decide
    intro σ x
    obtain ⟨a, b, c, e0, e1, e2, h⟩ := h σ
    refine all3 ?_ ?_ ?_
    · rw [e0, (ev1 _).1, e0, e1, e2]
      rcases h with h | h | h | h | h | h <;> cases h <;> simp only [(ev1 x).1, (ev1 x).2.1, (ev1 x).2.2] <;> ring
    · rw [e1, (ev1 _).2.1, e0, e1, e2]
      rcases h with h | h | h | h | h | h <;> cases h <;> simp only [(ev1 x).1, (ev1 x).2.1, (ev1 x).2.2] <;> ring
    · rw [e2, (ev1 _).2.2, e0, e1, e2]
      rcases h with h | h | h | h | h | h <;> cases h <;> simp only [(ev1 x).1, (ev1 x).2.1, (ev1 x).2.2] <;> ring
  rw [← key σ x i]
  have hq : t * t = 1 := by rw [← ht]; ring
  revert i
  refine all3 ?_ ?_ ?_
  · rw [(ev1 _).1, (ev1 _).1]; simp only [mul_pow, h2, hf]; linear_combination (η 0 * x (σ 0) * x (σ 1) ^ 2 * x (σ 2) ^ 2) * hq
  · rw [(ev1 _).2.1, (ev1 _).2.1]; simp only [mul_pow, h2, hf]; linear_combination (η 1 * x (σ 1) * x (σ 0) ^ 2 * x (σ 2) ^ 2) * hq
  · rw [(ev1 _).2.2, (ev1 _).2.2]; simp only [mul_pow, h2, hf]; linear_combination (η 2 * x (σ 2) * x (σ 0) ^ 2 * x (σ 1) ^ 2) * hq

/-! ## The fixed points -/
theorem fixed_ne {x : Fin 3 → ℂ} (h : ∀ i, x i ≠ 0) : x ∈ VT T1 ↔ x 0 ^ 4 = 1 / 2 ∧ x 1 ^ 2 = x 0 ^ 2 ∧ x 2 ^ 2 = x 0 ^ 2 := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  constructor
  · intro hx
    have e0 : eval x (T1 0) = x 0 := hx 0
    have e1 : eval x (T1 1) = x 1 := hx 1
    have e2 : eval x (T1 2) = x 2 := hx 2
    rw [(ev1 x).1] at e0; rw [(ev1 x).2.1] at e1; rw [(ev1 x).2.2] at e2
    have q0 : (x 0 ^ 2) ^ 2 + x 1 ^ 2 * x 2 ^ 2 = 1 := mul_left_cancel₀ h0 (by linear_combination e0)
    have q1 : (x 1 ^ 2) ^ 2 + x 0 ^ 2 * x 2 ^ 2 = 1 := mul_left_cancel₀ h1 (by linear_combination e1)
    have q2 : (x 2 ^ 2) ^ 2 + x 0 ^ 2 * x 1 ^ 2 = 1 := mul_left_cancel₀ h2 (by linear_combination e2)
    have hn0 : x 0 ^ 2 ≠ 0 := pow_ne_zero 2 h0
    have hn1 : x 1 ^ 2 ≠ 0 := pow_ne_zero 2 h1
    have hn2 : x 2 ^ 2 ≠ 0 := pow_ne_zero 2 h2
    have ha : x 0 ^ 4 = (x 0 ^ 2) ^ 2 := by ring
    rw [ha]
    generalize x 0 ^ 2 = A at *
    generalize x 1 ^ 2 = B at *
    generalize x 2 ^ 2 = D at *
    have d1 : (A - B) * (A + B - D) = 0 := by linear_combination q0 - q1
    have d2 : (B - D) * (B + D - A) = 0 := by linear_combination q1 - q2
    have fin : B = A ∧ D = A := by
      rcases mul_eq_zero.mp d1 with g1 | g1
      · rcases mul_eq_zero.mp d2 with g2 | g2
        · exact ⟨by linear_combination -g1, by linear_combination -g1 - g2⟩
        · exact absurd (by linear_combination g2 + g1) hn2
      · rcases mul_eq_zero.mp d2 with g2 | g2
        · exact absurd (by linear_combination g1 - g2) hn0
        · exact absurd (by linear_combination (g1 + g2) / 2) hn1
    exact ⟨by linear_combination q0 / 2 - D / 2 * fin.1 - A / 2 * fin.2, fin.1, fin.2⟩
  · rintro ⟨a, b, c⟩
    refine all3 ?_ ?_ ?_
    · rw [(ev1 _).1, b, c]; linear_combination 2 * x 0 * a
    · rw [(ev1 _).2.1, c]; linear_combination 2 * x 1 * a + x 1 * (x 1 ^ 2 + x 0 ^ 2) * b
    · rw [(ev1 _).2.2, b]; linear_combination 2 * x 2 * a + x 2 * (x 2 ^ 2 + x 0 ^ 2) * c

theorem fixed_zero {x : Fin 3 → ℂ} (h : ∃ i, x i = 0) : x ∈ VT T1 ↔ ∀ i, x i = 0 ∨ x i ^ 4 = 1 := by
  have q : x 0 * x 1 * x 2 = 0 := by
    obtain ⟨i, hi⟩ := h
    revert i; refine all3 ?_ ?_ ?_ <;> intro hi <;> rw [hi] <;> ring
  have e : ∀ i, eval x (T1 i) = x i ^ 5 := by
    refine all3 ?_ ?_ ?_
    · rw [(ev1 _).1]; linear_combination x 1 * x 2 * q
    · rw [(ev1 _).2.1]; linear_combination x 0 * x 2 * q
    · rw [(ev1 _).2.2]; linear_combination x 0 * x 1 * q
  refine forall_congr' fun i => ?_
  rw [e]
  constructor
  · intro h
    by_cases h0 : x i = 0
    · exact Or.inl h0
    · exact Or.inr (mul_left_cancel₀ h0 (by linear_combination h))
  · rintro (h | h)
    · rw [h]; norm_num
    · linear_combination x i * h

/-- the points with exactly one coordinate 0 and with equal squares of the two others -/
def Bad (x : Fin 3 → ℂ) : Prop := ∃ i : Fin 3, x i = 0 ∧ x (i + 1) ≠ 0 ∧ x (i + 2) ^ 2 = x (i + 1) ^ 2

theorem val_sq (a b : Fin 5) (ha : a ≠ 0) (hb : b ≠ 0) : val b ^ 2 = val a ^ 2 ↔ a.1 % 2 = b.1 % 2 := by
  fin_cases a <;> fin_cases b <;> simp_all [val] <;> norm_num

theorem card_bad : {x | x ∈ VT T1 ∧ Bad x}.ncard = 24 := by
  let G : Finset (Fin 3 → Fin 5) := Finset.univ.filter fun p => ∃ i : Fin 3, p i = 0 ∧ p (i + 1) ≠ 0 ∧ p (i + 2) ≠ 0 ∧ (p (i + 1)).1 % 2 = (p (i + 2)).1 % 2
  have hB : ∀ p : Fin 3 → Fin 5, p ∈ G ↔ Bad fun i => val (p i) := fun p => by
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, Bad]
    refine exists_congr fun i => ?_
    have b := val_ne (p (i + 1))
    rw [val_ne]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, fun h => h2 (b.mp h), (val_sq _ _ h2 h3).mpr h4⟩
    · rintro ⟨h1, h2', h3⟩
      have h2 : p (i + 1) ≠ 0 := fun h => h2' (b.mpr h)
      have h4 : p (i + 2) ≠ 0 := fun h => h2 ((val_ne _).mp (pow_eq_zero_iff two_ne_zero |>.mp (by rw [← h3, h]; simp [val])))
      exact ⟨h1, h2, h4, (val_sq _ _ h2 h4).mp h3⟩
  have e : {x | x ∈ VT T1 ∧ Bad x} = (fun (p : Fin 3 → Fin 5) i => val (p i)) '' (G : Set (Fin 3 → Fin 5)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := (fixed_zero (by obtain ⟨i, hi, -⟩ := h2; exact ⟨i, hi⟩)).mp h1
      choose p hp using fun j => (val_iff _).mp (h3 j)
      have hp' : (fun i => val (p i)) = x := funext hp
      exact ⟨p, (hB p).mpr (by rw [hp']; exact h2), hp'⟩
    · rintro ⟨p, h1, rfl⟩
      have h2 := (hB p).mp h1
      exact ⟨(fixed_zero (by obtain ⟨i, hi, -⟩ := h2; exact ⟨i, hi⟩)).mpr fun i => (val_iff _).mpr ⟨_, rfl⟩, h2⟩
  rw [e, Set.ncard_image_of_injective _ fun p q h => funext fun i => val_inj (congrFun h i), Set.ncard_coe_finset]
  decide +kernel

/-! ## The differentials -/
theorem J_eq (x : Fin 3 → ℂ) : (Matrix.of fun i j => eval x (pderiv j (T1 i))) = !![5 * x 0 ^ 4 + x 1 ^ 2 * x 2 ^ 2, 2 * x 0 * x 1 * x 2 ^ 2, 2 * x 0 * x 1 ^ 2 * x 2;
    2 * x 0 * x 1 * x 2 ^ 2, 5 * x 1 ^ 4 + x 0 ^ 2 * x 2 ^ 2, 2 * x 0 ^ 2 * x 1 * x 2;
    2 * x 0 * x 1 ^ 2 * x 2, 2 * x 0 ^ 2 * x 1 * x 2, 5 * x 2 ^ 4 + x 0 ^ 2 * x 1 ^ 2] := by
  have d : ∀ i j : Fin 3, pderiv i (X j : MvPolynomial (Fin 3) ℂ) = if i = j then 1 else 0 := fun i j => by rw [pderiv_X, Pi.single_apply]; simp only [eq_comm]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T1, Derivation.leibniz, Derivation.leibniz_pow, d] <;> ring

theorem simple_zero {x : Fin 3 → ℂ} (hx : x ∈ VT T1) (h : ∃ i, x i = 0) (hb : ¬ Bad x) (v : Fin 3 → ℂ) (hv : (Matrix.of fun i j => eval x (pderiv j (T1 i))) *ᵥ v = v) : v = 0 := by
  have h4 := (fixed_zero h).mp hx
  have q : x 0 * x 1 * x 2 = 0 := by
    obtain ⟨i, hi⟩ := h
    revert i; refine all3 ?_ ?_ ?_ <;> intro hi <;> rw [hi] <;> ring
  have key : ∀ a b c : ℂ, (a = 0 ∨ a ^ 4 = 1) → (b = 0 ∨ b ^ 4 = 1) → (c = 0 ∨ c ^ 4 = 1) → a * b * c = 0 → (a = 0 → b ≠ 0 → c ^ 2 ≠ b ^ 2) → 5 * a ^ 4 + b ^ 2 * c ^ 2 - 1 ≠ 0 := by
    intro a b c ha hb hc h0 hn h1
    rcases ha with ha | ha
    · have h2 : b ^ 2 * c ^ 2 = 1 := by rw [ha] at h1; linear_combination h1
      have hb0 : b ≠ 0 := fun h => by rw [h] at h2; norm_num at h2
      have hb4 := hb.resolve_left hb0
      exact hn ha hb0 (mul_left_cancel₀ (pow_ne_zero 2 hb0) (by linear_combination h2 - hb4))
    · have ha0 : a ≠ 0 := fun h => by rw [h] at ha; norm_num at ha
      have h2 : b * c = 0 := (mul_eq_zero.mp (by linear_combination h0 : a * (b * c) = 0)).resolve_left ha0
      have h3 : (4 : ℂ) = 0 := by linear_combination h1 - 5 * ha - (b * c) * h2
      norm_num at h3
  have e : ∀ i, ((Matrix.of fun i j => eval x (pderiv j (T1 i))) *ᵥ v) i = v i := fun i => congrFun hv i
  have e0 := e 0; have e1 := e 1; have e2 := e 2
  rw [mv3, J_eq] at e0 e1 e2
  simp at e0 e1 e2
  refine funext (all3 ?_ ?_ ?_)
  · exact (mul_eq_zero.mp (by linear_combination e0 - 2 * x 2 * q * v 1 - 2 * x 1 * q * v 2 : (5 * x 0 ^ 4 + x 1 ^ 2 * x 2 ^ 2 - 1) * v 0 = 0)).resolve_left
      (key _ _ _ (h4 0) (h4 1) (h4 2) q fun a b c => hb ⟨0, a, b, c⟩)
  · exact (mul_eq_zero.mp (by linear_combination e1 - 2 * x 2 * q * v 0 - 2 * x 0 * q * v 2 : (5 * x 1 ^ 4 + x 2 ^ 2 * x 0 ^ 2 - 1) * v 1 = 0)).resolve_left
      (key _ _ _ (h4 1) (h4 2) (h4 0) (by linear_combination q) fun a b c => hb ⟨1, a, b, c⟩)
  · exact (mul_eq_zero.mp (by linear_combination e2 - 2 * x 1 * q * v 0 - 2 * x 0 * q * v 1 : (5 * x 2 ^ 4 + x 0 ^ 2 * x 1 ^ 2 - 1) * v 2 = 0)).resolve_left
      (key _ _ _ (h4 2) (h4 0) (h4 1) (by linear_combination q) fun a b c => hb ⟨2, a, b, c⟩)

theorem simple_ne {x : Fin 3 → ℂ} (hx : x ∈ VT T1) (h : ∀ i, x i ≠ 0) (v : Fin 3 → ℂ) (hv : (Matrix.of fun i j => eval x (pderiv j (T1 i))) *ᵥ v = v) : v = 0 := by
  obtain ⟨a, b, c⟩ := (fixed_ne h).mp hx
  have e : ∀ i, ((Matrix.of fun i j => eval x (pderiv j (T1 i))) *ᵥ v) i = v i := fun i => congrFun hv i
  have e0 := e 0; have e1 := e 1; have e2 := e 2
  rw [mv3, J_eq] at e0 e1 e2
  simp at e0 e1 e2
  have sg : ∀ t : ℂ, t ^ 2 = x 0 ^ 2 → ∃ r : ℂ, r ^ 2 = 1 ∧ t = r * x 0 := fun t ht => by
    rcases sq_cases ht with h | h
    · exact ⟨1, by norm_num, by rw [h, one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [h]; ring⟩
  obtain ⟨r, q1, p1⟩ := sg _ b
  obtain ⟨t, q2, p2⟩ := sg _ c
  rw [p1, p2] at e0 e1 e2
  have w0 : 2 * v 0 + r * v 1 + t * v 2 = 0 := by
    linear_combination e0 - (6 * v 0 + 2 * r * v 1 + 2 * t * v 2) * a - x 0 ^ 4 * v 0 * (t ^ 2 * q1 + q2) - 2 * r * x 0 ^ 4 * v 1 * q2 - 2 * t * x 0 ^ 4 * v 2 * q1
  have w1 : 2 * v 1 + r * v 0 + r * t * v 2 = 0 := by
    linear_combination e1 - (2 * r * v 0 + 6 * v 1 + 2 * r * t * v 2) * a - 2 * r * x 0 ^ 4 * v 0 * q2 - x 0 ^ 4 * v 1 * (5 * (r ^ 2 + 1) * q1 + q2)
  have w2 : 2 * v 2 + t * v 0 + r * t * v 1 = 0 := by
    linear_combination e2 - (2 * t * v 0 + 2 * r * t * v 1 + 6 * v 2) * a - 2 * t * x 0 ^ 4 * v 0 * q1 - x 0 ^ 4 * v 2 * (5 * (t ^ 2 + 1) * q2 + q1)
  have v0 : v 0 = 0 := by
    linear_combination (3 / 4) * w0 - (r / 4) * w1 - (t / 4) * w2 + (v 0 / 4 + t * v 2 / 4) * q1 + (v 0 / 4 + r * v 1 / 4) * q2
  exact funext (all3 v0 (by change v 1 = 0; linear_combination w1 - r * w0 + r * v0 + v 1 * q1) (by change v 2 = 0; linear_combination w2 - t * w0 + t * v0 + v 2 * q2))

/-! ## The multiplicities -/
theorem p0_iff (i k : Fin 3) : (![0, 1, 1] : Fin 3 → ℂ) (Equiv.swap 0 i k) = if k = i then 0 else 1 := by
  fin_cases i <;> fin_cases k <;> simp [Equiv.swap_apply_def]

theorem mult_bad {x : Fin 3 → ℂ} (hx : x ∈ VT T1) (hb : Bad x) : mult T1 x = mult T1 ![0, 1, 1] := by
  have := (quot_finrank (by norm_num) hom zero).1
  obtain ⟨i, h0, h1, h2⟩ := hb
  have h4 : x (i + 1) ^ 4 = 1 := ((fixed_zero ⟨i, h0⟩).mp hx (i + 1)).resolve_left h1
  set η : Fin 3 → ℂ := fun k => if k = i then x (i + 1) else x k with hη
  have cov : ∀ k : Fin 3, k = i ∨ k = i + 1 ∨ k = i + 2 := (by decide : ∀ i k : Fin 3, k = i ∨ k = i + 1 ∨ k = i + 2) i
  have ne2 : i + 2 ≠ i := (by decide : ∀ i : Fin 3, i + 2 ≠ i) i
  have e2 : ∀ k, η k ^ 2 = x (i + 1) ^ 2 := fun k => by
    rcases cov k with rfl | rfl | rfl
    · simp [hη]
    · simp [hη]
    · simp only [hη, ite_eq_right ne2]; exact h2
  have ht : (x (i + 1) ^ 2) ^ 2 = 1 := by linear_combination h4
  have hn : ∀ k, η k ≠ 0 := fun k h => h1 (pow_eq_zero_iff two_ne_zero |>.mp (by rw [← e2 k, h]; norm_num))
  have hxe : x = fun k => η k * (![0, 1, 1] : Fin 3 → ℂ) (Equiv.swap 0 i k) := funext fun k => by
    rw [p0_iff]
    by_cases hk : k = i
    · simp [hk, h0]
    · simp [hη, hk]
  refine le_antisymm ?_ ?_
  · have h5 := transport (T := T1) (Equiv.swap 0 i) (fun k => (η (Equiv.swap 0 i k))⁻¹) (fun k => inv_ne_zero (hn _))
      (comm _ _ (t := (x (i + 1) ^ 2)⁻¹) (fun k => by rw [inv_pow, e2]) (by rw [inv_pow, ht, inv_one])) x
    have h6 : (fun k => (η (Equiv.swap 0 i k))⁻¹ * x (Equiv.swap 0 i k)) = ![0, 1, 1] := funext fun k => by
      rw [congrFun hxe (Equiv.swap 0 i k), Equiv.swap_apply_self, inv_mul_cancel_left₀ (hn _)]
    rwa [h6] at h5
  · have h5 := transport (T := T1) (Equiv.swap 0 i) η hn (comm _ _ e2 ht) ![0, 1, 1]
    rwa [← hxe] at h5

theorem system : IsSystem (P6R95.cx W4) 5 T1 := by
  refine ⟨⟨hom, fun w x => ?_⟩, zero⟩
  obtain ⟨w, rfl⟩ := HXP6R95Aux.e_surj w
  rw [mat_eq]
  obtain ⟨σ, ε, h1, -, h3⟩ := shape w
  have h4 : C86.cM W4 w *ᵥ x = fun i => ε i * x (σ i) := funext (h3 x)
  funext i
  rw [h3, h4]
  exact comm σ ε (t := 1) (fun i => by rcases h1 i with h | h <;> rw [h] <;> norm_num) (by norm_num) x i

/-- **the second system in rank three** -/
theorem second :
    (∀ x y z : ℂ, (fun i => eval ![x, y, z] (T1 i)) = ![x ^ 5 + x * y ^ 2 * z ^ 2, y ^ 5 + y * x ^ 2 * z ^ 2, z ^ 5 + z * x ^ 2 * y ^ 2]) ∧
    IsSystem (P6R95.cx W4) 5 T1 ∧ (VT T1).ncard = 77 ∧
    {x | x ∈ VT T1 ∧ Bad x}.ncard = 24 ∧ (∀ x ∈ VT T1, Bad x → mult T1 x = 3) ∧
    {x | x ∈ VT T1 ∧ ¬ Bad x}.ncard = 53 ∧ (∀ x ∈ VT T1, ¬ Bad x → mult T1 x = 1) ∧
    (∀ x : Fin 3 → ℂ, (∃ i, x i = 0) → (x ∈ VT T1 ↔ x ∈ VT Tex)) ∧
    ∃ r : ℂ, r ≠ 0 ∧ ∀ x : Fin 3 → ℂ, (∀ i, x i ≠ 0) → (x ∈ VT T1 ↔ r • x ∈ VT Tex) := by
  classical
  have hq := (quot_finrank (by norm_num) hom zero).1
  have hfin := VT_finite (by norm_num) hom zero
  have hsum := sum_mult (by norm_num) hom zero
  obtain ⟨F2, c2, m2⟩ := exists_F2
  have half : ∀ x : Fin 3 → ℂ, x 0 ^ 4 = 1 / 2 → x 1 ^ 2 = x 0 ^ 2 → x 2 ^ 2 = x 0 ^ 2 → ∀ i, x i ≠ 0 := fun x a b c => by
    have h0 : x 0 ≠ 0 := fun h => by rw [h] at a; norm_num at a
    exact all3 h0 (fun h => h0 (by rw [h] at b; exact pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination -b)))
      (fun h => h0 (by rw [h] at c; exact pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination -c)))
  have hE : hfin.toFinset = F1 ∪ F2 := by
    ext x
    rw [hfin.mem_toFinset, Finset.mem_union, mem_F1, m2]
    by_cases h : ∃ i, x i = 0
    · rw [fixed_zero h]
      exact ⟨fun h1 => Or.inl ⟨h, h1⟩, fun h1 => h1.elim (fun h2 => h2.2) fun ⟨a, b, c⟩ => by obtain ⟨i, hi⟩ := h; exact absurd hi (half x a b c i)⟩
    · have h' := not_exists.mp h
      rw [fixed_ne h']
      exact ⟨Or.inr, fun h1 => h1.elim (fun h2 => absurd h2.1 h) id⟩
  have hdis : Disjoint F1 F2 := by
    rw [Finset.disjoint_left]; intro x h1 h2
    obtain ⟨⟨i, hi⟩, -⟩ := (mem_F1 x).mp h1
    obtain ⟨a, b, c⟩ := (m2 x).mp h2
    exact half x a b c i hi
  have hcard : hfin.toFinset.card = 77 := by
    rw [hE, Finset.card_union_of_disjoint hdis, c2, F1, Finset.card_map, card_I1]
  have h77 : (VT T1).ncard = 77 := by rw [Set.ncard_eq_toFinset_card _ hfin, hcard]
  have s1 : ∀ x ∈ VT T1, ¬ Bad x → mult T1 x = 1 := fun x hx hb => (mult_eq_one_iff hx).mpr fun u hu => by
    by_cases h : ∃ i, x i = 0
    · exact simple_zero hx h hb u hu
    · exact simple_ne hx (not_exists.mp h) u hu
  have b24 : (hfin.toFinset.filter Bad).card = 24 := by
    rw [← card_bad, ← Set.ncard_coe_finset]; congr 1; ext x; simp
  have b53 : (hfin.toFinset.filter fun x => ¬ Bad x).card = 53 := by
    have := Finset.card_filter_add_card_filter_not (s := hfin.toFinset) Bad
    omega
  have hm : mult T1 ![0, 1, 1] = 3 := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin, ← Finset.sum_filter_add_sum_filter_not _ Bad] at hsum
    rw [Finset.sum_congr rfl fun x hx => mult_bad (hfin.mem_toFinset.mp (Finset.mem_filter.mp hx).1) (Finset.mem_filter.mp hx).2,
      Finset.sum_congr rfl fun x hx => s1 x (hfin.mem_toFinset.mp (Finset.mem_filter.mp hx).1) (Finset.mem_filter.mp hx).2, Finset.sum_const, Finset.sum_const, b24, b53] at hsum
    simp only [smul_eq_mul] at hsum
    omega
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (2 / 3 : ℂ) (n := 4) (by norm_num)
  have r0 : r ≠ 0 := by rintro rfl; norm_num at hr
  refine ⟨fun x y z => ?_, system, h77, card_bad, fun x hx hb => (mult_bad hx hb).trans hm, ?_, s1, fun x h => (fixed_zero h).trans (ExampleS4.fixed_zero h).symm, r, r0, fun x h => ?_⟩
  · refine funext (all3 ?_ ?_ ?_)
    · exact (ev1 _).1
    · exact (ev1 _).2.1
    · exact (ev1 _).2.2
  · rw [← b53, ← Set.ncard_coe_finset]; congr 1; ext x; simp
  · rw [fixed_ne h, ExampleS4.fixed_ne (x := r • x) fun i => mul_ne_zero r0 (h i)]
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, hr]
    refine and_congr ⟨fun a => by rw [a]; norm_num, fun a => by linear_combination a / 2⟩ (and_congr ?_ ?_) <;> exact (mul_right_inj' (pow_ne_zero 2 r0)).symm

end StrongParking.NewSecond
