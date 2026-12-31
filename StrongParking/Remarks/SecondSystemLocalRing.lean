/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.SecondSystemS4

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Place: the text after Example 2.1.

=== PRINTED TEXT, IN A LONGER FORM THAN IN THE PAPER
"With the coefficient 1 in the place of 2 we get the map (x^5+xy^2z^2, y^5+yx^2z^2, z^5+zx^2y^2). [...] 24 points have multiplicity three. The 24 points are those with exactly one coordinate 0 for which the other two coordinates have equal squares. For example, near (0,1,1) the equations give Y = Z and Y^2 + XY = 1, and then x(X^2 + YZ - 1) = xX(X-Y). So the local ring is C[x]/(x^3). The two sets of fixed points agree at the points with xyz = 0, and at the other points they differ by a common factor. So they are isomorphic as sets with the action of W x C_4, and this action does not determine the multiplicities."

=== HAND PROOF
(a) Let p be one of the 24 points, p_i = 0, and let s = p_j^2 = p_k^2 for the two other indices, so s^2 = 1. Put A = C[t]/(t^3). The substitution x_i = t, x_j = p_j (1 - s t^2/4), x_k = p_k (1 - s t^2/4) satisfies the three equations T(x) = x in A: the equation i is t^5 + t s^2 (1 - s t^2/4)^4 - t = 0, and the equation j is p_j (1 - s t^2/4) (s^2 (1 - s t^2) + t^2 s - 1) = 0, because t^3 = 0 and s^2 = 1. So there is a homomorphism from the quotient of C[x,y,z] by the coordinates of T - id to A. A polynomial that is not 0 at p goes to a number that is not 0 plus a multiple of t, and this is a unit. So the homomorphism extends to the local ring at p. It is onto, because t is the image of x_i. Both sides have the dimension 3 (the multiplicity of p is 3), so it is an isomorphism.
(b) Let r^4 = 2/3, and let e(x) = x if a coordinate of x is 0, and e(x) = r x otherwise. By the comparison of the two sets, e is a bijection of the fixed points. The elements of W permute the coordinates up to signs, so they and the multiplication by i preserve the two cases, and e commutes with them.
(c) A bijection carries a point of multiplicity 3 to a fixed point of the first system, and this has the multiplicity 1 or 4.

=== STATEMENTS
* local_ring : for each fixed point x of T1 of the type Bad with the coordinate x_i = 0 there is an isomorphism of C-algebras from the local ring of the scheme T1(x) = x at the point (the localization that defines `mult`) onto C[t]/(t^3), and it carries the class of the coordinate x_i to the class of t.
* sets_isomorphic : there is a bijection from the 77 fixed points of T1 onto those of Tex that commutes with each element of W4 and with the multiplication by i = exp(2 pi i/4).
* not_determined : for each bijection e from the fixed points of T1 onto those of Tex some point x has a multiplicity for T1 that is different from the multiplicity of e(x) for Tex.

Differences. local_ring treats all 24 points and not only (0,1,1).

No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed text.
* local_ring : STRONGER than its own sentence, all 24 points. sets_isomorphic : SAME as its own sentence. not_determined : STRONGER than its own sentence, every bijection. Each is WEAKER than the whole text after Example 2.1; the module `SecondSystemS4` has the other sentences.
-/

set_option autoImplicit false

open MvPolynomial Module Matrix

namespace StrongParking.GapSecond

open PARKDEGEN ComplexParking PARKSTRONG PLF1 NewSecond

theorem T1_eq : ∀ i : Fin 3, T1 i = X i ^ 5 + X i * X (i + 1) ^ 2 * X (i + 2) ^ 2 := by
  refine all3 rfl ?_ ?_
  · change X 1 ^ 5 + X 1 * X 0 ^ 2 * X 2 ^ 2 = X 1 ^ 5 + X 1 * X 2 ^ 2 * X 0 ^ 2; ring
  · rfl

/-- the algebra `ℂ[t]/(t³)` -/
abbrev A3 : Type := Polynomial ℂ ⧸ Ideal.span {(Polynomial.X ^ 3 : Polynomial ℂ)}

/-- the class of `t` -/
noncomputable def tt : A3 := Ideal.Quotient.mk _ Polynomial.X

theorem tt3 : tt ^ 3 = 0 := by
  rw [tt, ← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

/-- the equation of a coordinate that is not 0 -/
theorem unit_eq {t y b a z2 : A3} (t3 : t ^ 3 = 0) (hy : y ^ 2 = a) (hz : z2 = a) (ha : a ^ 2 = 1) (hb : a = 4 * b) :
    y * (1 - b * t ^ 2) * (y ^ 4 * (1 - b * t ^ 2) ^ 4 + z2 * (1 - b * t ^ 2) ^ 2 * t ^ 2 - 1) = 0 := by
  have h1 : y ^ 4 = 1 := by rw [← ha, ← hy]; ring
  rw [h1, hz, hb]
  linear_combination (y * (1 - b * t ^ 2) * (t * (6 * b ^ 2 - 4 * b ^ 3 * t ^ 2 + b ^ 4 * t ^ 4) + 4 * b * t * (-2 * b + b ^ 2 * t ^ 2))) * t3

/-- **the local ring at each of the 24 points is `ℂ[t]/(t³)`** -/
theorem local_ring {x : Fin 3 → ℂ} (hx : x ∈ VT T1) {i : Fin 3} (h0 : x i = 0) (h1 : x (i + 1) ≠ 0) (h2 : x (i + 2) ^ 2 = x (i + 1) ^ 2) :
    ∃ e : Localization (denom T1 x) ≃ₐ[ℂ] A3, e (algebraMap _ _ (Ideal.Quotient.mk (PARKSTRONG.pideal T1) (X i))) = tt := by
  classical
  have hm : mult T1 x = 3 := second.2.2.2.2.1 x hx ⟨i, h0, h1, h2⟩
  have h4 : x (i + 1) ^ 4 = 1 := ((fixed_zero ⟨i, h0⟩).mp hx (i + 1)).resolve_left h1
  have n1 : i + 1 ≠ i := (by decide : ∀ i : Fin 3, i + 1 ≠ i) i
  have n2 : i + 2 ≠ i := (by decide : ∀ i : Fin 3, i + 2 ≠ i) i
  have cov : ∀ k : Fin 3, k = i ∨ k = i + 1 ∨ k = i + 2 := (by decide : ∀ i k : Fin 3, k = i ∨ k = i + 1 ∨ k = i + 2) i
  have i11 : i + 1 + 1 = i + 2 := (by decide : ∀ i : Fin 3, i + 1 + 1 = i + 2) i
  have i12 : i + 1 + 2 = i := (by decide : ∀ i : Fin 3, i + 1 + 2 = i) i
  have i21 : i + 2 + 1 = i := (by decide : ∀ i : Fin 3, i + 2 + 1 = i) i
  have i22 : i + 2 + 2 = i + 1 := (by decide : ∀ i : Fin 3, i + 2 + 2 = i + 1) i
  set s := x (i + 1) ^ 2 with hs
  have hs2 : s ^ 2 = 1 := by rw [hs]; linear_combination h4
  let al := algebraMap ℂ A3
  let g : Fin 3 → A3 := fun k => if k = i then tt else al (x k) * (1 - al (s / 4) * tt ^ 2)
  have g0 : g i = tt := by simp [g]
  have g1 : g (i + 1) = al (x (i + 1)) * (1 - al (s / 4) * tt ^ 2) := by simp only [g, ite_eq_right n1]
  have g2 : g (i + 2) = al (x (i + 2)) * (1 - al (s / 4) * tt ^ 2) := by simp only [g, ite_eq_right n2]
  have a1 : al (x (i + 1)) ^ 2 = al s := by rw [← map_pow]
  have a2 : al (x (i + 2)) ^ 2 = al s := by rw [← map_pow, h2]
  have a3 : al s ^ 2 = 1 := by rw [← map_pow, hs2, map_one]
  have a4 : al s = 4 * al (s / 4) := by
    rw [show (4 : A3) = al 4 from (map_ofNat al 4).symm, ← map_mul]; congr 1; ring
  have t3 := tt3
  let φ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] A3 := aeval g
  have hφ : ∀ p ∈ PARKSTRONG.pideal T1, φ p = 0 := by
    have : PARKSTRONG.pideal T1 ≤ RingHom.ker φ.toRingHom := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨l, rfl⟩
      change φ (T1 l - X l) = 0
      rw [T1_eq]
      simp only [φ, map_sub, map_add, map_mul, map_pow, aeval_X]
      rcases cov l with rfl | rfl | rfl
      · rw [g0, g1, g2, mul_pow, mul_pow, a1, a2]
        linear_combination (tt * (1 - al (s / 4) * tt ^ 2) ^ 4) * a3 +
          (tt ^ 2 + (-4 * al (s / 4) + 6 * al (s / 4) ^ 2 * tt ^ 2 - 4 * al (s / 4) ^ 3 * tt ^ 4 + al (s / 4) ^ 4 * tt ^ 6)) * t3
      · rw [i11, i12, g0, g1, g2]
        linear_combination unit_eq t3 a1 a2 a3 a4
      · rw [i21, i22, g0, g1, g2]
        linear_combination unit_eq t3 a2 a1 a3 a4
    exact fun p hp => this hp
  have hval : ∀ p : MvPolynomial (Fin 3) ℂ, ∃ a : A3, φ p = al (eval x p) + tt * a := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r => exact ⟨0, by simp [φ, al]⟩
    | add p q hp hq =>
      obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq
      exact ⟨a + b, by rw [map_add, map_add, map_add, ha, hb]; ring⟩
    | mul_X p k hp =>
      obtain ⟨a, ha⟩ := hp
      have hk : ∃ b, g k = al (x k) + tt * b := by
        by_cases hk : k = i
        · exact ⟨1, by rw [hk, g0, h0, map_zero, zero_add, mul_one]⟩
        · exact ⟨-al (x k) * al (s / 4) * tt, by simp only [g, ite_eq_right hk]; ring⟩
      obtain ⟨b, hb⟩ := hk
      refine ⟨al (eval x p) * b + a * al (x k) + tt * a * b, ?_⟩
      rw [map_mul, map_mul, map_mul, ha, eval_X, show φ (X k) = g k by simp [φ], hb]; ring
  let φ' : (MvPolynomial (Fin 3) ℂ ⧸ PARKSTRONG.pideal T1) →ₐ[ℂ] A3 := Ideal.Quotient.liftₐ _ φ hφ
  have hu : ∀ y : denom T1 x, IsUnit (φ' y) := by
    rintro ⟨_, p, hp, rfl⟩
    change IsUnit (φ p)
    obtain ⟨a, ha⟩ := hval p
    rw [ha]
    have hn : IsNilpotent (tt * a) := ⟨3, by rw [mul_pow, tt3, zero_mul]⟩
    exact IsNilpotent.isUnit_add_left_of_commute hn ((isUnit_iff_ne_zero.mpr hp).map al) (Commute.all _ _)
  let ψ : Localization (denom T1 x) →ₐ[ℂ] A3 := IsLocalization.liftAlgHom (A := ℂ) (M := denom T1 x) (S := Localization (denom T1 x)) (P := A3) (f := φ') hu
  have hψ : ψ (algebraMap _ _ (Ideal.Quotient.mk (PARKSTRONG.pideal T1) (X i))) = tt := by
    have : ψ (algebraMap _ _ (Ideal.Quotient.mk (PARKSTRONG.pideal T1) (X i))) = φ' (Ideal.Quotient.mk (PARKSTRONG.pideal T1) (X i)) := by
      simp only [ψ, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]; rfl
    rw [this]
    change φ (X i) = tt
    simp only [φ, aeval_X]; exact g0
  have hsur : Function.Surjective ψ := fun y => by
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨Polynomial.aeval (algebraMap _ _ (Ideal.Quotient.mk (PARKSTRONG.pideal T1) (X i))) q, ?_⟩
    rw [← Polynomial.aeval_algHom_apply, hψ]
    have h5 : ∀ q : Polynomial ℂ, Polynomial.aeval tt q = (Ideal.Quotient.mkₐ ℂ (Ideal.span {(Polynomial.X ^ 3 : Polynomial ℂ)})) q := fun q => by
      have h6 := Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ ℂ (Ideal.span {(Polynomial.X ^ 3 : Polynomial ℂ)})) Polynomial.X q
      rw [Polynomial.aeval_X_left_apply] at h6; exact h6
    exact h5 q
  have hd : finrank ℂ A3 = 3 := by
    rw [finrank_quotient_span_eq_natDegree, Polynomial.natDegree_X_pow]
  have hf1 : finrank ℂ (Localization (denom T1 x)) = 3 := hm
  have : Module.Finite ℂ (Localization (denom T1 x)) := Module.finite_of_finrank_pos (by rw [hf1]; norm_num)
  have : Module.Finite ℂ A3 := Module.finite_of_finrank_pos (by rw [hd]; norm_num)
  have hinj : Function.Injective ψ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := ψ.toLinearMap) (hf1.trans hd.symm)).mpr hsur
  exact ⟨AlgEquiv.ofBijective ψ ⟨hinj, hsur⟩, hψ⟩

/-- **the two systems have isomorphic sets of fixed points**, with the action of `W × C_4` -/
theorem sets_isomorphic : ∃ e : (Fin 3 → ℂ) → Fin 3 → ℂ, Set.BijOn e (VT T1) (VT Tex) ∧ (∀ (w : W4) (x : Fin 3 → ℂ), e (C86.cM W4 w *ᵥ x) = C86.cM W4 w *ᵥ e x) ∧
    ∀ x : Fin 3 → ℂ, e (Complex.exp (2 * Real.pi * Complex.I / 4) • x) = Complex.exp (2 * Real.pi * Complex.I / 4) • e x := by
  classical
  obtain ⟨-, -, -, -, -, -, -, h1, r, r0, h2⟩ := second
  have hz : ∀ (a : ℂ), a ≠ 0 → ∀ x : Fin 3 → ℂ, (∃ i, (a • x) i = 0) ↔ ∃ i, x i = 0 := fun a ha x =>
    exists_congr fun i => by rw [Pi.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right ha]
  let e : (Fin 3 → ℂ) → Fin 3 → ℂ := fun x => if ∃ i, x i = 0 then x else r • x
  have e1 : ∀ x : Fin 3 → ℂ, (∃ i, x i = 0) → e x = x := fun x h => ite_eq_left h
  have e2 : ∀ x : Fin 3 → ℂ, (¬ ∃ i, x i = 0) → e x = r • x := fun x h => ite_eq_right h
  refine ⟨e, ⟨fun x hx => ?_, fun x _ y _ hxy => ?_, fun y hy => ?_⟩, fun w x => ?_, fun x => ?_⟩
  · by_cases h : ∃ i, x i = 0
    · rw [e1 x h]; exact (h1 x h).mp hx
    · rw [e2 x h]; exact (h2 x (not_exists.mp h)).mp hx
  · by_cases h : ∃ i, x i = 0 <;> by_cases h' : ∃ i, y i = 0
    · rwa [e1 x h, e1 y h'] at hxy
    · rw [e1 x h, e2 y h'] at hxy
      rw [hxy] at h; exact absurd ((hz r r0 y).mp h) h'
    · rw [e2 x h, e1 y h'] at hxy
      rw [← hxy] at h'; exact absurd ((hz r r0 x).mp h') h
    · rw [e2 x h, e2 y h'] at hxy; exact smul_right_injective _ r0 hxy
  · by_cases h : ∃ i, y i = 0
    · exact ⟨y, (h1 y h).mpr hy, e1 y h⟩
    · have h3 : ¬ ∃ i, (r⁻¹ • y) i = 0 := fun h4 => h ((hz _ (inv_ne_zero r0) y).mp h4)
      exact ⟨r⁻¹ • y, (h2 _ (not_exists.mp h3)).mpr (by rwa [smul_inv_smul₀ r0]), by rw [e2 _ h3, smul_inv_smul₀ r0]⟩
  · obtain ⟨σ, ε, h3, -, h4⟩ := ExampleS4.example_rank_three.1 w
    have h5 : (∃ i, (C86.cM W4 w *ᵥ x) i = 0) ↔ ∃ i, x i = 0 := by
      have h6 : ∀ i, ε i ≠ 0 := fun i => by rcases h3 i with h | h <;> rw [h] <;> norm_num
      constructor
      · rintro ⟨i, hi⟩; rw [h4] at hi; exact ⟨σ i, (mul_eq_zero.mp hi).resolve_left (h6 i)⟩
      · rintro ⟨i, hi⟩; exact ⟨σ.symm i, by rw [h4, σ.apply_symm_apply, hi, mul_zero]⟩
    by_cases h : ∃ i, x i = 0
    · rw [e1 x h, e1 _ (h5.mpr h)]
    · rw [e2 x h, e2 _ fun h' => h (h5.mp h'), mulVec_smul]
  · have ha := Complex.exp_ne_zero (2 * Real.pi * Complex.I / 4)
    by_cases h : ∃ i, x i = 0
    · rw [e1 x h, e1 _ ((hz _ ha x).mpr h)]
    · rw [e2 x h, e2 _ fun h' => h ((hz _ ha x).mp h'), smul_comm]

/-- **the action does not determine the multiplicities**: no bijection of the two sets of fixed points preserves them -/
theorem not_determined (e : (Fin 3 → ℂ) → Fin 3 → ℂ) (he : Set.BijOn e (VT T1) (VT Tex)) : ∃ x ∈ VT T1, mult T1 x ≠ mult Tex (e x) := by
  obtain ⟨-, -, -, h24, h3, -⟩ := second
  obtain ⟨x, hx, hb⟩ : {x | x ∈ VT T1 ∧ Bad x}.Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [h24]; norm_num)
  refine ⟨x, hx, ?_⟩
  rw [h3 x hx hb]
  have h1 := ExampleS4.mults (he.mapsTo hx)
  by_cases h : ∃ i, e x i = 0
  · rw [h1.1 h]; norm_num
  · rw [h1.2 (not_exists.mp h)]; norm_num

end StrongParking.GapSecond
