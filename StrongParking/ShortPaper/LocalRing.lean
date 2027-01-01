/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Strong.ExampleMultiplicity

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The local ring in the example of rank three (short paper on the Strong Parking Conjecture, Example 2.2)

`T = (x⁵ + 2xy²z², y⁵ + 2yx²z², z⁵ + 2zx²y²)`, `v = (s,s,s)` with `3s⁴ = 1`. The local ring of the scheme `T(x) = x` at `v` is `ℂ[ξ,η]/(ξ² - 2ξη, η² - 2ξη)`, `ξ = x² - z²`, `η = y² - z²`, with the basis `1, ξ, η, ξη`.
-/

open MvPolynomial Module Matrix

namespace StrongParking.ShortPaper

open PLF1 PARKDEGEN ComplexParking

/-- the two relations `ξ² - 2ξη`, `η² - 2ξη` -/
noncomputable def rel : Ideal (MvPolynomial (Fin 2) ℂ) := Ideal.span {X 0 ^ 2 - 2 * X 0 * X 1, X 1 ^ 2 - 2 * X 0 * X 1}

/-- the ring `ℂ[ξ,η]/(ξ² - 2ξη, η² - 2ξη)` -/
abbrev LR : Type := MvPolynomial (Fin 2) ℂ ⧸ rel

/-- the class of `ξ` -/
noncomputable def xiClass : LR := Ideal.Quotient.mk rel (X 0)
/-- the class of `η` -/
noncomputable def et : LR := Ideal.Quotient.mk rel (X 1)

theorem r1 : xiClass ^ 2 = 2 * xiClass * et := by
  have : Ideal.Quotient.mk rel (X 0 ^ 2 - 2 * X 0 * X 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
  rw [map_sub, sub_eq_zero] at this
  simp only [map_pow, map_mul, map_ofNat] at this
  exact this

theorem r2 : et ^ 2 = 2 * xiClass * et := by
  have : Ideal.Quotient.mk rel (X 1 ^ 2 - 2 * X 0 * X 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
  rw [map_sub, sub_eq_zero] at this
  simp only [map_pow, map_mul, map_ofNat] at this
  exact this

theorem sm (a : ℂ) (q : LR) : a • q = algebraMap ℂ LR a * q := Algebra.smul_def a q

theorem three_inv {a : LR} (h : 3 * a = 0) : a = 0 := by
  have e : (algebraMap ℂ LR (1 / 3)) * 3 = 1 := by rw [← map_ofNat (algebraMap ℂ LR) 3, ← map_mul]; norm_num
  linear_combination (algebraMap ℂ LR (1 / 3)) * h - a * e

/-- `ξ²η = 4ξ²η`, so `ξ²η = 0` -/
theorem r3 : xiClass ^ 2 * et = 0 := three_inv (by linear_combination (-et) * r1 - 2 * xiClass * r2)

theorem r4 : xiClass * et ^ 2 = 0 := three_inv (by linear_combination (-xiClass) * r2 - 2 * et * r1)

theorem r5 : xiClass ^ 3 = 0 := by linear_combination xiClass * r1 + 2 * r3

theorem r6 : et ^ 3 = 0 := by linear_combination et * r2 + 2 * r4

theorem cube (B C D : LR) : (B * xiClass + C * et + D * (xiClass * et)) ^ 3 = 0 := by
  linear_combination (B ^ 3 + 3 * D * B ^ 2 * et) * r5 + (3 * B ^ 2 * C + 6 * B * C * D * et + 3 * (B * xiClass + C * et) * D ^ 2 * et + D ^ 3 * xiClass * et ^ 2) * r3 +
    (3 * B * C ^ 2 + 3 * C ^ 2 * D * et) * r4 + C ^ 3 * r6

/-- each element is `a + b ξ + c η + d ξη` -/
theorem spans (q : LR) : ∃ a b c d : ℂ, q = algebraMap ℂ LR a + (algebraMap ℂ LR b * xiClass + algebraMap ℂ LR c * et + algebraMap ℂ LR d * (xiClass * et)) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨a, 0, 0, 0, by simp only [map_zero, zero_mul, add_zero]; rfl⟩
  | add p q hp hq =>
    obtain ⟨a, b, c, d, e⟩ := hp
    obtain ⟨a', b', c', d', e'⟩ := hq
    exact ⟨a + a', b + b', c + c', d + d', by rw [map_add, e, e']; simp only [map_add]; ring⟩
  | mul_X p i hp =>
    obtain ⟨a, b, c, d, e⟩ := hp
    rw [map_mul, e]
    fin_cases i
    · refine ⟨0, a, 0, 2 * b + c, ?_⟩
      show _ * xiClass = _
      simp only [map_add, map_mul, map_zero, map_ofNat]
      linear_combination algebraMap ℂ LR b * r1 + algebraMap ℂ LR d * r3
    · refine ⟨0, 0, a, b + 2 * c, ?_⟩
      show _ * et = _
      simp only [map_add, map_mul, map_zero, map_ofNat]
      linear_combination algebraMap ℂ LR c * r2 + algebraMap ℂ LR d * r4

/-- HAND PROOF. If `ξη = p (ξ² - 2ξη) + q (η² - 2ξη)`, then the coefficients of `ξ²`, `η²`, `ξη` give `p(0) = 0`, `q(0) = 0`, `1 = -2p(0) - 2q(0)`. FIDELITY. A help lemma. -/
theorem socle : xiClass * et ≠ 0 := by
  intro h
  have h : Ideal.Quotient.mk rel (X 0 * X 1) = 0 := by rw [map_mul]; exact h
  obtain ⟨p, q, e⟩ := Ideal.mem_span_pair.1 (Ideal.Quotient.eq_zero_iff_mem.1 h)
  have two : ∀ i : Fin 2, pderiv i (2 : MvPolynomial (Fin 2) ℂ) = 0 := fun i => pd2 i
  have e00 := congrArg (fun f => eval (0 : Fin 2 → ℂ) (pderiv 0 (pderiv 0 f))) e
  have e11 := congrArg (fun f => eval (0 : Fin 2 → ℂ) (pderiv 1 (pderiv 1 f))) e
  have e01 := congrArg (fun f => eval (0 : Fin 2 → ℂ) (pderiv 0 (pderiv 1 f))) e
  have c2 : constantCoeff (2 : MvPolynomial (Fin 2) ℂ) = 2 := map_ofNat _ 2
  simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, two, c2] at e00 e11 e01
  rw [e00, e11] at e01
  norm_num at e01

theorem c_inj {a : ℂ} {m : LR} (hm : m ≠ 0) (h : algebraMap ℂ LR a * m = 0) : a = 0 := by
  rw [← Algebra.smul_def] at h
  exact (smul_eq_zero.1 h).resolve_right hm

/-- `1, ξ, η, ξη` is a basis -/
theorem basis : ∃ b : Basis (Fin 4) ℂ LR, ⇑b = ![1, xiClass, et, xiClass * et] := by
  have li : LinearIndependent ℂ ![(1 : LR), xiClass, et, xiClass * et] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
    replace hg : algebraMap ℂ LR (g 0) * 1 + algebraMap ℂ LR (g 1) * xiClass + algebraMap ℂ LR (g 2) * et + algebraMap ℂ LR (g 3) * (xiClass * et) = 0 := by
      simp only [← sm]; exact hg
    have h0 : g 0 = 0 := c_inj socle (by linear_combination (xiClass * et) * hg - algebraMap ℂ LR (g 1) * r3 - algebraMap ℂ LR (g 2) * r4 - algebraMap ℂ LR (g 3) * et * r3)
    rw [h0, map_zero] at hg
    have h1 : 2 * g 1 + g 2 = 0 := c_inj socle (by
      rw [map_add, map_mul, map_ofNat]
      linear_combination xiClass * hg - algebraMap ℂ LR (g 1) * r1 - algebraMap ℂ LR (g 3) * r3)
    have h2 : g 1 + 2 * g 2 = 0 := c_inj socle (by
      rw [map_add, map_mul, map_ofNat]
      linear_combination et * hg - algebraMap ℂ LR (g 2) * r2 - algebraMap ℂ LR (g 3) * r4)
    have g1 : g 1 = 0 := by linear_combination (2 / 3 : ℂ) * h1 - (1 / 3 : ℂ) * h2
    have g2 : g 2 = 0 := by linear_combination (2 / 3 : ℂ) * h2 - (1 / 3 : ℂ) * h1
    rw [g1, g2, map_zero] at hg
    have g3 : g 3 = 0 := c_inj socle (by linear_combination hg)
    intro i; fin_cases i <;> assumption
  refine ⟨Basis.mk li fun q _ => ?_, Basis.coe_mk li _⟩
  obtain ⟨a, b, c, d, rfl⟩ := spans q
  have m : ∀ i : Fin 4, (![(1 : LR), xiClass, et, xiClass * et]) i ∈ Submodule.span ℂ (Set.range ![(1 : LR), xiClass, et, xiClass * et]) := fun i => Submodule.subset_span ⟨i, rfl⟩
  have k := Submodule.add_mem _ (Submodule.smul_mem _ a (m 0)) (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ b (m 1)) (Submodule.smul_mem _ c (m 2))) (Submodule.smul_mem _ d (m 3)))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at k
  rw [show algebraMap ℂ LR a = algebraMap ℂ LR a * 1 by rw [mul_one]]
  simp only [← sm]; exact k

/-- the value at the closed point -/
noncomputable def aug : LR →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ rel (aeval 0) fun p hp => by
  have : rel ≤ RingHom.ker (aeval (0 : Fin 2 → ℂ) : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ) := by
    unfold rel
    rw [Ideal.span_le]
    rintro f (rfl | rfl) <;> simp [RingHom.mem_ker]
  exact this hp

theorem aug_xi : aug xiClass = 0 := by show aeval 0 (X 0) = _; simp
theorem aug_et : aug et = 0 := by show aeval 0 (X 1) = _; simp

theorem unit_of {q : LR} (h : aug q ≠ 0) : IsUnit q := by
  obtain ⟨a, b, c, d, rfl⟩ := spans q
  have ha : a ≠ 0 := by
    simpa [aug_xi, aug_et] using h
  have k := cube (algebraMap ℂ LR b) (algebraMap ℂ LR c) (algebraMap ℂ LR d)
  generalize algebraMap ℂ LR b * xiClass + algebraMap ℂ LR c * et + algebraMap ℂ LR d * (xiClass * et) = n at k
  have u : IsUnit (algebraMap ℂ LR a ^ 3) := ((IsUnit.mk0 a ha).map (algebraMap ℂ LR)).pow 3
  exact isUnit_of_mul_isUnit_left (y := algebraMap ℂ LR a ^ 2 - algebraMap ℂ LR a * n + n ^ 2) (by
    rw [show (algebraMap ℂ LR a + n) * (algebraMap ℂ LR a ^ 2 - algebraMap ℂ LR a * n + n ^ 2) = algebraMap ℂ LR a ^ 3 by linear_combination k]; exact u)

/-- the square root of `s² + s⁴ (b ξ + c η)`: with `a = s² (b ξ + c η)` it is `s (1 + a/2 - a²/8)` -/
noncomputable def rt (s b c : ℂ) : LR :=
  let a := algebraMap ℂ LR (s ^ 2 * b) * xiClass + algebraMap ℂ LR (s ^ 2 * c) * et
  algebraMap ℂ LR s * (1 + algebraMap ℂ LR (1 / 2) * a - algebraMap ℂ LR (1 / 8) * a ^ 2)

theorem rt_sq (s b c : ℂ) : rt s b c ^ 2 = algebraMap ℂ LR s ^ 2 + algebraMap ℂ LR s ^ 4 * (algebraMap ℂ LR b * xiClass + algebraMap ℂ LR c * et) := by
  have k := cube (algebraMap ℂ LR (s ^ 2 * b)) (algebraMap ℂ LR (s ^ 2 * c)) 0
  rw [zero_mul, add_zero] at k
  have e8 : algebraMap ℂ LR (1 / 2) = 4 * algebraMap ℂ LR (1 / 8) := by rw [← map_ofNat (algebraMap ℂ LR) 4, ← map_mul]; norm_num
  have e1 : 8 * algebraMap ℂ LR (1 / 8) = 1 := by rw [← map_ofNat (algebraMap ℂ LR) 8, ← map_mul]; norm_num
  have ea : algebraMap ℂ LR (s ^ 2 * b) * xiClass + algebraMap ℂ LR (s ^ 2 * c) * et = algebraMap ℂ LR s ^ 2 * (algebraMap ℂ LR b * xiClass + algebraMap ℂ LR c * et) := by
    simp only [map_mul, map_pow]; ring
  unfold rt
  simp only
  rw [e8]
  generalize algebraMap ℂ LR (s ^ 2 * b) * xiClass + algebraMap ℂ LR (s ^ 2 * c) * et = a at k ea ⊢
  generalize algebraMap ℂ LR (1 / 8) = u at e1 ⊢
  generalize algebraMap ℂ LR s = S at ea ⊢
  linear_combination S ^ 2 * (-8 * u ^ 2 + u ^ 2 * a) * k + S ^ 2 * (a + 2 * u * a ^ 2) * e1 + S ^ 2 * ea

theorem aug_rt (s b c : ℂ) : aug (rt s b c) = s := by simp [rt, aug_xi, aug_et]

/-- HAND PROOF. The homomorphism extends to the localization, since the denominators go to units. It is surjective, and the dimensions are equal. FIDELITY. A help lemma for any algebras. -/
theorem loc_iso {Q B : Type} [CommRing Q] [Algebra ℂ Q] [CommRing B] [Algebra ℂ B] (M : Submonoid Q) (f : Q →ₐ[ℂ] B) (hu : ∀ y : M, IsUnit (f y)) (sj : Function.Surjective f)
    (d0 : 0 < finrank ℂ B) (d : finrank ℂ (Localization M) = finrank ℂ B) : ∃ e : Localization M ≃ₐ[ℂ] B, ∀ q, e (algebraMap Q (Localization M) q) = f q := by
  let g : Localization M →ₐ[ℂ] B :=
    { IsLocalization.lift (M := M) (S := Localization M) (g := (f : Q →+* B)) hu with
      commutes' := fun r => by
        rw [IsScalarTower.algebraMap_apply ℂ Q (Localization M)]
        exact (IsLocalization.lift_eq _ _).trans (f.commutes r) }
  have gm : ∀ q, g (algebraMap Q (Localization M) q) = f q := fun q => IsLocalization.lift_eq _ _
  have sg : Function.Surjective g := fun b => by obtain ⟨q, rfl⟩ := sj b; exact ⟨_, gm q⟩
  haveI : FiniteDimensional ℂ (Localization M) := FiniteDimensional.of_finrank_pos (by omega)
  haveI : FiniteDimensional ℂ B := FiniteDimensional.of_finrank_pos d0
  have ij : Function.Injective g := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := g.toLinearMap) d).2 sg
  exact ⟨AlgEquiv.ofBijective g ⟨ij, sg⟩, gm⟩

/-- the homomorphism `ℂ[x,y,z] → R` with `x² = s² + (2ξ-η)/3`, `y² = s² + (2η-ξ)/3`, `z² = s² - (ξ+η)/3` -/
noncomputable def f0 (s : ℂ) : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] LR := aeval ![rt s 2 (-1), rt s (-1) 2, rt s (-1) (-1)]

theorem f0_X (s : ℂ) : f0 s (X 0) = rt s 2 (-1) ∧ f0 s (X 1) = rt s (-1) 2 ∧ f0 s (X 2) = rt s (-1) (-1) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [f0]

theorem sqs {s : ℂ} : rt s 2 (-1) ^ 2 = algebraMap ℂ LR s ^ 2 + algebraMap ℂ LR s ^ 4 * (2 * xiClass - et) ∧ rt s (-1) 2 ^ 2 = algebraMap ℂ LR s ^ 2 + algebraMap ℂ LR s ^ 4 * (2 * et - xiClass) ∧
    rt s (-1) (-1) ^ 2 = algebraMap ℂ LR s ^ 2 - algebraMap ℂ LR s ^ 4 * (xiClass + et) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [rt_sq] <;> simp only [map_neg, map_one, map_ofNat] <;> ring

theorem S4 {s : ℂ} (hs : 3 * s ^ 4 = 1) : 3 * algebraMap ℂ LR s ^ 4 = 1 := by
  rw [← map_ofNat (algebraMap ℂ LR) 3, ← map_pow, ← map_mul, hs, map_one]

theorem f0_xi {s : ℂ} (hs : 3 * s ^ 4 = 1) : f0 s (X 0 ^ 2 - X 2 ^ 2) = xiClass := by
  rw [map_sub, map_pow, map_pow, (f0_X s).1, (f0_X s).2.2, sqs.1, sqs.2.2]; linear_combination xiClass * S4 hs

theorem f0_et {s : ℂ} (hs : 3 * s ^ 4 = 1) : f0 s (X 1 ^ 2 - X 2 ^ 2) = et := by
  rw [map_sub, map_pow, map_pow, (f0_X s).2.1, (f0_X s).2.2, sqs.2.1, sqs.2.2]; linear_combination et * S4 hs

/-- `X² + 2YZ = Y² + 2XZ = Z² + 2XY = 1` -/
theorem eqs {s : ℂ} (hs : 3 * s ^ 4 = 1) : (rt s 2 (-1) ^ 2) ^ 2 + 2 * rt s (-1) 2 ^ 2 * rt s (-1) (-1) ^ 2 = 1 ∧
    (rt s (-1) 2 ^ 2) ^ 2 + 2 * rt s 2 (-1) ^ 2 * rt s (-1) (-1) ^ 2 = 1 ∧ (rt s (-1) (-1) ^ 2) ^ 2 + 2 * rt s 2 (-1) ^ 2 * rt s (-1) 2 ^ 2 = 1 := by
  rw [sqs.1, sqs.2.1, sqs.2.2]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination S4 hs + algebraMap ℂ LR s ^ 8 * (6 * r1 - 3 * r2)
  · linear_combination S4 hs + algebraMap ℂ LR s ^ 8 * (6 * r2 - 3 * r1)
  · linear_combination S4 hs + algebraMap ℂ LR s ^ 8 * (-3 * r1 - 3 * r2)

theorem f0_ker {s : ℂ} (hs : 3 * s ^ 4 = 1) : ∀ p ∈ PARKSTRONG.pideal Tex, f0 s p = 0 := by
  have : PARKSTRONG.pideal Tex ≤ RingHom.ker (f0 s) := by
    unfold PARKSTRONG.pideal
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    show f0 s (Tex i - X i) = 0
    have x := f0_X s
    fin_cases i
    · show f0 s (X 0 ^ 5 + 2 * X 0 * X 1 ^ 2 * X 2 ^ 2 - X 0) = 0
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, x.1, x.2.1, x.2.2]; linear_combination rt s 2 (-1) * (eqs hs).1
    · show f0 s (X 1 ^ 5 + 2 * X 1 * X 0 ^ 2 * X 2 ^ 2 - X 1) = 0
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, x.1, x.2.1, x.2.2]; linear_combination rt s (-1) 2 * (eqs hs).2.1
    · show f0 s (X 2 ^ 5 + 2 * X 2 * X 0 ^ 2 * X 1 ^ 2 - X 2) = 0
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, x.1, x.2.1, x.2.2]; linear_combination rt s (-1) (-1) * (eqs hs).2.2
  exact fun p hp => this hp

theorem aug_f0 (s : ℂ) (p : MvPolynomial (Fin 3) ℂ) : aug (f0 s p) = eval ![s, s, s] p := by
  have x := f0_X s
  have : aug.comp (f0 s) = aeval ![s, s, s] := MvPolynomial.algHom_ext (fun i => by
    rw [AlgHom.comp_apply, aeval_X]
    fin_cases i
    · exact (congrArg aug x.1).trans (aug_rt _ _ _)
    · exact (congrArg aug x.2.1).trans (aug_rt _ _ _)
    · exact (congrArg aug x.2.2).trans (aug_rt _ _ _))
  exact (DFunLike.congr_fun this p).trans (by rw [MvPolynomial.aeval_eq_eval])

/-- the homomorphism of `ℂ[x,y,z]/(T_i - x_i)` -/
noncomputable def f1 {s : ℂ} (hs : 3 * s ^ 4 = 1) : (MvPolynomial (Fin 3) ℂ ⧸ PARKSTRONG.pideal Tex) →ₐ[ℂ] LR := Ideal.Quotient.liftₐ _ (f0 s) (f0_ker hs)

theorem f1_mk {s : ℂ} (hs : 3 * s ^ 4 = 1) (p : MvPolynomial (Fin 3) ℂ) : f1 hs (Ideal.Quotient.mk _ p) = f0 s p := rfl

theorem f1_unit {s : ℂ} (hs : 3 * s ^ 4 = 1) (y : denom Tex ![s, s, s]) : IsUnit (f1 hs y) := by
  obtain ⟨_, p, hp, rfl⟩ := y
  have hp : eval ![s, s, s] p ≠ 0 := hp
  exact unit_of (q := f0 s p) (by rw [aug_f0]; exact hp)

theorem f1_surj {s : ℂ} (hs : 3 * s ^ 4 = 1) : Function.Surjective (f1 hs) := by
  intro q
  obtain ⟨a, b, c, d, rfl⟩ := spans q
  refine ⟨Ideal.Quotient.mk _ (C a + (C b * (X 0 ^ 2 - X 2 ^ 2) + C c * (X 1 ^ 2 - X 2 ^ 2) + C d * ((X 0 ^ 2 - X 2 ^ 2) * (X 1 ^ 2 - X 2 ^ 2)))), ?_⟩
  rw [f1_mk]
  have hC : ∀ a : ℂ, f0 s (C a) = algebraMap ℂ LR a := fun a => (f0 s).commutes a
  rw [map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul, f0_xi hs, f0_et hs, hC, hC, hC, hC]

theorem finrank_LR : finrank ℂ LR = 4 := by
  obtain ⟨b, -⟩ := basis
  rw [finrank_eq_card_basis b, Fintype.card_fin]

/-- **The local ring in the example of rank three.** Let `3s⁴ = 1`, `v = (s,s,s)`. There is an isomorphism of `ℂ`-algebras of the local ring at `v` of the solutions of `T(x) = x` onto `ℂ[ξ,η]/(ξ² - 2ξη, η² - 2ξη)` that takes `x² - z²` to `ξ` and `y² - z²` to `η`. In this ring `ξ²η = ξη² = 0`, and `1, ξ, η, ξη` is a basis, so the multiplicity of `v` is four.
HAND PROOF. Put `X = x²`, `Y = y²`, `Z = z²`. In the ring `R = ℂ[ξ,η]/(…)` the relations give `ξ²η = 2ξη² = 4ξ²η`, so `ξ²η = ξη² = 0`, and `ξη ≠ 0` by the coefficients of degree 2; so `1, ξ, η, ξη` is a basis. The equation `3Z² + 2(ξ+η)Z + 2ξη = 1` has in `R` the solution `Z = s² - (ξ+η)/3`, since `(ξ+η)² = 6ξη`. Then `X = Z + ξ`, `Y = Z + η` satisfy `X² + 2YZ = Y² + 2XZ = Z² + 2XY = 1`. Each of `X, Y, Z` is `s² (1 + a)` with `a³ = 0`, so it has the square root `s (1 + a/2 - a²/8)`. This gives a homomorphism of `ℂ[x,y,z]/(T_i - x_i)` to `R`. An element that is not 0 at `v` goes to a unit of `R`, so the homomorphism extends to the local ring. It takes `x² - z²` to `ξ` and `y² - z²` to `η`, so it is surjective. Both sides have dimension 4 (`PLF1.mult_four`), so it is an isomorphism.
FIDELITY. The printed sentences of Example 2.2 on the local ring. `Localization (denom Tex v)` is the local ring of the release: the localization of `ℂ[x,y,z]/(T_i - x_i)` at the elements that are not 0 at `v`; its dimension is the multiplicity `mult Tex v`. The printed proof uses `ξ, η, Z` as coordinates near `v`; here the isomorphism is written directly. -/
theorem local_ring {s : ℂ} (hs : 3 * s ^ 4 = 1) :
    (∃ e : Localization (denom Tex ![s, s, s]) ≃ₐ[ℂ] LR,
      e (algebraMap _ _ (Ideal.Quotient.mk (PARKSTRONG.pideal Tex) (X 0 ^ 2 - X 2 ^ 2))) = xiClass ∧
      e (algebraMap _ _ (Ideal.Quotient.mk (PARKSTRONG.pideal Tex) (X 1 ^ 2 - X 2 ^ 2))) = et) ∧
    (xiClass ^ 2 * et = 0 ∧ xiClass * et ^ 2 = 0) ∧ (∃ b : Basis (Fin 4) ℂ LR, ⇑b = ![1, xiClass, et, xiClass * et]) ∧ mult Tex ![s, s, s] = 4 := by
  refine ⟨?_, ⟨r3, r4⟩, basis, mult_four hs⟩
  obtain ⟨e, he⟩ := loc_iso (denom Tex ![s, s, s]) (f1 hs) (f1_unit hs) (f1_surj hs) (by rw [finrank_LR]; norm_num) ((mult_four hs).trans finrank_LR.symm)
  exact ⟨e, by rw [he, f1_mk, f0_xi hs], by rw [he, f1_mk, f0_et hs]⟩

end StrongParking.ShortPaper
