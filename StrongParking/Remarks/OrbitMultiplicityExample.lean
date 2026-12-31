/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.OrbitEquationMultiplicity
public import Library.Strong.ExampleStabilizer
public import Library.Strong.ExampleMarks

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Place: the paper "The Strong Parking Conjecture for reflection groups".

=== PLACE IN THE PAPER
A part of the text after Proposition 9.4, on the system of Example 2.1:
The stabilizer of v = (s,s,s) in W is S_3, and the mean formula of the module OrbitEquationMultiplicity gives (4 + 3 * 2 + 2 * 1)/6 = 2.

=== HAND PROOF
By LocalMultiplicity.local_multiplicity the multiplicity is the number of the orbits of the stabilizer of v in W on the fibre of a deformation map over v. The stabilizer is S_3. The fibre is one point that S_3 fixes, and three more points that S_3 permutes transitively (Example 2.1, example_triple). So there are two orbits.

=== STATEMENTS
* example_two : W is the group of order 24 of Example 2.1 (as complex matrices on C^3), Tex = (x^5 + 2xy^2z^2, y^5 + 2yx^2z^2, z^5 + 2zx^2y^2), and 3 s^4 = 1. For all basic invariants f and basic fields of W with h = 4 and a pencil, each Y in X_1 with T_Y = Tex, and the polynomials G with G(p) = G_Y(p): the multiplicity of the zero pi(s, s, s) of G is 2.

Differences. The value is proved by the orbits and not by the mean over S_3; the mean formula is LocalMultiplicity.local_multiplicity. The numbers 1 + 2 + 3 + 4 of the orbits and the sum 14 are not stated here.

No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text above.
* example_two : SAME, for the multiplicity 2. The stabilizer and the three terms of the mean formula are not in it.
The orbits of the other fixed points and the sum 14 are not in it. `CLAIMS.tsv` has no row for this module.
-/

set_option autoImplicit false

namespace StrongParking.OrbitExample

open MvPolynomial Module Matrix
open PLF1 PARKDEGEN ComplexParking PARKSTRONG

variable {f : Fin 3 → MvPolynomial (Fin 3) ℂ} {d : Fin 3 → ℕ} {θ : Fin 3 → Fin 3 → MvPolynomial (Fin 3) ℂ} {ds : Fin 3 → ℕ} {last : Fin 3}
variable {M0 M1 : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℂ)}

/-- **the multiplicity 2 in Example 2.1**: the zero `π(s, s, s)` of the orbit equations for the system `Tex` of `S_4` -/
theorem example_two (S : Printed.Setting (P6R95.cx W4) f d θ ds last 4) (hM : Printed.IsPencil f θ last M0 M1) {Y G : Fin 3 → MvPolynomial (Fin 3) ℂ} (hY : Y ∈ Printed.XX d 4 1)
    (hT : ∀ x, Printed.Pm Tex x = Printed.TX f θ 4 M1 Y x) (hG : Printed.IsPoly G (Printed.GX last M0 M1 Y)) {s0 : ℂ} (hs : 3 * s0 ^ 4 = 1) :
    Printed.mlt G (Printed.Pm f ![s0, s0, s0]) = 2 := by
  have hc : NCCount.IsCoxeterElt W4 c4 := isCox
  obtain ⟨T', Φ, hT', hΦ⟩ := (example_marks hc hs).1
  obtain ⟨h1, h2, h3, h4, h5⟩ := real_setup finIrr hc 0
  rw [ord_cox hc] at h2 h3 h4 h5
  have hsys : Printed.IsSys (P6R95.cx W4) ((0 + 1) * 4 + 1) Tex := ⟨Tex_sys.1.2, Tex_sys.1.1, Tex_sys.2⟩
  have hv : (![s0, s0, s0] : Fin 3 → ℂ) ∈ Printed.FixT Tex := by rw [LocalMultiplicity.fixT_eq]; exact v_mem hs
  have hL := (LocalMultiplicity.local_multiplicity S hM (m := 0) hY hT hG hsys h4 h5 hT' hΦ hv).1
  obtain ⟨e1, a0, ha0, e2, e3, e4⟩ := example_triple hc hs hT' hΦ
  have hstab : ∀ w : W4, ComplexParking.mat (HXP6R95Aux.e W4 w) *ᵥ ![s0, s0, s0] = ![s0, s0, s0] ↔ w ∈ S3 := fun w => by
    have := stab_S3 hs w 0
    rw [pmat_mulVec, pow_zero, one_smul] at this
    rw [this]; exact and_iff_right (dvd_zero 4)
  have horb : ∀ a : Set (P6R95.cx W4) × (Fin 2 → P6R95.cx W4), {b | ∃ w : P6R95.cx W4, ComplexParking.mat w *ᵥ ![s0, s0, s0] = ![s0, s0, s0] ∧ b = Ract w a} = {b | ∃ u ∈ S3, b = Ract (HXP6R95Aux.e W4 u) a} := fun a => by
    ext b
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨u, rfl⟩ := HXP6R95Aux.e_surj w
      exact ⟨u, (hstab u).mp hw, rfl⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨_, (hstab u).mpr hu, rfl⟩
  obtain ⟨a1, ha1⟩ := Set.nonempty_of_ncard_ne_zero (by rw [e3]; norm_num : {a | (a ∈ LPark (HXP6R95Aux.e W4 c4) 1 ∧ Φ a = ![s0, s0, s0]) ∧ a ≠ a0}.ncard ≠ 0)
  have hself : ∀ a : Set (P6R95.cx W4) × (Fin 2 → P6R95.cx W4), Ract (HXP6R95Aux.e W4 1) a = a := fun a => by rw [map_one]; exact Ract_one a
  let O : (Set (P6R95.cx W4) × (Fin 2 → P6R95.cx W4)) → Set (Set (P6R95.cx W4) × (Fin 2 → P6R95.cx W4)) := fun a => {b | ∃ u ∈ S3, b = Ract (HXP6R95Aux.e W4 u) a}
  have hO0 : O a0 = {a0} := by
    ext b; constructor
    · rintro ⟨u, hu, rfl⟩; exact e2 u hu
    · intro hb; exact ⟨1, S3.one_mem, by rw [hself]; exact hb⟩
  have hO1 : ∀ a, (a ∈ LPark (HXP6R95Aux.e W4 c4) 1 ∧ Φ a = ![s0, s0, s0]) ∧ a ≠ a0 → O a = O a1 := fun a ha => by
    have hcomp : ∀ u u' : W4, ∀ b : Set (P6R95.cx W4) × (Fin 2 → P6R95.cx W4), Ract (HXP6R95Aux.e W4 u) (Ract (HXP6R95Aux.e W4 u') b) = Ract (HXP6R95Aux.e W4 (u * u')) b := fun u u' b => by rw [Ract_comp, map_mul]
    obtain ⟨u, hu, h6⟩ := e4 a a1 ha ha1
    obtain ⟨u', hu', h7⟩ := e4 a1 a ha1 ha
    ext b; constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨w * u', S3.mul_mem hw hu', by rw [← hcomp, h7]⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨w * u, S3.mul_mem hw hu, by rw [← hcomp, h6]⟩
  have hne : O a0 ≠ O a1 := fun h0 => ha1.2 (by
    have h6 : a1 ∈ O a1 := ⟨1, S3.one_mem, (hself a1).symm⟩
    rw [← h0, hO0] at h6; exact h6)
  refine hL.trans (Eq.trans (congrArg Set.ncard (?_ : _ = {O a0, O a1})) (Set.ncard_pair hne))
  ext Q
  simp only [horb]
  constructor
  · rintro ⟨a, ha, rfl⟩
    by_cases h0 : a = a0
    · subst h0; exact Or.inl rfl
    · exact Or.inr (hO1 a ⟨ha, h0⟩)
  · rintro (rfl | rfl)
    · exact ⟨a0, ha0, rfl⟩
    · exact ⟨a1, ha1.1, rfl⟩

end StrongParking.OrbitExample
