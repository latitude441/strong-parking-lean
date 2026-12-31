/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.TextRealGroups
public import StrongParking.Remarks.AllSystemsRoots

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Place: the paper "The Strong Parking Conjecture for reflection groups".

=== PRINTED TEXT (Section 3.3, the last two sentences)
"Therefore Theorem 3.1 applies to every Coxeter element $c$ and $\omega = e^{2\pi i/(kh)}$. With this $\omega$ as the generator of $C_{kh}$ it contains the Intermediate Conjecture for $W$."

The conjecture (Section 1): "The Intermediate Conjecture of [Armstrong, Reiner and Rhoades 2015; Rhoades 2014] says that there is a reduced system $T$ with a bijection $V^T \to \Park_c(k)$ that commutes with $W$ and carries the multiplication by $\omega = e^{2\pi i/(kh)}$ to $g$."

=== HAND PROOF
coxeter_applies. The complexification of W is an irreducible complex reflection group with (D) for h = the order of c (Section 3.3). omega = e^(2 pi i/(kh)) is a primitive root of unity of order kh, and omega^k = e^(2 pi i/h). A Coxeter element c has an eigenvector for e^(-2 pi i/h) = omega^(-k) on no mirror. These are all hypotheses of Theorem 3.1. The map w -> (matrix of w) is an isomorphism from W onto its complexification. It carries the fixed spaces, the reflection lengths, and so the cosets and the tuples of Park_c(k) of W to those of the complexification, and it commutes with W and with g. So for each T the words "system", "reduced" and "a bijection V^T -> Park_c(k) that commutes with W and carries the multiplication by omega to g" mean the same for W and for its complexification. Theorem 3.1 gives a reduced system, and for this system such a bijection. This is the conjecture.

=== STATEMENTS
W is a finite irreducible real reflection group (IsFinIrrRefl) in dimension n, c a Coxeter element (IsCoxeterElt), h = orderOf c, k = m + 1, omR c m = e^(2 pi i/(kh)), cx W the complexification, e W c the matrix of c.
* coxeter_applies : (1) the hypotheses of StrongParking.theorem_main (Theorem 3.1) hold for cx W, h, omega and e W c: cx W is a finite irreducible complex reflection group, it has (D) with the number h, omega is a primitive root of unity of order kh, and c has an eigenvector for omega^(-k) that is on no mirror. (2) For each family T of n polynomials: T is a system of degree kh + 1 for cx W if and only if it is one for W; T is reduced in the sense of Theorem 3.1 if and only if it is reduced in the sense of Theorem 1.1; the bijection of Theorem 3.1 for cx W, e W c and omega exists if and only if the bijection of the conjecture for W, c and omega exists. (3) The Intermediate Conjecture: there is a reduced system T of degree kh + 1 with a bijection V^T -> Park_c(k) that commutes with W and carries the multiplication by omega to g.

Differences. (1) "contains" is stated as (2) with (3); the proof of (3) uses Theorem 3.1 and (1), (2), and not Theorem 1.1. (2) The group C_(kh) is not named: that omega is its generator is the clause "primitive root of unity of order kh".

No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the printed sentence.
* coxeter_applies : SAME. Theorem 3.1 has the sum n of the lengths, and the statement here has l(c); the two are equal, because l(c) = n (Theorem 3.1). This theorem does not state that equality.
-/

set_option autoImplicit false

namespace StrongParking.TextApply

open MvPolynomial Module Matrix
open ComplexParking
open HXP6R95Aux (e e_surj mat_e crg dual regular order_pos)
open P6R95 (cx)

variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}

theorem isSys_iff (N : ℕ) (T : Fin n → MvPolynomial (Fin n) ℂ) : Printed.IsSys (cx W) N T ↔ PaperP.IsSys W N T := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h2, fun w x i => ?_⟩, h3⟩
    have := congrFun (h1 (e W w) x) i
    rw [mat_e, ← C86.cM_eq] at this; exact this
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun w x => ?_, h1, h3⟩
    obtain ⟨w, rfl⟩ := e_surj w
    rw [mat_e, ← C86.cM_eq]; exact funext fun i => h2 w x i

theorem fix_eq (T : Fin n → MvPolynomial (Fin n) ℂ) : Printed.FixT T = VT T :=
  Set.ext fun _ => ⟨fun h i => congrFun h i, fun h => funext h⟩

theorem isRed_iff (T : Fin n → MvPolynomial (Fin n) ℂ) : Printed.IsRed T ↔ PaperP.Reduced T := by
  unfold Printed.IsRed PaperP.Reduced; rw [fix_eq]; rfl

/-- the bijection of Theorem 3.1 for the complexification is the bijection of the conjecture for `W` -/
theorem iso_iff (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (m : ℕ) (T : Fin n → MvPolynomial (Fin n) ℂ) :
    (∃ Φ : (Fin n → ℂ) → Set (cx W) × (Fin (m + 2) → cx W), Set.BijOn Φ (Printed.FixT T) (LPark (e W c) (m + 1)) ∧
        (∀ w : cx W, ∀ x ∈ Printed.FixT T, mat w *ᵥ x ∈ Printed.FixT T ∧ Φ (mat w *ᵥ x) = Ract w (Φ x)) ∧
        ∀ x ∈ Printed.FixT T, PaperP.omR c m • x ∈ Printed.FixT T ∧ Φ (PaperP.omR c m • x) = Printed.rotG (e W c) (Φ x)) ↔ PaperP.IsoR c m T := by
  have h0 : PaperP.IsoR c m T ↔ P6R95.Three W c m (PaperP.omR c m) T := by
    unfold PaperP.IsoR P6R95.Three; rw [GSTRONG.VT_eq]; rfl
  rw [h0, Remarks.three_iff hW hc, fix_eq]
  refine exists_congr fun Φ => and_congr_right fun h1 => and_congr_right fun _ => forall₂_congr fun x hx => and_congr_right fun _ => ?_
  rw [Printed.rotG_eq _ (h1.mapsTo hx).2.1]

/-- **Section 3.3, the last two sentences**: Theorem 3.1 applies to every Coxeter element `c` and `ω = exp(2πi/(kh))`, `k = m + 1`, and with this `ω` it contains the Intermediate Conjecture. -/
theorem coxeter_applies (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (m : ℕ) :
    (IsCRG (cx W) ∧ IsDuality (cx W) (orderOf c) ∧ IsPrimitiveRoot (PaperP.omR c m) ((m + 1) * orderOf c) ∧
      Printed.HasReg (cx W) (PaperP.omR c m ^ (m + 1))⁻¹ (e W c)) ∧
    (∀ T : Fin n → MvPolynomial (Fin n) ℂ,
      (Printed.IsSys (cx W) ((m + 1) * orderOf c + 1) T ↔ PaperP.IsSys W ((m + 1) * orderOf c + 1) T) ∧
      (Printed.IsRed T ↔ PaperP.Reduced T) ∧
      ((∃ Φ : (Fin n → ℂ) → Set (cx W) × (Fin (m + 2) → cx W), Set.BijOn Φ (Printed.FixT T) (LPark (e W c) (m + 1)) ∧
        (∀ w : cx W, ∀ x ∈ Printed.FixT T, mat w *ᵥ x ∈ Printed.FixT T ∧ Φ (mat w *ᵥ x) = Ract w (Φ x)) ∧
        ∀ x ∈ Printed.FixT T, PaperP.omR c m • x ∈ Printed.FixT T ∧ Φ (PaperP.omR c m • x) = Printed.rotG (e W c) (Φ x)) ↔ PaperP.IsoR c m T)) ∧
    ∃ T, PaperP.IsSys W ((m + 1) * orderOf c + 1) T ∧ PaperP.Reduced T ∧ PaperP.IsoR c m T := by
  have hh := order_pos hW c
  have h0 : (orderOf c : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have h1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hω : IsPrimitiveRoot (PaperP.omR c m) ((m + 1) * orderOf c) := by
    have := Complex.isPrimitiveRoot_exp ((m + 1) * orderOf c) (Nat.mul_pos (Nat.succ_pos m) hh).ne'
    rw [Nat.cast_mul] at this; exact this
  have hp : PaperP.omR c m ^ (m + 1) = Complex.exp (2 * Real.pi * Complex.I / orderOf c) := by
    rw [PaperP.omR, ← Complex.exp_nat_mul]; congr 1; field_simp
  have hr : Printed.HasReg (cx W) (PaperP.omR c m ^ (m + 1))⁻¹ (e W c) := by
    rw [hp]; exact regular hW hc
  have hG := crg hW hc
  have hD := dual hW hc
  refine ⟨⟨hG, hD, hω, hr⟩, fun T => ⟨isSys_iff _ T, isRed_iff T, iso_iff hW hc m T⟩, ?_⟩
  obtain ⟨-, ⟨T, h2, h3⟩, h4, -⟩ := StrongParking.theorem_main hG hD m hω hr
  exact ⟨T, (isSys_iff _ T).mp h2, (isRed_iff T).mp h3, (iso_iff hW hc m T).mp (h4 T h2 h3).2.2⟩

end StrongParking.TextApply
