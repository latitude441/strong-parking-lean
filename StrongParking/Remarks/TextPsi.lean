/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.ExampleS3Rotation

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Paper: "The Strong Parking Conjecture for reflection groups".

=== PRINTED TEXT
* text after Proposition 13.2 (points_eq_Psi) :
For $m = 3$ and $k = 1$ this bijection is the map $\Psi$ of Proposition 8.1, by Example 6.7.

=== HAND PROOF
Let a = (u W_Fix(v_0); v_0, v_1) be in Park_c(1). By the table, v = (v_0, v_1) is one of (c, 1), (1, c), (s_l, s_(l-1)), and the point p of its row is (0,0), (1,0), 4^(-1/3)(1, z^l). By Example 6.7 the label at p of the point s = pi(p) is v (lab0, lab1, lab2). Psi maps (u W_Fix(v_0); v) to u p by its definition. So the two maps agree at a.

=== STATEMENTS
* points_eq_Psi: for every pencil for m = 3 and k = 1: a map Psi with the defining property of Proposition 8.1 (Psi(u W_Fix(L_0); L) = u P whenever L is the label at P) that is a bijection Park_c(1) -> V^Theta exists; a map Phi with the property of Proposition 13.2 (Phi(u W_Fix(v_0); v) = u p for the row (v, p) of the table) that is a bijection exists; and any two such maps are equal on Park_c(1).

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed sentence.
* points_eq_Psi : SAME.
-/

set_option autoImplicit false
set_option linter.all false

namespace StrongParking.TextClaims

open MvPolynomial Module Matrix
open ComplexParking ComplexParking.Printed ComplexParking.PLP8
open NCL NCL.CRG NCL.CRG.Rp ComplexParking.WellGen

open StrongParking.ExampleS3

/-- **After Proposition 13.2**: for `m = 3` and `k = 1` the bijection of Proposition 13.2 is the map `Ψ` of Proposition 8.1. -/
theorem points_eq_Psi {M0 M1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℂ)} (hM : IsPencil (fD 3) (θD 3) 1 M0 M1) :
    -- the two maps exist
    (∃ Ψ : Set (Dih 3) × (Fin 2 → Dih 3) → (Fin 2 → ℂ), (∀ s P L, LabAt (fD 3) 1 3 (cD 3) vv 0 s L P → ∀ u : Dih 3, Ψ (cosetFix u (L 0), L) = mat u *ᵥ P) ∧
      Set.BijOn Ψ (LPark (cD 3) 1) {x | Theta (fD 3) (θD 3) 1 3 M0 M1 1 x = x}) ∧
    (∃ Φ : Set (Dih 3) × (Fin 2 → Dih 3) → (Fin 2 → ℂ), (∀ u v p, Row 3 1 v p → Φ (cosetFix u (v 0), v) = mat u *ᵥ p) ∧
      Set.BijOn Φ (LPark (cD 3) 1) {x | Theta (fD 3) (θD 3) 1 3 M0 M1 1 x = x}) ∧
    -- they are equal
    ∀ Ψ Φ : Set (Dih 3) × (Fin 2 → Dih 3) → (Fin 2 → ℂ),
      (∀ s P L, LabAt (fD 3) 1 3 (cD 3) vv 0 s L P → ∀ u : Dih 3, Ψ (cosetFix u (L 0), L) = mat u *ᵥ P) →
      (∀ u v p, Row 3 1 v p → Φ (cosetFix u (v 0), v) = mat u *ᵥ p) → ∀ a ∈ LPark (cD 3) 1, Φ a = Ψ a := by
  have S := dih_setting h3
  refine ⟨?_, ?_, fun Ψ Φ hΨ hΦ a ha => ?_⟩
  · obtain ⟨Ψ, -, h1, h2, -⟩ := proposition_Psi S hM hcvv Pm_vv 0
    exact ⟨Ψ, fun s P L H u => (h1 s P L H u).2, h2⟩
  · obtain ⟨-, -, -, Φ, h1, h2, -⟩ := StrongParking.proposition_points (K := 0) h3 hM
    exact ⟨Φ, h1, h2⟩
  · obtain ⟨⟨u, hu⟩, p, hp⟩ := (mem_park h3 a).mp ha
    obtain ⟨C, v⟩ := a
    simp only at hu hp
    subst hu
    rw [hΦ u v p hp]
    have key : ∃ s, LabAt (fD 3) 1 3 (cD 3) vv 0 s v p := by
      have hp' := hp
      cases hp' with
      | r1 =>
        refine ⟨![0, 0], ?_⟩
        have e : PLP8.one 1 0 (cD 3) = ![cD 3, 1] := by funext i; fin_cases i <;> simp [PLP8.one]
        have e' : (![0, 0] : Fin 2 → ℂ) = 0 := by funext i; fin_cases i <;> rfl
        rw [e, e']; exact e' ▸ lab0
      | r2 j h1 h2 =>
        obtain rfl : j = 1 := le_antisymm h2 h1
        refine ⟨![0, -1], ?_⟩
        have e : PLP8.one 1 1 (cD 3) = ![1, cD 3] := by funext i; fin_cases i <;> simp [PLP8.one]
        rw [Row.uniq h3 hp row2 rfl, e]; exact lab1
      | r3 j l h1 h2 =>
        obtain rfl : j = 1 := le_antisymm h2 h1
        refine ⟨![a0 * ze 3 ^ l, -1 / 2], ?_⟩
        have e : PLP8.two 1 0 1 (sD 3 l) (sD 3 (l - 1)) = ![sD 3 l, sD 3 (l - 1)] := by funext i; fin_cases i <;> simp [PLP8.two]
        rw [Row.uniq h3 hp (row3 l) rfl, e]; exact lab2 l
      | r4 i j l h1 h2 h3 => omega
    obtain ⟨s, hs⟩ := key
    exact (hΨ s p v hs u).symm

end StrongParking.TextClaims
