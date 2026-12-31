/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.TextOrders

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Place: the paper "The Strong Parking Conjecture for reflection groups".

=== PLACE IN THE PAPER
The paper does not print this statement. It adds to Corollary 11.3: on the interval below c the ranks and the reflection lengths are equal, and both are additive.

=== HAND PROOF
Let rk(1-v) + rk(1-v^{-1}c) = n and rk(1-u) + rk(1-u^{-1}v) = rk(1-v). Then the ranks of the three factors of c = u (u^{-1}v) (v^{-1}c) add up to n. By the statement on (A.1) of the paper (TextOrders.rank_length, from the theorem that every label occurs) the length of each factor is its rank. The same statement for c = v (v^{-1}c) gives the length of v. So l(u) + l(u^{-1}v) = rk(1-u) + rk(1-u^{-1}v) = rk(1-v) = l(v).

=== STATEMENTS
* additive : W is a finite irreducible complex reflection group, not trivial, with the duality for h, rho a primitive root of unity of order h, and c in W has an eigenvector for rho on no mirror. If rk(1-v) + rk(1-v^{-1}c) = n and rk(1-u) + rk(1-u^{-1}v) = rk(1-v), then the reflection lengths of u, u^{-1}v, v and v^{-1}c are the ranks of 1 minus the element, and l(u) + l(u^{-1}v) = l(v) and l(v) + l(v^{-1}c) = l(c) = n.

Differences. None is known. The equality of the two orders below c (Corollary 11.3) is NewInterval.intervals; this theorem adds the equality of the two functions on the interval.

No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text above.
* additive : WEAKER than Corollary 11.3: it goes from the ranks to the lengths only. The converse is not in it; NewInterval.intervals has the equality of the two orders.
`CLAIMS.tsv` has no row for this module.
-/

set_option autoImplicit false

namespace StrongParking.LengthAdditivity

open Module Matrix
open ComplexParking
open NCL NCL.CRG NCL.CRG.Rp ComplexParking.WellGen

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {h : ℕ} {ρ : ℂ} {c : W}

/-- **from ranks to reflection lengths on the interval below `c`**: if `u ≤ v ≤ c` for the order by the ranks, then the lengths of `u`, `u⁻¹v`, `v`, `v⁻¹c` are the ranks, and they add up -/
theorem additive (hW : IsCRG W) (hD : IsDuality W h) (hρ : IsPrimitiveRoot ρ h) (hc : IsRegEl c ρ) {u v : W}
    (hv : (1 - ComplexParking.mat v).rank + (1 - ComplexParking.mat (v⁻¹ * c)).rank = n)
    (hu : (1 - ComplexParking.mat u).rank + (1 - ComplexParking.mat (u⁻¹ * v)).rank = (1 - ComplexParking.mat v).rank) :
    (rlen u = (1 - ComplexParking.mat u).rank ∧ rlen (u⁻¹ * v) = (1 - ComplexParking.mat (u⁻¹ * v)).rank ∧ rlen v = (1 - ComplexParking.mat v).rank ∧
      rlen (v⁻¹ * c) = (1 - ComplexParking.mat (v⁻¹ * c)).rank) ∧
    rlen u + rlen (u⁻¹ * v) = rlen v ∧ rlen v + rlen (v⁻¹ * c) = rlen c ∧ rlen c = n := by
  obtain ⟨⟨hl, -⟩, H⟩ := TextOrders.rank_length hW hD hρ hc
  have h2 := (H 1 ![v, v⁻¹ * c] (by simp)).2 (by simpa [Fin.sum_univ_two] using hv)
  have h3 := (H 2 ![u, u⁻¹ * v, v⁻¹ * c] (by simp [mul_assoc])).2 (by simp [Fin.sum_univ_three]; omega)
  have a1 : rlen v = (1 - ComplexParking.mat v).rank := h2 0
  have a2 : rlen (v⁻¹ * c) = (1 - ComplexParking.mat (v⁻¹ * c)).rank := h2 1
  have a3 : rlen u = (1 - ComplexParking.mat u).rank := h3 0
  have a4 : rlen (u⁻¹ * v) = (1 - ComplexParking.mat (u⁻¹ * v)).rank := h3 1
  refine ⟨⟨a3, a4, a1, a2⟩, ?_, ?_, hl⟩
  · rw [a3, a4, a1]; exact_mod_cast hu
  · rw [a1, a2, hl]; exact_mod_cast hv

end StrongParking.LengthAdditivity
