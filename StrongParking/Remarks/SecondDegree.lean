/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.TextFacts
public import StrongParking.ShortProofs.AppendixBNotReduced

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Lemma B.2 in one theorem

Place: "The Strong Parking Conjecture for reflection groups", Lemma B.2.

=== PRINTED TEXT
Let $n \ge 3$. If $h$ is odd, then $d_2 = 3$, that is, $W$ has an invariant of degree $3$ that is not $0$.

=== PROOF IN WORDS
By `AppendixB.degree_three` (the trace proof of the paper) one of the degrees of W is 3 if h is odd. The degrees do not depend on the basic invariants, up to their order, so each list of degrees contains 3.
In an increasing list d_1 = 2 and d_i > 2 for i > 1 (`TextFacts.facts_one`). So the degree 3 is at a place i > 1, and 2 < d_2 <= d_i = 3. Hence d_2 = 3.
Basic invariants with increasing degrees exist: sort any system. The second one has the degree 3. It is not 0, because the gradients of basic invariants are linearly independent over the invariants (`gradients_basis`).

=== WHAT THE THEOREM SAYS
`second_degree`: W is a finite irreducible real reflection group on R^n, n >= 3, and c is any Coxeter element of W. If the order h of c is odd, then
(1) there are basic invariants of W with increasing degrees; (2) for each such system the second degree is 3; (3) there is a complex polynomial that is not 0, is homogeneous of degree 3 and is invariant under W.
The hypothesis 3 <= d_2 of `AppendixB.second_degree_three` is gone.

=== WHAT IT DOES NOT SAY
It says nothing for n <= 2 or for even h. The invariant has complex coefficients. h is the order of a Coxeter element, as in the paper.

=== READER
A separate AI reader read the Lean statements and their definitions, not the proofs, and compared them with the printed sentences. This is not a check by a person.
Reader verdict, `second_degree`: FAITHFUL. No hypothesis is added. `d_2` is the second entry of any increasing list of degrees of basic invariants.
-/

namespace StrongParking.SecondDegree

open MvPolynomial Module Matrix
open ComplexParking HXP6R95Aux P6R95

variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}

/-- basic invariants can be put in an order with increasing degrees -/
theorem sorted_invariants (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) :
    ∃ (f : Fin n → MvPolynomial (Fin n) ℂ) (d : Fin n → ℕ), BasicInv (cx W) f d ∧ Monotone d := by
  obtain ⟨⟨d, f, hf⟩, -⟩ := exists_degrees (crg hW hc)
  refine ⟨f ∘ Tuple.sort d, d ∘ Tuple.sort d, ⟨fun i => hf.hom _, fun i => hf.inv _, fun p hp => ?_⟩, Tuple.monotone_sort d⟩
  obtain ⟨q, rfl⟩ := hf.gen p hp
  refine ⟨rename (Tuple.sort d).symm q, ?_⟩
  rw [aeval_rename]
  congr 2
  funext i
  simp

theorem second_degree (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (hn : 3 ≤ n) (hodd : Odd (orderOf c)) :
    (∃ (f : Fin n → MvPolynomial (Fin n) ℂ) (d : Fin n → ℕ), BasicInv (cx W) f d ∧ Monotone d) ∧
    (∀ (f : Fin n → MvPolynomial (Fin n) ℂ) (d : Fin n → ℕ), BasicInv (cx W) f d → Monotone d → d ⟨1, by omega⟩ = 3) ∧
    ∃ g : MvPolynomial (Fin n) ℂ, g ≠ 0 ∧ g.IsHomogeneous 3 ∧ ∀ (w : cx W) x, eval (mat w *ᵥ x) g = eval x g := by
  have := hW.fin
  have := Fintype.ofFinite W
  obtain ⟨D, hDc, hρ, hh⟩ := PARKRANGE.get_dat hW hc
  obtain ⟨α, s, hs, hprod⟩ := NCL.cox_sys hc
  obtain ⟨j, hj⟩ := AppendixB.degree_three hs hW hn hρ (hDc.trans hprod) (hh ▸ hodd)
  have key : ∀ (f : Fin n → MvPolynomial (Fin n) ℂ) (d : Fin n → ℕ), BasicInv (cx W) f d → Monotone d → d ⟨1, by omega⟩ = 3 := by
    intro f d hf hd
    obtain ⟨σ, hσ⟩ := degrees_perm (crg hW hc) ⟨f, hf⟩ ⟨D.p, TextFacts.dat_basic hρ⟩
    obtain ⟨-, h0, h2, -⟩ := TextFacts.facts_one hW hc hn hf hd
    have h3 : d (σ j) = 3 := by rw [← hσ, hj]
    have h4 : 1 ≤ (σ j).1 := by
      rcases Nat.eq_zero_or_pos (σ j).1 with h | h
      · rw [show σ j = ⟨0, by omega⟩ from Fin.ext h, h0] at h3; omega
      · exact h
    have h5 : d ⟨1, by omega⟩ ≤ d (σ j) := hd (Fin.le_def.mpr h4)
    have := h2 ⟨1, by omega⟩ le_rfl
    omega
  obtain ⟨f, d, hf, hd⟩ := sorted_invariants hW hc
  refine ⟨⟨f, d, hf, hd⟩, key, f ⟨1, by omega⟩, fun h0 => ?_, key f d hf hd ▸ hf.hom _, hf.inv _⟩
  obtain ⟨-, -, hli, -⟩ := TextGradients.gradients_basis hW hc hf
  have h1 := hli (Pi.single ⟨1, by omega⟩ 1) fun t => by
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i = ⟨1, by omega⟩
    · subst hi; rw [h0, map_zero, mul_zero]
    · rw [Pi.single_eq_of_ne hi, map_zero, zero_mul]
  have h2 := congrFun h1 ⟨1, by omega⟩
  rw [Pi.single_eq_same] at h2
  exact one_ne_zero h2

end StrongParking.SecondDegree
