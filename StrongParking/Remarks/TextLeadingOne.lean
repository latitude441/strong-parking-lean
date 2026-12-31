/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.S12_7b

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The leading coefficients of f_2 and f_3 in Section B.7

Place: "The Strong Parking Conjecture for reflection groups", Section B.7, the items G_24 and G_27.

=== PRINTED TEXT
Let $f_2$ be the multiple of $\det H(f_1)$ with leading coefficient $1$ in the lexicographic order $x > y > z$, let $\xi_2 = H(f_1,f_1)\operatorname{grad} f_2$ and $\xi_1 = H(f_1,f_2)\operatorname{grad} f_2$, and let $f_3$ be the multiple of $(\operatorname{grad} f_2)^{\mathsf T}\xi_2$ with leading coefficient $1$.
[For G_27:] We define $f_2$, $f_3$, $\xi_1$, $\xi_2$ in the same way as for $G_{24}$.

=== PROOF IN WORDS
The Lean definitions of f_2 and f_3 have written constants. `d24_den`, `e24_den`, `d27_den`, `e27_den` give the monomials of det H(f_1) and of the product. The first monomial of each list is larger than all others in the lexicographic order, so its coefficient is the leading coefficient. The constant is the inverse of it.

=== WHAT THE THEOREM SAYS
`leading_one`: for G_24 and for G_27, f_2 is a constant times det H(f_1), f_3 is a constant times (grad f_2)^T xi_2, and both have the leading coefficient 1 in Mathlib's order `MonomialOrder.lex` on three variables, in which X 0 > X 1 > X 2.

=== WHAT IT DOES NOT SAY
Nothing on the groups or on the systems.

=== READER
A separate AI reader read the Lean statements and their definitions, not the proofs, and compared them with the printed sentences. This is not a check by a person.
Reader verdict, `leading_one`: FAITHFUL. The reader computed the leading coefficients again from the Lean definitions.
-/

namespace StrongParking.TextLeadingOne

open MvPolynomial Matrix
open StrongParking.Remark127
open scoped MonomialOrder

/-- the exponent of a term of a list -/
noncomputable def ex (u : Tm) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![u.1, u.2.1, u.2.2.1]

/-- the term `u` is smaller than the term `s` in the lexicographic order -/
def lt3 (s u : Tm) : Bool := decide (u.1 < s.1 ∨ (u.1 = s.1 ∧ (u.2.1 < s.2.1 ∨ (u.2.1 = s.2.1 ∧ u.2.2.1 < s.2.2.1))))

theorem lt_ex {s u : Tm} (h : lt3 s u = true) : ex u ≺[MonomialOrder.lex] ex s := by
  rw [MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]
  rcases of_decide_eq_true h with h | ⟨h0, h | ⟨h1, h⟩⟩
  · exact ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), h⟩
  · refine ⟨1, fun j hj => ?_, h⟩
    fin_cases j
    · exact h0
    · exact absurd hj (by decide)
    · exact absurd hj (by decide)
  · refine ⟨2, fun j hj => ?_, h⟩
    fin_cases j
    · exact h0
    · exact h1
    · exact absurd hj (by decide)

theorem dt_monomial (t : ℂ) (u : Tm) : dt t u = monomial (ex u) (cv t u.2.2.2.1 u.2.2.2.2) := by
  rw [dt, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  rfl

theorem degree_tail (t : ℂ) {s : Tm} (h0 : (0 : Fin 3 →₀ ℕ) ≺[MonomialOrder.lex] ex s) :
    ∀ p : SP, p.all (lt3 s) = true → MonomialOrder.lex.degree (den t p) ≺[MonomialOrder.lex] ex s
  | [], _ => by rw [den_nil, MonomialOrder.degree_zero]; exact h0
  | u :: p, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [den_cons, dt_monomial]
    refine lt_of_le_of_lt MonomialOrder.degree_add_le (max_lt ?_ (degree_tail t h0 p h.2))
    exact lt_of_le_of_lt (MonomialOrder.degree_monomial_le _) (lt_ex h.1)

theorem monic_den {κ t : ℂ} (s : Tm) (p : SP) (h : p.all (lt3 s) = true) (h0 : lt3 s (0, 0, 0, 0, 0) = true) (hκ : κ * cv t s.2.2.2.1 s.2.2.2.2 = 1) :
    MonomialOrder.lex.Monic (C κ * den t (s :: p)) := by
  classical
  have h1 : ex (0, 0, 0, 0, 0) = 0 := by ext i; fin_cases i <;> rfl
  have h2 := degree_tail t (h1 ▸ lt_ex h0) p h
  have hc : cv t s.2.2.2.1 s.2.2.2.2 ≠ 0 := fun h3 => by rw [h3, mul_zero] at hκ; exact zero_ne_one hκ
  have h3 : MonomialOrder.lex.degree (dt t s) = ex s := by rw [dt_monomial, MonomialOrder.degree_monomial, ite_eq_right hc]
  rw [MonomialOrder.Monic, MonomialOrder.leadingCoeff_mul, MonomialOrder.leadingCoeff_C, den_cons, MonomialOrder.leadingCoeff_add_of_lt (by rw [h3]; exact h2), dt_monomial,
    MonomialOrder.leadingCoeff_monomial, hκ]

theorem leading_one :
    (∃ a : ℂ, f24_2 = C a * (hess f24).det) ∧ MonomialOrder.lex.Monic f24_2 ∧
    (∃ a : ℂ, f24_3 = C a * (grad f24_2 ⬝ᵥ xi f24 f24 f24_2)) ∧ MonomialOrder.lex.Monic f24_3 ∧
    (∃ a : ℂ, f27_2 = C a * (hess f27).det) ∧ MonomialOrder.lex.Monic f27_2 ∧
    (∃ a : ℂ, f27_3 = C a * (grad f27_2 ⬝ᵥ xi f27 f27 f27_2)) ∧ MonomialOrder.lex.Monic f27_3 := by
  refine ⟨⟨_, rfl⟩, ?_, ⟨_, rfl⟩, ?_, ⟨_, rfl⟩, ?_, ⟨_, rfl⟩, ?_⟩
  · rw [f24_2, inv2, ← d24_den, show d24L = (6, 0, 0, -864, -432) :: d24L.tail from rfl]
    refine monic_den _ _ (by decide +kernel) (by decide +kernel) ?_
    have h : cv al (-864) (-432) = c24 := by rw [cv, c24]; push_cast; ring
    exact (congrArg _ h).trans (inv_mul_cancel₀ c24_ne)
  · rw [f24_3, inv3_eq, ← e24_den, ← C_mul, ← mul_assoc, ← C_mul, show e24L = (14, 0, 0, 967458816, -2418647040) :: e24L.tail from rfl]
    refine monic_den _ _ (by decide +kernel) (by decide +kernel) ?_
    have h : cv al 967458816 (-2418647040) = c24 * c24 * e24 := by
      have h1 := al_sq
      push_cast at h1
      rw [cv, c24, e24]; push_cast
      linear_combination (483729408 * al + 2418647040) * h1
    refine (congrArg _ h).trans ?_
    have h1 := c24_ne
    have h2 := e24_ne
    field_simp
  · rw [f27_2, inv2, ← d27_den, show d27L = (11, 1, 0, -121500, 0) :: d27L.tail from rfl]
    refine monic_den _ _ (by decide +kernel) (by decide +kernel) ?_
    simp [cv]
  · rw [f27_3, inv3_eq, ← e27_den, ← C_mul, ← mul_assoc, ← C_mul, show e27L = (30, 0, 0, -59787112500000, 0) :: e27L.tail from rfl]
    refine monic_den _ _ (by decide +kernel) (by decide +kernel) ?_
    simp [cv]; norm_num

end StrongParking.TextLeadingOne
