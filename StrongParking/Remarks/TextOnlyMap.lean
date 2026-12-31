/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Statements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Paper: "The Strong Parking Conjecture for reflection groups".

=== PRINTED TEXT
* Section 13.3, second paragraph (only_map) :
Let $F \colon V \to \C^n$ be the finite map of Lemma 5.1, whose coordinates are the elementary symmetric functions of the roots of $\pi(x)$. By (5.8) each root $t$ of $\pi(x)$ moves with the speed $ht^{k+1}$ if $x$ moves with the velocity $\sys(x)$. As $F$ is finite, $dF_x$ is invertible for $x$ in a dense open set. So $\sys$ is the only polynomial map $V \to V$ with this property, and it is enough to have the property for $x$ in a dense set.

=== HAND PROOF
speed_Theta. By the chain rule and J(x) E(x) = U(pi(x)) the derivative of pi along Theta(x) is (-1)^k h U^(k+1) e_n. By the formula for the derivative of the elementary symmetric functions of the roots along the powers of U, F_i changes with the speed sum_j h t_j^(k+1) (d e_i / d t_j)(t), that is, as if each root t_j moves with the speed h t_j^(k+1).
only_map. Let T have the same speeds on a dense set A. Then dF_x (T(x) - Theta(x)) = 0 on A, so for all x, because both sides are polynomials. F is a finite map, so its Jacobian determinant is not the zero polynomial, and a vector of polynomials that dF kills is 0 (fin_kill). So T = Theta.

=== STATEMENTS
* only_map: for a setting, a pencil and k >= 1, and for a dense set A in V: a polynomial map T has on A the root speeds h t_j^(k+1) if and only if T = Theta on all of V. The speeds are stated for the coordinates of F: the derivative of the i-th elementary symmetric function of the roots along T(x) is sum_j h t_j^(k+1) times the j-th partial derivative of e_i at (t_1, .., t_n). Where the roots are different this is the same as the speeds of the single roots, because the Jacobian matrix of e_1, .., e_n is then invertible; where roots coincide it is the only way to state a speed without a choice. (t_1, .., t_n) runs through all lists of the roots of pi(x) with multiplicity.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed sentence.
* only_map : SAME. The map F is a hypothesis here (IsLL); Lemma 5.1 gives it.
-/

set_option autoImplicit false
set_option linter.all false

namespace StrongParking.TextClaims

open MvPolynomial Module Matrix
open ComplexParking ComplexParking.Printed
open NCL NCL.CRG NCL.CRG.Rp

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}

/-! ## Derivatives of polynomials along lines -/

theorem line_deriv (x u : Fin n → ℂ) (p : MvPolynomial (Fin n) ℂ) : HasDerivAt (fun l : ℂ => eval (x + l • u) p) (de x u p) 0 := by
  have h1 : HasDerivAt (fun l : ℂ => x + l • u) u 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const u).const_add x
  have h2 := deriv_curve p h1
  simpa using h2

theorem jac_de (g : Fin n → MvPolynomial (Fin n) ℂ) (x u : Fin n → ℂ) (i : Fin n) : (Jac g x *ᵥ u) i = de x u (g i) := by
  simp only [Jac, de, mulVec, dotProduct, Matrix.of_apply]

theorem de_mul' (x u : Fin n → ℂ) (p q : MvPolynomial (Fin n) ℂ) : de x u (p * q) = eval x p * de x u q + eval x q * de x u p := by
  simp only [de, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]; ring

theorem de_X' (x u : Fin n → ℂ) (i : Fin n) : de x u (X i) = u i := by
  simp only [de, pderiv_X]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_apply, Ne.symm hj]
  · simp

theorem de_C' (x u : Fin n → ℂ) (a : ℂ) : de x u (C a) = 0 := by simp [de]

theorem chain (g : Fin n → MvPolynomial (Fin n) ℂ) (p : MvPolynomial (Fin n) ℂ) (x u : Fin n → ℂ) : de x u (aeval g p) = de (Pm g x) (Jac g x *ᵥ u) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact (de_C' x u a).trans (de_C' _ _ a).symm
  | add p q hp hq => rw [map_add, de_add, hp, hq, de_add]
  | mul_X p i hp =>
    rw [map_mul, aeval_X, de_mul', hp, de_mul', de_X', jac_de, NCL.eval_aeval, eval_X]; rfl

theorem jac_comp (g q : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) : Jac (fun i => aeval g (q i)) x = Jac q (Pm g x) * Jac g x := by
  refine Matrix.mulVec_injective (funext fun u => funext fun i => ?_)
  rw [jac_de, chain, ← mulVec_mulVec, jac_de]

/-! ## `Θ` is the only polynomial map with its speeds -/

/-- a derivation that kills the coordinates of a finite map is 0 -/
theorem fin_kill {G : Fin n → MvPolynomial (Fin n) ℂ} (hG : IsFinMap G) (v : Fin n → MvPolynomial (Fin n) ℂ) (hv : ∀ i, ∑ j, pderiv j (G i) * v j = 0) : ∀ s, v s = 0 := by
  let D : Derivation ℂ (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ) := mkDerivation ℂ v
  have hD : ∀ p, D p = ∑ j, pderiv j p * v j := fun p => by
    induction p using MvPolynomial.induction_on with
    | C a => rw [show D (C a) = 0 from D.map_algebraMap a]; simp
    | add p q hp hq => rw [map_add, hp, hq, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by rw [map_add, add_mul]
    | mul_X p i hp =>
      have e : ∀ j, pderiv j (p * X i) * v j = p * (if j = i then v j else 0) + X i * (pderiv j p * v j) := fun j => by
        rw [Derivation.leibniz, pderiv_X]
        by_cases h : j = i
        · subst h; simp; ring
        · simp [Pi.single_apply, h, Ne.symm h]; ring
      rw [D.leibniz, hp, mkDerivation_X, Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      simp
  have h0 : ∀ q : MvPolynomial (Fin n) ℂ, D (aeval (R := ℂ) G q) = 0 := fun q => by
    induction q using MvPolynomial.induction_on with
    | C a => rw [aeval_C]; exact D.map_algebraMap a
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p i hp => rw [map_mul, aeval_X, D.leibniz, hp, hD, hv]; simp
  have h1 : ∀ (a : MvPolynomial (Fin n) ℂ) (p : Polynomial (MvPolynomial (Fin n) ℂ)),
      D (p.eval₂ (aeval (R := ℂ) G).toRingHom a) = (Polynomial.derivative p).eval₂ (aeval (R := ℂ) G).toRingHom a * D a := by
    intro a p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq, map_add, Polynomial.eval₂_add, add_mul]
    | monomial m r =>
      rw [Polynomial.eval₂_monomial, Polynomial.derivative_monomial, Polynomial.eval₂_monomial, D.leibniz, D.leibniz_pow]
      have := h0 r
      change _ + _ • D (aeval G r) = _
      rw [this]; simp; ring
  intro s
  obtain ⟨p, hp, hp0⟩ := hG.to_isIntegral (X s)
  have key : ∀ (m : ℕ) (p : Polynomial (MvPolynomial (Fin n) ℂ)), p.Monic → p.natDegree = m → p.eval₂ (aeval (R := ℂ) G).toRingHom (X s) = 0 → D (X s) = 0 := by
    intro m
    induction m with
    | zero =>
      intro p hp hd h2
      rw [hp.natDegree_eq_zero.mp hd, Polynomial.eval₂_one] at h2; exact absurd h2 one_ne_zero
    | succ m ih =>
      intro p hp hd h2
      have h3 := h1 (X s) p
      rw [h2, map_zero] at h3
      rcases mul_eq_zero.mp h3.symm with h4 | h4
      · have hm : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        have hu : IsUnit (C ((m : ℂ) + 1) : MvPolynomial (Fin n) ℂ) := (isUnit_iff_ne_zero.mpr hm).map C
        have hc : (Polynomial.derivative p).coeff m = C ((m : ℂ) + 1) := by
          rw [Polynomial.coeff_derivative, show p.coeff (m + 1) = 1 by rw [← hd]; exact hp]; simp
        have hle : (Polynomial.derivative p).natDegree ≤ m := by have := Polynomial.natDegree_derivative_le p; omega
        let q := Polynomial.C (C ((m : ℂ) + 1)⁻¹) * Polynomial.derivative p
        have hqc : q.coeff m = 1 := by rw [Polynomial.coeff_C_mul, hc, ← C_mul, inv_mul_cancel₀ hm, C_1]
        have hql : q.natDegree ≤ m := (Polynomial.natDegree_C_mul_le _ _).trans hle
        have hqm : q.Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one m hql hqc
        refine ih q hqm (le_antisymm hql (Polynomial.le_natDegree_of_ne_zero (by rw [hqc]; exact one_ne_zero))) ?_
        rw [Polynomial.eval₂_mul, h4, mul_zero]
      · exact h4
  have := key _ p hp rfl hp0
  rwa [mkDerivation_X] at this

theorem jac_Theta (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) (k : ℕ) (x : Fin n → ℂ) :
    Jac f x *ᵥ Theta f θ last h M0 M1 k x = (h : ℂ) • Am last M0 M1 (k + 1) (Pm f x) := by
  obtain ⟨-, -, -, hJ, -⟩ := StrongParking.lemma_linear S hM
  rw [Theta, mulVec_smul, mulVec_mulVec, ← Matrix.mul_assoc, hJ, ← pow_succ', Am, smul_smul, pow_succ (-1 : ℂ) (k + 1), pow_succ (-1 : ℂ) k]
  congr 1; ring

/-- the speeds of `Θ` -/
theorem speed_Theta (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {Λ : Fin n → MvPolynomial (Fin n) ℂ} (hΛ : IsLL last M0 M1 Λ) (k : ℕ) (x t : Fin n → ℂ) (ht : IsRts last M0 M1 (Pm f x) t) :
    dT (Ff f Λ) x *ᵥ Theta f θ last h M0 M1 k x = fun i : Fin n => ∑ j, ((h : ℂ) * t j ^ (k + 1)) * eval t (pderiv j (esymm (Fin n) ℂ ((i : ℕ) + 1))) := by
  obtain ⟨B, hB, -⟩ := bf_exists (n := n) (Polynomial.X ^ (k + 1))
  have h1 := StrongParking.lemma_speed_two S hM hΛ (k + 1) hB (Pm f x)
  have h2 : dT (Ff f Λ) x = dT Λ (Pm f x) * Jac f x := jac_comp f Λ x
  rw [h2, ← mulVec_mulVec, jac_Theta S hM, mulVec_smul, h1]
  funext i
  rw [Pi.smul_apply, ← HasT.esv_eq hΛ ht, hB t i, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp; ring

/-- **Section 13.3, before Proposition 13.3.** `Θ` is the only polynomial map `T` such that, for `x` in a dense set, the roots `t_1, .., t_n` of `π(x)` move with the speeds `h t_j^(k+1)` if `x` moves
with the velocity `T(x)`. The speeds are stated for the elementary symmetric functions of the roots, the coordinates of `F`. -/
theorem only_map (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {Λ : Fin n → MvPolynomial (Fin n) ℂ} (hΛ : IsLL last M0 M1 Λ) {k : ℕ} (hk : 1 ≤ k)
    {A : Set (Fin n → ℂ)} (hA : Dense A) (T : Fin n → MvPolynomial (Fin n) ℂ) :
    (∀ x ∈ A, ∀ t, IsRts last M0 M1 (Pm f x) t →
      dT (Ff f Λ) x *ᵥ Pm T x = fun i : Fin n => ∑ j, ((h : ℂ) * t j ^ (k + 1)) * eval t (pderiv j (esymm (Fin n) ℂ ((i : ℕ) + 1)))) ↔
    ∀ x, Pm T x = Theta f θ last h M0 M1 k x := by
  refine ⟨fun H => ?_, fun H x _ t ht => by rw [H x]; exact speed_Theta S hM hΛ k x t ht⟩
  obtain ⟨T', hT', -⟩ := StrongParking.proposition_map S hM hk
  have hF := (StrongParking.lemma_finite S hM hΛ).1.2
  have h1 := fin_kill hF (fun j => T j - T' j) fun i => by
    refine pext fun y => ?_
    rw [map_zero]
    have hc : Continuous fun x : Fin n → ℂ => eval x (∑ j, pderiv j (Ff f Λ i) * (T j - T' j)) := MvPolynomial.continuous_eval _
    refine congrFun (hc.ext_on hA (continuous_const (y := (0 : ℂ))) fun x hx => ?_) y
    obtain ⟨t, Ht⟩ := hasT_ex S hM (Pm f x)
    have e1 := H x hx t Ht.isRts
    have e2 := speed_Theta S hM hΛ k x t Ht.isRts
    rw [← hT' x] at e2
    have e3 := congrFun (e1.trans e2.symm) i
    simp only [dT, mulVec, dotProduct, Matrix.of_apply, Pm] at e3
    simp only [map_sum, map_mul, map_sub, mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr e3
  intro x
  rw [← hT' x]
  exact funext fun j => congrArg (eval x) (sub_eq_zero.mp (h1 j))

end StrongParking.TextClaims
