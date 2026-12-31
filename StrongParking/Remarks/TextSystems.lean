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
* text after Corollary 8.9 (rank_one_reduced) :
For $n = 1$ every system is reduced, because $T(x) = \alpha x^{kh+1}$ with $\alpha \ne 0$.
* displays before Lemma 9.1 (dpi_TX) :
T_X(x) \coloneqq h\,E(x)X(\pi(x)), \qquad G_X(s) \coloneqq U(s)X(s) - U(s)e_n . ... \[ d\pi_x(T_X(x) - x) = h\,G_X(\pi(x)) \qquad (x \in V) . \]
* text after Corollary 9.7 (dihedral_ten) :
For example, let $W$ be the dihedral group of order $10$, so $h = 5$. Then the only $W$-equivariant map $V \to V$ with coordinates of degree $2$ is $0$.

=== HAND PROOF
rank_one_reduced. T_0 is homogeneous of degree kh+1 in one variable, so T_0 = a x^(kh+1) with a = T_0(1). If a = 0, then 1 is a zero of T, against the definition of a system. At a fixed point x and for u with dT_x u = u: if x = 0, then dT_x = 0 and u = 0. If x != 0, then a x^(kh) = 1, so (kh+1) u = u and u = 0.
dpi_TX. By the Euler identity x = h E(x) e_n. So T_X(x) - x = h E(x)(X(pi(x)) - e_n). Multiply by J(x) = d pi_x and use J(x) E(x) = U(pi(x)): the result is h (U X - U e_n) at pi(x), which is h G_X(pi(x)).
dihedral_ten. Let z = exp(2 pi i/5). The rotation (x_0,x_1) -> (z x_0, z^(-1) x_1) is in the group. A monomial x_0^a x_1^b with a + b = 2 is multiplied by z^(a-b), and a - b is 2, 0 or -2. In T_0 the factor must be z, in T_1 it must be z^(-1). As z has the order 5, none of the three values is 1 or -1 modulo 5. So every coefficient is 0.

=== STATEMENTS
* rank_one_reduced: for every subgroup W of GL_1(C), all k, h >= 1 and every system T of degree kh+1 for W, T_0 = a x^(kh+1) with a != 0, and T is reduced. More general than printed: W is any subgroup, (D) is not used.
* dpi_TX: for every setting (basic invariants, basic fields, degrees, h) and every polynomial map X (no weight condition), J(x)(T_X(x) - x) = h G_X(pi(x)) for all x. Jac f x is the matrix of d pi_x.
* dihedral_ten: every pair of quadratic forms that commutes with the matrices of I_2(5), in the coordinates (z,w) of Section 13.1, is 0.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed sentence.
* rank_one_reduced : STRONGER: any subgroup of GL_1(C) and any h >= 1.
* dpi_TX : STRONGER: every polynomial map X, with no condition on the weights.
* dihedral_ten : SAME.
-/

set_option autoImplicit false
set_option linter.all false

namespace StrongParking.TextClaims

open MvPolynomial Module Matrix
open ComplexParking ComplexParking.Printed
open NCL NCL.CRG NCL.CRG.Rp

section orbit
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}

/-- **Section 9.1**, the display before Lemma 9.1. -/
theorem dpi_TX (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) (X : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    Jac f x *ᵥ (TX f θ h M1 X x - x) = (h : ℂ) • GX last M0 M1 X (Pm f x) := by
  obtain ⟨-, -, -, hJ, -, -, -, -, hx, -⟩ := StrongParking.lemma_linear S hM
  have e : TX f θ h M1 X x - x = (h : ℂ) • (Em f θ M1 x *ᵥ (Pm X (Pm f x) - en last)) := by
    rw [TX, mulVec_sub, smul_sub, ← hx x]
  rw [e, mulVec_smul, mulVec_mulVec, hJ, mulVec_sub, GX]

end orbit

/-- **Text after Corollary 8.9.** Let `n = 1`. Every system is reduced. -/
theorem rank_one_reduced {W : Subgroup (GL (Fin 1) ℂ)} {k h : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h) {T : Fin 1 → MvPolynomial (Fin 1) ℂ} (hT : Printed.IsSys W (k * h + 1) T) :
    (∃ α : ℂ, α ≠ 0 ∧ T 0 = C α * X 0 ^ (k * h + 1)) ∧ IsRed T := by
  obtain ⟨-, hhom, hz⟩ := hT
  have hN : k * h ≠ 0 := by positivity
  have hp : ∃ α : ℂ, T 0 = C α * X 0 ^ (k * h + 1) := by
    refine ⟨eval (fun _ => 1) (T 0), pext fun x => ?_⟩
    have h1 := NCL.Dat.hom_eval (hhom 0) (x 0) (fun _ => 1)
    have h2 : (x 0) • (fun _ : Fin 1 => (1 : ℂ)) = x := by funext i; fin_cases i; simp
    rw [h2] at h1
    rw [h1]; simp [mul_comm]
  obtain ⟨α, hα⟩ := hp
  have h0 : α ≠ 0 := by
    rintro rfl
    have := congrFun (hz (fun _ => 1) (fun s => by fin_cases s; simp [hα])) 0
    simp at this
  refine ⟨⟨α, h0, hα⟩, fun x hx u hu => ?_⟩
  have h1 : α * x 0 ^ (k * h + 1) = x 0 := by have := congrFun hx 0; simpa [hα] using this
  have h2 : α * ((k * h + 1 : ℕ) * x 0 ^ (k * h)) * u 0 = u 0 := by
    have := congrFun hu 0
    simpa [dT, mulVec, dotProduct, hα, pderiv_X_self, Derivation.leibniz_pow, mul_assoc] using this
  have h3 : u 0 = 0 := by
    by_cases hx0 : x 0 = 0
    · rw [hx0, zero_pow hN] at h2; simpa using h2.symm
    · have h4 : α * x 0 ^ (k * h) = 1 := mul_right_cancel₀ hx0 (by rw [one_mul, mul_assoc, ← pow_succ, h1])
      have h5 : ((k * h : ℕ) : ℂ) * u 0 = 0 := by
        push_cast at h2 ⊢; linear_combination h2 - ((k : ℂ) * h + 1) * u 0 * h4
      exact (mul_eq_zero.mp h5).resolve_left (by exact_mod_cast hN)
  funext i; fin_cases i; exact h3

/-- **Text after Corollary 9.7.** The dihedral group of order 10. -/
theorem dihedral_ten (T : Fin 2 → MvPolynomial (Fin 2) ℂ) (hh : ∀ s, (T s).IsHomogeneous 2)
    (hT : ∀ (w : Dih 5) x, (fun s => eval (mat w *ᵥ x) (T s)) = mat w *ᵥ fun s => eval x (T s)) : ∀ s, T s = 0 := by
  have hz := Complex.isPrimitiveRoot_exp 5 (by norm_num)
  set ζ := Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ)) with hζ
  have hζ0 : ζ ≠ 0 := hz.ne_zero (by norm_num)
  obtain ⟨r, hr⟩ := rot_ex (m := 5) (mul_inv_cancel₀ hζ0) hz.pow_eq_one
  have key : ∀ x : Fin 2 → ℂ, ∀ s, eval ![ζ * x 0, ζ⁻¹ * x 1] (T s) = ![ζ * eval x (T 0), ζ⁻¹ * eval x (T 1)] s := fun x s => by
    have h1 := congrFun (hT r x) s
    have e1 : mat r *ᵥ x = ![ζ * x 0, ζ⁻¹ * x 1] := by conv_lhs => rw [v2 x, hr, mv2]
                                                       simp
    have e2 : mat r *ᵥ (fun s => eval x (T s)) = ![ζ * eval x (T 0), ζ⁻¹ * eval x (T 1)] := by
      rw [v2 (fun s => eval x (T s)), hr, mv2]; simp
    rw [e1, e2] at h1; exact h1
  have zero : ∀ (s : Fin 2) (e : ℕ), (e = 1 ∨ e = 4) → (∀ x : Fin 2 → ℂ, eval ![ζ * x 0, ζ⁻¹ * x 1] (T s) = ζ ^ e * eval x (T s)) → T s = 0 := by
    intro s e he H
    have h1 := supp_mod hz (by norm_num) H
    by_contra hne
    obtain ⟨u, hu⟩ := MvPolynomial.support_nonempty.mpr hne
    have h2 := h1 u hu
    have h3 := hh s (MvPolynomial.mem_support_iff.mp hu)
    have h4 : u 0 + u 1 = 2 := by
      refine Eq.trans ?_ h3; simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]
    rw [Nat.ModEq] at h2
    rcases he with rfl | rfl <;> omega
  intro s
  fin_cases s
  · exact zero 0 1 (Or.inl rfl) fun x => by rw [key]; simp
  · refine zero 1 4 (Or.inr rfl) fun x => ?_
    rw [key]
    have : ζ⁻¹ = ζ ^ 4 := by
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← pow_succ']; exact hz.pow_eq_one
    simp [this]

end StrongParking.TextClaims
