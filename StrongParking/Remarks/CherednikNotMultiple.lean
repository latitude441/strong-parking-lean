/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.FieldBracketsAndSpectra
public import StrongParking.Remarks.FixedPointQuotient

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Place: the paper "The Strong Parking Conjecture for reflection groups".

=== PRINTED TEXT
Proposition 9.8:
(1) Let $W$ satisfy (D), let $a^k = 1$, and let $\pi(x) = -ae_n$. Then $x$ is a regular fixed point of $\Theta$, and the eigenvalues of $d\Theta(x)$ are $1 + kd_1, \ldots, 1 + kd_n$.
(2) Let $W$ be real. At every regular fixed point $x$ of $T_\vartheta$ we have $dT_\vartheta(x) = (kh+1)\operatorname{id}$.
(3) Let $W$ be real and $n \ge 2$. Then $T_\vartheta$ is not a multiple of $\Theta$.

=== HAND PROOF
Let T_theta = mu Theta. Then mu is not 0. Let pi(x) = -e_n, so x is a regular fixed point of Theta with the eigenvalues 1 + k d_i of dTheta(x). For lambda^{kh} = 1/mu the point lambda x is a regular fixed point of T_theta, and dT_theta(lambda x) = dTheta(x). By NewFields.dunkl_regular this is (kh+1) id. So all d_i are h. But d_1 < h for n >= 2.

=== STATEMENTS
* not_multiple : W real of rank n >= 2, k = m+1, vt as in NewFields.dunkl_regular, T a polynomial map with the values Theta_k. For each mu in C, Tv vt is not the map with the coordinates mu T_i.

Differences. None known.

No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed statement.
* not_multiple : SAME, for part (3). The map vartheta is given in both.
-/

set_option autoImplicit false

namespace StrongParking.NewCompare

open MvPolynomial Module Matrix
open ComplexParking
open Printed
open NCL NCL.CRG NCL.CRG.Rp ComplexParking.WellGen

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}

/-- for a real group of rank at least two the system of the Dunkl operators is not a multiple of the system `Θ_k`, `k = m + 1` -/
theorem not_multiple [Fintype W] {α : W → Fin n → ℂ} {vt : (Fin n → ℂ) →ₗ[ℂ] MvPolynomial (Fin n) ℂ} (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) (hW : RealW W) (hα : IsRoots α)
    (hn : 2 ≤ n) (m : ℕ) (H : IsVt α ((((m + 1 : ℕ) : ℂ) * h + 1) / h) ((m + 1) * h + 1) vt) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : ∀ x, Pm T x = Theta f θ last h M0 M1 (m + 1) x) (μ : ℂ) :
    Tv vt ≠ fun i => C μ * T i := by
  intro he
  have hh := S.h_pos
  have hhc : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hq0 : 0 < (m + 1) * h := Nat.mul_pos (Nat.succ_pos m) hh
  have hμ : μ ≠ 0 := fun h0 => by
    have h1 : Tv vt last = 0 := by rw [he]; simp [h0]
    have e2 : (Pi.single last 1 : Fin n → ℂ) = 0 := H.inj (by rw [map_zero]; exact h1)
    have := congrFun e2 last
    simp at this
  obtain ⟨x, hx⟩ := (inv_facts S).2.1 (((-1 : ℂ)) • en last)
  obtain ⟨hfix, hdet, -, hchar⟩ := NewFields.theta_special S hM (Nat.succ_pos m) hT (one_pow (m + 1)) hx
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq μ⁻¹ hq0
  have hr0 : r ≠ 0 := fun h => by rw [h, zero_pow hq0.ne'] at hr; exact inv_ne_zero hμ hr.symm
  have hev : ∀ i, eval x (Tv vt i) = μ * x i := fun i => by
    rw [he, map_mul, eval_C]; congr 1; exact congrFun hfix i
  have hom : ∀ i, (Tv vt i).IsHomogeneous ((m + 1) * h + 1) := fun i => H.hom _
  have hy : r • x ∈ FixT (Tv vt) := by
    refine funext fun i => ?_
    change eval (r • x) (Tv vt i) = _
    rw [NCL.Dat.hom_eval (hom i), hev, pow_succ, hr, Pi.smul_apply, smul_eq_mul]; field_simp
  have hreg : ∀ g : W, IsRefl g → mat g *ᵥ (r • x) ≠ r • x := fun g hg h1 => by
    have h2 : mat g *ᵥ x = x := by
      rw [mulVec_smul] at h1; exact smul_right_injective _ hr0 h1
    have h3 := NewQuotient.jac_act S g x
    rw [h2] at h3
    have h4 : mat g = 1 := by
      have h5 := congrArg (fun M => (Jac f x)⁻¹ * M) h3
      simpa [← Matrix.mul_assoc, nonsing_inv_mul _ hdet] using h5
    have h6 : (1 - mat g).rank = 1 := hg
    rw [h4, sub_self, Matrix.rank_zero] at h6; exact zero_ne_one h6
  have h1 := NewFields.dunkl_regular S hW hα m H hy hreg
  have h2 : dT (Tv vt) (r • x) = dT T x := by
    ext i j
    change eval (r • x) (pderiv j (Tv vt i)) = eval x (pderiv j (T i))
    have h3 : (pderiv j (Tv vt i)).IsHomogeneous ((m + 1) * h) := by simpa using (hom i).pderiv (i := j)
    rw [NCL.Dat.hom_eval h3, hr, he, pderiv_mul, pderiv_C, zero_mul, zero_add, map_mul, eval_C, inv_mul_cancel_left₀ hμ]
  have hdeg : ∀ i, d i = h := fun i => by
    have h3 : (dT T x).charpoly.eval (1 + ((m + 1 : ℕ) : ℂ) * d i) = 0 := by
      rw [hchar, Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [← h2, h1, ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.charpoly_diagonal, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h3
    obtain ⟨j, -, hj⟩ := h3
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Pi.smul_apply, smul_eq_mul, mul_one] at hj
    have h4 : ((m + 1 : ℕ) : ℂ) * ((d i : ℂ) - h) = 0 := by linear_combination hj
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left (by exact_mod_cast Nat.succ_ne_zero m))
  obtain ⟨i, hi⟩ : ∃ i : Fin n, i ≠ last := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    exact exists_ne last
  have := ((lemma_codeg S).1 i (lt_of_le_of_ne (S.le_last i) hi)).1
  rw [hdeg i] at this; exact lt_irrefl _ this

end StrongParking.NewCompare
