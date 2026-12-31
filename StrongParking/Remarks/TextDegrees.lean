/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.TextCaseA

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Paper: "The Strong Parking Conjecture for reflection groups".

=== PRINTED TEXT
* Section 13.3, first paragraph and the table (table_A, table_B, table_C) :
The next table contains the degrees $d_i$ and the codegrees $\cd_i$ of these groups; \cite[Table 2]{OrlikSolomon1980} lists the numbers $d_i - 1$ and $\cd_i + 1$.
\begin{center}
\begin{tabular}{lll}
\toprule
$W$ & degrees & codegrees \\
\midrule
$S_h$ & $2, 3, \ldots, h$ & $h-2, \ldots, 1, 0$ \\
$G(d,1,n)$ & $d, 2d, \ldots, nd$ & $(n-1)d, \ldots, d, 0$ \\
$G(d,d,n)$ & $d, 2d, \ldots, (n-1)d,\ n$ & $(n-2)d, \ldots, d, 0,\ (n-1)d-n$ \\
\bottomrule
\end{tabular}
\end{center}
In each row the entries in the same place add up to $h$. So this holds also when the degrees are put in increasing order, and these groups satisfy (D).

=== HAND PROOF
The basic invariants of Proposition 13.3 are the coefficients of chi. If each coordinate of chi is multiplied by t^D when x is multiplied by t, the coefficient of z^j in a monic polynomial of degree N is homogeneous of degree D(N - j) (hom_coeff). In (C) the product x_1 .. x_n has the degree n. A basic invariant is not 0, so its degree is this number (deg_eq). The codegrees are h minus the degrees, because the basic fields of the setting have this property. The multiset of the degrees and the multiset of the codegrees do not depend on the choice of the basis (degrees_perm, codegrees_perm).

=== STATEMENTS
* table_A, table_B, table_C: for S_h (h = n + 1 >= 2, on the hyperplane of the sum 0), G(e,1,n) (n = m + 1, e >= 2) and G(e,e,n) (n = m + 2, e >= 2, not (2,2)): every list of degrees of W is, up to order, the printed list, every list of codegrees is, up to order, the printed list, the entries in the same place add up to h, and W satisfies (D) (IsDuality). The order inside (D) does not matter in Lean: IsDuality asks for one pairing. The sentence on the increasing order is the field `mono` of the setting that the proofs use; it is not a separate clause. The citation of Orlik and Solomon is not used.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed sentence.
* table_A : SAME.
* table_B : SAME.
* table_C : SAME.
-/

set_option autoImplicit false
set_option linter.all false

namespace StrongParking.TextClaims

open MvPolynomial Module Matrix
open ComplexParking ComplexParking.Printed ComplexParking.PLP8
open NCL NCL.CRG NCL.CRG.Rp ComplexParking.WellGen

variable {n : ℕ}

theorem hom_coeff {N D m : ℕ} {a : (Fin n → ℂ) → Fin N → ℂ} (ha : ∀ (t : ℂ) x i, a (t • x) i = t ^ D * a x i) (hm : m ≤ N) {p : MvPolynomial (Fin n) ℂ}
    (hp : ∀ x, eval x p = (∏ i, (Polynomial.X - Polynomial.C (a x i))).coeff m) : p.IsHomogeneous (D * (N - m)) := by
  refine hom_of_smul fun t x => ?_
  rw [hp, hp]
  change (chi _).coeff m = _ * (chi _).coeff m
  rw [chi_esymm _ hm, chi_esymm _ hm, show a (t • x) = fun i => t ^ D * a x i from funext (ha t x)]
  have h1 := esymm_scale' (a x) (t ^ D) (N - m)
  rw [h1, ← pow_mul]; ring

theorem deg_eq {W : Subgroup (GL (Fin n) ℂ)} {f d θ ds last h} (S : Setting W f d θ ds last h) {D : Fin n → ℕ} (hD : ∀ j, (f j).IsHomogeneous (D j)) (j : Fin n) :
    d j = D j ∧ ds j = h - D j := by
  have := S.crg.finite
  have := Fintype.ofFinite W
  obtain ⟨E, μ, -, h1, -⟩ := S.dat
  have h0 : f j ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ := E.P_surj fun _ => 1
    have h2 : eval x (E.p j) = 1 := congrFun hx j
    rw [h1, h0, map_zero] at h2; exact zero_ne_one h2
  have h2 := (S.inv.hom j).inj_right (hD j) h0
  have h3 := S.dual j
  exact ⟨h2, by omega⟩

/-- the rows of the table from one setting -/
theorem rows {W : Subgroup (GL (Fin n) ℂ)} {f d θ ds last h} (S : Setting W f d θ ds last h) {D : Fin n → ℕ} (hD : ∀ j, (f j).IsHomogeneous (D j)) (π : Equiv.Perm (Fin n)) :
    (∀ d', IsDegrees W d' → ∃ ρ : Equiv.Perm (Fin n), ∀ i, d' (ρ i) = D (π i)) ∧ (∀ ds', IsCodegrees W ds' → ∃ ρ : Equiv.Perm (Fin n), ∀ i, ds' (ρ i) = h - D (π i)) ∧
    IsDuality W h ∧ ∀ i, D (π i) ≤ h := by
  refine ⟨fun d' h' => ?_, fun ds' h' => ?_, S.isDual, fun i => ?_⟩
  · obtain ⟨ρ, hρ⟩ := degrees_perm S.crg ⟨f, S.inv⟩ h'
    refine ⟨π.trans ρ.symm, fun i => ?_⟩
    rw [hρ, Equiv.trans_apply, Equiv.apply_symm_apply, (deg_eq S hD _).1]
  · obtain ⟨ρ, hρ⟩ := codegrees_perm S.crg ⟨f, d, θ, S.inv, S.fields⟩ h'
    refine ⟨π.trans ρ.symm, fun i => ?_⟩
    rw [hρ, Equiv.trans_apply, Equiv.apply_symm_apply, (deg_eq S hD _).2]
  · have := S.dual (π i); rw [(deg_eq S hD _).1] at this; omega

/-- **Section 13.3**, the table, the row of `S_h`, `h = n + 1`: the degrees are `2, 3, .., h` and the codegrees `h - 2, .., 1, 0`. -/
theorem table_A (hn : 0 < n) {φ : (Fin n → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)} (hφ : Function.Injective φ) (hφ' : ∀ y, (∃ x, φ x = y) ↔ ∑ i, y i = 0) :
    (∀ d, IsDegrees (Wg φ 1 False) d → ∃ ρ : Equiv.Perm (Fin n), ∀ i, d (ρ i) = i + 2) ∧
    (∀ ds, IsCodegrees (Wg φ 1 False) ds → ∃ ρ : Equiv.Perm (Fin n), ∀ i, ds (ρ i) = (n + 1) - 2 - i) ∧
    (∀ i : Fin n, ((i : ℕ) + 2) + ((n + 1) - 2 - i) = n + 1) ∧ IsDuality (Wg φ 1 False) (n + 1) := by
  obtain ⟨f, d, θ, ds, last, S, hl, hf⟩ := exists_A hn hφ hφ'
  have hD : ∀ j : Fin n, (f j).IsHomogeneous (1 * (n + 1 - (Fin.revPerm j : Fin n))) := fun j =>
    hom_coeff (a := fun x => φ x) (fun t x i => by rw [map_smul]; simp) (by have := (Fin.revPerm j).2; omega) fun x => hf x j
  have hv : ∀ i : Fin n, 1 * (n + 1 - ((Fin.revPerm i : Fin n) : ℕ)) = i + 2 := fun i => by rw [Fin.revPerm_apply, Fin.val_rev]; have := i.2; omega
  obtain ⟨h1, h2, h3, h4⟩ := rows S hD 1
  refine ⟨fun d' h' => ?_, fun d' h' => ?_, fun i => by have := i.2; omega, h3⟩
  · obtain ⟨ρ, hρ⟩ := h1 d' h'; exact ⟨ρ, fun i => (hρ i).trans (hv i)⟩
  · obtain ⟨ρ, hρ⟩ := h2 d' h'
    exact ⟨ρ, fun i => (hρ i).trans (by change n + 1 - 1 * (n + 1 - ((Fin.revPerm i : Fin n) : ℕ)) = _; rw [hv i]; omega)⟩

/-- **Section 13.3**, the table, the row of `G(e, 1, n)`, `n = m + 1`: the degrees are `e, 2e, .., ne` and the codegrees `(n-1)e, .., e, 0`. -/
theorem table_B {e m : ℕ} (he : 2 ≤ e) :
    (∀ d, IsDegrees (Wg (n := m + 1) LinearMap.id e False) d → ∃ ρ : Equiv.Perm (Fin (m + 1)), ∀ i, d (ρ i) = (i + 1) * e) ∧
    (∀ ds, IsCodegrees (Wg (n := m + 1) LinearMap.id e False) ds → ∃ ρ : Equiv.Perm (Fin (m + 1)), ∀ i, ds (ρ i) = (m - i) * e) ∧
    (∀ i : Fin (m + 1), ((i : ℕ) + 1) * e + (m - i) * e = (m + 1) * e) ∧ IsDuality (Wg (n := m + 1) LinearMap.id e False) ((m + 1) * e) := by
  obtain ⟨f, d, θ, ds, last, S, hl, hf⟩ := exists_B (m := m) he
  have hD : ∀ j : Fin (m + 1), (f j).IsHomogeneous (e * (m + 1 - (Fin.revPerm j : Fin (m + 1)))) := fun j =>
    hom_coeff (a := fun x i => x i ^ e) (fun t x i => by simp [mul_pow]) (Fin.revPerm j).2.le fun x => hf x j
  have hv : ∀ i : Fin (m + 1), e * (m + 1 - ((Fin.revPerm i : Fin (m + 1)) : ℕ)) = (i + 1) * e := fun i => by
    rw [Fin.revPerm_apply, Fin.val_rev, mul_comm]; have := i.2; congr 1; omega
  have hs : ∀ i : Fin (m + 1), ((i : ℕ) + 1) * e + (m - i) * e = (m + 1) * e := fun i => by rw [← add_mul]; congr 1; have := i.2; omega
  obtain ⟨h1, h2, h3, h4⟩ := rows S hD 1
  refine ⟨fun d' h' => ?_, fun d' h' => ?_, hs, by rw [mul_comm (m + 1) e]; exact h3⟩
  · obtain ⟨ρ, hρ⟩ := h1 d' h'; exact ⟨ρ, fun i => (hρ i).trans (hv i)⟩
  · obtain ⟨ρ, hρ⟩ := h2 d' h'
    refine ⟨ρ, fun i => (hρ i).trans ?_⟩
    change e * (m + 1) - e * (m + 1 - ((Fin.revPerm i : Fin (m + 1)) : ℕ)) = _
    rw [hv i, mul_comm e (m + 1), ← hs i, Nat.add_sub_cancel_left]

/-- **Section 13.3**, the table, the row of `G(e, e, n)`, `n = m + 2`: the degrees are `e, 2e, .., (n-1)e, n` and the codegrees `(n-2)e, .., e, 0, (n-1)e - n`. -/
theorem table_C {e m : ℕ} (he : 2 ≤ e) (hem : ¬(e = 2 ∧ m = 0)) :
    (∀ d, IsDegrees (Wg (n := m + 2) LinearMap.id e True) d → ∃ ρ : Equiv.Perm (Fin (m + 2)), ∀ i, d (ρ i) = if (i : ℕ) = m + 1 then m + 2 else (i + 1) * e) ∧
    (∀ ds, IsCodegrees (Wg (n := m + 2) LinearMap.id e True) ds → ∃ ρ : Equiv.Perm (Fin (m + 2)), ∀ i, ds (ρ i) = if (i : ℕ) = m + 1 then (m + 1) * e - (m + 2) else (m - i) * e) ∧
    (∀ i : Fin (m + 2), (if (i : ℕ) = m + 1 then m + 2 else (i + 1) * e) + (if (i : ℕ) = m + 1 then (m + 1) * e - (m + 2) else (m - i) * e) = (m + 1) * e) ∧
    IsDuality (Wg (n := m + 2) LinearMap.id e True) ((m + 1) * e) := by
  obtain ⟨f, d, θ, ds, last, σ, S, hl, hf⟩ := exists_C (m := m) he hem
  have hD : ∀ j : Fin (m + 2), (f j).IsHomogeneous (if (σ j : ℕ) = 0 then m + 2 else e * (m + 2 - (σ j : ℕ))) := fun j => by
    split_ifs with h
    · refine hom_of_smul fun t x => ?_
      rw [hf, hf, if_pos h, if_pos h]
      simp [Finset.prod_mul_distrib]
    · refine hom_coeff (a := fun x i => x i ^ e) (fun t x i => by simp [mul_pow]) (σ j).2.le fun x => ?_
      rw [hf, if_neg h]
  have hv : ∀ i : Fin (m + 2), (if (σ ((Fin.revPerm.trans σ.symm) i) : ℕ) = 0 then m + 2 else e * (m + 2 - (σ ((Fin.revPerm.trans σ.symm) i) : ℕ))) = if (i : ℕ) = m + 1 then m + 2 else (i + 1) * e := fun i => by
    rw [Equiv.trans_apply, Equiv.apply_symm_apply, Fin.revPerm_apply, Fin.val_rev]
    have := i.2
    by_cases h : (i : ℕ) = m + 1
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega), mul_comm]; congr 1; omega
  have h5 : m + 2 ≤ (m + 1) * e := by nlinarith
  have hs : ∀ i : Fin (m + 2), (if (i : ℕ) = m + 1 then m + 2 else (i + 1) * e) + (if (i : ℕ) = m + 1 then (m + 1) * e - (m + 2) else (m - i) * e) = (m + 1) * e := fun i => by
    have := i.2
    split_ifs with h
    · omega
    · rw [← add_mul]; congr 1; omega
  obtain ⟨h1, h2, h3, h4⟩ := rows S hD (Fin.revPerm.trans σ.symm)
  refine ⟨fun d' h' => ?_, fun d' h' => ?_, hs, by rw [mul_comm (m + 1) e]; exact h3⟩
  · obtain ⟨ρ, hρ⟩ := h1 d' h'; exact ⟨ρ, fun i => (hρ i).trans (hv i)⟩
  · obtain ⟨ρ, hρ⟩ := h2 d' h'
    refine ⟨ρ, fun i => (hρ i).trans ?_⟩
    rw [hv i, mul_comm e (m + 1)]; exact Nat.sub_eq_of_eq_add' (hs i).symm

end StrongParking.TextClaims
