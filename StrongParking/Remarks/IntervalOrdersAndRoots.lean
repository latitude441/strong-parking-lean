/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.TextSection45

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Place: the paper "The Strong Parking Conjecture for reflection groups".

=== PRINTED TEXT
Corollary 4.9:
For every $s \in \mathbb C^n$ the matrix $U(s)$ is diagonalizable, and for every root $t$ of $s$ the dimension of $\ker(U(s)+tI)$ is the multiplicity $m_t$.

Corollary 5.8:
(1) Let $k = 1$, let $x \in V$ and let $X = V^{W_x}$. Then $\Theta(x) = x$ if and only if $\pi(x)$ has the root $0$ with the multiplicity $\operatorname{codim} X$ and the root $1$ with the multiplicity $\dim X$.
(2) For $k, l \ge 1$ let $\Theta_k$ and $\Theta_l$ be the systems (5.9) for the parameters $k$ and $l$, with the same basic invariants. Then $V^{\Theta_k} \cap V^{\Theta_l} = V^{\Theta_g}$ for $g = \gcd(k,l)$.

Corollary 11.3:
For $p \in W$ we have $p \le_{\ell} c$ if and only if $p \le_{\mathrm{cd}} c$. For two elements $p$ and $q$ with $p \le_{\ell} c$ and $q \le_{\ell} c$ we have $p \le_{\ell} q$ if and only if $p \le_{\mathrm{cd}} q$.

=== HAND PROOF
(a) For a product u_0 ... u_m = c we have n <= sum rk(1-u_i) <= sum l(u_i). If the ranks add up to n, then l(u_i) = rk(1-u_i) for each i (Proposition 7.5, every label occurs). So the ranks add up to n if and only if the lengths do. Apply this to (p, p^{-1}c) and to (p, p^{-1}q, q^{-1}c).
(b) For each root t we have rk(1-w_t) <= r_t <= dim ker(U(s)+t) <= m_t, and both ends add up to n. So dim ker(U(s)+t) = m_t, and the eigenspaces span C^n.
(c) The point x is fixed if and only if all roots of pi(x) are 0 or 1. The multiplicity of the root 0 of pi(x) is n - dim V^{W_x}.
(d) t^{k+1} = t and t^{l+1} = t hold if and only if t = 0 or t^g = 1.

=== STATEMENTS
* intervals : W is a finite irreducible non-trivial complex reflection group with the duality (IsCRG W, IsDuality W h), rho is a primitive root of unity of order h, and c has an eigenvector for rho on no mirror (IsRegEl c rho). For each p in W: absLe p c if and only if rk(1-p) + rk(1-p^{-1}c) = rk(1-c). For p, q in W with absLe p c and absLe q c: absLe p q if and only if rk(1-p) + rk(1-p^{-1}q) = rk(1-q). absLe p q is the relation of the absolute order, with the length for the generating set of the reflections.
* diagonalizable : in a Setting with a pencil M_0 + s_n M_1, for each s in C^n there are an invertible matrix Q and numbers t_i with U(s) Q = Q diag(-t_i), and for each t in C the dimension of ker(U(s) + t) is the number of times that t occurs in the multiset of the roots of s.
* common_zeros : for k, l >= 1 the intersection of {x : Theta_k(x) = x} and {x : Theta_l(x) = x} is {x : Theta_gcd(k,l)(x) = x}.
* one_roots : Theta_1(x) = x if and only if the multiset of the roots of pi(x) is 0 repeated n - dim V^{W_x} times and 1 repeated dim V^{W_x} times.

Differences. (1) In (a) the eigenvalue of c is any primitive root of unity of order h, as in the section on the noncrossing partitions. (2) In diagonalizable a number t that is not a root is allowed; both sides are then 0.

No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed statement.
* intervals : SAME, both sentences.
* diagonalizable : SAME.
* one_roots : SAME.
* common_zeros : SAME.
-/

set_option autoImplicit false

namespace StrongParking.NewInterval

open MvPolynomial Module Matrix
open ComplexParking
open Printed
open NCL NCL.CRG NCL.CRG.Rp ComplexParking.WellGen

section intervals

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {h : ℕ} {ρ : ℂ} {c : W}

theorem two (hW : IsCRG W) (hD : IsDuality W h) (hρ : IsPrimitiveRoot ρ h) (hc : IsRegEl c ρ) (p : W) :
    absLe p c ↔ (1 - mat p).rank + (1 - mat (p⁻¹ * c)).rank = n := by
  have hI := hW.toIsFinIrr
  have H := coxC_of_duality hI hD hρ ((regFor hW c ρ).mpr hc)
  have hh := duality_pos hI hD
  have h1 := H.add_iff hI hh (v := ![p, p⁻¹ * c]) (by simp)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  rw [absLe, H.rlen_c hI hh]; exact h1

theorem rank_c (hW : IsCRG W) (hD : IsDuality W h) (hρ : IsPrimitiveRoot ρ h) (hc : IsRegEl c ρ) : (1 - mat c).rank = n := by
  have hI := hW.toIsFinIrr
  have H := coxC_of_duality hI hD hρ ((regFor hW c ρ).mpr hc)
  have hh := duality_pos hI hD
  have h1 := H.add_iff hI hh (v := fun _ : Fin 1 => c) (by simp)
  simp only [Finset.univ_unique, Finset.sum_singleton] at h1
  exact h1.mp (H.rlen_c hI hh)

/-- the two intervals below a regular element and their orders agree -/
theorem intervals (hW : IsCRG W) (hD : IsDuality W h) (hρ : IsPrimitiveRoot ρ h) (hc : IsRegEl c ρ) :
    (∀ p : W, absLe p c ↔ (1 - mat p).rank + (1 - mat (p⁻¹ * c)).rank = (1 - mat c).rank) ∧
    ∀ p q : W, absLe p c → absLe q c → (absLe p q ↔ (1 - mat p).rank + (1 - mat (p⁻¹ * q)).rank = (1 - mat q).rank) := by
  refine ⟨fun p => by rw [rank_c hW hD hρ hc]; exact two hW hD hρ hc p, fun p q hp hq => ?_⟩
  have hI := hW.toIsFinIrr
  have H := coxC_of_duality hI hD hρ ((regFor hW c ρ).mpr hc)
  have hh := duality_pos hI hD
  have h3 := H.add_iff hI hh (v := ![p, p⁻¹ * q, q⁻¹ * c]) (by simp [mul_assoc])
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val] at h3
  have hq1 : rlen q + rlen (q⁻¹ * c) = n := by have := hq; rw [absLe, H.rlen_c hI hh] at this; exact this
  have hq2 := (two hW hD hρ hc q).mp hq
  constructor
  · intro h1
    have h1 : rlen p + rlen (p⁻¹ * q) = rlen q := h1
    rw [h1] at h3
    have := h3.mp hq1; omega
  · intro h1
    have h4 := h3.mpr (by omega)
    change rlen p + rlen (p⁻¹ * q) = rlen q
    have h5 : rlen (q⁻¹ * c) ≠ ⊤ := fun h => by rw [h, add_top] at hq1; exact ENat.top_ne_coe n hq1
    exact (ENat.add_left_injective_of_ne_top h5) (h4.trans hq1.symm)

end intervals

section points

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}

/-- `U(s)` is diagonalizable at every point `s`, and the dimension of the eigenspace for `-t` is the multiplicity of the root `t` -/
theorem diagonalizable (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) (s : Fin n → ℂ) :
    (∃ (Q : Matrix (Fin n) (Fin n) ℂ) (t : Fin n → ℂ), IsUnit Q.det ∧ Um last M0 M1 s * Q = Q * diagonal fun i => -(t i)) ∧
    ∀ t : ℂ, finrank ℂ (LinearMap.ker (Um last M0 M1 s + t • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin) = (Rm last M0 M1 s).count t := by
  refine ⟨?_, fun t => ?_⟩
  · obtain ⟨t, Q, h1, h2⟩ := hasT_ex S hM s
    exact ⟨Q, t, h1, h2⟩
  · obtain ⟨-, -, -, hJ, hU, -⟩ := lemma_linear S hM
    obtain ⟨x, hx⟩ := (inv_facts S).2.1 (s + t • en last)
    have h1 := lemma_monodromy_one S hM s t x hx
    have h2 := lemma_kernel S hM x
    rw [hx, hU] at h2
    rw [← h1, ← h2]
    have h3 := (lemma_linear S hM).2.2.2.2.2.2.2.2.2.1 x
    have h4 := LinearMap.finrank_range_add_finrank_ker (Em f θ M1 x).mulVecLin
    rw [Matrix.range_mulVecLin, finrank_fin_fun] at h4
    have h5 : finrank ℂ (Submodule.span ℂ (Set.range (Em f θ M1 x).col)) = finrank ℂ (VW W x) := by rw [← h3]; rfl
    omega

/-- the zeros of `Θ_k - id` and of `Θ_l - id` that are common are the zeros of `Θ_g - id` for `g = gcd(k, l)` -/
theorem common_zeros (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    {x | Theta f θ last h M0 M1 k x = x} ∩ {x | Theta f θ last h M0 M1 l x = x} = {x | Theta f θ last h M0 M1 (Nat.gcd k l) x = x} := by
  have key : ∀ m : ℕ, 1 ≤ m → ∀ x, Theta f θ last h M0 M1 m x = x ↔ ∀ t, IsRt W f last (Pm f x) t → t = 0 ∨ t ^ m = 1 := fun m hm x => by
    obtain ⟨T, h1, -, h2, -⟩ := proposition_map S hM hm
    rw [← h2 x, ← h1 x]; rfl
  ext x
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
  rw [key k hk, key l hl, key _ (Nat.gcd_pos_of_pos_left l hk)]
  constructor
  · rintro ⟨h1, h2⟩ t ht
    rcases h1 t ht with h3 | h3
    · exact Or.inl h3
    rcases h2 t ht with h4 | h4
    · exact Or.inl h4
    exact Or.inr (pow_gcd_eq_one.mpr ⟨h3, h4⟩)
  · intro h1
    refine ⟨fun t ht => (h1 t ht).imp id fun h3 => ?_, fun t ht => (h1 t ht).imp id fun h3 => ?_⟩
    · exact (pow_gcd_eq_one.mp h3).1
    · exact (pow_gcd_eq_one.mp h3).2

/-- for `k = 1`: `x` is a zero of `Θ - id` if and only if the roots of `π(x)` are `0`, with the multiplicity `codim X` for the flat `X = V^{W_x}` of `x`, and `1`, with the multiplicity `dim X` -/
theorem one_roots (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) (x : Fin n → ℂ) :
    Theta f θ last h M0 M1 1 x = x ↔ Rm last M0 M1 (Pm f x) = Multiset.replicate (n - finrank ℂ (VW W x)) 0 + Multiset.replicate (finrank ℂ (VW W x)) 1 := by
  obtain ⟨T, h1, -, h2, -⟩ := proposition_map S hM (le_refl 1)
  have h0 : Theta f θ last h M0 M1 1 x = x ↔ ∀ t ∈ Rm last M0 M1 (Pm f x), t = 0 ∨ t = 1 := by
    have h3 := h2 x
    simp only [pow_one, isRt_iff_mem S hM] at h3
    rw [← h3, ← h1 x]; rfl
  have hle : finrank ℂ (VW W x) ≤ n := (Submodule.finrank_le _).trans (finrank_fin_fun ℂ).le
  have hz : (Rm last M0 M1 (Pm f x)).count 0 = n - finrank ℂ (VW W x) := (lemma_monodromy_one S hM (Pm f x) 0 x (by simp)).symm
  have hcard : (Rm last M0 M1 (Pm f x)).card = n := (TextSection45.roots_move S hM).1 _
  rw [h0]
  constructor
  · intro h3
    have h4 : Rm last M0 M1 (Pm f x) = Multiset.replicate ((Rm last M0 M1 (Pm f x)).count 0) 0 + Multiset.replicate ((Rm last M0 M1 (Pm f x)).count 1) 1 := by
      ext a
      rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
      by_cases a0 : a = 0
      · subst a0; simp
      by_cases a1 : a = 1
      · subst a1; simp
      have h5 : (Rm last M0 M1 (Pm f x)).count a = 0 := Multiset.count_eq_zero.mpr fun h => (h3 a h).elim a0 a1
      rw [h5, if_neg (Ne.symm a0), if_neg (Ne.symm a1)]
    have h5 : (Rm last M0 M1 (Pm f x)).count 1 = finrank ℂ (VW W x) := by
      have := congrArg Multiset.card h4
      rw [Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate, hcard, hz] at this
      omega
    rw [hz, h5] at h4; exact h4
  · intro h3 t ht
    rw [h3, Multiset.mem_add] at ht
    exact ht.imp Multiset.eq_of_mem_replicate Multiset.eq_of_mem_replicate

end points

end StrongParking.NewInterval
