/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.S12_7b
public import Library.Koszul.Deformation

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Place: Section B.7 of "The Strong Parking Conjecture for reflection groups", the part "The check" and the column of the ranks (741, 1596, 990, 4278) in the table; the four systems are those of Remark 12.8.
The paper finds the ranks by a computation: "If the products of T_1, T_2, T_3 with the monomials of degree 2D-2 span all forms of degree 3D-2, then T has no nonzero zero. (..) The matrix of the products then has full rank, that is, its rank is the number of monomials of degree 3D-2." Here they are proved without a computation of the matrix.

=== HAND PROOF
rank_full. Let T_1, .., T_n be forms of degree D >= 1 in n variables with 0 as the only common zero, I their ideal and S = C[x_1, .., x_n]. They are a regular sequence. So the Hilbert series of S/I is (1 + q + .. + q^(D-1))^n, and S/I is 0 in each degree N > n (D - 1). So each form F of degree N is a sum of a_i T_i. In the part of degree N only the parts of degree N - D of the a_i count, and so F is a combination of the products of the T_i with the monomials of degree N - D. The rows of the matrix span the whole space, and the rank is the number of the monomials of degree N.

rank_iff. Take n = 3 and N = 3D - 2 > 3 (D - 1). There are C(N + 2, 2) = C(3D, 2) monomials of degree N. This is one direction. Conversely let the products span all forms of degree N, and let x be a common zero of the T_i. All products are 0 at x, so all forms of degree N are 0 at x. The forms x_i^N give x = 0.

four_ranks. For the four printed maps 0 is the only zero (remark_12_7_printed_maps in S12_7b.lean, by an argument that does not use the ranks). A factor 36 or 3 does not change this. The degrees are D = 13, 19, 15, 31, and C(39, 2) = 741, C(57, 2) = 1596, C(45, 2) = 990, C(93, 2) = 4278.

=== STATEMENTS
* prodMatrix T M N : the matrix over C with a row for each pair of a T_i and a monomial u of degree M, and a column for each monomial of degree N. The entry is the coefficient of u T_i at the monomial of the column.
* rank_iff : for forms T_1, T_2, T_3 of degree D >= 1 over C, 0 is the only common zero if and only if the matrix of the products with the monomials of degree 2D - 2 has rank C(3D, 2).
* four_ranks : the ranks for the printed maps of G_25, G_26, 36 times the map of G_24, and 3 times the map of G_27, are 741, 1596, 990, 4278.
* rank_full : the general form, for n forms in n variables and every degree N > n (D - 1).

Differences from the print. (1) The ranks are over the complex numbers. The paper says that the matrix has this rank already modulo the prime number 107; that sentence is NOT proved here. (2) In the paper the ranks show that 0 is the only zero. Here the ranks follow from this fact, and rank_iff has both directions. (3) For G_24 the number alpha is the zero of X^2 + X + 2 that the definition T24 of S12_7.lean takes.

No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`. Reader verdict: MATCH for rank_iff, four_ranks (`READERS.md`, Section 6).
-/

set_option autoImplicit false

namespace StrongParking.FourRanks

open MvPolynomial Module Matrix
open FCKOSZ (piece)
open StrongParking.Remark127

variable {n : ℕ}

/-- the monomials of degree `N` in `n` variables, given by their exponents -/
abbrev Mon (n N : ℕ) : Type := ↥((Finset.univ : Finset (Fin n)).finsuppAntidiag N)

/-- **the matrix of the products**: the row of `(i, u)` has the coefficients of `x^u T_i` at the monomials of degree `N`; here `u` runs over the monomials of degree `M` -/
noncomputable def prodMatrix (T : Fin n → MvPolynomial (Fin n) ℂ) (M N : ℕ) : Matrix (Fin n × Mon n M) (Mon n N) ℂ :=
  Matrix.of fun r c => (monomial r.2.1 (1 : ℂ) * T r.1).coeff c.1

theorem mem_mon {N : ℕ} {u : Fin n →₀ ℕ} : u ∈ (Finset.univ : Finset (Fin n)).finsuppAntidiag N ↔ u.degree = N := by
  rw [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]; simp

/-- the row of the coefficients at the monomials of degree `N` -/
noncomputable def cf (n N : ℕ) : MvPolynomial (Fin n) ℂ →ₗ[ℂ] (Mon n N → ℂ) := LinearMap.pi fun c => lcoeff ℂ c.1

theorem cf_apply (N : ℕ) (p : MvPolynomial (Fin n) ℂ) (c : Mon n N) : cf n N p c = p.coeff c.1 := rfl

/-- a multiple of `T_i` has its part of degree `N` in the span of the rows -/
theorem cf_mem {T : Fin n → MvPolynomial (Fin n) ℂ} {D M N : ℕ} (hN : M + D = N) (hT : ∀ i, (T i).IsHomogeneous D) (i : Fin n) (a : MvPolynomial (Fin n) ℂ) :
    cf n N (a * T i) ∈ Submodule.span ℂ (Set.range (prodMatrix T M N).row) := by
  induction a using MvPolynomial.induction_on' with
  | add p q hp hq => rw [add_mul, map_add]; exact Submodule.add_mem _ hp hq
  | monomial u c =>
    have h1 : (monomial u c : MvPolynomial (Fin n) ℂ) * T i = c • (monomial u (1 : ℂ) * T i) := by
      rw [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
    rw [h1, map_smul]
    refine Submodule.smul_mem _ _ ?_
    by_cases hu : u.degree = M
    · exact Submodule.subset_span ⟨(i, ⟨u, mem_mon.mpr hu⟩), rfl⟩
    · have h2 : cf n N (monomial u (1 : ℂ) * T i) = 0 := funext fun c => by
        rw [cf_apply]
        have h3 := (isHomogeneous_monomial (1 : ℂ) (rfl : u.degree = u.degree)).mul (hT i)
        refine h3.coeff_eq_zero ?_
        rw [mem_mon.mp c.2]; omega
      rw [h2]; exact Submodule.zero_mem _

/-- **Full rank from the zeros.** Let `T_1, .., T_n` be forms of degree `D ≥ 1` in `n` variables with `0` as the only common zero. Let `N > n (D - 1)` and `M + D = N`.
Then the matrix of the products of the `T_i` with the monomials of degree `M` has as its rank the number of all monomials of degree `N`: the products span all forms of degree `N`. -/
theorem rank_full {T : Fin n → MvPolynomial (Fin n) ℂ} {D M N : ℕ} (hD : 1 ≤ D) (hT : ∀ i, (T i).IsHomogeneous D) (h0 : ∀ x : Fin n → ℂ, (∀ i, eval x (T i) = 0) → x = 0)
    (hN : M + D = N) (hb : n * (D - 1) < N) : (prodMatrix T M N).rank = Fintype.card (Mon n N) := by
  classical
  rw [Matrix.rank_eq_finrank_span_row]
  have h1 : Submodule.span ℂ (Set.range (prodMatrix T M N).row) = ⊤ := by
    rw [eq_top_iff]
    rintro v -
    let F : MvPolynomial (Fin n) ℂ := ∑ c : Mon n N, monomial c.1 (v c)
    have hF : F.IsHomogeneous N := IsHomogeneous.sum _ _ _ fun c _ => isHomogeneous_monomial _ (mem_mon.mp c.2)
    have hv : cf n N F = v := funext fun c => by
      rw [cf_apply, coeff_sum, Finset.sum_eq_single c]
      · rw [coeff_monomial, if_pos rfl]
      · intro c' _ hc; rw [coeff_monomial, if_neg fun h => hc (Subtype.ext h)]
      · intro h; exact absurd (Finset.mem_univ c) h
    have h2 : F ∈ Ideal.span (Set.range T) := by
      have h3 := FCKOSZ.piece_high hD hT (N3LAST.hsop_reg hD T hT h0) N hb
      have h4 : Ideal.Quotient.mk (Ideal.span (Set.range T)) F ∈ piece (Ideal.span (Set.range T)) N := FCKOSZ.mem_piece.2 ⟨F, hF, rfl⟩
      rw [h3, Submodule.mem_bot] at h4
      exact Ideal.Quotient.eq_zero_iff_mem.mp h4
    obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp h2
    rw [← hv, ← ha, map_sum]
    exact Submodule.sum_mem _ fun i _ => cf_mem hN hT i (a i)
  rw [h1, finrank_top, finrank_fintype_fun_eq_card]

/-- the number of the monomials of degree `N` in three variables -/
theorem card_mon (N : ℕ) : Fintype.card (Mon 3 N) = (N + 2).choose 2 := by
  classical
  have e : Mon 3 N ≃ Sym (Fin 3) N := (Equiv.subtypeEquivRight fun u => by
    rw [mem_mon, Finsupp.degree_eq_sum, Finsupp.sum_fintype _ _ fun _ => rfl]; rfl).trans (Sym.equivNatSum (Fin 3) N).symm
  rw [Fintype.card_congr e, Sym.card_sym_eq_choose, Fintype.card_fin, show 3 + N - 1 = N + 2 by omega, ← Nat.choose_symm (show 2 ≤ N + 2 by omega)]
  congr 1

/-- **The criterion of Section B.7.** Let `T_1, T_2, T_3` be forms of degree `D ≥ 1` in three variables. Then `0` is their only common zero if and only if their products with the monomials of degree `2D - 2` span all forms of degree `3D - 2`,
that is, the matrix of these products has the rank `C(3D, 2)`, the number of the monomials of degree `3D - 2`. -/
theorem rank_iff {T : Fin 3 → MvPolynomial (Fin 3) ℂ} {D : ℕ} (hD : 1 ≤ D) (hT : ∀ i, (T i).IsHomogeneous D) :
    (∀ x : Fin 3 → ℂ, (∀ i, eval x (T i) = 0) → x = 0) ↔ (prodMatrix T (2 * D - 2) (3 * D - 2)).rank = (3 * D).choose 2 := by
  have hc : Fintype.card (Mon 3 (3 * D - 2)) = (3 * D).choose 2 := by rw [card_mon]; congr 1; omega
  constructor
  · intro h0
    rw [← hc]
    exact rank_full hD hT h0 (by omega) (by omega)
  · intro hr x hx
    rw [← hc, Matrix.rank_eq_finrank_span_row, ← finrank_fintype_fun_eq_card (R := ℂ) (η := Mon 3 (3 * D - 2))] at hr
    have h1 := Submodule.eq_top_of_finrank_eq hr
    -- the value at `x` of the form with the coefficients `v`
    let ev : (Mon 3 (3 * D - 2) → ℂ) →ₗ[ℂ] ℂ := ∑ c : Mon 3 (3 * D - 2), (eval x (monomial c.1 (1 : ℂ))) • LinearMap.proj c
    have h2 : ∀ p : MvPolynomial (Fin 3) ℂ, p.IsHomogeneous (3 * D - 2) → ev (cf 3 (3 * D - 2) p) = eval x p := fun p hp => by
      have h3 : p = ∑ c : Mon 3 (3 * D - 2), monomial c.1 (p.coeff c.1) := by
        ext m
        rw [coeff_sum]
        by_cases hm : m.degree = 3 * D - 2
        · rw [Finset.sum_eq_single ⟨m, mem_mon.mpr hm⟩]
          · rw [coeff_monomial, if_pos rfl]
          · intro c' _ hc; rw [coeff_monomial, if_neg fun h => hc (Subtype.ext h)]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [hp.coeff_eq_zero hm]
          refine (Finset.sum_eq_zero fun c _ => ?_).symm
          rw [coeff_monomial, if_neg fun h => hm (by rw [← h]; exact mem_mon.mp c.2)]
      conv_rhs => rw [h3, map_sum]
      simp only [ev, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, cf_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [eval_monomial, eval_monomial, one_mul, mul_comm]
    have h3 : ev = 0 := by
      refine LinearMap.ext_on h1 ?_
      rintro _ ⟨⟨i, u⟩, rfl⟩
      have h4 : (prodMatrix T (2 * D - 2) (3 * D - 2)).row (i, u) = cf 3 (3 * D - 2) (monomial u.1 (1 : ℂ) * T i) := rfl
      have h5 := (isHomogeneous_monomial (1 : ℂ) (mem_mon.mp u.2)).mul (hT i)
      rw [show 2 * D - 2 + D = 3 * D - 2 by omega] at h5
      rw [h4, h2 _ h5, map_mul, hx i, mul_zero]; rfl
    funext i
    have h4 := (isHomogeneous_X ℂ i).pow (3 * D - 2)
    rw [one_mul] at h4
    have h5 := h2 _ h4
    rw [h3, LinearMap.zero_apply, map_pow, eval_X] at h5
    exact pow_eq_zero_iff (by omega) |>.1 h5.symm

/-- a multiple of a system has the same zeros and the same degree -/
theorem mul_sys {T : Fin 3 → MvPolynomial (Fin 3) ℂ} {D : ℕ} (hT : ∀ i, (T i).IsHomogeneous D) (h0 : ∀ x : Fin 3 → ℂ, (∀ i, eval x (T i) = 0) → x = 0) {a : ℂ} (ha : a ≠ 0) :
    (∀ i, (C a * T i).IsHomogeneous D) ∧ ∀ x : Fin 3 → ℂ, (∀ i, eval x (C a * T i) = 0) → x = 0 :=
  ⟨fun i => by have := (isHomogeneous_C (Fin 3) a).mul (hT i); rwa [zero_add] at this,
    fun x hx => h0 x fun i => by have := hx i; rw [map_mul, eval_C] at this; exact (mul_eq_zero.1 this).resolve_left ha⟩

/-- **The ranks in the table of Section B.7**: `741` for `G_25`, `1596` for `G_26`, `990` for `G_24` and `4278` for `G_27`. The rank is that of the matrix of the products of `T_1, T_2, T_3` with the monomials of degree `2D - 2`, in the monomials of degree `3D - 2`,
over the complex numbers; for `G_24` the map is multiplied by `36` and for `G_27` by `3`, as in the paper. -/
theorem four_ranks :
    (prodMatrix T25 (2 * 13 - 2) 37).rank = 741 ∧ (prodMatrix T26 (2 * 19 - 2) 55).rank = 1596 ∧
    (prodMatrix (fun i => C 36 * T24 i) (2 * 15 - 2) 43).rank = 990 ∧ (prodMatrix (fun i => C 3 * T27 i) (2 * 31 - 2) 91).rank = 4278 := by
  obtain ⟨⟨h25, -, z25⟩, ⟨h26, -, z26⟩, ⟨h24, -, z24⟩, ⟨h27, -, z27⟩⟩ := remark_12_7_printed_maps
  obtain ⟨h24', z24'⟩ := mul_sys h24 z24 (a := 36) (by norm_num)
  obtain ⟨h27', z27'⟩ := mul_sys h27 z27 (a := 3) (by norm_num)
  exact ⟨(rank_iff (D := 13) (by norm_num) h25).1 z25, (rank_iff (D := 19) (by norm_num) h26).1 z26, (rank_iff (D := 15) (by norm_num) h24').1 z24', (rank_iff (D := 31) (by norm_num) h27').1 z27'⟩

end StrongParking.FourRanks
