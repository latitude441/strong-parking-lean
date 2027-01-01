/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-! # A pencil of two polynomials has a member with a multiple zero -/

@[expose] public section

namespace StrongParking.RankThree

open Polynomial

theorem sum_roots (p : ℂ[X]) (S : Finset ℂ) (hS : p.roots.toFinset ⊆ S) (f : ℂ → ℂ) :
    (p.roots.map f).sum = ∑ c ∈ S, (p.roots.count c : ℂ) * f c := by
  classical
  rw [Finset.sum_multiset_map_count]
  rw [Finset.sum_subset hS fun c _ hc => by
    rw [Multiset.count_eq_zero.mpr fun h => hc (Multiset.mem_toFinset.mpr h)]; simp]
  exact Finset.sum_congr rfl fun c _ => by rw [nsmul_eq_mul]

theorem pencil {a b : ℂ[X]} (ha : a ≠ 0) (hb : b ≠ 0) {c1 c2 : ℂ} (h12 : c1 ≠ c2) (h1 : (a * b).eval c1 = 0) (h2 : (a * b).eval c2 = 0)
    {N : ℕ} (hda : a.natDegree ≤ N + 1) (hdb : b.natDegree ≤ N + 1) :
    ∃ l m : ℂ, l ≠ 0 ∧ m ≠ 0 ∧ ((∃ t, (C l * a + C m * b).eval t = 0 ∧ (derivative (C l * a + C m * b)).eval t = 0) ∨
      ∀ k, N < k → (C l * a + C m * b).coeff k = 0) := by
  classical
  by_cases hd : a.natDegree = b.natDegree
  · refine ⟨b.leadingCoeff, -a.leadingCoeff, leadingCoeff_ne_zero.mpr hb, neg_ne_zero.mpr (leadingCoeff_ne_zero.mpr ha), Or.inr fun k hk => ?_⟩
    rw [coeff_add, coeff_C_mul, coeff_C_mul]
    rcases Nat.lt_or_ge a.natDegree k with h | h
    · rw [coeff_eq_zero_of_natDegree_lt h, coeff_eq_zero_of_natDegree_lt (hd ▸ h)]; ring
    · obtain rfl : k = a.natDegree := by omega
      rw [leadingCoeff, leadingCoeff, ← hd]; ring
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  set S := (a * b).roots.toFinset with hSdef
  have hSa : a.roots.toFinset ⊆ S := fun c hc => by
    rw [hSdef, Multiset.mem_toFinset, mem_roots hab, IsRoot, eval_mul, (mem_roots ha).mp (Multiset.mem_toFinset.mp hc), zero_mul]
  have hSb : b.roots.toFinset ⊆ S := fun c hc => by
    rw [hSdef, Multiset.mem_toFinset, mem_roots hab, IsRoot, eval_mul, (mem_roots hb).mp (Multiset.mem_toFinset.mp hc), mul_zero]
  have hmem : ∀ c, c ∈ S ↔ (a * b).eval c = 0 := fun c => by rw [hSdef, Multiset.mem_toFinset, mem_roots hab, IsRoot]
  by_cases he : ∃ c ∈ S, a.rootMultiplicity c = b.rootMultiplicity c
  · obtain ⟨c, hc, hm⟩ := he
    obtain ⟨u, hu, hu0⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd a ha c
    obtain ⟨w, hw, hw0⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd b hb c
    rw [← hm] at hw
    have hi : a.rootMultiplicity c ≠ 0 := by
      intro h0
      have h3 := (hmem c).mp hc
      rw [eval_mul] at h3
      rcases mul_eq_zero.mp h3 with h3 | h3
      · exact (rootMultiplicity_pos ha).mpr h3 |>.ne' h0
      · exact (rootMultiplicity_pos hb).mpr h3 |>.ne' (hm ▸ h0)
    rw [dvd_iff_isRoot, IsRoot] at hu0 hw0
    refine ⟨w.eval c, -u.eval c, hw0, neg_ne_zero.mpr hu0, Or.inl ⟨c, ?_⟩⟩
    have e : C (w.eval c) * a + C (-u.eval c) * b = (X - C c) ^ a.rootMultiplicity c * (C (w.eval c) * u - C (u.eval c) * w) := by
      conv_lhs => rw [hu, hw]
      rw [C_neg]; ring
    rw [e]
    constructor
    · simp [hi]
    · rw [derivative_mul, eval_add, eval_mul, eval_mul]
      have : eval c ((X - C c) ^ rootMultiplicity c a) = 0 := by simp [hi]
      rw [this]; simp; right; ring
  push Not at he
  let e : ℂ → ℂ := fun c => (b.roots.count c : ℂ) - a.roots.count c
  have he0 : ∀ c ∈ S, e c ≠ 0 := fun c hc h => he c hc (by
    rw [← count_roots, ← count_roots]; exact_mod_cast (sub_eq_zero.mp h).symm)
  have hsum : ∑ c ∈ S, e c ≠ 0 := by
    have h3 := sum_roots a S hSa fun _ => 1
    have h4 := sum_roots b S hSb fun _ => 1
    have h5 : ∀ p : ℂ[X], (p.roots.map fun _ => (1 : ℂ)).sum = p.natDegree := fun p => by
      rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one, splits_iff_card_roots.mp (IsAlgClosed.splits p)]
    rw [h5] at h3 h4
    simp only [e, Finset.sum_sub_distrib]
    simp only [mul_one] at h3 h4
    rw [← h3, ← h4]
    intro h; exact hd (by exact_mod_cast (sub_eq_zero.mp h).symm)
  let n : ℂ[X] := ∑ c ∈ S, C (e c) * ∏ d ∈ S.erase c, (X - C d)
  have hcard : 2 ≤ S.card := by
    rw [← Finset.card_pair h12]; exact Finset.card_le_card fun c hc => by
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact (hmem _).mpr h1
      · rw [Finset.mem_singleton.mp hc]; exact (hmem _).mpr h2
  have hco : n.coeff (S.card - 1) = ∑ c ∈ S, e c := by
    simp only [n, finsetSum_coeff, coeff_C_mul]
    refine Finset.sum_congr rfl fun c hc => ?_
    have h3 : (∏ d ∈ S.erase c, (X - C d)).Monic := monic_prod_of_monic _ _ fun d _ => monic_X_sub_C d
    have h4 : (∏ d ∈ S.erase c, (X - C d)).natDegree = S.card - 1 := by
      rw [natDegree_prod_of_monic _ _ fun d _ => monic_X_sub_C d]; simp [Finset.card_erase_of_mem hc]
    rw [← h4]; have := h3.coeff_natDegree; rw [this, mul_one]
  have hdeg : n.degree ≠ 0 := by
    intro h
    have h3 := eq_C_of_degree_le_zero h.le
    have h4 : n.coeff (S.card - 1) = 0 := by rw [h3, coeff_C, ite_eq_right (by omega)]
    exact hsum (hco ▸ h4)
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_root n hdeg
  have hev : ∀ x, n.eval x = ∑ c ∈ S, e c * ∏ d ∈ S.erase c, (x - d) := fun x => by
    simp only [n, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  have hτS : τ ∉ S := by
    intro hm
    rw [IsRoot, hev, Finset.sum_eq_single_of_mem τ hm fun c hc hne => by
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, hm⟩) (sub_self τ), mul_zero]] at hτ
    exact mul_ne_zero (he0 τ hm) (Finset.prod_ne_zero_iff.mpr fun d hd => sub_ne_zero.mpr (Finset.ne_of_mem_erase hd).symm) hτ
  have hτab : (a * b).eval τ ≠ 0 := fun h => hτS ((hmem τ).mpr h)
  rw [eval_mul] at hτab
  have hτa := left_ne_zero_of_mul hτab
  have hτb := right_ne_zero_of_mul hτab
  have hq : ∑ c ∈ S, e c * (1 / (τ - c)) = 0 := by
    have hp : ∏ d ∈ S, (τ - d) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun d hd => sub_ne_zero.mpr fun h => hτS (h ▸ hd)
    refine (mul_eq_zero.mp ?_).resolve_left hp
    rw [IsRoot, hev] at hτ
    rw [← hτ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [← Finset.mul_prod_erase _ _ hc]
    have : τ - c ≠ 0 := sub_ne_zero.mpr fun h => hτS (h ▸ hc)
    field_simp
  have hda' := (IsAlgClosed.splits a).eval_derivative_div_eval_of_ne_zero hτa
  have hdb' := (IsAlgClosed.splits b).eval_derivative_div_eval_of_ne_zero hτb
  rw [sum_roots a S hSa] at hda'
  rw [sum_roots b S hSb] at hdb'
  refine ⟨b.eval τ, -a.eval τ, hτb, neg_ne_zero.mpr hτa, Or.inl ⟨τ, by simp; ring, ?_⟩⟩
  have h6 : eval τ (derivative b) / eval τ b - eval τ (derivative a) / eval τ a = 0 := by
    rw [hda', hdb', ← hq, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => by simp only [e]; ring
  field_simp at h6
  simp only [derivative_add, derivative_C_mul, eval_add, eval_mul, eval_C]
  linear_combination -h6

end StrongParking.RankThree
