/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.RankTwoGroups
public import StrongParking.Remarks.S9_3

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The list of the groups of rank two

## Hand proof

Proposition 12.6: for a finite irreducible complex reflection group W of rank two with (D), h its largest degree and d_1 the smaller degree, every system of degree kh + 1 is reduced if and only if k = 1, or k = 2 and d_1 does not divide h.
So only the degrees matter, and for k ≥ 3 there is always a system that is not reduced. The degrees of the groups G_i and (D) for them are proved in the module RankTwoGroups, for explicit generators. The order of each group is the product of its degrees (remark_9_3 of the module S9_3).

G_4, G_8, G_16, G_20: 4 does not divide 6, 8 does not divide 12, 20 does not divide 30, 12 does not divide 30. So every system is reduced for k = 1 and k = 2, and for no other k.

G_5, G_6, G_9, G_10, G_14, G_17, G_18, G_21: 6, 4, 8, 12, 6, 20, 30, 12 divide 12, 12, 24, 24, 24, 60, 60, 60 in this order. So every system is reduced for k = 1 only. The same holds for G(d,1,2), d ≥ 2, with the degrees d and 2d.

The dihedral groups have the degrees 2 and h, and 2 divides h if and only if h is even. This case is Proposition 12.2 for the real group.

## Fidelity statement

Fidelity. A reader who did not write the file compared the earlier form of `rank_two_list`, in which the table of the 12 exceptional groups was a hypothesis: SAME. In the present form the table is proved (`table`), and the groups are the explicit groups `GST i`. A separate reader compared the present form and `table` with the print, and `rank_two_orders` with a description in words: MATCH (`READERS.md`, Section 6).

Printed (Section 12, after Proposition 12.6): "So for n = 2 the answer depends only on the degrees. For k ≥ 3 there is always a nonreduced system. For k = 2 every system is reduced for the dihedral groups with h odd and for the following groups, with their
degrees in [Shephard and Todd 1954, Table VII]: G_4 with (4,6), G_8 with (8,12), G_16 with (20,30) and G_20 with (12,30). For the dihedral groups with h even and for the following groups every system is reduced for k = 1 only: G(d,1,2) for d ≥ 2 with (d,2d),
G_5 with (6,12), G_6 with (4,12), G_9 with (8,24), G_10 with (12,24), G_14 with (6,24), G_17 with (20,60), G_18 with (30,60) and G_21 with (12,60)."

Lean states: (1) two groups of rank two with (D), the same h and the same degrees have the same answer for each k ≥ 1; (2) for k ≥ 3 there is a system that is not reduced; (3) for the four groups of the first list every system of degree
kh + 1 is reduced if and only if k ≤ 2; (4) for the eight groups of the second list, if and only if k = 1; (5) the same for G(d,1,2), d ≥ 2, and its degrees are d and 2d; (6) for the real groups of rank two, h the order of a Coxeter element: if h is odd, if and only if
k ≤ 2, and if h is even, if and only if k = 1.
In (3) and (4) the groups are the groups `GST i` of the module RankTwoGroups, given by two explicit generating reflections. The first clause of (3) and (4) together is the table: `GST i` is a finite irreducible complex reflection group on ℂ^2 with the printed degrees d_1, d_2, and it satisfies (D) with h = d_2.
No published theorem is a hypothesis. The paper cites G. C. Shephard and J. A. Todd, Finite unitary reflection groups, Canad. J. Math. 6 (1954), Table VII, for the degrees, and D. Bessis, Finite complex reflection arrangements are K(π,1), Ann. of Math. 181 (2015), Theorem 2.4, for (D). Differences: that `GST i` is the group with the number i in the
table of 1954 is a statement on names and is not stated; by (1) the answer depends only on the degrees, so it holds for each group with (D) and these degrees. "It is so for k = 2" is stated together with k = 1 and the failure for k ≥ 3. `rank_two_orders` gives the orders of the 12 groups; the paper does not print them.
-/

open MvPolynomial Module Matrix
open ComplexParking (IsCRG IsDuality IsDegrees)
open PARKDEGEN (EqMaps IsSystem RedSys)

namespace StrongParking.Remarks

/-- every system of degree `D` is reduced -/
def AllReduced {n : ℕ} (W : Subgroup (GL (Fin n) ℂ)) (D : ℕ) : Prop := ∀ T : EqMaps W D, IsSystem W D T.1 → T ∈ RedSys W D

/-- the groups with `k = 2`: the number of Shephard and Todd and the two degrees -/
def listTwo : List (ℕ × ℕ × ℕ) := [(4, 4, 6), (8, 8, 12), (16, 20, 30), (20, 12, 30)]

/-- the groups with `k = 1` only -/
def listOne : List (ℕ × ℕ × ℕ) := [(5, 6, 12), (6, 4, 12), (9, 8, 24), (10, 12, 24), (14, 6, 24), (17, 20, 60), (18, 30, 60), (21, 12, 60)]

/-- The table of the 12 groups (Shephard and Todd 1954, Table VII; for (D) Bessis 2015, Annals of Mathematics 181, Theorem 2.4), as a property of a family of groups: `G i` is a finite irreducible complex reflection group of rank two with the listed degrees `d₁, d₂`, and it satisfies (D) with `h = d₂`. -/
def ShephardToddTable (G : ℕ → Subgroup (GL (Fin 2) ℂ)) : Prop :=
  ∀ r ∈ listTwo ++ listOne, IsCRG (G r.1) ∧ IsDuality (G r.1) r.2.2 ∧ IsDegrees (G r.1) ![r.2.1, r.2.2]

open RankTwoGroups (GST) in
/-- **The table holds** for the explicit groups of the module RankTwoGroups. -/
theorem table : ShephardToddTable GST := RankTwoGroups.rank_two_table

theorem allReduced_iff {W : Subgroup (GL (Fin 2) ℂ)} (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {d : Fin 2 → ℕ} (hd : IsDegrees W d) {k : ℕ} (hk : 1 ≤ k) :
    AllReduced W (k * h + 1) ↔ k = 1 ∨ k = 2 ∧ ¬ min (d 0) (d 1) ∣ h := StrongParking.rank_two hW hD hd hk

/-- **Section 12, after Proposition 12.6: the list of the groups of rank two.** -/
theorem rank_two_list :
    -- the answer depends only on the degrees
    (∀ (W W' : Subgroup (GL (Fin 2) ℂ)) (h : ℕ) (d : Fin 2 → ℕ), IsCRG W → IsCRG W' → IsDuality W h → IsDuality W' h → IsDegrees W d → IsDegrees W' d →
      ∀ k, 1 ≤ k → (AllReduced W (k * h + 1) ↔ AllReduced W' (k * h + 1))) ∧
    -- for `k ≥ 3` there is always a system that is not reduced
    (∀ (W : Subgroup (GL (Fin 2) ℂ)) (h : ℕ), IsCRG W → IsDuality W h → ∀ k, 3 ≤ k → ∃ T : EqMaps W (k * h + 1), IsSystem W (k * h + 1) T.1 ∧ T ∉ RedSys W (k * h + 1)) ∧
    -- the exceptional groups: the table and the answer
    (ShephardToddTable RankTwoGroups.GST ∧
      (∀ r ∈ listTwo, ∀ k, 1 ≤ k → (AllReduced (RankTwoGroups.GST r.1) (k * r.2.2 + 1) ↔ k ≤ 2)) ∧
      ∀ r ∈ listOne, ∀ k, 1 ≤ k → (AllReduced (RankTwoGroups.GST r.1) (k * r.2.2 + 1) ↔ k = 1)) ∧
    -- `G(d,1,2)`, `h = 2d`
    (∀ d, 2 ≤ d → IsDegrees (ComplexParking.Fam.G d) ![d, 2 * d] ∧ ∀ k, 1 ≤ k → (AllReduced (ComplexParking.Fam.G d) (k * (2 * d) + 1) ↔ k = 1)) ∧
    -- the dihedral groups, `k = m + 1`
    ∀ (W : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))) (c : W), NCCount.IsFinIrrRefl W → NCCount.IsCoxeterElt W c → ∀ m : ℕ,
      (Odd (orderOf c) → ((∀ T, PaperP.IsSys W ((m + 1) * orderOf c + 1) T → PaperP.Reduced T) ↔ m + 1 ≤ 2)) ∧
      (Even (orderOf c) → ((∀ T, PaperP.IsSys W ((m + 1) * orderOf c + 1) T → PaperP.Reduced T) ↔ m + 1 = 1)) := by
  refine ⟨fun W W' h d hW hW' hD hD' hd hd' k hk => ?_, fun W h hW hD k hk => ?_, ⟨table, fun r hr k hk => ?_, fun r hr k hk => ?_⟩, fun d hd => ⟨(ComplexParking.Sieve.fam_ok hd).2.2.1, fun k hk => StrongParking.Gm12 hd hk⟩,
    fun W c hW hc m => ⟨fun ho => ?_, fun he => ?_⟩⟩
  · rw [allReduced_iff hW hD hd hk, allReduced_iff hW' hD' hd' hk]
  · obtain ⟨⟨d, hd⟩, -⟩ := ComplexParking.exists_degrees hW
    have h1 : ¬ AllReduced W (k * h + 1) := fun h1 => by
      rcases (allReduced_iff hW hD hd (by omega)).mp h1 with h2 | h2 <;> omega
    unfold AllReduced at h1
    push Not at h1
    exact h1
  · obtain ⟨h1, h2, h3⟩ := table r (List.mem_append_left _ hr)
    rw [allReduced_iff h1 h2 h3 hk]
    have h4 : ¬ min r.2.1 r.2.2 ∣ r.2.2 := (by decide : ∀ r ∈ listTwo, ¬ min r.2.1 r.2.2 ∣ r.2.2) r hr
    have h5 : ¬ min ((![r.2.1, r.2.2] : Fin 2 → ℕ) 0) ((![r.2.1, r.2.2] : Fin 2 → ℕ) 1) ∣ r.2.2 := h4
    simp only [h5, not_false_eq_true, and_true]
    omega
  · obtain ⟨h1, h2, h3⟩ := table r (List.mem_append_right _ hr)
    rw [allReduced_iff h1 h2 h3 hk]
    have h4 : min r.2.1 r.2.2 ∣ r.2.2 := (by decide : ∀ r ∈ listOne, min r.2.1 r.2.2 ∣ r.2.2) r hr
    have h5 : min ((![r.2.1, r.2.2] : Fin 2 → ℕ) 0) ((![r.2.1, r.2.2] : Fin 2 → ℕ) 1) ∣ r.2.2 := h4
    simp only [h5, not_true_eq_false, and_false, or_false]
  · rw [(StrongParking.strong_ranktwo hW hc m).2 rfl]
    simp only [ho, and_true]
    omega
  · rw [(StrongParking.strong_ranktwo hW hc m).2 rfl]
    simp only [Nat.not_odd_iff_even.mpr he, and_false, or_false]

/-- the orders of the 12 groups, `d₁ d₂` -/
theorem rank_two_orders : ∀ r ∈ listTwo ++ listOne, Nat.card (RankTwoGroups.GST r.1) = r.2.1 * r.2.2 := fun r hr => by
  obtain ⟨h1, h2, h3⟩ := table r hr
  have := h1.finite
  have := Fintype.ofFinite (RankTwoGroups.GST r.1)
  have h4 := (Remark93.remark_9_3 h1 h2 h3).2.2.1
  rw [Nat.card_eq_fintype_card, h4, Fin.prod_univ_two]; rfl

end StrongParking.Remarks

#print axioms StrongParking.Remarks.rank_two_list
#print axioms StrongParking.Remarks.rank_two_orders
#print axioms StrongParking.Remarks.table
