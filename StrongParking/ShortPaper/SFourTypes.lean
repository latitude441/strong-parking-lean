/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Statements
public import Library.Strong.Definitions

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Example 2.2 of the short parking paper (strong:ex:s4): the parking functions of `S_4` by block sizes

NOTATION. `W4` is `S_4` as the group of the isometries of `ℝ^3` that permute the four vertices `u_0, ..., u_3` of a regular tetrahedron, and `e4 : S_4 ≃ W4`. (`ExampleS4.example_rank_three` says that this is the group of
the permutations and even sign changes of the coordinates.) The blocks of `x` in `S_4` are its orbits on the four letters. `RPark W4 c 1` are the parking functions `(u W_(Fix v_0); v_0, v_1)` of `c` for `k = 1`.
-/

open NCCount PARKSTRONG
open scoped RealInnerProductSpace

namespace StrongParking.ShortPaper.SFour

abbrev P := Equiv.Perm (Fin 4)

/-- `j` is in the orbit of `i` under the permutation `x` of four letters -/
def Orb (x : P) (i j : Fin 4) : Prop := j = i ∨ j = x i ∨ j = x (x i) ∨ j = x (x (x i))

instance (x : P) (i j : Fin 4) : Decidable (Orb x i j) := by unfold Orb; infer_instance

/-- the least letters of the orbits -/
def Mins (x : P) : Finset (Fin 4) := Finset.univ.filter fun i => ∀ j, Orb x i j → i ≤ j

/-- the block sizes of `x`: the multiset of the sizes of its orbits on the four letters -/
def blocks (x : P) : Multiset ℕ := (Mins x).val.map fun i => (Finset.univ.filter fun j => Orb x i j).card

/-- 4 minus the number of the orbits -/
def tl (x : P) : ℕ := 4 - (Mins x).card

/-- `t` maps each orbit of `x` to itself -/
def Pres (x t : P) : Prop := ∀ i, Orb x i (t i)

instance (x t : P) : Decidable (Pres x t) := by unfold Pres; infer_instance

/-- `u` is increasing on each orbit of `x` -/
def Canon (x u : P) : Prop := ∀ i j, Orb x i j → i < j → u i < u j

instance (x t : P) : Decidable (Canon x t) := by unfold Canon; infer_instance

theorem tl_one : tl 1 = 0 := by decide +kernel
theorem tl_step : ∀ i j : Fin 4, ∀ x : P, tl (Equiv.swap i j * x) ≤ tl x + 1 := by decide +kernel
theorem tl_down : ∀ x : P, x ≠ 1 → ∃ i j : Fin 4, i ≠ j ∧ tl (Equiv.swap i j * x) + 1 = tl x := by decide +kernel
theorem swap_of : ∀ x : P, x ≠ 1 → (∀ i j, x i ≠ i → x j ≠ j → i = j ∨ x j = i) → ∃ i j : Fin 4, i ≠ j ∧ x = Equiv.swap i j := by decide +kernel
theorem orb_step : ∀ (x : P) (i j : Fin 4), Orb x i (x j) ↔ Orb x i j := by decide +kernel
theorem orb_symm : ∀ (x : P) (i j : Fin 4), Orb x i j → Orb x j i := by decide +kernel
theorem pres_mul : ∀ (x t : P), Pres x t → Pres x t⁻¹ := by decide +kernel
theorem canon_ex : ∀ (x u : P), ∃ t : P, Pres x t ∧ Canon x (u * t) := by decide +kernel
theorem canon_uniq : ∀ (x u : P), Canon x u → ∀ t : P, Pres x t → Canon x (u * t) → t = 1 := by decide +kernel

theorem orb_trans (x : P) (i j k : Fin 4) (h1 : Orb x i j) (h2 : Orb x j k) : Orb x i k := by
  rcases h2 with rfl | rfl | rfl | rfl <;> (try simp only [orb_step]) <;> exact h1

theorem pres_mul' {x s t : P} (hs : Pres x s) (ht : Pres x t) : Pres x (s * t) := fun i => orb_trans x _ _ _ (ht i) (hs (t i))

/-- the inner products with the vertices move with the permutation -/
theorem in_f (x : P) (j : Fin 4) (v : NCL.EV 3) : ⟪u (x j), f x v⟫ = ⟪u j, v⟫ := by
  rw [← f_u]; exact (f x).inner_map_map _ _

theorem ext_u {v w : NCL.EV 3} (h : ∀ j, ⟪u j, v⟫ = ⟪u j, w⟫) : v = w := by
  rw [← expand v, ← expand w]; exact Finset.sum_congr rfl fun j _ => by rw [h]

/-- HAND PROOF. A vector `v` is given by the four numbers `⟨u_j, v⟩`, and `x` permutes them. So `x v = v` if and only if they are constant on the orbits of `x`. If `t` preserves the orbits, then `t` fixes each such `v`. Conversely
let `t` fix each such `v`, let `O` be the orbit of `i`, and `v = ∑_(j ∈ O) u_j`. Then `⟨u_j, v⟩` is `1 - |O|/4` for `j` in `O` and `-|O|/4` for the other `j`, and `⟨u_(t i), v⟩ = ⟨u_i, v⟩`, so `t i` is in `O`.
FIDELITY. The group `W_(Fix x)` in terms of the four letters: it is the group that maps each block of `x` to itself. -/
theorem fix_iff (x t : P) : (∀ v : NCL.EV 3, f x v = v → f t v = v) ↔ Pres x t := by
  constructor
  · intro h i
    let v : NCL.EV 3 := ∑ j, (if Orb x i j then (1 : ℝ) else 0) • u j
    have hv : ∀ k, ⟪u k, v⟫ = (if Orb x i k then (1 : ℝ) else 0) + -1 / 4 * ∑ j, (if Orb x i j then (1 : ℝ) else 0) := fun k => by
      simp only [v, inner_sum, inner_smul_right, u_gram, Finset.mul_sum]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k), ← Finset.sum_erase_add _ (fun j => -1 / 4 * (if Orb x i j then (1 : ℝ) else 0)) (Finset.mem_univ k)]
      have : ∀ j ∈ Finset.univ.erase k, (if Orb x i j then (1 : ℝ) else 0) * (if k = j then 3 / 4 else -1 / 4) = -1 / 4 * (if Orb x i j then (1 : ℝ) else 0) := fun j hj => by
        rw [if_neg (Finset.ne_of_mem_erase hj).symm]; ring
      rw [Finset.sum_congr rfl this, if_pos rfl]; ring
    have h1 : f x v = v := ext_u fun j => by
      obtain ⟨j, rfl⟩ := x.surjective j
      rw [in_f, hv, hv]; simp only [orb_step]
    have h2 : ⟪u (t i), v⟫ = ⟪u i, v⟫ := by rw [← in_f t i v, h v h1]
    rw [hv, hv, if_pos (show Orb x i i from Or.inl rfl)] at h2
    by_contra h3
    rw [if_neg h3] at h2
    linarith
  · intro h v hv
    have h1 : ∀ j, ⟪u (x j), v⟫ = ⟪u j, v⟫ := fun j => by rw [← in_f x j v, hv]
    have h2 : ∀ i j, Orb x i j → ⟪u j, v⟫ = ⟪u i, v⟫ := by rintro i j (rfl | rfl | rfl | rfl) <;> simp only [h1]
    refine ext_u fun j => ?_
    obtain ⟨j, rfl⟩ := t.surjective j
    rw [in_f, h2 j _ (h j)]

/-- HAND PROOF. Let `x` act as the reflection `v ↦ v - c(v) a`. Then `u_i - u_(x i) = c_i a` for each `i`. If `x` moves `i` and `j`, then `c_i, c_j ≠ 0` and `c_j (u_i - u_(x i)) = c_i (u_j - u_(x j))`. The product with `u_i` gives
`c_j = c_i ([i = j] - [x j = i])`, so `i = j` or `x j = i`. So `x` moves exactly two letters.
FIDELITY. The reflections of `W4` are the transpositions. -/
theorem refl_swap {x : P} (h : IsRefl (f x)) : ∃ i j : Fin 4, i ≠ j ∧ x = Equiv.swap i j := by
  obtain ⟨a, ha, h⟩ := h
  have haa : ⟪a, a⟫ ≠ 0 := inner_self_ne_zero.mpr ha
  have h1 : ∀ i, u (x i) = u i - (2 * ⟪a, u i⟫ / ⟪a, a⟫) • a := fun i => by rw [← f_u, h]
  refine swap_of x (fun h0 => ha ?_) fun i j hi hj => ?_
  · have h2 := h a
    rw [h0, map_one, mul_div_assoc, div_self haa] at h2
    have h3 : (2 : ℝ) • a = 0 := by
      have : a = a - (2 * 1 : ℝ) • a := h2
      rw [mul_one] at this
      exact sub_eq_self.mp this.symm
    exact (smul_eq_zero.mp h3).resolve_left two_ne_zero
  · set ci := 2 * ⟪a, u i⟫ / ⟪a, a⟫ with hci
    set cj := 2 * ⟪a, u j⟫ / ⟪a, a⟫ with hcj
    have hi' : ci • a = u i - u (x i) := by rw [h1 i]; abel
    have hj' : cj • a = u j - u (x j) := by rw [h1 j]; abel
    have hj0 : cj ≠ 0 := fun h0 => hj (u_inj (by rw [h1 j, ← hcj, h0, zero_smul, sub_zero]))
    have h2 : cj • (u i - u (x i)) = ci • (u j - u (x j)) := by rw [← hi', ← hj', smul_smul, smul_smul, mul_comm]
    have h3 := congrArg (fun w => ⟪u i, w⟫) h2
    simp only [inner_smul_right, inner_sub_right, u_gram] at h3
    rw [if_neg (Ne.symm hi)] at h3
    by_contra h4
    push Not at h4
    rw [if_neg h4.1, if_neg (Ne.symm h4.2)] at h3
    simp only [if_true] at h3
    exact hj0 (by linarith)

/-- HAND PROOF. Each reflection of `W4` is a transposition, and a product with a transposition changes the number of the orbits by at most 1; so a product of `k` reflections has `tl ≤ k`. Conversely, for each `x ≠ 1` some transposition lowers
`tl` by 1; induction gives a product of `tl x` transpositions.
FIDELITY. The reflection length of `S_4` is 4 minus the number of the cycles. -/
theorem refLen_tl (x : P) : refLen W4 (e4 x) = tl x := by
  have h1 : ∀ l : List W4, (∀ t ∈ l, IsRefl (t : NCL.EV 3 ≃ₗᵢ[ℝ] NCL.EV 3)) → tl (e4.symm l.prod) ≤ l.length := by
    intro l
    induction l with
    | nil => intro _; simp [tl_one]
    | cons a l ih =>
      intro h
      obtain ⟨a, rfl⟩ := e4.surjective a
      obtain ⟨i, j, -, rfl⟩ := refl_swap (x := a) (h _ List.mem_cons_self)
      rw [List.prod_cons, map_mul, e4.symm_apply_apply, List.length_cons]
      exact (tl_step i j _).trans (Nat.add_le_add_right (ih fun t ht => h t (List.mem_cons_of_mem _ ht)) 1)
  have h2 : ∀ (k : ℕ) (x : P), tl x = k → ∃ l : List W4, l.length = k ∧ (∀ t ∈ l, IsRefl (t : NCL.EV 3 ≃ₗᵢ[ℝ] NCL.EV 3)) ∧ l.prod = e4 x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      have : x = 1 := by
        by_contra h0
        obtain ⟨i, j, -, h3⟩ := tl_down x h0
        omega
      exact ⟨[], rfl, by simp, by rw [this, map_one]; rfl⟩
    | succ k ih =>
      intro x hx
      have h0 : x ≠ 1 := fun h0 => by rw [h0, tl_one] at hx; omega
      obtain ⟨i, j, hij, h3⟩ := tl_down x h0
      obtain ⟨l, l1, l2, l3⟩ := ih (Equiv.swap i j * x) (by omega)
      refine ⟨e4 (Equiv.swap i j) :: l, by rw [List.length_cons, l1], fun t ht => ?_, ?_⟩
      · rcases List.mem_cons.mp ht with rfl | ht
        · exact ⟨_, f_swap hij⟩
        · exact l2 t ht
      · rw [List.prod_cons, l3, ← map_mul, ← mul_assoc, Equiv.swap_mul_self, one_mul]
  obtain ⟨l, l1, l2, l3⟩ := h2 _ x rfl
  refine le_antisymm (Nat.sInf_le ⟨l, l1, l2, l3⟩) ?_
  obtain ⟨l', m1, m2, m3⟩ := Nat.sInf_mem (s := {k | ∃ l : List W4, l.length = k ∧ (∀ t ∈ l, IsRefl (t : NCL.EV 3 ≃ₗᵢ[ℝ] NCL.EV 3)) ∧ l.prod = e4 x}) ⟨_, l, l1, l2, l3⟩
  have := h1 l' m2
  rw [m3, e4.symm_apply_apply, m1] at this
  exact this

theorem mem_coset (w x g : P) : e4 g ∈ coset W4 (e4 w) (e4 x) ↔ Pres x (w⁻¹ * g) := by
  constructor
  · rintro ⟨t, ht, h⟩
    obtain ⟨t, rfl⟩ := e4.surjective t
    rw [← map_mul] at h
    obtain rfl := e4.injective h
    rw [inv_mul_cancel_left]
    exact (fix_iff x t).mp ht
  · intro h
    exact ⟨e4 (w⁻¹ * g), (fix_iff x _).mpr h, by rw [← map_mul, mul_inv_cancel_left]⟩

theorem coset_eq (w w' x : P) : coset W4 (e4 w) (e4 x) = coset W4 (e4 w') (e4 x) ↔ Pres x (w⁻¹ * w') := by
  constructor
  · intro h
    rw [← mem_coset, h, mem_coset, inv_mul_cancel]
    exact fun i => Or.inl rfl
  · intro h
    ext g
    obtain ⟨g, rfl⟩ := e4.surjective g
    rw [mem_coset, mem_coset]
    constructor
    · intro h1
      have := pres_mul' (pres_mul _ _ h) h1
      rwa [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
    · intro h1
      have := pres_mul' h h1
      rwa [mul_assoc, mul_inv_cancel_left] at this

/-- the five block sizes with the number of the noncrossing partitions and the number of the cosets, as printed -/
def table : List (Multiset ℕ × ℕ × ℕ) := [({1, 1, 1, 1}, 1, 24), ({2, 1, 1}, 6, 12), ({2, 2}, 2, 6), ({3, 1}, 4, 4), ({4}, 1, 1)]

theorem count_nc : ∀ c : P, tl c = 3 → ∀ q ∈ table, (Finset.univ.filter fun x : P => tl x + tl (x⁻¹ * c) = 3 ∧ blocks x = q.1).card = q.2.1 := by decide +kernel
theorem count_cos : ∀ q ∈ table, ∀ x : P, blocks x = q.1 → (Finset.univ.filter fun w : P => Canon x w).card = q.2.2 := by decide +kernel
theorem all_types : ∀ x : P, ∃ q ∈ table, blocks x = q.1 := by decide +kernel

theorem cosets_card (x : P) : {S | ∃ w : W4, S = coset W4 w (e4 x)}.ncard = (Finset.univ.filter fun w : P => Canon x w).card := by
  classical
  have h : {S | ∃ w : W4, S = coset W4 w (e4 x)} = (fun w : P => coset W4 (e4 w) (e4 x)) '' (Finset.univ.filter fun w : P => Canon x w : Finset P) := by
    ext S
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨w, rfl⟩ := e4.surjective w
      obtain ⟨t, h1, h2⟩ := canon_ex x w
      exact ⟨w * t, by simpa using h2, (coset_eq _ _ _).mpr (by rw [mul_inv_rev, inv_mul_cancel_right]; exact pres_mul _ _ h1)⟩
    · rintro ⟨w, -, rfl⟩; exact ⟨_, rfl⟩
  rw [h, Set.InjOn.ncard_image, Set.ncard_coe_finset]
  intro w hw w' hw' h1
  have hw : Canon x w := by simpa using hw
  have hw' : Canon x w' := by simpa using hw'
  have h2 := canon_uniq x w hw _ ((coset_eq w w' x).mp h1) (by rwa [mul_inv_cancel_left])
  exact (inv_mul_eq_one.mp h2)

/-- **Example 2.2 of the short paper, the count by block sizes.** Let `c` be a Coxeter element of `S_4`. There are 1, 6, 2, 4 and 1 noncrossing partitions with the block sizes 1+1+1+1, 2+1+1, 2+2, 3+1 and 4, and no others. For `v_0` of these types the group
`W_(Fix v_0)` has 24, 12, 6, 4 and 1 cosets. So there are 24, 72, 12, 16 and 1 parking functions of these types, 125 in all.
HAND PROOF. The reflection length of a permutation of four letters is 4 minus the number of its cycles (`refLen_tl`), and `c` has length 3 (`intro_main`), so `c` is a 4-cycle. `W_(Fix v_0)` is the group that maps each block of `v_0` to itself (`fix_iff`), so each of its cosets has exactly one element
that is increasing on each block (`canon_ex`, `canon_uniq`); there are `4!/∏ b_i!` such elements for the block sizes `b_i`. The numbers of the noncrossing partitions are counted among the 24 permutations for each of the six 4-cycles. A parking function is a noncrossing partition `v_0` with a coset, as
`v_1 = v_0⁻¹ c`. So the number for each type is the product, and `24 + 72 + 12 + 16 + 1 = 125`.
FIDELITY. The printed sentences "There are 14 noncrossing partitions ... So there are 24 + 6·12 + 2·6 + 4·4 + 1 = 125 parking functions". `table` has the printed numbers. A noncrossing partition is an element `v ≤ c` in the absolute order, `RPark W4 c 1` is `Park_c(1)` with the reflection length, `coset W4 w v_0 = w W_(Fix v_0)`,
and `blocks` are the sizes of the orbits of `v_0` on the four letters, by the isomorphism `e4` of `S_4` with the group. The count is finite and done by the kernel for each 4-cycle. That 125 is `5^3` for all groups is Theorem 1.1. -/
theorem example_types {c : W4} (hc : IsCoxeterElt W4 c) :
    (∀ q ∈ table,
      {v : W4 | refLen W4 v + refLen W4 (v⁻¹ * c) = refLen W4 c ∧ blocks (e4.symm v) = q.1}.ncard = q.2.1 ∧
      (∀ v : W4, blocks (e4.symm v) = q.1 → {S | ∃ w : W4, S = coset W4 w v}.ncard = q.2.2) ∧
      {a | a ∈ C86.RPark W4 c 1 ∧ blocks (e4.symm (a.2 0)) = q.1}.ncard = q.2.1 * q.2.2) ∧
    (∀ v : W4, ∃ q ∈ table, blocks (e4.symm v) = q.1) ∧
    {v : W4 | refLen W4 v + refLen W4 (v⁻¹ * c) = refLen W4 c}.ncard = 14 ∧
    (C86.RPark W4 c 1).ncard = 125 ∧ 24 + 6 * 12 + 2 * 6 + 4 * 4 + 1 = 125 := by
  classical
  have h3 : refLen W4 c = 3 := (StrongParking.intro_main finIrr hc 0).1
  obtain ⟨c, rfl⟩ := e4.surjective c
  have h3' : tl c = 3 := by rw [← refLen_tl, h3]
  have hlen : ∀ x : P, refLen W4 (e4 x) + refLen W4 ((e4 x)⁻¹ * e4 c) = tl x + tl (x⁻¹ * c) := fun x => by rw [← map_inv, ← map_mul, refLen_tl, refLen_tl]
  -- the noncrossing partitions with a property
  have hnc : ∀ Q : P → Prop, [DecidablePred Q] → {v : W4 | refLen W4 v + refLen W4 (v⁻¹ * e4 c) = refLen W4 (e4 c) ∧ Q (e4.symm v)}.ncard =
      (Finset.univ.filter fun x : P => tl x + tl (x⁻¹ * c) = 3 ∧ Q x).card := fun Q _ => by
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ e4.injective]
    congr 1
    ext v
    obtain ⟨x, rfl⟩ := e4.surjective v
    simp only [Set.mem_ofPred_eq, hlen, h3, e4.symm_apply_apply, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image]
    exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, hy, h⟩ => e4.injective h ▸ hy⟩
  -- the parking functions with a property of `v_0`
  have hpk : ∀ Q : P → Prop, [DecidablePred Q] → {a | a ∈ C86.RPark W4 (e4 c) 1 ∧ Q (e4.symm (a.2 0))}.ncard =
      ∑ x ∈ Finset.univ.filter (fun x : P => tl x + tl (x⁻¹ * c) = 3 ∧ Q x), (Finset.univ.filter fun w : P => Canon x w).card := fun Q _ => by
    rw [← Finset.card_sigma, ← Set.ncard_coe_finset]
    let g : (_ : P) × P → Set W4 × (Fin 2 → W4) := fun a => (coset W4 (e4 a.2) (e4 a.1), ![e4 a.1, e4 (a.1⁻¹ * c)])
    have hinj : Set.InjOn g ((Finset.univ.filter fun x : P => tl x + tl (x⁻¹ * c) = 3 ∧ Q x).sigma fun x => Finset.univ.filter fun w : P => Canon x w : Finset ((_ : P) × P)) := by
      rintro ⟨x, w⟩ hw ⟨x', w'⟩ hw' h
      have h1 : e4 x = e4 x' := congrFun (congrArg Prod.snd h) 0
      obtain rfl := e4.injective h1
      have h2 : coset W4 (e4 w) (e4 x) = coset W4 (e4 w') (e4 x) := congrArg Prod.fst h
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw hw'
      have h4 := canon_uniq x w hw.2 _ ((coset_eq w w' x).mp h2) (by rw [mul_inv_cancel_left]; exact hw'.2)
      rw [inv_mul_eq_one.mp h4]
    rw [← hinj.ncard_image]
    congr 1
    ext ⟨S, v⟩
    constructor
    · rintro ⟨⟨⟨w, hw⟩, h1, h2⟩, h4⟩
      obtain ⟨x, hx⟩ := e4.surjective (v 0)
      obtain ⟨w, rfl⟩ := e4.surjective w
      have h5 : v 1 = (v 0)⁻¹ * e4 c := by
        rw [eq_inv_mul_iff_mul_eq, ← h1]; simp [List.ofFn_succ]
      rw [Fin.sum_univ_two, h3] at h2
      change refLen W4 (v 0) + refLen W4 (v 1) = 3 at h2
      change S = coset W4 (e4 w) (v 0) at hw
      change Q (e4.symm (v 0)) at h4
      rw [h5, ← hx, hlen] at h2
      rw [← hx, e4.symm_apply_apply] at h4
      obtain ⟨t, t1, t2⟩ := canon_ex x w
      refine ⟨⟨x, w * t⟩, by simpa using ⟨⟨h2, h4⟩, t2⟩, Prod.ext ?_ ?_⟩
      · change coset W4 (e4 (w * t)) (e4 x) = S
        rw [hw, ← hx]
        exact (coset_eq _ _ _).mpr (by rw [mul_inv_rev, inv_mul_cancel_right]; exact pres_mul _ _ t1)
      · funext i
        fin_cases i
        · exact hx
        · change e4 (x⁻¹ * c) = v 1
          rw [h5, ← hx, map_mul, map_inv]
    · rintro ⟨⟨x, w⟩, hw, h⟩
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw
      rw [← h]
      refine ⟨⟨⟨e4 w, rfl⟩, ?_, ?_⟩, ?_⟩
      · change (List.ofFn ![e4 x, e4 (x⁻¹ * c)]).prod = e4 c
        simp [List.ofFn_succ]
      · rw [Fin.sum_univ_two, h3]
        change refLen W4 (e4 x) + refLen W4 (e4 (x⁻¹ * c)) = 3
        rw [refLen_tl, refLen_tl]; exact hw.1.1
      · change Q (e4.symm (e4 x)); rw [e4.symm_apply_apply]; exact hw.1.2
  have hcos : ∀ q ∈ table, ∀ v : W4, blocks (e4.symm v) = q.1 → {S | ∃ w : W4, S = coset W4 w v}.ncard = q.2.2 := fun q hq v hv => by
    obtain ⟨x, rfl⟩ := e4.surjective v
    rw [e4.symm_apply_apply] at hv
    rw [cosets_card, count_cos q hq x hv]
  refine ⟨fun q hq => ⟨?_, hcos q hq, ?_⟩, fun v => all_types _, ?_, ?_, by norm_num⟩
  · rw [hnc fun x => blocks x = q.1]; exact count_nc c h3' q hq
  · rw [hpk fun x => blocks x = q.1, Finset.sum_congr rfl fun x hx => count_cos q hq x (Finset.mem_filter.mp hx).2.2, Finset.sum_const, count_nc c h3' q hq, smul_eq_mul]
  · have h := hnc fun _ => True
    simp only [and_true] at h
    rw [h]
    exact (by decide +kernel : ∀ c : P, tl c = 3 → (Finset.univ.filter fun x : P => tl x + tl (x⁻¹ * c) = 3).card = 14) c h3'
  · have h := hpk fun _ => True
    simp only [and_true] at h
    change (C86.RPark W4 (e4 c) 1).ncard = _ at h
    rw [h]
    exact (by decide +kernel : ∀ c : P, tl c = 3 → ∑ x ∈ Finset.univ.filter (fun x : P => tl x + tl (x⁻¹ * c) = 3), (Finset.univ.filter fun w : P => Canon x w).card = 125) c h3'

end StrongParking.ShortPaper.SFour
