/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.TextRecord
public import StrongParking.Remarks.S9_3
public import StrongParking.ExampleS4

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Place: the paper "The Strong Parking Conjecture for reflection groups".

=== HAND PROOF
numbers, trace_c. Let W have rank 3 and order 24. The product of the degrees is 24, their sum is 3(h+2)/2, the largest is h, only one is h, and all are >= 2. The only solution is 2, 3, 4 with h = 4. The eigenvalues of c are i, i^2, i^3, so tr(c) = -1.

diagram. tr(c) = -n + sum of a_ij^2 over the edges, where a_ij = 2 cos(pi/m_ij). So the sum over the three pairs is 2. Each a_ij is 0 or at least 1, and each node has a neighbour, because W is irreducible. So two of the numbers are 1 and the third is 0: the diagram is a path with two simple edges.

conjugate, s_four_unique. For two such groups the simple roots, in the order of the path, have the same Gram matrix. So the linear map between the two bases is an isometry, and it carries the simple reflections, and so the groups, into each other. The group W4 of the example (the symmetric group S_4 on the sum-zero space, order 24) is one of them.

s_four_only. A group of rank 3 has a Coxeter element by TextRecord.record_exists.

=== PRINTED TEXT
(a) after Theorem 1.2: "For $k = 1$ the group of smallest rank and order for which the Strong Conjecture fails is $W = S_4$. Example 2.1 gives a system for this group with $77$ fixed points instead of $125$."

=== STATEMENTS
* s_four_unique : each finite irreducible real reflection group W of rank 3 and order 24 with a Coxeter element is the image of W4 under the conjugation with an isometry, and W is isomorphic to the symmetric group S_4.
* s_four_only : the same without the assumption on the Coxeter element.
Two other theorems speak of the same sentence: ExampleS4.example_rank_three (the example with 77 fixed points for W4) and TextIntro.smallest_failure (a failure for k = 1 needs rank >= 3 and order >= 24). TextSmallest.smallest_group has the whole sentence in one theorem.

Differences. (1) The paper says "the group"; the theorems say that there is only one group of rank 3 and order 24, up to an isometry of the space. (2) The solution of the equations for the degrees is a finite computation about the fixed numbers 3 and 24. (3) This module does not restate the failure of the conjecture for W4.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed sentence.
* s_four_unique : WEAKER. Missing: that no group of rank 3 has fewer than 24 elements, and that the strong form fails for S_4.
* s_four_only : WEAKER, with the same missing parts.
-/

namespace StrongParking.TextSFour

open MvPolynomial Module Matrix
open ComplexParking HXP6R95Aux P6R95
open scoped RealInnerProductSpace

abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {W : Subgroup (E3 ≃ₗᵢ[ℝ] E3)}

/-- the degrees of a group of rank 3 and order 24 -/
theorem numbers {d : Fin 3 → ℕ} {h : ℕ} (last : Fin 3) (h2 : ∀ i, 2 ≤ d i) (hl : d last = h)
    (hlt : ∀ j, j ≠ last → d j < h) (hs : 2 * ∑ j, d j = 3 * (h + 2)) (hp : ∏ j, d j = 24) :
    h = 4 ∧ ∀ g : ℕ → ℂ, ∑ j, g (d j) = g 2 + g 3 + g 4 := by
  have key : ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → a < h → b < h → 2 * (a + b + h) = 3 * (h + 2) → a * b * h = 24 → h = 4 ∧ (a = 2 ∧ b = 3 ∨ a = 3 ∧ b = 2) := by
    intro a b ha hb hah hbh hsum hprod
    have h4 : h ≤ 6 := by
      have : 2 * 2 * h ≤ a * b * h := Nat.mul_le_mul (Nat.mul_le_mul ha hb) le_rfl
      omega
    interval_cases h <;> interval_cases a <;> omega
  rw [Fin.sum_univ_three] at hs
  rw [Fin.prod_univ_three] at hp
  simp only [Fin.sum_univ_three]
  fin_cases last <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hl hlt
  · obtain ⟨h4, h5⟩ := key (d 1) (d 2) (h2 1) (h2 2) (hlt 1 (by decide)) (hlt 2 (by decide)) (by omega) (by rw [← hp, hl]; ring)
    refine ⟨h4, fun g => ?_⟩
    rcases h5 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [hl, h4, e1, e2] <;> ring
  · obtain ⟨h4, h5⟩ := key (d 0) (d 2) (h2 0) (h2 2) (hlt 0 (by decide)) (hlt 2 (by decide)) (by omega) (by rw [← hp, hl]; ring)
    refine ⟨h4, fun g => ?_⟩
    rcases h5 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [hl, h4, e1, e2] <;> ring
  · obtain ⟨h4, h5⟩ := key (d 0) (d 1) (h2 0) (h2 1) (hlt 0 (by decide)) (hlt 1 (by decide)) (by omega) (by rw [← hp, hl])
    refine ⟨h4, fun g => ?_⟩
    rcases h5 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [hl, h4, e1, e2] <;> ring

/-- the Coxeter element of a group of rank 3 and order 24 has the trace -1 -/
theorem trace_c {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (h24 : Nat.card W = 24) : (NCL.cmat c.1).trace = -1 := by
  classical
  have := hW.fin
  have := Fintype.ofFinite W
  obtain ⟨D, hDc, hρ, hh⟩ := PARKRANGE.get_dat hW hc
  have hDf := TextFacts.dat_basic hρ
  have h1 := (StrongParking.Remark93.remark_9_3 (crg hW hc) (HXP6R95Aux.dual hW hc) (d := D.d) ⟨D.p, hDf⟩).2.2.1
  have h3 : Nat.card W = Fintype.card (cx W) := by
    rw [← Nat.card_eq_fintype_card]; exact Nat.card_congr (Equiv.ofBijective (e W) ⟨e_inj, e_surj⟩)
  have hs := D.d_sum
  rw [Fintype.card_fin] at hs
  obtain ⟨h4, hg⟩ := numbers D.last D.d_ge D.d_last D.d_lt hs (by rw [← h24, h3, h1])
  obtain ⟨u1, u2⟩ := AppendixB.coxeter_diag (D := D)
  have h5 : NCL.cmat c.1 = D.R D.c := by rw [hDc, NCL.Dat.R, hρ]; rfl
  rw [h5, AppendixB.trace_of_sim u1 u2, Matrix.trace_diagonal, hg fun m => Complex.exp (2 * Real.pi * Complex.I / D.h) ^ (m - 1), h4]
  have h6 : Complex.exp (2 * Real.pi * Complex.I / (4 : ℕ)) = Complex.I := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I / (4 : ℕ) = Real.pi / 2 * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]
  rw [h6]
  norm_num [pow_succ]

/-- the diagram of a group of rank 3 and order 24 is a path with two simple edges -/
theorem diagram {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (h24 : Nat.card W = 24) :
    ∃ (β : Basis (Fin 3) ℝ E3) (r : Fin 3 → W), (∀ i, ‖β i‖ = 1) ∧ (∀ i, NCCount.IsReflIn (β i) (r i).1) ∧ Subgroup.closure (Set.range r) = ⊤ ∧
      ⟪β 0, β 1⟫ = -(1 / 2) ∧ ⟪β 1, β 2⟫ = -(1 / 2) ∧ ⟪β 0, β 2⟫ = 0 := by
  classical
  have := hW.fin
  obtain ⟨α, s, hs, hcs⟩ := NCL.cox_sys hc
  have h1 := AppendixB.trace_cox_real hs
  rw [← hcs, trace_c hW hc h24] at h1
  have h2 : (∑ i, ∑ j, AppendixB.ww hs i j) = 4 := by
    have h3 : (-1 : ℝ) = -((3 : ℕ) : ℝ) + (∑ i, ∑ j, AppendixB.ww hs i j) / 2 := by exact_mod_cast h1
    push_cast at h3; linarith
  have hsym := AppendixB.A_comm hs
  have hself := hs.A_self
  have e10 := hsym 1 0; have e20 := hsym 2 0; have e21 := hsym 2 1
  simp only [Fin.sum_univ_three, AppendixB.ww, hself, e10, e20, e21] at h2
  have g01 := hs.A_ge 0 1; have g02 := hs.A_ge 0 2; have g12 := hs.A_ge 1 2
  have hdeg : ∀ i, ∃ j, hs.A i j ≠ 0 := fun i => by
    by_contra hcon
    push Not at hcon
    have h3 := AppendixB.deg_pos hs hW le_rfl i
    have h4 : AppendixB.deg hs i = 0 := by
      unfold AppendixB.deg
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _; simp [hcon j]
    omega
  have d0 : hs.A 0 1 ≠ 0 ∨ hs.A 0 2 ≠ 0 := by
    obtain ⟨j, hj⟩ := hdeg 0
    fin_cases j
    · exact absurd (hself 0) hj
    · exact Or.inl hj
    · exact Or.inr hj
  have d1 : hs.A 0 1 ≠ 0 ∨ hs.A 1 2 ≠ 0 := by
    obtain ⟨j, hj⟩ := hdeg 1
    fin_cases j
    · exact Or.inl (by rw [← e10]; exact hj)
    · exact absurd (hself 1) hj
    · exact Or.inr hj
  have d2 : hs.A 0 2 ≠ 0 ∨ hs.A 1 2 ≠ 0 := by
    obtain ⟨j, hj⟩ := hdeg 2
    fin_cases j
    · exact Or.inl (by rw [← e20]; exact hj)
    · exact Or.inr (by rw [← e21]; exact hj)
    · exact absurd (hself 2) hj
  have val : ∀ i j, i ≠ j → ⟪α i, α j⟫ = -(hs.A i j / 2) := fun i j hij => by rw [hs.A_ne hij]; ring
  -- the three possible positions of the middle node
  have fin : ∀ σ : Equiv.Perm (Fin 3), hs.A (σ 0) (σ 1) = 1 → hs.A (σ 1) (σ 2) = 1 → hs.A (σ 0) (σ 2) = 0 →
      ∃ (β : Basis (Fin 3) ℝ E3) (r : Fin 3 → W), (∀ i, ‖β i‖ = 1) ∧ (∀ i, NCCount.IsReflIn (β i) (r i).1) ∧ Subgroup.closure (Set.range r) = ⊤ ∧
      ⟪β 0, β 1⟫ = -(1 / 2) ∧ ⟪β 1, β 2⟫ = -(1 / 2) ∧ ⟪β 0, β 2⟫ = 0 := fun σ a1 a2 a3 => by
    refine ⟨α.reindex σ.symm, s ∘ σ, fun i => ?_, fun i => ?_, ?_, ?_, ?_, ?_⟩
    · simp [hs.unit]
    · simpa using hs.refl (σ i)
    · rw [σ.surjective.range_comp]; exact hs.gen
    · simp only [Basis.reindex_apply, Equiv.symm_symm]; rw [val _ _ (σ.injective.ne (by decide)), a1]
    · simp only [Basis.reindex_apply, Equiv.symm_symm]; rw [val _ _ (σ.injective.ne (by decide)), a2]
    · simp only [Basis.reindex_apply, Equiv.symm_symm]; rw [val _ _ (σ.injective.ne (by decide)), a3]; simp
  rcases g01 with g01 | g01 <;> rcases g02 with g02 | g02 <;> rcases g12 with g12 | g12
  · exact absurd g01 (by tauto)
  · exact absurd g01 (by tauto)
  · exact absurd g01 (by tauto)
  · -- middle node 2
    refine fin (Equiv.swap 1 2) ?_ ?_ ?_
    · change hs.A 0 2 = 1; rw [g01] at h2; nlinarith
    · change hs.A 2 1 = 1; rw [e21]; rw [g01] at h2; nlinarith
    · change hs.A 0 1 = 0; exact g01
  · exact absurd g02 (by tauto)
  · -- middle node 1
    refine fin 1 ?_ ?_ ?_
    · change hs.A 0 1 = 1; rw [g02] at h2; nlinarith
    · change hs.A 1 2 = 1; rw [g02] at h2; nlinarith
    · change hs.A 0 2 = 0; exact g02
  · -- middle node 0
    refine fin (Equiv.swap 0 1) ?_ ?_ ?_
    · change hs.A 1 0 = 1; rw [e10]; rw [g12] at h2; nlinarith
    · change hs.A 0 2 = 1; rw [g12] at h2; nlinarith
    · change hs.A 1 2 = 0; exact g12
  · exfalso; nlinarith

/-- two groups of rank 3 and order 24 are conjugate by an isometry -/
theorem conjugate {W W' : Subgroup (E3 ≃ₗᵢ[ℝ] E3)} {c : W} {c' : W'} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (h24 : Nat.card W = 24)
    (hW' : NCCount.IsFinIrrRefl W') (hc' : NCCount.IsCoxeterElt W' c') (h24' : Nat.card W' = 24) :
    ∃ φ : E3 ≃ₗᵢ[ℝ] E3, W' = W.map (MulAut.conj φ).toMonoidHom := by
  obtain ⟨β, r, u1, u2, u3, a1, a2, a3⟩ := diagram hW hc h24
  obtain ⟨β', r', u1', u2', u3', a1', a2', a3'⟩ := diagram hW' hc' h24'
  have hG : ∀ i j, ⟪β' i, β' j⟫ = ⟪β i, β j⟫ := by
    have n1 : ∀ i, ⟪β i, β i⟫ = 1 := fun i => by rw [real_inner_self_eq_norm_sq, u1]; norm_num
    have n2 : ∀ i, ⟪β' i, β' i⟫ = 1 := fun i => by rw [real_inner_self_eq_norm_sq, u1']; norm_num
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [n1, n2]
    · rw [a1, a1']
    · rw [a3, a3']
    · rw [real_inner_comm, a1', real_inner_comm, a1]
    · rw [n1, n2]
    · rw [a2, a2']
    · rw [real_inner_comm, a3', real_inner_comm, a3]
    · rw [real_inner_comm, a2', real_inner_comm, a2]
    · rw [n1, n2]
  let φ0 : E3 ≃ₗ[ℝ] E3 := β.equiv β' (Equiv.refl _)
  have h0 : ∀ i, φ0 (β i) = β' i := fun i => by simp [φ0]
  have hφ : ∀ x y, ⟪φ0 x, φ0 y⟫ = ⟪x, y⟫ := fun x y => by
    rw [← β.sum_repr x, ← β.sum_repr y]
    simp only [map_sum, map_smul, h0, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, hG]
  let φ : E3 ≃ₗᵢ[ℝ] E3 := φ0.isometryOfInner hφ
  have h1 : ∀ i, φ (β i) = β' i := h0
  have h2 : ∀ i, (MulAut.conj φ) (r i).1 = (r' i).1 := fun i => by
    refine LinearIsometryEquiv.ext fun x => ?_
    change φ ((r i).1 (φ.symm x)) = (r' i).1 x
    rw [(u2 i).2, (u2' i).2, map_sub, map_smul, h1, φ.apply_symm_apply, hG]
    have h3 : ⟪β i, φ.symm x⟫ = ⟪β' i, x⟫ := by
      rw [← h1, ← φ.inner_map_map (β i), φ.apply_symm_apply]
    rw [h3]
  have gen : ∀ {V : Subgroup (E3 ≃ₗᵢ[ℝ] E3)} {q : Fin 3 → V}, Subgroup.closure (Set.range q) = ⊤ → V = Subgroup.closure (Set.range fun i => (q i).1) := fun {V q} hq => by
    have h3 := congrArg (Subgroup.map V.subtype) hq
    rw [MonoidHom.map_closure, ← MonoidHom.range_eq_map, Subgroup.range_subtype, ← Set.range_comp] at h3
    exact h3.symm
  refine ⟨φ, ?_⟩
  rw [gen u3', gen u3, MonoidHom.map_closure, ← Set.range_comp]
  exact congrArg _ (congrArg _ (funext fun i => (h2 i).symm))

/-! ## After Theorem 1.2: `S_4` is the only group of rank 3 and order 24 -/
theorem s_four_unique {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (h24 : Nat.card W = 24) :
    (∃ φ : E3 ≃ₗᵢ[ℝ] E3, W = PARKSTRONG.W4.map (MulAut.conj φ).toMonoidHom) ∧ Nonempty (W ≃* Equiv.Perm (Fin 4)) := by
  have h4 : Nat.card PARKSTRONG.W4 = 24 := by rw [← Nat.card_congr PARKSTRONG.e4.toEquiv, Nat.card_perm, Nat.card_fin]; rfl
  obtain ⟨φ, hφ⟩ := conjugate PARKSTRONG.finIrr PARKSTRONG.isCox h4 hW hc h24
  refine ⟨⟨φ, hφ⟩, ⟨?_⟩⟩
  exact ((PARKSTRONG.e4.trans (PARKSTRONG.W4.equivMapOfInjective _ (MulAut.conj φ).injective)).trans (MulEquiv.subgroupCongr hφ.symm)).symm

/-- the same without the assumption on the Coxeter element -/
theorem s_four_only (hW : NCCount.IsFinIrrRefl W) (h24 : Nat.card W = 24) :
    (∃ φ : E3 ≃ₗᵢ[ℝ] E3, W = PARKSTRONG.W4.map (MulAut.conj φ).toMonoidHom) ∧ Nonempty (W ≃* Equiv.Perm (Fin 4)) := by
  have := hW.fin
  have := Fintype.ofFinite W
  obtain ⟨-, ⟨c, hc⟩, -⟩ := TextRecord.record_exists hW (TextRecord.ne_bot hW (by omega))
  exact s_four_unique hW hc h24

end StrongParking.TextSFour
