/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.TextRecord

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Place: the paper "The Strong Parking Conjecture for reflection groups".

=== PRINTED TEXT
(a) Appendix B.2: "So the Coxeter diagram is a tree. It has a colouring in black and white such that neighbours have different colours."
(b) Appendix B.2: "There are $n-1$ edges".
(c) Appendix B.4: "The Coxeter diagram is a tree with $n \ge 3$ nodes".
(d) Section 10, the proof of Proposition 10.9, to which (a) refers: "The diagram is connected by irreducibility and has no circuit."

=== HAND PROOF
Let a_ij = 2 (alpha_i, alpha_j) for the unit simple roots. For i not j, a_ij = -2 cos(pi/m_ij). So a_ij = 0 if m_ij = 2, and a_ij <= -1 if m_ij >= 3. Connected: the nodes that can be reached from i are a set that is closed under neighbours; W is irreducible, so this is the set of all nodes. Number of edges: the sum of all simple roots is not 0, so 0 < 2 |sum alpha_i|^2 = 2n + (sum of a_ij over the ordered pairs i not j) <= 2n - 2E, where E is the number of the edges. So E < n. A connected graph with n nodes has at least n - 1 edges, so E = n - 1, and a connected graph with n - 1 edges is a tree. A tree has a colouring with two colours: take the parity of the distance from one node.
This proof uses one sum over all nodes. The paper uses the sum over the nodes of a circuit.

=== STATEMENTS
* diagram s : the graph on the numbers 1, .., n of the simple reflections in which i and j are neighbours if i is not j and the order m_ij of s_i s_j is at least 3.
* diagram_tree : W is a finite irreducible real reflection group with the unit simple roots alpha and the simple reflections s (NCL.Sys). The graph is a tree (connected and without circuits, SimpleGraph.IsTree). i and j are neighbours if and only if i is not j and (alpha_i, alpha_j) is not 0. The number of the edges plus 1 is n. There is a set of black nodes such that of two neighbours exactly one is black.

Differences. (1) The rank n is any. (2) The end node of (c) is the theorem TextEndNode.end_node_exists; it is not stated again. (3) That the product of the black and the white reflections is a Coxeter element is not stated.

No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed sentence.
* diagram_tree : SAME for (a), (b) and (d). WEAKER for the text of Section B.4. Missing: for n >= 3 the diagram has an end node, and the diagram without the end node is connected. TextEndNode.end_node_exists states the first part. without_end in the module TextBlackWhite states the second part.
-/

set_option autoImplicit false

namespace StrongParking.TextDiagram

open Module Matrix
open scoped RealInnerProductSpace

variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))}
variable {α : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {s : Fin n → W}

/-- the Coxeter diagram of the simple reflections `s`: the nodes are the numbers of the simple reflections, and `i`, `j` are neighbours if `i ≠ j` and the order `m_ij` of `s_i s_j` is at least 3 -/
def diagram (s : Fin n → W) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ 3 ≤ orderOf (s i * s j)
  symm := ⟨fun i j h => ⟨h.1.symm, by
    have h1 : SemiconjBy (s j) (s i * s j) (s j * s i) := by
      change s j * (s i * s j) = s j * s i * s j
      rw [mul_assoc]
    rw [← h1.orderOf_eq]; exact h.2⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

theorem adj_iff [Finite W] (h : NCL.Sys W α s) (i j : Fin n) : (diagram s).Adj i j ↔ h.A i j ≠ 0 := by
  by_cases hij : i = j
  · subst hij; simp [h.A_self]
  change i ≠ j ∧ _ ↔ _
  rw [h.A_ne hij, h.gram i j hij]
  have h1 : 0 < orderOf (s i * s j) := orderOf_pos _
  have h2 : orderOf (s i * s j) ≠ 1 := fun h' => h.ne hij (orderOf_eq_one_iff.mp h')
  constructor
  · rintro ⟨-, h3⟩
    have h4 : (3 : ℝ) ≤ orderOf (s i * s j) := by exact_mod_cast h3
    have h5 : 0 < Real.cos (Real.pi / orderOf (s i * s j)) := by
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
      · have : 0 ≤ Real.pi / orderOf (s i * s j) := by positivity
        linarith [Real.pi_pos]
      · rw [div_lt_div_iff_of_pos_left Real.pi_pos (by linarith) two_pos]; linarith
    intro h6; linarith
  · intro h3
    refine ⟨hij, ?_⟩
    by_contra h4
    have h5 : orderOf (s i * s j) = 2 := by omega
    rw [h5] at h3
    simp at h3

theorem connected [Finite W] (h : NCL.Sys W α s) (hW : NCCount.IsFinIrrRefl W) : (diagram s).Connected := by
  have hn : 0 < n := HXP6R95Aux.n_pos hW
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨fun i j => ?_⟩
  have h1 := h.A_irr hW {k | (diagram s).Reachable i k} ⟨i, SimpleGraph.Reachable.refl i⟩ fun k hk l hl =>
    SimpleGraph.Reachable.trans hk ((adj_iff h k l).mpr hl).reachable
  exact (h1 ▸ Set.mem_univ j : j ∈ {k | (diagram s).Reachable i k})

/-- the sum of all simple roots has a positive square, so there are fewer than `n` edges -/
theorem few_edges [Finite W] (h : NCL.Sys W α s) (hW : NCCount.IsFinIrrRefl W) : Nat.card (diagram s).edgeSet < n := by
  classical
  have hn : 0 < n := HXP6R95Aux.n_pos hW
  have h0 : ∑ i, (1 : ℝ) • α i ≠ 0 := fun h0 => by
    have h2 := Fintype.linearIndependent_iff.mp α.linearIndependent (fun _ => 1) h0 ⟨0, hn⟩
    exact one_ne_zero h2
  have h1 := h.quad fun _ => 1
  have h2 : 0 < ‖∑ i, (1 : ℝ) • α i‖ ^ 2 := by positivity
  have h3 : ∑ i, ((diagram s).degree i : ℝ) ≤ ∑ i, ∑ j, h.A i j := Finset.sum_le_sum fun i _ => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hij : (diagram s).Adj i j
    · rw [ite_eq_left hij, Nat.cast_one]
      exact (h.A_ge i j).resolve_left ((adj_iff h i j).mp hij)
    · rw [ite_eq_right hij, Nat.cast_zero]; exact h.A_nonneg i j
  have h4 : ∑ i, ((diagram s).degree i : ℝ) = 2 * ((diagram s).edgeFinset.card : ℝ) := by
    exact_mod_cast (diagram s).sum_degrees_eq_twice_card_edges
  have h5 : (fun _ : Fin n => (1 : ℝ)) ⬝ᵥ (fun _ => 1) = n := by simp [dotProduct]
  have h6 : (fun _ : Fin n => (1 : ℝ)) ⬝ᵥ (h.A *ᵥ fun _ => 1) = ∑ i, ∑ j, h.A i j := by simp [dotProduct, mulVec]
  rw [h5, h6] at h1
  have h7 : ((diagram s).edgeFinset.card : ℝ) < n := by linarith
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  exact_mod_cast h7

/-- **Appendix B.2 and B.4**: the Coxeter diagram is a tree. -/
theorem diagram_tree (hW : NCCount.IsFinIrrRefl W) (h : NCL.Sys W α s) :
    (diagram s).IsTree ∧
    (∀ i j, (diagram s).Adj i j ↔ i ≠ j ∧ ⟪α i, α j⟫ ≠ 0) ∧
    Nat.card (diagram s).edgeSet + 1 = n ∧
    ∃ black : Fin n → Prop, ∀ i j, (diagram s).Adj i j → (black i ↔ ¬ black j) := by
  have := hW.fin
  have h1 := connected h hW
  have h2 := h1.card_vert_le_card_edgeSet_add_one
  have h3 := few_edges h hW
  have h4 : Nat.card (Fin n) = n := by simp
  have h5 : Nat.card (diagram s).edgeSet + 1 = n := by omega
  have hT : (diagram s).IsTree := SimpleGraph.isTree_iff_connected_and_card.mpr ⟨h1, by rw [h4]; exact h5⟩
  refine ⟨hT, fun i j => ?_, h5, ?_⟩
  · rw [adj_iff h]
    by_cases hij : i = j
    · subst hij; simp [h.A_self]
    · rw [h.A_ne hij]; simp [hij]
  · obtain ⟨C⟩ := hT.isBipartite
    refine ⟨fun i => C i = 0, fun i j hij => ?_⟩
    have := C.valid hij
    omega

end StrongParking.TextDiagram
