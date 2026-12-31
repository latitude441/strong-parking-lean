/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.TextDiagram
public import StrongParking.Remarks.TextEndNode

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Place: the paper "The Strong Parking Conjecture for reflection groups".

=== PRINTED TEXT
(a) Appendix B.2: "So the Coxeter diagram is a tree. It has a colouring in black and white such that neighbours have different colours. The product $c$ of all black reflections and all white reflections is a Coxeter element."
(b) Appendix B.4: "The Coxeter diagram is a tree with $n \ge 3$ nodes, so it has an end node, that is, a node with only one neighbour." [...] "The diagram without the end node is connected, so $S = v^\perp$."

=== HAND PROOF
any_order. A list of all nodes without repetition is a permutation of the nodes. The simple roots and the simple reflections in this order are again a simple system. So the product of the simple reflections in this order is a Coxeter element.
black_white. All black nodes in any order, and then all white nodes in any order, are such a list, so the product is a Coxeter element. Two different nodes of the same colour are not neighbours. So the order of s_i s_j is less than 3, and it is not 1, so it is 2, and s_i, s_j commute. So the product of the black reflections does not depend on their order, and the same holds for the white ones.
without_end. The diagram is connected. A path between two nodes that are not a does not use a, if a has only one neighbour: it would go to a and come back through the same neighbour. So the diagram without a is connected.

=== STATEMENTS
W is a finite irreducible real reflection group with the unit simple roots alpha_i and the simple reflections s_i (NCL.Sys). diagram s is the Coxeter diagram: i and j are neighbours if i is not j and s_i s_j has an order >= 3 (TextDiagram).
* black_white : `black` is any set of nodes such that of two neighbours exactly one is black; B is a list of all black nodes and B' a list of all white nodes, both without repetition. (1) (product of the s_i, i in B) (product of the s_i, i in B') is a Coxeter element of W. (2) s_i and s_j commute if i and j have the same colour. (3) For all other such lists the product is the same element.
* without_end : if the node a has exactly one neighbour, then the diagram on the nodes other than a is connected.

Differences. (1) (2) and (3) of black_white are added; they say why "the product of all black reflections" needs no order. (2) That the diagram is a tree and that a colouring exists is TextDiagram.diagram_tree; that an end node exists for n >= 3 is TextEndNode.end_node_exists. without_end has no condition on n.

No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the printed sentence.
* black_white : STRONGER: every rank (the paper has n >= 3), every colouring in which neighbours have different colours, and also the independence of the order. That the diagram is a tree and has such a colouring is TextDiagram.diagram_tree.
* without_end : STRONGER: any node with exactly one neighbour, in every rank. That an end node exists for n >= 3 is TextEndNode.end_node_exists.
-/

set_option autoImplicit false

namespace StrongParking.TextDiagram

open Module Matrix
open scoped RealInnerProductSpace

variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))}
variable {α : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {s : Fin n → W}

/-- the product of all simple reflections, in any order, is a Coxeter element -/
theorem any_order (h : NCL.Sys W α s) {l : List (Fin n)} (h1 : l.Nodup) (h2 : ∀ i, i ∈ l) : NCCount.IsCoxeterElt W (l.map s).prod := by
  have hn : l.length = n := by
    have := Fintype.card_congr (h1.getEquivOfForallMemList l h2)
    simpa using this
  let σ : Fin n ≃ Fin n := (finCongr hn.symm).trans (h1.getEquivOfForallMemList l h2)
  have hσ : ∀ i : Fin n, σ i = l[(i : ℕ)]'(by omega) := fun i => rfl
  have hS : NCL.Sys W (α.reindex σ.symm) (s ∘ σ) := by
    refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_, ?_⟩
    · simpa using h.unit (σ i)
    · simpa using h.refl (σ i)
    · simpa using h.gram (σ i) (σ j) (σ.injective.ne hij)
    · rw [σ.surjective.range_comp]; exact h.gen
  obtain ⟨c, hc, e⟩ := TextEndNode.sys_cox hS
  have h3 : l.map s = List.ofFn (s ∘ σ) := by
    refine List.ext_getElem (by simp [hn]) fun i h4 h5 => ?_
    simp [hσ]
  rw [h3, ← e]; exact hc

/-- **Appendix B.2**: for a colouring of the diagram in black and white in which neighbours have different colours, the product of all black reflections and all white reflections is a Coxeter element; the order of the black reflections among themselves, and of the white ones, does not matter. -/
theorem black_white (hW : NCCount.IsFinIrrRefl W) (h : NCL.Sys W α s) {black : Fin n → Prop} (hb : ∀ i j, (diagram s).Adj i j → (black i ↔ ¬ black j))
    {B B' : List (Fin n)} (h1 : B.Nodup) (h2 : ∀ i, i ∈ B ↔ black i) (h3 : B'.Nodup) (h4 : ∀ i, i ∈ B' ↔ ¬ black i) :
    NCCount.IsCoxeterElt W ((B.map s).prod * (B'.map s).prod) ∧
    (∀ i j, (black i ↔ black j) → s i * s j = s j * s i) ∧
    ∀ D D' : List (Fin n), D.Nodup → (∀ i, i ∈ D ↔ black i) → D'.Nodup → (∀ i, i ∈ D' ↔ ¬ black i) → (D.map s).prod * (D'.map s).prod = (B.map s).prod * (B'.map s).prod := by
  have := hW.fin
  have hcom : ∀ i j, (black i ↔ black j) → s i * s j = s j * s i := fun i j hij => by
    by_cases e : i = j
    · rw [e]
    have h5 : ¬ (diagram s).Adj i j := fun h6 => by have := hb i j h6; tauto
    have h6 : orderOf (s i * s j) < 3 := by
      by_contra h7; exact h5 ⟨e, by omega⟩
    have h7 : 0 < orderOf (s i * s j) := orderOf_pos _
    have h8 : orderOf (s i * s j) ≠ 1 := fun h' => h.ne e (orderOf_eq_one_iff.mp h')
    have h9 : (s i * s j) ^ 2 = 1 := by rw [← show orderOf (s i * s j) = 2 by omega]; exact pow_orderOf_eq_one _
    calc s i * s j = (s i * s j)⁻¹ := by rw [eq_inv_iff_mul_eq_one, ← sq]; exact h9
      _ = s j * s i := by rw [_root_.mul_inv_rev, inv_eq_of_mul_eq_one_left (h.sq i), inv_eq_of_mul_eq_one_left (h.sq j)]
  have hperm : ∀ (P : Fin n → Prop), (∀ i j, P i → P j → s i * s j = s j * s i) → ∀ L L' : List (Fin n), L.Nodup → L'.Nodup → (∀ i, i ∈ L ↔ P i) → (∀ i, i ∈ L' ↔ P i) →
      (L.map s).prod = (L'.map s).prod := fun P hP L L' a1 a2 a3 a4 => by
    have h5 : L.Perm L' := (List.perm_ext_iff_of_nodup a1 a2).mpr fun i => (a3 i).trans (a4 i).symm
    refine (h5.map s).prod_eq' ?_
    rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun {i j} hi hj _ => hP i j ((a3 i).mp hi) ((a3 j).mp hj)) (List.pairwise_of_forall (R := fun _ _ => True) fun _ _ => trivial)
  refine ⟨?_, hcom, fun D D' a1 a2 a3 a4 => ?_⟩
  · have h5 : (B ++ B').Nodup := List.nodup_append'.mpr ⟨h1, h3, fun i hi hi' => (h4 i).mp hi' ((h2 i).mp hi)⟩
    have h6 := any_order h h5 fun i => by
      rw [List.mem_append, h2, h4]; exact em _
    rwa [List.map_append, List.prod_append] at h6
  · rw [hperm black (fun i j hi hj => hcom i j (iff_of_true hi hj)) D B a1 h1 a2 h2,
      hperm (fun i => ¬ black i) (fun i j hi hj => hcom i j (iff_of_false hi hj)) D' B' a3 h3 a4 h4]

/-- **Appendix B.4**: the diagram without an end node (a node with only one neighbour) is connected. -/
theorem without_end (hW : NCCount.IsFinIrrRefl W) (h : NCL.Sys W α s) {a : Fin n} (ha : ∃! t, (diagram s).Adj a t) :
    ((diagram s).induce {i | i ≠ a}).Connected := by
  classical
  have := hW.fin
  have h1 : (diagram s).degree a = 1 := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr ha
  exact (connected h hW).induce_compl_singleton_of_degree_eq_one h1

end StrongParking.TextDiagram
