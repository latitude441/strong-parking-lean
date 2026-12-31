/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Statements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Place: Section 8.3, the text after Corollary 8.9.

=== PRINTED TEXT
Indeed, for any other subgroup $H$ of $W_v$ we replace $H$ by the group of all elements of $W$ that fix $V^H$ pointwise. This is an isotropy group with the same fixed space, so it fixes the same elements of the fibre.

=== HAND PROOF
Let E = V^H and let H' be the set of the g in W that fix E pointwise. Then H is in H', so V^{H'} is in E, and E is in V^{H'} by the definition of H'. For g in W not in H' the space of the x in E with g x = x is a proper subspace of E. These are finitely many, and a vector space over an infinite field is not a finite union of proper subspaces. So there is x in E that no g outside H' fixes. Each g in H' fixes x, as x is in E. So H' is the stabilizer of x.

=== STATEMENTS
* generic_point : G a finite set, A a family of linear maps of E (over an infinite field) indexed by G, S a subset of G. There is x in E that all A(u), u in S, fix, and such that for each g in G: A(g) x = x if and only if A(g) fixes each y that all A(u), u in S, fix.
* isotropy_group : G a finite group, rho a representation of G on E over an infinite field (for the paper: the field R or C), H a subgroup. There is x in E such that the stabilizer G_x is the set of the g that fix E^H pointwise, H is in G_x, and a vector y is fixed by H if and only if it is fixed by G_x.
* isotropy_matrix : the same for a finite subgroup W of GL_n(C) and its action on C^n.

Differences. The last words of the printed text (the same elements of the fibre) are GapBurnside.same_fixed.
No published theorem is a hypothesis.
The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed text.
* isotropy_group, isotropy_matrix : each is WEAKER than the text: that the two groups fix the same elements of the fibre is not in it. GapBurnside.same_fixed (module FibresAsInducedSets) has this; together they are STRONGER than the text.
-/

set_option autoImplicit false

open Matrix
open ComplexParking (mat)

namespace StrongParking.GapIsotropy

/-- a point of the common fixed space that is fixed only by the maps that fix the whole space -/
theorem generic_point {K E G : Type*} [Field K] [Infinite K] [AddCommGroup E] [Module K E] [Finite G] (A : G → E →ₗ[K] E) (S : Set G) :
    ∃ x : E, (∀ u ∈ S, A u x = x) ∧ ∀ g, A g x = x ↔ ∀ y, (∀ u ∈ S, A u y = y) → A g y = y := by
  classical
  have := Fintype.ofFinite G
  let F : Submodule K E := ⨅ u ∈ S, LinearMap.ker (A u - LinearMap.id)
  have hF : ∀ y, y ∈ F ↔ ∀ u ∈ S, A u y = y := fun y => by
    simp only [F, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  let P : G → Subspace K F := fun g => LinearMap.ker ((A g - LinearMap.id) ∘ₗ F.subtype)
  have hP : ∀ g (y : F), y ∈ P g ↔ A g y.1 = y.1 := fun g y => by
    simp only [P, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, Submodule.subtype_apply]
  have hs : (⊤ : Subspace K F) ∉ (Finset.univ.image P).filter (· ≠ ⊤) := by simp
  obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem _).1 (Subspace.biUnion_ne_univ_of_top_notMem hs)
  refine ⟨x.1, (hF _).1 x.2, fun g => ⟨fun h y hy => ?_, fun h => h _ ((hF _).1 x.2)⟩⟩
  by_contra h2
  refine hx (Set.mem_iUnion₂.2 ⟨P g, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), fun h3 => h2 ?_⟩, (hP g x).2 h⟩)
  exact (hP g ⟨y, (hF y).2 hy⟩).1 (by rw [h3]; trivial)

/-- **the elements that fix `E^H` pointwise are an isotropy group with the same fixed space.** -/
theorem isotropy_group {K E G : Type*} [Field K] [Infinite K] [AddCommGroup E] [Module K E] [Group G] [Finite G] (ρ : Representation K G E) (H : Subgroup G) :
    ∃ x : E, (∀ g, ρ g x = x ↔ ∀ y, (∀ u ∈ H, ρ u y = y) → ρ g y = y) ∧ (∀ u ∈ H, ρ u x = x) ∧
      ∀ y, (∀ u ∈ H, ρ u y = y) ↔ ∀ g, ρ g x = x → ρ g y = y := by
  obtain ⟨x, h1, h2⟩ := generic_point (fun g => ρ g) (H : Set G)
  exact ⟨x, h2, h1, fun y => ⟨fun h g hg => (h2 g).1 hg y h, fun h u hu => h u (h1 u hu)⟩⟩

/-- the same for a finite subgroup of `GL_n(ℂ)`. -/
theorem isotropy_matrix {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} [Finite W] (H : Subgroup W) :
    ∃ x : Fin n → ℂ, (∀ w : W, mat w *ᵥ x = x ↔ ∀ y, (∀ u ∈ H, mat u *ᵥ y = y) → mat w *ᵥ y = y) ∧ (∀ u ∈ H, mat u *ᵥ x = x) ∧
      ∀ y, (∀ u ∈ H, mat u *ᵥ y = y) ↔ ∀ w : W, mat w *ᵥ x = x → mat w *ᵥ y = y := by
  obtain ⟨x, h1, h2⟩ := generic_point (fun w : W => (mat w).mulVecLin) (H : Set W)
  simp only [Matrix.mulVecLin_apply] at h1 h2
  exact ⟨x, h2, h1, fun y => ⟨fun h g hg => (h2 g).1 hg y h, fun h u hu => h u (h1 u hu)⟩⟩

end StrongParking.GapIsotropy
