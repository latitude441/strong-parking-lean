/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.TextFacts

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Place: the paper "The Strong Parking Conjecture for reflection groups".

=== HAND PROOF
end_node_exists. The diagram of W is a tree with n >= 3 nodes, so it has a node a with only one neighbour t. The vector of the basis dual to the simple roots that belongs to a is orthogonal to the other simple roots; we divide it by its length.

scalars_exist. The reflections of the other nodes fix v and generate a group P. T(v) is fixed by P. The other simple roots are a basis of the orthogonal space of v, so T(v) is orthogonal to this space, and T(v) = lambda v. dT(v) commutes with P. The reflection of a node i, i not a, changes the sign of alpha_i, so it changes the sign of dT(v) alpha_i, and this vector is a multiple of alpha_i. For neighbours i and j the two factors are equal. The diagram without a is connected, so all factors are one number mu.

scalars_linear. Let u be the simple root of the neighbour of a, so (v,u) = 0 and (u,u) = 1. As (v,v) = 1, lambda = (v, T(v)) and mu = (u, dT(v)u). Both are linear in T.

=== PRINTED TEXT
(a) Section 1.7: "Let $v \ne 0$ be a real vector that is orthogonal to all simple roots except the one of an end node of the Coxeter diagram. For every equivariant map $T$ the vector $T(v)$ is a multiple $\lambda v$ of $v$, and $dT(v)$ is a scalar $\mu$ on the orthogonal complement of $v$."
(b) Section 1.7: "The numbers $\lambda$ and $\mu$ depend linearly on $T$."
(c) Section B.4: "The Coxeter diagram is a tree with $n \ge 3$ nodes, so it has an end node, that is, a node with only one neighbour. We fix an end node and a vector $v \in V_\R$ with $(v,v) = 1$ that is orthogonal to the simple roots of the other nodes. These simple roots are a basis of the orthogonal complement $v^\perp \subset V$."
(d) Section B.4: "Let $T \colon V \to V$ be homogeneous and equivariant, of any degree. Then $T(v)$ is fixed by $P$, so $T(v) = \lambda v$. The endomorphism $dT(v)$ commutes with $P$, and $v^\perp$ is irreducible and not trivial. So $dT(v)$ maps $v^\perp$ to itself, and it is a scalar $\mu$ there by Schur's lemma."

=== STATEMENTS
* EndNode W alpha s a t v : W is a finite irreducible reflection group with the unit simple roots alpha and the simple reflections s (NCL.Sys); a has at most the neighbour t; v is real, (v,v) = 1, and v is orthogonal to the simple roots of the other nodes.
* scalars_exist : (a), (d). For each equivariant polynomial map T there are lambda and mu with T(v) = lambda v and dT(v)u = mu u for every complex u with (v,u) = 0.
* scalars_linear : (b). There are two linear forms L and M on the space of the polynomial maps such that, for each equivariant T, L(T) and M(T) are such numbers, and they are the only ones.
* end_node_exists : (c). For n >= 3 and each simple system there are an end node a and such a vector v.

Differences. (1) T need not be homogeneous. (2) v has the length 1, as in Appendix B; the text of Section 1.7 has any v not 0. (3) No data record is assumed: the proofs take it from PARKRANGE.get_dat.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed sentence.
* scalars_exist : SAME.
* scalars_linear : SAME.
* end_node_exists : SAME. The clause "the diagram is a tree" is not stated here; it is TextDiagram.diagram_tree.
-/

namespace StrongParking.TextEndNode

open MvPolynomial Module Matrix
open ComplexParking HXP6R95Aux P6R95
open scoped RealInnerProductSpace

variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))}
variable {α : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {s : Fin n → W} {a t : Fin n} {v : EuclideanSpace ℝ (Fin n)}

/-- the complex vector of a real vector -/
noncomputable def cv (v : EuclideanSpace ℝ (Fin n)) : Fin n → ℂ := fun i => ((v i : ℝ) : ℂ)

/-- an end node: `W` is a finite irreducible reflection group with the unit simple roots `α` and the simple reflections `s`; the node `a` has only the neighbour `t`;
the real vector `v` has `(v, v) = 1` and is orthogonal to the simple roots of the nodes other than `a` -/
structure EndNode (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (α : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (s : Fin n → W) (a t : Fin n) (v : EuclideanSpace ℝ (Fin n)) : Prop where
  group : NCCount.IsFinIrrRefl W
  roots : NCL.Sys W α s
  ne : a ≠ t
  only : ∀ j, j ≠ a → j ≠ t → ⟪α a, α j⟫ = 0
  norm : ⟪v, v⟫ = 1
  orth : ∀ j, j ≠ a → ⟪α j, v⟫ = 0

/-- the polynomial map `T` commutes with `W` -/
def Equivar (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (T : Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ (w : W) (x : Fin n → ℂ), (fun i => eval (NCL.cmat w.1 *ᵥ x) (T i)) = NCL.cmat w.1 *ᵥ fun i => eval x (T i)

/-- the polynomial `p` is invariant -/
def Invt (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (p : MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ (w : W) (x : Fin n → ℂ), eval (NCL.cmat w.1 *ᵥ x) p = eval x p

/-- `T(x) = l x`, and `dT(x)` is the scalar `m` on the orthogonal space of `x` -/
def Scalars (x : Fin n → ℂ) (T : Fin n → MvPolynomial (Fin n) ℂ) (l m : ℂ) : Prop :=
  (fun i => eval x (T i)) = l • x ∧ ∀ u : Fin n → ℂ, x ⬝ᵥ u = 0 → Printed.dT T x *ᵥ u = m • u

theorem de_eq (T : Fin n → MvPolynomial (Fin n) ℂ) (x u : Fin n → ℂ) (j : Fin n) : (Printed.dT T x *ᵥ u) j = NCL.de x u (T j) := rfl

theorem scalars_line {x : Fin n → ℂ} {T : Fin n → MvPolynomial (Fin n) ℂ} {l m : ℂ} (h : Scalars x T l m) : AppendixB.Line x T (m - l) :=
  ⟨l, fun j => congrFun h.1 j, fun u hu j => by rw [← de_eq, h.2 u hu, sub_add_cancel]; rfl⟩

theorem line_scalars {x : Fin n → ℂ} {T : Fin n → MvPolynomial (Fin n) ℂ} {e : ℂ} (h : AppendixB.Line x T e) : ∃ l, Scalars x T l (e + l) := by
  obtain ⟨b, h1, h2⟩ := h
  exact ⟨b, funext h1, fun u hu => funext fun j => h2 u hu j⟩

/-- the element `s_1 ⋯ s_n` is a Coxeter element -/
theorem sys_cox (h : NCL.Sys W α s) : ∃ c : W, NCCount.IsCoxeterElt W c ∧ c = (List.ofFn s).prod := by
  refine ⟨_, ?_, rfl⟩
  have e : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  unfold NCCount.IsCoxeterElt
  rw [e]
  exact ⟨α, s, h.unit, h.refl, h.gram, h.gen, rfl⟩

/-- the vector of the end node is a multiple of the dual vector `x` of the library -/
theorem cv_oc (H : EndNode W α s a t v) : ∃ κ : ℂ, κ ≠ 0 ∧ cv v = κ • NRK2.oc α a := by
  have h1 : ∀ j, NCL.ac α j ⬝ᵥ cv v = ((⟪α j, v⟫ : ℝ) : ℂ) := fun j => by
    rw [NCL.inner_dot]; exact NCL.cr_dot _ _
  have h2 : cv v = ((⟪α a, v⟫ : ℝ) : ℂ) • NRK2.oc α a := by
    rw [← sub_eq_zero]
    refine NRK2.ac_sep (α := α) fun j => ?_
    rw [dotProduct_sub, dotProduct_smul, NRK2.ac_oc, h1]
    by_cases hj : j = a
    · subst hj; simp
    · rw [H.orth j hj, ite_eq_right hj]; simp
  refine ⟨_, fun h0 => ?_, h2⟩
  rw [h0, zero_smul] at h2
  have h3 : v = 0 := by
    ext i; have h4 := congrFun h2 i; exact Complex.ofReal_injective h4
  have := H.norm
  rw [h3, inner_zero_left] at this
  exact zero_ne_one this

theorem cv_one (H : EndNode W α s a t v) : cv v ⬝ᵥ cv v = 1 := by
  have h1 : cv v ⬝ᵥ cv v = ((⟪v, v⟫ : ℝ) : ℂ) := by rw [NCL.inner_dot]; exact NCL.cr_dot _ _
  rw [h1, H.norm]; simp

theorem vert_smul {W : Type} [Group W] [Fintype W] {D : NCL.Dat (Fin n) W} {x : Fin n → ℂ} (h : NRK2.Vert D x) {κ : ℂ} (hκ : κ ≠ 0) : NRK2.Vert D (κ • x) := by
  refine ⟨?_, fun y hy => ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact mul_ne_zero hκ (mul_ne_zero hκ h.1)
  · obtain ⟨b, hb⟩ := h.2 y fun w hw => hy w (by rw [map_smul, hw])
    exact ⟨b * κ⁻¹, by rw [hb, smul_smul, mul_assoc, inv_mul_cancel₀ hκ, mul_one]⟩

/-- the map `x ↦ T(κ x)` -/
noncomputable def dil (κ : ℂ) (T : Fin n → MvPolynomial (Fin n) ℂ) (j : Fin n) : MvPolynomial (Fin n) ℂ := aeval (fun i => C κ * X i) (T j)

theorem dil_eval (κ : ℂ) (T : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) (j : Fin n) : eval x (dil κ T j) = eval (κ • x) (T j) := by
  rw [dil, NCL.eval_aeval]
  exact congrArg (fun z => eval z (T j)) (funext fun i => by simp)

theorem dil_de (κ : ℂ) (T : Fin n → MvPolynomial (Fin n) ℂ) (x u : Fin n → ℂ) (j : Fin n) : NCL.de x u (dil κ T j) = κ * NCL.de (κ • x) u (T j) := by
  unfold NCL.de
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dil, NCBez.pderiv_aeval, map_sum, Finset.sum_eq_single k]
  · have h1 := dil_eval κ (fun _ => pderiv k (T j)) x j
    rw [dil] at h1
    rw [map_mul, h1, pderiv_C_mul, pderiv_X_self]
    simp only [mul_one, eval_C]; ring
  · intro i _ hi; rw [pderiv_C_mul, pderiv_X_of_ne hi]; simp
  · simp

/-- the two scalars exist for each equivariant polynomial map, and they are the only ones -/
theorem scalars_exist (H : EndNode W α s a t v) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : Equivar W T) : ∃ l m, Scalars (cv v) T l m := by
  have := H.group.fin
  have := Fintype.ofFinite W
  obtain ⟨c, hc, -⟩ := sys_cox H.roots
  obtain ⟨D, hDc, hρ, hh⟩ := PARKRANGE.get_dat H.group hc
  obtain ⟨κ, hκ, hv⟩ := cv_oc H
  have hE : AppendixB.Equi D (dil κ T) := fun w z => by
    simp only [dil_eval]
    rw [← map_smul, NRK2.act_cmat hρ, NRK2.act_cmat hρ]
    exact hT w _
  obtain ⟨e, b, h1, h2⟩ := AppendixB.line_exists H.roots H.group hρ H.ne H.only hE
  refine ⟨b * κ⁻¹, (e + b) * κ⁻¹, ?_, fun u hu => ?_⟩
  · funext j
    have h3 := h1 j
    rw [dil_eval, ← hv] at h3
    rw [h3, hv]
    simp only [Pi.smul_apply, smul_eq_mul]; field_simp
  · funext j
    have hu' : NRK2.oc α a ⬝ᵥ u = 0 := by
      rw [hv, smul_dotProduct, smul_eq_mul] at hu; exact (mul_eq_zero.mp hu).resolve_left hκ
    have h3 := h2 u hu' j
    rw [dil_de, ← hv, ← de_eq] at h3
    rw [Pi.smul_apply, smul_eq_mul, mul_right_comm, ← h3]; field_simp

/-- a vector `u ≠ 0` with `(v, u) = 0` and `(u, u) = 1`: the simple root of the neighbour -/
theorem root_perp (H : EndNode W α s a t v) : cv v ⬝ᵥ NCL.ac α t = 0 ∧ NCL.ac α t ⬝ᵥ NCL.ac α t = 1 := by
  obtain ⟨κ, hκ, hv⟩ := cv_oc H
  exact ⟨by rw [hv, smul_dotProduct, AppendixB.oc_ac, ite_eq_right H.ne.symm, smul_zero], NRK2.ac_self H.roots t⟩

/-! ## The two scalars depend linearly on `T` -/
theorem scalars_linear (H : EndNode W α s a t v) :
    ∃ L M : (Fin n → MvPolynomial (Fin n) ℂ) →ₗ[ℂ] ℂ, ∀ T, Equivar W T →
      Scalars (cv v) T (L T) (M T) ∧ ∀ l m, Scalars (cv v) T l m → l = L T ∧ m = M T := by
  obtain ⟨hu, huu⟩ := root_perp H
  set u := NCL.ac α t
  let L : (Fin n → MvPolynomial (Fin n) ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun T => cv v ⬝ᵥ fun i => eval (cv v) (T i)
      map_add' := fun T T' => by simp [dotProduct, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c T => by simp [dotProduct, smul_eval, Finset.mul_sum, mul_left_comm] }
  let M : (Fin n → MvPolynomial (Fin n) ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun T => u ⬝ᵥ (Printed.dT T (cv v) *ᵥ u)
      map_add' := fun T T' => by
        have : Printed.dT (T + T') (cv v) = Printed.dT T (cv v) + Printed.dT T' (cv v) := by ext i j; simp [Printed.dT]
        rw [this, add_mulVec, dotProduct_add]
      map_smul' := fun c T => by
        have : Printed.dT (c • T) (cv v) = c • Printed.dT T (cv v) := by ext i j; simp [Printed.dT, smul_eval]
        rw [this, smul_mulVec, dotProduct_smul]; rfl }
  have key : ∀ T l m, Scalars (cv v) T l m → l = L T ∧ m = M T := fun T l m h => by
    constructor
    · change l = cv v ⬝ᵥ fun i => eval (cv v) (T i)
      rw [h.1, dotProduct_smul, cv_one H, smul_eq_mul, mul_one]
    · change m = u ⬝ᵥ (Printed.dT T (cv v) *ᵥ u)
      rw [h.2 u hu, dotProduct_smul, huu, smul_eq_mul, mul_one]
  refine ⟨L, M, fun T hT => ⟨?_, key T⟩⟩
  obtain ⟨l, m, h⟩ := scalars_exist H hT
  obtain ⟨h1, h2⟩ := key T l m h
  rwa [← h1, ← h2]

/-- an end node exists for each `W` of rank at least three and each simple system -/
theorem end_node_exists (hW : NCCount.IsFinIrrRefl W) (hs : NCL.Sys W α s) (hn : 3 ≤ n) : ∃ a t v, EndNode W α s a t v := by
  obtain ⟨a, t, -, hat, -, -, hl⟩ := NRK2.leaf hs hW hn
  let x : EuclideanSpace ℝ (Fin n) := NRK2.om α a
  have hx : ∀ j, ⟪x, α j⟫ = if j = a then 1 else 0 := fun j => by
    have := NRK2.om_inner (α := α) a (α j)
    rw [this, α.repr_self, Finsupp.single_apply]
  have hx0 : x ≠ 0 := fun h => by have := hx a; rw [h, inner_zero_left] at this; simp at this
  have hx1 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
  refine ⟨a, t, ‖x‖⁻¹ • x, hW, hs, hat, hl, ?_, fun j hj => ?_⟩
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  · rw [real_inner_smul_right, real_inner_comm, hx, ite_eq_right hj, mul_zero]

end StrongParking.TextEndNode
