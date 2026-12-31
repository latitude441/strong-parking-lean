/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.FilteredDeformations

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Place: Proposition 11.7, with the value of N and the preserved zero set in the statement.

=== PRINTED TEXT, IN A LONGER FORM THAN IN THE PAPER
"Let R = C[y_1, ..., y_n] be graded by weights b_1, ..., b_n >= 1, and let F_1, ..., F_n in R be homogeneous of weights D_1, ..., D_n >= 1 with the only common zero 0. Then there are monomials u_1, ..., u_N, N = prod D_i / prod b_i, whose classes are a basis of R/(F_1, ..., F_n) and that have the following property. For every i let Q_i - F_i have only terms of weight less than D_i. Suppose that Q_1, ..., Q_n have N different common zeros. Let lambda in C be such that lambda^e = lambda^{D_i} for the weight e of every monomial of Q_i, for all i. Then lambda * y = (lambda^{b_1} y_1, ..., lambda^{b_n} y_n) maps the set of the common zeros to itself, and it fixes exactly sum_j lambda^{e_j} of them, where e_j is the weight of u_j."

=== HAND PROOF
Choose monomials u_j whose classes are a basis of R/(F). Their number is the dimension of R/(F), and this is prod D_i / prod b_i by the weighted Bezout theorem (Lemma 5.5). By induction on the weight each polynomial is modulo (Q) a combination of the u_j: a monomial of weight w is sum c_j u_j + sum a_i F_i, and F_i = Q_i - (Q_i - F_i), where a_i (Q_i - F_i) has only terms of weight less than w. So the u_j span the functions on the set Z of the zeros of Q. As |Z| = N, they are a basis. The condition on lambda gives Q_i(lambda * y) = lambda^{D_i} Q_i(y), so lambda * maps Z to Z. The operator f -> f(lambda * .) on the functions on Z is diagonal in this basis with the entries lambda^{e_j}, and it permutes the basis of the functions that are 1 at one point; its trace is the number of the fixed points.

=== STATEMENTS
* deformations_all : as printed. The weight of a monomial m is wt d m = sum_i m_i d_i, d for b; F is called T; N is given by the equation N prod d_i = prod D_l; the list of the monomials is u : Fin N -> exponents, linearly independent and spanning in the quotient; the hypothesis on the zeros is |{Q = 0}| = N.

Differences. The value of N is stated without a denominator (all b_i are at least 1).

No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed text.
* deformations_all : STRONGER: it has also the value of N and the preserved zero set.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace StrongParking.GapFiltered

open MvPolynomial Module Matrix
open ComplexParking
open Printed
open ComplexParking.WBez

variable {n : ℕ}

open NewFiltered (sc eval_mon eval_sc)

/-- **deformations of a graded complete intersection**: one list of `N = ∏ D / ∏ d` monomials counts, for each deformation `Q` with `N` zeros, the zeros that the scaling by `ω` fixes; the scaling maps the zeros to zeros -/
theorem deformations_all {d D : Fin n → ℕ} (hb : ∀ i, 1 ≤ d i) (hD : ∀ l, 1 ≤ D l) (T : Fin n → MvPolynomial (Fin n) ℂ) (hT : ∀ l, ∀ m ∈ (T l).support, wt d m = D l)
    (h0 : ∀ z : Fin n → ℂ, (∀ l, eval z (T l) = 0) → z = 0) :
    ∃ (N : ℕ) (u : Fin N → Fin n →₀ ℕ), N * ∏ i, d i = ∏ l, D l ∧
      LinearIndependent ℂ (fun x => qm (Ideal.span (Set.range T)) (monomial (u x) (1 : ℂ))) ∧ Submodule.span ℂ (Set.range fun x => qm (Ideal.span (Set.range T)) (monomial (u x) (1 : ℂ))) = ⊤ ∧
      ∀ Q : Fin n → MvPolynomial (Fin n) ℂ, (∀ l, ∀ m ∈ (T l - Q l).support, wt d m < D l) → {z | ∀ l, eval z (Q l) = 0}.ncard = N →
        ∀ ω : ℂ, (∀ l, ∀ m ∈ (Q l).support, ω ^ wt d m = ω ^ D l) →
          (∀ z, (∀ l, eval z (Q l) = 0) → ∀ l, eval (fun i => ω ^ d i * z i) (Q l) = 0) ∧
          ({z | (∀ l, eval z (Q l) = 0) ∧ ∀ i, ω ^ d i * z i = z i}.ncard : ℂ) = ∑ x, ω ^ wt d (u x) := by
  classical
  have hw : ∀ l, weightedHomogeneousComponent d (D l) (T l) = T l := fun l => by
    have h1 : IsWeightedHomogeneous d (T l) (D l) := fun m hm => by rw [wt_eq]; exact hT l m (mem_support_iff.mpr hm)
    exact h1.weightedHomogeneousComponent_same
  obtain ⟨hf, hdim⟩ := wbezout_dim hb hD T (fun l m hm => (hT l m hm).le) fun z hz => h0 z fun l => by have := hz l; rwa [hw] at this
  set J := Ideal.span (Set.range T) with hJ
  haveI : Module.Finite ℂ (MvPolynomial (Fin n) ℂ ⧸ J) := hf
  let t : Set (MvPolynomial (Fin n) ℂ ⧸ J) := Set.range fun u : Fin n →₀ ℕ => qm J (monomial u 1)
  have hts : Submodule.span ℂ t = ⊤ := by
    rw [eq_top_iff]; rintro y -
    obtain ⟨m, rfl⟩ := qm_surj J y
    rw [m.as_sum, map_sum]
    refine Submodule.sum_mem _ fun u _ => ?_
    have : (monomial u (m.coeff u) : MvPolynomial (Fin n) ℂ) = m.coeff u • monomial u 1 := by rw [smul_monomial, smul_eq_mul, mul_one]
    rw [this, map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)
  obtain ⟨b, hb1, hb2, hb3⟩ := exists_linearIndependent ℂ t
  have hbf : b.Finite := hb3.setFinite
  haveI : Fintype b := hbf.fintype
  have hcard : Fintype.card b = dm J := (Module.finrank_eq_card_basis (Basis.mk hb3 (by rw [Subtype.range_coe, hb2, hts]))).symm
  choose u hu using fun x : b => hb1 x.2
  let V : Submodule ℂ (MvPolynomial (Fin n) ℂ) := Submodule.span ℂ (Set.range fun x : b => monomial (u x) (1 : ℂ))
  have hVJ : ∀ g, ∃ v ∈ V, g - v ∈ J := by
    intro g
    have h1 : qm J g ∈ V.map (qm J) := by
      have : V.map (qm J) = ⊤ := by
        rw [Submodule.map_span, ← Set.range_comp, ← hts, ← hb2]
        congr 1; ext y; constructor
        · rintro ⟨x, rfl⟩; have := hu x; simp only [Function.comp] at this ⊢; rw [this]; exact x.2
        · intro hy; exact ⟨⟨y, hy⟩, hu ⟨y, hy⟩⟩
      rw [this]; trivial
    obtain ⟨v, hv, h2⟩ := h1
    exact ⟨v, hv, by rw [← qm_zero, map_sub, h2, sub_self]⟩
  have hub : ∀ x : b, qm J (monomial (u x) (1 : ℂ)) = (x : MvPolynomial (Fin n) ℂ ⧸ J) := hu
  let E := (Fintype.equivFin b).symm
  have hN : Fintype.card b * ∏ i, d i = ∏ l, D l := by rw [hcard, mul_comm]; exact hdim
  refine ⟨Fintype.card b, fun x => u (E x), hN, ?_, ?_, fun Q hQ hc ω hω => ⟨fun z hz l => ?_, ?_⟩⟩
  · have h1 : (fun x => qm J (monomial (u (E x)) (1 : ℂ))) = ((↑) : b → MvPolynomial (Fin n) ℂ ⧸ J) ∘ E := funext fun x => hub (E x)
    rw [h1]; exact hb3.comp _ E.injective
  · have h1 : (Set.range fun x => qm J (monomial (u (E x)) (1 : ℂ))) = b := by
      ext y; constructor
      · rintro ⟨x, rfl⟩; beta_reduce; rw [hub]; exact (E x).2
      · intro hy; exact ⟨E.symm ⟨y, hy⟩, by beta_reduce; rw [E.apply_symm_apply, hub]⟩
    rw [h1, hb2, hts]
  · exact (eval_sc (hω l) z).trans (by rw [hz l, mul_zero])
  replace hc := (congrArg (· * ∏ i, d i) hc).trans hN
  beta_reduce at hc
  rw [E.sum_comp fun x => ω ^ wt d (u x)]
  set I := Ideal.span (Set.range Q) with hI
  have hVs : ∀ (k : ℕ), ∀ v ∈ V, ∃ v1 ∈ V, ∃ v2, v = v1 + v2 ∧ (∀ m ∈ v1.support, wt d m ≤ k) ∧ ∀ m ∈ v2.support, k < wt d m := by
    intro k v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨x, rfl⟩ := hv
      have h3 : ∀ m ∈ (monomial (u x) (1 : ℂ) : MvPolynomial (Fin n) ℂ).support, m = u x := fun m hm => Finset.mem_singleton.mp (support_monomial_subset hm)
      by_cases h : wt d (u x) ≤ k
      · exact ⟨_, Submodule.subset_span ⟨x, rfl⟩, 0, (add_zero _).symm, fun m hm => by rw [h3 m hm]; exact h, by simp⟩
      · exact ⟨0, V.zero_mem, _, (zero_add _).symm, by simp, fun m hm => by rw [h3 m hm]; omega⟩
    | zero => exact ⟨0, V.zero_mem, 0, by simp, by simp, by simp⟩
    | add v w _ _ hv hw =>
      obtain ⟨v1, h1, v2, rfl, h2, h3⟩ := hv
      obtain ⟨w1, k1, w2, rfl, k2, k3⟩ := hw
      refine ⟨v1 + w1, V.add_mem h1 k1, v2 + w2, by ring, fun m hm => ?_, fun m hm => ?_⟩
      · rcases Finset.mem_union.mp (support_add hm) with h | h
        exacts [h2 m h, k2 m h]
      · rcases Finset.mem_union.mp (support_add hm) with h | h
        exacts [h3 m h, k3 m h]
    | smul c v _ hv =>
      obtain ⟨v1, h1, v2, rfl, h2, h3⟩ := hv
      exact ⟨c • v1, V.smul_mem c h1, c • v2, smul_add _ _ _, fun m hm => h2 m (support_smul hm), fun m hm => h3 m (support_smul hm)⟩
  have key : ∀ k : ℕ, ∀ g : MvPolynomial (Fin n) ℂ, (∀ m ∈ g.support, wt d m < k) → ∃ v ∈ V, g - v ∈ I := by
    intro k
    induction k with
    | zero =>
      intro g hg
      have : g = 0 := by
        by_contra h; obtain ⟨m, hm⟩ := support_nonempty.mpr h; exact absurd (hg m hm) (by omega)
      exact ⟨0, V.zero_mem, by rw [this, sub_zero]; exact I.zero_mem⟩
    | succ k ih =>
      intro g hg
      obtain ⟨v, hv, h1⟩ := hVJ g
      obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1
      obtain ⟨v1, hv1, v2, rfl, h2, h3⟩ := hVs k v hv
      choose a b' hab ha hb using fun l => split_mon (D l) k d (c l)
      have h4 : g - v1 - ∑ l, a l * T l = v2 + ∑ l, b' l * T l := by
        have : ∑ l, c l * T l = ∑ l, a l * T l + ∑ l, b' l * T l := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun l _ => by rw [← add_mul, ← hab]
        rw [this] at hc
        linear_combination -hc
      have h5 : g - v1 - ∑ l, a l * T l = 0 := by
        by_contra h
        obtain ⟨m, hm⟩ := support_nonempty.mpr h
        have h6 : wt d m ≤ k := by
          rcases Finset.mem_union.mp (support_sub _ _ _ hm) with h7 | h7
          · rcases Finset.mem_union.mp (support_sub _ _ _ h7) with h8 | h8
            · have := hg m h8; omega
            · exact h2 m h8
          · obtain ⟨l, -, h8⟩ := Finset.mem_biUnion.mp (support_sum h7)
            obtain ⟨m1, h9, m2, h10, rfl⟩ := Finset.mem_add.mp (support_mul _ _ h8)
            rw [wt_add, hT l m2 h10]; exact ha l m1 h9
        have h7 : k < wt d m := by
          rw [h4] at hm
          rcases Finset.mem_union.mp (support_add hm) with h7 | h7
          · exact h3 m h7
          · obtain ⟨l, -, h8⟩ := Finset.mem_biUnion.mp (support_sum h7)
            obtain ⟨m1, h9, m2, h10, rfl⟩ := Finset.mem_add.mp (support_mul _ _ h8)
            rw [wt_add, hT l m2 h10]; exact hb l m1 h9
        omega
      obtain ⟨w, hw, h6⟩ := ih (∑ l, a l * (T l - Q l)) (fun m hm => by
        obtain ⟨l, -, h8⟩ := Finset.mem_biUnion.mp (support_sum hm)
        obtain ⟨m1, h9, m2, h10, rfl⟩ := Finset.mem_add.mp (support_mul _ _ h8)
        have := hQ l m2 h10
        have := ha l m1 h9
        rw [wt_add]; omega)
      refine ⟨v1 + w, V.add_mem hv1 hw, ?_⟩
      have h7 : g - (v1 + w) = ∑ l, a l * Q l + (∑ l, a l * (T l - Q l) - w) := by
        simp only [mul_sub, Finset.sum_sub_distrib]; linear_combination h5
      rw [h7]; exact I.add_mem (Ideal.sum_mem _ fun l _ => I.mul_mem_left _ (Ideal.subset_span ⟨l, rfl⟩)) h6
  -- the zeros
  set S : Set (Fin n → ℂ) := {z | ∀ l, eval z (Q l) = 0} with hS
  have hSn : S.ncard ≠ 0 := fun h => by
    rw [h, zero_mul] at hc; exact Finset.prod_ne_zero_iff.mpr (fun l _ => Nat.one_le_iff_ne_zero.mp (hD l)) hc.symm
  have hSf : S.Finite := Set.finite_of_ncard_ne_zero hSn
  haveI : Fintype S := hSf.fintype
  have hIz : ∀ g ∈ I, ∀ z ∈ S, eval z g = 0 := fun g hg z hz => by
    have h1 : I ≤ RingHom.ker (eval z) := Ideal.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact hz l)
    exact h1 hg
  have hp : 0 < ∏ i, d i := Finset.prod_pos fun i _ => hb i
  have hcard' : Fintype.card b = finrank ℂ (S → ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card, hcard, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    refine Nat.eq_of_mul_eq_mul_left hp ?_
    rw [hdim, ← hc, mul_comm]
  let res : MvPolynomial (Fin n) ℂ →ₗ[ℂ] (S → ℂ) := LinearMap.pi fun z => (aeval (z : Fin n → ℂ) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ).toLinearMap
  have hres : ∀ g z, res g z = eval (z : Fin n → ℂ) g := fun g z => by simp [res]
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range fun x : b => res (monomial (u x) (1 : ℂ))) := by
    rintro φ -
    obtain ⟨g, hg⟩ := NCBez.interp' hSf.toFinset (fun z => if hz : z ∈ S then φ ⟨z, hz⟩ else 0)
    obtain ⟨k, hk⟩ := Fl_ex d g
    obtain ⟨v, hv, h1⟩ := key (k + 1) g fun m hm => by have := mem_Fl.mp hk m hm; omega
    have h2 : φ = res v := by
      funext z
      have h3 := hg z (hSf.mem_toFinset.mpr z.2)
      rw [dite_eq_left z.2] at h3
      have h4 := hIz _ h1 z z.2
      rw [map_sub, sub_eq_zero] at h4
      rw [hres, ← h4, h3]
    rw [h2]
    have h5 : res v ∈ V.map res := Submodule.mem_map_of_mem hv
    rwa [Submodule.map_span, ← Set.range_comp] at h5
  let B := basisOfTopLeSpanOfCardEqFinrank _ hspan hcard'
  have hB : ∀ x, B x = res (monomial (u x) (1 : ℂ)) := fun x => by simp [B]
  -- the scaling
  let σ : S → S := fun z => ⟨sc d ω z, fun l => by rw [eval_sc (hω l), z.2 l, mul_zero]⟩
  let L : (S → ℂ) →ₗ[ℂ] (S → ℂ) := LinearMap.funLeft ℂ ℂ σ
  have t1 : LinearMap.trace ℂ (S → ℂ) L = ∑ x, ω ^ wt d (u x) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ B L]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : L (B x) = ω ^ wt d (u x) • B x := by
      funext z
      rw [hB, Pi.smul_apply, smul_eq_mul, hres]
      simp only [L, LinearMap.funLeft_apply, hres, σ]
      exact eval_mon d ω z (u x)
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, h1, map_smul]; simp
  have t2 : LinearMap.trace ℂ (S → ℂ) L = ∑ z : S, if σ z = z then 1 else 0 := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ S) L]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    simp [L, LinearMap.funLeft_apply, Pi.single_apply]
  rw [← t1, t2, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  have h1 : {z | (∀ l, eval z (Q l) = 0) ∧ ∀ i, ω ^ d i * z i = z i} = ((Finset.univ.filter fun z : S => σ z = z).map (Function.Embedding.subtype _) : Finset (Fin n → ℂ)) := by
    ext z
    simp only [Set.mem_ofPred_eq, Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨h2, h3⟩; exact ⟨⟨z, h2⟩, Subtype.ext (funext h3), rfl⟩
    · rintro ⟨z', h2, rfl⟩; exact ⟨z'.2, fun i => congrFun (congrArg Subtype.val h2) i⟩
  rw [h1, Set.ncard_coe_finset, Finset.card_map]

end StrongParking.GapFiltered
