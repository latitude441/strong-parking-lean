/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Main.Trace
public import Library.Strong.Range

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# An invariant of degree three

Printed source: the appendix "Systems with multiple fixed points in rank at least three" of the paper "The Strong Parking Conjecture for reflection groups", the subsection "An invariant of degree three". The claim: if `h` is odd, then `d = 3`.

=== HAND PROOF
W is a finite irreducible reflection group of R^n, n >= 3, with unit simple roots alpha_i and a_ij = -2 cos(pi/m_ij). `h.A` is the matrix of the
numbers -a_ij, so its entries are >= 0, and it is 0 on the diagonal. N is its part above the diagonal and N' the transpose.
1. (coxeter_matrix) In the basis of the simple roots the Coxeter element c = s_1 ... s_n has the matrix -P (1 - N') with P = 1 + N + N^2 + ...
2. (trace_sq_walks) There is a function on the nodes that falls by 1 along each entry of N. So a product of matrices N and N' has trace 0 if the numbers
of its factors N and N' are different. This gives tr(c^2) = n - 4 tr(N N') + tr(N N' N N') + 2 tr(N N N' N').
3. (common_unique) Two different nodes have at most one common neighbour: for a cycle i, k, j, l the vector v = alpha_i + alpha_k + alpha_j + alpha_l has
2 (v, v) = 8 - 2 (sum of the entries between the four nodes) <= 0. So the squares of the entries of N N' and N N have no mixed terms.
4. (trace_formula) Write b_e = a_ij^2 - 1 for an edge e = ij, s_i for the number of the neighbours of i and l_e = s_i + s_j - 2. Then
tr(c^2) - tr(c) = sum_i (s_i - 1)(s_i - 2) + sum_e b_e (b_e + 2 l_e - 3) + 2 sum_{e ~ f} b_e b_f.
5. (be_ge, deg_edge, trace_terms) b_e is 0 or >= 1. As the diagram is connected and has at least three nodes, l_e >= 1. So no term is negative. If the sum is
<= 0, then each b_e is 0 or 1.
6. (degree_three) Let h be odd and zeta = exp(2 pi i / h). The eigenvalues of c are zeta^(d_j - 1) (coxeter_diag: the gradients of the basic invariants at the
regular eigenvector). Let sigma be an automorphism of C with sigma(zeta) = zeta^2. Then sigma(tr c) = tr(c^2). As sigma(a_ij^2) is real and not
larger than a_ij^2, sigma(tr c) <= tr c. So tr(c^2) <= tr(c), and each a_ij^2 of an edge is 1 or 2. (integral_matrix) The simple roots times factors 1 or sqrt 2 give
a basis in which all simple reflections, and c, have integral matrices. So the characteristic polynomial of c is integral. zeta is a zero of it, since 2 is a degree.
So zeta^2 = sigma(zeta) is a zero, and d_j - 1 = 2 for some j, since h >= 3.

=== FIDELITY
* trace_formula is the numbered trace formula, trace_terms the two sentences after it, degree_three the claim of the subsection.
Differences:
- The print takes c as the product of the black and the white reflections. Here c is the product of the simple reflections in any order, as in the definition of a Coxeter
element, and P replaces the block matrices. For the order of the print N N = 0.
- A sum over the edges is written as half of the sum over the ordered pairs, and a sum over pairs of edges with a common node as a sum over this node.
- The print uses that there are n - 1 edges to bring the formula to its form. In the form here this number cancels, and it is not used.
- The factors of the simple roots are 1 or sqrt 2, chosen by a sign function on the nodes of the tree; the print multiplies one node after the other.
- degree_three says that 3 is one of the degrees. That then d = 3 is `second_degree_three` in the last file.
The proof has no case split on the type of W. No published theorem is a hypothesis.

=== STATEMENTS
This file has the first part of Lemma B.2 and the trace formula of Section B.2. It is one of the four files of the proof of Proposition B.1 along Appendix B; the proposition is in `AppendixBNotReduced.lean`.
The reader saw the Lean statements without their comments and without the paper; the words SAME and STRONGER are the result of a comparison of that reading with the print.
* degree_three : Lemma B.2, "if h is odd, then W has an invariant of degree 3 that is not 0". W is a finite irreducible real reflection group of rank n >= 3 with unit simple roots alpha and the simple reflections s_1, .., s_n. D is a record of basic invariants of W with the degrees d_j, the number h and the Coxeter element c = s_1 ... s_n. If h is odd, then d_j = 3 for some j. That d_2 = 3 is `second_degree_three` in `AppendixBNotReduced.lean`.
  Reader: SAME
* trace_formula : the formula for tr(c^2) - tr(c), for the product c of the simple reflections of any finite real reflection group, in any order. s_i is `deg h i`, b_e is `be h i j`. The sum over the edges is half of the sum over the ordered pairs, and the sum over the pairs of edges with a common node is a sum over this node.
  Reader: STRONGER
* trace_terms : for an irreducible W with n >= 3 the right side of the trace formula is not negative; and if it is <= 0, then each b_e is 0 or 1, that is, a_ij^2 is 1 or 2 for each edge.
  Reader: SAME
-/

open Module Matrix NCCount NCL PL6
open scoped RealInnerProductSpace

namespace AppendixB

variable {n : ℕ} {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} {α : Basis (Fin n) ℝ (EV n)} {s : Fin n → W}

theorem A_comm (h : Sys W α s) (i j : Fin n) : h.A i j = h.A j i := congrFun (congrFun h.A_symm j) i

/-- The diagram has no closed walk through four different nodes: two different nodes have at most one common neighbour. -/
theorem common_unique [Finite W] (h : Sys W α s) {i j k l : Fin n} (hij : i ≠ j) (h1 : h.A i k ≠ 0) (h2 : h.A j k ≠ 0)
    (h3 : h.A i l ≠ 0) (h4 : h.A j l ≠ 0) : k = l := by
  by_contra hkl
  have hik : i ≠ k := by rintro rfl; exact h1 (h.A_self _)
  have hjk : j ≠ k := by rintro rfl; exact h2 (h.A_self _)
  have hil : i ≠ l := by rintro rfl; exact h3 (h.A_self _)
  have hjl : j ≠ l := by rintro rfl; exact h4 (h.A_self _)
  have a1 := (h.A_ge i k).resolve_left h1
  have a2 := (h.A_ge j k).resolve_left h2
  have a3 := (h.A_ge i l).resolve_left h3
  have a4 := (h.A_ge j l).resolve_left h4
  have a5 := h.A_nonneg i j
  have a6 := h.A_nonneg k l
  have e : ∀ a b : Fin n, 2 * ⟪α a, α b⟫ = (if a = b then 2 else 0) - h.A a b := h.gA
  have hs : ⟪α i + α j + α k + α l, α i + α j + α k + α l⟫ ≤ (0 : ℝ) := by
    simp only [inner_add_left, inner_add_right]
    have := e i i; have := e j j; have := e k k; have := e l l
    have := e i j; have := e j i; have := e i k; have := e k i; have := e i l; have := e l i
    have := e j k; have := e k j; have := e j l; have := e l j; have := e k l; have := e l k
    simp only [A_comm h j i, A_comm h k i, A_comm h l i, A_comm h k j, A_comm h l j, A_comm h l k, h.A_self, ite_true,
      hij, hik, hil, hjk, hjl, hkl, hij.symm, hik.symm, hil.symm, hjk.symm, hjl.symm, Ne.symm hkl, ite_false] at *
    linarith
  have h0 : α i + α j + α k + α l = 0 := by rw [real_inner_self_nonpos] at hs; exact hs
  have h5 := congrArg (α.repr · i) h0
  simp [hij.symm, hik.symm, hil.symm] at h5

/-- The matrix of `c` in the basis of the simple roots. -/
theorem coxeter_matrix [Finite W] (h : Sys W α s) :
    cmat (List.ofFn s).prod.1 * TT α = TT α * -((∑ k ∈ Finset.range (n + 2), NN h ^ k) * (1 - (NN h)ᵀ)) := by
  obtain ⟨f, hf0⟩ := h.pot Finset.univ
  have hf : ∀ i j, i < j → h.A i j ≠ 0 → f i = f j + 1 := fun i j => hf0 i (Finset.mem_univ _) j (Finset.mem_univ _)
  have hp := NN_pow h hf
  set N := NN h with hN
  have hnil : N ^ (n + 2) = 0 := by
    ext i j
    by_contra h'
    have := (hp _ i j h').2
    omega
  set P := ∑ k ∈ Finset.range (n + 2), N ^ k with hP
  have hUP : (1 - N) * P = 1 := by rw [hP, mul_neg_geom_sum, hnil, sub_zero]
  refine Matrix.ext_of_mulVec_single fun j => ?_
  set y : Fin n → ℂ := Pi.single j 1
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine cox_vec h _ _ fun k => ?_
  set x := -(P * (1 - Nᵀ)) *ᵥ y with hx
  have h1 : (1 - N) *ᵥ x = -((1 - Nᵀ) *ᵥ y) := by
    rw [hx, neg_mulVec, mulVec_neg, mulVec_mulVec, ← Matrix.mul_assoc, hUP, Matrix.one_mul]
  have h2 := congrFun h1 k
  rw [sub_mulVec, sub_mulVec, one_mulVec, one_mulVec] at h2
  simp only [Pi.sub_apply, Pi.neg_apply, mulVec, dotProduct, Matrix.transpose_apply] at h2
  linear_combination h2

/-- `f` lowers by `g` along the nonzero entries. -/
def Gr (f : Fin n → ℤ) (g : ℤ) (M : Matrix (Fin n) (Fin n) ℂ) : Prop := ∀ i j, M i j ≠ 0 → f i = f j + g

theorem Gr.mul {f : Fin n → ℤ} {g g' : ℤ} {M M' : Matrix (Fin n) (Fin n) ℂ} (h : Gr f g M) (h' : Gr f g' M') :
    Gr f (g + g') (M * M') := by
  intro i j hij
  rw [Matrix.mul_apply] at hij
  obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  have h1 := h i l (left_ne_zero_of_mul hl)
  have h2 := h' l j (right_ne_zero_of_mul hl)
  omega

theorem Gr.trace {f : Fin n → ℤ} {g : ℤ} {M : Matrix (Fin n) (Fin n) ℂ} (h : Gr f g M) (hg : g ≠ 0) : M.trace = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_contra h'
  have := h i i h'
  omega

/-- The trace of the square of a Coxeter element, by the length of the walks. -/
theorem trace_sq_walks [Finite W] (h : Sys W α s) :
    (cmat (List.ofFn s).prod.1 * cmat (List.ofFn s).prod.1).trace =
      n - 4 * (NN h * (NN h)ᵀ).trace + ((NN h * (NN h)ᵀ * (NN h * (NN h)ᵀ)).trace + 2 * (NN h * NN h * ((NN h)ᵀ * (NN h)ᵀ)).trace) := by
  obtain ⟨f, hf0⟩ := h.pot Finset.univ
  have hf : ∀ i j, i < j → h.A i j ≠ 0 → f i = f j + 1 := fun i j => hf0 i (Finset.mem_univ _) j (Finset.mem_univ _)
  have hp := NN_pow h hf
  have hc := coxeter_matrix h
  set N := NN h with hN
  set P := ∑ k ∈ Finset.range (n + 2), N ^ k with hP
  have g1 : ∀ k : ℕ, Gr f k (N ^ k) := fun k i j hij => (hp k i j hij).1
  have g2 : Gr f (-1) Nᵀ := fun i j hij => by
    have := (hp 1 j i (by rwa [pow_one])).1
    push_cast at this; omega
  have e0 : cmat (List.ofFn s).prod.1 * cmat (List.ofFn s).prod.1 * TT α = TT α * (P * (1 - Nᵀ) * (P * (1 - Nᵀ))) := by
    rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, hc, Matrix.mul_assoc, neg_mul_neg]
  have e1 : (P * (1 - Nᵀ) * (P * (1 - Nᵀ))).trace = (P * P).trace - 2 * (P * P * Nᵀ).trace + (P * Nᵀ * (P * Nᵀ)).trace := by
    have : P * (1 - Nᵀ) * (P * (1 - Nᵀ)) = P * P - P * P * Nᵀ - P * Nᵀ * P + P * Nᵀ * (P * Nᵀ) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]; abel
    rw [this, trace_add, trace_sub, trace_sub, Matrix.trace_mul_comm (P * Nᵀ) P, ← Matrix.mul_assoc]; ring
  have r2 : ({(0, 0)} : Finset (ℕ × ℕ)) ⊆ Finset.range (n + 2) ×ˢ Finset.range (n + 2) := by
    intro x hx; simp at hx; subst hx; simp
  have r3 : ({(0, 1), (1, 0)} : Finset (ℕ × ℕ)) ⊆ Finset.range (n + 2) ×ˢ Finset.range (n + 2) := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp
  have e2 : (P * P).trace = n := by
    rw [hP, Finset.sum_mul_sum, ← Finset.sum_product', trace_sum, ← Finset.sum_subset r2]
    · simp
    · intro x _ hx
      refine ((g1 x.1).mul (g1 x.2)).trace ?_
      intro h'; apply hx; simp; ext <;> simp <;> omega
  have e3 : (P * P * Nᵀ).trace = 2 * (N * Nᵀ).trace := by
    rw [hP, Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_mul, trace_sum, ← Finset.sum_subset r3]
    · rw [Finset.sum_pair (by simp)]; simp; ring
    · intro x _ hx
      refine (((g1 x.1).mul (g1 x.2)).mul g2).trace ?_
      intro h'; apply hx
      have : (x.1 = 0 ∧ x.2 = 1) ∨ (x.1 = 1 ∧ x.2 = 0) := by omega
      rcases this with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [Prod.ext_iff, a, b]
  have e4 : (P * Nᵀ * (P * Nᵀ)).trace = (N * Nᵀ * (N * Nᵀ)).trace + 2 * (N * N * (Nᵀ * Nᵀ)).trace := by
    by_cases hn : n = 0
    · subst hn; simp [Matrix.trace]
    have r4 : ({(0, 2), (1, 1), (2, 0)} : Finset (ℕ × ℕ)) ⊆ Finset.range (n + 2) ×ˢ Finset.range (n + 2) := by
      intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp <;> omega
    rw [hP, Finset.sum_mul, Finset.sum_mul_sum, ← Finset.sum_product', trace_sum, ← Finset.sum_subset r4]
    · rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp)]
      simp only [pow_zero, pow_one, Matrix.one_mul, pow_two]
      rw [Matrix.trace_mul_comm Nᵀ]
      have : (N * N * Nᵀ * Nᵀ).trace = (N * N * (Nᵀ * Nᵀ)).trace := by rw [Matrix.mul_assoc]
      rw [this]; ring
    · intro x _ hx
      refine (((g1 x.1).mul g2).mul ((g1 x.2).mul g2)).trace ?_
      intro h'; apply hx
      have : (x.1 = 0 ∧ x.2 = 2) ∨ (x.1 = 1 ∧ x.2 = 1) ∨ (x.1 = 2 ∧ x.2 = 0) := by omega
      rcases this with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> simp [Prod.ext_iff, a, b]
  rw [trace_of α e0, e1, e2, e3, e4]; ring

/-- the numbers `a_ij^2`, on all pairs -/
noncomputable def ww (h : Sys W α s) (i j : Fin n) : ℝ := h.A i j ^ 2

/-- the numbers `a_ij^2` above the diagonal -/
noncomputable def uu (h : Sys W α s) (i j : Fin n) : ℝ := if i < j then ww h i j else 0

theorem NN_sq (h : Sys W α s) (i j : Fin n) : NN h i j ^ 2 = ((uu h i j : ℝ) : ℂ) := by
  simp only [NN, uu, ww, Matrix.of_apply]; split_ifs <;> simp

theorem NN_ne (h : Sys W α s) {i j : Fin n} (hij : NN h i j ≠ 0) : i < j ∧ h.A i j ≠ 0 := by
  simp only [NN, Matrix.of_apply] at hij
  split_ifs at hij with h1
  · exact ⟨h1, fun h2 => hij (by rw [h2]; simp)⟩
  · exact absurd rfl hij

theorem sq_sum_of_unique {ι : Type*} [Fintype ι] (f : ι → ℂ) (hf : ∀ i j, f i ≠ 0 → f j ≠ 0 → i = j) :
    (∑ i, f i) * (∑ i, f i) = ∑ i, f i ^ 2 := by
  classical
  by_cases h : ∃ i, f i ≠ 0
  · obtain ⟨i, hi⟩ := h
    have h0 : ∀ j, j ≠ i → f j = 0 := fun j hj => by by_contra h'; exact hj (hf j i h' hi)
    rw [Finset.sum_eq_single i (fun j _ hj => h0 j hj) (by simp),
      Finset.sum_eq_single i (fun j _ hj => by rw [h0 j hj]; simp) (by simp)]; ring
  · push Not at h
    simp [h]

theorem ww_split (h : Sys W α s) (i j : Fin n) : ww h i j = uu h i j + uu h j i := by
  have e : ww h j i = ww h i j := by rw [ww, ww, A_comm h]
  simp only [uu, e]
  rcases lt_trichotomy i j with h1 | h1 | h1
  · rw [ite_eq_left h1, ite_eq_right h1.not_gt, add_zero]
  · subst h1; simp [ww, h.A_self]
  · rw [ite_eq_left h1, ite_eq_right h1.not_gt, zero_add]

/-- The trace of the square of a Coxeter element in the numbers `a_ij^2`. -/
theorem trace_cox_sq [Finite W] (h : Sys W α s) :
    (cmat (List.ofFn s).prod.1 * cmat (List.ofFn s).prod.1).trace =
      ((n - 2 * ∑ i, ∑ j, ww h i j + ∑ i, (∑ j, ww h i j) ^ 2 - (∑ i, ∑ j, ww h i j ^ 2) / 2 : ℝ) : ℂ) := by
  rw [trace_sq_walks h]
  set N := NN h with hN
  have t1 : (N * Nᵀ).trace = ((∑ i, ∑ j, uu h i j : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [Matrix.transpose_apply, ← sq, NN_sq]
  have t2 : (N * Nᵀ * (N * Nᵀ)).trace =
      ((∑ i, ((∑ k, uu h i k) ^ 2 + (∑ j, ∑ k, uu h i k * uu h j k) - ∑ k, uu h i k ^ 2) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    have e : ∀ j, (N * Nᵀ) i j * (N * Nᵀ) j i = (if j = i then (∑ k, ((uu h i k : ℝ) : ℂ)) ^ 2 - ∑ k, ((uu h i k : ℝ) : ℂ) ^ 2 else 0) +
        ∑ k, ((uu h i k : ℝ) : ℂ) * ((uu h j k : ℝ) : ℂ) := by
      intro j
      have a1 : (N * Nᵀ) j i = ∑ k, N i k * N j k := by
        rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ => by rw [transpose_apply, mul_comm]
      have a2 : (N * Nᵀ) i j = ∑ k, N i k * N j k := by
        rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ => by rw [transpose_apply]
      by_cases hj : j = i
      · subst hj
        rw [a1, ite_eq_left rfl]
        simp only [← sq, hN, NN_sq]; ring
      · rw [a1, a2, ite_eq_right hj, zero_add, sq_sum_of_unique]
        · exact Finset.sum_congr rfl fun k _ => by rw [mul_pow, NN_sq, NN_sq]
        · intro k l hk hl
          exact common_unique h (Ne.symm hj) (NN_ne h (left_ne_zero_of_mul hk)).2 (NN_ne h (right_ne_zero_of_mul hk)).2
            (NN_ne h (left_ne_zero_of_mul hl)).2 (NN_ne h (right_ne_zero_of_mul hl)).2
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ _)]
    ring
  have t3 : (N * N * (Nᵀ * Nᵀ)).trace = ((∑ i, ∑ j, ∑ k, uu h i k * uu h k j : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have a1 : (Nᵀ * Nᵀ) j i = ∑ k, N i k * N k j := by
      rw [← Matrix.transpose_mul, transpose_apply, Matrix.mul_apply]
    rw [a1, Matrix.mul_apply, sq_sum_of_unique]
    · exact Finset.sum_congr rfl fun k _ => by rw [mul_pow, NN_sq, NN_sq]
    · intro k l hk hl
      have b1 := NN_ne h (left_ne_zero_of_mul hk)
      have b2 := NN_ne h (right_ne_zero_of_mul hk)
      have b3 := NN_ne h (left_ne_zero_of_mul hl)
      have b4 := NN_ne h (right_ne_zero_of_mul hl)
      exact common_unique h (b1.1.trans b2.1).ne b1.2 (by rw [A_comm h]; exact b2.2) b3.2 (by rw [A_comm h]; exact b4.2)
  rw [t1, t2, t3]
  norm_cast
  have s1 : ∀ i, ∑ j, ww h i j = ∑ j, uu h i j + ∑ j, uu h j i := fun i => by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => ww_split h i j
  have s2 : ∑ i, ∑ j, uu h j i = ∑ i, ∑ j, uu h i j := Finset.sum_comm
  have s3 : ∑ i, ∑ j, ∑ k, uu h i k * uu h j k = ∑ k, (∑ i, uu h i k) ^ 2 := by
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => by rw [sq, Finset.sum_mul_sum]
  have s4 : ∑ i, ∑ j, ∑ k, uu h i k * uu h k j = ∑ k, (∑ i, uu h i k) * ∑ j, uu h k j := by
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul_sum]
  have s5 : ∑ i, ∑ j, ww h i j ^ 2 = 2 * ∑ i, ∑ j, uu h i j ^ 2 := by
    have e : ∀ i j, ww h i j ^ 2 = uu h i j ^ 2 + uu h j i ^ 2 := fun i j => by
      have : uu h i j * uu h j i = 0 := by
        by_cases h1 : i < j
        · rw [show uu h j i = 0 from ite_eq_right h1.not_gt, mul_zero]
        · rw [show uu h i j = 0 from ite_eq_right h1, zero_mul]
      rw [ww_split]; linear_combination 2 * this
    simp only [e, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => uu h j i ^ 2)]; ring
  have s6 : ∑ i, (∑ j, ww h i j) ^ 2 = ∑ i, (∑ j, uu h i j) ^ 2 + 2 * ∑ k, (∑ i, uu h i k) * ∑ j, uu h k j + ∑ k, (∑ i, uu h i k) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [s1]; ring
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, s3, s4, s5, s6]
  simp only [s1, Finset.sum_add_distrib, s2]
  push_cast
  ring

/-- `s_i`, the number of the neighbours of a node -/
noncomputable def deg (h : Sys W α s) (i : Fin n) : ℕ := by
  classical exact (Finset.univ.filter fun j => h.A i j ≠ 0).card

/-- `b_e = a_ij^2 - 1` for an edge `e = ij`, and `0` for a pair that is no edge -/
noncomputable def be (h : Sys W α s) (i j : Fin n) : ℝ := by
  classical exact if h.A i j = 0 then 0 else ww h i j - 1

theorem trace_cox_real [Finite W] (h : Sys W α s) :
    (cmat (List.ofFn s).prod.1).trace = ((-n + (∑ i, ∑ j, ww h i j) / 2 : ℝ) : ℂ) := by
  rw [trace_cox h]
  simp only [NN_sq]
  norm_cast
  simp only [ww_split h, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => uu h j i)]
  push_cast; ring

/-- **The trace formula** `tr(c^2) - tr(c)` of the print. A sum over the edges is half of the sum over the ordered pairs `i j`; there
`l_e = s_i + s_j - 2`. A sum over the pairs of edges with a common node is a sum over the node. -/
theorem trace_formula [Finite W] (h : Sys W α s) :
    (cmat (List.ofFn s).prod.1 * cmat (List.ofFn s).prod.1).trace - (cmat (List.ofFn s).prod.1).trace =
      ((∑ i, ((deg h i : ℝ) - 1) * (deg h i - 2)
        + (∑ i, ∑ j, be h i j * (be h i j + 2 * (deg h i + deg h j - 2) - 3)) / 2
        + ∑ i, ∑ j, ∑ k, (if j = k then 0 else be h i j * be h i k) : ℝ) : ℂ) := by
  classical
  rw [trace_cox_sq h, trace_cox_real h, ← Complex.ofReal_sub]
  congr 1
  let a : Fin n → Fin n → ℝ := fun i j => if h.A i j = 0 then 0 else 1
  have hw : ∀ i j, ww h i j = a i j + be h i j := fun i j => by
    simp only [a, be]; split_ifs with h0
    · rw [ww, h0]; simp
    · ring
  have hab : ∀ i j, ww h i j ^ 2 = a i j + 2 * be h i j + be h i j ^ 2 := fun i j => by
    simp only [a, be]; split_ifs with h0
    · rw [ww, h0]; simp
    · ring
  have hs : ∀ i, ∑ j, a i j = deg h i := fun i => by
    simp only [a, deg]
    rw [Finset.card_filter]; push_cast
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp_all
  have hb : ∀ i j, be h i j = be h j i := fun i j => by simp only [be, ww, A_comm h i j]
  have e1 : ∀ i, ∑ j, ∑ k, (if j = k then 0 else be h i j * be h i k) = (∑ j, be h i j) ^ 2 - ∑ j, be h i j ^ 2 := fun i => by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.add_sum_erase _ (fun k => be h i j * be h i k) (Finset.mem_univ j),
      ← Finset.add_sum_erase _ (fun k => if j = k then 0 else be h i j * be h i k) (Finset.mem_univ j)]
    rw [ite_eq_left rfl, Finset.sum_congr rfl fun k hk => ite_eq_right (Finset.ne_of_mem_erase hk).symm]; ring
  have e2 : ∑ i, ∑ j, be h i j * (be h i j + 2 * (deg h i + deg h j - 2) - 3) =
      ∑ i, ∑ j, be h i j ^ 2 + 4 * ∑ i, deg h i * ∑ j, be h i j - 7 * ∑ i, ∑ j, be h i j := by
    have c1 : ∀ i j, be h i j * (be h i j + 2 * (deg h i + deg h j - 2) - 3) =
      be h i j ^ 2 + 2 * (deg h i * be h i j) + 2 * (deg h j * be h i j) - 7 * be h i j := fun i j => by ring
    have c2 : ∑ i, ∑ j, deg h j * be h i j = ∑ i, deg h i * ∑ j, be h i j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [hb]
    have c3 : ∑ i, ∑ j, deg h i * be h i j = ∑ i, deg h i * ∑ j, be h i j :=
      Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    simp only [c1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum (a := (2:ℝ)), ← Finset.mul_sum (a := (7:ℝ))]
    rw [c2, c3]; ring
  rw [e2]
  simp only [e1, hab]
  simp only [hw, Finset.sum_add_distrib, Finset.sum_sub_distrib, hs, ← Finset.mul_sum (a := (2:ℝ))]
  have e3 : ∑ i, ((deg h i : ℝ) + ∑ j, be h i j) ^ 2 =
      ∑ i, (deg h i : ℝ) ^ 2 + 2 * ∑ i, deg h i * ∑ j, be h i j + ∑ i, (∑ j, be h i j) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e4 : ∑ i, ((deg h i : ℝ) - 1) * (deg h i - 2) = ∑ i, (deg h i : ℝ) ^ 2 - 3 * ∑ i, (deg h i : ℝ) + 2 * n := by
    have : (2 * n : ℝ) = ∑ _i : Fin n, 2 := by simp; ring
    rw [this, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e3, e4]
  ring

theorem be_comm (h : Sys W α s) (i j : Fin n) : be h i j = be h j i := by
  have := A_comm h i j
  unfold be ww
  rw [this]

theorem be_ge [Finite W] (h : Sys W α s) (i j : Fin n) : be h i j = 0 ∨ 1 ≤ be h i j := by
  by_cases h0 : h.A i j = 0
  · left; simp [be, h0]
  have hij : i ≠ j := by rintro rfl; exact h0 (h.A_self i)
  obtain ⟨m, hm, e⟩ := A_cos h hij
  have eb : be h i j = h.A i j ^ 2 - 1 := by simp only [be, ite_eq_right h0, ww]
  rw [eb]
  have hm2 : m ≠ 2 := by rintro rfl; apply h0; rw [e]; simp
  by_cases hm3 : m = 3
  · left; subst hm3; rw [e]; push_cast; rw [Real.cos_pi_div_three]; norm_num
  right
  have h4 : Real.cos (Real.pi / 4) ≤ Real.cos (Real.pi / m) := by
    have h5 : (4 : ℝ) ≤ m := by exact_mod_cast (show 4 ≤ m by omega)
    refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) ?_
    gcongr
  rw [Real.cos_pi_div_four] at h4
  have h6 : Real.sqrt 2 ≤ h.A i j := by rw [e]; linarith
  have h7 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

theorem be_nonneg [Finite W] (h : Sys W α s) (i j : Fin n) : 0 ≤ be h i j := by
  rcases be_ge h i j with h | h <;> linarith

theorem deg_pos (h : Sys W α s) (hW : IsFinIrrRefl W) (hn : 3 ≤ n) (i : Fin n) : 1 ≤ deg h i := by
  classical
  by_contra hd
  have h0 : ∀ j, h.A i j = 0 := fun j => by
    by_contra h'
    have : 0 < deg h i := Finset.card_pos.mpr ⟨j, by simpa using h'⟩
    omega
  have h1 := h.A_irr hW {i} ⟨i, rfl⟩ (fun k hk j hj => absurd (by rw [Set.mem_singleton_iff.mp hk]; exact h0 j) hj)
  have h2 : ∀ j : Fin n, j = i := fun j => by have : j ∈ ({i} : Set (Fin n)) := h1 ▸ Set.mem_univ j; exact this
  have h3 := (h2 ⟨0, by omega⟩).trans (h2 ⟨1, by omega⟩).symm
  simp at h3

/-- `l_e ≥ 1` for every edge, since the diagram is connected and has three nodes. -/
theorem deg_edge (h : Sys W α s) (hW : IsFinIrrRefl W) (hn : 3 ≤ n) {i j : Fin n} (hij : h.A i j ≠ 0) : 3 ≤ deg h i + deg h j := by
  classical
  by_contra hd
  have p1 := deg_pos h hW hn i
  have p2 := deg_pos h hW hn j
  have u : ∀ a b : Fin n, deg h a = 1 → h.A a b ≠ 0 → ∀ k, h.A a k ≠ 0 → k = b := fun a b ha hb k hk =>
    Finset.card_le_one.mp (show (Finset.univ.filter fun j => h.A a j ≠ 0).card ≤ 1 from (show deg h a ≤ 1 by omega)) k (by simpa using hk) b (by simpa using hb)
  have h1 := h.A_irr hW {i, j} ⟨i, Or.inl rfl⟩ (by
    rintro a (rfl | rfl) k hk
    · exact Or.inr (u a j (by omega) hij k hk)
    · exact Or.inl (u a i (by omega) (by rw [A_comm h]; exact hij) k hk))
  have h2 : (Finset.univ : Finset (Fin n)) ⊆ {i, j} := fun x _ => by
    have : x ∈ ({i, j} : Set (Fin n)) := h1 ▸ Set.mem_univ x
    simpa using this
  have h3 := Finset.card_le_card h2
  have h4 : ({i, j} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
  rw [Finset.card_univ, Fintype.card_fin] at h3
  omega

/-- No term of the trace formula is negative; if the sum is `0`, then `a_ij^2` is `1` or `2` for every edge. -/
theorem trace_terms [Finite W] (h : Sys W α s) (hW : IsFinIrrRefl W) (hn : 3 ≤ n) :
    0 ≤ (∑ i, ((deg h i : ℝ) - 1) * (deg h i - 2)
        + (∑ i, ∑ j, be h i j * (be h i j + 2 * (deg h i + deg h j - 2) - 3)) / 2
        + ∑ i, ∑ j, ∑ k, (if j = k then 0 else be h i j * be h i k) : ℝ) ∧
    ((∑ i, ((deg h i : ℝ) - 1) * (deg h i - 2)
        + (∑ i, ∑ j, be h i j * (be h i j + 2 * (deg h i + deg h j - 2) - 3)) / 2
        + ∑ i, ∑ j, ∑ k, (if j = k then 0 else be h i j * be h i k) : ℝ) ≤ 0 →
      ∀ i j, be h i j = 0 ∨ be h i j = 1) := by
  have b0 := be_nonneg h
  have q1 : 0 ≤ ∑ i, ((deg h i : ℝ) - 1) * (deg h i - 2) := Finset.sum_nonneg fun i _ => by
    have := deg_pos h hW hn i
    rcases Nat.lt_or_ge (deg h i) 2 with h1 | h1
    · rw [show deg h i = 1 by omega]; simp
    · have h2 : (2 : ℝ) ≤ deg h i := by exact_mod_cast h1
      nlinarith
  have q3 : 0 ≤ ∑ i, ∑ j, ∑ k, (if j = k then 0 else be h i j * be h i k) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (b0 _ _) (b0 _ _)
  have l : ∀ i j, be h i j ≠ 0 → (3 : ℝ) ≤ deg h i + deg h j := fun i j hb => by
    exact_mod_cast deg_edge h hW hn (fun h0 => hb (by simp [be, h0]))
  have q2 : ∀ i j, 0 ≤ be h i j * (be h i j + 2 * (deg h i + deg h j - 2) - 3) := fun i j => by
    rcases be_ge h i j with h1 | h1
    · rw [h1, zero_mul]
    · have := l i j (by linarith)
      exact mul_nonneg (b0 _ _) (by linarith)
  have q2' := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => q2 i j
  refine ⟨by linarith, fun hle i j => ?_⟩
  have z1 : ∑ i, ∑ j, be h i j * (be h i j + 2 * (deg h i + deg h j - 2) - 3) = 0 := by linarith
  have z2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => q2 i j).mp z1 i (Finset.mem_univ _)
  have z3 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => q2 i j).mp z2 j (Finset.mem_univ _)
  rcases be_ge h i j with h1 | h1
  · exact Or.inl h1
  · right
    have h2 := l i j (by linarith)
    have h3 := (mul_eq_zero.mp z3).resolve_left (by linarith)
    linarith

/-- If all `a_ij^2` are `0`, `1` or `2`, then all elements have integral matrices in one basis. -/
theorem integral_matrix [Finite W] (h : Sys W α s) (hb : ∀ i j, be h i j = 0 ∨ be h i j = 1) :
    ∃ r : Fin n → ℂ, (∀ i, r i ≠ 0) ∧ ∀ w : W, ∃ Z : Matrix (Fin n) (Fin n) ℤ,
      cmat w.1 * (TT α * diagonal r) = (TT α * diagonal r) * Z.map (Int.castRingHom ℂ) := by
  classical
  let t : Fin n → Fin n → ℂ := fun i j => if be h i j = 0 then 1 else -1
  obtain ⟨ε, e1, e2⟩ := signs h t (fun i j => by simp only [t]; split_ifs <;> simp)
    (fun i j => by simp only [t, be_comm h i j]) Finset.univ
  have q0 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have q1 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := fun h0 => by rw [h0] at q0; norm_num at q0
  let r : Fin n → ℂ := fun i => if ε i = 1 then 1 else ((Real.sqrt 2 : ℝ) : ℂ)
  have hr : ∀ i, r i ≠ 0 := fun i => by simp only [r]; split_ifs; exacts [one_ne_zero, q1]
  have key : ∀ k j, ∃ z : ℤ, ((h.A k j : ℝ) : ℂ) * r j = r k * z := by
    intro k j
    by_cases h0 : h.A k j = 0
    · exact ⟨0, by rw [h0]; simp⟩
    have h3 := e2 k (Finset.mem_univ _) j (Finset.mem_univ _) h0
    have eb : be h k j = h.A k j ^ 2 - 1 := by simp only [be, ite_eq_right h0, ww]
    have hA := h.A_nonneg k j
    have m1 : (-1 : ℂ) ≠ 1 := by norm_num
    rcases hb k j with h1 | h1
    · have a1 : h.A k j = 1 := by nlinarith
      have h4 : t k j = 1 := by simp only [t, ite_eq_left h1]
      refine ⟨1, ?_⟩
      rw [a1]
      rcases e1 k with u | u <;> rcases e1 j with v | v <;> rw [u, v, h4] at h3 <;> first | (norm_num at h3; done) | simp [r, u, v, m1]
    · have a1 : h.A k j = Real.sqrt 2 := by
        rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by norm_num) hA]; nlinarith
      have h4 : t k j = -1 := by simp only [t]; rw [ite_eq_right (by rw [h1]; norm_num)]
      rcases e1 k with u | u <;> rcases e1 j with v | v <;> rw [u, v, h4] at h3
      · norm_num at h3
      · exact ⟨2, by simp only [r, u, v, m1, a1, ite_true, ite_false]; rw [q0]; norm_num⟩
      · exact ⟨1, by simp only [r, u, v, m1, a1, ite_true, ite_false]; norm_num⟩
      · norm_num at h3
  choose z hz using key
  refine ⟨r, hr, ?_⟩
  obtain ⟨cs, hcs, -⟩ := h.exists_cs
  intro w
  refine cs.simple_induction_left (p := fun w => ∃ Z : Matrix (Fin n) (Fin n) ℤ,
      cmat w.1 * (TT α * diagonal r) = (TT α * diagonal r) * Z.map (Int.castRingHom ℂ)) w ?_ ?_
  · refine ⟨1, ?_⟩
    rw [NCL.cmat_one, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
  · rintro g k ⟨M, e⟩
    rw [hcs]
    let R : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => (if i = j then 1 else 0) - if i = k then (if k = j then 2 else 0) - ((h.A k j : ℝ) : ℂ) else 0
    let R' : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => (if i = j then 1 else 0) - if i = k then (if k = j then 2 else 0) - z k j else 0
    have r1 : cmat (s k).1 * TT α = TT α * R := by
      refine Matrix.ext_of_mulVec_single fun j => ?_
      set x : Fin n → ℂ := Pi.single j 1 with hx
      have r2 : R *ᵥ x = fun i => x i - if i = k then 2 * x k - ∑ l, ((h.A k l : ℝ) : ℂ) * x l else 0 := by
        funext i
        have hl : ∑ l, ((h.A k l : ℝ) : ℂ) * x l = ((h.A k j : ℝ) : ℂ) := by simp [hx, Pi.single_apply]
        rw [hl, hx, mulVec_single_one, Matrix.col_apply]
        simp only [R, Matrix.of_apply, Pi.single_apply]
        split_ifs <;> simp
      rw [← mulVec_mulVec, ← mulVec_mulVec, r2, TT_mulVec, h.capply, two_dot h k x, TT_mulVec]
      simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have r3 : R * diagonal r = diagonal r * R'.map (Int.castRingHom ℂ) := by
      ext i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply]
      simp only [R, R', Matrix.of_apply, map_sub]
      by_cases hik : i = k
      · subst hik
        rw [ite_eq_left rfl, ite_eq_left rfl, map_sub]
        have := hz i j
        by_cases hij : i = j
        · subst hij; simp only [ite_true, map_one, map_ofNat, eq_intCast]; linear_combination this
        · simp only [ite_eq_right hij, map_zero, eq_intCast]; linear_combination this
      · rw [ite_eq_right hik, ite_eq_right hik, map_zero]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
    refine ⟨R' * M, ?_⟩
    rw [NCL.cmat_mul, Matrix.mul_assoc, e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, r1, Matrix.mul_assoc (TT α), r3, Matrix.map_mul]
    simp only [Matrix.mul_assoc]

theorem charpoly_of {C M T : Matrix (Fin n) (Fin n) ℂ} (hT : IsUnit T) (h : C * T = T * M) : C.charpoly = M.charpoly := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hT
  have : C = T * (M * T⁻¹) := by rw [← Matrix.mul_assoc, ← h, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd, Matrix.mul_one]
  rw [this, Matrix.charpoly_mul_comm, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.mul_one]

theorem trace_of_sim {C M T : Matrix (Fin n) (Fin n) ℂ} (hT : IsUnit T) (h : C * T = T * M) : C.trace = M.trace := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hT
  have : C = T * (M * T⁻¹) := by rw [← Matrix.mul_assoc, ← h, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd, Matrix.mul_one]
  rw [this, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.mul_one]

/-- The eigenvalues of `c` are the numbers `ζ^(d_j - 1)`. -/
theorem coxeter_diag [Fintype W] {D : Dat (Fin n) W} :
    IsUnit (D.J D.v)ᵀ ∧ D.R D.c * (D.J D.v)ᵀ = (D.J D.v)ᵀ * diagonal fun j => Complex.exp (2 * Real.pi * Complex.I / D.h) ^ (D.d j - 1) := by
  constructor
  · rw [Matrix.isUnit_transpose, Matrix.isUnit_iff_isUnit_det]
    exact (D.det_J_ne_zero D.v D.v_reg).isUnit
  · ext i j
    rw [Matrix.mul_diagonal, transpose_apply, Matrix.mul_apply]
    have h1 := congrFun (D.grad_inv (D.p j) D.c (fun x => D.inv D.c x j) D.v) i
    have h2 : D.act D.c D.v = Complex.exp (2 * Real.pi * Complex.I / D.h) • D.v := D.cv
    have h3 := D.J_smul (Complex.exp (2 * Real.pi * Complex.I / D.h)) D.v j i
    rw [← h2] at h3
    change D.J (D.act D.c D.v) j i = _ at h1
    rw [h3, D.act_apply] at h1
    rw [mul_comm, h1]
    rfl

/-- **The invariant of degree three.** If `h` is odd and `n ≥ 3`, then one of the degrees is `3`. -/
theorem degree_three [Fintype W] (h : Sys W α s) (hW : IsFinIrrRefl W) (hn : 3 ≤ n) {D : Dat (Fin n) W} (hρ : D.ρ = matH W)
    (hc : D.c = (List.ofFn s).prod) (hodd : Odd D.h) : ∃ j, D.d j = 3 := by
  have hh2 : 2 ≤ D.h := D.d_last ▸ D.d_ge D.last
  have hh3 : 3 ≤ D.h := by obtain ⟨k, hk⟩ := hodd; omega
  set ζ := Complex.exp (2 * Real.pi * Complex.I / D.h) with hζ
  have hp : IsPrimitiveRoot ζ D.h := Complex.isPrimitiveRoot_exp D.h (by omega)
  have hp2 : IsPrimitiveRoot (ζ ^ 2) D.h := hp.pow_of_coprime 2 (Nat.coprime_two_left.mpr hodd)
  obtain ⟨σ, hσ⟩ : ∃ σ : ℂ ≃+* ℂ, σ ζ = ζ ^ 2 := by
    exact NCAut.exists_aut (by omega) hp hp2
  have hR : D.R D.c = cmat (List.ofFn s).prod.1 := by rw [Dat.R, hρ, hc]; rfl
  obtain ⟨hJ, hd⟩ := coxeter_diag (D := D)
  rw [hR] at hd
  set c := cmat (List.ofFn s).prod.1 with hcdef
  set E : Matrix (Fin n) (Fin n) ℂ := diagonal fun j => ζ ^ (D.d j - 1) with hE
  have tr1 : c.trace = ∑ j, ζ ^ (D.d j - 1) := by
    rw [trace_of_sim hJ hd, hE, trace_diagonal]
  have tr2 : (c * c).trace = ∑ j, (ζ ^ (D.d j - 1)) ^ 2 := by
    have hd2 : c * c * (D.J D.v)ᵀ = (D.J D.v)ᵀ * (E * E) := by
      rw [Matrix.mul_assoc, hd, ← Matrix.mul_assoc, hd, Matrix.mul_assoc]
    rw [trace_of_sim hJ hd2, hE, diagonal_mul_diagonal, trace_diagonal]
    exact Finset.sum_congr rfl fun j _ => (sq _).symm
  have hs : σ c.trace = (c * c).trace := by
    rw [tr1, tr2, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_pow, hσ, ← pow_mul, ← pow_mul, mul_comm]
  -- the conjugate of the trace is not larger
  obtain ⟨x, hx, hxle⟩ : ∃ x : ℝ, σ c.trace = x ∧ x ≤ -n + (∑ i, ∑ j, ww h i j) / 2 := by
    have ht : ∀ i j, ∃ t : ℝ, σ ((ww h i j : ℝ) : ℂ) = t ∧ t ≤ ww h i j := fun i j => by
      by_cases hij : i = j
      · subst hij; exact ⟨0, by simp [ww, h.A_self], by simp [ww, h.A_self]⟩
      · obtain ⟨m, hm, e⟩ := A_cos h hij
        rw [ww, e]; exact sq_le hm σ
    choose t t1 t2 using ht
    refine ⟨-n + (∑ i, ∑ j, t i j) / 2, ?_, ?_⟩
    · rw [hcdef, trace_cox_real h]
      push_cast
      simp only [map_add, map_neg, map_natCast, map_div₀, map_ofNat, map_sum, t1]
    · have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => t2 i j
      linarith
  have hf := trace_formula h
  rw [← hcdef, ← hs, hx, hcdef, trace_cox_real h, ← Complex.ofReal_sub] at hf
  have hb := (trace_terms h hW hn).2 (by rw [← Complex.ofReal_injective hf]; linarith)
  -- the integral matrix
  obtain ⟨r, hr, hZ⟩ := integral_matrix h hb
  obtain ⟨Z, hZ⟩ := hZ (List.ofFn s).prod
  have hT : IsUnit (TT α * diagonal r) := (TT_unit α).mul (by
    rw [Matrix.isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hr i)
  have c1 : c.charpoly = Z.charpoly.map (Int.castRingHom ℂ) := by rw [charpoly_of hT hZ, Matrix.charpoly_map]
  have c2 : c.charpoly = ∏ j, (Polynomial.X - Polynomial.C (ζ ^ (D.d j - 1))) := by
    rw [charpoly_of hJ hd, hE, Matrix.charpoly_diagonal]
  have r1 : c.charpoly.eval ζ = 0 := by
    rw [c2, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ D.one) (by rw [D.d_one]; simp)
  have r2 : c.charpoly.eval (ζ ^ 2) = 0 := by
    rw [c1, Polynomial.eval_map] at r1 ⊢
    have := congrArg σ.toRingHom r1
    rw [Polynomial.hom_eval₂, map_zero, RingHom.ext_int (σ.toRingHom.comp (Int.castRingHom ℂ)) (Int.castRingHom ℂ)] at this
    rw [← hσ]; exact this
  rw [c2, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at r2
  obtain ⟨j, -, hj⟩ := r2
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
  refine ⟨j, ?_⟩
  have h2 := D.d_ge j
  have h3 : D.d j ≤ D.h := NRK2.d_le D j
  have := hp.pow_inj (by omega) (by omega) hj
  omega

end AppendixB
