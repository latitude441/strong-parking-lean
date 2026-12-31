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
# Proposition 10.9

This file proves Proposition 10.9 by the proof that the paper prints, except for the steps named under THE LEAN PROOF. The statement is the one of `Statements.lean`. The file does not use the other proof of
Proposition 10.9 in the library; it uses library theorems for other statements.

=== NOTATION
V = ℂ^n. W ⊂ GL_n(ℂ) is a finite irreducible reflection group with the degrees d_1 <= .. <= d_n and the codegrees d*_i. (D) says that
d_i + d*_i = h for all i, h = d_n. f_1, .., f_n are basic invariants, π = (f_1, .., f_n) is the orbit map, J its Jacobian matrix, and
ξ_i are the basic equivariant fields. s is a point of ℂ^n and e_n the last unit vector. U(s) and E(x) are the matrices of Lemma 4.6 with
J(x) E(x) = U(π(x)). The roots of s are the zeros t of det(U(s) + t), with the multiplicity m_t. λ*s = (λ^{d_i} s_i)_i. ℓ is the
reflection length. A system of degree D is an equivariant map T : V -> V whose coordinates are homogeneous of degree D and which has
only the zero 0; V^T is the set of its fixed points, and T is reduced if all fixed points are simple. Park_c(k) is the set of the pairs
(u W_{Fix(v_0)}; v_0, .., v_k) with v_0 .. v_k = c and Σ ℓ(v_i) = ℓ(c), and g is its rotation. All numbers of statements and formulas
are the numbers of the paper "The Strong Parking Conjecture for reflection groups".

=== HAND PROOF
Let α_1, .., α_n be the simple roots of length 1, m_ij the order of s_i s_j, and a_ij = 2(α_i, α_j). For i not equal to j,
a_ij = -2 cos(π/m_ij) <= 0, and a_ij <= -1 if m_ij >= 3, that is, if ij is an edge of the diagram.

The diagram is a tree. It is connected, because W is irreducible. A circuit with r vertices would give a sum of r simple
roots with the squared length at most r - r = 0; but the simple roots are independent. So there is no circuit.

The trace of c. Colour the tree black and white, so that adjacent vertices have different colours. For a tree all products
of the simple reflections are conjugate (Humphreys, Reflection Groups and Coxeter Groups, Section 3.16), so for the trace we
may take the black reflections first. Put P_i = 1 - s_i, P_i x = 2(x, α_i) α_i. If i and j have the same colour, then
P_i P_j = 0 for i not equal to j. Also tr(P_i) = 2 and tr(P_i P_j) = a_ij². So
    c = (1 - Σ_{i black} P_i)(1 - Σ_{j white} P_j),   tr(c) = n - 2n + Σ_{ij edge} a_ij² = -n + Σ_{ij edge} a_ij².

The automorphism. Let σ fix tr(c). For an edge a_ij² = 2 + 2 cos(2π/m_ij), and σ permutes the primitive roots of unity
of order m_ij. So σ(a_ij²) = 2 + 2 cos(2πr/m_ij) for some r prime to m_ij, and this is at most a_ij². The sum over the edges
does not change, so σ(a_ij²) = a_ij² for each edge, and σ(a_ij) = ± a_ij. The diagram is a tree. So, starting at one vertex, we
can choose signs ε_i with σ(a_ij) = ε_i ε_j a_ij for all i, j. In the basis of the simple roots s_i α_j = α_j - a_ij α_i.
So the matrix A_w of w satisfies σ(A_w) = S A_w S^{-1} with S = diag(ε_i), first for w = s_i and then for all w. Hence
σ(tr(w)) = tr(w) for all w in W.

The field. tr(c) is in ℚ_W, and ℚ_W lies in a cyclotomic field, which is a Galois extension of ℚ. Each automorphism that
fixes tr(c) extends to ℂ and fixes all traces. So ℚ_W = ℚ(tr(c)) by the Galois correspondence.

=== THE LEAN PROOF
`prune`, `vertexSigns` treat the tree; `rotateOut`, `absorb`, `reorder`, `colours`, `blackFirst` the order of the product;
`oneColour`, `trP`, `trPP`, `edgeSum` the trace; `conjugateBound`, `fixedSquares`, `diagonalSigns`, `allWords`,
`invariantTrace` the automorphism.
- The conjugacy of the products of the simple reflections is not cited. For the trace it is enough to move the factors
  cyclically, and the Lean proof does this by induction on the tree: a leaf goes to the front, commutes to its only
  neighbour, and is joined to it.
- "No circuit" is used in the form: each nonempty set of vertices has a vertex with at most one neighbour in the set.

=== FIDELITY
The printed statement:
Let $W$ be real, let $c$ be a Coxeter element, and let $\sigma$ be an automorphism of the field $\mathbb C$ with $\sigma(\operatorname{tr}(c)) = \operatorname{tr}(c)$. Then $\sigma(\operatorname{tr}(w)) = \operatorname{tr}(w)$ for every $w \in W$. So $\mathbb Q_W = \mathbb Q(\operatorname{tr}(c))$.

The Lean statements in words (these are the words of the list in `Statements.lean`, and names of lemmas in them refer to that list):
* roots_trace_short : Let W be a real reflection group on R^n and c a Coxeter element of W. Then (1) each field automorphism sigma of C that fixes the trace of the matrix of c fixes the trace of the matrix of every w in W; and (2) the field Q_W that the traces of all elements of W generate over Q is Q(tr c). (sigma need not be continuous.)
  It has the type of the theorem roots_trace of the file `Statements.lean`; the last lines of this file check this.

Differences between the Lean statements and the printed statement:
- No difference in content.
No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ShortProofs.S10_9

open Module Matrix NCCount
open NCL (cmat EV ac)
open scoped RealInnerProductSpace

noncomputable section

variable {n : ℕ} {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)}
  {α : Basis (Fin n) ℝ (EV n)} {s : Fin n → W}

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private lemma symA (h : NCL.Sys W α s) (i j : Fin n) : h.A i j = h.A j i :=
  congrFun (congrFun h.A_symm j) i

/-- The induced subdiagram has a leaf or an isolated vertex. -/
private lemma prune [Finite W] (h : NCL.Sys W α s) (U : Finset (Fin n))
    (hu : U.Nonempty) :
    ∃ i ∈ U, ∃ j, (j ∈ U.erase i ∨ U.erase i = ∅) ∧
      ∀ k ∈ U, h.A i k ≠ 0 → k = j := by
  obtain ⟨i, hi, small⟩ : ∃ i ∈ U, ∑ j ∈ U, h.A i j < 2 := by
    by_contra! bad
    let x : Fin n → ℝ := fun i => if i ∈ U then 1 else 0
    have nz : ∑ i, x i • α i ≠ 0 := by
      intro hz
      obtain ⟨i, hi⟩ := hu
      have := Fintype.linearIndependent_iff.mp α.linearIndependent x hz i
      simp [x, hi] at this
    have pos := pow_pos (norm_pos_iff.mpr nz) 2
    have q := h.quad x
    have d : x ⬝ᵥ x = U.card := by simp [dotProduct, x]
    have a : x ⬝ᵥ (h.A *ᵥ x) = ∑ i ∈ U, ∑ j ∈ U, h.A i j := by
      simp [dotProduct, mulVec, x]
    have low : ∑ _i ∈ U, (2 : ℝ) ≤ ∑ i ∈ U, ∑ j ∈ U, h.A i j :=
      Finset.sum_le_sum bad
    rw [Finset.sum_const, nsmul_eq_mul] at low
    rw [d, a] at q
    linarith
  refine ⟨i, hi, ?_⟩
  by_cases e : ∃ j ∈ U, h.A i j ≠ 0
  · obtain ⟨j, hj, aj⟩ := e
    have ji : j ≠ i := by rintro rfl; exact aj (h.A_self _)
    refine ⟨j, Or.inl (Finset.mem_erase.mpr ⟨ji, hj⟩), ?_⟩
    intro k hk ak
    by_contra ne
    have b := Finset.add_le_sum (f := fun l => h.A i l)
      (fun l _ => h.A_nonneg i l) hk hj ne
    change h.A i k + h.A i j ≤ ∑ l ∈ U, h.A i l at b
    have two : (2 : ℝ) ≤ h.A i k + h.A i j := by
      linarith only [(h.A_ge i k).resolve_left ak, (h.A_ge i j).resolve_left aj]
    exact (not_le.mpr small) (two.trans b)
  · have no : ∀ k ∈ U, h.A i k ≠ 0 → False := fun k hk a => e ⟨k, hk, a⟩
    rcases (U.erase i).eq_empty_or_nonempty with he | ⟨j, hj⟩
    · exact ⟨i, Or.inr he, fun k hk a => (no k hk a).elim⟩
    · exact ⟨j, Or.inl hj, fun k hk a => (no k hk a).elim⟩

/-- A single tree recursion for the colouring and the later change of signs. -/
private lemma vertexSigns [Finite W] (h : NCL.Sys W α s)
    (t : Fin n → Fin n → ℂ) (ts : ∀ i j, t i j = t j i)
    (tt : ∀ i j, t i j * t i j = 1) (U : Finset (Fin n)) :
    ∃ e : Fin n → ℂ, (∀ i, e i * e i = 1) ∧
      ∀ i ∈ U, ∀ j ∈ U, h.A i j ≠ 0 → e i * e j = t i j := by
  induction hk : U.card using Nat.strong_induction_on generalizing U with
  | _ k ih =>
    rcases U.eq_empty_or_nonempty with rfl | hu
    · exact ⟨fun _ => 1, by simp, by simp⟩
    obtain ⟨a, ha, b, -, hb⟩ := prune h U hu
    obtain ⟨e, he, edge⟩ := ih _ (by rw [← hk]; exact Finset.card_erase_lt_of_mem ha)
      (U.erase a) rfl
    let d := Function.update e a (t a b * e b)
    have fromA : ∀ j ∈ U, h.A a j ≠ 0 → d a * d j = t a j := by
      intro j hj aj
      have ja : j ≠ a := by rintro rfl; exact aj (h.A_self _)
      obtain rfl := hb j hj aj
      simp only [d, Function.update_self, Function.update_of_ne ja, mul_assoc, he, mul_one]
    refine ⟨d, ?_, ?_⟩
    · intro i
      by_cases ia : i = a
      · subst i
        simp only [d, Function.update_self]
        rw [mul_mul_mul_comm, tt, he, one_mul]
      · simp only [d, Function.update_of_ne ia, he]
    · intro i hi j hj aij
      by_cases ia : i = a
      · subst i; exact fromA j hj aij
      by_cases ja : j = a
      · subst j
        rw [mul_comm, ts]
        exact fromA i hi (by rwa [symA h a i])
      simp only [d, Function.update_of_ne ia, Function.update_of_ne ja]
      exact edge i (Finset.mem_erase.mpr ⟨ia, hi⟩) j (Finset.mem_erase.mpr ⟨ja, hj⟩) aij

private def word (f : Fin n → Mat n) (l : List (Fin n)) : Mat n := (l.map f).prod

private lemma word_cons (f : Fin n → Mat n) (i : Fin n) (l : List (Fin n)) :
    word f (i :: l) = f i * word f l := by
  simp only [word, List.map_cons, List.prod_cons]

private lemma rotateOut (f : Fin n → Mat n) (U : Finset (Fin n)) (i : Fin n)
    (hi : i ∈ U) (l : List (Fin n)) (nd : l.Nodup) (mem : ∀ x, x ∈ l ↔ x ∈ U) :
    ∃ r : List (Fin n), r.Nodup ∧ (∀ x, x ∈ r ↔ x ∈ U.erase i) ∧
      (word f l).trace = (f i * word f r).trace := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem ((mem i).mpr hi)
  rw [List.nodup_append, List.nodup_cons] at nd
  have na : i ∉ a := fun h => nd.2.2 i h i (by simp) rfl
  have nb : i ∉ b := nd.2.1.1
  refine ⟨b ++ a, List.nodup_append.mpr ⟨nd.2.1.2, nd.1, ?_⟩, ?_, ?_⟩
  · intro x hx y hy eq
    exact nd.2.2 y hy x (List.mem_cons_of_mem _ hx) eq.symm
  · intro x
    rw [Finset.mem_erase, ← mem, List.mem_append, List.mem_append, List.mem_cons]
    by_cases h : x = i
    · subst x; simp [na, nb]
    · simp [h, or_comm]
  · simp only [word, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]

private lemma absorb (f : Fin n → Mat n) (i j : Fin n) (l : List (Fin n))
    (nd : l.Nodup) (hj : j ∈ l) (hc : ∀ k ∈ l, k ≠ j → f i * f k = f k * f i) :
    f i * word f l = word (Function.update f j (f i * f j)) l := by
  induction l with
  | nil => simp at hj
  | cons x xs ih =>
    rw [List.nodup_cons] at nd
    simp only [word, List.map_cons, List.prod_cons]
    by_cases xj : x = j
    · subst x
      have hh : xs.map (Function.update f j (f i * f j)) = xs.map f := by
        apply List.map_congr_left
        intro k hk
        have kj : k ≠ j := fun e => nd.1 (e ▸ hk)
        rw [Function.update_of_ne kj]
      rw [Function.update_self, hh, Matrix.mul_assoc]
    · have tail := ih nd.2 ((List.mem_cons.mp hj).resolve_left (Ne.symm xj))
        (fun k hk => hc k (List.mem_cons_of_mem _ hk))
      unfold word at tail
      rw [Function.update_of_ne xj, ← Matrix.mul_assoc, hc x (by simp) xj,
        Matrix.mul_assoc, tail]

/-- Cyclic shifts and commuting swaps suffice for the trace part of conjugacy. -/
private lemma reorder [Finite W] (h : NCL.Sys W α s) (U : Finset (Fin n)) :
    ∀ f : Fin n → Mat n,
    (∀ x ∈ U, ∀ y ∈ U, h.A x y = 0 → f x * f y = f y * f x) →
    ∀ l r : List (Fin n), l.Nodup → r.Nodup →
    (∀ x, x ∈ l ↔ x ∈ U) → (∀ x, x ∈ r ↔ x ∈ U) →
    (word f l).trace = (word f r).trace := by
  induction hk : U.card using Nat.strong_induction_on generalizing U with
  | _ k ih =>
    intro f hc l r nl nr ml mr
    have empty : ∀ a : List (Fin n), (∀ x, x ∈ a ↔ x ∈ (∅ : Finset (Fin n))) → a = [] := by
      intro a ha
      cases a with
      | nil => rfl
      | cons x xs => exact absurd ((ha x).mp (by simp)) (Finset.notMem_empty x)
    rcases U.eq_empty_or_nonempty with eu | hu
    · rw [eu] at ml mr
      rw [empty l ml, empty r mr]
    obtain ⟨i, hi, j, hj, uniq⟩ := prune h U hu
    obtain ⟨a, na, ma, ea⟩ := rotateOut f U i hi l nl ml
    obtain ⟨b, nb, mb, eb⟩ := rotateOut f U i hi r nr mr
    rw [ea, eb]
    rcases hj with hj | ej
    · have comm : ∀ x ∈ U.erase i, x ≠ j → f i * f x = f x * f i := by
        intro x hx xj
        have xu := (Finset.mem_erase.mp hx).2
        exact hc i hi x xu (by by_contra ne; exact xj (uniq x xu ne))
      rw [absorb f i j a na ((ma j).mpr hj) (fun x hx => comm x ((ma x).mp hx)),
          absorb f i j b nb ((mb j).mpr hj) (fun x hx => comm x ((mb x).mp hx))]
      refine ih _ (by rw [← hk]; exact Finset.card_erase_lt_of_mem hi)
        (U.erase i) rfl (Function.update f j (f i * f j)) ?_ a b na nb ma mb
      intro x hx y hy xy
      have c := hc x (Finset.mem_erase.mp hx).2 y (Finset.mem_erase.mp hy).2 xy
      by_cases xj : x = j
      · subst x
        by_cases yj : y = j
        · subst y; rfl
        rw [Function.update_self, Function.update_of_ne yj, Matrix.mul_assoc, c,
          ← Matrix.mul_assoc, comm y hy yj, Matrix.mul_assoc]
      by_cases yj : y = j
      · subst y
        rw [Function.update_of_ne xj, Function.update_self, ← Matrix.mul_assoc,
          ← comm x hx xj, Matrix.mul_assoc, c, Matrix.mul_assoc]
      rw [Function.update_of_ne xj, Function.update_of_ne yj, c]
    · rw [ej] at ma mb
      rw [empty a ma, empty b mb]

private lemma colours [Finite W] (h : NCL.Sys W α s) :
    ∃ B : Finset (Fin n), ∀ i j, h.A i j ≠ 0 → (i ∈ B ↔ j ∉ B) := by
  classical
  obtain ⟨e, he, edge⟩ := vertexSigns h (fun _ _ => -1) (by simp) (by simp) Finset.univ
  refine ⟨Finset.univ.filter (fun i => e i = 1), ?_⟩
  intro i j ne
  have eq : e i * e j = -1 := edge i (Finset.mem_univ _) j (Finset.mem_univ _) ne
  have neg : e i = -e j := by
    have v := congrArg (fun z => z * e j) eq
    simpa only [mul_assoc, he, mul_one, neg_one_mul] using v
  have sqj : e j ^ 2 = (1 : ℂ) ^ 2 := by rw [sq, he, one_pow]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, neg]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sqj with a | a <;> rw [a] <;> norm_num

/-- Twice the Gram entry, with the sign convention of the paper. -/
private def gram2 (h : NCL.Sys W α s) (i j : Fin n) : ℂ :=
  if i = j then 2 else -(h.A i j : ℂ)

private def P (h : NCL.Sys W α s) (i : Fin n) : Mat n :=
  Matrix.of fun k j => if k = i then gram2 h i j else 0

private def R (h : NCL.Sys W α s) (i : Fin n) : Mat n := 1 - P h i

private lemma simpleMatrix (h : NCL.Sys W α s) (i : Fin n) :
    cmat (s i).1 * PL6.TT α = PL6.TT α * R h i := by
  have g : ∀ j, 2 * (ac α i ⬝ᵥ ac α j) = gram2 h i j := by
    intro j
    have cast := congrArg Complex.ofReal (h.gA i j)
    rw [NCL.ac_dot]
    by_cases eq : i = j
    · subst j; simpa [gram2, h.A_self] using cast
    · simpa [gram2, eq] using cast
  rw [R, Matrix.mul_sub, Matrix.mul_one]
  ext k j
  change (cmat (s i).1 *ᵥ ac α j) k = _
  rw [h.capply, g, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [P, PL6.TT, mul_comm]
  · intro x _ xi; simp [P, xi]
  · simp

private lemma inBasis (h : NCL.Sys W α s) (l : List (Fin n)) :
    cmat (l.map s).prod.1 * PL6.TT α = PL6.TT α * word (R h) l := by
  induction l with
  | nil =>
    rw [List.map_nil, List.prod_nil, NCL.cmat_one, word, List.map_nil,
      List.prod_nil, Matrix.one_mul, Matrix.mul_one]
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, word_cons, NCL.cmat_mul, Matrix.mul_assoc,
      ih, ← Matrix.mul_assoc, simpleMatrix h, Matrix.mul_assoc]

private lemma pp (h : NCL.Sys W α s) (i j k l : Fin n) :
    (P h i * P h j) k l = P h i k j * gram2 h j l := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp [P]
  · intro x _ xj; simp [P, xj]
  · simp

private lemma orth (h : NCL.Sys W α s) {i j : Fin n} (ne : i ≠ j) (z : h.A i j = 0) :
    P h i * P h j = 0 := by
  ext k l
  rw [pp]
  simp [P, gram2, ne, z]

private lemma commuteR (h : NCL.Sys W α s) (i j : Fin n) (z : h.A i j = 0) :
    R h i * R h j = R h j * R h i := by
  by_cases eq : i = j
  · rw [eq]
  have z' : h.A j i = 0 := by rw [symA h j i, z]
  simp only [R, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    orth h eq z, orth h (Ne.symm eq) z']
  abel

private lemma oneColour (h : NCL.Sys W α s) (l : List (Fin n)) (nd : l.Nodup)
    (hz : ∀ i ∈ l, ∀ j ∈ l, h.A i j = 0) :
    word (R h) l = 1 - ∑ i ∈ l.toFinset, P h i := by
  induction l with
  | nil => simp [word]
  | cons i l ih =>
    rw [List.nodup_cons] at nd
    have hp : P h i * (∑ j ∈ l.toFinset, P h j) = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj' := List.mem_toFinset.mp hj
      have ij : i ≠ j := fun e => nd.1 (e.symm ▸ hj')
      exact orth h ij
        (hz i (by simp) j (List.mem_cons_of_mem _ hj'))
    have ni : i ∉ l.toFinset := by simpa using nd.1
    rw [word_cons, ih nd.2 (fun x hx y hy => hz x (by simp [hx]) y (by simp [hy])),
      List.toFinset_cons, Finset.sum_insert ni, R,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hp]
    abel

private lemma trP (h : NCL.Sys W α s) (i : Fin n) : (P h i).trace = 2 := by
  rw [Matrix.trace, Finset.sum_eq_single i]
  · rw [Matrix.diag_apply]; simp [P, gram2]
  · intro k _ ki; rw [Matrix.diag_apply]; simp [P, ki]
  · simp

private lemma trPP (h : NCL.Sys W α s) (i j : Fin n) (ne : i ≠ j) :
    (P h i * P h j).trace = ((h.A i j ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.trace, Finset.sum_eq_single i]
  · rw [Matrix.diag_apply, pp]
    simp [P, gram2, ne, Ne.symm ne, symA h j i, sq]
  · intro k _ ki
    rw [Matrix.diag_apply, pp]
    simp [P, ki]
  · simp

private lemma blackFirst [Finite W] (h : NCL.Sys W α s) (B : Finset (Fin n))
    (hb : ∀ i j, h.A i j ≠ 0 → (i ∈ B ↔ j ∉ B)) :
    (cmat (List.ofFn s).prod.1).trace =
      ((1 - ∑ i ∈ B, P h i) * (1 - ∑ j ∈ Bᶜ, P h j)).trace := by
  let l := List.ofFn (id : Fin n → Fin n)
  have e : l.map s = List.ofFn s := by simp [l, List.map_ofFn]
  have nd : (B.toList ++ (Bᶜ).toList).Nodup := by
    refine List.nodup_append.mpr ⟨Finset.nodup_toList _, Finset.nodup_toList _, ?_⟩
    intro i hi j hj eq
    subst j
    exact (Finset.mem_compl.mp (Finset.mem_toList.mp hj)) (Finset.mem_toList.mp hi)
  have mb : ∀ x, x ∈ B.toList ++ (Bᶜ).toList ↔ x ∈ (Finset.univ : Finset (Fin n)) := by
    intro x
    by_cases hx : x ∈ B <;> simp [hx]
  have ml : ∀ x, x ∈ l ↔ x ∈ (Finset.univ : Finset (Fin n)) :=
    fun x => ⟨fun _ => Finset.mem_univ _, fun _ => List.mem_ofFn.mpr ⟨x, rfl⟩⟩
  have hl : l.Nodup := List.nodup_ofFn.mpr Function.injective_id
  have horder := reorder h Finset.univ (R h) (fun x _ y _ => commuteR h x y)
    l (B.toList ++ (Bᶜ).toList) hl nd ml mb
  have b := oneColour h B.toList (Finset.nodup_toList _) (by
    intro i hi j hj
    by_contra edge
    exact (hb i j edge).mp (Finset.mem_toList.mp hi) (Finset.mem_toList.mp hj))
  have w := oneColour h (Bᶜ).toList (Finset.nodup_toList _) (by
    intro i hi j hj
    by_contra edge
    exact (Finset.mem_compl.mp (Finset.mem_toList.mp hi))
      ((hb i j edge).mpr (Finset.mem_compl.mp (Finset.mem_toList.mp hj))))
  rw [← e, PL6.trace_of α (inBasis h l), horder]
  have app : word (R h) (B.toList ++ (Bᶜ).toList) =
      word (R h) B.toList * word (R h) (Bᶜ).toList := by
    simp only [word, List.map_append, List.prod_append]
  rw [app, b, w, Finset.toList_toFinset, Finset.toList_toFinset]

private lemma edgeSum [Finite W] (h : NCL.Sys W α s) (B : Finset (Fin n))
    (hb : ∀ i j, h.A i j ≠ 0 → (i ∈ B ↔ j ∉ B)) :
    (cmat (List.ofFn s).prod.1).trace =
      -(n : ℂ) + ∑ p ∈ B ×ˢ Bᶜ, ((h.A p.1 p.2 ^ 2 : ℝ) : ℂ) := by
  have trSum : ∀ U : Finset (Fin n), (∑ i ∈ U, P h i).trace = (U.card : ℂ) * 2 := by
    intro U
    rw [Matrix.trace_sum]
    simp [trP, nsmul_eq_mul]
  have mixed : ((∑ i ∈ B, P h i) * (∑ j ∈ Bᶜ, P h j)).trace =
      ∑ p ∈ B ×ˢ Bᶜ, ((h.A p.1 p.2 ^ 2 : ℝ) : ℂ) := by
    rw [Finset.sum_mul, Matrix.trace_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun j hj => trPP h i j ?_
    rintro rfl
    exact (Finset.mem_compl.mp hj) hi
  have cut : B.card + (Bᶜ).card = n := by rw [Finset.card_add_card_compl, Fintype.card_fin]
  have cut' : (B.card : ℂ) + ((Bᶜ).card : ℂ) = n := by exact_mod_cast cut
  rw [blackFirst h B hb, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_one,
    Fintype.card_fin, trSum Bᶜ, trSum B, mixed]
  linear_combination -2 * cut'

/-- Of the nontrivial m-th roots the first has maximal real part. -/
private lemma angleBound {m r : ℕ} (hr : 1 ≤ r) (hm : r < m) :
    Real.cos (2 * Real.pi * r / m) ≤ Real.cos (2 * Real.pi / m) := by
  have mp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have rp : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have rm : (r : ℝ) + 1 ≤ m := by exact_mod_cast hm
  have pi := Real.pi_pos
  have lo : 2 * Real.pi / m ≤ 2 * Real.pi * r / m :=
    div_le_div_of_nonneg_right (by nlinarith) mp.le
  have hi : 2 * Real.pi / m ≤ 2 * Real.pi - 2 * Real.pi * r / m := by
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ mp]
    nlinarith
  rcases le_or_gt (2 * Real.pi * r / m) Real.pi with h | h
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h lo
  · rw [← Real.cos_two_pi_sub (2 * Real.pi * r / m)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) hi

private lemma rootPair (x : ℝ) :
    Complex.exp (x * Complex.I) + (Complex.exp (x * Complex.I))⁻¹ =
      ((2 * Real.cos x : ℝ) : ℂ) := by
  rw [← Complex.exp_neg]
  push_cast
  rw [Complex.two_cos, neg_mul]

private lemma conjugateBound (σ : ℂ ≃+* ℂ) {m : ℕ} (hm : 2 ≤ m) :
    ∃ y : ℝ, σ (((2 * Real.cos (Real.pi / m)) ^ 2 : ℝ) : ℂ) = y ∧
      y ≤ (2 * Real.cos (Real.pi / m)) ^ 2 := by
  have hn : m ≠ 0 := by omega
  let z := Complex.exp (2 * Real.pi * Complex.I / m)
  have prim : IsPrimitiveRoot z m := Complex.isPrimitiveRoot_exp m hn
  obtain ⟨r, lt, cop, image⟩ := (Complex.isPrimitiveRoot_iff _ m hn).mp
    (prim.map_of_injective (f := σ) σ.injective)
  have pos : 1 ≤ r := by
    by_contra h
    rw [show r = 0 by omega, Nat.coprime_zero_left] at cop
    omega
  have pair : z + z⁻¹ = ((2 * Real.cos (2 * Real.pi / m) : ℝ) : ℂ) := by
    have e : z = Complex.exp ((2 * Real.pi / m : ℝ) * Complex.I) := by
      unfold z
      congr 1
      push_cast
      ring
    rw [e, rootPair]
  have img : σ z = Complex.exp ((2 * Real.pi * r / m : ℝ) * Complex.I) := by
    rw [← image]
    congr 1
    push_cast
    ring
  have twice : (2 * Real.cos (Real.pi / m)) ^ 2 =
      2 + 2 * Real.cos (2 * Real.pi / m) := by
    rw [show 2 * Real.pi / m = 2 * (Real.pi / m) by ring, Real.cos_two_mul]
    ring
  rw [twice]
  refine ⟨2 + 2 * Real.cos (2 * Real.pi * r / m), ?_, by linarith [angleBound pos lt]⟩
  rw [Complex.ofReal_add, ← pair, map_add, map_add, map_inv₀, img, rootPair]
  simp only [Complex.ofReal_add, Complex.ofReal_ofNat, map_ofNat]

private lemma fixedSquares [Finite W] (h : NCL.Sys W α s) (σ : ℂ ≃+* ℂ)
    (hf : σ (cmat (List.ofFn s).prod.1).trace = (cmat (List.ofFn s).prod.1).trace) :
    ∀ i j, σ (h.A i j : ℂ) ^ 2 = (h.A i j : ℂ) ^ 2 := by
  obtain ⟨B, hb⟩ := colours h
  let E := B ×ˢ Bᶜ
  let a : Fin n × Fin n → ℝ := fun p => h.A p.1 p.2 ^ 2
  have bound : ∀ p, ∃ y : ℝ, σ (a p : ℂ) = y ∧ y ≤ a p := by
    rintro ⟨i, j⟩
    change ∃ y : ℝ, σ ((h.A i j ^ 2 : ℝ) : ℂ) = y ∧ y ≤ h.A i j ^ 2
    by_cases eq : i = j
    · subst j
      exact ⟨0, by simp [h.A_self], by simp [h.A_self]⟩
    have op := orderOf_pos (s i * s j)
    have no : orderOf (s i * s j) ≠ 1 :=
      fun e => h.ne eq (orderOf_eq_one_iff.mp e)
    have gram : h.A i j = 2 * Real.cos (Real.pi / orderOf (s i * s j)) := by
      rw [h.A_ne eq, h.gram i j eq]
      ring
    rw [gram]
    exact conjugateBound σ (by omega)
  choose y hy le using bound
  have total : ∑ p ∈ E, y p = ∑ p ∈ E, a p := by
    rw [edgeSum h B hb] at hf
    change σ (-(n : ℂ) + ∑ p ∈ E, (a p : ℂ)) =
      -(n : ℂ) + ∑ p ∈ E, (a p : ℂ) at hf
    simp only [map_add, map_neg, map_natCast, map_sum, hy, add_right_inj] at hf
    exact_mod_cast hf
  have point := (Finset.sum_eq_sum_iff_of_le fun p _ => le p).mp total
  have cross : ∀ i ∈ B, ∀ j ∉ B, σ (h.A i j : ℂ) ^ 2 = (h.A i j : ℂ) ^ 2 := by
    intro i hi j hj
    have mem : (i,j) ∈ E := Finset.mem_product.mpr ⟨hi, Finset.mem_compl.mpr hj⟩
    have e := (hy (i,j)).trans (congrArg Complex.ofReal (point (i,j) mem))
    simpa only [a, Complex.ofReal_pow, map_pow] using e
  intro i j
  by_cases z : h.A i j = 0
  · simp [z]
  by_cases bi : i ∈ B
  · exact cross i bi j ((hb i j z).mp bi)
  · have bj : j ∈ B := by by_contra nj; exact bi ((hb i j z).mpr nj)
    rw [symA h i j]
    exact cross j bj i bi

private lemma diagonalSigns [Finite W] (h : NCL.Sys W α s) (σ : ℂ ≃+* ℂ)
    (sqfix : ∀ i j, σ (h.A i j : ℂ) ^ 2 = (h.A i j : ℂ) ^ 2) :
    ∃ e : Fin n → ℂ, (∀ i, e i * e i = 1) ∧
      ∀ k, (R h k).map σ * diagonal e = diagonal e * R h k := by
  classical
  let t := fun i j => if σ (h.A i j : ℂ) = (h.A i j : ℂ) then (1 : ℂ) else -1
  have ts : ∀ i j, t i j = t j i := by
    intro i j
    unfold t
    rw [symA h i j]
  have tt : ∀ i j, t i j * t i j = 1 := by
    intro i j
    unfold t
    split_ifs <;> norm_num
  obtain ⟨e, he, edge⟩ := vertexSigns h t ts tt Finset.univ
  have act : ∀ i j, σ (h.A i j : ℂ) * e j = e i * (h.A i j : ℂ) := by
    intro i j
    by_cases z : h.A i j = 0
    · simp [z]
    have signed : σ (h.A i j : ℂ) = t i j * (h.A i j : ℂ) := by
      unfold t
      split_ifs with fix
      · rw [fix, one_mul]
      · rw [neg_one_mul]
        exact (sq_eq_sq_iff_eq_or_eq_neg.mp (sqfix i j)).resolve_left fix
    rw [signed, ← edge i (Finset.mem_univ _) j (Finset.mem_univ _) z]
    linear_combination e i * (h.A i j : ℂ) * he j
  refine ⟨e, he, ?_⟩
  intro k
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply]
  by_cases ik : i = k
  · subst k
    by_cases ij : i = j
    · subst j
      simp [R, P, gram2, mul_comm, map_ofNat]
    · simp [R, P, gram2, ij, act]
  · by_cases ij : i = j
    · subst j; simp [R, P, ik]
    · simp [R, P, ik, ij]

private lemma allWords (h : NCL.Sys W α s) (σ : ℂ ≃+* ℂ) (D : Mat n)
    (hs : ∀ k, (R h k).map σ * D = D * R h k) (w : W) :
    ∃ M : Mat n, cmat w.1 * PL6.TT α = PL6.TT α * M ∧ M.map σ * D = D * M := by
  obtain ⟨cs, gen, -⟩ := h.exists_cs
  refine cs.simple_induction_left (p := fun g => ∃ M : Mat n,
    cmat g.1 * PL6.TT α = PL6.TT α * M ∧ M.map σ * D = D * M) w ?_ ?_
  · refine ⟨1, by rw [NCL.cmat_one, Matrix.one_mul, Matrix.mul_one], ?_⟩
    rw [Matrix.map_one σ (map_zero σ) (map_one σ), Matrix.one_mul, Matrix.mul_one]
  · rintro g k ⟨M, hm, hd⟩
    rw [gen]
    refine ⟨R h k * M, ?_, ?_⟩
    · rw [NCL.cmat_mul, Matrix.mul_assoc, hm, ← Matrix.mul_assoc, simpleMatrix h, Matrix.mul_assoc]
    · rw [Matrix.map_mul, Matrix.mul_assoc, hd, ← Matrix.mul_assoc, hs, Matrix.mul_assoc]

private lemma invariantTrace [Finite W] (h : NCL.Sys W α s) (σ : ℂ ≃+* ℂ)
    (hf : σ (cmat (List.ofFn s).prod.1).trace = (cmat (List.ofFn s).prod.1).trace)
    (w : W) : σ (cmat w.1).trace = (cmat w.1).trace := by
  obtain ⟨e, he, hs⟩ := diagonalSigns h σ (fixedSquares h σ hf)
  obtain ⟨M, hm, hd⟩ := allWords h σ (diagonal e) hs w
  rw [PL6.trace_of α hm, Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have v := congrFun (congrFun hd i) i
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply, mul_comm (e i)] at v
  have nz : e i ≠ 0 := by
    intro z
    have eq := he i
    simp [z] at eq
  exact mul_right_cancel₀ nz v

/-- **Proposition 10.9.** -/
theorem roots_trace_short {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} (hW : NCCount.IsFinIrrRefl W) {c : W} (hc : NCCount.IsCoxeterElt W c) :
    (∀ σ : ℂ ≃+* ℂ, σ (NCL.cmat c.1).trace = (NCL.cmat c.1).trace → ∀ w : W, σ (NCL.cmat w.1).trace = (NCL.cmat w.1).trace) ∧
    ComplexParking.Galois.QW (P6R95.cx W) = IntermediateField.adjoin ℚ {(NCL.cmat c.1).trace} := by
  have := hW.fin
  have fix : ∀ σ : ℂ ≃+* ℂ, σ (cmat c.1).trace = (cmat c.1).trace →
      ∀ w : W, σ (cmat w.1).trace = (cmat w.1).trace := by
    obtain ⟨α, s, h, rfl⟩ := NCL.cox_sys hc
    exact invariantTrace h
  have mem : ∀ w : W, (cmat w.1).trace ∈ ComplexParking.Galois.QW (P6R95.cx W) :=
    fun w => ComplexParking.Galois.trace_mem (HXP6R95Aux.e W w)
  have sub : IntermediateField.adjoin ℚ {(cmat c.1).trace} ≤ ComplexParking.Galois.QW (P6R95.cx W) :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (mem c))
  refine ⟨fix, le_antisymm ?_ sub⟩
  have G := HXP6R95Aux.crg hW hc
  have pos := HXP6R95Aux.order_pos hW c
  have reg := (ComplexParking.WellGen.regFor G _ _).mpr (HXP6R95Aux.regular hW hc)
  have bound : ComplexParking.Galois.QW (P6R95.cx W) ≤
      IntermediateField.adjoin ℚ {ComplexParking.Galois.ze (orderOf c)} :=
    ComplexParking.Galois.QW_le G.toIsFinIrr (HXP6R95Aux.dual hW hc) reg
  refine IntermediateField.adjoin_le_iff.mpr ?_
  rintro _ ⟨g, rfl⟩
  obtain ⟨w, rfl⟩ := HXP6R95Aux.e_surj g
  refine ComplexParking.Galois.mem_of_fixed pos (ComplexParking.Galois.ze_prim pos)
    (sub.trans bound) (bound (mem w)) ?_
  intro τ hτ
  exact fix τ (hτ _ (IntermediateField.mem_adjoin_simple_self ℚ _)) w

end
end ShortProofs.S10_9

/-! The statements are the statements of the paper: each theorem has the same type as the theorem for this statement in `Statements.lean` or `Separate.lean`. -/

example : type_of% @StrongParking.roots_trace := @ShortProofs.S10_9.roots_trace_short
