/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Chain
public import Mathlib.GroupTheory.Coxeter.Inversion
public import Library.CoxeterGroups.AlternatingWords
public import Mathlib.Data.List.GetD
public import Mathlib.Tactic.Group

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. (W, S) is a Coxeter system with the Coxeter matrix M over an index set B, and s_i is the simple reflection of i in B. For a word w = (i_1, ..., i_p) let P(w) = s_{i_1}...s_{i_p}, and let l be the length function. A word is reduced if l(P(w)) is the number p of its letters. A reflection is a conjugate of a simple reflection. A reflection t is a right inversion of v if l(v*t) < l(v), and a left inversion if l(t*v) < l(v). The right inversion sequence ris(w) has the entries (s_{i_{j+1}}...s_{i_p})^-1 * s_{i_j} * (s_{i_{j+1}}...s_{i_p}), and lis(w) is the left version. W and B can be infinite.

IsReduced.isChain_ne. Induction on the word. If a word starts with a, a, then P does not change when both letters are deleted, so the length is at most p - 2, and the word is not reduced. The rest of a reduced word is reduced.

The parity of a reflection. The group W acts on W x Z/2. The letter i acts by sigma_i(w, e) = (s_i*w*s_i, e + [w = s_i]). This is an involution, since s_i*w*s_i = s_i if and only if w = s_i (simple_conj_eq_simple_iff, reflectionSwapFun_involutive). Induction on the word gives (prod_map_reflectionSwap_apply): the product of the sigma_i along a word w carries (x, e) to (P(w)*x*P(w)^-1, e + number of times x occurs in ris(w), modulo 2).
The braid relations hold (isLiftable_reflectionSwap): for m = M(i,i') take the alternating word of length 2*m, for which P = 1. The entries of its left inversion sequence for the reversed word are s_{i'}*(s_i*s_{i'})^k with 0 <= k < 2*m. Since (s_i*s_{i'})^m = 1, this list is a list written twice (leftInvSeq_alternatingWord_two_mul), so each element occurs an even number of times. So (sigma_i*sigma_{i'})^m = 1. For m = 0 there is nothing to prove.
So there is a homomorphism from W to the permutations of W x Z/2 (reflectionSwapHom). Let eta(v, t) be the second coordinate of the image of (t, 0) under v. Then eta(P(w), t) is the parity of the number of times t occurs in ris(w), for every word w (reflectionParity_wordProd). The homomorphism property gives eta(1, t) = 0 and eta(u*v, t) = eta(u, v*t*v^-1) + eta(v, t) (reflectionParity_one, reflectionParity_mul), hence eta(v^-1, v*t*v^-1) = eta(v, t) (reflectionParity_inv). Also eta(s_i, s_i) = 1.
For a reflection t = v*s_i*v^-1 we get eta(t, t) = eta(v, s_i) + 1 + eta(v^-1, t) = eta(v, s_i) + 1 + eta(v, s_i) = 1 (reflectionParity_self_of_isReflection).
If eta(v, t) = 1, then t occurs in ris(w) for a reduced word w of v, and so t is a right inversion of v (isRightInversion_of_reflectionParity). Conversely let t be a right inversion of v. If eta(v, t) = 0, then eta(v*t, t) = eta(v, t) + eta(t, t) = 1, so t is a right inversion of v*t too. This says l(v) < l(v*t), a contradiction (reflectionParity_of_isRightInversion).

Strong exchange. Let t be a right inversion of P(w), where w is any word. Then eta(P(w), t) = 1, so t occurs in ris(w) (mem_rightInvSeq_of_isRightInversion). If t is the entry at the position j, then P(w)*t is the product of w without the letter j (strongExchange_right). The left version follows for the reversed word and the inverse element (mem_leftInvSeq_of_isLeftInversion, strongExchange).

exchangeCondition and exchangeCondition_right. Let w be reduced with p letters and let s_i be a left descent of P(w), that is l(s_i*P(w)) < l(P(w)). Strong exchange gives j with s_i*P(w) = P(w'), where w' is w without the letter j. A simple reflection changes the length by one, so l(P(w')) = p - 1, which is the number of letters of w'. So w' is reduced. The right version is the same with strongExchange_right.

deletionCondition. Let w be not reduced. Let k be the least index for which the initial segment u' of k+1 letters is not reduced; the initial segment u of k letters is reduced. If the next letter a were not a right descent of P(u), then l(P(u')) = k+1 and u' would be reduced. So a is a right descent, and exchangeCondition_right deletes one letter j < k of u with P(u)*s_a = P(u without j). So P(w) is the product of w without the letters j and k.

exists_isReduced_sublist. Induction on the number of letters. If w is reduced, take w itself. If not, deletionCondition gives a word with two letters less and the same product; the induction gives a reduced word that is a subword of it, and so of w.

=== STATEMENTS
* IsReduced.isChain_ne : For a Coxeter system over any index set B with group W: if a word (a list of elements of B) is reduced, then any two consecutive letters of it are different.
  AI reader verdict: FAITHFUL
* exchangeCondition : Let w be a reduced word of a Coxeter system and i in B such that the simple reflection s_i is a left descent of the product P(w), that is l(s_i*P(w)) < l(P(w)). Then there is a position j, 0 <= j < number of letters of w, such that s_i*P(w) = P(w') and w' is reduced, where w' is w with the letter at the position j deleted. (Positions start at 0. W and B can be infinite.)
  AI reader verdict: FAITHFUL
* exchangeCondition_right : Let w be a reduced word of a Coxeter system and i in B such that s_i is a right descent of P(w), that is l(P(w)*s_i) < l(P(w)). Then there is a position j, 0 <= j < number of letters of w, such that P(w)*s_i = P(w') and w' is reduced, where w' is w with the letter at the position j deleted.
  AI reader verdict: FAITHFUL
* exists_isReduced_sublist : For every word w of a Coxeter system there is a word v that is obtained from w by deleting letters (possibly none, the order is kept), is reduced, and has the same product P(v) = P(w).
  AI reader verdict: FAITHFUL
-/

/-! # The strong exchange condition

Changed copy of a part of the file TauCeti/GroupTheory/Coxeter/StrongExchange.lean of
github.com/TauCetiProject/TauCeti, commit cebc9b6046b14d2bd8d1c1088707109cdbac3a77: another namespace, and only a part of the declarations. -/

namespace F2.CoxParabolic

open CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local prefix:100 "ℓ " => cs.length

local prefix:100 "π " => cs.wordProd

local prefix:100 "ris " => cs.rightInvSeq

local prefix:100 "lis " => cs.leftInvSeq

section Reduced

variable {cs}

/-- **A reduced word has no two adjacent equal letters.** Deleting such a pair leaves the product
unchanged and the word shorter, so the original word was not of minimal length. -/
theorem IsReduced.isChain_ne {ω : List B} (hω : cs.IsReduced ω) : ω.IsChain (· ≠ ·) := by
  revert hω
  induction ω with
  | nil => intro _; simp
  | cons a ρ ih =>
      cases ρ with
      | nil => intro _; simp
      | cons b τ =>
          intro hω
          have hρ : cs.IsReduced (b :: τ) := by simpa using hω.drop 1
          refine List.isChain_cons_cons.mpr ⟨?_, ih hρ⟩
          rintro rfl
          have hprod : π (a :: a :: τ) = π τ := by
            rw [cs.wordProd_cons, cs.wordProd_cons, cs.simple_mul_simple_cancel_left]
          have hle := cs.length_wordProd_le τ
          have heq := hω.eq
          rw [hprod] at heq
          simp only [List.length_cons] at heq
          omega

end Reduced

/-! ### The reflection cocycle -/
/- The proof of the strong exchange condition below is the classical one, through the reflection
cocycle. Since a reflection `t` moves under conjugation as a word is read off, the number of
occurrences of `t` in an inversion sequence is not visibly a function of `π ω` alone; but its
parity is. The mechanism is a `W`-action on `W × ZMod 2`, generated by the involutions
`σ_i (w, e) = (s_i * w * s_i, e + [w = s_i])`,
which satisfy the braid relations, hence assemble into a group homomorphism
`W →* Equiv.Perm (W × ZMod 2)` by `CoxeterSystem.lift`. Reading a word letter by letter shows that
`w` moves to `π ω * w * (π ω)⁻¹` while the `ZMod 2` coordinate accumulates the parity of the number
of occurrences of `w` in `cs.rightInvSeq ω`, so that parity depends only on `π ω`. Writing
`η (v, t)` for it, the resulting function satisfies the cocycle identity
`η (u * v, t) = η (u, v * t * v⁻¹) + η (v, t)`.
Two facts about `η` then give the theorem: if `η (v, t) = 1` then `t` occurs in the inversion
sequence of any reduced word for `v`, so `ℓ (v * t) < ℓ v`; and `η (t, t) = 1` for every reflection
`t`, a formal consequence of the cocycle identity and of `η (s_i, s_i) = 1`. Together these force
the converse: if `η (v, t)` were `0` then `η (v * t, t) = η (v, t) + η (t, t) = 1`, so `t` would be
a right inversion of both `v` and `v * t`, which `IsReflection.not_isRightInversion_mul_left_iff`
forbids.
The braid relation for the `σ_i` is where the Coxeter matrix enters. For `m = M i i'`, the `2 * m`
entries of the left inversion sequence of the alternating word of length `2 * m` in `i'` and `i`
are `s_{i'} * (s_i * s_{i'}) ^ k` for `k < 2 * m`; since `(s_i * s_{i'}) ^ m = 1` this list repeats
after `m` steps, so it is a list concatenated with itself and every reflection occurs in it an even
number of times.
This machinery is kept private: what it computes is determined by the membership statements
exported below, and it needs `DecidableEq W`, which none of those statements do. -/
theorem simple_conj_conj (i : B) (w : W) :
    cs.simple i * (cs.simple i * w * cs.simple i) * cs.simple i = w := by
  rw [mul_assoc (cs.simple i) w, cs.simple_mul_simple_cancel_left,
    cs.simple_mul_simple_cancel_right]

theorem simple_conj_eq_simple_iff (i : B) (w : W) :
    cs.simple i * w * cs.simple i = cs.simple i ↔ w = cs.simple i := by
  constructor
  · intro h
    have h' := congrArg (fun x ↦ cs.simple i * x * cs.simple i) h
    simpa [simple_conj_conj cs i w, cs.simple_mul_simple_self i] using h'
  · rintro rfl
    rw [cs.simple_mul_simple_self, one_mul]

/-- The `2 * m` entries of the left inversion sequence of an alternating word of length `2 * m`
repeat after `m` steps, once `(s_i * s_{i'}) ^ m = 1`, so the sequence is a list concatenated with
itself. -/
theorem leftInvSeq_alternatingWord_two_mul (i i' : B) {m : ℕ}
    (hm : (cs.simple i * cs.simple i') ^ m = 1) :
    lis (CoxeterSystem.alternatingWord i' i (2 * m))
      = ((List.range m).map fun k ↦ cs.simple i' * (cs.simple i * cs.simple i') ^ k)
        ++ ((List.range m).map fun k ↦ cs.simple i' * (cs.simple i * cs.simple i') ^ k) := by
  have hlen : (lis (CoxeterSystem.alternatingWord i' i (2 * m))).length = 2 * m := by
    rw [cs.length_leftInvSeq, CoxeterSystem.length_alternatingWord]
  have hentry : ∀ n : ℕ, π (CoxeterSystem.alternatingWord i i' (2 * n + 1))
      = cs.simple i' * (cs.simple i * cs.simple i') ^ n := by
    intro n
    have hodd : ¬ Even (2 * n + 1) := by simp
    have hdiv : (2 * n + 1) / 2 = n := by omega
    rw [cs.prod_alternatingWord_eq_mul_pow]
    simp [hodd, hdiv]
  refine List.ext_getElem (by rw [hlen]; simp; omega) fun k h₁ h₂ ↦ ?_
  rw [hlen] at h₁
  rw [cs.getElem_leftInvSeq_alternatingWord i' i m k h₁, hentry k]
  rcases lt_or_ge k m with hk | hk
  · rw [List.getElem_append_left (by simpa using hk)]
    simp
  · have hk' : k = (k - m) + m := by omega
    have hpow : (cs.simple i * cs.simple i') ^ (k - m) = (cs.simple i * cs.simple i') ^ k := by
      conv_rhs => rw [hk']
      rw [pow_add, hm, mul_one]
    rw [List.getElem_append_right (by simpa using hk)]
    simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
    rw [hpow]

section Cocycle

variable [DecidableEq W]

/-- The involution of `W × ZMod 2` attached to a simple reflection: it conjugates the first
coordinate and flips the second exactly at the simple reflection itself. -/
def reflectionSwapFun (i : B) (p : W × ZMod 2) : W × ZMod 2 :=
  (cs.simple i * p.1 * cs.simple i, p.2 + if p.1 = cs.simple i then 1 else 0)

theorem reflectionSwapFun_involutive (i : B) :
    Function.Involutive (reflectionSwapFun cs i) := by
  rintro ⟨w, e⟩
  have hz : ∀ e x : ZMod 2, e + x + x = e := by decide
  simp only [reflectionSwapFun, simple_conj_eq_simple_iff cs i w, simple_conj_conj cs i w,
    Prod.mk.injEq, true_and]
  exact hz _ _

/-- The permutation of `W × ZMod 2` attached to a simple reflection. -/
def reflectionSwap (i : B) : Equiv.Perm (W × ZMod 2) :=
  (reflectionSwapFun_involutive cs i).toPerm _

theorem reflectionSwap_apply (i : B) (p : W × ZMod 2) :
    reflectionSwap cs i p
      = (cs.simple i * p.1 * cs.simple i, p.2 + if p.1 = cs.simple i then 1 else 0) := (rfl)

/-- Reading a word letter by letter: the composite of the permutations attached to its letters
conjugates the first coordinate by the word, and adds to the second the parity of the number of
occurrences of the first coordinate in the right inversion sequence of the word. -/
theorem prod_map_reflectionSwap_apply (ω : List B) (w : W) (e : ZMod 2) :
    (ω.map (reflectionSwap cs)).prod (w, e)
      = (π ω * w * (π ω)⁻¹, e + (((ris ω).count w : ℕ) : ZMod 2)) := by
  induction ω generalizing w e with
  | nil => simp
  | cons i ω ih =>
    -- Mathlib has no `rightInvSeq_cons`, so the defining equation is unfolded here.
    have hris : ris (i :: ω) = ((π ω)⁻¹ * cs.simple i * π ω) :: ris ω := by
      simp [CoxeterSystem.rightInvSeq]
    have hiff : (π ω * w * (π ω)⁻¹ = cs.simple i) ↔ ((π ω)⁻¹ * cs.simple i * π ω = w) := by
      constructor
      · intro h; rw [← h]; group
      · intro h; rw [← h]; group
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih, reflectionSwap_apply, hris]
    refine Prod.ext ?_ ?_
    · simp only [cs.wordProd_cons, mul_inv_rev, cs.inv_simple]
      group
    · simp only [List.count_cons, beq_iff_eq, Nat.cast_add,
        apply_ite ((↑) : ℕ → ZMod 2), Nat.cast_one, Nat.cast_zero, hiff]
      ring

/-- The permutations attached to the simple reflections satisfy the braid relations, so they lift
to an action of the whole Coxeter group. -/
theorem isLiftable_reflectionSwap : M.IsLiftable (reflectionSwap cs) := by
  intro i i'
  have hm : (cs.simple i * cs.simple i') ^ M i i' = 1 := cs.simple_mul_simple_pow i i'
  have hprod : ((CoxeterSystem.alternatingWord i i' (2 * M i i')).map
      (reflectionSwap cs)).prod = (reflectionSwap cs i * reflectionSwap cs i') ^ M i i' := by
    simp [prod_map_alternatingWord]
  have hword : π (CoxeterSystem.alternatingWord i i' (2 * M i i')) = 1 := by
    rw [CoxeterSystem.wordProd]
    simp [prod_map_alternatingWord, hm]
  have hseq : ris (CoxeterSystem.alternatingWord i i' (2 * M i i'))
      = (lis (CoxeterSystem.alternatingWord i' i (2 * M i i'))).reverse := by
    rw [← cs.rightInvSeq_reverse, reverse_alternatingWord_two_mul]
  refine Equiv.ext fun p ↦ ?_
  obtain ⟨w, e⟩ := p
  rw [← hprod, prod_map_reflectionSwap_apply, hword, hseq, List.count_reverse,
    leftInvSeq_alternatingWord_two_mul cs i i' hm, List.count_append, Nat.cast_add,
    CharTwo.add_self_eq_zero]
  simp

/-- The action of the Coxeter group on `W × ZMod 2` generated by the `reflectionSwap`. -/
noncomputable def reflectionSwapHom : W →* Equiv.Perm (W × ZMod 2) :=
  cs.lift ⟨reflectionSwap cs, isLiftable_reflectionSwap cs⟩

/-- The **reflection parity** of `t` at `v`: the parity of the number of occurrences of `t` in the
right inversion sequence of any word spelling `v`. -/
noncomputable def reflectionParity (v t : W) : ZMod 2 :=
  (reflectionSwapHom cs v (t, 0)).2

theorem reflectionSwapHom_wordProd (ω : List B) :
    reflectionSwapHom cs (π ω) = (ω.map (reflectionSwap cs)).prod := by
  rw [CoxeterSystem.wordProd, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ ↦ cs.lift_apply_simple _ i)

theorem reflectionParity_wordProd (ω : List B) (t : W) :
    reflectionParity cs (π ω) t = (((ris ω).count t : ℕ) : ZMod 2) := by
  simp only [reflectionParity, reflectionSwapHom_wordProd, prod_map_reflectionSwap_apply]
  simp

theorem reflectionSwapHom_apply (v : W) (p : W × ZMod 2) :
    reflectionSwapHom cs v p = (v * p.1 * v⁻¹, p.2 + reflectionParity cs v p.1) := by
  obtain ⟨w, e⟩ := p
  obtain ⟨ω, -, rfl⟩ := cs.exists_isReduced v
  simp only [reflectionParity, reflectionSwapHom_wordProd, prod_map_reflectionSwap_apply]
  simp

theorem reflectionParity_one (t : W) : reflectionParity cs 1 t = 0 := by
  simp [reflectionParity]

theorem reflectionParity_mul (u v t : W) :
    reflectionParity cs (u * v) t
      = reflectionParity cs u (v * t * v⁻¹) + reflectionParity cs v t := by
  have h : reflectionSwapHom cs (u * v) (t, 0)
      = reflectionSwapHom cs u (reflectionSwapHom cs v (t, 0)) := by
    rw [map_mul, Equiv.Perm.mul_apply]
  have h2 := congrArg Prod.snd h
  rw [reflectionSwapHom_apply cs (u * v) (t, 0), reflectionSwapHom_apply cs v (t, 0),
    reflectionSwapHom_apply cs u] at h2
  simpa [add_comm] using h2

theorem reflectionParity_inv (v t : W) :
    reflectionParity cs v⁻¹ (v * t * v⁻¹) = reflectionParity cs v t := by
  have h : reflectionParity cs (v⁻¹ * v) t = 0 := by rw [inv_mul_cancel, reflectionParity_one]
  rw [reflectionParity_mul] at h
  have h2 : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
  exact h2 _ _ h

theorem reflectionParity_simple_self (i : B) :
    reflectionParity cs (cs.simple i) (cs.simple i) = 1 := by
  rw [reflectionParity, reflectionSwapHom, cs.lift_apply_simple, reflectionSwap_apply]
  simp

/-- **The reflection parity of a reflection at itself is `1`.** This is a formal consequence of the
cocycle identity together with the corresponding statement for a simple reflection. -/
theorem reflectionParity_self_of_isReflection {t : W} (ht : cs.IsReflection t) :
    reflectionParity cs t t = 1 := by
  obtain ⟨v, i, rfl⟩ := ht
  have hsplit : v * (cs.simple i * v⁻¹) = v * cs.simple i * v⁻¹ := by group
  have hconj : cs.simple i * v⁻¹ * (v * cs.simple i * v⁻¹) * (cs.simple i * v⁻¹)⁻¹
      = cs.simple i := by group
  have hconj' : v⁻¹ * (v * cs.simple i * v⁻¹) * v⁻¹⁻¹ = cs.simple i := by group
  have key1 := reflectionParity_mul cs v (cs.simple i * v⁻¹) (v * cs.simple i * v⁻¹)
  rw [hsplit, hconj] at key1
  have key2 := reflectionParity_mul cs (cs.simple i) v⁻¹ (v * cs.simple i * v⁻¹)
  rw [hconj', reflectionParity_simple_self, reflectionParity_inv] at key2
  rw [key1, key2]
  generalize reflectionParity cs v (cs.simple i) = x
  revert x
  decide

/-- A reflection of parity `1` is a right inversion: it occurs in the right inversion sequence of
any reduced word, and Mathlib's `CoxeterSystem.isRightInversion_of_mem_rightInvSeq` reads off the
length drop. -/
theorem isRightInversion_of_reflectionParity {v t : W}
    (h : reflectionParity cs v t = 1) : cs.IsRightInversion v t := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced v
  rw [reflectionParity_wordProd] at h
  refine cs.isRightInversion_of_mem_rightInvSeq hω ?_
  by_contra hmem
  rw [List.count_eq_zero.mpr hmem, Nat.cast_zero] at h
  exact zero_ne_one h

/-- Conversely, a right inversion has reflection parity `1`: were it `0`, the cocycle identity
would make the parity of `t` at `v * t` equal to `1`, so `t` would be a right inversion of `v * t`
as well as of `v`, which `CoxeterSystem.IsReflection.not_isRightInversion_mul_left_iff` forbids. -/
theorem reflectionParity_of_isRightInversion {v t : W}
    (h : cs.IsRightInversion v t) : reflectionParity cs v t = 1 := by
  by_contra hne
  have h0 : reflectionParity cs v t = 0 := by
    revert hne
    generalize reflectionParity cs v t = x
    revert x
    decide
  have he : t * t * t⁻¹ = t := by rw [h.1.mul_self, one_mul, h.1.inv]
  have hvt : reflectionParity cs (v * t) t = 1 := by
    rw [reflectionParity_mul, he, h0, reflectionParity_self_of_isReflection cs h.1, zero_add]
  exact h.1.not_isRightInversion_mul_left_iff.mpr h (isRightInversion_of_reflectionParity cs hvt)

end Cocycle

/-! ### The inversion sequence lists the inversions -/
/-- **Every right inversion occurs in the right inversion sequence** of any word spelling the
element. This is the strong exchange condition in its membership form; no reducedness is needed. -/
theorem mem_rightInvSeq_of_isRightInversion (ω : List B) {t : W}
    (ht : cs.IsRightInversion (π ω) t) : t ∈ ris ω := by
  classical
  by_contra hmem
  have hp := reflectionParity_of_isRightInversion cs ht
  rw [reflectionParity_wordProd, List.count_eq_zero.mpr hmem, Nat.cast_zero] at hp
  exact zero_ne_one hp

/-- **Every left inversion occurs in the left inversion sequence** of any word spelling the
element. -/
theorem mem_leftInvSeq_of_isLeftInversion (ω : List B) {t : W}
    (ht : cs.IsLeftInversion (π ω) t) : t ∈ lis ω := by
  rw [← List.mem_reverse, ← cs.rightInvSeq_reverse]
  refine mem_rightInvSeq_of_isRightInversion cs _ ?_
  rwa [cs.wordProd_reverse, CoxeterSystem.isRightInversion_inv_iff]

/-! ### The strong exchange condition -/
/-- **The strong exchange condition.** If a reflection `t` shortens the element spelled by the word
`ω` on the left, then `t * π ω` is spelled by `ω` with one letter deleted. The word `ω` need not be
reduced. -/
theorem strongExchange {ω : List B} {t : W} (ht : cs.IsLeftInversion (π ω) t) :
    ∃ j < ω.length, t * π ω = π (ω.eraseIdx j) := by
  obtain ⟨j, hj, hjt⟩ := List.mem_iff_getElem.mp (mem_leftInvSeq_of_isLeftInversion cs ω ht)
  rw [cs.length_leftInvSeq] at hj
  refine ⟨j, hj, ?_⟩
  rw [← hjt, ← List.getD_eq_getElem (lis ω) 1 (by rw [cs.length_leftInvSeq]; exact hj),
    cs.getD_leftInvSeq_mul_wordProd]

/-- **The strong exchange condition**, in the form for multiplication on the right. -/
theorem strongExchange_right {ω : List B} {t : W} (ht : cs.IsRightInversion (π ω) t) :
    ∃ j < ω.length, π ω * t = π (ω.eraseIdx j) := by
  obtain ⟨j, hj, hjt⟩ := List.mem_iff_getElem.mp (mem_rightInvSeq_of_isRightInversion cs ω ht)
  rw [cs.length_rightInvSeq] at hj
  refine ⟨j, hj, ?_⟩
  rw [← hjt, ← List.getD_eq_getElem (ris ω) 1 (by rw [cs.length_rightInvSeq]; exact hj),
    cs.wordProd_mul_getD_rightInvSeq]

/-- **The exchange condition**: if a simple reflection is a left descent of the element spelled by
a reduced word, then multiplying by it deletes one letter of the word, and the shortened word is
again reduced. Unlike in `strongExchange`, the length drops by exactly one here, so the hypothesis
that `ω` is reduced buys the reducedness of `ω.eraseIdx j`. -/
theorem exchangeCondition {ω : List B} (hω : cs.IsReduced ω) {i : B}
    (hi : cs.IsLeftDescent (π ω) i) :
    ∃ j < ω.length, cs.simple i * π ω = π (ω.eraseIdx j) ∧ cs.IsReduced (ω.eraseIdx j) := by
  obtain ⟨j, hj, hje⟩ :=
    strongExchange cs ((cs.isLeftInversion_simple_iff_isLeftDescent _ i).mpr hi)
  refine ⟨j, hj, hje, ?_⟩
  have hlen : (ω.eraseIdx j).length + 1 = ω.length := List.length_eraseIdx_add_one hj
  have hl : ℓ (π (ω.eraseIdx j)) + 1 = ω.length := by
    rw [← hje, cs.isLeftDescent_iff.mp hi, hω.eq]
  -- `IsReduced` is a length equation.
  exact show ℓ (π (ω.eraseIdx j)) = (ω.eraseIdx j).length from by omega

/-- **The exchange condition**, in the form for multiplication on the right. -/
theorem exchangeCondition_right {ω : List B} (hω : cs.IsReduced ω) {i : B}
    (hi : cs.IsRightDescent (π ω) i) :
    ∃ j < ω.length, π ω * cs.simple i = π (ω.eraseIdx j) ∧ cs.IsReduced (ω.eraseIdx j) := by
  obtain ⟨j, hj, hje⟩ :=
    strongExchange_right cs ((cs.isRightInversion_simple_iff_isRightDescent _ i).mpr hi)
  refine ⟨j, hj, hje, ?_⟩
  have hlen : (ω.eraseIdx j).length + 1 = ω.length := List.length_eraseIdx_add_one hj
  have hl : ℓ (π (ω.eraseIdx j)) + 1 = ω.length := by
    rw [← hje, cs.isRightDescent_iff.mp hi, hω.eq]
  -- `IsReduced` is a length equation.
  exact show ℓ (π (ω.eraseIdx j)) = (ω.eraseIdx j).length from by omega

/-! ### The deletion condition -/
/-- **The deletion condition**: a word that is not reduced spells the same element as the word with
two of its letters deleted. -/
theorem deletionCondition {ω : List B} (hω : ¬ cs.IsReduced ω) :
    ∃ j k, j < k ∧ k < ω.length ∧ π ω = π ((ω.eraseIdx k).eraseIdx j) := by
  classical
  have hex : ∃ k, ¬ cs.IsReduced (List.take (k + 1) ω) :=
    ⟨ω.length, by rwa [List.take_of_length_le (by omega)]⟩
  set k := Nat.find hex
  have hk : ¬ cs.IsReduced (List.take (k + 1) ω) := Nat.find_spec hex
  have hred : cs.IsReduced (List.take k ω) := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0]
      simp [CoxeterSystem.IsReduced]
    · have h := Nat.find_min hex (m := k - 1) (by omega)
      have hk1 : k - 1 + 1 = k := by omega
      rw [not_not, hk1] at h
      exact h
  have hklt : k < ω.length := by
    by_contra hcon
    rw [List.take_of_length_le (by omega)] at hred
    exact hω hred
  have hlenk : (List.take k ω).length = k := by rw [List.length_take]; omega
  have hlen1 : (List.take (k + 1) ω).length = k + 1 := by rw [List.length_take]; omega
  have hprod : π (List.take (k + 1) ω) = π (List.take k ω) * cs.simple ω[k] := by
    rw [← List.take_concat_get hklt, List.concat_eq_append, cs.wordProd_append,
      cs.wordProd_singleton]
  have hdesc : cs.IsRightDescent (π (List.take k ω)) ω[k] := by
    by_contra hcon
    rw [cs.not_isRightDescent_iff] at hcon
    -- `IsReduced` is a length equation, so the prefix of length `k + 1` would be reduced.
    exact hk (show ℓ (π (List.take (k + 1) ω)) = (List.take (k + 1) ω).length from by
      rw [hprod, hcon, hred.eq, hlenk, hlen1])
  obtain ⟨j, hj, hje, -⟩ := exchangeCondition_right cs hred hdesc
  rw [hlenk] at hj
  refine ⟨j, k, hj, hklt, ?_⟩
  have hera : (ω.eraseIdx k).eraseIdx j
      = ((List.take k ω).eraseIdx j) ++ List.drop (k + 1) ω := by
    rw [List.eraseIdx_eq_take_drop_succ ω k,
      List.eraseIdx_append_of_lt_length (by rw [hlenk]; exact hj)]
  rw [hera, cs.wordProd_append, ← hje, ← hprod, ← cs.wordProd_append, List.take_append_drop]

/-- **Every word has a reduced sublist spelling the same element.** This shrinks an arbitrary word
to a reduced one without leaving the sublists of the original, so a subword of a given word can
always be taken to be a reduced word for the element it spells. -/
theorem exists_isReduced_sublist (ω : List B) :
    ∃ σ : List B, σ.Sublist ω ∧ cs.IsReduced σ ∧ π σ = π ω := by
  suffices H : ∀ n : ℕ, ∀ ω : List B, ω.length ≤ n →
      ∃ σ : List B, σ.Sublist ω ∧ cs.IsReduced σ ∧ π σ = π ω from H ω.length ω le_rfl
  intro n
  induction n with
  | zero =>
    intro ω hω
    -- A word of length zero is empty, and the empty word is reduced.
    obtain rfl : ω = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hω)
    exact ⟨[], List.Sublist.refl [], by simp [CoxeterSystem.IsReduced], rfl⟩
  | succ n ih =>
    intro ω hω
    by_cases hred : cs.IsReduced ω
    · exact ⟨ω, List.Sublist.refl ω, hred, rfl⟩
    obtain ⟨j, k, -, hk, hprod⟩ := deletionCondition cs hred
    have hlen : ((ω.eraseIdx k).eraseIdx j).length ≤ n := by
      have h₁ := (List.eraseIdx_sublist (ω.eraseIdx k) j).length_le
      have h₂ := List.length_eraseIdx_add_one hk
      omega
    obtain ⟨σ, hσ, hσred, hσprod⟩ := ih ((ω.eraseIdx k).eraseIdx j) hlen
    exact ⟨σ, hσ.trans ((List.eraseIdx_sublist (ω.eraseIdx k) j).trans
      (List.eraseIdx_sublist ω k)), hσred, by rw [hσprod, ← hprod]⟩

end F2.CoxParabolic
