/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.CoxeterGroups.ParabolicCosets

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. A(i, i'; m) is the word of length m in which the letters i, i' alternate and whose last letter is i'. A word is reduced if no shorter word has the same product in the Coxeter group.

Step 1 (eq_alternatingWord_aux, eq_alternatingWord_of_forall_mem_pair). Let u be a word whose letters are all i or i', in which no two adjacent letters are equal, and whose last letter, if u is not empty, is i'. Then u = A(i, i'; |u|). Induction on the length n, for all pairs i, i' at once. The empty word is clear. Let u = v i' have length n + 1. The last letter of v, if there is one, is not i', so it is i. So v is a word of length n in the same two letters without adjacent equal letters whose last letter is i, and v = A(i', i; n) by induction with the letters exchanged. Hence u = A(i', i; n) i' = A(i, i'; n + 1).

Step 2 (eq_alternatingWord_or_of_forall_mem_pair). Without the condition on the last letter: the empty word is A(i, i'; 0). Otherwise the last letter is i or i', and step 1 gives A(i', i; |u|) or A(i, i'; |u|).

Step 3 (eq_alternatingWord_or_of_isReduced). A reduced word has no two adjacent equal letters, because s_j s_j = 1 and the two letters could be left out (IsReduced.isChain_ne). So step 2 applies.

=== STATEMENTS
* eq_alternatingWord_or_of_isReduced : Let (W, S) be a Coxeter system, i and i' two indices, and u a reduced word all of whose letters are i or i'. Then u is the alternating word in i, i' of its length that ends with i', or the alternating word of its length that ends with i. The indices i, i' are not assumed to be different, and W may be infinite. The two cases do not exclude each other: for the empty word both hold.
  AI reader verdict: FAITHFUL
-/

/-! # Standard parabolic subgroups of rank two

Changed copy of a part of the file TauCeti/GroupTheory/Coxeter/Dihedral.lean of
github.com/TauCetiProject/TauCeti, commit cebc9b6046b14d2bd8d1c1088707109cdbac3a77: another namespace, and only a part of the declarations. -/

namespace F8.Dih.Port

open CoxeterSystem F2.CoxParabolic

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local prefix:100 "s " => cs.simple

local prefix:100 "π " => cs.wordProd

local prefix:100 "ℓ " => cs.length

/-! ### Words in two letters -/
/-- The inductive core of `eq_alternatingWord_of_forall_mem_pair`, with the length
of the word made explicit so that the induction may exchange the two letters. -/
private theorem eq_alternatingWord_aux :
    ∀ (n : ℕ) (i i' : B) (ω : List B), ω.length = n → (∀ j ∈ ω, j = i ∨ j = i') →
      ω.IsChain (· ≠ ·) → (∀ j ∈ ω.getLast?, j = i') → ω = alternatingWord i i' n := by
  intro n
  induction n with
  | zero =>
      intro i i' ω hlen _ _ _
      rw [List.length_eq_zero_iff] at hlen
      simp [hlen, alternatingWord]
  | succ n ih =>
      intro i i' ω hlen hmem hchain hlast
      obtain rfl | ⟨σ, a, rfl⟩ := List.eq_nil_or_concat' ω
      · simp at hlen
      have ha : i' = a := (hlast a (by simp)).symm
      subst ha
      have hσlen : σ.length = n := by simpa using hlen
      obtain ⟨hσchain, -, hjoin⟩ := List.isChain_append.mp hchain
      have hσ : σ = alternatingWord i' i n := by
        refine ih i' i σ hσlen (fun j hj => (hmem j (by simp [hj])).symm) hσchain ?_
        intro j hj
        have hjne : j ≠ i' := hjoin j hj i' (by simp)
        have hjmem : j ∈ σ := List.mem_of_mem_getLast? hj
        exact (hmem j (by simp [hjmem])).resolve_right hjne
      rw [alternatingWord_succ, hσ]
      simp

/-- **A list in two letters with no adjacent repetition is an alternating word.** If every letter
of `ω` is `i` or `i'`, no two adjacent letters are equal, and the last letter is `i'`, then `ω` is
the alternating word of its own length ending in `i'`. -/
theorem eq_alternatingWord_of_forall_mem_pair {i i' : B} {ω : List B}
    (hmem : ∀ j ∈ ω, j = i ∨ j = i') (hchain : ω.IsChain (· ≠ ·))
    (hlast : ∀ j ∈ ω.getLast?, j = i') : ω = alternatingWord i i' ω.length :=
  eq_alternatingWord_aux ω.length i i' ω rfl hmem hchain hlast

/-- **A list in two letters with no adjacent repetition is one of the two alternating words of its
length.** Which of the two it is, is decided by its last letter. -/
theorem eq_alternatingWord_or_of_forall_mem_pair {i i' : B} {ω : List B}
    (hmem : ∀ j ∈ ω, j = i ∨ j = i') (hchain : ω.IsChain (· ≠ ·)) :
    ω = alternatingWord i i' ω.length ∨ ω = alternatingWord i' i ω.length := by
  rcases hgl : ω.getLast? with - | a
  · have hnil : ω = [] := List.getLast?_eq_none_iff.mp hgl
    subst hnil
    exact Or.inl (by simp [alternatingWord])
  · have hamem : a ∈ ω.getLast? := by simp [hgl]
    have hlast : ∀ j ∈ ω.getLast?, j = a := by
      intro j hj
      rw [hgl, Option.mem_some_iff] at hj
      exact hj.symm
    rcases hmem a (List.mem_of_mem_getLast? hamem) with rfl | rfl
    · exact Or.inr (eq_alternatingWord_of_forall_mem_pair (fun j hj => (hmem j hj).symm) hchain
        hlast)
    · exact Or.inl (eq_alternatingWord_of_forall_mem_pair hmem hchain hlast)

/-! ### Elements of a rank-two standard parabolic subgroup -/
/-- A reduced word all of whose letters are `i` or `i'` is one of the two alternating words of its
length. -/
theorem eq_alternatingWord_or_of_isReduced {i i' : B} {ω : List B} (hω : cs.IsReduced ω)
    (hmem : ∀ j ∈ ω, j = i ∨ j = i') :
    ω = alternatingWord i i' ω.length ∨ ω = alternatingWord i' i ω.length :=
  eq_alternatingWord_or_of_forall_mem_pair hmem (F2.CoxParabolic.IsReduced.isChain_ne hω)

end F8.Dih.Port
