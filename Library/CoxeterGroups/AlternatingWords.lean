/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Coxeter.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. For two letters i, i' the alternating word A(i, i'; m) is the word of length m in which i and i' alternate and whose LAST letter is i'. So A(i, i'; 3) = i' i i' and A(i, i'; 4) = i i' i i'. The word gets one letter in front in the step from m to m + 1: this letter is i' if m is even and i if m is odd. No Coxeter matrix enters.

prod_map_alternatingWord. Let f send the letters to a monoid, and write a = f(i), b = f(i'). The claim is: the product of f along A(i, i'; m) is (a b)^(m/2) for even m and b (a b)^((m-1)/2) for odd m. Induction on m. For m = 0 the product is 1. If m is even, then A(i, i'; m + 1) = i' A(i, i'; m), so the product is b (a b)^(m/2), and m + 1 is odd with the same integer part of the half. If m is odd, then A(i, i'; m + 1) = i A(i, i'; m), so the product is a b (a b)^((m-1)/2) = (a b)^((m+1)/2). This is the claim for m + 1.

reverse_alternatingWord_two_mul. A word of even length 2(m + 1) can be cut at both ends: A(i, i'; 2(m + 1)) = i i' A(i, i'; 2m) (alternatingWord_two_mul_succ) and A(i, i'; 2(m + 1)) = A(i, i'; 2m) i i' (alternatingWord_two_mul_succ'). Induction on m: for m = 0 both sides are the empty word. The reversal of A(i, i'; 2m) i i' is i' i followed by the reversal of A(i, i'; 2m), which is i' i A(i', i; 2m) by the induction hypothesis, and this is A(i', i; 2(m + 1)) by the first formula with the letters exchanged.

=== STATEMENTS
* prod_map_alternatingWord : For every monoid N, every map f from a set of letters to N, all letters i, i' (equal letters are allowed) and every natural number m: the product of f along the alternating word of length m in i, i' that ends with i' is e (f(i) f(i'))^(q), where q is the integer part of m/2, e = 1 if m is even, and e = f(i') if m is odd. No relation on the values of f is assumed.
  AI reader verdict: FAITHFUL
* reverse_alternatingWord_two_mul : For all letters i, i' and every natural number m: the reversal of the alternating word of length 2m in i, i' that ends with i' is the alternating word of length 2m in i', i that ends with i.
  AI reader verdict: FAITHFUL
-/

/-! # Alternating words

Changed copy of a part of the file TauCeti/GroupTheory/Coxeter/Basic.lean of
github.com/TauCetiProject/TauCeti, commit cebc9b6046b14d2bd8d1c1088707109cdbac3a77: another namespace, and only a part of the declarations. -/

namespace F2.CoxParabolic

variable {B N : Type*} [Monoid N]

/-- An alternating word of length `m`, evaluated through any family `f`. Unlike
`CoxeterSystem.prod_alternatingWord_eq_mul_pow`, which evaluates the word at the simple reflections
of a Coxeter system, this holds for an arbitrary family, so it is available while checking that a
family satisfies the braid relations. -/
theorem prod_map_alternatingWord (f : B → N) (i i' : B) (m : ℕ) :
    ((CoxeterSystem.alternatingWord i i' m).map f).prod
      = (if Even m then 1 else f i') * (f i * f i') ^ (m / 2) := by
  induction m with
  | zero => simp [CoxeterSystem.alternatingWord]
  | succ m ih =>
    rw [CoxeterSystem.alternatingWord_succ', List.map_cons, List.prod_cons, ih]
    by_cases hm : Even m
    · have h₁ : ¬ Even (m + 1) := by simp [hm, parity_simps]
      have h₂ : (m + 1) / 2 = m / 2 := Nat.succ_div_of_not_dvd <| by rwa [← even_iff_two_dvd]
      simp [hm, h₁, h₂]
    · have h₁ : Even (m + 1) := by simp [hm, parity_simps]
      have h₂ : (m + 1) / 2 = m / 2 + 1 := Nat.succ_div_of_dvd h₁.two_dvd
      simp [hm, h₁, h₂, ← pow_succ', ← mul_assoc]

/-! ### Alternating words of even length -/
/-- The alternating word of length `2 * (m + 1)` is the two letters `i`, `i'` followed by the
alternating word of length `2 * m`. -/
private theorem alternatingWord_two_mul_succ (i i' : B) (m : ℕ) :
    CoxeterSystem.alternatingWord i i' (2 * (m + 1))
      = i :: i' :: CoxeterSystem.alternatingWord i i' (2 * m) := by
  have h : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
  rw [h, CoxeterSystem.alternatingWord_succ', CoxeterSystem.alternatingWord_succ']
  simp

/-- The same word read from the other end: the alternating word of length `2 * (m + 1)` is the
alternating word of length `2 * m` followed by the two letters `i`, `i'`. -/
private theorem alternatingWord_two_mul_succ' (i i' : B) (m : ℕ) :
    CoxeterSystem.alternatingWord i i' (2 * (m + 1))
      = CoxeterSystem.alternatingWord i i' (2 * m) ++ [i, i'] := by
  have h : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
  rw [h, CoxeterSystem.alternatingWord_succ, CoxeterSystem.alternatingWord_succ]
  simp

/-- Reversing an alternating word of even length swaps its two letters. -/
theorem reverse_alternatingWord_two_mul (i i' : B) (m : ℕ) :
    (CoxeterSystem.alternatingWord i i' (2 * m)).reverse
      = CoxeterSystem.alternatingWord i' i (2 * m) := by
  induction m with
  | zero => simp [CoxeterSystem.alternatingWord]
  | succ m ih =>
    rw [alternatingWord_two_mul_succ' i i' m, alternatingWord_two_mul_succ i' i m]
    simp [ih]

variable {W : Type*} [Group W] {M : CoxeterMatrix B}

end F2.CoxParabolic
