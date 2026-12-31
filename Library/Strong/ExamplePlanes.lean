/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Strong.EverySystem
public import Library.Strong.Fibres

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: the part "The four parking functions over v" of Example 2.1 of "The Strong Parking Conjecture for reflection groups" (the two multiplicities in the plane x = y and on the line x = y = z).

OBJECTS. T is the map of C^3 with the coordinates x^5 + 2 x y^2 z^2, y^5 + 2 y x^2 z^2, z^5 + 2 z x^2 y^2. A linear subspace E of C^n has linear coordinates B, A if A B = 1 and E is the image of B; the restriction of T to E in these coordinates is y |-> A T(B y). For a map T of C^r into itself with polynomial coordinates, mult(T, v) is the dimension over C of the local ring at v of the quotient of the polynomial ring by the polynomials T_i - x_i. The number s satisfies 3 s^4 = 1, and v = (s,s,s).

1. coord2. The plane E = {x_0 = x_1} has the coordinates B(a,b) = (a,a,b) and A(x) = (x_0, x_2). Then A B = 1, and x is in E exactly when x = (a,a,b) with a = x_0, b = x_2.

2. coord1. The line {x_0 = x_1 = x_2} has the coordinates B(a) = (a,a,a) and A(x) = x_0. The proof is the same.

3. I4. (i^k)^4 = (i^4)^k = 1.

4. test_C2. In the coordinates (a,b) the restriction of T to the plane is R(a,b) = (a^5 + 2 a^3 b^2, b^5 + 2 b a^4), because the first coordinate at (a,a,b) is a^5 + 2 a a^2 b^2 and the third is b^5 + 2 b a^2 a^2. Both forms have degree 5. Their only common zero is 0: if a is not 0, the first gives a^2 = -2 b^2, and then the second gives b^5 + 8 b^5 = 0, so b = 0 and a = 0; if a = 0, then b^5 = 0. So the quotient ring for the fixed points has dimension 5^2 = 25, and the multiplicities of different fixed points add up to at most 25.
Here are 17 different fixed points: (0,0); (0, i^k) and (i^k, 0) for k = 0,1,2,3; and (i^k s, i^k s) and (i^k s, -i^k s) for k = 0,1,2,3. For the last eight, a^2 = b^2 and 3a^4 = 1, so a^5 + 2a^3 b^2 = 3a^5 = a, and b^5 + 2 b a^4 = 3 a^4 b = b. Each fixed point has multiplicity at least 1. At the last eight points the vector (a, -2b) is fixed by the differential of R: the first coordinate is (5a^4 + 6 a^2 b^2) a + (4 a^3 b)(-2b) = 11 a^5 - 8 a^5 = 3a^5 = a, and the second is (8 b a^3) a + (5 b^4 + 2 a^4)(-2b) = 8 a^4 b - 14 a^4 b = -6 a^4 b = -2b. So 1 is an eigenvalue of the differential there, and by the criterion mult_eq_one_iff the multiplicity is not 1, so it is at least 2. The lower bounds add up to 1 + 4 + 4 + 8 times 2 = 25. So each bound is an equality, and the multiplicity at A v = (s,s) is 2.

5. test_C3. On the line the restriction is a |-> 3 a^5. It is a form of degree 5 with the only zero 0. At a = s it has the value 3 s^5 = s, so s is a fixed point. The derivative is 15 s^4 = 5, and not 1. So the multiplicity is 1.

=== STATEMENTS
* coord2 : The matrices B (rows (1,0), (1,0), (0,1)) and A (rows (1,0,0), (0,0,1)) are linear coordinates of the plane {x in C^3 : x_0 = x_1}: A B = 1, and x is in the plane if and only if x = B y for some y in C^2.
  Reader verdict: FAITHFUL
* coord1 : The matrices B (three rows (1)) and A (the row (1,0,0)) are linear coordinates of the line {x in C^3 : x_0 = x_1 and x_1 = x_2}: A B = 1, and x is on the line if and only if x = B y for some y in C^1.
  Reader verdict: FAITHFUL
* I4 : For each natural number k, (i^k)^4 = 1, where i is the imaginary unit.
  Reader verdict: FAITHFUL
* test_C2 : For each complex s with 3 s^4 = 1: the restriction of T = (x^5 + 2xy^2z^2, y^5 + 2yx^2z^2, z^5 + 2zx^2y^2) to the plane x = y, in the coordinates of coord2, has the multiplicity 2 at the point A(s,s,s) = (s,s), as a solution of the fixed-point equation. The multiplicity is the dimension of the local ring.
  Reader verdict: FAITHFUL
* test_C3 : For each complex s with 3 s^4 = 1: the restriction of the same T to the line x = y = z, in the coordinates of coord1, has the multiplicity 1 at the point A(s,s,s) = (s).
  Reader verdict: FAITHFUL
-/

/-! # The example in rank three: multiplicities on a plane and on a line

-/

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

namespace PLF1

open PARKDEGEN ComplexParking

/-- the system of the example in rank three: `T = (x⁵ + 2 x y² z², y⁵ + 2 y x² z², z⁵ + 2 z x² y²)` -/
noncomputable def Tex : Fin 3 → MvPolynomial (Fin 3) ℂ :=
  ![X 0 ^ 5 + 2 * X 0 * X 1 ^ 2 * X 2 ^ 2, X 1 ^ 5 + 2 * X 1 * X 0 ^ 2 * X 2 ^ 2, X 2 ^ 5 + 2 * X 2 * X 0 ^ 2 * X 1 ^ 2]

/-- the fixed plane `x = y` of a transposition -/
noncomputable def plane : Submodule ℂ (Fin 3 → ℂ) where
  carrier := {x | x 0 = x 1}
  add_mem' := fun {a b} ha hb => by change a 0 + b 0 = a 1 + b 1; rw [show a 0 = a 1 from ha, show b 0 = b 1 from hb]
  zero_mem' := rfl
  smul_mem' := fun c x hx => by change c * x 0 = c * x 1; rw [show x 0 = x 1 from hx]

/-- the fixed line `x = y = z` of the cyclic group of order three and of `S_3` -/
noncomputable def diag : Submodule ℂ (Fin 3 → ℂ) where
  carrier := {x | x 0 = x 1 ∧ x 1 = x 2}
  add_mem' := fun {a b} ha hb => ⟨by change a 0 + b 0 = a 1 + b 1; rw [ha.1, hb.1], by change a 1 + b 1 = a 2 + b 2; rw [ha.2, hb.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' := fun c x hx => ⟨by change c * x 0 = c * x 1; rw [hx.1], by change c * x 1 = c * x 2; rw [hx.2]⟩

def B2 : Matrix (Fin 3) (Fin 2) ℂ := !![1, 0; 1, 0; 0, 1]

def A2 : Matrix (Fin 2) (Fin 3) ℂ := !![1, 0, 0; 0, 0, 1]

def B1 : Matrix (Fin 3) (Fin 1) ℂ := !![1; 1; 1]

def A1 : Matrix (Fin 1) (Fin 3) ℂ := !![1, 0, 0]

theorem coord2 : IsCoord plane B2 A2 := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A2, B2, Matrix.mul_apply, Fin.sum_univ_succ]
  · intro x; constructor
    · intro hx
      refine ⟨![x 0, x 2], ?_⟩
      have hx' : x 0 = x 1 := hx
      ext i; fin_cases i <;> simp [B2, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hx']
    · rintro ⟨y, rfl⟩; change (B2 *ᵥ y) 0 = (B2 *ᵥ y) 1
      simp [B2, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem coord1 : IsCoord diag B1 A1 := by
  constructor
  · ext i j; fin_cases i; fin_cases j; simp [A1, B1, Matrix.mul_apply, Fin.sum_univ_succ]
  · intro x; constructor
    · intro hx
      refine ⟨![x 0], ?_⟩
      have h1 : x 0 = x 1 := hx.1
      have h2 : x 1 = x 2 := hx.2
      ext i; fin_cases i <;> simp [B1, Matrix.mulVec, dotProduct, h1, h2]
    · rintro ⟨y, rfl⟩
      exact ⟨by simp [B1, Matrix.mulVec, dotProduct], by simp [B1, Matrix.mulVec, dotProduct]⟩

noncomputable def R2 : Fin 2 → MvPolynomial (Fin 2) ℂ := ![X 0 ^ 5 + 2 * X 0 ^ 3 * X 1 ^ 2, X 1 ^ 5 + 2 * X 1 * X 0 ^ 4]

noncomputable def R1 : Fin 1 → MvPolynomial (Fin 1) ℂ := ![3 * X 0 ^ 5]

theorem res2 : resT B2 A2 Tex = R2 := by
  funext i
  fin_cases i <;> simp [resT, A2, B2, Tex, R2, Fin.sum_univ_succ, map_ofNat] <;> ring

theorem res1 : resT B1 A1 Tex = R1 := by
  funext i
  fin_cases i; simp [resT, A1, B1, Tex, R1, Fin.sum_univ_succ, map_ofNat]; ring

theorem R2_hom : ∀ i, (R2 i).IsHomogeneous 5 := by
  have h2 : ∀ (c : ℂ), (C c : MvPolynomial (Fin 2) ℂ).IsHomogeneous 0 := isHomogeneous_C _
  have x : ∀ i : Fin 2, ∀ k : ℕ, ((X i : MvPolynomial (Fin 2) ℂ) ^ k).IsHomogeneous k := fun i k => by simpa using (isHomogeneous_X ℂ i).pow k
  have two : (2 : MvPolynomial (Fin 2) ℂ) = C 2 := (map_ofNat C 2).symm
  intro i; fin_cases i
  · change (X 0 ^ 5 + 2 * X 0 ^ 3 * X 1 ^ 2 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 5
    rw [two]; exact (x 0 5).add (by simpa using ((h2 2).mul (x 0 3)).mul (x 1 2))
  · change (X 1 ^ 5 + 2 * X 1 * X 0 ^ 4 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 5
    rw [two]; exact (x 1 5).add (by simpa using ((h2 2).mul (x 1 1)).mul (x 0 4))

theorem ev2 (x : Fin 2 → ℂ) : eval x (R2 0) = x 0 ^ 5 + 2 * x 0 ^ 3 * x 1 ^ 2 ∧ eval x (R2 1) = x 1 ^ 5 + 2 * x 1 * x 0 ^ 4 := by
  constructor <;> simp [R2, map_ofNat]

theorem R2_zero (x : Fin 2 → ℂ) (h : ∀ i, eval x (R2 i) = 0) : x = 0 := by
  have h0 := h 0; have h1 := h 1
  rw [(ev2 x).1] at h0; rw [(ev2 x).2] at h1
  have ha : x 0 = 0 := by
    by_contra ha
    have e1 : x 0 ^ 2 = -2 * x 1 ^ 2 := by
      have : x 0 ^ 3 * (x 0 ^ 2 + 2 * x 1 ^ 2) = 0 := by linear_combination h0
      rcases mul_eq_zero.mp this with h2 | h2
      · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h2) ha
      · linear_combination h2
    have e2 : x 1 ^ 5 = 0 := by linear_combination (1 / 9 : ℂ) * h1 - (2 / 9 : ℂ) * x 1 * (x 0 ^ 2 - 2 * x 1 ^ 2) * e1
    have e3 : x 1 = 0 := pow_eq_zero_iff (by norm_num) |>.mp e2
    rw [e3] at e1
    exact ha (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by rw [e1]; ring))
  have hb : x 1 = 0 := by
    rw [ha] at h1; exact pow_eq_zero_iff (n := 5) (by norm_num) |>.mp (by linear_combination h1)
  ext i; fin_cases i <;> simp [ha, hb]

/-- `17` fixed points of the restriction to the plane -/
noncomputable def pp (s : ℂ) : Unit ⊕ Fin 4 ⊕ Fin 4 ⊕ (Fin 4 × Bool) → Fin 2 → ℂ
  | .inl _ => ![0, 0]
  | .inr (.inl k) => ![0, Complex.I ^ k.1]
  | .inr (.inr (.inl k)) => ![Complex.I ^ k.1, 0]
  | .inr (.inr (.inr (k, e))) => ![Complex.I ^ k.1 * s, (if e then 1 else -1) * (Complex.I ^ k.1 * s)]

def wt : Unit ⊕ Fin 4 ⊕ Fin 4 ⊕ (Fin 4 × Bool) → ℕ
  | .inr (.inr (.inr _)) => 2
  | _ => 1

theorem I_inj {j k : Fin 4} (h : Complex.I ^ j.1 = Complex.I ^ k.1) : j = k := by
  have := Complex.isPrimitiveRoot_I
  exact Fin.ext (this.pow_inj j.2 k.2 h)

theorem I_ne (k : ℕ) : Complex.I ^ k ≠ 0 := pow_ne_zero _ Complex.I_ne_zero

theorem I4 (k : ℕ) : (Complex.I ^ k) ^ 4 = 1 := by rw [← pow_mul, mul_comm, pow_mul, Complex.I_pow_four, one_pow]

theorem pp_inj {s : ℂ} (hs : s ≠ 0) : Function.Injective (pp s) := by
  have c0 : ∀ {a b a' b' : ℂ}, (![a, b] : Fin 2 → ℂ) = ![a', b'] → a = a' ∧ b = b' := fun h => ⟨congrFun h 0, congrFun h 1⟩
  rintro (_ | j | j | ⟨j, e⟩) (_ | k | k | ⟨k, e'⟩) h <;> obtain ⟨h1, h2⟩ := c0 h
  · rfl
  · exact absurd h2.symm (I_ne _)
  · exact absurd h1.symm (I_ne _)
  · exact absurd h1.symm (mul_ne_zero (I_ne _) hs)
  · exact absurd h2 (I_ne _)
  · rw [I_inj h2]
  · exact absurd h2 (I_ne _)
  · exact absurd h1.symm (mul_ne_zero (I_ne _) hs)
  · exact absurd h1 (I_ne _)
  · exact absurd h1 (I_ne _)
  · rw [I_inj h1]
  · exact absurd h2.symm (mul_ne_zero (by split_ifs <;> norm_num) (mul_ne_zero (I_ne _) hs))
  · exact absurd h1 (mul_ne_zero (I_ne _) hs)
  · exact absurd h1 (mul_ne_zero (I_ne _) hs)
  · exact absurd h2 (mul_ne_zero (by split_ifs <;> norm_num) (mul_ne_zero (I_ne _) hs))
  · have h3 := I_inj (mul_right_cancel₀ hs h1)
    subst h3
    have h4 := mul_right_cancel₀ (mul_ne_zero (I_ne _) hs) h2
    have h5 : e = e' := by cases e <;> cases e' <;> first | rfl | (exfalso; norm_num at h4)
    rw [h5]

theorem pp_mem {s : ℂ} (hs : 3 * s ^ 4 = 1) (j) : pp s j ∈ VT R2 := by
  have key : ∀ a b : ℂ, a ^ 5 + 2 * a ^ 3 * b ^ 2 = a → b ^ 5 + 2 * b * a ^ 4 = b → ![a, b] ∈ VT R2 := fun a b h1 h2 i => by
    fin_cases i
    · exact ((ev2 _).1).trans h1
    · exact ((ev2 _).2).trans h2
  rcases j with _ | k | k | ⟨k, e⟩
  · exact key _ _ (by ring) (by ring)
  · exact key _ _ (by ring) (by linear_combination Complex.I ^ k.1 * I4 k.1)
  · exact key _ _ (by linear_combination Complex.I ^ k.1 * I4 k.1) (by ring)
  · have h4 : 3 * (Complex.I ^ k.1 * s) ^ 4 = 1 := by rw [mul_pow, I4]; linear_combination hs
    refine key _ _ ?_ ?_ <;> cases e <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> first | linear_combination (Complex.I ^ k.1 * s) * h4 | linear_combination (-(Complex.I ^ k.1 * s)) * h4

theorem pd2 {r : ℕ} (i : Fin r) : pderiv i (2 : MvPolynomial (Fin r) ℂ) = 0 := by rw [← map_ofNat C 2, pderiv_C]

theorem pd3 {r : ℕ} (i : Fin r) : pderiv i (3 : MvPolynomial (Fin r) ℂ) = 0 := by rw [← map_ofNat C 3, pderiv_C]

/-- the points with `a b ≠ 0` are not simple: `(a, -2b)` is an eigenvector of the differential for the eigenvalue `1` -/
theorem not_simple {a b : ℂ} (h4 : 3 * a ^ 4 = 1) (hb : b ^ 2 = a ^ 2) :
    (Matrix.of fun i j => eval ![a, b] (pderiv j (R2 i))) *ᵥ ![a, -2 * b] = ![a, -2 * b] := by
  ext i; fin_cases i
  · simp [R2, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, pderiv_X, Pi.single_apply, map_ofNat, pd2]
    linear_combination a * h4 + (-2 * a ^ 3) * hb
  · simp [R2, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, pderiv_X, Pi.single_apply, map_ofNat, pd2]
    linear_combination (-2 * b) * h4 + (-10 * b * (b ^ 2 + a ^ 2)) * hb

/-- **TEST, the mark of a transposition: `mult_v(T | plane) = 2`** at `v = (s, s, s)`, `3 s⁴ = 1` -/
theorem test_C2 {s : ℂ} (hs : 3 * s ^ 4 = 1) : mult (resT B2 A2 Tex) (A2 *ᵥ ![s, s, s]) = 2 := by
  classical
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  rw [res2]
  obtain ⟨hfin, hdim⟩ := quot_finrank (by norm_num) R2_hom R2_zero
  have h1 : ∀ j ∈ (Finset.univ : Finset (Unit ⊕ Fin 4 ⊕ Fin 4 ⊕ (Fin 4 × Bool))), wt j ≤ mult R2 (pp s j) := fun j _ => by
    have h0 := mult_pos (pp_mem hs j)
    rcases j with _ | k | k | ⟨k, e⟩
    · exact h0
    · exact h0
    · exact h0
    · have h4 : 3 * (Complex.I ^ k.1 * s) ^ 4 = 1 := by rw [mul_pow, I4]; linear_combination hs
      have hne : mult R2 (pp s (.inr (.inr (.inr (k, e))))) ≠ 1 := fun h => by
        have h5 := (mult_eq_one_iff (pp_mem hs _)).mp h _ (not_simple h4 (b := (if e then 1 else -1) * (Complex.I ^ k.1 * s)) (by cases e <;> simp))
        exact mul_ne_zero (I_ne k.1) hs0 (congrFun h5 0)
      change 2 ≤ _; omega
  have h2 : ∑ j, mult R2 (pp s j) ≤ ∑ j, wt j := by
    have h3 := sum_mult_le R2 (Finset.univ.map ⟨pp s, pp_inj hs0⟩) (fun v hv => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hv; exact pp_mem hs j)
    rw [Finset.sum_map, hdim] at h3
    exact h3.trans (by simp [Fintype.sum_sum_type, wt])
  have h5 := (Finset.sum_eq_sum_iff_of_le h1).mp (le_antisymm (Finset.sum_le_sum h1) h2) (.inr (.inr (.inr (0, true)))) (Finset.mem_univ _)
  have e : A2 *ᵥ ![s, s, s] = pp s (.inr (.inr (.inr (0, true)))) := by
    ext i; fin_cases i <;> simp [A2, pp, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  rw [e, ← h5]; rfl

/-- **TEST, the marks of the cyclic group of order three and of `S_3`: `mult_v(T | line) = 1`** at the same point -/
theorem test_C3 {s : ℂ} (hs : 3 * s ^ 4 = 1) : mult (resT B1 A1 Tex) (A1 *ᵥ ![s, s, s]) = 1 := by
  rw [res1]
  have e : A1 *ᵥ ![s, s, s] = ![s] := by ext i; fin_cases i; simp [A1, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  rw [e]
  have hhom : ∀ i, (R1 i).IsHomogeneous 5 := fun i => by
    fin_cases i
    change (3 * X 0 ^ 5 : MvPolynomial (Fin 1) ℂ).IsHomogeneous 5
    rw [show (3 : MvPolynomial (Fin 1) ℂ) = C 3 from (map_ofNat C 3).symm]
    simpa using (isHomogeneous_C (Fin 1) (3 : ℂ)).mul ((isHomogeneous_X ℂ (0 : Fin 1)).pow 5)
  have ev : ∀ x : Fin 1 → ℂ, eval x (R1 0) = 3 * x 0 ^ 5 := fun x => by simp [R1, map_ofNat]
  have := (quot_finrank (by norm_num) hhom (fun x hx => by
    have h1 := hx 0; rw [ev] at h1
    ext i; fin_cases i
    change x 0 = 0
    exact pow_eq_zero_iff (n := 5) (by norm_num) |>.mp (by linear_combination (1 / 3 : ℂ) * h1))).1
  refine (mult_eq_one_iff (fun i => ?_)).mpr fun u hu => ?_
  · fin_cases i; refine (ev _).trans ?_
    change 3 * s ^ 5 = s; linear_combination s * hs
  · have h1 := congrFun hu 0
    simp [R1, Matrix.mulVec, dotProduct, pderiv_X, map_ofNat, pd3] at h1
    ext i; fin_cases i
    change u 0 = 0
    have h2 : 4 * u 0 = 0 := by linear_combination h1 - 5 * u 0 * hs
    simpa using h2

end PLF1
