/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.LineCountBound
public import StrongParking.Remarks.HyperplanePointCount

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Place: the text after Proposition B.3.

=== PRINTED TEXT
(3) Let $b$ be the number of lines $\mathbb C wv$ with $w \in W$. Then $b \ge n$. Every system $T \in \mathcal H_v$ has a fixed point $y = sv$ with $s \ne 0$. There are exactly $bkh$ distinct points $\omega^jwy$ with $w \in W$ and $j \in \mathbb Z$, each of them is a fixed point of $T$ of multiplicity at least $2^{n-1}$, and
$$|V^T| \le (kh+1)^n - (2^{n-1}-1)\,bkh .$$
[...] It remains to count the points $\omega^jwy$. The orbit $Wv$ spans $V$, so $b \ge n$. Let $T(v) = \lambda v$, so $\lambda \ne 0$. For $z \in \mathbb C$ we have $T(z\,wv) = \lambda z^{kh+1}\,wv$. So the fixed points of $T$ on the line $\mathbb C wv$ are $0$ and the $kh$ points $z\,wv$ with $\lambda z^{kh} = 1$. As $z = s$ is one solution, these are the points $\omega^jwy$ with $0 \le j < kh$. Two different lines have only $0$ in common, so there are $bkh$ points in all. The multiplicities of all fixed points add up to $(kh+1)^n$, and this gives the bound.
In Example 2.1 the system lies in $\mathcal H_v$ for $v$ on the line of $(1,1,1)$. The four lines $\mathbb C wv$ are those of the vectors $(\pm1,\pm1,\pm1)$, so $b = 4$, and the points $\omega^jwy$ are the $16$ points of multiplicity four. There the bound is $125 - 3 \cdot 16 = 77$, and there is equality.

=== HAND PROOF
(a) Let z = w y, a nonzero fixed point of T, and let a z be a nonzero fixed point. As T is homogeneous of degree kh+1, a^{kh+1} z = a z, so a^{kh} = 1 and a is a power of omega. Conversely omega^j z is a fixed point. The kh points omega^j z, 0 <= j < kh, are different, since z is not 0 and omega is primitive.
(b) Two lines through 0 with a common nonzero vector are equal.
(c) So the points omega^j w y are the disjoint union of b sets of kh points (LineBound.orb_card).
(d) For S_4 the points omega^j w y are the 16 fixed points without a coordinate 0 (GapMultiplicity.s_four), and kh = 4. So 4 b = 16 and b = 4. The lines C w v do not depend on the multiple of v.

=== STATEMENTS
* lines_points : W a finite irreducible real reflection group, c an element of W (for the paper a Coxeter element), h its order, k = m + 1, T a system of (W, k), y not 0 a fixed point, omega a primitive root of unity of order kh. For each w in W the nonzero fixed points of T on the line C w y are the points omega^j w y, 0 <= j < kh, and their number is kh; two different lines C w y meet in 0; the set of all omega^j w y has kh b elements, b the number of the lines.
* four_lines : for S_4 (W4) the number of the lines C w v is 4 for each v = t (1,1,1), t not 0. For a fixed point y = (r, r, r), 3 r^4 = 1, of the system Tex of Example 2.1 and omega a primitive fourth root of unity the set of the points omega^j w y has b k h = 4 * (1 * 4) elements, and |V^T| + (2^{3-1} - 1) b k h = (kh + 1)^3 with k = 1, h = 4.

The bound with b for a general system is LineBound.line_bound; that the system Tex is in H_v is GapMultiplicity.s_four.
Differences. The bound for S_4 is written without subtraction.
No published theorem is a hypothesis.
The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed text.
* lines_points : WEAKER than the text on the bound, which is (3) of Proposition B.3 and its proof: b >= n, the multiplicities and the bound are not in it. LineBound.line_bound (module LineCountBound) has them; the two together are STRONGER than the text.
* four_lines : WEAKER than the text on Example 2.1: that the system lies in H_v and the multiplicity 4 are not in it. GapMultiplicity.s_four (module HyperplanePointCount) has them; the two together are the SAME as the text.
-/

set_option autoImplicit false

open MvPolynomial Module Matrix
open PARKDEGEN
open ComplexParking (VT)
open StrongParking.NewMultiplicity StrongParking.LineBound

namespace StrongParking.GapLines

variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}

/-- **the points on the lines `ℂ w y`**. -/
theorem lines_points {m : ℕ} (hW : NCCount.IsFinIrrRefl W) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : PARKSTRONG.Choice W c m T) {y : Fin n → ℂ} (hy0 : y ≠ 0) (hy : y ∈ VT T)
    {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * orderOf c)) :
    (∀ w : W, {x | x ∈ VT T ∧ x ≠ 0 ∧ x ∈ Submodule.span ℂ {C86.cM W w *ᵥ y}} = {x | ∃ j < (m + 1) * orderOf c, x = ω ^ j • (C86.cM W w *ᵥ y)} ∧
      {x | x ∈ VT T ∧ x ≠ 0 ∧ x ∈ Submodule.span ℂ {C86.cM W w *ᵥ y}}.ncard = (m + 1) * orderOf c) ∧
    (∀ l ∈ lines W y, ∀ l' ∈ lines W y, l ≠ l' → l ⊓ l' = ⊥) ∧
    (orb W ω y).ncard = (m + 1) * orderOf c * (lines W y).ncard := by
  classical
  have hq : 0 < (m + 1) * orderOf c := Nat.mul_pos (Nat.succ_pos m) (HXP6R95Aux.order_pos hW c)
  set q := (m + 1) * orderOf c with hqd
  have hω0 : ω ≠ 0 := hω.ne_zero hq.ne'
  have hw : ∀ w : W, C86.cM W w *ᵥ y ∈ VT T := fun w i => by
    rw [hT.equiv, Finset.sum_congr rfl fun l _ => by rw [hy l]]; rfl
  refine ⟨fun w => ?_, ?_, orb_card hq hT.hom hy0 hw hω⟩
  · set z := C86.cM W w *ᵥ y with hz
    have hz0 : z ≠ 0 := cM_ne w hy0
    have hs : {x | x ∈ VT T ∧ x ≠ 0 ∧ x ∈ Submodule.span ℂ {z}} = {x | ∃ j < q, x = ω ^ j • z} := by
      ext x
      constructor
      · rintro ⟨h1, h2, h3⟩
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp h3
        have ha : a ≠ 0 := by rintro rfl; exact h2 (zero_smul _ _)
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hz0
        have h4 := h1 i
        rw [NCL.Dat.hom_eval (hT.hom i), hw w i, ← hz, Pi.smul_apply, smul_eq_mul] at h4
        have h5 : a ^ q = 1 := mul_right_cancel₀ (mul_ne_zero ha hi) (by rw [one_mul, ← mul_assoc, ← pow_succ]; exact h4)
        have : NeZero q := ⟨hq.ne'⟩
        obtain ⟨j, hj, hj'⟩ := hω.eq_pow_of_pow_eq_one h5
        exact ⟨j, hj, by rw [hj']⟩
      · rintro ⟨j, -, rfl⟩
        refine ⟨fun i => ?_, smul_ne_zero (pow_ne_zero j hω0) hz0, Submodule.mem_span_singleton.mpr ⟨_, rfl⟩⟩
        rw [NCL.Dat.hom_eval (hT.hom i), hw w i, ← hz, pow_succ, ← pow_mul, mul_comm j, pow_mul, ← hqd, hω.pow_eq_one, one_pow, one_mul]; rfl
    refine ⟨hs, ?_⟩
    rw [hs]
    have h1 : {x | ∃ j < q, x = ω ^ j • z} = (fun j : ℕ => ω ^ j • z) '' (Finset.range q : Set ℕ) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_range, Set.mem_Iio]
      exact exists_congr fun j => and_congr_right fun _ => eq_comm
    rw [h1, Set.InjOn.ncard_image, Set.ncard_coe_finset, Finset.card_range]
    intro i hi j hj h2
    rw [Finset.coe_range, Set.mem_Iio] at hi hj
    exact hω.pow_inj hi hj (smul_left_injective ℂ hz0 h2)
  · rintro _ ⟨w, rfl⟩ _ ⟨w', rfl⟩ hne
    rw [eq_bot_iff]
    rintro x ⟨h1, h2⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp h1
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp h2
    by_contra h3
    have h3' : a • (C86.cM W w *ᵥ y) ≠ 0 := h3
    have ha : a ≠ 0 := by rintro rfl; exact h3' (zero_smul _ _)
    have hb0 : b ≠ 0 := by rintro rfl; exact h3' (by rw [← hb, zero_smul])
    refine hne ?_
    rw [← Submodule.span_singleton_smul_eq (IsUnit.mk0 a ha), ← hb, Submodule.span_singleton_smul_eq (IsUnit.mk0 b hb0)]

open PARKSTRONG PLF1 in
/-- **`b = 4` for the system of Example 2.1.** -/
theorem four_lines :
    (∀ t : ℂ, t ≠ 0 → (lines W4 (t • ![1, 1, 1])).ncard = 4) ∧
    ∀ r : ℂ, 3 * r ^ 4 = 1 → ∀ ω : ℂ, IsPrimitiveRoot ω 4 →
      ![r, r, r] ∈ VT Tex ∧ (lines W4 ![r, r, r]).ncard = 4 ∧ (orb W4 ω ![r, r, r]).ncard = (lines W4 ![r, r, r]).ncard * (1 * 4) ∧
      (VT Tex).ncard + (2 ^ (3 - 1) - 1) * ((lines W4 ![r, r, r]).ncard * (1 * 4)) = (1 * 4 + 1) ^ 3 := by
  obtain ⟨-, -, -, ⟨c, hc⟩, -⟩ := ExampleS4.example_rank_three
  obtain ⟨-, hCh, hS⟩ := GapMultiplicity.s_four hc
  have ho := ord_cox hc
  have hlin : ∀ (t : ℂ), t ≠ 0 → lines W4 (t • ![1, 1, 1]) = lines W4 ![1, 1, 1] := fun t ht => by
    ext l
    refine exists_congr fun w => ?_
    rw [mulVec_smul, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ ht)]
  have hrr : ∀ r : ℂ, ![r, r, r] = r • ![1, 1, 1] := fun r => by ext i; fin_cases i <;> simp
  have key : ∀ r : ℂ, 3 * r ^ 4 = 1 → ∀ ω : ℂ, IsPrimitiveRoot ω 4 → ![r, r, r] ∈ VT Tex ∧ (lines W4 ![r, r, r]).ncard = 4 ∧ (orb W4 ω ![r, r, r]).ncard = 16 ∧ (VT Tex).ncard = 77 := fun r hr ω hω => by
    have hω' : IsPrimitiveRoot ω ((0 + 1) * orderOf c) := by rw [ho]; exact hω
    obtain ⟨h1, h2, h3, -, h4, -⟩ := hS r hr ω hω'
    have hr0 : r ≠ 0 := by rintro rfl; norm_num at hr
    have h5 : ∀ w : W4, C86.cM W4 w *ᵥ ![r, r, r] ∈ VT Tex := fun w => by
      have h6 : C86.cM W4 w *ᵥ ![r, r, r] ∈ orb W4 ω ![r, r, r] := ⟨0, w, by rw [pow_zero, one_smul]⟩
      rw [h2] at h6; exact h6.1
    have h7 := orb_card (W := W4) (q := 4) (by norm_num) Tex_hom (x := ![r, r, r]) (fun h => hr0 (congrFun h 0)) h5 hω
    exact ⟨h1, by omega, h3, h4⟩
  refine ⟨fun t ht => ?_, fun r hr ω hω => ?_⟩
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (1 / 3 : ℂ) (show 0 < 4 by norm_num)
    have hr' : 3 * r ^ 4 = 1 := by rw [hr]; norm_num
    have hr0 : r ≠ 0 := by rintro rfl; norm_num at hr'
    rw [hlin t ht, ← hlin r hr0, ← hrr]
    exact (key r hr' Complex.I Complex.isPrimitiveRoot_I).2.1
  · obtain ⟨h1, h2, h3, h4⟩ := key r hr ω hω
    exact ⟨h1, h2, by rw [h2, h3], by rw [h2, h4]; norm_num⟩

end StrongParking.GapLines
