/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Strong.EverySystem
public import Library.ComplexReflection.ParkingOrbit
public import Library.Strong.ExampleMarks

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: the multiplicities and the four parking functions in Example 2.1 of "The Strong Parking Conjecture for reflection groups".

Objects. W is the group S_4 as a reflection group on R^3 (and on C^3): the permutations and the even sign changes of the coordinates. Its order-2 generators s_0, s_1, s_2 are the reflections (a, b, c) -> (a, -c, -b), (b, a, c), (a, c, b). A Coxeter element has the order h = 4. The system is T = (x^5 + 2 x y^2 z^2, y^5 + 2 y x^2 z^2, z^5 + 2 z x^2 y^2), so k = 1 and the degree is 5. V^T is the set of the fixed points of T, and mult(v) is the dimension over C of the local ring at v of C[x, y, z] modulo the ideal of T(x) - x. For a Coxeter element c, Park is the set of the pairs (C; v_0, v_1), where C = u W_X is a coset for the fixed space X of v_0, v_0 v_1 = c, and the reflection lengths of v_0 and v_1 have the sum 3. W acts on the pairs by left multiplication on C (Ract).
A deformation map is a map Phi from pairs to C^3 that is the limit for t -> 0 of bijections from Park to the fixed points of (1 - t) T + t T', where T' is a system with only simple fixed points; the bijections commute with W and carry the rotation of Park to the multiplication by i = exp(2 pi i / 4). By `deform_exists` a deformation map exists for a suitable T'. By `deform_props` each deformation map maps Park onto V^T, commutes with W, and its fibre over each v in V^T has exactly mult(v) elements.

Ract_comp, Ract_one. The set w (w' C) is (w w') C, and 1 C = C. The tuple does not change.

a0, a1, a2. Multiply the matrices of s_0, s_1, s_2 by the vector.

Lower bound (`four_le`). Let v = (s, s, s) with 3 s^4 = 1. Then T(v) = (3 s^5, 3 s^5, 3 s^5) = v. Let Phi be a deformation map. By `example_marks` exactly two elements of the fibre over v are fixed by s_1, and exactly one element, a, is fixed by s_1 and by s_2. Let b be the other element that s_1 fixes. Since s_1 and s_2 fix v, they permute the fibre. Put b' = s_1 s_2 b. From s_2 s_1 s_2 = s_1 s_2 s_1 we get s_2 b' = s_1 s_2 s_1 b = b'. The elements a, b, b', s_1 b' are different: b' is not a, since otherwise b = s_2 s_1 a = a; b is not b', since otherwise b is fixed by s_1 and s_2 and so is a; s_1 b' is not a and not b, since s_1 fixes a and b and is injective; and s_1 b' is not b', since otherwise b' is fixed by both and is a. So mult(v) >= 4.
Also mult(w v) >= mult(v) for w in W and v in V^T, since w maps the fibre over v injectively into the fibre over w v.

All 16 points (`four_le_all`). Let x satisfy 3 x_0^4 = 1, x_1^2 = x_0^2 and x_2^2 = x_0^2. Then x = (x_0, +-x_0, +-x_0). It is (a, a, a) for a = x_0, or an even sign change maps (a, a, a) with a = x_0 or a = -x_0 to x; the sign changes are products of s_0, s_1, s_2. So mult(x) >= 4.

mult_four. The quotient of C[x, y, z] by the ideal of T(x) - x has the dimension 5^3 = 125 (`quot_finrank`), and the sum of mult over any finite set of fixed points is at most 125 (`sum_mult_le`). The 61 points with at least one coordinate 0 and all other coordinates fourth roots of unity are fixed points, and each has mult >= 1. The 16 points above are fixed points with mult >= 4. The two sets are disjoint, and 61 + 16 * 4 = 125. So equality holds for each point, and mult(v) = 4 for each of the 16 points. The Lean proof does not use that the 16 points are one orbit, as the printed text does.

example_four. The fibre over v has mult(v) = 4 elements.

=== STATEMENTS
* Ract_comp : Let W be a subgroup of GL_n(C), w and w' in W, and a = (C, v) a pair of a subset C of W and a k-tuple v of elements of W. Then Ract w (Ract w' a) = Ract (w w') a, where Ract w (C, v) = (w C, v).
  Reader verdict: FAITHFUL
* Ract_one : Let W be a subgroup of GL_n(C) and a = (C, v) a pair of a subset C of W and a k-tuple of elements of W. Then Ract 1 a = a.
  Reader verdict: FAITHFUL
* a0 : For all complex a, b, c: the matrix of s_0 maps (a, b, c) to (a, -c, -b).
  Reader verdict: FAITHFUL
* a1 : For all complex a, b, c: the matrix of s_1 maps (a, b, c) to (b, a, c).
  Reader verdict: FAITHFUL
* a2 : For all complex a, b, c: the matrix of s_2 maps (a, b, c) to (a, c, b).
  Reader verdict: FAITHFUL
* mult_four : Let s be a complex number with 3 s^4 = 1. Then the multiplicity of the fixed point (s, s, s) of T = (x^5 + 2 x y^2 z^2, y^5 + 2 y x^2 z^2, z^5 + 2 z x^2 y^2) is 4, that is, the localization of C[x, y, z] / (T(x) - x) at the classes of the polynomials that are not 0 at (s, s, s) has the dimension 4 over C.
  Reader verdict: FAITHFUL
* example_four : Let c be a Coxeter element of W = S_4 (acting on C^3 as above), let s be a complex number with 3 s^4 = 1, let T' be a homogeneous map of degree 5 that commutes with W, has the only zero 0 and has only simple fixed points, and let Phi be a deformation map for c, k = 1, omega = exp(2 pi i / 4), T and T'. Then exactly 4 pairs a in Park (cosets with factorizations c = v_0 v_1 whose reflection lengths have the sum 3) satisfy Phi(a) = (s, s, s).
  Reader verdict: FAITHFUL
-/

/-! # The example in rank three: the multiplicity four

-/

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

namespace PLF1

open PARKDEGEN ComplexParking PARKSTRONG

section

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

theorem Ract_comp (w w' : W) {k : ℕ} (a : Set W × (Fin k → W)) : Ract w (Ract w' a) = Ract (w * w') a := by
  refine Prod.ext (Set.ext fun g => ?_) rfl
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, (mul_assoc _ _ _).symm⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨_, ⟨t, ht, rfl⟩, mul_assoc _ _ _⟩

theorem Ract_one {k : ℕ} (a : Set W × (Fin k → W)) : Ract (1 : W) a = a := by
  refine Prod.ext (Set.ext fun g => ?_) rfl
  constructor
  · rintro ⟨t, ht, rfl⟩; rw [one_mul]; exact ht
  · intro hg; exact ⟨g, hg, (one_mul g).symm⟩

end

theorem v_mem {s0 : ℂ} (hs : 3 * s0 ^ 4 = 1) : (![s0, s0, s0] : Fin 3 → ℂ) ∈ VT Tex := by
  refine all3 ?_ ?_ ?_
  · rw [(evT _).1]; simp; linear_combination s0 * hs
  · rw [(evT _).2.1]; simp; linear_combination s0 * hs
  · rw [(evT _).2.2]; simp; linear_combination s0 * hs

/-- the multiplicity does not go down along an orbit of `W` -/
theorem four_le : (∀ s0 : ℂ, 3 * s0 ^ 4 = 1 → 4 ≤ mult Tex ![s0, s0, s0]) ∧ ∀ w : W4, ∀ v ∈ VT Tex, mult Tex v ≤ mult Tex (C86.cM W4 w *ᵥ v) := by
  classical
  have hc := isCox
  have ho := ord_cox hc
  obtain ⟨h1, h2, h3, h4, h5⟩ := real_setup finIrr hc 0
  rw [ho] at h2 h3 h4 h5
  have hT : IsSystem (P6R95.cx W4) ((0 + 1) * 4 + 1) Tex := Tex_sys
  obtain ⟨T', hT'⟩ := good_exists h1 h2 h3 0 h4 h5
  obtain ⟨Φ, hΦ⟩ := deform_exists h1 h2 h3 h4 h5 hT hT'
  obtain ⟨-, -, p3, -, p5⟩ := deform_props h1 h2 h3 h4 h5 hT hT' hΦ
  have hst := fun (w : P6R95.cx W4) a ha => LPark_stable h1 h2 h3 h4 h5 (some w) a ha
  have hinj : ∀ w : P6R95.cx W4, Function.Injective (Ract w : Set (P6R95.cx W4) × (Fin (0 + 2) → P6R95.cx W4) → _) := fun w a b hab => by
    have := congrArg (Ract w⁻¹) hab
    rwa [Ract_comp, Ract_comp, inv_mul_cancel, Ract_one, Ract_one] at this
  have hfix := (quot_finrank (by norm_num) Tex_hom Tex_zero).1
  have hfin : ∀ v ∈ VT Tex, {a | a ∈ LPark (HXP6R95Aux.e W4 c4) (0 + 1) ∧ Φ a = v}.Finite := fun v hv =>
    Set.finite_of_ncard_pos (by rw [p5 v hv]; exact mult_pos hv)
  have hinv : ∀ w : W4, ∀ v ∈ VT Tex, C86.cM W4 w *ᵥ v ∈ VT Tex := fun w v hv i => by
    have := congrFun (eqvT w v) i
    rw [show (fun j => eval v (Tex j)) = v from funext hv] at this; exact this
  constructor
  · intro s0 hs
    have hv := v_mem hs
    obtain ⟨m1, -, m3⟩ := (example_marks hc hs).2 T' Φ hT' hΦ
    -- the count for `s_2`: conjugate by `s_1 s_2`
    let S1 := HXP6R95Aux.e W4 (s 1)
    let S2 := HXP6R95Aux.e W4 (s 2)
    have ss : ∀ i, s i * s i = 1 := fun i => by rw [s, ← map_mul, Equiv.swap_mul_self, map_one]
    have S11 : S1 * S1 = 1 := by rw [← map_mul, ss, map_one]
    have br : s 1 * s 2 * s 1 = s 2 * s 1 * s 2 := by
      simp only [s, ← map_mul]; congr 1; decide
    have Br : S2 * (S1 * S2) = (S1 * S2) * S1 := by
      have := congrArg (HXP6R95Aux.e W4) br
      simp only [map_mul] at this
      rw [← mul_assoc]; exact this.symm
    have ph : ∀ w : W4, C86.cM W4 w *ᵥ ![s0, s0, s0] = ![s0, s0, s0] → ∀ a, a ∈ LPark (HXP6R95Aux.e W4 c4) (0 + 1) ∧ Φ a = ![s0, s0, s0] →
        Ract (HXP6R95Aux.e W4 w) a ∈ LPark (HXP6R95Aux.e W4 c4) (0 + 1) ∧ Φ (Ract (HXP6R95Aux.e W4 w) a) = ![s0, s0, s0] := fun w hw a ha =>
      ⟨hst _ a ha.1, by rw [p3 _ a ha.1, ha.2, mat_eq, hw]⟩
    have g1 : C86.cM W4 (s 1) *ᵥ ![s0, s0, s0] = ![s0, s0, s0] := by rw [cM_s1]; refine funext (all3 ?_ ?_ ?_) <;> simp [mv3]
    have g2 : C86.cM W4 (s 2) *ᵥ ![s0, s0, s0] = ![s0, s0, s0] := by rw [cM_s2]; refine funext (all3 ?_ ?_ ?_) <;> simp [mv3]
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp m3
    have ha0 : a ∈ LPark (HXP6R95Aux.e W4 c4) 1 ∧ Φ a = ![s0, s0, s0] ∧ Ract S1 a = a ∧ Ract S2 a = a := by
      have : a ∈ ({a} : Set _) := rfl
      rw [← ha] at this; exact this
    have huniq : ∀ b, b ∈ LPark (HXP6R95Aux.e W4 c4) 1 → Φ b = ![s0, s0, s0] → Ract S1 b = b → Ract S2 b = b → b = a := fun b e1 e2 e3 e4 => by
      have : b ∈ ({a} : Set _) := by rw [← ha]; exact ⟨e1, e2, e3, e4⟩
      exact this
    obtain ⟨b, hb, hba⟩ := Set.exists_ne_of_one_lt_ncard (by rw [m1]; norm_num) a
    obtain ⟨hb1, hb2, hb3⟩ := hb
    -- `b' = s_1 s_2 b` is fixed by `s_2`
    obtain ⟨q1, q2⟩ := ph _ g1 _ (ph _ g2 b ⟨hb1, hb2⟩)
    let b' := Ract S1 (Ract S2 b)
    have hb'2 : Ract S2 b' = b' := by
      change Ract S2 (Ract S1 (Ract S2 b)) = Ract S1 (Ract S2 b)
      rw [Ract_comp S1 S2, Ract_comp, Br, ← Ract_comp, hb3]
    have hb'a : b' ≠ a := fun h => hba (by
      have h6 : Ract S1 (Ract S2 b) = Ract S1 (Ract S2 a) := by rw [ha0.2.2.2, ha0.2.2.1]; exact h
      exact hinj _ (hinj _ h6))
    obtain ⟨r1, r2⟩ := ph _ g1 b' ⟨q1, q2⟩
    have hbb' : b ≠ b' := fun h => hba (huniq b hb1 hb2 hb3 (by rw [h]; exact hb'2))
    have n1 : Ract S1 b' ≠ a := fun h => hb'a (hinj S1 (h.trans ha0.2.2.1.symm))
    have n2 : Ract S1 b' ≠ b := fun h => hbb' (hinj S1 (h.trans hb3.symm)).symm
    have n3 : Ract S1 b' ≠ b' := fun h => hb'a (huniq b' q1 q2 h hb'2)
    rw [← p5 _ hv]
    have hsub : (({a, b, b', Ract S1 b'} : Finset _) : Set _) ⊆ {a | a ∈ LPark (HXP6R95Aux.e W4 c4) (0 + 1) ∧ Φ a = ![s0, s0, s0]} := by
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨ha0.1, ha0.2.1⟩
      · exact ⟨hb1, hb2⟩
      · exact ⟨q1, q2⟩
      · exact ⟨r1, r2⟩
    have hcard : ({a, b, b', Ract S1 b'} : Finset (Set (P6R95.cx W4) × (Fin (0 + 2) → P6R95.cx W4))).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair n3.symm]
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hbb', n2.symm⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hba.symm, hb'a.symm, n1.symm⟩
    rw [← hcard, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub (hfin _ hv)
  · intro w v hv
    rw [← p5 v hv, ← p5 _ (hinv w v hv)]
    refine Set.ncard_le_ncard_of_injOn (Ract (HXP6R95Aux.e W4 w)) (fun a ha => ⟨hst _ a ha.1, ?_⟩) ((hinj _).injOn) (hfin _ (hinv w v hv))
    rw [p3 _ a ha.1, ha.2, mat_eq]

theorem a0 (a b c : ℂ) : C86.cM W4 (s 0) *ᵥ ![a, b, c] = ![a, -c, -b] := by rw [cM_s0]; refine funext (all3 ?_ ?_ ?_) <;> simp [mv3]

theorem a1 (a b c : ℂ) : C86.cM W4 (s 1) *ᵥ ![a, b, c] = ![b, a, c] := by rw [cM_s1]; refine funext (all3 ?_ ?_ ?_) <;> simp [mv3]

theorem a2 (a b c : ℂ) : C86.cM W4 (s 2) *ᵥ ![a, b, c] = ![a, c, b] := by rw [cM_s2]; refine funext (all3 ?_ ?_ ?_) <;> simp [mv3]

theorem sq_cases {a b : ℂ} (h : b ^ 2 = a ^ 2) : b = a ∨ b = -a := sq_eq_sq_iff_eq_or_eq_neg.mp h

/-- each of the points `(x, ± x, ± x)` with `3 x⁴ = 1` has a multiplicity of at least 4 -/
theorem four_le_all {x : Fin 3 → ℂ} (h0 : 3 * x 0 ^ 4 = 1) (h1 : x 1 ^ 2 = x 0 ^ 2) (h2 : x 2 ^ 2 = x 0 ^ 2) : 4 ≤ mult Tex x := by
  obtain ⟨f1, f2⟩ := four_le
  have hn : 3 * (-x 0) ^ 4 = 1 := by linear_combination h0
  have key : ∀ (w : W4) (a : ℂ), 3 * a ^ 4 = 1 → C86.cM W4 w *ᵥ ![a, a, a] = x → 4 ≤ mult Tex x := fun w a ha hw => by
    rw [← hw]; exact (f1 a ha).trans (f2 w _ (v_mem ha))
  rcases sq_cases h1 with e1 | e1 <;> rcases sq_cases h2 with e2 | e2
  · have : x = ![x 0, x 0, x 0] := funext (all3 rfl e1 e2)
    rw [this]; exact f1 _ h0
  · refine key ((s 0 * s 2) * (s 1 * (s 0 * s 2) * s 1)) (-x 0) hn ?_
    simp only [cM_mul, ← mulVec_mulVec, a0, a1, a2]
    exact funext (all3 (neg_neg _) ((neg_neg _).trans e1.symm) ((neg_neg _).trans e2.symm))
  · refine key (s 1 * (s 0 * s 2) * s 1) (-x 0) hn ?_
    simp only [cM_mul, ← mulVec_mulVec, a0, a1, a2]
    exact funext (all3 (neg_neg _) e1.symm ((neg_neg _).trans e2.symm))
  · refine key (s 0 * s 2) (x 0) h0 ?_
    simp only [cM_mul, ← mulVec_mulVec, a0, a1, a2]
    exact funext (all3 rfl e1.symm e2.symm)

/-- **`mult_v(T) = 4`** at `v = (s, s, s)`, `3 s⁴ = 1` -/
theorem mult_four {s0 : ℂ} (hs : 3 * s0 ^ 4 = 1) : mult Tex ![s0, s0, s0] = 4 := by
  classical
  obtain ⟨hfin, hdim⟩ := quot_finrank (by norm_num) Tex_hom Tex_zero
  obtain ⟨F2, c2, m2⟩ := exists_F2
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (2 / 3 : ℂ) (n := 4) (by norm_num)
  have r0 : r ≠ 0 := by rintro rfl; norm_num at hr
  let D := F2.map ⟨fun x => r • x, smul_right_injective _ r0⟩
  have hD : ∀ x, x ∈ D ↔ 3 * x 0 ^ 4 = 1 ∧ x 1 ^ 2 = x 0 ^ 2 ∧ x 2 ^ 2 = x 0 ^ 2 := by
    intro x
    simp only [D, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨a, b, c⟩ := (m2 y).mp hy
      refine ⟨?_, ?_, ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
      · rw [a, hr]; norm_num
      · rw [b]
      · rw [c]
    · rintro ⟨a, b, c⟩
      refine ⟨r⁻¹ • x, (m2 _).mpr ⟨?_, ?_, ?_⟩, smul_inv_smul₀ r0 x⟩ <;> simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
      · rw [inv_pow, hr]; linear_combination (1 / 2 : ℂ) * a
      · rw [b]
      · rw [c]
  have hdis : Disjoint F1 D := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨⟨i, hi⟩, -⟩ := (mem_F1 x).mp h1
    obtain ⟨a, b, c⟩ := (hD x).mp h2
    have h0 : x 0 = 0 := by
      fin_cases i
      · exact hi
      · rw [show x 1 = 0 from hi] at b; exact (pow_eq_zero_iff (n := 2) (by norm_num)).mp (by linear_combination -b)
      · rw [show x 2 = 0 from hi] at c; exact (pow_eq_zero_iff (n := 2) (by norm_num)).mp (by linear_combination -c)
    rw [h0] at a; norm_num at a
  have hF : ∀ x ∈ F1, x ∈ VT Tex := by
    intro x hx
    obtain ⟨⟨i, hi⟩, h⟩ := (mem_F1 x).mp hx
    have p : ∀ j, x j ^ 5 = x j := fun j => by
      rcases h j with h | h
      · rw [h]; norm_num
      · linear_combination x j * h
    have q : x 0 * x 1 * x 2 = 0 := by
      revert i; refine all3 ?_ ?_ ?_ <;> intro hi <;> rw [hi] <;> ring
    refine all3 ?_ ?_ ?_
    · rw [(evT _).1]; linear_combination p 0 + 2 * x 1 * x 2 * q
    · rw [(evT _).2.1]; linear_combination p 1 + 2 * x 0 * x 2 * q
    · rw [(evT _).2.2]; linear_combination p 2 + 2 * x 0 * x 1 * q
  have hDV : ∀ x ∈ D, x ∈ VT Tex := by
    intro x hx
    obtain ⟨a, b, c⟩ := (hD x).mp hx
    refine all3 ?_ ?_ ?_
    · rw [(evT _).1, b, c]; linear_combination x 0 * a
    · rw [(evT _).2.1, c]; linear_combination x 1 * a + x 1 * (x 1 ^ 2 + x 0 ^ 2) * b
    · rw [(evT _).2.2, b]; linear_combination x 2 * a + x 2 * (x 2 ^ 2 + x 0 ^ 2) * c
  have hv : ![s0, s0, s0] ∈ D := (hD _).mpr ⟨hs, rfl, rfl⟩
  have b1 : F1.card ≤ ∑ x ∈ F1, mult Tex x := by
    rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun x hx => mult_pos (hF x hx)
  have c1 : F1.card = 61 := by rw [F1, Finset.card_map, card_I1]
  have cD : D.card = 16 := by rw [Finset.card_map, c2]
  have hsum := sum_mult_le Tex (F1 ∪ D) (fun x hx => (Finset.mem_union.mp hx).elim (hF x) (hDV x))
  rw [hdim, Finset.sum_union hdis] at hsum
  have g1 : ∀ x ∈ D, 4 ≤ mult Tex x := fun x hx => by obtain ⟨a, b, c⟩ := (hD x).mp hx; exact four_le_all a b c
  have g2 : ∑ x ∈ D, 4 = 64 := by rw [Finset.sum_const, cD]; rfl
  have g3 := (Finset.sum_eq_sum_iff_of_le g1).mp (le_antisymm (Finset.sum_le_sum g1) (by rw [g2]; omega))
  exact (g3 _ hv).symm

/-- **the fibre over `v = (s, s, s)` has four elements**, for each deformation map; with `example_marks` the marks for `1`, `C_2`, `C_3`, `S_3` are `4, 2, 1, 1` -/
theorem example_four {c : W4} (hc : NCCount.IsCoxeterElt W4 c) {s0 : ℂ} (hs : 3 * s0 ^ 4 = 1) {T' : Fin 3 → MvPolynomial (Fin 3) ℂ} {Φ} (hT' : IsGoodMap (P6R95.cx W4) 5 T')
    (hΦ : IsDeformMap (HXP6R95Aux.e W4 c) 0 (om 1 4) Tex T' Φ) : {a | a ∈ LPark (HXP6R95Aux.e W4 c) 1 ∧ Φ a = ![s0, s0, s0]}.ncard = 4 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := real_setup finIrr hc 0
  rw [ord_cox hc] at h2 h3 h4 h5
  have hT : IsSystem (P6R95.cx W4) ((0 + 1) * 4 + 1) Tex := Tex_sys
  rw [← mult_four hs]
  exact (deform_props h1 h2 h3 h4 h5 hT hT' hΦ).2.2.2.2 _ (v_mem hs)

end PLF1
