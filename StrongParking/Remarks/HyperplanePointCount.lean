/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.EndNodeHyperplane
public import StrongParking.ExampleS4

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Place: Lemma 8.6, and Proposition B.3 with the text after it.

=== PRINTED TEXT
(a) "Let T be a system, let v in V^T, and let a be the dimension of ker(dT(v)-1). Then mult(v) >= 2^a."
(b) "Every system T in H_v has a fixed point y = sv with s not 0. Let N be the number of the points omega^j w y with w in W and j in Z. Then N >= nkh, each of these points is a fixed point of T of multiplicity at least 2^{n-1}, and |V^T| <= (kh+1)^n - (2^{n-1}-1) N."
(c) "In Example 2.1 the system lies in H_v for v on the line of (1,1,1), and the points omega^j w y are the 16 points of multiplicity four. There the bound is 125 - 3 * 16 = 77, and there is equality."

=== HAND PROOF
(a) n forms of degree D >= 2 with the only common zero 0 are a regular sequence. So C[V]/(T - id) has the dimension D^n (Bezout), and it is finite. Then NewMultiplicity.kernel_bound applies.
(b) Let q = kh. For u orthogonal to v we have T(v) = l v and dT(v) u = (l + Upsilon(T)) u = l u. If y = sv is fixed and s is not 0, then s^q l = 1. The differential is homogeneous of degree q, so dT(y) u = s^q l u = u for each u orthogonal to y. Now NewMultiplicity.line_points gives the statement with the number N of the points.
(c) At the point e = (1,1,1) we have T(e) = 3e and dT(e) u = 3u for u orthogonal to e: the matrix dT(e) has the entries 7 on the diagonal and 4 at the other places. So Upsilon(T) = 0. The vector e is orthogonal to the simple roots of s_1 and s_2, so it belongs to the end node 0 of the diagram 0 - 1 - 2. The points without a coordinate 0 are the 16 points with 3x^4 = 1 and x^2 = y^2 = z^2; W and the multiplication by i are transitive on them, and each has the multiplicity 4. There are 77 fixed points, and 77 + 16 * 3 = 125.

=== STATEMENTS
* kernel_system : T_1, ..., T_n homogeneous of degree D >= 2 with the only common zero 0, v a fixed point. Then C[V]/(T - id) has a finite dimension, and 2^a <= mult(v) for a = dim ker(dT(v) - 1). A system of the paper is the case D = kh + 1 (with the equivariance, which is not needed).
* hyperplane_count : all of the proposition for an end node a of the Coxeter diagram, as NewHyperplane.hyperplane, but statement (3) has the number N of the points omega^j w y in the bound: |V^T| + N (2^{n-1} - 1) <= (kh+1)^n, and N >= nkh.
* s_four : for the system Tex of Example 2.1 (group W4, k = 1): there are simple roots alpha with the simple reflections s_0, s_1, s_2 of W4 such that alpha_0 is orthogonal to alpha_2, and the vector of the end node 0 is a multiple of (1,1,1); Tex is a system for each Coxeter element; each linear form Upsilon with the property of hyperplane_count has the value 0 at Tex; and for 3 r^4 = 1 and a primitive fourth root of unity omega the points omega^j w (r,r,r) are exactly the fixed points without a coordinate 0, their number is 16, each has the multiplicity 4 = 2^(3-1), Tex has 77 fixed points, and 77 + 16 (2^(3-1) - 1) = 5^3.

Differences. The vector of the end node is not normalized. The number N is `(orb W omega y).ncard`. The paper prints N = bkh, where b >= n is the number of the lines C wv, w in W; LineBound.line_bound (module LineCountBound) has this.

No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed text.
* kernel_system : STRONGER than Lemma 8.6.
* hyperplane_count : STRONGER than Proposition B.3 with nkh in the bound of (3). For the printed (3), with bkh, it is WEAKER: that the number of the points is bkh with b >= n is not in it. LineBound.line_bound (module LineCountBound) has this.
* s_four : WEAKER than the text on Example 2.1 after Proposition B.3: that the number b of the lines is 4 is not in it.
-/

set_option autoImplicit false

namespace StrongParking.GapMultiplicity

open Module Matrix NCCount NCL MvPolynomial NRK2 PARKRANGE AppendixB
open scoped RealInnerProductSpace

variable {n : ℕ}

/-- **the lower bound of a multiplicity for a system**, with the finiteness of the quotient -/
theorem kernel_system {D : ℕ} (hD : 2 ≤ D) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : ∀ i, (T i).IsHomogeneous D) (h0 : ∀ x, (∀ i, eval x (T i) = 0) → x = 0) {v : Fin n → ℂ} (hv : v ∈ ComplexParking.VT T) :
    Module.Finite ℂ (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal T) ∧
      2 ^ finrank ℂ (LinearMap.ker (Matrix.of (fun i j => eval v (pderiv j (T i))) - 1 : Matrix (Fin n) (Fin n) ℂ).mulVecLin) ≤ PARKDEGEN.mult T v := by
  have := (PARKDEGEN.quot_finrank hD hT h0).1
  exact ⟨this, NewMultiplicity.kernel_bound hv⟩

/-- the differential of a homogeneous map at a multiple of a point -/
theorem de_smul {q : ℕ} {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : ∀ i, (T i).IsHomogeneous (q + 1)) {r : ℂ} (hr : r ≠ 0) (x v : Fin n → ℂ) (i : Fin n) : de (r • x) v (T i) = r ^ q * de x v (T i) := by
  have h1 := NewMultiplicity.de_map (M := r • 1) (M' := r ^ (q + 1) • 1) (T := T) (fun y i => by
    rw [smul_mulVec, one_mulVec, NCL.Dat.hom_eval (hT i)]; simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]) x (r⁻¹ • v) i
  rw [smul_mulVec, smul_mulVec, one_mulVec, one_mulVec, smul_smul, mul_inv_cancel₀ hr, one_smul] at h1
  rw [h1, Finset.sum_eq_single i (fun j _ hj => by simp [Matrix.smul_apply, Matrix.one_apply, Ne.symm hj]) (fun hi => absurd (Finset.mem_univ i) hi)]
  have h2 : de x (r⁻¹ • v) (T i) = r⁻¹ * de x v (T i) := by
    simp only [de, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h2]
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, pow_succ]
  field_simp

variable {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} {c : W}

/-- **the hyperplane of an end node, with the number of the points**: as `NewHyperplane.hyperplane`, and the bound has the number `N` of the points `ω^j w y`: `|V^T| ≤ (kh+1)^n - (2^(n-1) - 1) N` -/
theorem hyperplane_count (hn : 3 ≤ n) (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) (m : ℕ)
    {α : Basis (Fin n) ℝ (EV n)} {s : Fin n → W} (hs : Sys W α s) {a t : Fin n} (hat : a ≠ t) (hleaf : ∀ j, j ≠ a → j ≠ t → ⟪α a, α j⟫ = 0) :
    oc α a ≠ 0 ∧ (∀ j, j ≠ a → oc α a ⬝ᵥ ac α j = 0) ∧ ∃ Υ : (Fin n → MvPolynomial (Fin n) ℂ) →ₗ[ℂ] ℂ,
      (∀ T, NewHyperplane.Eqv W ((m + 1) * orderOf c + 1) T → ∃ l : ℂ, (∀ i, eval (oc α a) (T i) = l * oc α a i) ∧ ∀ u, oc α a ⬝ᵥ u = 0 → ∀ i, de (oc α a) u (T i) = (l + Υ T) * u i) ∧
      (∃ T, PARKSTRONG.Choice W c m T ∧ (∀ v ∈ ComplexParking.VT T, PARKDEGEN.mult T v = 1) ∧ Υ T ≠ 0) ∧
      (∃ T, PARKSTRONG.Choice W c m T ∧ Υ T = 0) ∧
      ∀ T, PARKSTRONG.Choice W c m T → Υ T = 0 → ∃ r : ℂ, r ≠ 0 ∧ r • oc α a ∈ ComplexParking.VT T ∧
        ∀ ω : ℂ, IsPrimitiveRoot ω ((m + 1) * orderOf c) →
          (∀ y ∈ NewMultiplicity.orb W ω (r • oc α a), y ∈ ComplexParking.VT T ∧ 2 ^ (n - 1) ≤ PARKDEGEN.mult T y) ∧
          n * ((m + 1) * orderOf c) ≤ (NewMultiplicity.orb W ω (r • oc α a)).ncard ∧
          (ComplexParking.VT T).ncard + (NewMultiplicity.orb W ω (r • oc α a)).ncard * (2 ^ (n - 1) - 1) ≤ ((m + 1) * orderOf c + 1) ^ n := by
  obtain ⟨h0, h1, Υ, h2, h3, h4, h5⟩ := NewHyperplane.hyperplane hn hW hc m hs hat hleaf
  refine ⟨h0, h1, Υ, h2, h3, h4, fun T hT hΥ => ?_⟩
  obtain ⟨r, hr0, hr1, -⟩ := h5 T hT hΥ
  refine ⟨r, hr0, hr1, fun ω hω => NewMultiplicity.line_points hW hc hT (smul_ne_zero hr0 h0) hr1 (fun u hu i => ?_) hω⟩
  obtain ⟨l, h6, h7⟩ := h2 T ⟨hT.hom, hT.equiv⟩
  obtain ⟨i0, hi0⟩ := Function.ne_iff.mp h0
  have h8 : r ^ ((m + 1) * orderOf c) * l = 1 := by
    have h9 := hr1 i0
    rw [NCL.Dat.hom_eval (hT.hom i0), h6, Pi.smul_apply, smul_eq_mul, pow_succ] at h9
    exact mul_right_cancel₀ (mul_ne_zero hr0 hi0) (by linear_combination h9)
  have hu' : oc α a ⬝ᵥ u = 0 := by
    rw [smul_dotProduct, smul_eq_mul] at hu
    exact (mul_eq_zero.mp hu).resolve_left hr0
  rw [de_smul hT.hom hr0, h7 u hu' i, hΥ, add_zero, ← mul_assoc, h8, one_mul]

open PLF1 PARKSTRONG in
/-- the simple roots of `W4` with the simple reflections `s 0, s 1, s 2` -/
theorem exists_roots : ∃ α : Basis (Fin 3) ℝ (EV 3), (∀ i : Fin 3, α i = (Real.sqrt 2)⁻¹ • (u i.castSucc - u i.succ)) ∧ Sys W4 α PARKSTRONG.s := by
  let v : Fin 3 → EV 3 := fun i => (Real.sqrt 2)⁻¹ • (u i.castSucc - u i.succ)
  have hs : (Real.sqrt 2)⁻¹ ≠ 0 := by positivity
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    set E := Submodule.span ℝ (Set.range v)
    have h1 : ∀ i : Fin 3, u i.castSucc - u i.succ ∈ E := fun i =>
      (E.smul_mem_iff hs).mp (Submodule.subset_span ⟨i, rfl⟩)
    have h01 : u 0 - u 1 ∈ E := h1 0
    have h12 : u 1 - u 2 ∈ E := h1 1
    have h23 : u 2 - u 3 ∈ E := h1 2
    have su : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← u_sum, Fin.sum_univ_four]
    have h3 : u 3 ∈ E := by
      refine (E.smul_mem_iff (show (4 : ℝ) ≠ 0 by norm_num)).mp ?_
      have : (4 : ℝ) • u 3 = -((u 0 - u 1) + (2 : ℝ) • (u 1 - u 2) + (3 : ℝ) • (u 2 - u 3)) + (u 0 + u 1 + u 2 + u 3) := by module
      rw [this, su, add_zero]
      exact E.neg_mem (E.add_mem (E.add_mem h01 (E.smul_mem _ h12)) (E.smul_mem _ h23))
    have h2 : u 2 ∈ E := by simpa using E.add_mem h23 h3
    have h1' : u 1 ∈ E := by simpa using E.add_mem h12 h2
    have h0 : u 0 ∈ E := by simpa using E.add_mem h01 h1'
    intro x _
    rw [← expand x, Fin.sum_univ_four]
    exact E.add_mem (E.add_mem (E.add_mem (E.smul_mem _ h0) (E.smul_mem _ h1')) (E.smul_mem _ h2)) (E.smul_mem _ h3)
  let α := basisOfTopLeSpanOfCardEqFinrank v hsp (by simp)
  have hα : ∀ i, α i = v i := fun i => by simp [α]
  obtain ⟨a1, a2, a3, a4, a5⟩ := cox_aux rfl α hα
  exact ⟨α, hα, by constructor <;> assumption⟩

open PARKSTRONG PLF1 ExampleS4 in
/-- **the bound for the system of the example with `S_4`**: the system lies in the hyperplane of the end node with the vector `(1,1,1)`, the number of the points is 16, and the bound is an equality -/
theorem s_four {c : W4} (hc : IsCoxeterElt W4 c) :
    (∃ α : Basis (Fin 3) ℝ (EV 3), Sys W4 α PARKSTRONG.s ∧ ⟪α 0, α 2⟫ = 0 ∧ (∃ t : ℂ, t ≠ 0 ∧ oc α 0 = t • ![1, 1, 1]) ∧
      ∀ Υ : (Fin 3 → MvPolynomial (Fin 3) ℂ) →ₗ[ℂ] ℂ,
        (∀ T, NewHyperplane.Eqv W4 ((0 + 1) * orderOf c + 1) T → ∃ l : ℂ, (∀ i, eval (oc α 0) (T i) = l * oc α 0 i) ∧ ∀ u, oc α 0 ⬝ᵥ u = 0 → ∀ i, de (oc α 0) u (T i) = (l + Υ T) * u i) →
        Υ Tex = 0) ∧
    Choice W4 c 0 Tex ∧
    ∀ r : ℂ, 3 * r ^ 4 = 1 → ∀ ω : ℂ, IsPrimitiveRoot ω ((0 + 1) * orderOf c) →
      ![r, r, r] ∈ ComplexParking.VT Tex ∧
      NewMultiplicity.orb W4 ω ![r, r, r] = {x | x ∈ ComplexParking.VT Tex ∧ ∀ i, x i ≠ 0} ∧
      (NewMultiplicity.orb W4 ω ![r, r, r]).ncard = 16 ∧
      (∀ y ∈ NewMultiplicity.orb W4 ω ![r, r, r], PARKDEGEN.mult Tex y = 4) ∧
      (ComplexParking.VT Tex).ncard = 77 ∧
      (ComplexParking.VT Tex).ncard + (NewMultiplicity.orb W4 ω ![r, r, r]).ncard * (2 ^ (3 - 1) - 1) = ((0 + 1) * orderOf c + 1) ^ 3 := by
  have ho := ord_cox hc
  have hCh : Choice W4 c 0 Tex := {
    hom := fun i => by rw [ho]; exact Tex_hom i
    zero := Tex_zero
    fin := C86.finite_quot Tex_zero
    equiv := fun w x i => by
      have h1 := congrFun (Tex_sys.1.2 (HXP6R95Aux.e W4 w) x) i
      rw [mat_eq] at h1; exact h1 }
  refine ⟨?_, hCh, fun r hr ω hω => ?_⟩
  · obtain ⟨α, hα, hs⟩ := exists_roots
    have h2 : (Real.sqrt 2)⁻¹ ≠ 0 := by positivity
    have hd : ∀ j : Fin 3, j ≠ 0 → ∑ i, oc α 0 i * (((u j.castSucc - u j.succ) i : ℝ) : ℂ) = 0 := fun j hj => by
      have h3 : oc α 0 ⬝ᵥ ac α j = 0 := by rw [oc_ac, ite_eq_right hj]
      rw [ac, hα] at h3
      have h4 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ∑ i, oc α 0 i * (((u j.castSucc - u j.succ) i : ℝ) : ℂ) = 0 := by
        rw [← h3, Finset.mul_sum, dotProduct]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [cr, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]; ring
      exact (mul_eq_zero.mp h4).resolve_left (by exact_mod_cast h2)
    have e1 : oc α 0 1 = oc α 0 0 := by
      have h3 := hd 1 (by decide)
      rw [Fin.sum_univ_three] at h3
      simp [u] at h3
      norm_num at h3
      linear_combination -h3
    have e2 : oc α 0 2 = oc α 0 1 := by
      have h3 := hd 2 (by decide)
      rw [Fin.sum_univ_three] at h3
      simp [u] at h3
      norm_num at h3
      linear_combination -h3
    set t := oc α 0 0 with ht
    have hx : oc α 0 = t • ![1, 1, 1] := funext (all3 (by simp [ht]) (by simp [e1]) (by simp [e2, e1]))
    have ht0 : t ≠ 0 := fun h => oc_ne (α := α) 0 (by rw [hx, h, zero_smul, zero_dotProduct])
    refine ⟨α, hs, ?_, ⟨t, ht0, hx⟩, fun Υ hΥ => ?_⟩
    · rw [hα, hα, inner_smul_left, inner_smul_right]
      have : ⟪u (0 : Fin 3).castSucc - u (0 : Fin 3).succ, u (2 : Fin 3).castSucc - u (2 : Fin 3).succ⟫ = 0 := by
        simp only [inner_sub_left, inner_sub_right, u_gram]; simp [Fin.ext_iff]
      rw [this]; simp
    · obtain ⟨l, h3, h4⟩ := hΥ Tex ⟨hCh.hom, hCh.equiv⟩
      have x0 : oc α 0 0 = t := rfl
      have x1 : oc α 0 1 = t := e1
      have x2 : oc α 0 2 = t := e2.trans e1
      have h5 := h3 0
      rw [(evT _).1, x0, x1, x2] at h5
      have h6 := h4 ![1, -1, 0] (by rw [dotProduct, Fin.sum_univ_three, x0, x1, x2]; simp) 0
      have h7 : ∀ j, eval (oc α 0) (pderiv j (Tex 0)) = J Tex (oc α 0) 0 j := fun j => rfl
      simp only [de, Fin.sum_univ_three, h7, J_eq, x0, x1, x2] at h6
      simp at h6
      have h8 : l = 3 * t ^ 4 := mul_right_cancel₀ ht0 (by linear_combination -h5)
      linear_combination -h6 - h8
  · rw [ho, zero_add, one_mul] at hω
    have hr0 : r ≠ 0 := fun h => by rw [h] at hr; norm_num at hr
    have hn : ∀ i, (![r, r, r] : Fin 3 → ℂ) i ≠ 0 := all3 hr0 hr0 hr0
    have hv : ![r, r, r] ∈ ComplexParking.VT Tex := (fixed_ne hn).mpr ⟨hr, rfl, rfl⟩
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h16, -, -, -, h77, -, -, -, -, -, -, -, -, -, -, h1, -⟩ := example_rank_three
    have hω4 : ω ^ 4 = 1 := hω.pow_eq_one
    obtain ⟨k, -, hk⟩ := hω.eq_pow_of_pow_eq_one (ξ := Complex.I) Complex.I_pow_four
    obtain ⟨k', -, hk'⟩ := (show IsPrimitiveRoot Complex.I 4 from Complex.isPrimitiveRoot_I).eq_pow_of_pow_eq_one hω4
    have ho' : NewMultiplicity.orb W4 ω ![r, r, r] = {x | x ∈ ComplexParking.VT Tex ∧ ∀ i, x i ≠ 0} := by
      ext y
      constructor
      · rintro ⟨j, w, rfl⟩
        rw [← hk', ← pow_mul]
        exact h1 _ hv hn w _
      · rintro ⟨h2, h3⟩
        obtain ⟨w, j, h4⟩ := trans16 hv hn h2 h3
        exact ⟨k * j, w, by rw [pow_mul, hk]; exact h4⟩
    refine ⟨hv, ho', by rw [ho', h16], fun y hy => ?_, h77, by rw [ho', h16, h77, ho]; norm_num⟩
    rw [ho'] at hy
    exact (mults hy.1).2 hy.2

end StrongParking.GapMultiplicity
