/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Strong.RankTwoReduced

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Proposition 12.6, with the text after it on the groups G(d,1,2) and on the degrees (4,6), The Strong Parking Conjecture for reflection groups.

Objects. W is a finite irreducible complex reflection group in GL_2(C) with d_i + d*_i = h. Its data D (CDat) are basic invariants p_o and p_l (l = last) of the degrees d = d_o < h and h, and equivariant fields q_o of degree h+1-d and q_l(x) = x, which generate the equivariant fields over the invariants; also a vector with trivial stabilizer. A system of degree Mh+1 is an equivariant homogeneous map with the only zero 0. It is reduced if 1 is not an eigenvalue of its differential at a fixed point. NotRed(W, Mh+1) says that some system of this degree is not reduced.
A mirror vector is a vector y not 0 with wy = y for some w not 1. An element w not 1 has no two independent fixed vectors (cross_zero). So q_o(y), which is also fixed by w, is a multiple of y (field_line). The invariants p_o and p_l have no common zero except 0 (P_ne).

last_ne. Let d not divide h, and let y be a mirror vector with p_l(y) = 0. If di + hj = h, then i = 0 and j = 1, so each invariant of degree h is a multiple of p_l (one_mono) and is 0 at y. The invariant sum_s (d p_o/dx_s) q_(o,s) has the degree h. With q_o(y) = alpha y its value at y is alpha d p_o(y) by the formula of Euler. As p_o(y) is not 0, alpha = 0. There is a good map T of degree h+1. By the normal form (normal) T = g q_o + f x with an invariant f of degree h. So T(y) = g(y) alpha y + f(y) y = 0, a contradiction.

dvd_two (d divides 2h). Suppose not; so d does not divide h either. Let R be the determinant of the matrix with the entries sum_s (dp_i/dx_s) q_(j,s). It is an invariant of degree 2h. As d does not divide 2h or h, the only monomial of degree 2h is p_l^2, so R = c p_l^2. R is 0 at a vector if and only if its stabilizer is not trivial. A reflection has a mirror vector y; so 0 = c p_l(y)^2, and c = 0 by last_ne. But R is not 0 at a vector with trivial stabilizer.

core. Let F and f be invariants of the degrees (M-1)h+d and Mh such that f is not 0 at the zeros y not 0 of F and at the mirror vectors, and such that F has a zero y_0 not 0 with dF(y_0) = 0. Put T = F q_o + t f x with a complex number t not 0. T is equivariant of degree Mh+1. It has only the zero 0 for all t outside a finite set: let T(y) = 0 with y not 0. If y has a trivial stabilizer, then q_o(y) and y are independent, so F(y) = 0 and f(y) = 0, which is excluded. If y is a mirror vector, it lies on one of finitely many lines, q_o(y) = alpha y, and alpha F(y) + t f(y) = 0 with f(y) not 0 gives one value of t for each line. So T is a system.
It is not reduced: at y_0 we have T(y_0) = b y_0 with b = t f(y_0), not 0. For a vector u, dT(y_0)u = b u + t (df(y_0)u) y_0, since F and dF are 0 there. Take u independent of y_0, and put u' = u + s y_0 with s = -t (df(y_0)u)/(Mh b). By the formula of Euler dT(y_0)y_0 = (Mh+1) b y_0, so dT(y_0)u' = b u', and u' is not 0. A multiple of y_0 is then a fixed point of T with the eigenvalue 1 of the differential (red_line). So T is not reduced.

exists_f. If Mh = de, then f = p_l^M + s p_o^e, with s outside a finite set, is not 0 at the zeros of p_o and of p_l other than 0 and at the mirror vectors, because there are finitely many mirror lines.
not_red_half. Let M >= 2, and let d divide h or M >= 3. (1) If d divides (M-1)h, let F = p_o^(1+(M-1)h/d); the exponent is at least 2, so F has a zero with dF = 0. For f take exists_f if d divides h, and p_l^M if not; the second one is not 0 at the zeros of p_o, and by last_ne not 0 at the mirror vectors. (2) If d does not divide (M-1)h, then d does not divide h, so M >= 3; as d divides 2h, M is even. Let F = p_o p_l^(M-1) with M-1 >= 2, and y_0 a zero of p_l. As d divides Mh, exists_f gives f. In both cases core applies.

rank_two. The data D exist, and the smaller degree is d. If all systems of degree kh+1 are reduced, then not_red_half shows that k < 2, or that d does not divide h and k < 3. The converse is the imported theorem red_half: for k = 1, and for k = 2 when d does not divide h, all systems are reduced.
Gm12. The group G(m,1,2) has the degrees m, 2m and h = 2m, and m divides 2m. So the second case does not occur.
degrees_four_six. 4 does not divide 6, so the condition is k = 1 or k = 2.

=== STATEMENTS
* last_ne : Let W be a finite subgroup of GL_2(C) with data D whose representation is the given one, and let o be the index that is not the last one; so the basic invariants are p_o of degree d < h and p_last of degree h. Suppose that d does not divide h. Then for each w in W that is not 1 and each vector y not 0 with wy = y, the value p_last(y) is not 0.
  Reader verdict: FAITHFUL
* core : Let W be a finite subgroup of GL_2(C) with data D as in last_ne, d = d_o, and let M >= 1. Let F and f be invariants of W, homogeneous of the degrees (M-1)h + d and Mh. Suppose that f(y) is not 0 for each y not 0 with F(y) = 0, that f(y) is not 0 for each y not 0 that is fixed by some w in W with w not 1, and that there is a vector y not 0 with F(y) = 0 at which all directional derivatives of F are 0. Then there is a system of degree Mh+1 for W that is not reduced: an equivariant homogeneous map of this degree with 0 as the only zero that has a fixed point at which 1 is an eigenvalue of the differential.
  Reader verdict: FAITHFUL
* rank_two : Let W be a finite irreducible complex reflection group in GL_2(C), h a natural number such that d_i + d*_i = h holds for the degrees and codegrees of W (for some basic invariants and basic equivariant fields), (d_0, d_1) a list of the degrees of W in any order, and k >= 1. Then every system of degree kh+1 for W is reduced if and only if k = 1, or k = 2 and min(d_0, d_1) does not divide h.
  Reader verdict: FAITHFUL
* Gm12 : Let m >= 2 and k >= 1. For the group of the monomial 2 by 2 matrices whose nonzero entries are m-th roots of unity, every system of degree k(2m)+1 is reduced if and only if k = 1.
  Reader verdict: FAITHFUL
* degrees_four_six : Let W be a finite irreducible complex reflection group in GL_2(C) with d_i + d*_i = 6 (for some basic invariants and basic equivariant fields) and with the degrees 4 and 6, and let k >= 1. Then every system of degree 6k+1 for W is reduced if and only if k <= 2. (The statement does not name a group; that the group G_4 has these degrees is not part of it.)
  Reader verdict: FAITHFUL
-/

/-! # Rank two: the exact range

-/

set_option linter.unusedSectionVars false

open MvPolynomial Matrix

namespace NONREAL

open ComplexParking (mat IsFinIrr IsCRG IsDuality IsDegrees IsEquiv VT IsInv IsRefl)

open PARKDEGEN (EqMaps IsSystem RedSys)

open NCL NCL.CRG

section data

variable {W : Subgroup (GL (Fin 2) ℂ)} [Fintype W] (D : CDat (Fin 2) W) (hR : ∀ w, D.R w = mat w) {o : Fin 2} (ho : o ≠ D.last)

include hR ho

omit ho in
/-- a reflection fixes a vector that is not `0` -/
theorem refl_point (hW : IsCRG W) : ∃ w : W, w ≠ 1 ∧ ∃ y : Fin 2 → ℂ, y ≠ 0 ∧ D.act w y = y := by
  obtain ⟨r, hr⟩ : ∃ r : W, IsRefl r := by
    by_contra h
    push Not at h
    have h1 : {r : W | IsRefl r} = ∅ := Set.eq_empty_of_forall_notMem fun r hr => h r hr
    have h2 := hW.gen
    rw [h1, Subgroup.closure_empty] at h2
    obtain ⟨w, hw⟩ := hW.nontriv
    exact hw (Subgroup.mem_bot.mp (h2 ▸ Subgroup.mem_top w))
  refine ⟨r, fun h => ?_, ?_⟩
  · have h1 : (1 - mat r).rank = 1 := hr
    rw [h, show mat (1 : W) = 1 from rfl, sub_self, Matrix.rank_zero] at h1
    exact zero_ne_one h1
  · have h1 : (1 - mat r).rank = 1 := hr
    have h2 : (1 - mat r).det = 0 := by
      by_contra h2
      rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h2)), Fintype.card_fin] at h1
      omega
    obtain ⟨y, hy, hy1⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h2
    refine ⟨y, hy, ?_⟩
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at hy1
    rw [Rp.act_apply, hR, ← hy1]

omit hR ho in
/-- the fixed space of an element that is not `1` has no two independent vectors -/
theorem cross_zero {w : W} (hw : w ≠ 1) {y z : Fin 2 → ℂ} (hy : D.act w y = y) (hz : D.act w z = z) : y 0 * z 1 - y 1 * z 0 = 0 := by
  by_contra h
  refine hw (D.act_eq_all fun u => ?_)
  have e : u = ((u 0 * z 1 - u 1 * z 0) / (y 0 * z 1 - y 1 * z 0)) • y + ((y 0 * u 1 - y 1 * u 0) / (y 0 * z 1 - y 1 * z 0)) • z := by
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]; ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]; ring
  rw [e, map_add, map_smul, map_smul, hy, hz]

omit hR ho in
/-- a vector for each fixed line -/
theorem exists_Y : ∃ Y : W → Fin 2 → ℂ, ∀ w, w ≠ 1 → ∀ y, y ≠ 0 → D.act w y = y → Y w ≠ 0 ∧ D.act w (Y w) = Y w ∧ ∃ c : ℂ, c ≠ 0 ∧ Y w = c • y := by
  classical
  refine ⟨fun w => if h : ∃ y : Fin 2 → ℂ, y ≠ 0 ∧ D.act w y = y then h.choose else 0, fun w hw y hy hy1 => ?_⟩
  have h : ∃ y : Fin 2 → ℂ, y ≠ 0 ∧ D.act w y = y := ⟨y, hy, hy1⟩
  simp only [dite_eq_left h]
  obtain ⟨c, hc⟩ := prop_of_cross hy (cross_zero D hw h.choose_spec.2 hy1)
  exact ⟨h.choose_spec.1, h.choose_spec.2, c, fun h0 => h.choose_spec.1 (by rw [hc, h0, zero_smul]), hc⟩

omit hR ho in
/-- on a fixed line each field is a multiple of the Euler field -/
theorem field_line (j : Fin 2) {w : W} (hw : w ≠ 1) {y : Fin 2 → ℂ} (hy : y ≠ 0) (hy1 : D.act w y = y) : ∃ α : ℂ, ∀ s, eval y (D.q j s) = α * y s := by
  have h1 : D.act w (fun s => eval y (D.q j s)) = fun s => eval y (D.q j s) := by
    have := D.qinv w y j
    rw [show D.ρ w *ᵥ y = y from hy1] at this
    exact this.symm
  obtain ⟨c, hc⟩ := prop_of_cross hy (cross_zero D hw h1 hy1)
  exact ⟨c, fun s => congrFun hc s⟩

omit hR in
theorem P_ne {y : Fin 2 → ℂ} (hy : y ≠ 0) (h1 : eval y (D.p o) = 0) : eval y (D.p D.last) ≠ 0 := fun h2 => hy (D.P_eq_zero (_root_.funext fun j => by
  by_cases h : j = o
  · rw [h]; exact h1
  · by_cases h' : j = D.last
    · rw [h']; exact h2
    · exact (fin2 ho ⟨h, h'⟩).elim))

/-- if `d_1` does not divide `h`, the invariant of degree `h` is not `0` on the mirrors -/
theorem last_ne (hd : ¬ D.d o ∣ D.h) {w : W} (hw : w ≠ 1) {y : Fin 2 → ℂ} (hy : y ≠ 0) (hy1 : D.act w y = y) : eval y (D.p D.last) ≠ 0 := by
  intro h0
  have h1 := D.d_lt o ho
  have h2 := D.d_ge o
  have hnum : ∀ i j, D.d o * i + D.h * j = D.h → i = 0 ∧ j = 1 := fun i j hij => by
    rcases j with _ | _ | j
    · exact (hd ⟨i, by rw [← hij]; ring⟩).elim
    · refine ⟨?_, rfl⟩
      have h3 : D.d o * i = 0 := by omega
      exact (Nat.mul_eq_zero.mp h3).resolve_left (by omega)
    · exfalso
      have h3 : D.h * (j + 1 + 1) = D.h * j + 2 * D.h := by ring
      rw [h3] at hij; omega
  have hinv0 : ∀ g, IsInv W g → g.IsHomogeneous D.h → eval y g = 0 := fun g hg hh => by
    obtain ⟨c, rfl⟩ := one_mono D hR ho hnum hg hh
    simp [h0]
  have hgood := ComplexParking.Sieve.good D hR le_rfl
  obtain ⟨g, f, hg, hf, hg1, hf1, e⟩ := normal D hR ho le_rfl (T := D.Tp 1) ⟨hgood.hom, hgood.equiv⟩
  obtain ⟨α, hα⟩ := field_line D o hw hy hy1
  have h3 : eval y (∑ s, pderiv s (D.p o) * D.q o s) = 0 := by
    refine hinv0 _ ?_ ?_
    · rw [D.exists_Bp.choose_spec o o]; exact inv_aeval D hR _
    · refine IsHomogeneous.sum _ _ _ fun s _ => ?_
      have := (D.hom o).pderiv (i := s) |>.mul (D.qhom o s)
      rwa [show D.d o - 1 + (D.h + 1 - D.d o) = D.h by omega] at this
  have h4 : α * (D.d o * eval y (D.p o)) = 0 := by
    rw [← de_euler (D.hom o) y, de, Finset.mul_sum, ← h3, map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [map_mul, hα]; ring
  have h5 : eval y (D.p o) ≠ 0 := fun h => P_ne D ho hy h h0
  have h6 : α = 0 := (mul_eq_zero.mp h4).resolve_right (mul_ne_zero (by exact_mod_cast (by omega : D.d o ≠ 0)) h5)
  refine hy (hgood.zero y fun s => ?_)
  rw [e, map_add, map_mul, map_mul, hα, h6, hinv0 f hf (by simpa using hf1)]; simp

omit hR ho in
theorem det_two (A : Matrix (Fin 2) (Fin 2) ℂ) {o l : Fin 2} (h : o ≠ l) : A o o * A l l - A o l * A l o = A.det := by
  rw [det_fin_two]
  have : (o = 0 ∧ l = 1) ∨ (o = 1 ∧ l = 0) := by revert o l; decide
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring

/-- `d_1` divides `2h` -/
theorem dvd_two (hW : IsCRG W) : D.d o ∣ 2 * D.h := by
  by_contra hd
  have hd1 : ¬ D.d o ∣ D.h := fun h => hd (Dvd.dvd.mul_left h 2)
  have h1 := D.d_lt o ho
  have h2 := D.d_ge o
  let E : Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℂ := fun i j => ∑ s, pderiv s (D.p i) * D.q j s
  have hE : ∀ i j, IsInv W (E i j) := fun i j => by
    show IsInv W (∑ s, pderiv s (D.p i) * D.q j s)
    rw [D.exists_Bp.choose_spec i j]; exact inv_aeval D hR _
  have hEh : ∀ i j, (E i j).IsHomogeneous (D.d i + D.h - D.d j) := fun i j => by
    refine IsHomogeneous.sum _ _ _ fun s _ => ?_
    have h3 := D.d_ge i; have h4 := D.d_le j
    have := (D.hom i).pderiv (i := s) |>.mul (D.qhom j s)
    rwa [show D.d i - 1 + (D.h + 1 - D.d j) = D.d i + D.h - D.d j by omega] at this
  have hEv : ∀ y i j, eval y (E i j) = D.B (D.P y) i j := fun y i j => by
    rw [D.B_P]; simp [E, Matrix.mul_apply, CDat.J, CDat.Tm]
  let R : MvPolynomial (Fin 2) ℂ := E o o * E D.last D.last - E o D.last * E D.last o
  have hRe : ∀ y, eval y R = (D.B (D.P y)).det := fun y => by
    rw [← det_two _ ho]; simp only [R, map_sub, map_mul, hEv]
  have hRi : IsInv W R := fun w x => by
    simp only [R, map_sub, map_mul, hE _ _ w x]
  have hl := D.d_last
  have hRh : R.IsHomogeneous (2 * D.h) := by
    have h3 := (hEh o o).mul (hEh D.last D.last)
    have h4 := (hEh o D.last).mul (hEh D.last o)
    rw [show D.d o + D.h - D.d o + (D.d D.last + D.h - D.d D.last) = 2 * D.h by omega] at h3
    rw [show D.d o + D.h - D.d D.last + (D.d D.last + D.h - D.d o) = 2 * D.h by omega] at h4
    exact h3.sub h4
  obtain ⟨c, hc⟩ := one_mono D hR ho (N := 2 * D.h) (r := 0) (s := 2) (fun i j hij => by
    rcases j with _ | _ | _ | j
    · exact (hd ⟨i, by rw [← hij]; ring⟩).elim
    · exact (hd1 ⟨i, by omega⟩).elim
    · refine ⟨?_, rfl⟩
      have h3 : D.d o * i = 0 := by omega
      exact (Nat.mul_eq_zero.mp h3).resolve_left (by omega)
    · exfalso
      have h3 : D.h * (j + 1 + 1 + 1) = D.h * j + 3 * D.h := by ring
      rw [h3] at hij; omega) hRi hRh
  obtain ⟨w, hw, y, hy, hy1⟩ := refl_point D hR hW
  have h5 : eval y R = 0 := by
    rw [hRe]
    by_contra h
    exact hw ((D.mem_Q y).mp h w hy1)
  have h6 := last_ne D hR ho hd1 hw hy hy1
  have h7 : c = 0 := by
    rw [hc] at h5; simpa [h6] using h5
  have h8 : eval D.v R ≠ 0 := by
    rw [hRe]; exact (D.mem_Q D.v).mpr D.v_reg
  exact h8 (by rw [hc, h7]; simp)

/-- **the core of the second half**: two invariants `F` and `f` with these conditions give a system that is not reduced -/
theorem core {M : ℕ} (hM : 1 ≤ M) {F f : MvPolynomial (Fin 2) ℂ} (hF : IsInv W F) (hf : IsInv W f) (hFh : F.IsHomogeneous ((M - 1) * D.h + D.d o))
    (hfh : f.IsHomogeneous (M * D.h)) (ha : ∀ y, y ≠ 0 → eval y F = 0 → eval y f ≠ 0)
    (hb : ∀ w : W, w ≠ 1 → ∀ y, y ≠ 0 → D.act w y = y → eval y f ≠ 0) (hc : ∃ y, y ≠ 0 ∧ eval y F = 0 ∧ ∀ u, de y u F = 0) : NotRed W (M * D.h + 1) := by
  classical
  have hh : 0 < M * D.h := Nat.mul_pos hM D.h_pos
  have h1 := D.d_lt o ho
  obtain ⟨Y, hY⟩ := exists_Y D
  let bad : W → ℂ := fun w => if h : ∃ s, Y w s ≠ 0 then -(eval (Y w) (D.q o h.choose) * eval (Y w) F / (Y w h.choose * eval (Y w) f)) else 0
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (insert (0 : ℂ) (Finset.univ.image bad))
  have ht0 : t ≠ 0 := fun h => ht (h ▸ Finset.mem_insert_self _ _)
  have htb : ∀ w, t ≠ bad w := fun w h => ht (h ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ w)))
  let T : Fin 2 → MvPolynomial (Fin 2) ℂ := fun s => D.q o s * F + X s * (C t * f)
  have hTe : ∀ y s, eval y (T s) = eval y (D.q o s) * eval y F + y s * (t * eval y f) := fun y s => by simp [T]
  have hTh : ∀ s, (T s).IsHomogeneous (M * D.h + 1) := fun s => by
    have h2 : (M - 1) * D.h + D.h = M * D.h := by rw [← Nat.succ_mul]; congr 1; omega
    have h3 := (D.qhom o s).mul hFh
    have h4 := (isHomogeneous_X ℂ s).mul ((isHomogeneous_C (Fin 2) t).mul hfh)
    rw [show D.h + 1 - D.d o + ((M - 1) * D.h + D.d o) = M * D.h + 1 by omega] at h3
    rw [show 1 + (0 + M * D.h) = M * D.h + 1 by omega] at h4
    exact h3.add h4
  have hTq : IsEquiv W T := fun w x => by
    have h2 := D.qinv w x o
    rw [show D.ρ w = mat w from hR w] at h2
    have h3 : (fun s => eval x (T s)) = eval x F • (fun s => eval x (D.q o s)) + (t * eval x f) • x := by
      funext s; rw [hTe]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h3, mulVec_add, mulVec_smul, mulVec_smul, ← h2]
    funext s; rw [hTe, hF w x, hf w x]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hmem : T ∈ EqMaps W (M * D.h + 1) := ⟨hTh, hTq⟩
  have hz : ∀ y, (∀ s, eval y (T s) = 0) → y = 0 := by
    intro y hy
    by_contra hy0
    by_cases hreg : ∀ w, D.act w y = y → w = 1
    · let a : Fin 2 → ℂ := fun j => if j = o then eval y F else t * eval y f
      have h2 : D.Tm y *ᵥ a = 0 := by
        funext s
        have h3 : (D.Tm y *ᵥ a) s = ∑ j, eval y (D.q j s) * a j := rfl
        rw [h3, two_sum D hR ho, D.q_last, eval_X]
        simp only [a, ite_eq_left (rfl : o = o), ite_eq_right ho.symm]
        rw [← hTe]; exact hy s
      have h3 : a = 0 := by
        by_contra h
        exact D.det_Tm_ne y hreg (Matrix.exists_mulVec_eq_zero_iff.mp ⟨a, h, h2⟩)
      have h4 : eval y F = 0 := by have := congrFun h3 o; simpa [a] using this
      have h5 : t * eval y f = 0 := by have := congrFun h3 D.last; simpa [a, ho.symm] using this
      exact ha y hy0 h4 ((mul_eq_zero.mp h5).resolve_left ht0)
    · push Not at hreg
      obtain ⟨w, hw1, hw⟩ := hreg
      obtain ⟨hY0, hY1, c, hc0, hcy⟩ := hY w hw y hy0 hw1
      have h2 : ∀ s, eval (Y w) (T s) = 0 := fun s => by rw [hcy, NCL.Dat.hom_eval (hTh s), hy, mul_zero]
      have h3 : ∃ s, Y w s ≠ 0 := Function.ne_iff.mp hY0
      have h4 := hb w hw (Y w) hY0 hY1
      refine htb w ?_
      simp only [bad, dite_eq_left h3]
      have h5 := h2 h3.choose
      have h6 := h3.choose_spec
      rw [hTe] at h5
      rw [← neg_div, eq_div_iff (mul_ne_zero h6 h4)]; linear_combination h5
  refine ⟨⟨T, hmem⟩, ⟨hmem, hz⟩, fun hred => ?_⟩
  obtain ⟨y, hy0, hy1, hy2⟩ := hc
  have hfy := ha y hy0 hy1
  set l : ℂ := t * eval y f with hl
  have hl0 : l ≠ 0 := mul_ne_zero ht0 hfy
  have hyl : ∀ i, eval y (T i) = l * y i := fun i => by rw [hTe, hy1]; ring
  obtain ⟨u, hu⟩ : ∃ u : Fin 2 → ℂ, ∀ c : ℂ, u ≠ c • y := by
    by_cases h0 : y 0 = 0
    · refine ⟨![1, 0], fun c h => ?_⟩
      have := congrFun h 0; simp [h0] at this
    · refine ⟨![0, 1], fun c h => ?_⟩
      have h2 := congrFun h 0; have h3 := congrFun h 1
      have h2' : (0 : ℂ) = c * y 0 := h2
      have h3' : (1 : ℂ) = c * y 1 := h3
      rw [(mul_eq_zero.mp h2'.symm).resolve_right h0, zero_mul] at h3'
      exact one_ne_zero h3'
  have hdu : ∀ i, de y u (T i) = l * u i + t * de y u f * y i := fun i => by
    show de y u (D.q o i * F + X i * (C t * f)) = _
    rw [NCL.de_add, NCL.de_mul, NCL.de_mul, NCL.de_mul, NCL.de_C, de_X, hy1, hy2, eval_X, map_mul, eval_C, hl]; ring
  have hN0 : ((M * D.h : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  set s : ℂ := -(t * de y u f) / ((M * D.h : ℕ) * l) with hs
  have hs1 : s * ((M * D.h : ℕ) * l) = -(t * de y u f) := div_mul_cancel₀ _ (mul_ne_zero hN0 hl0)
  have h2 : u + s • y = 0 := red_line hh ⟨T, hmem⟩ hred hl0 hyl fun i => by
    show de y (u + s • y) (T i) = _
    rw [de_lin, hdu, de_euler (hTh i), hyl, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast at hs1 ⊢
    linear_combination y i * hs1
  exact hu (-s) (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h2)

omit hR in
/-- an invariant of degree `Mh` that is not `0` on the mirrors and on the zeros of `p_o` and `p_last`, if `d_1` divides `Mh` -/
theorem exists_f (hR : ∀ w, D.R w = mat w) {M e : ℕ} (hM : 1 ≤ M) (he : M * D.h = D.d o * e) : ∃ f, IsInv W f ∧ f.IsHomogeneous (M * D.h) ∧
    (∀ y, y ≠ 0 → eval y (D.p o) = 0 ∨ eval y (D.p D.last) = 0 → eval y f ≠ 0) ∧ ∀ w : W, w ≠ 1 → ∀ y, y ≠ 0 → D.act w y = y → eval y f ≠ 0 := by
  classical
  have hh : 0 < M * D.h := Nat.mul_pos hM D.h_pos
  have he0 : e ≠ 0 := fun h => by rw [h, mul_zero] at he; omega
  obtain ⟨Y, hY⟩ := exists_Y D
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (insert (0 : ℂ) (Finset.univ.image fun w : W => -(eval (Y w) (D.p D.last) ^ M / eval (Y w) (D.p o) ^ e)))
  have hs0 : s ≠ 0 := fun h => hs (h ▸ Finset.mem_insert_self _ _)
  have hsb : ∀ w, s ≠ -(eval (Y w) (D.p D.last) ^ M / eval (Y w) (D.p o) ^ e) := fun w h =>
    hs (h ▸ Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩))
  let f : MvPolynomial (Fin 2) ℂ := D.p D.last ^ M + C s * D.p o ^ e
  have hfe : ∀ y, eval y f = eval y (D.p D.last) ^ M + s * eval y (D.p o) ^ e := fun y => by simp [f]
  have hinv : ∀ (w : W) x j, eval (mat w *ᵥ x) (D.p j) = eval x (D.p j) := fun w x j => by
    have := D.inv w x j; rwa [show D.ρ w = mat w from hR w] at this
  have hfh : f.IsHomogeneous (M * D.h) := by
    have h1 := (D.hom D.last).pow M
    have h2 := (isHomogeneous_C (Fin 2) s).mul ((D.hom o).pow e)
    rw [D.d_last, mul_comm] at h1
    rw [zero_add, ← he] at h2
    exact h1.add h2
  have h1 : ∀ y, y ≠ 0 → eval y (D.p o) = 0 ∨ eval y (D.p D.last) = 0 → eval y f ≠ 0 := by
    intro y hy h
    rw [hfe]
    rcases h with h | h
    · rw [h, zero_pow he0, mul_zero, add_zero]; exact pow_ne_zero _ (P_ne D ho hy h)
    · rw [h, zero_pow (by omega), zero_add]; exact mul_ne_zero hs0 (pow_ne_zero _ fun h' => P_ne D ho hy h' h)
  refine ⟨f, fun w x => by rw [hfe, hfe, hinv, hinv], hfh, h1, fun w hw y hy hy1 h0 => ?_⟩
  obtain ⟨hY0, hY1, c, hc0, hcy⟩ := hY w hw y hy hy1
  have h2 : eval (Y w) f = 0 := by rw [hcy, NCL.Dat.hom_eval hfh, h0, mul_zero]
  have h3 : eval (Y w) (D.p o) ≠ 0 := fun h => h1 _ hY0 (Or.inl h) h2
  refine hsb w ?_
  rw [hfe] at h2
  have h4 := pow_ne_zero e h3
  field_simp
  linear_combination h2

/-- **the second half**: a system that is not reduced for `M ≥ 2` if `d_1` divides `h` or `M ≥ 3` -/
theorem not_red_half (hW : IsCRG W) {M : ℕ} (hM : 2 ≤ M) (h : D.d o ∣ D.h ∨ 3 ≤ M) : NotRed W (M * D.h + 1) := by
  have hinv : ∀ (w : W) x j, eval (mat w *ᵥ x) (D.p j) = eval x (D.p j) := fun w x j => by
    have := D.inv w x j; rwa [show D.ρ w = mat w from hR w] at this
  have hd2 := D.d_ge o
  have hh := D.h_pos
  by_cases h1 : D.d o ∣ (M - 1) * D.h
  · obtain ⟨e, he⟩ := h1
    have he0 : e ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at he
      exact absurd (Nat.mul_eq_zero.mp he) (by omega)
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
    have hFh : (D.p o ^ (k + 1 + 1)).IsHomogeneous ((M - 1) * D.h + D.d o) := by
      have := (D.hom o).pow (k + 1 + 1)
      rwa [Nat.mul_succ, ← he] at this
    have hFi : IsInv W (D.p o ^ (k + 1 + 1)) := fun w x => by rw [map_pow, map_pow, hinv]
    obtain ⟨y, hy, hy0⟩ := binary_zero (by omega) (D.hom o)
    have hc : ∃ y : Fin 2 → ℂ, y ≠ 0 ∧ eval y (D.p o ^ (k + 1 + 1)) = 0 ∧ ∀ u, de y u (D.p o ^ (k + 1 + 1)) = 0 :=
      ⟨y, hy, by rw [map_pow, hy0, zero_pow (by omega)], fun u => by rw [de_pow, hy0, zero_pow (by omega)]; ring⟩
    have hz : ∀ y : Fin 2 → ℂ, eval y (D.p o ^ (k + 1 + 1)) = 0 → eval y (D.p o) = 0 := fun y h => by
      rw [map_pow] at h; exact eq_zero_of_pow_eq_zero h
    by_cases h2 : D.d o ∣ D.h
    · obtain ⟨e', he'⟩ := Dvd.dvd.mul_left h2 M
      obtain ⟨f, hf, hfh, hf1, hf2⟩ := exists_f D ho hR (by omega) he'
      exact core D hR ho (by omega) hFi hf hFh hfh (fun y hy h => hf1 y hy (Or.inl (hz y h))) hf2 hc
    · refine core D hR ho (f := D.p D.last ^ M) (by omega) hFi (fun w x => by rw [map_pow, map_pow, hinv]) hFh ?_ (fun y hy h => ?_) (fun w hw y hy hy1 => ?_) hc
      · have := (D.hom D.last).pow M
        rwa [D.d_last, mul_comm] at this
      · rw [map_pow]; exact pow_ne_zero _ (P_ne D ho hy (hz y h))
      · rw [map_pow]; exact pow_ne_zero _ (last_ne D hR ho h2 hw hy hy1)
  · have h2 : ¬ D.d o ∣ D.h := fun h => h1 (Dvd.dvd.mul_left h _)
    have hM3 : 3 ≤ M := h.resolve_left h2
    have h3 := dvd_two D hR ho hW
    obtain ⟨j, hj⟩ | ⟨j, hj⟩ := Nat.even_or_odd M
    · obtain ⟨e, he⟩ : D.d o ∣ M * D.h := by
        rw [show M * D.h = j * (2 * D.h) by rw [hj]; ring]; exact Dvd.dvd.mul_left h3 j
      obtain ⟨f, hf, hfh, hf1, hf2⟩ := exists_f D ho hR (by omega) he
      obtain ⟨k, rfl⟩ : ∃ k, M = k + 3 := ⟨M - 3, by omega⟩
      obtain ⟨y, hy, hy0⟩ := binary_zero hh (D.d_last ▸ D.hom D.last)
      refine core D hR ho (F := D.p o * D.p D.last ^ (k + 1 + 1)) (by omega) (fun w x => by rw [map_mul, map_mul, map_pow, map_pow, hinv, hinv]) hf ?_ hfh (fun y hy h => hf1 y hy ?_) hf2
        ⟨y, hy, by rw [map_mul, map_pow, hy0, zero_pow (by omega), mul_zero], fun u => by
          rw [NCL.de_mul, de_pow, map_pow, hy0, zero_pow (by omega), zero_pow (by omega)]; ring⟩
      · have := (D.hom o).mul ((D.hom D.last).pow (k + 1 + 1))
        rwa [D.d_last, show D.d o + D.h * (k + 1 + 1) = (k + 3 - 1) * D.h + D.d o by rw [show k + 3 - 1 = k + 1 + 1 by omega]; ring] at this
      · rw [map_mul, map_pow] at h
        exact (mul_eq_zero.mp h).imp id fun h => eq_zero_of_pow_eq_zero h
    · exact (h1 (by rw [show (M - 1) * D.h = j * (2 * D.h) by rw [hj, Nat.add_sub_cancel]; ring]; exact Dvd.dvd.mul_left h3 j)).elim

end data

/-- **Rank two.** `W` is a finite irreducible complex reflection group of rank 2 with `d_i + d*_i = h`, `d` the list of its degrees, `k ≥ 1`.
Each system of degree `kh + 1` is reduced if and only if `k = 1`, or `k = 2` and the smaller degree does not divide `h`. -/
theorem rank_two {W : Subgroup (GL (Fin 2) ℂ)} (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {d : Fin 2 → ℕ} (hd : IsDegrees W d) {k : ℕ} (hk : 1 ≤ k) :
    (∀ T : EqMaps W (k * h + 1), IsSystem W (k * h + 1) T.1 → T ∈ RedSys W (k * h + 1)) ↔ k = 1 ∨ k = 2 ∧ ¬ min (d 0) (d 1) ∣ h := by
  have := hW.finite
  have := Fintype.ofFinite W
  obtain ⟨D, rfl, hR, s, hs⟩ := ComplexParking.Sieve.exists_data hW hD hd
  obtain ⟨o, ho⟩ : ∃ o, o ≠ D.last := exists_ne _
  have hmin : min (d 0) (d 1) = D.d o := by
    have h1 : d (s o) = D.d o := (hs o).symm
    have h2 : d (s D.last) = D.h := by rw [← hs, D.d_last]
    have h3 := D.d_lt o ho
    have h4 : s o ≠ s D.last := fun h => ho (s.injective h)
    have h5 : (s o = 0 ∧ s D.last = 1) ∨ (s o = 1 ∧ s D.last = 0) := by
      revert h4; generalize s o = a; generalize s D.last = b
      revert a b; decide
    rcases h5 with ⟨h6, h7⟩ | ⟨h6, h7⟩ <;> rw [h6] at h1 <;> rw [h7] at h2 <;> omega
  rw [hmin]
  constructor
  · intro H
    by_contra hc
    obtain ⟨T, hT, hT'⟩ := not_red_half D hR ho hW (M := k) (by omega) (by
      by_cases h1 : D.d o ∣ D.h
      · exact Or.inl h1
      · refine Or.inr ?_
        by_contra h2
        exact hc (by rcases (by omega : k = 1 ∨ k = 2) with h | h
                     · exact Or.inl h
                     · exact Or.inr ⟨h, h1⟩))
    exact hT' (H T hT)
  · exact fun h T hT => red_half D hR ho h T hT

/-- **G(m,1,2)**, `m ≥ 2`, `h = 2m`: each system of degree `kh + 1` is reduced if and only if `k = 1` -/
theorem Gm12 {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (hk : 1 ≤ k) :
    (∀ T : EqMaps (ComplexParking.Fam.G m) (k * (2 * m) + 1), IsSystem (ComplexParking.Fam.G m) (k * (2 * m) + 1) T.1 → T ∈ RedSys (ComplexParking.Fam.G m) (k * (2 * m) + 1)) ↔ k = 1 := by
  obtain ⟨h1, h2, h3, -⟩ := ComplexParking.Sieve.fam_ok hm
  rw [rank_two h1 h2 h3 hk]
  refine ⟨fun h => h.resolve_right fun h => h.2 ?_, Or.inl⟩
  have h4 : min (![m, 2 * m] 0) (![m, 2 * m] 1) = m := min_eq_left (show m ≤ 2 * m by omega)
  rw [h4]; exact Dvd.intro_left 2 rfl

/-- the degrees `4, 6` (these are the degrees of `G_4`, table of Shephard and Todd): each system is reduced if and only if `k ≤ 2` -/
theorem degrees_four_six {W : Subgroup (GL (Fin 2) ℂ)} (hW : IsCRG W) (hD : IsDuality W 6) (hd : IsDegrees W ![4, 6]) {k : ℕ} (hk : 1 ≤ k) :
    (∀ T : EqMaps W (k * 6 + 1), IsSystem W (k * 6 + 1) T.1 → T ∈ RedSys W (k * 6 + 1)) ↔ k ≤ 2 := by
  rw [rank_two hW hD hd hk]
  have : ¬ min (![4, 6] 0) (![4, 6] 1) ∣ 6 := by decide
  constructor
  · rintro (h | h) <;> omega
  · intro h
    rcases (by omega : k = 1 ∨ k = 2) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, this⟩

end NONREAL
