/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.TextGradients
public import StrongParking.ShortProofs.AppendixBNotReduced

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Place: the paper "The Strong Parking Conjecture for reflection groups".

=== HAND PROOF
facts_one. Let the degrees increase. The gradients of f_1, .., f_n are a basis of the equivariant fields, with the codegrees d_i - 2, and the duality of W is d_i + codegree_(n+1-i) = h. So d_i + d_(n+1-i) = h + 2. Exactly one degree is h, and it is the largest one, so d_n = h and d_1 = 2; the other degrees are smaller than h, so d_i > 2 for i > 1 by the duality. As n >= 3, d_2 <= d_(n-1) = h + 2 - d_2. Let g be an invariant of degree m < d_2. It is a polynomial in the basic invariants, and by the degree only f_1 occurs. So g = a (x,x)^(m/2), and g = 0 if m is odd. With m = 1 and m = 2 this gives the two special cases, because d_2 > 2.

facts_two. T is equivariant, so T = sum a_i(f) grad f_i, because the gradients are a basis of the equivariant fields. The coefficients of grad f_i are homogeneous of degree d_i - 1. The homogeneous part of degree kh + 1 of this equation is T = sum g_i grad f_i, where g_i is the homogeneous part of degree kh + 1 - (d_i - 1) of a_i(f). W acts linearly, so g_i is invariant.

facts_four. If lambda = 0, then T(v) = 0 and v = 0, because 0 is the only zero of a system. C is algebraically closed, so s exists. T is homogeneous of degree kh + 1, so T(sv) = s^(kh) s lambda v = sv, and the derivatives of T are homogeneous of degree kh, so dT(sv) = s^(kh) dT(v). If dT(v) u = lambda u with u not 0, then dT(sv) u = u, so the fixed point sv is not simple.

=== PRINTED TEXT
(a) (R1): "(R1) An invariant quadratic form is unique up to a factor, and $d_i + d_{n+1-i} = h+2$ (Section 3.3). So $2 = d_1 < d_2$ and $d_{n-1} < d_n = h$. We put $d \coloneqq d_2 \ge 3$. As $n \ge 3$, we have $kh + 2 \ge h + 2 = d_2 + d_{n-1} \ge 2d$. An invariant of degree less than $d$ is a multiple of a power of $f_1$. There is no invariant of degree $1$ except $0$."
(b) (R2): "(R2) Every element of $\mathcal A$ is $T = \sum_i g_i\grad f_i$ with invariants $g_i$ that are $0$ or of degree $kh + 2 - d_i$ (Section 3.3)."
(c) (R4): "(R4) Let $T$ be a system and $T(v) = \lambda v$ with $v \ne 0$. Then $\lambda \ne 0$. For $s^{kh} = \lambda^{-1}$ the point $sv$ is a fixed point, and $dT(sv) = \lambda^{-1}dT(v)$. So if $\lambda$ is an eigenvalue of $dT(v)$, then $T$ is not reduced."

=== STATEMENTS
W is a finite irreducible real reflection group, c a Coxeter element, h = orderOf c, cx W the complexification, f basic invariants of cx W of degrees d.
* facts_one : (a). For n >= 3 and increasing degrees: d_i + d_(n+1-i) = h + 2; d_1 = 2 and d_i > 2 for i > 1; d_n = h and d_i < h for i < n; 2 d_2 <= h + 2. For an invariant g of degree m: g = 0 for m = 1; g = a (x,x) for m = 2; g = a (x,x)^(m/2) for m < d_2, with a = 0 if m is odd.
* facts_two : (b). For every k and T in the space A of the equivariant maps of degree kh + 1 (GSTRONG.HomW) there are invariants g_i, homogeneous of degree kh + 2 - d_i, with T = sum g_i grad f_i.
* facts_four : (c). For k >= 1, a system T and v not 0 with T(v) = lambda v: lambda is not 0; there is s with s^(kh) = 1/lambda; for each such s, T(sv) = sv and dT(sv) = (1/lambda) dT(v); if lambda is an eigenvalue of dT(v), then T is not reduced.

Differences. (1) "Homogeneous of degree m" allows the polynomial 0. For k = 0 and d_i > 2 the number kh + 2 - d_i is cut off at 0; the paper has k >= 1. (2) The inequality kh + 2 >= h + 2 for k >= 1 is not written out. (3) (R3) is Lemma 4.1(1); it is TextFactThree.facts_three and is not stated here.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed sentence.
* facts_one : SAME.
* facts_two : STRONGER: also k = 0, every rank and every system of basic invariants.
* facts_four : STRONGER: c is any element, and n any rank.
-/

namespace StrongParking.TextFacts

open MvPolynomial Module Matrix
open ComplexParking HXP6R95Aux P6R95

variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}

/-- the polynomials of the record `D` are basic invariants of the complex group -/
theorem dat_basic [Fintype W] {D : NCL.Dat (Fin n) W} (hρ : D.ρ = NCL.matH W) : BasicInv (cx W) D.p D.d := by
  have ha : ∀ (w : W) x, mat (e W w) *ᵥ x = D.act w x := fun w x => (NRK2.act_cmat hρ w x).symm
  refine ⟨D.hom, fun i w x => ?_, fun p hp => D.gen p fun w x => ?_⟩
  · obtain ⟨w, rfl⟩ := e_surj w
    rw [ha]; exact D.inv w x i
  · have := hp (e W w) x
    rw [ha] at this; exact this

/-! ## (R1) -/
theorem facts_one (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (hn : 3 ≤ n) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ}
    (hf : BasicInv (cx W) f d) (hd : Monotone d) :
    (∀ i, d i + d (Fin.rev i) = orderOf c + 2) ∧
    d ⟨0, by omega⟩ = 2 ∧ (∀ i : Fin n, 1 ≤ i.1 → 2 < d i) ∧
    d ⟨n - 1, by omega⟩ = orderOf c ∧ (∀ i : Fin n, i.1 < n - 1 → d i < orderOf c) ∧
    2 * d ⟨1, by omega⟩ ≤ orderOf c + 2 ∧
    ∀ (g : MvPolynomial (Fin n) ℂ) (m : ℕ), g.IsHomogeneous m → (∀ (w : cx W) x, eval (mat w *ᵥ x) g = eval x g) →
      (m = 1 → g = 0) ∧ (m = 2 → ∃ a, g = C a * ∑ i, X i ^ 2) ∧
      (m < d ⟨1, by omega⟩ → ∃ a, g = C a * (∑ i, X i ^ 2) ^ (m / 2) ∧ (Odd m → a = 0)) := by
  classical
  have := hW.fin
  have := Fintype.ofFinite W
  obtain ⟨D, hDc, hρ, hh⟩ := PARKRANGE.get_dat hW hc
  have hDf := dat_basic hρ
  obtain ⟨σ, hσ⟩ := degrees_perm (crg hW hc) ⟨f, hf⟩ ⟨D.p, hDf⟩
  obtain ⟨-, h2, -, -, hdu⟩ := TextGradients.gradients_basis hW hc hf
  have hdu := hdu hd
  have a1 : ∀ i, d i + d (Fin.rev i) = orderOf c + 2 := fun i => by have := hdu i; have := h2 i; have := h2 (Fin.rev i); omega
  have a2 : ∀ i, i ≠ σ D.last → d i < orderOf c := fun i hi => by
    have h3 := D.d_lt (σ.symm i) (fun h => hi (by rw [← h, Equiv.apply_symm_apply]))
    rwa [hσ, Equiv.apply_symm_apply, hh] at h3
  have a3 : d (σ D.last) = orderOf c := by rw [← hσ, D.d_last, hh]
  have a4 : σ D.last = ⟨n - 1, by omega⟩ := by
    by_contra h
    have h3 := a2 _ (Ne.symm h)
    have h4 : d (σ D.last) ≤ d ⟨n - 1, by omega⟩ := hd (Fin.le_def.mpr (by have := (σ D.last).2; simp only; omega))
    omega
  have r0 : Fin.rev (⟨n - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ := by ext; simp [Fin.rev]; omega
  have a5 : d ⟨0, by omega⟩ = 2 := by have := a1 ⟨n - 1, by omega⟩; rw [r0, ← a4, a3] at this; omega
  have a6 : ∀ i : Fin n, i.1 < n - 1 → d i < orderOf c := fun i hi => a2 i (by rw [a4]; rintro rfl; simp at hi)
  have a7 : ∀ i : Fin n, 1 ≤ i.1 → 2 < d i := fun i hi => by
    have := a6 (Fin.rev i) (by simp [Fin.rev]; omega); have := a1 i; omega
  have hQ : NCL.Dat.p D D.one = C (1 / 2) * ∑ i, X i ^ 2 := MvPolynomial.funext fun x => by
    rw [D.p_one]; simp [dotProduct, pow_two]; ring
  have hone : σ D.one = ⟨0, by omega⟩ := by
    by_contra h
    have h3 := a7 (σ D.one) (by rcases Nat.eq_zero_or_pos (σ D.one).1 with h0 | h0; exact absurd (Fin.ext h0) h; exact h0)
    rw [← hσ, D.d_one] at h3; omega
  have low : ∀ (g : MvPolynomial (Fin n) ℂ) (m : ℕ), g.IsHomogeneous m → (∀ (w : cx W) x, eval (mat w *ᵥ x) g = eval x g) → m < d ⟨1, by omega⟩ →
      ∃ a, g = C a * (∑ i, X i ^ 2) ^ (m / 2) ∧ (Odd m → a = 0) := fun g m hg hi hm => by
    have hg' : g ∈ NRK2.Inv D.p m := AppendixB.inv_mem hg fun w x => by rw [NRK2.act_cmat hρ]; exact hi (e W w) x
    obtain ⟨a, ha, ho⟩ := AppendixB.low_inv hg' fun i hi => by
      rw [hσ]
      refine lt_of_lt_of_le hm (hd (Fin.le_def.mpr ?_))
      rcases Nat.eq_zero_or_pos (σ i).1 with h0 | h0
      · exact absurd (σ.injective ((Fin.ext h0 : σ i = ⟨0, by omega⟩).trans hone.symm)) hi
      · exact h0
    refine ⟨a * (1 / 2) ^ (m / 2), ?_, fun h => by rw [ho h, zero_mul]⟩
    rw [ha, AppendixB.q, hQ, mul_pow, map_mul, map_pow, mul_assoc]
  have a8 := a7 ⟨1, by omega⟩ le_rfl
  refine ⟨a1, a5, a7, by rw [← a4, a3], a6, ?_, fun g m hg hi => ⟨fun h => ?_, fun h => ?_, low g m hg hi⟩⟩
  · have h3 := a1 ⟨1, by omega⟩
    have h4 : d ⟨1, by omega⟩ ≤ d (Fin.rev ⟨1, by omega⟩) := hd (Fin.le_def.mpr (by simp [Fin.rev]; omega))
    omega
  · obtain ⟨a, ha, ho⟩ := low g m hg hi (by omega)
    rw [ha, ho (by rw [h]; exact odd_one), map_zero, zero_mul]
  · obtain ⟨a, ha, -⟩ := low g m hg hi (by omega)
    exact ⟨a, by rw [ha, h, Nat.div_self two_pos, pow_one]⟩

/-! ## (R2) -/
theorem facts_two (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ}
    (hf : BasicInv (cx W) f d) (k : ℕ) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : T ∈ GSTRONG.HomW W (k * orderOf c + 1)) :
    ∃ g : Fin n → MvPolynomial (Fin n) ℂ, (∀ i, (g i).IsHomogeneous (k * orderOf c + 2 - d i)) ∧
      (∀ i (w : cx W) x, eval (mat w *ᵥ x) (g i) = eval x (g i)) ∧ ∀ s, T s = ∑ i, g i * pderiv s (f i) := by
  obtain ⟨hB, h2, -⟩ := TextGradients.gradients_basis hW hc hf
  have hE : IsEquiv (cx W) T := fun w x => by
    obtain ⟨w, rfl⟩ := e_surj w
    exact funext fun i => hT.2 w x i
  obtain ⟨a, ha⟩ := hB.gen T hE
  have hI : ∀ i, IsInv (cx W) (aeval f (a i)) := fun i w x => by
    rw [NCL.eval_aeval, NCL.eval_aeval]
    exact congrArg (fun z => eval z (a i)) (funext fun j => hf.inv j w x)
  refine ⟨fun i => ComplexParking.hc (k * orderOf c + 1) (d i - 1) (aeval f (a i)), fun i => ?_, fun i => (hI i).hc _ _, fun s => ?_⟩
  · have h3 := hc_hom (k * orderOf c + 1) (d i - 1) (aeval f (a i))
    rwa [show k * orderOf c + 1 - (d i - 1) = k * orderOf c + 2 - d i by have := h2 i; omega] at h3
  · have h3 : homogeneousComponent (k * orderOf c + 1) (T s) = T s := by rw [comp_of_hom (hT.1 s), ite_eq_left rfl]
    rw [← h3, ha s, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm (aeval f (a i)), comp_mul ((hf.hom i).pderiv (i := s)), mul_comm]

/-! ## (R4) -/
theorem facts_four (hW : NCCount.IsFinIrrRefl W) {k : ℕ} (hk : 1 ≤ k) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : PaperP.IsSys W (k * orderOf c + 1) T)
    {v : Fin n → ℂ} (hv : v ≠ 0) {l : ℂ} (hl : (fun i => eval v (T i)) = l • v) :
    l ≠ 0 ∧ (∃ s : ℂ, s ^ (k * orderOf c) = l⁻¹) ∧
    (∀ s : ℂ, s ^ (k * orderOf c) = l⁻¹ → (fun i => eval (s • v) (T i)) = s • v ∧ Printed.dT T (s • v) = l⁻¹ • Printed.dT T v) ∧
    ((∃ u : Fin n → ℂ, u ≠ 0 ∧ Printed.dT T v *ᵥ u = l • u) → ¬ PaperP.Reduced T) := by
  have := hW.fin
  have hN : 0 < k * orderOf c := Nat.mul_pos hk (orderOf_pos c)
  have hl0 : l ≠ 0 := by
    rintro rfl
    exact hv (hT.2 v fun i => by have := congrFun hl i; simpa using this)
  obtain ⟨s0, hs0⟩ := IsAlgClosed.exists_pow_nat_eq l⁻¹ hN
  have key : ∀ s : ℂ, s ^ (k * orderOf c) = l⁻¹ → (fun i => eval (s • v) (T i)) = s • v ∧ Printed.dT T (s • v) = l⁻¹ • Printed.dT T v := fun s hs => by
    constructor
    · funext i
      rw [NCL.Dat.hom_eval (hT.1.1 i), pow_succ, hs, show eval v (T i) = l * v i from congrFun hl i, Pi.smul_apply, smul_eq_mul]
      field_simp
    · ext i j
      have h3 := NCL.Dat.hom_eval ((hT.1.1 i).pderiv (i := j)) s v
      rw [Nat.add_sub_cancel, hs] at h3
      exact h3
  refine ⟨hl0, ⟨s0, hs0⟩, key, fun ⟨u, hu, hu'⟩ hR => hu ?_⟩
  obtain ⟨k1, k2⟩ := key s0 hs0
  refine hR (s0 • v) (fun i => congrFun k1 i) u ?_
  change Printed.dT T (s0 • v) *ᵥ u = u
  rw [k2, smul_mulVec, hu', smul_smul, inv_mul_cancel₀ hl0, one_smul]

end StrongParking.TextFacts
