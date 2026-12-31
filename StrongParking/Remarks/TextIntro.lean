/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Statements
public import StrongParking.ExampleS4
public import StrongParking.Remarks.S9_3

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Place: the paper "The Strong Parking Conjecture for reflection groups".

=== HAND PROOF
one_system, one_system_duality. Let N = kh+1. The quotient of C[V] by the T_i - x_i has dimension N^n, and it is the sum of the local multiplicities. So the set V^T is finite, and each of the three conditions "V^T has N^n points", "all multiplicities are 1" and "T is reduced" implies the others (red_iff_ncard). If T is reduced, the main theorem gives the bijection. Conversely, let a bijection V^T -> Park_c(k) exist. A reduced system T_0 exists, and the main theorem gives a bijection V^{T_0} -> Park_c(k). So V^T has as many points as V^{T_0}, that is N^n, and T is reduced.

smallest_failure. By the theorem on the range (strong_range), for k = 1 the strong form holds exactly for n <= 2. So a failure has n >= 3. Let d_1, .., d_n be the degrees, h the largest. Then d_i >= 2, all other degrees are smaller than h, 2 sum d_i = n(h+2) and |W| = prod d_i. For n = 3 let a, b be the other degrees: 2(a+b) = h+6 and a, b < h give a+b >= 5, h >= 4 and ab >= 6, so |W| >= 24. For n >= 4 we have h >= 3 and |W| >= 3 * 2^3 = 24. The group W4 of the module ExampleS4 (S_4 on the sum-zero space) has rank 3 and order 24, and the strong form fails for it.

end_node_fixed. Let N >= 2 be the degree. As T has the only zero 0, lambda is not 0. Choose a with a^(N-1) = 1/lambda. Then T(av) = a^N lambda v = av, and dT(av) = a^(N-1) dT(v) is 1 on the orthogonal space of v. This space is not 0, because n >= 2.

=== PRINTED TEXT
(a) Abstract: "We prove, without the classification, that a map has this match exactly when each fixed point has multiplicity one, which Rhoades proved generic."
(b) After Theorem 1.2: "if there is a bijection $V^T \to \Park_c(k)$, then $T$ has $(kh+1)^n$ fixed points, so $T$ is reduced; the converse is Theorem 1.1(2). For $k = 1$ the group of smallest rank and order for which it fails is $W = S_4$."
(c) Section 1.7: "If $T$ is a system of degree $kh+1$ with $\mu = \lambda$, then a multiple of $v$ is a fixed point of $T$ at which $1$ is an eigenvalue of the differential."

=== STATEMENTS
* one_system : (a), (b). W is a finite irreducible real reflection group, c a Coxeter element, h its order, k = m+1, T a system of degree kh+1. An equivariant bijection V^T -> Park_c(k) (IsoR) exists if and only if each fixed point has multiplicity 1; if and only if T is reduced; if and only if V^T has exactly (kh+1)^n points.
* one_system_duality : the same for a finite irreducible complex reflection group with (D) and an element c with a regular eigenvector for omega^(-k): the bijection exists if and only if all multiplicities are 1, if and only if T is reduced.
* smallest_failure : (b), second sentence. If the strong form fails for (W, k = 1), then n >= 3 and |W| >= 24. The group W4 is a finite irreducible reflection group of rank 3, isomorphic to S_4, of order 24, it has a Coxeter element, and the strong form fails for it and each of its Coxeter elements.
* end_node_fixed : (c). n >= 2, T is a tuple of n homogeneous polynomials of degree N >= 2 with the only common zero 0, v is not 0, T(v) = lambda v, and dT(v)u = lambda u for each u orthogonal to v. Then there are a not 0 and u not 0, u orthogonal to v, with T(av) = av and dT(av)u = u. The sentence before it in the paper (T(v) = lambda v and dT(v) is a scalar mu on the orthogonal space, for the vector v of an end node) is the theorem AppendixB.line_exists of the repository.

Differences. (1) "Simple" is that the local multiplicity mult T v is 1. (2) IsoR is an equivariant bijection, not only a bijection of sets; the forward direction uses only that it is a bijection. (3) NOT STATED: that S_4 is the only group of rank 3 and order 24 for which the strong form fails; TextSmallest.smallest_group states it.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed sentence.
* one_system : SAME.
* one_system_duality : STRONGER: all complex W with (D), all such c and all primitive omega. The number of the fixed points is only in one_system.
* smallest_failure : WEAKER. Missing: that S_4 is the only such group of rank 3 and order 24. TextSmallest.smallest_group has the whole sentence.
* end_node_fixed : STRONGER: no group is needed, and the degree is any N >= 2.
-/

namespace StrongParking.TextIntro

open MvPolynomial Module Matrix
open ComplexParking
open PaperP
open HXP6R95Aux (e e_surj e_inj)
open P6R95 (cx)

/-! ## One system -/
theorem red_iff_ncard {n N : ℕ} (hN : 2 ≤ N) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : ∀ i, (T i).IsHomogeneous N)
    (h0 : ∀ x, (∀ i, eval x (T i) = 0) → x = 0) :
    (VT T).Finite ∧ (Printed.IsRed T ↔ (VT T).ncard = N ^ n) ∧ (Printed.IsRed T ↔ ∀ v ∈ VT T, PARKDEGEN.mult T v = 1) := by
  have h1 : Printed.IsSys (⊥ : Subgroup (GL (Fin n) ℂ)) N T := ⟨fun w x => by
    have : w = 1 := Subsingleton.elim _ _
    subst this; simp [mat], hT, h0⟩
  have e1 : Printed.FixT T = VT T := Set.ext fun x => _root_.funext_iff
  have h2 := Printed.red_iff_count hN h1
  haveI := (PARKDEGEN.quot_finrank hN hT h0).1
  rw [e1] at h2
  refine ⟨h2.1, h2.2, ?_⟩
  rw [Printed.IsRed, e1]
  exact forall₂_congr fun v hv => (PARKDEGEN.mult_eq_one_iff hv).symm

theorem ncard_bij {α β : Type*} {Φ : α → β} {A : Set α} {B : Set β} (h : Set.BijOn Φ A B) : A.ncard = B.ncard := by
  exact h.ncard_eq

theorem one_system {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}
    (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (m : ℕ) {T : Fin n → MvPolynomial (Fin n) ℂ}
    (hT : PaperP.IsSys W ((m + 1) * orderOf c + 1) T) :
    (IsoR c m T ↔ ∀ v ∈ VT T, PARKDEGEN.mult T v = 1) ∧ (IsoR c m T ↔ Reduced T) ∧
      (IsoR c m T ↔ (VT T).ncard = ((m + 1) * orderOf c + 1) ^ n) := by
  obtain ⟨-, ⟨T0, hT0, hr0⟩, hiso, -⟩ := StrongParking.intro_main hW hc m
  have hN := two_le (c := c) hW m
  have k := red_iff_ncard hN hT.1.1 hT.2
  have k0 := red_iff_ncard hN hT0.1.1 hT0.2
  have e1 : Printed.IsRed T ↔ Reduced T := Iff.of_eq (by
    unfold Printed.IsRed Reduced Printed.dT
    rw [show Printed.FixT T = VT T from Set.ext fun x => _root_.funext_iff])
  have e0 : Printed.IsRed T0 ↔ Reduced T0 := Iff.of_eq (by
    unfold Printed.IsRed Reduced Printed.dT
    rw [show Printed.FixT T0 = VT T0 from Set.ext fun x => _root_.funext_iff])
  obtain ⟨Φ0, hΦ0, -⟩ := hiso T0 hT0 hr0
  have h1 : IsoR c m T ↔ Reduced T := by
    refine ⟨fun ⟨Φ, hΦ, _⟩ => ?_, hiso T hT⟩
    rw [← e1, k.2.1, ncard_bij hΦ, ← ncard_bij hΦ0]
    exact k0.2.1.mp (e0.mpr hr0)
  exact ⟨by rw [h1, ← e1, k.2.2], h1, by rw [h1, ← e1, k.2.1]⟩

theorem one_system_duality {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {d ds : Fin n → ℕ} {h : ℕ} (S : DualData W d ds h) (m : ℕ)
    {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * h)) {c : W} (hc : Galois.IsEig c (ω ^ (-((m + 1 : ℕ) : ℤ))))
    {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : PARKDEGEN.IsSystem W ((m + 1) * h + 1) T) :
    (Iso c m ω T ↔ ∀ v ∈ VT T, PARKDEGEN.mult T v = 1) ∧ (Iso c m ω T ↔ Printed.IsRed T) := by
  obtain ⟨-, -, H⟩ := StrongParking.intro_duality S m hω
  obtain ⟨-, ⟨T0, hT0⟩, hiso, -⟩ := H c hc
  have hN : 2 ≤ (m + 1) * h + 1 := by have : 0 < (m + 1) * h := Nat.mul_pos (Nat.succ_pos m) S.pos; omega
  have k := red_iff_ncard hN hT.1.1 hT.2
  have k0 := red_iff_ncard hN hT0.1.1.1 hT0.1.2
  have e : ∀ T : Fin n → MvPolynomial (Fin n) ℂ, Printed.IsRed T ↔ ∀ x ∈ VT T, ∀ u : Fin n → ℂ, (Matrix.of fun i j => eval x (pderiv j (T i))) *ᵥ u = u → u = 0 := fun T => Iff.of_eq (by
    unfold Printed.IsRed Printed.dT
    rw [show Printed.FixT T = VT T from Set.ext fun x => _root_.funext_iff])
  obtain ⟨Φ0, hΦ0, -⟩ := hiso T0 hT0
  have h1 : Iso c m ω T ↔ Printed.IsRed T := by
    refine ⟨fun ⟨Φ, hΦ, _⟩ => ?_, fun h => hiso ⟨T, hT.1⟩ ⟨hT, (e T).mp h⟩⟩
    rw [k.2.1, ncard_bij hΦ, ← ncard_bij hΦ0]
    exact k0.2.1.mp ((e T0.1).mpr hT0.2)
  exact ⟨by rw [h1, k.2.2], h1⟩

/-! ## The line of an end node -/
theorem end_node_fixed {n N : ℕ} (hn : 2 ≤ n) (hN : 2 ≤ N) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : ∀ i, (T i).IsHomogeneous N)
    (h0 : ∀ x, (∀ i, eval x (T i) = 0) → x = 0) {v : Fin n → ℂ} (hv : v ≠ 0) {l : ℂ} (hl : (fun i => eval v (T i)) = l • v)
    (hd : ∀ u : Fin n → ℂ, v ⬝ᵥ u = 0 → Printed.dT T v *ᵥ u = l • u) :
    ∃ a : ℂ, a ≠ 0 ∧ a • v ∈ Printed.FixT T ∧ ∃ u : Fin n → ℂ, u ≠ 0 ∧ v ⬝ᵥ u = 0 ∧ Printed.dT T (a • v) *ᵥ u = u := by
  have hs : ∀ {p : MvPolynomial (Fin n) ℂ} {k : ℕ}, p.IsHomogeneous k → ∀ (a : ℂ) x, eval (a • x) p = a ^ k * eval x p := by
    intro p k hp a x
    rw [eval_eq, eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have h1 : ∑ i ∈ m.support, m i = k := by
      have := hp (mem_support_iff.mp hm)
      rwa [Finsupp.weight_apply, Finsupp.sum, Finset.sum_congr rfl fun i _ => by rw [Pi.one_apply, smul_eq_mul, mul_one]] at this
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1]
    ring
  have hl0 : l ≠ 0 := fun h => hv (h0 v fun i => by have := congrFun hl i; rw [h, zero_smul] at this; exact this)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (l⁻¹) (show 0 < N - 1 by omega)
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at ha; exact inv_ne_zero hl0 ha.symm
  have hN1 : a ^ N = a * l⁻¹ := by rw [← ha, ← pow_succ']; congr 1; omega
  refine ⟨a, ha0, ?_, ?_⟩
  · change (fun i => eval (a • v) (T i)) = a • v
    funext i
    have := congrFun hl i
    beta_reduce at this
    rw [hs (hT i), this, hN1]; simp only [Pi.smul_apply, smul_eq_mul]; field_simp
  · obtain ⟨u, hu0, hu⟩ : ∃ u : Fin n → ℂ, u ≠ 0 ∧ v ⬝ᵥ u = 0 := by
      have h1 : ¬ Function.Injective (Matrix.mulVecLin (Matrix.of fun _ : Fin 1 => v)) := fun h => by
        have := LinearMap.finrank_le_finrank_of_injective h
        simp at this; omega
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at h1
      push Not at h1
      obtain ⟨u, h2, h3⟩ := h1
      exact ⟨u, h3, congrFun (LinearMap.mem_ker.mp h2) 0⟩
    refine ⟨u, hu0, hu, ?_⟩
    have h2 : Printed.dT T (a • v) = l⁻¹ • Printed.dT T v := by
      ext i j
      change eval (a • v) (pderiv j (T i)) = l⁻¹ * eval v (pderiv j (T i))
      rw [hs (hT i).pderiv, ha]
    rw [h2, smul_mulVec, hd u hu, smul_smul, inv_mul_cancel₀ hl0, one_smul]

/-! ## The smallest order -/
theorem prod_ge {n : ℕ} (hn : 3 ≤ n) {d : Fin n → ℕ} {h : ℕ} (last : Fin n) (h2 : ∀ i, 2 ≤ d i) (hl : d last = h)
    (hlt : ∀ j, j ≠ last → d j < h) (hs : 2 * ∑ j, d j = n * (h + 2)) : 24 ≤ ∏ i, d i := by
  rcases Nat.lt_or_ge n 4 with h4 | h4
  · obtain rfl : n = 3 := by omega
    have key : ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → a < h → b < h → 2 * (a + b + h) = 3 * (h + 2) → 24 ≤ a * b * h := by
      intro a b ha hb hah hbh hsum
      have h5 : 5 ≤ a + b := by omega
      have h6 : 4 ≤ h := by omega
      have h7 : 6 ≤ a * b := by
        obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le ha
        obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hb
        nlinarith [Nat.zero_le (a * b)]
      calc 24 = 6 * 4 := rfl
        _ ≤ a * b * h := Nat.mul_le_mul h7 h6
    rw [Fin.sum_univ_three] at hs
    rw [Fin.prod_univ_three]
    fin_cases last <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hl hlt
    · have := key (d 1) (d 2) (h2 1) (h2 2) (hlt 1 (by decide)) (hlt 2 (by decide)) (by omega)
      rw [hl]; calc _ ≤ _ := this
        _ = _ := by ring
    · have := key (d 0) (d 2) (h2 0) (h2 2) (hlt 0 (by decide)) (hlt 2 (by decide)) (by omega)
      rw [hl]; calc _ ≤ _ := this
        _ = _ := by ring
    · have := key (d 0) (d 1) (h2 0) (h2 1) (hlt 0 (by decide)) (hlt 1 (by decide)) (by omega)
      rw [hl]; exact this
  · have h3 : 3 ≤ h := by
      obtain ⟨j, hj⟩ : ∃ j : Fin n, j ≠ last := by
        haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
        exact exists_ne last
      have := hlt j hj; have := h2 j; omega
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ last), hl]
    have h8 : 2 ^ (Finset.univ.erase last).card ≤ ∏ i ∈ Finset.univ.erase last, d i := Finset.pow_card_le_prod _ _ _ fun i _ => h2 i
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h8
    have h9 : 2 ^ 3 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 24 = 3 * 2 ^ 3 := by norm_num
      _ ≤ _ := Nat.mul_le_mul h3 (h9.trans h8)

theorem order_ge {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}
    (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (hn : 3 ≤ n) : 24 ≤ Nat.card W := by
  classical
  have hG := HXP6R95Aux.crg hW hc
  have hD := HXP6R95Aux.dual hW hc
  obtain ⟨p, d, hp⟩ := NCL.chevalleyThm n W hW
  obtain ⟨⟨last, l1, l2⟩, hs, -⟩ := NCL.coxeterThm n W c p d hW hc hp
  have hd := HXP6R95Aux.deg_of hp
  haveI := hG.finite
  haveI := Fintype.ofFinite (cx W)
  obtain ⟨f, hf⟩ := hd
  obtain ⟨f', d', θ, ds, hf', hθ⟩ := exists_basic hG.toIsFinIrr hG.gen
  obtain ⟨v, hv⟩ := exists_reg hG.finite
  have h2 := degree_ge_two hG.toIsFinIrr hf (fields_change hf hf' hθ) hv
  have h1 := (StrongParking.Remark93.remark_9_3 hG hD (d := d) ⟨f, hf⟩).2.2.1
  have h3 : Nat.card W = Nat.card (cx W) := Nat.card_congr (Equiv.ofBijective (e W) ⟨e_inj, e_surj⟩)
  rw [h3, Nat.card_eq_fintype_card, h1]
  exact prod_ge hn last h2 l1 l2 hs

theorem smallest_failure :
    (∀ (n : ℕ) (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (c : W), NCCount.IsFinIrrRefl W → NCCount.IsCoxeterElt W c →
      (¬ ∀ T, PaperP.IsSys W ((0 + 1) * orderOf c + 1) T → IsoR c 0 T) → 3 ≤ n ∧ 24 ≤ Nat.card W) ∧
    NCCount.IsFinIrrRefl PARKSTRONG.W4 ∧ Nonempty (Equiv.Perm (Fin 4) ≃* PARKSTRONG.W4) ∧ Nat.card PARKSTRONG.W4 = 24 ∧ (∃ c, NCCount.IsCoxeterElt PARKSTRONG.W4 c) ∧
      ∀ c, NCCount.IsCoxeterElt PARKSTRONG.W4 c → ¬ ∀ T, PaperP.IsSys PARKSTRONG.W4 ((0 + 1) * orderOf c + 1) T → IsoR c 0 T := by
  refine ⟨fun n W c hW hc h => ?_, PARKSTRONG.finIrr, ⟨PARKSTRONG.e4⟩, ?_, ⟨_, PARKSTRONG.isCox⟩, fun c hc h => ?_⟩
  · have h1 := (StrongParking.strong_range hW hc 0).2
    rw [h1] at h
    have h0 := HXP6R95Aux.n_pos hW
    have h3 : 3 ≤ n := by by_contra h4; exact h (by omega)
    exact ⟨h3, order_ge hW hc h3⟩
  · rw [← Nat.card_congr PARKSTRONG.e4.toEquiv, Nat.card_perm, Nat.card_fin]; rfl
  · have := (StrongParking.strong_range PARKSTRONG.finIrr hc 0).2.mp h
    omega

end StrongParking.TextIntro
