/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Statements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Proposition 12.5

This file proves Proposition 12.5 by the proof that the paper prints. The statement is the one of `Statements.lean`. The file does not use the other proof of
Proposition 12.5 in the library; it uses library theorems for other statements.

=== NOTATION
V = ℂ^n. W ⊂ GL_n(ℂ) is a finite irreducible reflection group with the degrees d_1 <= .. <= d_n and the codegrees d*_i. (D) says that
d_i + d*_i = h for all i, h = d_n. f_1, .., f_n are basic invariants, π = (f_1, .., f_n) is the orbit map, J its Jacobian matrix, and
ξ_i are the basic equivariant fields. s is a point of ℂ^n and e_n the last unit vector. U(s) and E(x) are the matrices of Lemma 4.6 with
J(x) E(x) = U(π(x)). The roots of s are the zeros t of det(U(s) + t), with the multiplicity m_t. λ*s = (λ^{d_i} s_i)_i. ℓ is the
reflection length. A system of degree D is an equivariant map T : V -> V whose coordinates are homogeneous of degree D and which has
only the zero 0; V^T is the set of its fixed points, and T is reduced if all fixed points are simple. Park_c(k) is the set of the pairs
(u W_{Fix(v_0)}; v_0, .., v_k) with v_0 .. v_k = c and Σ ℓ(v_i) = ℓ(c), and g is its rotation. All numbers of statements and formulas
are the numbers of the paper "The Strong Parking Conjecture for reflection groups".

=== HAND PROOF
A[ψ](s) = -ψ(-U(s)) e_n and A_j = A[t^j]. σ(x) is the sum Λ_1(π(x)) of the roots of π(x). G_X = U X - U e_n and
T_X = h E (X ∘ π) are the maps of Theorem 9.2.

The field. Put p_b(t) = k b t^{k-1} - m(k-1) t^k and X(s) = p_{Λ_1(s)}(-U(s)) e_n. Λ_1 has the weight h (Lemma 5.1) and the
entry U_ij has the weight h + d_i - d_j (Lemma 4.6), and d_n = h. So X is in 𝒳_k. By the definition of Θ_j, T = T_X, and
(U X)(s) = A[t p_{Λ_1(s)}](s).

T is a system. Let (U X)(s) = 0. By Proposition 5.6(1) every root of s is a zero of t p_{Λ_1(s)}(t). So all roots that are not
0 are equal to b = k Λ_1(s)/(m(k - 1)). Let r be their number with multiplicity and suppose r > 0. Then Λ_1(s) = r b, so
k r = m(k - 1). As k and k - 1 have no common factor, k divides m, against the hypothesis. So all roots are 0 and s = 0 by
Lemma 5.1. By Theorem 9.2(2) T is a system.

A special point. Choose a with m a^k = 1. There is a point s with m roots equal to a and n - m roots equal to 0: apply weighted
Bézout (Lemma 5.5) to the polynomials Λ_i minus the prescribed elementary symmetric values. The leading parts Λ_i have the
weights i h and only the common zero 0 by Lemma 5.1, so the number of solutions with multiplicity is positive.

The rank at s. Λ_1(s) = m a, p_{ma}(a) = k m a^k - m(k - 1) a^k = 1, and p'_{ma}(a) = k(k - 1) m a^{k-1} - k(k - 1) m a^{k-1} = 0.
So p_{ma}(t) - 1 = (t - a) q(t) with q(a) = 0. For all points
    G_X = q(-U) A[t(t - a)] + k(Λ_1 - m a) A_k.
At s both A[t(t - a)] (Proposition 5.6(1): all roots of s are 0 or a) and Λ_1 - m a are 0. So G_X(s) = 0, and by the product
rule the derivative of G_X at s has the image in the sum of the image of q(-U(s)) and a line. Choose y with π(y) = s + a e_n.
As t - a divides q, Lemmas 4.6 and 4.8(1) give
    rk q(-U(s)) <= rk(U(s) + a) = rk(J(y) E(y)) <= dim V^{W_y} = n - m.
So the rank of dG_X(s) is at most n - m + 1 < n, since m >= 2. So the zero s of G_X is not simple, and T is not reduced by
Theorem 9.2(2).

The sentence after the proposition. For k >= 3 and n >= 2 take m = 2, and for k = 2 and n >= 3 take m = 3. Then k does not
divide m. So there is a system of degree kh + 1 that is not reduced.

=== THE LEAN PROOF
`power_field`, `make_field`, `roots_zero` and `ux_zero` show that T is a system; `prescribe` and `special_point` give s;
`double_root`, `rank_sum`, `product_rank`, `shifted_rank`, `split_pol`, `singular` give the rank; `printed_system_short`
joins them. `setting_of_dual` and `fuss_notRed_short` are the sentence after the proposition.

=== FIDELITY
The printed statement:
Let $k \ge 2$ and $2 \le m \le n$, and let $k$ not divide $m$. Then

$$\tag{12.1}
T \coloneqq k\,\sigma\,\Theta_{k-1} - m(k-1)\,\Theta_k$$

is a system of degree $kh+1$, and it is not reduced.

The Lean statements in words (these are the words of the list in `Statements.lean`, and names of lemmas in them refer to that list):
* printed_system_short : Let the standing data of the paper be given (the group W, basic invariants f, basic fields theta, degrees d and ds, the last index, the number h) and let M0, M1 be the matrices of the pencil. Let k >= 2, 2 <= m <= n, and let k not divide m. Then there is a polynomial map T such that for every point x the value T(x) equals k times the sum of the roots of the basic invariants of x, times Theta_(k-1)(x), minus m (k-1) times Theta_k(x); T is a system of degree k h + 1; and T is not reduced.
  It has the type of the theorem printed_system of the file `Statements.lean`; the last lines of this file check this.
* fuss_notRed_short : Let W be a finite irreducible non-trivial subgroup of GL_n(C) with basic invariants and basic fields such that d_i + d*_i = h for all i, k >= 2, n >= 2, and k >= 3 or n >= 3. Then there is a system of degree kh + 1 that is not reduced. (Generation by reflections is not a hypothesis.)
  It has the type of the theorem fuss_notRed of the file `Statements.lean`; the last lines of this file check this.

Differences between the Lean statements and the printed statement:
- `printed_system` is the proposition, for the printed map `T` with its signs. `Rm .. (Pm f x)` is the multiset of the roots of `π(x)`, so its sum is `σ(x)`. `Theta .. j` is `Θ_j` for each `j ≥ 0`. The theorem says that `T` is given by polynomials.
- `Setting` holds the standing data of Section 4 with the condition (D): basic invariants, basic fields, the degrees in increasing order. `IsPencil` says that `M0` and `M1` are the matrices of (4.2). `IsSys` is "system" and `IsRed` is "reduced".
- `fuss_notRed` is the sentence after the proposition: a system that is not reduced exists for `k ≥ 3`, `n ≥ 2` and for `k = 2`, `n ≥ 3`.
No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ShortProofs.S12_4

open MvPolynomial Matrix Module
open ComplexParking ComplexParking.Printed
open scoped ComplexOrder

noncomputable section
set_option maxHeartbeats 1200000

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
  {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ}
  {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ}
  {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
  {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}

private theorem leading {D e : Fin n → ℕ} (hd : ∀ i, 0 < d i)
    {A B G : Fin n → MvPolynomial (Fin n) ℂ}
    (ha : ∀ i, (A i).IsWeightedHomogeneous d (D i))
    (hb : ∀ i, (B i).IsWeightedHomogeneous d (e i))
    (hlt : ∀ i, e i < D i) (hg : ∀ i, G i = A i - B i)
    (hz : ∀ z, Pm A z = 0 → z = 0) :
    Fd (Ideal.span (Set.range G)) ∧ ∃ z, Pm G z = 0 := by
  classical
  have hp : ∀ i, 0 < D i := fun i => lt_of_le_of_lt (Nat.zero_le _) (hlt i)
  have hw : ∀ i, ∀ m ∈ (G i).support, Finsupp.weight d m ≤ D i := by
    intro i m hm
    rw [hg] at hm
    rcases Finset.mem_union.mp (support_sub _ _ _ hm) with h1 | h1
    · exact (ha i (MvPolynomial.mem_support_iff.mp h1)).le
    · rw [hb i (MvPolynomial.mem_support_iff.mp h1)]
      exact (hlt i).le
  have hc : ∀ i, weightedHomogeneousComponent d (D i) (G i) = A i := by
    intro i
    have := hlt i
    rw [hg, map_sub, weightedHomogeneousComponent_of_mem (ha i),
      weightedHomogeneousComponent_of_mem (hb i), ite_eq_left rfl, ite_eq_right (by omega), sub_zero]
  have h0 : ∀ z : Fin n → ℂ, (∀ i, eval z (weightedHomogeneousComponent d (D i) (G i)) = 0) → z = 0 := by
    intro z H
    apply hz
    funext i
    have hi := H i
    rw [hc] at hi
    exact hi
  refine ⟨(wbezout_dim hd hp G (fun i m hm => by rw [← WBez.wt_eq]; exact hw i m hm) h0).1, ?_⟩
  have H := (lemma_wbezout hd hp G hw h0).2
  by_contra hn
  have he : {z : Fin n → ℂ | ∀ i, eval z (G i) = 0} = ∅ := by
    ext z
    exact iff_of_false (fun h1 => hn ⟨z, funext h1⟩) (Set.notMem_empty z)
  have hne : (∏ i, (D i : ℚ)) / (∏ i, (d i : ℚ)) ≠ 0 :=
    div_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (hp i).ne')
      (Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (hd i).ne')
  apply hne
  rw [← H, he]
  simp

private theorem simple_rank {G : Fin n → MvPolynomial (Fin n) ℂ} {s : Fin n → ℂ}
    (hfin : Fd (Ideal.span (Set.range G))) (hs : Pm G s = 0) (hm : mlt G s = 1) :
    (dT G s).rank = n := by
  have := fd_pideal hfin
  rw [← mlt_eq] at hm
  have hu := (PARKDEGEN.mult_eq_one_iff ((mem_VT G s).mpr (congrFun hs))).mp hm
  have hdet := (PARKDEGEN.det_iff (fun i => G i + X i) s).mp hu
  simp only [add_sub_cancel_right] at hdet
  have hunit : IsUnit (dT G s) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  rw [Matrix.rank_of_isUnit _ hunit, Fintype.card_fin]

private theorem prescribe (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1)
    (t : Fin n → ℂ) : ∃ s, IsRts last M0 M1 s t := by
  obtain ⟨Λ, hΛ, -⟩ := ll_exists S hM
  have H := lemma_finite S hM hΛ
  let G := fun i => Λ i - C (esv t i)
  have hp : ∀ i : Fin n, 0 < (i.val + 1) * h := fun i => Nat.mul_pos (Nat.succ_pos _) S.h_pos
  obtain ⟨s, hs⟩ := (leading (G := G) (A := Λ) (B := fun i => C (esv t i))
    (D := fun i => (i.val + 1) * h) (e := fun _ => 0)
    (inv_facts S).2.2.2 H.2.1 (fun i => isWeightedHomogeneous_C d _) hp
    (fun _ => rfl) (fun z => (H.2.2.1 z).mp)).2
  have he : Pm Λ s = esv t := by
    funext i
    have hi : eval s (Λ i - C (esv t i)) = 0 := congrFun hs i
    rw [map_sub, eval_C, sub_eq_zero] at hi
    exact hi
  obtain ⟨u, hu⟩ := hasT_ex S hM s
  have heu := (HasT.esv_eq hΛ hu.isRts).trans he
  have hprod : (∏ i, (Polynomial.X - Polynomial.C (u i))) =
      ∏ i, (Polynomial.X - Polynomial.C (t i)) := by
    apply Polynomial.ext
    intro j
    obtain ⟨q, hq⟩ := cf_ex (n := n) Polynomial.X j
    simpa only [Polynomial.eval_X] using ((hq u).symm.trans ((congrArg
      (fun z => eval z q) heu).trans (hq t)))
  refine ⟨s, ?_⟩
  rw [IsRts, Rm, rm_char, hu.charp, hprod]
  have hr := Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map t : Multiset ℂ)
  rw [Multiset.map_map] at hr
  exact hr.symm

private theorem sum_weight (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) :
    ∃ b : MvPolynomial (Fin n) ℂ, b.IsWeightedHomogeneous d h ∧
      ∀ s, eval s b = (Rm last M0 M1 s).sum := by
  obtain ⟨Λ, hΛ, -⟩ := ll_exists S hM
  refine ⟨aeval Λ (PS n Polynomial.X), wh_of_scale ?_, ?_⟩
  · intro l hl s
    obtain ⟨t, ht⟩ := hasT_ex S hM s
    rw [eval_ps_ll hΛ (ht.scale S hM hl), eval_ps_ll hΛ ht, Finset.mul_sum]
    simp only [Polynomial.eval_X]
  · intro s
    obtain ⟨t, ht⟩ := hasT_ex S hM s
    rw [eval_ps_ll hΛ ht, ← show (Finset.univ.val.map t : Multiset ℂ) = Rm last M0 M1 s from ht.isRts]
    change (∑ j, Polynomial.eval (t j) Polynomial.X) = ∑ j, t j
    simp only [Polynomial.eval_X]

private def pol (k m : ℕ) (b : ℂ) : Polynomial ℂ :=
  ((k : ℂ) * b) • Polynomial.X ^ (k - 1) -
    ((m : ℂ) * ((k : ℂ) - 1)) • Polynomial.X ^ k

private theorem power_field (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1)
    {j : ℕ} (hj : 1 ≤ j) :
    ∃ Y ∈ XX d h j, (∀ s, Pm Y s = (-(Um last M0 M1 s)) ^ j *ᵥ en last) ∧
      ∀ x, TX f θ h M1 Y x = Theta f θ last h M0 M1 j x := by
  obtain ⟨Y, hY, -⟩ := Xk_ex S hM j
  obtain ⟨G, hG, -⟩ := GX_poly S hM Y
  have H := theorem_orbit_three S hM hj hY hG
  refine ⟨Y, H.1, fun s => ?_, H.2.1⟩
  have e : (-(Um last M0 M1 s)) ^ j = (-1 : ℂ) ^ j • Um last M0 M1 s ^ j := by
    conv_lhs => rw [← neg_one_smul ℂ, smul_pow]
  rw [hY, e, smul_mulVec]

private theorem make_field (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1)
    {k : ℕ} (hk : 2 ≤ k) (m : ℕ) {b : MvPolynomial (Fin n) ℂ}
    (hb : b.IsWeightedHomogeneous d h) :
    ∃ Y ∈ XX d h k,
      (∀ s, Pm Y s = Polynomial.aeval (-(Um last M0 M1 s)) (pol k m (eval s b)) *ᵥ en last) ∧
      ∀ x, TX f θ h M1 Y x =
        ((k : ℂ) * eval (Pm f x) b) • Theta f θ last h M0 M1 (k - 1) x -
        ((m : ℂ) * ((k : ℂ) - 1)) • Theta f θ last h M0 M1 k x := by
  obtain ⟨P, hP, hp, htp⟩ := power_field S hM (j := k - 1) (by omega)
  obtain ⟨Q, hQ, hq, htq⟩ := power_field S hM (j := k) (by omega)
  let c := (m : ℂ) * ((k : ℂ) - 1)
  let Y := fun i => C (k : ℂ) * b * P i - C c * Q i
  have hy : ∀ s, Pm Y s = ((k : ℂ) * eval s b) • Pm P s - c • Pm Q s := by
    intro s
    funext i
    simp only [Pm, Y, map_sub, map_mul, eval_C, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨Y, ?_, fun s => ?_, fun x => ?_⟩
  · intro i
    have h1 := ((isWeightedHomogeneous_C d (k : ℂ)).mul hb).mul (hP i)
    have h2 := (isWeightedHomogeneous_C d c).mul (hQ i)
    rw [zero_add] at h2
    have he : 0 + h + ((k - 1 - 1) * h + d i) = (k - 1) * h + d i := by
      rw [show k - 1 - 1 = k - 2 by omega]
      have ht : (k - 2) * h + h = (k - 1) * h := by
        rw [← Nat.succ_mul, show (k - 2).succ = k - 1 by omega]
      omega
    rw [he] at h1
    exact (weightedHomogeneousSubmodule ℂ d ((k - 1) * h + d i)).sub_mem h1 h2
  · rw [hy, hp, hq, pol, map_sub, map_smul, map_smul, map_pow, map_pow, Polynomial.aeval_X,
      sub_mulVec, smul_mulVec, smul_mulVec]
  · rw [← htp, ← htq]
    simp only [TX, hy, mulVec_sub, mulVec_smul, smul_sub]
    rw [smul_comm (h : ℂ) ((k : ℂ) * eval (Pm f x) b), smul_comm (h : ℂ) c]

private theorem roots_zero {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) (hkm : ¬ k ∣ m)
    (t : Fin n → ℂ) (hz : ∀ i, (Polynomial.X * pol k m (∑ j, t j)).eval (t i) = 0) :
    ∀ i, t i = 0 := by
  classical
  let c := (m : ℂ) * ((k : ℂ) - 1)
  have hc : c ≠ 0 := by
    have hc' : ((m : ℂ) * ((k - 1 : ℕ) : ℂ)) ≠ 0 := by
      exact_mod_cast (Nat.mul_pos (by omega : 0 < m) (by omega : 0 < k - 1)).ne'
    rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hc'
  have he : ∀ i, t i ≠ 0 → (k : ℂ) * (∑ j, t j) = c * t i := by
    intro i hi
    have H := hz i
    rw [Polynomial.eval_mul, Polynomial.eval_X] at H
    have h1 := (mul_eq_zero.mp H).resolve_left hi
    simp only [pol, Polynomial.eval_sub, Polynomial.eval_smul, Polynomial.eval_pow,
      Polynomial.eval_X, smul_eq_mul, sub_eq_zero] at h1
    apply mul_right_cancel₀ (pow_ne_zero (k - 1) hi)
    rw [h1, mul_assoc c, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
  intro i
  by_contra hi
  let I := Finset.univ.filter fun j => t j ≠ 0
  have ht : ∀ j, t j = if t j ≠ 0 then t i else 0 := by
    intro j
    by_cases hj : t j ≠ 0
    · rw [ite_eq_left hj]
      exact mul_left_cancel₀ hc ((he j hj).symm.trans (he i hi))
    · rw [ite_eq_right hj]
      exact not_not.mp hj
  have hs : ∑ j, t j = (I.card : ℂ) * t i := by
    rw [Finset.sum_congr rfl (fun j _ => ht j), ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have heq := he i hi
  rw [hs, ← mul_assoc] at heq
  have hcast : (k : ℂ) * I.card = (m : ℂ) * ((k - 1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    exact mul_right_cancel₀ hi heq
  have hnat : k * I.card = m * (k - 1) := by exact_mod_cast hcast
  have cop : Nat.Coprime k (k - 1) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp
  exact hkm (cop.dvd_of_dvd_mul_right ⟨I.card, hnat.symm⟩)

private theorem ux_zero (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1)
    {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) (hkm : ¬ k ∣ m)
    (s : Fin n → ℂ) :
    Apsi last M0 M1 (Polynomial.X * pol k m (Rm last M0 M1 s).sum) s = 0 ↔ s = 0 := by
  obtain ⟨t, ht⟩ := hasT_ex S hM s
  have hr : (Finset.univ.val.map t : Multiset ℂ) = Rm last M0 M1 s := ht.isRts
  have hmem : ∀ a, IsRt W f last s a ↔ ∃ j, t j = a := fun a => by
    rw [isRt_iff_mem S hM, ← hr]
    simp
  have H := proposition_zeros_one S hM
  have hz : s = 0 ↔ ∀ a, IsRt W f last s a → a = 0 := by
    rw [← H.2 1 le_rfl s, ← Apsi_X, H.1]
    simp only [pow_one, Polynomial.eval_X]
  rw [H.1, hz]
  constructor
  · intro h1 a ha
    obtain ⟨j, rfl⟩ := (hmem a).mp ha
    rw [← hr] at h1
    exact roots_zero hk hm hkm t (fun i => h1 _ ((hmem _).mpr ⟨i, rfl⟩)) j
  · intro h1 a ha
    rw [Polynomial.eval_mul, Polynomial.eval_X, h1 a ha, zero_mul]

private theorem double_root {k m : ℕ} (hk : 2 ≤ k) {a : ℂ} (ha : (m : ℂ) * a ^ k = 1) :
    ∃ q : Polynomial ℂ, pol k m (m * a) - 1 = (Polynomial.X - Polynomial.C a) * q ∧
      Polynomial.X - Polynomial.C a ∣ q := by
  have hval : (pol k m (m * a) - 1).eval a = 0 := by
    simp only [pol, Polynomial.eval_sub, Polynomial.eval_smul, Polynomial.eval_pow,
      Polynomial.eval_X, smul_eq_mul, Polynomial.eval_one]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    rw [pow_succ] at ha
    linear_combination ha
  have hd : (Polynomial.derivative (pol k m (m * a) - 1)).eval a = 0 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    simp only [pol, map_sub, map_smul, Polynomial.derivative_one, sub_zero,
      Polynomial.derivative_X_pow, Polynomial.eval_sub, Polynomial.eval_smul,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul]
    rw [show j + 2 - 1 = j + 1 by omega, Nat.add_sub_cancel, pow_succ]
    push_cast
    ring
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr
    (show Polynomial.IsRoot (pol k m (m * a) - 1) a from hval)
  refine ⟨q, hq, Polynomial.dvd_iff_isRoot.mpr ?_⟩
  rw [hq, Polynomial.derivative_mul] at hd
  change q.eval a = 0
  simpa only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
    sub_zero, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul,
    one_mul, add_zero, mul_zero, mul_one, zero_add] using hd

private theorem rank_sum (A B : Matrix (Fin n) (Fin n) ℂ) :
    (A + B).rank ≤ A.rank + B.rank := by
  have hp : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [mulVecLin_apply, add_mulVec]
    exact Submodule.mem_sup.mpr ⟨_, ⟨x, rfl⟩, _, ⟨x, rfl⟩, rfl⟩
  exact (Submodule.finrank_mono hp).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

private theorem product_rank {G P R V : Fin n → MvPolynomial (Fin n) ℂ}
    {Q : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
    {u : MvPolynomial (Fin n) ℂ} {s : Fin n → ℂ}
    (hr : ∀ z, Pm R z = evm Q z *ᵥ Pm P z)
    (hg : ∀ z, Pm G z = Pm R z + eval z u • Pm V z)
    (hp : Pm P s = 0) (hu : eval s u = 0) :
    Pm G s = 0 ∧ (dT G s).rank ≤ (evm Q s).rank + 1 := by
  refine ⟨by rw [hg, hr, hp, hu, mulVec_zero, zero_smul, add_zero], ?_⟩
  have hgi : ∀ i, G i = R i + u * V i := by
    intro i
    apply MvPolynomial.funext
    intro z
    rw [map_add, map_mul]
    exact congrFun (hg z) i
  let w := fun j => eval s (pderiv j u)
  have he : dT G s = dT R s + vecMulVec (Pm V s) w := by
    ext i j
    simp only [dT, of_apply, hgi, map_add, Derivation.leibniz, smul_eq_mul,
      map_mul, hu, zero_mul, zero_add, Matrix.add_apply, vecMulVec_apply, Pm, w]
  rw [he, dT_mul hr hp]
  exact (rank_sum _ _).trans (Nat.add_le_add (Matrix.rank_mul_le_left _ _) (rank_vecMulVec_le _ _))

private theorem shifted_rank (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1)
    (s : Fin n → ℂ) (a : ℂ) {q : Polynomial ℂ} (hq : Polynomial.X - Polynomial.C a ∣ q)
    {m : ℕ} (hm : 0 < m) (hmul : (Rm last M0 M1 s).count a = m) :
    (Polynomial.aeval (-(Um last M0 M1 s)) q).rank ≤ n - m := by
  obtain ⟨y, hy⟩ := (inv_facts S).2.1 (s + a • en last)
  have H := lemma_linear S hM
  have hd := lemma_monodromy_one S hM s a y hy
  rw [hmul] at hd
  have hdim : (Em f θ M1 y).rank ≤ n - m := by
    have hcols : Submodule.span ℂ (Set.range (Em f θ M1 y)ᵀ) =
        LinearMap.range (Em f θ M1 y).mulVecLin := (Matrix.range_mulVecLin _).symm
    have hrange : LinearMap.range (Em f θ M1 y).mulVecLin = VW W y :=
      hcols.symm.trans (H.2.2.2.2.2.2.2.2.2.1 y)
    rw [Matrix.rank, hrange]
    omega
  obtain ⟨r, rfl⟩ := hq
  have he : Polynomial.aeval (-(Um last M0 M1 s)) (Polynomial.X - Polynomial.C a) =
      -(Jac f y * Em f θ M1 y) := by
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
      H.2.2.2.1 y, hy, H.2.2.2.2.1, neg_add, sub_eq_add_neg]
  rw [map_mul, he, neg_mul, ← mul_neg]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hdim)

private theorem special_point (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1)
    {m : ℕ} (hmn : m ≤ n) {a : ℂ} (ha : a ≠ 0) :
    ∃ s, (Rm last M0 M1 s).sum = (m : ℂ) * a ∧ (Rm last M0 M1 s).count a = m ∧
      Apsi last M0 M1 (Polynomial.X * (Polynomial.X - Polynomial.C a)) s = 0 := by
  classical
  obtain ⟨I, -, hi⟩ := Finset.exists_subset_card_eq
    (show m ≤ (Finset.univ : Finset (Fin n)).card by simpa using hmn)
  let t := fun i => if i ∈ I then a else (0 : ℂ)
  obtain ⟨s, hs⟩ := prescribe S hM t
  change (Finset.univ.val.map t : Multiset ℂ) = Rm last M0 M1 s at hs
  have hf : (Finset.univ.filter fun i => i ∈ I) = I := by ext i; simp
  refine ⟨s, ?_, ?_, ?_⟩
  · rw [← hs]
    change ∑ i : Fin n, (if i ∈ I then a else (0 : ℂ)) = _
    rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, hi]
  · have hcount : (Rm last M0 M1 s).count a = (Finset.univ.filter fun i => t i = a).card := by
      rw [← hs, Multiset.count_map, Finset.card_def, Finset.filter_val]
      congr 1
      exact Multiset.filter_congr fun i _ => eq_comm
    have hf' : (Finset.univ.filter fun i => t i = a) = I := by
      ext i
      by_cases h : i ∈ I <;> simp [t, h, Ne.symm ha]
    rw [hcount, hf', hi]
  · rw [(proposition_zeros_one S hM).1]
    intro z hz
    rw [isRt_iff_mem S hM, ← hs] at hz
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hz
    by_cases h : i ∈ I <;> simp [t, h]

private theorem split_pol {k m : ℕ} (hk : 2 ≤ k) {a : ℂ} {q : Polynomial ℂ}
    (hq : pol k m (m * a) - 1 = (Polynomial.X - Polynomial.C a) * q) (b : ℂ) :
    Polynomial.X * pol k m b - Polynomial.X =
      q * (Polynomial.X * (Polynomial.X - Polynomial.C a)) +
        ((k : ℂ) * (b - m * a)) • Polynomial.X ^ k := by
  have hshift : pol k m b = pol k m (m * a) +
      ((k : ℂ) * (b - m * a)) • Polynomial.X ^ (k - 1) := by
    simp only [pol, Polynomial.smul_eq_C_mul, map_mul, map_sub]
    ring
  have hp : (Polynomial.X : Polynomial ℂ) ^ k = Polynomial.X * Polynomial.X ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
  rw [hshift, hp, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]
  linear_combination Polynomial.X * hq

private theorem singular (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1)
    {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) (hmn : m ≤ n)
    {b : MvPolynomial (Fin n) ℂ} (hb : ∀ z, eval z b = (Rm last M0 M1 z).sum)
    {G : Fin n → MvPolynomial (Fin n) ℂ}
    (hg : ∀ z, Pm G z = Apsi last M0 M1 (Polynomial.X * pol k m (eval z b) - Polynomial.X) z) :
    ∃ s, Pm G s = 0 ∧ (dT G s).rank < n := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (m : ℂ)⁻¹ (by omega : 0 < k)
  have ha0 : a ≠ 0 := by
    intro e
    rw [e, zero_pow (by omega : k ≠ 0)] at ha
    exact inv_ne_zero hm0 ha.symm
  obtain ⟨q, hq, hd⟩ := double_root hk (m := m) (a := a) (by rw [ha, mul_inv_cancel₀ hm0])
  obtain ⟨s, hs, hcount, hz⟩ := special_point S hM hmn ha0
  let ψ : Polynomial ℂ := Polynomial.X * (Polynomial.X - Polynomial.C a)
  let u := C (k : ℂ) * (b - C ((m : ℂ) * a))
  obtain ⟨P, hP, -⟩ := apsi_ex S hM ψ
  obtain ⟨R, hR, -⟩ := apsi_ex S hM (q * ψ)
  obtain ⟨V, hV, -⟩ := apsi_ex S hM (Polynomial.X ^ k)
  obtain ⟨Q, hQ⟩ := apsi_poly S hM
  have hr : ∀ z, Pm R z = evm (Q q) z *ᵥ Pm P z := by
    intro z
    rw [hR z, hP z, hQ, Apsi, Apsi, map_mul, ← mulVec_mulVec, mulVec_neg]
  have hu : ∀ z, eval z u = (k : ℂ) * (eval z b - m * a) := by
    intro z
    simp only [u, map_mul, map_sub, eval_C]
  have he : ∀ z, Pm G z = Pm R z + eval z u • Pm V z := by
    intro z
    rw [hg, split_pol hk hq, Apsi_add, hR z, hu, hV z]
    change Apsi last M0 M1 (q * ψ) z + _ = _
    congr 1
    rw [Apsi, Apsi, map_smul, smul_mulVec, smul_neg]
  have h1 := product_rank hr he (s := s) ((hP s).trans hz) (by rw [hu, hb, hs, sub_self, mul_zero])
  have h2 := shifted_rank S hM s a hd (by omega : 0 < m) hcount
  rw [← hQ q s] at h2
  exact ⟨s, h1.1, lt_of_le_of_lt h1.2 (by omega)⟩

private theorem quotient_finite (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1)
    {k : ℕ} (hk : 1 ≤ k) {Y G : Fin n → MvPolynomial (Fin n) ℂ}
    (hy : Y ∈ XX d h k) (hg : IsPoly G (GX last M0 M1 Y))
    (hz : ∀ s, Um last M0 M1 s *ᵥ Pm Y s = 0 ↔ s = 0) :
    Fd (Ideal.span (Set.range G)) := by
  obtain ⟨B, hB, -⟩ := apsi_ex S hM (Polynomial.X ^ 1)
  have he : ∀ s, Pm B s = Am last M0 M1 1 s := fun s => (hB s).trans (Apsi_X 1 s)
  let A := fun i => G i + B i
  have ha : ∀ s, Pm A s = Um last M0 M1 s *ᵥ Pm Y s := by
    intro s
    have e : Pm A s = Pm G s + Pm B s := funext fun i => map_add (eval s) (G i) (B i)
    rw [e, hg s, GX, he, Am, pow_one, show (-1 : ℂ) ^ (1 + 1) = 1 by norm_num,
      one_smul, sub_add_cancel]
  have hw : ∀ i, (A i).IsWeightedHomogeneous d (k * h + d i) := by
    intro i
    refine wh_of_scale fun l hl s => ?_
    change Pm A _ i = _ * Pm A s i
    rw [ha, ha, (lemma_linear S hM).2.2.2.2.2.2.2.1 l hl, XX_scale S hM hy,
      mulVec_smul, smul_mulVec, mulVec_mulVec, mul_assoc, Matrix.nonsing_inv_mul _ (Sl_det S hM hl),
      mul_one, ← mulVec_mulVec, smul_smul, Pi.smul_apply, Sl, mulVec_diagonal, smul_eq_mul,
      ← mul_assoc, ← pow_add, ← pow_add]
    congr 2
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  have hb : ∀ i, (B i).IsWeightedHomogeneous d (d i) := by
    intro i
    refine wh_of_scale fun l hl s => ?_
    change Pm B _ i = _ * Pm B s i
    rw [he, he]
    apply mul_left_cancel₀ (pow_ne_zero h hl)
    rw [Am_scale S hM 1 hl, one_mul, pow_add, mul_assoc]
  have hp := Nat.mul_pos hk S.h_pos
  exact (leading (G := G) (A := A) (B := B) (D := fun i => k * h + d i) (e := d)
    (inv_facts S).2.2.2 hw hb (fun i => by omega)
    (fun i => (add_sub_cancel_right (G i) (B i)).symm)
    (fun s hs => (hz s).mp ((ha s).symm.trans hs))).1

/-- Proposition 12.5 for the printed map. -/
theorem printed_system_short (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) (hmn : m ≤ n) (hkm : ¬ k ∣ m) :
    ∃ T : Fin n → MvPolynomial (Fin n) ℂ,
      (∀ x, (fun s => eval x (T s)) = ((k : ℂ) * (Rm last M0 M1 (Pm f x)).sum) • Theta f θ last h M0 M1 (k - 1) x
        - ((m : ℂ) * ((k : ℂ) - 1)) • Theta f θ last h M0 M1 k x) ∧
      IsSys W (k * h + 1) T ∧ ¬ IsRed T := by
  obtain ⟨b, hw, hb⟩ := sum_weight S hM
  obtain ⟨Y, hy, he, ht⟩ := make_field S hM hk m hw
  obtain ⟨Φ, hΦ⟩ := TX_poly S hM
  obtain ⟨G, hg, -⟩ := GX_poly S hM Y
  have hk1 : 1 ≤ k := by omega
  have horb := theorem_orbit_two S hM hk1 hy (hΦ Y) hg
  have hux : ∀ s, Um last M0 M1 s *ᵥ Pm Y s =
      Apsi last M0 M1 (Polynomial.X * pol k m (eval s b)) s := by
    intro s
    rw [he, Apsi, map_mul, Polynomial.aeval_X, ← mulVec_mulVec, neg_mulVec, neg_neg]
  have hz : ∀ s, Um last M0 M1 s *ᵥ Pm Y s = 0 ↔ s = 0 := by
    intro s
    rw [hux, hb]
    exact ux_zero S hM hk hm hkm s
  have hsys := horb.1.mpr hz
  refine ⟨Φ Y, fun x => ?_, hsys, fun hr => ?_⟩
  · change Pm (Φ Y) x = _
    rw [hΦ, ht, hb]
  · have hG : ∀ s, Pm G s =
        Apsi last M0 M1 (Polynomial.X * pol k m (eval s b) - Polynomial.X) s := by
      intro s
      rw [hg s, GX, hux, Apsi, Apsi, map_sub, Polynomial.aeval_X, sub_mulVec, neg_mulVec]
      abel
    obtain ⟨s, hs, hlt⟩ := singular S hM hk hm hmn hb hG
    have hsimple := (horb.2 hsys).2.2.1.mp hr s hs
    exact hlt.ne (simple_rank (quotient_finite S hM hk1 hy hg hz) hs hsimple)

private theorem setting_of_dual (hW : IsFinIrr W) (hD : IsDuality W h) (hn : 2 ≤ n) :
    ∃ f d θ ds last, Setting W f d θ ds last h := by
  classical
  have hh := duality_pos hW hD
  have hprim := Complex.isPrimitiveRoot_exp h hh.ne'
  obtain ⟨c, hc⟩ := exists_regular hW hD hprim
  have H := coxC_of_duality hW hD hprim hc
  obtain ⟨t, ht, he⟩ := H.len
  have hcrg : IsCRG W := by
    refine ⟨hW, top_unique ?_⟩
    rw [← CoxC.generate hW hh H ht he]
    apply Subgroup.closure_mono
    rintro _ ⟨i, rfl⟩
    exact ht i
  obtain ⟨f, d, θ, ds, hf, hθ, hd⟩ := hD
  obtain ⟨v, hv⟩ := exists_nz hW
  obtain ⟨j, hj⟩ := exists_codeg_zero hW hθ hv
  let σ : Equiv.Perm (Fin n) := Tuple.sort d
  have hm : Monotone (d ∘ σ) := Tuple.monotone_sort d
  let l : Fin n := ⟨n - 1, by omega⟩
  have hl : ∀ i, i ≤ l := by
    intro i
    change i.val ≤ n - 1
    omega
  have ht' : h = (d ∘ σ) l := by
    have h1 := hm (hl (σ.symm j))
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1 ⊢
    have h2 := hd j
    have h3 := hd (σ l)
    omega
  have hf' := WellGen.basicInv_perm hf σ
  have hθ' := fields_change hf' hf hθ
  refine ⟨f ∘ σ, d ∘ σ, θ ∘ σ, ds ∘ σ, l, hcrg, hf', ?_, hl, hm, ht', fun i => hd (σ i)⟩
  refine ⟨fun i => hθ'.hom (σ i), fun i => hθ'.equiv (σ i), fun F hF => ?_⟩
  obtain ⟨a, ha⟩ := hθ'.gen F hF
  refine ⟨a ∘ σ, fun i => ?_⟩
  rw [ha]
  exact (Equiv.sum_comp σ fun j => aeval (f ∘ σ) (a j) * θ j i).symm

open NONREAL
open PARKDEGEN (EqMaps IsSystem RedSys)

/-- Proposition 12.5 in the existence formulation. -/
theorem fuss_notRed_short (hW : IsFinIrr W) (hD : IsDuality W h) {k : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) (hkn : 3 ≤ k ∨ 3 ≤ n) : NotRed W (k * h + 1) := by
  obtain ⟨f, d, θ, ds, last, S⟩ := setting_of_dual hW hD hn
  obtain ⟨M, hM, -⟩ := pencil_exists S
  obtain ⟨m, hm, hmn, hkm⟩ : ∃ m, 2 ≤ m ∧ m ≤ n ∧ ¬ k ∣ m := by
    by_cases h3 : 3 ≤ k
    · exact ⟨2, le_rfl, hn, fun hd => by have := Nat.le_of_dvd two_pos hd; omega⟩
    · have h2 : k = 2 := by omega
      exact ⟨3, by omega, by omega, by rw [h2]; omega⟩
  obtain ⟨T, -, hs, hr⟩ := printed_system_short S hM hk hm hmn hkm
  have he : T ∈ EqMaps W (k * h + 1) := ⟨hs.2.1, hs.1⟩
  refine ⟨⟨T, he⟩, ⟨he, hs.2.2⟩, fun H => hr ?_⟩
  intro x hx v hv
  exact H.2 x (fun i => congrFun hx i) v hv

end
end ShortProofs.S12_4

/-! The statements are the statements of the paper: each theorem has the same type as the theorem for this statement in `Statements.lean` or `Separate.lean`. -/

example : type_of% @StrongParking.printed_system := @ShortProofs.S12_4.printed_system_short
example : type_of% @StrongParking.fuss_notRed := @ShortProofs.S12_4.fuss_notRed_short
