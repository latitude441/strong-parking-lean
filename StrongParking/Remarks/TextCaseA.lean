/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.TextA2

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Paper: "The Strong Parking Conjecture for reflection groups".

=== PRINTED TEXT
* text after Proposition 13.3 (fixed_iff_critical) :
In (A) a point $x$ is a fixed point of $\sys$ if and only if every critical value $y$ of $\chi$ satisfies $y = 0$ or $(-y)^k = 1$ (Proposition 5.6). By Theorem 3.1 and Proposition 5.7 there are $(kh+1)^{h-1}$ such points in $V$.
* text after Proposition 13.3 (factor_27) :
For $h = 3$ and $k = 1$ the map of Section 13.2 is $27$ times the map in (A), because its invariant is $-(z^3+w^3) = -27p_3 = 27\chi(0)$.

=== HAND PROOF
fixed_iff_critical. chi_{pi(x) + t e_n} = chi_x + t (chi_shift). pi(x) + t e_n is the image of a point y on a mirror if and only if two coordinates of y agree: an element w != 1 that fixes y permutes the coordinates by a permutation != 1, and conversely a transposition fixes y. This holds if and only if chi_x + t has a double zero c (chi_double), that is, chi_x'(c) = 0 and chi_x(c) = -t. So the roots t are the numbers -y, y a critical value of chi. By Proposition 5.6 x is fixed if and only if t = 0 or t^k = 1 for each root t. The system Theta is reduced, so by Theorem 3.1 it has (kh+1)^n fixed points, and n = h - 1.
factor_27. Let a = x_1^2 + x_1 x_2 + x_2^2 = p_2/2 and b = p_3. Then chi = X^3 - a X - b and chi^2 = q chi' + r with q = X^4/3 - (5a/9) X^2 - (2b/3) X + 4a^2/27 and r = (4ab/3) X + b^2 + 4a^3/27. At a zero x_i of chi, x_i^4 = a x_i^2 + b x_i, so q(x_i) = -(2a/9) x_i^2 - (b/3) x_i + 4a^2/27. By (A), Theta(x)_i = -3 q(x_i), and 27 times this is 27 b x_i + 18 a x_i^2 - 12 a^2 = 27 p_3 x_i + 9 p_2 x_i^2 - 3 p_2^2.

=== STATEMENTS
* fixed_iff_critical: V is given by an injective linear map phi of C^n onto the hyperplane of the sum 0 in C^(n+1), and h = n + 1. For every setting with the invariants of (A) and every k >= 1: Theta(x) = x if and only if each critical value y of chi satisfies y = 0 or (-y)^k = 1; h = n + 1; there are (kh+1)^(h-1) fixed points.
* factor_27: for each x in V the vector with the coordinates 27 p_3 x_i + 9 p_2 x_i^2 - 3 p_2^2 (the map of Section 13.2, TA of the module on A_2) is 27 times Theta(x) of (A) for h = 3, k = 1, and -(z^3 + w^3) = 27 chi(0).

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed sentence.
* fixed_iff_critical : SAME.
* factor_27 : SAME, together with A2_formulas.
-/

set_option autoImplicit false
set_option linter.all false

namespace StrongParking.TextClaims

open MvPolynomial Module Matrix
open ComplexParking ComplexParking.Printed ComplexParking.PLP8
open NCL NCL.CRG NCL.CRG.Rp ComplexParking.WellGen

/-- `χ(z) = (z - y_1) ... (z - y_N)` -/
noncomputable def Chi {N : ℕ} (y : Fin N → ℂ) : Polynomial ℂ := ∏ i, (Polynomial.X - Polynomial.C (y i))

/-- **After Proposition 13.3**: for `h = 3` and `k = 1` the map of Section 13.2 is `27` times the map in (A). -/
theorem factor_27 {φ : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)} (hφ : Function.Injective φ) (hφ' : ∀ y, (∃ x, φ x = y) ↔ ∑ i, y i = 0)
    {f θ d ds last h} {σ : Equiv.Perm (Fin 2)} {M0 M1} (S : Setting (Wg φ 1 False) f d θ ds last h) (hσ : (σ last : ℕ) = 0)
    (hf : ∀ x j, eval x (f j) = (Chi (φ x)).coeff (σ j)) (hM : IsPencil f θ last M0 M1) (x : Fin 2 → ℂ) :
    TA (φ x) = (27 : ℂ) • φ (Theta f θ last h M0 M1 1 x) ∧ -(zw (φ x) 0 ^ 3 + zw (φ x) 1 ^ 3) = 27 * (Chi (φ x)).eval 0 := by
  have h2 := v3 (φ x) (by have := (hφ' _).mp ⟨x, rfl⟩; rw [Fin.sum_univ_three] at this; exact this)
  set y := φ x with hy
  refine ⟨?_, ?_⟩
  · let a : ℂ := y 0 ^ 2 + y 0 * y 1 + y 1 ^ 2
    let b : ℂ := y 0 * y 1 * y 2
    let q : Polynomial ℂ := Polynomial.C (1 / 27) * (9 * Polynomial.X ^ 4 - 15 * Polynomial.C a * Polynomial.X ^ 2 - 18 * Polynomial.C b * Polynomial.X + 4 * Polynomial.C a ^ 2)
    let r : Polynomial ℂ := Polynomial.C (4 * a * b / 3) * Polynomial.X + Polynomial.C (b ^ 2 + 4 * a ^ 3 / 27)
    have hc : (27 : Polynomial ℂ) * Polynomial.C (1 / 27) = 1 := by
      rw [show (27 : Polynomial ℂ) = Polynomial.C 27 from rfl, ← Polynomial.C_mul]; norm_num
    have hqr : (∏ i, (Polynomial.X - Polynomial.C (y i))) ^ (1 + 1) = q * Polynomial.derivative (∏ i, (Polynomial.X - Polynomial.C (y i))) + r := by
      have e1 : r = 36 * Polynomial.C (1 / 27) * Polynomial.C a * Polynomial.C b * Polynomial.X + Polynomial.C b ^ 2 + 4 * Polynomial.C (1 / 27) * Polynomial.C a ^ 3 := by
        change Polynomial.C (4 * a * b / 3) * Polynomial.X + Polynomial.C (b ^ 2 + 4 * a ^ 3 / 27) = _
        rw [show 4 * a * b / 3 = 36 * (1 / 27) * a * b by ring, show b ^ 2 + 4 * a ^ 3 / 27 = b ^ 2 + 4 * (1 / 27) * a ^ 3 by ring]
        simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow]
        rw [show Polynomial.C (36 : ℂ) = (36 : Polynomial ℂ) from rfl, show Polynomial.C (4 : ℂ) = (4 : Polynomial ℂ) from rfl]; ring
      have e2 : (∏ i, (Polynomial.X - Polynomial.C (y i))) = Polynomial.X ^ 3 - Polynomial.C a * Polynomial.X - Polynomial.C b := by
        rw [Fin.prod_univ_three]
        change _ = Polynomial.X ^ 3 - Polynomial.C (y 0 ^ 2 + y 0 * y 1 + y 1 ^ 2) * Polynomial.X - Polynomial.C (y 0 * y 1 * y 2)
        rw [h2]; simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_sub, Polynomial.C_neg]; ring
      have e3 : Polynomial.derivative (Polynomial.X ^ 3 - Polynomial.C a * Polynomial.X - Polynomial.C b) = 3 * Polynomial.X ^ 2 - Polynomial.C a := by
        simp
        rw [show Polynomial.C (2 : ℂ) = (2 : Polynomial ℂ) from rfl]; norm_num
      rw [e2, e3, e1]
      change _ = Polynomial.C (1 / 27) * (9 * Polynomial.X ^ 4 - 15 * Polynomial.C a * Polynomial.X ^ 2 - 18 * Polynomial.C b * Polynomial.X + 4 * Polynomial.C a ^ 2) * _ + _
      linear_combination (-(Polynomial.X ^ 6 - 2 * Polynomial.C a * Polynomial.X ^ 4 - 2 * Polynomial.C b * Polynomial.X ^ 3 + Polynomial.C a ^ 2 * Polynomial.X ^ 2 + 2 * Polynomial.C a * Polynomial.C b * Polynomial.X)) * hc
    have hr : r.degree < (2 : ℕ) := Polynomial.degree_linear_le.trans_lt (by norm_num)
    have H := ((StrongParking.proposition_explicit_A (n := 2) (by norm_num) hφ hφ').2 f d θ ds last h σ M0 M1 S hσ hf hM 1 le_rfl x q r hqr hr).2
    funext i
    rw [Pi.smul_apply, smul_eq_mul, H i]
    change 27 * (y 0 * y 1 * y 2) * y i + 9 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) * y i ^ 2 - 3 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) ^ 2 = _
    have e : q.eval (y i) = 1 / 27 * (9 * y i ^ 4 - 15 * a * y i ^ 2 - 18 * b * y i + 4 * a ^ 2) := by
      simp only [q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
    rw [← hy, e]
    have hroot : y i ^ 3 = a * y i + b := by
      change y i ^ 3 = (y 0 ^ 2 + y 0 * y 1 + y 1 ^ 2) * y i + y 0 * y 1 * y 2
      rw [h2]; fin_cases i
      · change y 0 ^ 3 = (y 0 ^ 2 + y 0 * y 1 + y 1 ^ 2) * y 0 + _; ring
      · change y 1 ^ 3 = (y 0 ^ 2 + y 0 * y 1 + y 1 ^ 2) * y 1 + _; ring
      · change y 2 ^ 3 = (y 0 ^ 2 + y 0 * y 1 + y 1 ^ 2) * y 2 + _; rw [h2]; ring
    have hp : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 2 * a := by
      change _ = 2 * (y 0 ^ 2 + y 0 * y 1 + y 1 ^ 2); rw [h2]; ring
    rw [hp]
    change 27 * b * y i + 9 * (2 * a) * y i ^ 2 - 3 * (2 * a) ^ 2 = _
    push_cast
    linear_combination (27 * y i) * hroot
  · have h1 := (alg (ze 3) (y 0) (y 1) ExampleS3.ze_sq).2
    rw [← h2] at h1
    rw [show zw y 0 ^ 3 + zw y 1 ^ 3 = 27 * (y 0 * y 1 * y 2) from h1, Chi, Fin.prod_univ_three]
    simp

/-! ### (A): the critical values -/

theorem chi_derivative {N : ℕ} (a : Fin N → ℂ) (i : Fin N) : (Polynomial.derivative (Chi a)).eval (a i) = ∏ k ∈ Finset.univ.erase i, (a i - a k) := by
  rw [Chi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Polynomial.derivative_mul]
  simp [Polynomial.eval_prod]

theorem chi_eval {N : ℕ} (a : Fin N → ℂ) (c : ℂ) : (Chi a).eval c = 0 ↔ ∃ i, c = a i := by
  simp [Chi, Polynomial.eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]

/-- a double zero is a repeated coordinate -/
theorem chi_double {N : ℕ} (a : Fin N → ℂ) (c : ℂ) : ((Chi a).eval c = 0 ∧ (Polynomial.derivative (Chi a)).eval c = 0) ↔ ∃ i j, i ≠ j ∧ a i = c ∧ a j = c := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨i, rfl⟩ := (chi_eval a c).mp h1
    rw [chi_derivative, Finset.prod_eq_zero_iff] at h2
    obtain ⟨j, hj, h⟩ := h2
    exact ⟨i, j, (Finset.ne_of_mem_erase hj).symm, rfl, (sub_eq_zero.mp h).symm⟩
  · rintro ⟨i, j, hij, rfl, h⟩
    refine ⟨(chi_eval a _).mpr ⟨i, rfl⟩, ?_⟩
    rw [chi_derivative]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩) (sub_eq_zero.mpr h.symm)

theorem chi_shift {n : ℕ} {φ : (Fin n → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)} (hφ' : ∀ y, (∃ x, φ x = y) ↔ ∑ i, y i = 0) {f : Fin n → MvPolynomial (Fin n) ℂ} {last : Fin n}
    {σ : Equiv.Perm (Fin n)} (hσ : (σ last : ℕ) = 0) (hf : ∀ x j, eval x (f j) = (Chi (φ x)).coeff (σ j)) {x y : Fin n → ℂ} {t : ℂ}
    (h : Pm f y = Pm f x + t • en last) : Chi (φ y) = Chi (φ x) + Polynomial.C t := by
  have mon : ∀ x, (Chi (φ x)).Monic ∧ (Chi (φ x)).natDegree = n + 1 := fun x => by
    refine ⟨Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _, ?_⟩
    rw [Chi, Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]; simp
  have top : ∀ x, (Chi (φ x)).coeff n = 0 := fun x => by
    have h1 := Polynomial.prod_X_sub_C_coeff_card_pred (Finset.univ : Finset (Fin (n + 1))) (φ x) (by simp)
    rw [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at h1
    rw [Chi, h1, (hφ' _).mp ⟨x, rfl⟩, neg_zero]
  have hn : 0 < n := last.pos
  ext j
  rw [Polynomial.coeff_add, Polynomial.coeff_C]
  rcases lt_trichotomy j n with hj | rfl | hj
  · obtain ⟨i, hi⟩ := σ.surjective ⟨j, hj⟩
    have h1 := congrFun h i
    have h2 : ((σ i : Fin n) : ℕ) = j := by rw [hi]
    rw [Pi.add_apply, Pi.smul_apply] at h1
    change eval y (f i) = eval x (f i) + _ at h1
    rw [hf, hf, h2] at h1
    rw [h1]; congr 1
    by_cases hi' : i = last
    · subst hi'; rw [← h2, hσ]; simp [en]
    · have : j ≠ 0 := fun h0 => hi' (σ.injective (Fin.ext (by rw [h2, hσ, h0])))
      rw [if_neg this]; simp [en, hi']
  · rw [top, top, if_neg hn.ne', add_zero]
  · rw [if_neg (by omega), add_zero]
    rcases Nat.lt_or_ge (n + 1) j with h1 | h1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(mon y).2]; exact h1), Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(mon x).2]; exact h1)]
    · obtain rfl : j = n + 1 := by omega
      have h2 := (mon y).1.coeff_natDegree; have h3 := (mon x).1.coeff_natDegree
      rw [(mon y).2] at h2; rw [(mon x).2] at h3; rw [h2, h3]

/-- in (A) the roots of `π(x)` are the numbers `-y`, where `y` runs through the critical values of `χ` -/
theorem root_iff_critical {n : ℕ} {φ : (Fin n → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)} (hφ : Function.Injective φ) (hφ' : ∀ y, (∃ x, φ x = y) ↔ ∑ i, y i = 0)
    {f θ d ds last h} {σ : Equiv.Perm (Fin n)} (S : Setting (Wg φ 1 False) f d θ ds last h) (hσ : (σ last : ℕ) = 0)
    (hf : ∀ x j, eval x (f j) = (Chi (φ x)).coeff (σ j)) (x : Fin n → ℂ) (t : ℂ) :
    IsRt (Wg φ 1 False) f last (Pm f x) t ↔ ∃ c, (Polynomial.derivative (Chi (φ x))).eval c = 0 ∧ (Chi (φ x)).eval c = -t := by
  have := S.crg.finite
  have := Fintype.ofFinite (Wg φ 1 False)
  obtain ⟨D, μ, -, h1, -⟩ := S.dat
  have hP : ∀ x, D.P x = Pm f x := fun x => by rw [← h1]; rfl
  have key : ∀ y, Pm f y = Pm f x + t • en last → ((∃ w : Wg φ 1 False, w ≠ 1 ∧ mat w *ᵥ y = y) ↔ ∃ c, (Polynomial.derivative (Chi (φ x))).eval c = 0 ∧ (Chi (φ x)).eval c = -t) := by
    intro y hy
    have hc := chi_shift hφ' hσ hf hy
    have h2 : (∃ c, (Polynomial.derivative (Chi (φ x))).eval c = 0 ∧ (Chi (φ x)).eval c = -t) ↔ ∃ c, (Chi (φ y)).eval c = 0 ∧ (Polynomial.derivative (Chi (φ y))).eval c = 0 := by
      refine exists_congr fun c => ?_
      rw [hc, Polynomial.eval_add, Polynomial.eval_C, Polynomial.derivative_add, Polynomial.derivative_C, add_zero, ← eq_neg_iff_add_eq_zero]
      exact and_comm
    rw [h2]
    constructor
    · rintro ⟨⟨w, τ, z, hz, hδ, hw⟩, hw1, hwy⟩
      have hz1 : ∀ i, z i = 1 := fun i => by have := hz i; rwa [pow_one] at this
      have hτ : τ ≠ 1 := by
        rintro rfl
        refine hw1 (Subtype.ext (Units.ext (Matrix.ext_of_mulVec_single fun j => ?_)))
        change (w : Matrix (Fin n) (Fin n) ℂ) *ᵥ _ = (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ _
        rw [one_mulVec]
        exact hφ (funext fun i => by rw [hw, hz1]; simp)
      obtain ⟨i, hi⟩ : ∃ i, τ i ≠ i := by by_contra hc; push Not at hc; exact hτ (Equiv.ext hc)
      refine ⟨φ y i, (chi_double _ _).mpr ⟨τ i, i, hi, ?_, rfl⟩⟩
      have := hw y (τ i)
      rw [hz1, show (w : Matrix _ _ ℂ) *ᵥ y = y from hwy] at this
      rw [this]; simp
    · rintro ⟨c, hc⟩
      obtain ⟨i, j, hij, h3, h4⟩ := (chi_double _ _).mp hc
      obtain ⟨g, hg⟩ := act_ex_A hφ hφ' (Equiv.swap i j)
      refine ⟨⟨g, Equiv.swap i j, _, by simp, by simp, hg⟩, fun h => ?_, hφ (funext fun k => ?_)⟩
      · obtain ⟨v, hv⟩ := (hφ' (Pi.single i 1 - Pi.single j 1)).mpr (by simp [Finset.sum_sub_distrib])
        have h5 := hg v i
        have h6 : g = 1 := congrArg Subtype.val h
        rw [h6] at h5
        simp [hv, hij, hij.symm] at h5
        norm_num [Complex.ext_iff] at h5
      · change φ ((g : Matrix _ _ ℂ) *ᵥ y) k = _
        rw [hg y k]
        rcases eq_or_ne k i with rfl | hki
        · simp [h3, h4]
        rcases eq_or_ne k j with rfl | hkj
        · simp [h3, h4]
        · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
  constructor
  · rintro ⟨y, hy, hy'⟩; exact (key y hy').mp hy
  · intro hc
    obtain ⟨y, hy⟩ := D.P_surj (Pm f x + t • en last)
    rw [hP] at hy
    exact ⟨y, (key y hy).mpr hc, hy⟩

/-- **After Proposition 13.3**, case (A): the fixed points and their number. -/
theorem fixed_iff_critical {n : ℕ} {φ : (Fin n → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)} (hφ : Function.Injective φ) (hφ' : ∀ y, (∃ x, φ x = y) ↔ ∑ i, y i = 0)
    {f θ d ds last h} {σ : Equiv.Perm (Fin n)} {M0 M1} (S : Setting (Wg φ 1 False) f d θ ds last h) (hσ : (σ last : ℕ) = 0)
    (hf : ∀ x j, eval x (f j) = (Chi (φ x)).coeff (σ j)) (hM : IsPencil f θ last M0 M1) {k : ℕ} (hk : 1 ≤ k) :
    (∀ x, Theta f θ last h M0 M1 k x = x ↔ ∀ y, (∃ c, (Polynomial.derivative (Chi (φ x))).eval c = 0 ∧ (Chi (φ x)).eval c = y) → y = 0 ∨ (-y) ^ k = 1) ∧
    h = n + 1 ∧ {x | Theta f θ last h M0 M1 k x = x}.ncard = (k * h + 1) ^ (h - 1) := by
  obtain ⟨T, hT, hsys, hfix, hred⟩ := StrongParking.proposition_map S hM hk
  have hTx : ∀ x, x ∈ FixT T ↔ Theta f θ last h M0 M1 k x = x := fun x => by rw [← hT]; rfl
  have hh : h = n + 1 := by
    have h0 : (∏ i, (Polynomial.X - Polynomial.C (φ 0 i))) ^ (k + 1) = 0 * Polynomial.derivative (∏ i, (Polynomial.X - Polynomial.C (φ 0 i))) + (∏ i, (Polynomial.X - Polynomial.C (φ 0 i))) ^ (k + 1) := by ring
    have hmon : (∏ i, (Polynomial.X - Polynomial.C (φ 0 i)) ^ 1).Monic := by simpa using Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
    let χ := ∏ i, (Polynomial.X - Polynomial.C (φ 0 i))
    have hd : Polynomial.derivative χ = Polynomial.C ((n : ℂ) + 1) * Polynomial.X ^ n := by simp [χ]
    refine ((StrongParking.proposition_explicit_A last.pos hφ hφ').2 f d θ ds last h σ M0 M1 S hσ hf hM k hk 0 (Polynomial.C ((n : ℂ) + 1)⁻¹ * Polynomial.X ^ ((n + 1) * (k + 1) - n)) 0 ?_ (by simp)).1
    have h4 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have h5 : χ = Polynomial.X ^ (n + 1) := by simp [χ]
    change χ ^ (k + 1) = _ * Polynomial.derivative χ + 0
    rw [hd, h5, ← pow_mul, add_zero, mul_mul_mul_comm, ← Polynomial.C_mul, inv_mul_cancel₀ h4, ← pow_add, Polynomial.C_1, one_mul]
    congr 1
    have : n ≤ (n + 1) * (k + 1) := by nlinarith
    omega
  refine ⟨fun x => ?_, hh, ?_⟩
  · rw [← hTx, hfix]
    simp only [root_iff_critical hφ hφ' S hσ hf]
    constructor
    · rintro H y ⟨c, h1, h2⟩
      rcases H (-y) ⟨c, h1, by rw [neg_neg]; exact h2⟩ with h | h
      · exact Or.inl (neg_eq_zero.mp h)
      · exact Or.inr h
    · rintro H t ⟨c, h1, h2⟩
      rcases H (-t) ⟨c, h1, h2⟩ with h | h
      · exact Or.inl (neg_eq_zero.mp h)
      · right; rwa [neg_neg] at h
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have h0 : (m + 1) * h ≠ 0 := Nat.mul_ne_zero m.succ_ne_zero S.h_pos.ne'
    have hprim := Complex.isPrimitiveRoot_exp ((m + 1) * h) h0
    obtain ⟨c, hc⟩ := exists_regular S.fin S.isDual (hprim.pow (Nat.pos_of_ne_zero h0) rfl).inv
    have h1 := ((StrongParking.theorem_main S.crg S.isDual m hprim ((hasReg_iff S _ c).mpr hc)).2.2.1 T hsys hred).2.1
    rw [show {x | Theta f θ last h M0 M1 (m + 1) x = x} = FixT T from Set.ext fun x => (hTx x).symm, h1, hh, Nat.add_sub_cancel]

end StrongParking.TextClaims
