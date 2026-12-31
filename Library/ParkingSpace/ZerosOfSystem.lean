/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.ParkingSpace.RootSpeed

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Lemma 4.8 (1) and Proposition 5.6, The Strong Parking Conjecture for reflection groups.

Objects. W is a finite irreducible complex reflection group on V = C^n in the setting of the paper (Setting): basic invariants f_i of the degrees d_1 <= ... <= d_n = h, and d_i + d*_i = h. The quotient map is x -> (f_1(x), ..., f_n(x)). M_0 + s_n*M_1 is the pencil (IsPencil); M_0 and M_1 do not depend on s_n. U(s) = (M_0(s) + s_n*M_1(s))*M_1(s)^{-1}. The roots of a point s are the t for which s + t*e_n is in the discriminant (IsRt). Rm(s) is the multiset of the zeros of the monic polynomial det(U(s) + t) of the degree n in t. The scaling is l*s = (l^{d_i}*s_i). For a polynomial psi in one variable A_psi(s) = -psi(-U(s)) e_n, and A_m is A_psi for psi = t^m.

lemma_monodromy_one. Some basis makes -U(s) diagonal with the entries t_1, ..., t_n, the elements of Rm(s) (hasT_ex). As U(s + t*e_n) = U(s) + t, the rank of U(s + t*e_n) is the number of the i with t_i not equal to t. By lemma_linear the space V^{W_x} is the range of the matrix E(x) = (the matrix of the fields at x)*M_1^{-1}. By lemma_kernel the matrices E(x) and U(s + t*e_n) have the same dimension of the kernel. So dim V^{W_x} is the number of the i with t_i not equal to t, and n - dim V^{W_x} is the multiplicity of t.
isRt_iff_mem. By lemma_linear the point s + t*e_n is in the discriminant if and only if U(s + t*e_n) = U(s) + t is singular, that is, if and only if t is a zero of det(U(s) + t).

apsi_ex. By lemma_linear the entries of U(s) are polynomials in s. So the coordinates of A_psi(s) are polynomials in s. Two polynomials with the same values on C^n are equal.

proposition_zeros_one. Let t_1, ..., t_n be the roots with multiplicity, and let L(s) be the vector of their elementary symmetric functions (ll_exists). L is a finite polynomial map of C^n (ll_finmap). The differential of L carries A_psi(s) to the vector of the sums over j of psi(t_j)*(the derivative of the elementary symmetric function in t_j) (speed_psi). So A_psi lies over the field B_psi for the map L (lies_psi), in which the root t_j moves with the speed psi(t_j). The lemma lemma_zeros_one on such a pair of fields says that A_psi(s) = 0 if and only if psi(t_j) = 0 for all j. By isRt_iff_mem the t_j are the roots of s. For psi = t^m with m >= 1 the condition says that all roots are 0. This is the same as L(s) = 0, and by ll_fin L(s) = 0 holds only for s = 0.

Am_scale. By lemma_linear U(l*s) = l^h*S*U(s)*S^{-1} with S the diagonal matrix of the l^{d_i}. So U(l*s)^m = l^{m*h}*S*U(s)^m*S^{-1} (Um_pow_scale). As d_n = h, S^{-1} e_n = l^{-h}*e_n. This gives l^h*A_m(l*s) = l^{m*h}*S*A_m(s).

proposition_zeros_two. Let psi have the degree k+1 and k+1 different zeros, and let P be the polynomial vector of A_psi.
Simple zeros. Let P(s) = 0. By proposition_zeros_one all roots of s are zeros of psi, and psi' is not 0 there. Let q be the interpolation polynomial with q = 1/psi' at the zeros of psi. By lemma_zeros_two for the product q*psi the differential of the field A_{q*psi} at s is invertible. Since A_{q*psi} = q(-U)*A_psi and A_psi(s) = 0, the product rule (dT_mul) says that this differential is q(-U(s)) times the differential of A_psi at s. So the differential of P at s is invertible.
Number of zeros. P has a top part and a lower part for the weights d_i of the coordinates s_i. The top part is a constant a not 0 times A_{k+1}; its coordinate i is homogeneous of the weight k*h + d_i by Am_scale, and its only zero is 0 by proposition_zeros_one. The other terms are multiples of A_m with 1 <= m <= k, whose coordinate i has the weight (m-1)*h + d_i, and a constant from m = 0. All these weights are smaller. The weighted theorem of Bezout (wbez) for simple zeros gives the number: the product over i of (k*h + d_i)/d_i.

=== STATEMENTS
* lemma_monodromy_one : Let W be a finite irreducible complex reflection group on C^n in the setting of the paper, with pencil M_0 + s_n*M_1. Let s be in C^n, t in C, and x in C^n with (f_1(x), ..., f_n(x)) = s + t*e_n. Then n - dim V^{W_x}, where V^{W_x} is the space of the vectors that all elements of W with w x = x fix, is the multiplicity of t in the multiset of the zeros of the polynomial det(U(s) + t). (If t is not a zero, the multiplicity is 0; the subtraction is in the natural numbers.)
  Reader verdict: FAITHFUL
* isRt_iff_mem : Let W be a finite irreducible complex reflection group in the setting of the paper, with pencil M_0 + s_n*M_1. For all s in C^n and t in C: s + t*e_n is in the discriminant if and only if t is a zero of the polynomial det(U(s) + t) in t.
  Reader verdict: FAITHFUL
* apsi_ex : Let W be a finite irreducible complex reflection group in the setting of the paper, with pencil M_0 + s_n*M_1. For each polynomial psi in one variable with complex coefficients there is exactly one vector P of n polynomials with P(s) = A_psi(s) for all s in C^n.
  Reader verdict: FAITHFUL
* proposition_zeros_one : Let W be a finite irreducible complex reflection group in the setting of the paper, with pencil M_0 + s_n*M_1. (1) For each polynomial psi in one variable and each s in C^n: A_psi(s) = 0 if and only if psi(t) = 0 for each root t of s (t with s + t*e_n in the discriminant). (2) For each natural number m >= 1 and each s in C^n: A_m(s) = 0 if and only if s = 0.
  Reader verdict: FAITHFUL
* Am_scale : Let W be a finite irreducible complex reflection group in the setting of the paper, with pencil M_0 + s_n*M_1. For each natural number m >= 0, each complex l not 0, each s in C^n and each i: l^h*A_m(l*s)_i = l^{m*h + d_i}*A_m(s)_i, where l*s = (l^{d_i}*s_i).
  Reader verdict: FAITHFUL
* proposition_zeros_two : Let W be a finite irreducible complex reflection group in the setting of the paper, with pencil M_0 + s_n*M_1. Let k >= 0, let psi be a polynomial in one variable of the degree k+1 whose set of zeros has k+1 elements, and let P be a vector of n polynomials with P(s) = A_psi(s) for all s. Then the set of the zeros of P is finite, its number of elements is the product over i of (k*h + d_i)/d_i (as a rational number), and at each zero the matrix of the partial derivatives of P has a determinant that is not 0.
  Reader verdict: FAITHFUL
-/

/-! # The zeros of the parking system

-/

set_option linter.unusedSectionVars false

set_option linter.style.haveILetI false

set_option linter.deprecated false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder

namespace ComplexParking

namespace Printed

open NCL NCL.CRG NCL.CRG.Rp ComplexParking.WellGen

open ComplexParking.WBez (Fl mem_Fl wt Fl_ex)

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}

variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}

/-! ## Lemma 4.8 (1) -/
/-- **Lemma 4.8 (1).** For a root `t` of `s` and a point `x` over `s + t e_n`, `n - dim V^(W_x)` is the multiplicity of `t`. (If `t` is not a root, both numbers are 0.) -/
theorem lemma_monodromy_one (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) (s : Fin n → ℂ) (t : ℂ) (x : Fin n → ℂ) (hx : Pm f x = s + t • en last) :
    n - finrank ℂ (VW W x) = (Rm last M0 M1 s).count t := by
  classical
  obtain ⟨u, H⟩ := hasT_ex S hM s
  have h1 : (Rm last M0 M1 s).count t = (Finset.univ.filter fun i => u i = t).card := by
    rw [← show (Finset.univ.val.map u : Multiset ℂ) = Rm last M0 M1 s from H.isRts, Multiset.count_map, Finset.card_def, Finset.filter_val]
    congr 1; exact Multiset.filter_congr fun i _ => eq_comm
  obtain ⟨Q, hQ, h2⟩ := H.shift S hM t
  have h3 : (Um last M0 M1 (s + t • en last)).rank = (Finset.univ.filter fun i => u i ≠ t).card := by
    have h4 : (Um last M0 M1 (s + t • en last) * Q).rank = (Um last M0 M1 (s + t • en last)).rank := Matrix.rank_mul_eq_left_of_isUnit_det _ _ hQ
    rw [← h4, h2, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hQ, Matrix.rank_diagonal, Fintype.card_subtype]
    congr 1; ext i; simp [sub_eq_zero, eq_comm]
  have h5 : finrank ℂ (VW W x) = (Um last M0 M1 (s + t • en last)).rank := by
    rw [← hx, ← (lemma_linear S hM).2.2.2.2.2.2.2.2.2.1 x]
    have h6 : Submodule.span ℂ (Set.range (Em f θ M1 x)ᵀ) = LinearMap.range (Em f θ M1 x).mulVecLin := (Matrix.range_mulVecLin _).symm
    rw [h6, Matrix.rank]
    have h7 := lemma_kernel S hM x
    have h8 := LinearMap.finrank_range_add_finrank_ker (Em f θ M1 x).mulVecLin
    have h9 := LinearMap.finrank_range_add_finrank_ker (Um last M0 M1 (Pm f x)).mulVecLin
    rw [h7] at h8; omega
  have h6 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun i => u i = t)
  rw [Finset.card_univ, Fintype.card_fin] at h6
  rw [h5, h3, h1]; simp only [ne_eq]; omega

/-- the roots in the sense of the definition are the members of the multiset of the roots -/
theorem isRt_iff_mem (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) (s : Fin n → ℂ) (t : ℂ) : IsRt W f last s t ↔ t ∈ Rm last M0 M1 s := by
  rw [IsRt, ← (lemma_linear S hM).2.2.2.2.2.2.2.2.2.2, (lemma_linear S hM).2.2.2.2.1, Rm, rm_char, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot, Matrix.eval_charpoly]
  rw [sub_neg_eq_add, add_comm, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]

/-! ## Proposition 5.6 (spine:prop:zeros) -/
/-- the coordinates of the field `A_ψ` as polynomials: `P` represents `A_ψ` -/
def IsPoly (P : Fin n → MvPolynomial (Fin n) ℂ) (A : (Fin n → ℂ) → Fin n → ℂ) : Prop := ∀ s, Pm P s = A s

theorem speed_psi (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {Λ : Fin n → MvPolynomial (Fin n) ℂ} (hΛ : IsLL last M0 M1 Λ) {s t : Fin n → ℂ} (H : HasT last M0 M1 s t) (ψ : Polynomial ℂ) :
    dT Λ s *ᵥ Apsi last M0 M1 ψ s = fun i : Fin n => ∑ j, ψ.eval (t j) * eval t (pderiv j (esymm (Fin n) ℂ (i + 1))) := by
  induction ψ using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Apsi_add, mulVec_add, hp, hq]; funext i
    simp only [Pi.add_apply, Polynomial.eval_add, add_mul, Finset.sum_add_distrib]
  | monomial k c =>
    obtain ⟨B, hB, -⟩ := bf_exists (n := n) (Polynomial.X ^ k)
    have h1 := lemma_speed_two S hM hΛ k hB s
    have h2 : Apsi last M0 M1 (Polynomial.monomial k c) s = c • Am last M0 M1 k s := by rw [Apsi_sum]; exact Polynomial.sum_monomial_index _ (fun m a => a • Am last M0 M1 m s) (zero_smul _ _)
    rw [h2, mulVec_smul, h1]; funext i
    have h3 := hB t i
    rw [HasT.esv_eq hΛ H.isRts] at h3
    rw [Pi.smul_apply, h3, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp; ring

theorem Apsi_X (m : ℕ) (s : Fin n → ℂ) : Apsi last M0 M1 (Polynomial.X ^ m) s = Am last M0 M1 m s := by
  rw [Apsi_sum, ← Polynomial.monomial_one_right_eq_X_pow]
  exact (Polynomial.sum_monomial_index _ (fun m a => a • Am last M0 M1 m s) (zero_smul _ _)).trans (one_smul _ _)

theorem lies_psi (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {Λ : Fin n → MvPolynomial (Fin n) ℂ} (hΛ : IsLL last M0 M1 Λ) {ψ : Polynomial ℂ} {P B : Fin n → MvPolynomial (Fin n) ℂ}
    (hP : IsPoly P (Apsi last M0 M1 ψ)) (hB : IsBf ψ B) : Lies Λ P B := by
  intro s i
  obtain ⟨t, H⟩ := hasT_ex S hM s
  have h1 := congrFun (speed_psi S hM hΛ H ψ) i
  rw [← HasT.esv_eq hΛ H.isRts, hB t i, ← h1, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ => by rw [← hP s]; rfl

theorem apsi_poly (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) : ∃ Qp : Polynomial ℂ → Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ),
    ∀ φ s, evm (Qp φ) s = Polynomial.aeval (-(Um last M0 M1 s)) φ := by
  obtain ⟨Up, hUp⟩ := (lemma_linear S hM).2.2.1
  refine ⟨fun φ => Polynomial.aeval (-Up) φ, fun φ s => ?_⟩
  have h1 : ev s (-Up) = -(Um last M0 M1 s) := by rw [hUp]; exact map_neg _ _
  rw [← h1, ← ev_aeval]; rfl

theorem apsi_ex (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) (ψ : Polynomial ℂ) : ∃! P, IsPoly P (Apsi last M0 M1 ψ) := by
  obtain ⟨Qp, hQp⟩ := apsi_poly S hM
  refine ⟨fun i => -(Qp ψ i last), fun s => ?_, fun P hP => funext fun i => pext fun s => ?_⟩
  · funext i
    rw [Apsi, ← hQp, en, mulVec_single_one]; exact map_neg _ _
  · have h1 := congrFun (hP s) i
    change eval s (P i) = _ at h1
    rw [h1, Apsi, ← hQp, en, mulVec_single_one, map_neg]; rfl

/-- **Proposition 5.6 (1).** `A_ψ(s) = 0` if and only if every root of `s` is a zero of `ψ`. In particular, for `m ≥ 1` the only zero of `A_m` is 0. -/
theorem proposition_zeros_one (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) :
    (∀ (ψ : Polynomial ℂ) (s : Fin n → ℂ), Apsi last M0 M1 ψ s = 0 ↔ ∀ t, IsRt W f last s t → ψ.eval t = 0) ∧
    ∀ m, 1 ≤ m → ∀ s, Am last M0 M1 m s = 0 ↔ s = 0 := by
  obtain ⟨Λ, hΛ, -⟩ := ll_exists S hM
  have h1 : ∀ (ψ : Polynomial ℂ) (s : Fin n → ℂ), Apsi last M0 M1 ψ s = 0 ↔ ∀ t, IsRt W f last s t → ψ.eval t = 0 := by
    intro ψ s
    obtain ⟨P, hP, -⟩ := apsi_ex S hM ψ
    obtain ⟨B, hB, -⟩ := bf_exists (n := n) ψ
    obtain ⟨t, H⟩ := hasT_ex S hM s
    have h2 := lemma_zeros_one hB (ll_finmap S hM hΛ) (lies_psi S hM hΛ hP hB) (HasT.esv_eq hΛ H.isRts)
    rw [← hP s, _root_.funext_iff]
    refine Iff.trans h2 ?_
    have h3 : ∀ a, IsRt W f last s a ↔ ∃ j, t j = a := fun a => by
      rw [isRt_iff_mem S hM, ← show (Finset.univ.val.map t : Multiset ℂ) = Rm last M0 M1 s from H.isRts]; simp
    simp only [h3]
    exact ⟨fun h4 a ⟨j, hj⟩ => hj ▸ h4 j, fun h4 j => h4 _ ⟨j, rfl⟩⟩
  refine ⟨h1, fun m hm s => ?_⟩
  rw [← Apsi_X, h1]
  obtain ⟨t, H⟩ := hasT_ex S hM s
  have h3 : ∀ a, IsRt W f last s a ↔ ∃ j, t j = a := fun a => by
    rw [isRt_iff_mem S hM, ← show (Finset.univ.val.map t : Multiset ℂ) = Rm last M0 M1 s from H.isRts]; simp
  have h4 := HasT.esv_eq hΛ H.isRts
  rw [← (ll_fin S hM hΛ).1 s, ← h4]
  constructor
  · intro h5
    have h6 : t = 0 := funext fun j => by
      have := h5 (t j) ((h3 _).mpr ⟨j, rfl⟩)
      rw [Polynomial.eval_pow, Polynomial.eval_X] at this; exact eq_zero_of_pow_eq_zero this
    rw [h6]; funext i
    have := esymm_scale (0 : Fin n → ℂ) 0 (i + 1)
    simpa [esv, mul_zero] using this
  · intro h5 a ha
    obtain ⟨j, rfl⟩ := (h3 a).mp ha
    rw [esv_zero_imp h5]; simp [zero_pow (by omega : m ≠ 0)]

theorem Um_pow_scale (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) (m : ℕ) {l : ℂ} (hl : l ≠ 0) (s : Fin n → ℂ) :
    Um last M0 M1 (wsc d l s) ^ m = l ^ (m * h) • (Sl d l * Um last M0 M1 s ^ m * (Sl d l)⁻¹) := by
  have hSl : IsUnit (Sl d l).det := by
    rw [Sl, det_diagonal]; exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ hl)
  have h1 := (lemma_linear S hM).2.2.2.2.2.2.2.1 l hl s
  induction m with
  | zero => rw [pow_zero, pow_zero, zero_mul, pow_zero, one_smul, mul_one, Matrix.mul_nonsing_inv _ hSl]
  | succ m ih =>
    rw [pow_succ, ih, h1, smul_mul_smul_comm, ← pow_add, show m * h + h = (m + 1) * h by ring, pow_succ]
    congr 1
    simp only [mul_assoc]; congr 2
    rw [← mul_assoc _ (Sl d l), Matrix.nonsing_inv_mul _ hSl, one_mul]

/-- the weights of the fields: `A_m(λ * s) = λ^((m-1) h) S_λ A_m(s)`, written with the factor `λ^h` on the left side -/
theorem Am_scale (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) (m : ℕ) {l : ℂ} (hl : l ≠ 0) (s : Fin n → ℂ) (i : Fin n) :
    l ^ h * Am last M0 M1 m (wsc d l s) i = l ^ (m * h + d i) * Am last M0 M1 m s i := by
  have h1 : (Sl d l)⁻¹ *ᵥ en last = (l ^ h)⁻¹ • en last := by
    rw [Sl, Matrix.inv_diagonal, en, mulVec_single_one]
    funext j
    by_cases hj : j = last
    · subst hj; simp [Ring.inverse, S.top, Pi.isUnit_iff, hl]
    · simp [hj]
  rw [Am, Um_pow_scale S hM m hl, smul_mulVec, ← mulVec_mulVec, h1, mulVec_smul, ← mulVec_mulVec]
  simp only [Am, Pi.smul_apply, smul_eq_mul, Sl, mulVec_diagonal]
  have : l ^ h ≠ 0 := pow_ne_zero _ hl
  field_simp
  rw [pow_add]; ring

theorem dT_mul {A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} {P R : Fin n → MvPolynomial (Fin n) ℂ} (hR : ∀ s, Pm R s = evm A s *ᵥ Pm P s) {s : Fin n → ℂ} (hs : Pm P s = 0) :
    dT R s = evm A s * dT P s := by
  have h1 : R = fun i => ∑ j, A i j * P j := funext fun i => pext fun z => by
    have := congrFun (hR z) i
    change eval z (R i) = _ at this
    rw [this, map_sum]
    change ∑ j, evm A z i j * Pm P z j = _
    exact Finset.sum_congr rfl fun j _ => (map_mul (eval z) (A i j) (P j)).symm
  ext i l
  rw [Matrix.mul_apply, h1]
  change eval s (pderiv l (∑ j, A i j * P j)) = _
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 : eval s (P j) = 0 := congrFun hs j
  rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, h2, zero_mul, add_zero]; rfl

/-- **Proposition 5.6 (2).** Let `ψ` be a polynomial of the degree `k + 1` with `k + 1` different zeros. Then `A_ψ` has exactly `N_k = ∏ (k h + d_i) / d_i` zeros, and they are simple. -/
theorem proposition_zeros_two (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {k : ℕ} {ψ : Polynomial ℂ} (hd : ψ.natDegree = k + 1) (hz : ψ.roots.toFinset.card = k + 1)
    {P : Fin n → MvPolynomial (Fin n) ℂ} (hP : IsPoly P (Apsi last M0 M1 ψ)) :
    {s | Apsi last M0 M1 ψ s = 0}.Finite ∧ (Set.ncard {s | Apsi last M0 M1 ψ s = 0} : ℚ) = ∏ i, ((k * h + d i : ℚ) / d i) ∧ ∀ s, Apsi last M0 M1 ψ s = 0 → IsUnit (dT P s) := by
  classical
  obtain ⟨Λ, hΛ, -⟩ := ll_exists S hM
  have hdp := (inv_facts S).2.2.2
  have hψ0 : ψ ≠ 0 := by rintro rfl; simp at hd
  have hder : ∀ a, ψ.eval a = 0 → (Polynomial.derivative ψ).eval a ≠ 0 := by
    have hnd : ψ.roots.Nodup := by
      refine Multiset.toFinset_card_eq_card_iff_nodup.mp (le_antisymm (Multiset.toFinset_card_le _) ?_)
      rw [hz, ← hd]; exact ψ.card_roots'
    intro a ha h1
    have h2 := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hψ0).mpr ⟨ha, h1⟩
    rw [← Polynomial.count_roots] at h2
    have := Multiset.nodup_iff_count_le_one.mp hnd a
    omega
  -- simple zeros
  have hsimple : ∀ s, Apsi last M0 M1 ψ s = 0 → IsUnit (dT P s) := by
    intro s hs
    let q : Polynomial ℂ := Lagrange.interpolate ψ.roots.toFinset id fun a => ((Polynomial.derivative ψ).eval a)⁻¹
    have hq : ∀ a, ψ.eval a = 0 → q.eval a = ((Polynomial.derivative ψ).eval a)⁻¹ := fun a ha =>
      Lagrange.eval_interpolate_at_node (v := id) (fun a => ((Polynomial.derivative ψ).eval a)⁻¹) Function.injective_id.injOn (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hψ0).mpr ha))
    obtain ⟨R, hR, -⟩ := apsi_ex S hM (q * ψ)
    obtain ⟨B, hB, -⟩ := bf_exists (n := n) (q * ψ)
    obtain ⟨Qp, hQp⟩ := apsi_poly S hM
    obtain ⟨t, H⟩ := hasT_ex S hM s
    have h1 : ∀ j, ψ.eval (t j) = 0 := fun j => ((proposition_zeros_one S hM).1 ψ s).mp hs (t j) ((isRt_iff_mem S hM s _).mpr (by
      rw [← show (Finset.univ.val.map t : Multiset ℂ) = Rm last M0 M1 s from H.isRts]; simp))
    have h2 := lemma_zeros_two hB (ll_finmap S hM hΛ) (lies_psi S hM hΛ hR hB) (HasT.esv_eq hΛ H.isRts) (fun j => by rw [Polynomial.eval_mul, h1 j, mul_zero]) (fun j => by
      rw [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, h1 j, mul_zero, zero_add, hq _ (h1 j), inv_mul_cancel₀ (hder _ (h1 j))])
    have h3 : dT R s = evm (Qp q) s * dT P s := dT_mul (fun z => by
      rw [hR z, hP z, hQp, Apsi, Apsi, map_mul, ← mulVec_mulVec, mulVec_neg]) (by rw [hP s, hs])
    rw [h3, Matrix.isUnit_iff_isUnit_det, det_mul] at h2
    rw [Matrix.isUnit_iff_isUnit_det]; exact isUnit_of_mul_isUnit_right h2
  -- the parts
  choose Ap hAp using fun m => (apsi_ex S hM (Polynomial.X ^ m)).exists
  have hAm : ∀ m s i, eval s (Ap m i) = Am last M0 M1 m s i := fun m s i => by
    have := congrFun (hAp m s) i
    change eval s (Ap m i) = _ at this
    rw [this, Apsi_X]
  let a := ψ.leadingCoeff
  have ha : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hψ0
  let T : Fin n → MvPolynomial (Fin n) ℂ := fun i => C a * Ap (k + 1) i
  let L : Fin n → MvPolynomial (Fin n) ℂ := fun i => -∑ m ∈ Finset.range (k + 1), C (ψ.coeff m) * Ap m i
  have hTL : ∀ s i, eval s (T i) - eval s (L i) = Apsi last M0 M1 ψ s i := by
    intro s i
    rw [Apsi_sum, Polynomial.sum_over_range ψ (f := fun m a => a • Am last M0 M1 m s) (fun k => zero_smul _ _), hd, Finset.sum_range_succ, Pi.add_apply, Finset.sum_apply]
    simp only [T, L, map_neg, map_sum, map_mul, eval_C, hAm, sub_neg_eq_add, Pi.smul_apply, smul_eq_mul]
    rw [add_comm]; congr 2; change ψ.coeff ψ.natDegree = _; rw [hd]
  have hPe : ∀ i, T i - L i = P i := fun i => pext fun s => by
    rw [map_sub, hTL, ← hP s]; rfl
  have hwA : ∀ m i, 1 ≤ m → (Ap m i).IsWeightedHomogeneous d ((m - 1) * h + d i) := by
    intro m i hm
    refine wh_of_scale fun l hl s => ?_
    rw [hAm, hAm]
    refine mul_left_cancel₀ (pow_ne_zero h hl) ?_
    rw [Am_scale S hM m hl]
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  have hwt : ∀ i, ∀ m ∈ (T i).support, wt d m = k * h + d i := by
    intro i m hm
    rw [← ComplexParking.WBez.wt_eq]
    have h1 : (T i).IsWeightedHomogeneous d (0 + (((k + 1) - 1) * h + d i)) := (isWeightedHomogeneous_C d a).mul (hwA (k + 1) i (by omega))
    have := h1 (MvPolynomial.mem_support_iff.mp hm)
    rwa [zero_add, Nat.add_sub_cancel] at this
  have h0L : ∀ i, C (ψ.coeff 0) * Ap 0 i = C (-(ψ.coeff 0 * en last i)) := fun i => pext fun s => by
    rw [map_mul, hAm, eval_C, eval_C, Am]; simp
  have hwL : ∀ i, ∀ m ∈ (L i).support, wt d m < k * h + d i := by
    intro i m hm
    have h1 : L i ∈ Fl (K := ℂ) d (k * h + d i - 1) := by
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => mem_Fl.mpr fun b hb => ?_)
      have hj := Finset.mem_range.mp hj
      have hdi := hdp i
      rcases Nat.eq_zero_or_pos j with h2 | h2
      · subst h2
        rw [h0L, MvPolynomial.mem_support_iff, coeff_C] at hb
        have : b = 0 := by by_contra h3; exact hb (if_neg (Ne.symm h3))
        rw [this, ComplexParking.WBez.wt_zero]; omega
      · have h3 : (C (ψ.coeff j) * Ap j i).IsWeightedHomogeneous d (0 + ((j - 1) * h + d i)) := (isWeightedHomogeneous_C d _).mul (hwA j i h2)
        have h4 := h3 (MvPolynomial.mem_support_iff.mp hb)
        rw [ComplexParking.WBez.wt_eq, zero_add] at h4
        rw [h4]
        have h5 : (j - 1) * h + h ≤ k * h := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
        have := S.h_pos; omega
    have := mem_Fl.mp h1 m hm
    have := hdp i; omega
  have hset : {s : Fin n → ℂ | ∀ i, eval s (T i) = eval s (L i)} = {s | Apsi last M0 M1 ψ s = 0} := by
    ext s
    simp only [Set.mem_setOf_eq]
    rw [_root_.funext_iff]
    exact forall_congr' fun i => by rw [← hTL, Pi.zero_apply, sub_eq_zero]
  obtain ⟨h1, h2⟩ := ComplexParking.WBez.wbez (K := ℂ) hdp (e := fun i => k * h + d i) (fun i => by have := hdp i; omega) T L hwt hwL (fun x hx => by
      refine ((proposition_zeros_one S hM).2 (k + 1) (by omega) x).mp (funext fun i => ?_)
      have := hx i
      simp only [T, map_mul, eval_C] at this
      rw [← hAm]; exact (mul_eq_zero.mp this).resolve_left ha)
    (fun x hx u hu => by
      have h3 : x ∈ {s | Apsi last M0 M1 ψ s = 0} := hset ▸ hx
      have h4 := hsimple x h3
      by_contra h5
      refine (((Matrix.isUnit_iff_isUnit_det _).mp h4).ne_zero) (exists_mulVec_eq_zero_iff.mp ⟨u, h5, funext fun i => ?_⟩)
      have := hu i
      rw [hPe] at this; exact this)
  rw [hset] at h1 h2
  refine ⟨h1, ?_, hsimple⟩
  rw [Finset.prod_div_distrib, eq_div_iff (Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (hdp i).ne')]
  exact_mod_cast h2

end Printed

end ComplexParking
