/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Strong.HigherLevels

/-! # Polynomials on lines and planes of `ℂ³` -/

@[expose] public section

namespace StrongParking.RankThree

open MvPolynomial Matrix Module

variable {n : ℕ}

abbrev V3 := Fin 3 → ℂ
abbrev S3 := MvPolynomial (Fin 3) ℂ

/-- restriction to the line `p + t u` -/
noncomputable def line (p u : Fin n → ℂ) (Q : MvPolynomial (Fin n) ℂ) : Polynomial ℂ :=
  aeval (fun k => Polynomial.C (p k) + Polynomial.C (u k) * Polynomial.X) Q

theorem eval_line (p u : Fin n → ℂ) (Q : MvPolynomial (Fin n) ℂ) (t : ℂ) : (line p u Q).eval t = eval (p + t • u) Q := by
  have : ((Polynomial.evalRingHom t).comp (aeval (fun k => Polynomial.C (p k) + Polynomial.C (u k) * Polynomial.X) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] _).toRingHom) = eval (p + t • u) := by
    ext s
    · simp
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  exact congrArg (fun φ : MvPolynomial (Fin n) ℂ →+* ℂ => φ Q) this

theorem line_add (p u : Fin n → ℂ) (Q R : MvPolynomial (Fin n) ℂ) : line p u (Q + R) = line p u Q + line p u R := map_add _ _ _
theorem line_mul (p u : Fin n → ℂ) (Q R : MvPolynomial (Fin n) ℂ) : line p u (Q * R) = line p u Q * line p u R := map_mul _ _ _
theorem line_C (p u : Fin n → ℂ) (c : ℂ) : line p u (C c) = Polynomial.C c := by simp [line]

theorem line_der (p u : Fin n → ℂ) (Q : MvPolynomial (Fin n) ℂ) (t : ℂ) : (line p u Q).derivative.eval t = ∑ k, eval (p + t • u) (pderiv k Q) * u k := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [line_C]
  | add f g hf hg => rw [line_add, Polynomial.derivative_add, Polynomial.eval_add, hf, hg, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by rw [map_add, map_add]; ring
  | mul_X f i hf =>
    rw [line_mul, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, hf, eval_line, eval_line]
    have h1 : (line p u (X i)).derivative.eval t = u i := by simp [line]
    rw [h1, Finset.sum_mul]
    have h2 : eval (p + t • u) f * u i = ∑ k, eval (p + t • u) f * eval (p + t • u) (pderiv k (X i)) * u k := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; rw [pderiv_X_of_ne hk.symm]; simp
      · simp
    rw [h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [pderiv_mul, map_add, map_mul, map_mul]; ring

theorem hsc {Q : MvPolynomial (Fin n) ℂ} {N : ℕ} (hQ : Q.IsHomogeneous N) (t : ℂ) (x : Fin n → ℂ) : eval (t • x) Q = t ^ N * eval x Q := NCL.Dat.hom_eval hQ t x

/-- a polynomial function in one variable that is constant off `0` is constant -/
theorem poly_zero {a : Polynomial ℂ} (h : ∀ t : ℂ, t ≠ 0 → a.eval t = 0) : a = 0 := by
  by_contra h0
  have h1 : ({0}ᶜ : Set ℂ) ⊆ {t | a.IsRoot t} := fun t ht => h t ht
  exact (Set.Finite.infinite_compl (Set.finite_singleton (0 : ℂ))) ((Polynomial.finite_setOfPred_isRoot h0).subset h1)

/-- the restriction of a homogeneous polynomial to a line has no larger degree -/
theorem line_coeff {Q : MvPolynomial (Fin n) ℂ} {N : ℕ} (hQ : Q.IsHomogeneous N) (p u : Fin n → ℂ) :
    (∀ k, N < k → (line p u Q).coeff k = 0) ∧ (line p u Q).coeff N = eval u Q := by
  set a := line p u Q
  set b := line u p Q
  have h1 : Polynomial.X ^ b.natDegree * a = Polynomial.X ^ N * b.reverse := by
    refine sub_eq_zero.mp (poly_zero fun t ht => ?_)
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
    have h2 : a.eval t = t ^ N * b.eval t⁻¹ := by
      have h9 : t • (u + t⁻¹ • p) = p + t • u := by rw [smul_add, smul_smul, mul_inv_cancel₀ ht, one_smul, add_comm]
      rw [eval_line, eval_line, ← hsc hQ, h9]
    have h3 : b.reverse.eval t = t ^ b.natDegree * b.eval t⁻¹ := by
      letI h4 : Invertible (t⁻¹) := invertibleOfNonzero (inv_ne_zero ht)
      have h5 := Polynomial.eval₂_reverse_mul_pow (RingHom.id ℂ) t⁻¹ b
      rw [invOf_eq_inv, inv_inv] at h5
      change b.reverse.eval t * _ = b.eval _ at h5
      rw [← h5, inv_pow]; field_simp
    rw [h2, h3]; ring
  have h6 : ∀ k, a.coeff k = (Polynomial.X ^ N * b.reverse).coeff (k + b.natDegree) := fun k => by rw [← h1, Polynomial.coeff_X_pow_mul]
  constructor
  · intro k hk
    rw [h6, show k + b.natDegree = (k + b.natDegree - N) + N by omega, Polynomial.coeff_X_pow_mul]
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    have := Polynomial.reverse_natDegree_le b; omega
  · rw [h6, add_comm, Polynomial.coeff_X_pow_mul]
    have : b.reverse.coeff b.natDegree = b.coeff 0 := by rw [Polynomial.coeff_reverse, Polynomial.revAt_le le_rfl, Nat.sub_self]
    rw [this, Polynomial.coeff_zero_eq_eval_zero, eval_line]; simp

/-- a form of positive degree has a zero on each plane -/
theorem plane_zero {Q : MvPolynomial (Fin n) ℂ} {N : ℕ} (hN : 0 < N) (hQ : Q.IsHomogeneous N) (p u : Fin n → ℂ) :
    eval u Q = 0 ∨ ∃ t : ℂ, eval (p + t • u) Q = 0 := by
  by_cases h : eval u Q = 0
  · exact Or.inl h
  right
  have h1 : (line p u Q).degree ≠ 0 := fun h0 => by
    have h2 := Polynomial.eq_C_of_degree_le_zero h0.le
    have h3 := (line_coeff hQ p u).2
    rw [h2, Polynomial.coeff_C, ite_eq_right (by omega)] at h3
    exact h h3.symm
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root _ h1
  exact ⟨t, by rw [← eval_line]; exact ht⟩

/-- divisibility from a substitution -/
theorem mem_gen (I : Ideal (MvPolynomial (Fin n) ℂ)) {m : ℕ} (φ ψ : Fin m → MvPolynomial (Fin n) ℂ) (h : ∀ k, φ k - ψ k ∈ I) (Q : MvPolynomial (Fin m) ℂ) :
    aeval φ Q - aeval ψ Q ∈ I := by
  rw [← Ideal.Quotient.eq]
  have : ((Ideal.Quotient.mkₐ ℂ I).comp (aeval φ)) = (Ideal.Quotient.mkₐ ℂ I).comp (aeval ψ) := by
    ext k; simp only [AlgHom.comp_apply, aeval_X]; exact Ideal.Quotient.eq.mpr (h k)
  exact congrArg (fun χ : MvPolynomial (Fin m) ℂ →ₐ[ℂ] _ => χ Q) this

/-- linear form -/
noncomputable def lin (ν : Fin n → ℂ) : MvPolynomial (Fin n) ℂ := ∑ k, C (ν k) * X k

theorem eval_lin (ν x : Fin n → ℂ) : eval x (lin ν) = ν ⬝ᵥ x := by simp [lin, dotProduct]

theorem lin_hom (ν : Fin n → ℂ) : (lin ν).IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun k _ => by
  rw [← zero_add 1]; exact (isHomogeneous_C _ _).mul (isHomogeneous_X _ _)

theorem lin_dvd {ν : Fin n → ℂ} (hν : ν ≠ 0) {Q : MvPolynomial (Fin n) ℂ} : lin ν ∣ Q ↔ ∀ x, ν ⬝ᵥ x = 0 → eval x Q = 0 := by
  constructor
  · rintro ⟨R, rfl⟩ x hx; rw [map_mul, eval_lin, hx, zero_mul]
  intro h
  obtain ⟨m, hm⟩ : ∃ m : Fin n → ℂ, ν ⬝ᵥ m = 1 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hν
    exact ⟨Pi.single k (ν k)⁻¹, by rw [dotProduct_single]; exact mul_inv_cancel₀ hk⟩
  have h1 : aeval (fun k => X k - lin ν * C (m k)) Q = 0 := MvPolynomial.funext fun x => by
    rw [NCL.eval_aeval, map_zero]
    refine h _ ?_
    have : (fun j => eval x (X j - lin ν * C (m j))) = x - (ν ⬝ᵥ x) • m := by funext k; simp [eval_lin]
    rw [this, dotProduct_sub, dotProduct_smul, hm]; simp
  have h2 := mem_gen (Ideal.span {lin ν}) X (fun k => X k - lin ν * C (m k)) (fun k => by
    rw [sub_sub_cancel]; exact Ideal.mem_span_singleton.mpr (Dvd.intro _ rfl)) Q
  rw [h1, sub_zero, aeval_X_left_apply] at h2
  exact Ideal.mem_span_singleton.mp h2

theorem lin_prime {ν : Fin n → ℂ} (hν : ν ≠ 0) : Prime (lin ν) := by
  refine ⟨fun h => ?_, fun h => ?_, fun a b h => ?_⟩
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp hν
    have := eval_lin ν (Pi.single k 1); rw [h, map_zero, dotProduct_single, mul_one] at this; exact hk this.symm
  · obtain ⟨R, hR⟩ := h.exists_right_inv
    have := congrArg (eval (0 : Fin n → ℂ)) hR
    rw [map_mul, eval_lin, dotProduct_zero, zero_mul, map_one] at this; exact zero_ne_one this
  · -- restriction to the hyperplane is a polynomial ring
    by_contra hcon
    push Not at hcon
    obtain ⟨ha, hb⟩ := hcon
    rw [lin_dvd hν] at ha hb
    push Not at ha hb
    obtain ⟨x, hx, hxa⟩ := ha
    obtain ⟨y, hy, hyb⟩ := hb
    have h1 : line x (y - x) a * line x (y - x) b = 0 := Polynomial.funext fun t => by
      rw [← line_mul, eval_line, Polynomial.eval_zero]
      refine (lin_dvd hν).mp h _ ?_
      rw [dotProduct_add, dotProduct_smul, dotProduct_sub, hx, hy]; simp
    rcases mul_eq_zero.mp h1 with h2 | h2
    · have := congrArg (Polynomial.eval 0) h2; rw [eval_line] at this; simp at this; exact hxa this
    · have := congrArg (Polynomial.eval 1) h2; rw [eval_line] at this; simp at this; exact hyb this

/-- a least common multiple of linear forms -/
theorem exists_lcm {ι : Type} (T : Finset ι) (ν : ι → Fin n → ℂ) (hν : ∀ i, ν i ≠ 0) : ∃ φ : MvPolynomial (Fin n) ℂ, ∀ Q, φ ∣ Q ↔ ∀ i ∈ T, lin (ν i) ∣ Q := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert i T hi ih =>
    obtain ⟨φ, hφ⟩ := ih
    by_cases h : lin (ν i) ∣ φ
    · refine ⟨φ, fun Q => ⟨fun hQ k hk => ?_, fun hQ => (hφ Q).mpr fun k hk => hQ k (Finset.mem_insert_of_mem hk)⟩⟩
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact h.trans hQ
      · exact (hφ Q).mp hQ k hk
    · refine ⟨φ * lin (ν i), fun Q => ⟨fun hQ k hk => ?_, fun hQ => ?_⟩⟩
      · rcases Finset.mem_insert.mp hk with rfl | hk
        · exact (Dvd.intro_left _ rfl).trans hQ
        · exact (hφ Q).mp ((Dvd.intro _ rfl).trans hQ) k hk
      · obtain ⟨R, rfl⟩ := (hφ Q).mpr fun k hk => hQ k (Finset.mem_insert_of_mem hk)
        exact mul_dvd_mul_left φ (((lin_prime (hν i)).dvd_or_dvd (hQ i (Finset.mem_insert_self _ _))).resolve_left h)

end StrongParking.RankThree
