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
# Exponents from the Gram matrix of the simple roots

A support file for Example 10.8 (file `ExampleGalois.lean`). It has no statement of the paper. `exps` gives h and the degrees from the characteristic polynomial of a regular element, `six` states condition (6) of Theorem 10.1 in the exponents, and
`poly_I2`, `poly_H3`, `poly_H4` give the characteristic polynomial of a Coxeter element of the types I_2(m), H_3, H_4. The proofs are in the head of `ExampleGalois.lean`.
-/

open Module Matrix

namespace StrongParking.ExampleExponents

open ComplexParking ComplexParking.Galois
open ComplexParking.WellGen (IsRegEl regFor)

/-! ## Exponents from a characteristic polynomial -/
section general
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

theorem roots_of {ν μ : Fin n → ℂ} (h : ∏ i, (Polynomial.X - Polynomial.C (ν i)) = ∏ i, (Polynomial.X - Polynomial.C (μ i))) :
    Finset.univ.val.map ν = Finset.univ.val.map μ := by
  have e : ∀ ν : Fin n → ℂ, (∏ i, (Polynomial.X - Polynomial.C (ν i))).roots = Finset.univ.val.map ν := fun ν => by
    rw [← Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map ν), Multiset.map_map]; rfl
  rw [← e, h, e]

/-- If the characteristic polynomial of the regular element `c` has the roots `ζ_N^(e_i)`, and one `e_i` is 1, then `h = N` and the degrees are the numbers `e_i + 1`. -/
theorem exps (hW : IsCRG W) {h N : ℕ} (hD : IsDuality W h) {c : W} (hc : IsRegEl c (Galois.ze h)⁻¹) {e : Fin n → ℕ} (hN : 0 < N) (he : ∀ i, e i < N) {i0 : Fin n} (h1 : e i0 = 1)
    (hp : (mat c).charpoly = ∏ i, (Polynomial.X - Polynomial.C (Galois.ze N ^ e i))) :
    h = N ∧ ∀ d, IsDegrees W d → (∀ i, 0 < d i ∧ d i ≤ N) ∧ Finset.univ.val.map (fun i => d i - 1) = Finset.univ.val.map e := by
  have hI := hW.toIsFinIrr
  have hh := duality_pos hI hD
  have hz := ze_prim hh
  have hz' := ze_prim hN
  have hc' := (regFor hW c _).mpr hc
  obtain ⟨f, d0, θ, ds, hf, hθ, h0⟩ := id hD
  obtain ⟨J, hJ⟩ := diag_form hI.finite hf hθ (hz.ne_zero hh.ne') hc'
  have key := roots_of ((charpoly_diag hJ).symm.trans hp)
  have hNh : N ∣ h := by
    have : Galois.ze N ∈ Finset.univ.val.map fun i => Galois.ze h ^ (d0 i - 1) := by
      rw [key]; exact Multiset.mem_map.mpr ⟨i0, Finset.mem_val.mpr (Finset.mem_univ i0), by rw [h1, pow_one]⟩
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp this
    exact hz'.dvd_of_pow_eq_one h (by rw [← hi, ← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow])
  have hhN : h ∣ N := by
    have h2 := (isEig_iff_root c _).mp (eig_of_reg hI hc')
    rw [hp, Polynomial.IsRoot.def, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h2
    obtain ⟨i, -, hi⟩ := h2
    have h3 : (Galois.ze h)⁻¹ = Galois.ze N ^ e i := sub_eq_zero.mp (by simpa using hi)
    refine hz.dvd_of_pow_eq_one N (inv_injective ?_)
    rw [← inv_pow, h3, ← pow_mul, mul_comm, pow_mul, hz'.pow_eq_one, one_pow, inv_one]
  obtain rfl := Nat.dvd_antisymm hhN hNh
  refine ⟨rfl, fun d hd => ?_⟩
  obtain ⟨σ, hσ⟩ := degrees_perm hW ⟨f, hf⟩ hd
  have hd0 : ∀ i, 0 < d0 i := deg_pos hI.finite hf hθ
  refine ⟨fun i => ?_, ?_⟩
  · rw [hσ]; exact ⟨hd0 _, by have := h0 (σ i); omega⟩
  have hinj : Set.InjOn (fun a : ℕ => Galois.ze h ^ a) {a | a < h} := fun a ha b hb H => hz.pow_inj ha hb H
  have hl := hinj.leftInvOn_invFunOn
  have h4 := congrArg (Multiset.map (Function.invFunOn (fun a : ℕ => Galois.ze h ^ a) {a | a < h})) key
  rw [Multiset.map_map, Multiset.map_map] at h4
  have h5 : Finset.univ.val.map (fun i => d0 i - 1) = Finset.univ.val.map e := by
    refine Eq.trans (Multiset.map_congr rfl fun i _ => ?_) (h4.trans (Multiset.map_congr rfl fun i _ => ?_))
    · exact (hl (show d0 i - 1 < h by have := h0 i; have := hd0 i; omega)).symm
    · exact hl (he i)
  calc Finset.univ.val.map (fun i => d i - 1) = Finset.univ.val.map ((fun i => d0 i - 1) ∘ σ) := Multiset.map_congr rfl fun i _ => by simp [hσ]
    _ = (Finset.univ.val.map σ).map (fun i => d0 i - 1) := (Multiset.map_map _ _ _).symm
    _ = _ := by rw [Multiset.map_univ_val_equiv, h5]

/-- Condition (6) of Theorem 10.1 in the exponents. -/
theorem six (hW : IsCRG W) {N : ℕ} (hD : IsDuality W N) {e : Fin n → ℕ}
    (H : ∀ d, IsDegrees W d → (∀ i, 0 < d i ∧ d i ≤ N) ∧ Finset.univ.val.map (fun i => d i - 1) = Finset.univ.val.map e) {ds : Fin n → ℕ} (hds : IsCodegrees W ds) (u : ℤ) :
    (∃ i, u ≡ (ds i : ℤ) + 1 [ZMOD (N : ℤ)]) ↔ ∃ i, -u ≡ (e i : ℤ) [ZMOD (N : ℤ)] := by
  obtain ⟨⟨d, hd⟩, -⟩ := exists_degrees hW
  obtain ⟨σ, hσ⟩ := (duality_iff_lists hW hd hds).mp hD
  obtain ⟨hp, hm⟩ := H d hd
  have h1 : (∃ i, -u ≡ (e i : ℤ) [ZMOD (N : ℤ)]) ↔ ∃ i, -u ≡ ((d i - 1 : ℕ) : ℤ) [ZMOD (N : ℤ)] := by
    have a : ∀ g : Fin n → ℕ, (∃ i, -u ≡ (g i : ℤ) [ZMOD (N : ℤ)]) ↔ ∃ x ∈ Finset.univ.val.map g, -u ≡ (x : ℤ) [ZMOD (N : ℤ)] := fun g => by simp
    rw [a, a, hm]
  rw [h1]
  have h2 : ∀ i, (u ≡ (ds (σ i) : ℤ) + 1 [ZMOD (N : ℤ)]) ↔ -u ≡ ((d i - 1 : ℕ) : ℤ) [ZMOD (N : ℤ)] := fun i => by
    have h3 := hσ i; have h4 := (hp i).1
    have h5 : ((d i - 1 : ℕ) : ℤ) = (N : ℤ) - (ds (σ i) + 1) := by push_cast [← h3]; omega
    rw [h5, Int.modEq_iff_dvd, Int.modEq_iff_dvd]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨1 - k, by linear_combination -hk⟩
    · rintro ⟨k, hk⟩; exact ⟨1 - k, by linear_combination -hk⟩
  constructor
  · rintro ⟨i, hi⟩; exact ⟨σ.symm i, (h2 _).mp (by rwa [σ.apply_symm_apply])⟩
  · rintro ⟨i, hi⟩; exact ⟨σ i, (h2 i).mpr hi⟩

/-- the six conditions of Theorem 10.1 and one more -/
theorem seven (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {ds : Fin n → ℕ} (hds : IsCodegrees W ds) {c : W} (hc : IsRegEl c (Galois.ze h)⁻¹) (m : ℕ) {u : ℤ}
    (hu : IsCoprime u (((m + 1) * h : ℕ) : ℤ)) {P : Prop} (hP : (∃ i, u ≡ (ds i : ℤ) + 1 [ZMOD (h : ℤ)]) ↔ P) :
    List.TFAE [BijAll h m c (om (m + 1) h ^ u), InjSome h m c (om (m + 1) h ^ u), IsEig c ((om (m + 1) h ^ u) ^ (m + 1))⁻¹, IsConj (c ^ u) c, FixesQW W h u,
      ∃ i, u ≡ (ds i : ℤ) + 1 [ZMOD (h : ℤ)], P] := by
  have H := StrongParking.roots_main hW hD hds hc m hu
  tfae_have 1 ↔ 2 := H.out 1 2
  tfae_have 1 ↔ 3 := H.out 1 3
  tfae_have 1 ↔ 4 := H.out 1 4
  tfae_have 1 ↔ 5 := H.out 1 5
  tfae_have 1 ↔ 6 := H.out 1 6
  tfae_have 6 ↔ 7 := hP
  tfae_finish
end general

/-! ## The characteristic polynomial of a Coxeter element from the Gram matrix -/
section real
open NCL (ac cmat)
variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {α : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {s : Fin n → W}

/-- the matrix with the columns `α_j` -/
noncomputable def Pm (α : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun k j => ac α j k

/-- the Gram matrix of the simple roots -/
noncomputable def gr (α : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (i j : Fin n) : ℂ := ac α i ⬝ᵥ ac α j

/-- the matrix of `s_i` in the basis of the simple roots -/
noncomputable def Rm (α : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (i : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun k j => (if k = j then 1 else 0) - if k = i then 2 * gr α i j else 0

theorem Pm_unit : IsUnit (Pm α) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h
  obtain ⟨v, hv, h1⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  refine hv (NCL.ac_li α ?_)
  rw [← h1]
  funext k
  simp [Pm, mulVec, dotProduct, mul_comm]

theorem Rm_conj (hs : NCL.Sys W α s) (i : Fin n) : cmat (s i).1 * Pm α = Pm α * Rm α i := by
  ext k j
  have h := congrFun (hs.capply i (ac α j)) k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Eq.trans h ?_
  simp only [Rm, Pm, gr, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem charpoly_conj {A B P : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P) (h : A * P = P * B) : A.charpoly = B.charpoly := by
  obtain ⟨P, rfl⟩ := hP
  have h1 := Matrix.charpoly_units_conj P B
  rw [← h, mul_assoc] at h1
  rwa [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit), mul_one] at h1

theorem charpoly_of_eval {A : Matrix (Fin n) (Fin n) ℂ} {ν : Fin n → ℂ} (h : ∀ x, (Matrix.scalar (Fin n) x - A).det = ∏ i, (x - ν i)) :
    A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (ν i)) :=
  Polynomial.funext fun x => by rw [Matrix.eval_charpoly, h, Polynomial.eval_prod]; simp

theorem ac_sym (i j : Fin n) : gr α i j = gr α j i := dotProduct_comm _ _

theorem ac_self (hs : NCL.Sys W α s) (i : Fin n) : gr α i i = 1 := by rw [gr, NCL.ac_dot, real_inner_self_eq_norm_sq, hs.unit]; simp

theorem ac_ne (hs : NCL.Sys W α s) {i j : Fin n} (hij : i ≠ j) {m : ℕ} (hm : orderOf (s i * s j) = m) : gr α i j = -((Real.cos (Real.pi / m) : ℝ) : ℂ) := by
  rw [gr, NCL.ac_dot, hs.gram i j hij, hm]; push_cast; rfl

theorem isCoxeter (hs : NCL.Sys W α s) : NCCount.IsCoxeterElt W (List.ofFn s).prod := by
  unfold NCCount.IsCoxeterElt
  rw [finrank_euclideanSpace_fin]
  exact ⟨α, s, hs.unit, hs.refl, hs.gram, hs.gen, rfl⟩
end real

/-! ## Roots of unity -/
theorem ze_cos (N : ℕ) : Galois.ze N + (Galois.ze N)⁻¹ = ((2 * Real.cos (2 * Real.pi / N) : ℝ) : ℂ) := by
  rw [Galois.ze, ← Complex.exp_neg]; push_cast
  rw [Complex.two_cos]
  congr 2 <;> ring

theorem ze_pow {N a b : ℕ} (hN : N = a * b) (ha : 0 < a) : Galois.ze N ^ a = Galois.ze b := by
  subst hN
  rw [Galois.ze, Galois.ze, ← Complex.exp_nat_mul]
  congr 1
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · have : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    push_cast; field_simp

/-- the golden ratio in `ℂ` -/
noncomputable def ph : ℂ := (Real.goldenRatio : ℂ)

theorem ph_sq : ph ^ 2 = ph + 1 := by rw [ph]; exact_mod_cast Real.goldenRatio_sq

theorem cos5 : ((Real.cos (Real.pi / (5 : ℕ)) : ℝ) : ℂ) = ph / 2 := by
  have h : Real.cos (Real.pi / (5 : ℕ)) = Real.goldenRatio / 2 := by push_cast; rw [Real.cos_pi_div_five]; simp only [Real.goldenRatio]; ring
  rw [h, ph]; push_cast; rfl

theorem cos3 : ((Real.cos (Real.pi / (3 : ℕ)) : ℝ) : ℂ) = 1 / 2 := by push_cast; rw [← Complex.ofReal_ofNat 3, ← Complex.ofReal_div, ← Complex.ofReal_cos, Real.cos_pi_div_three]; push_cast; ring

theorem cos2 : ((Real.cos (Real.pi / (2 : ℕ)) : ℝ) : ℂ) = 0 := by push_cast; rw [Complex.cos_pi_div_two]

theorem ze10 : Galois.ze 10 + (Galois.ze 10)⁻¹ = ph := by
  rw [ze_cos, show 2 * Real.pi / (10 : ℕ) = Real.pi / (5 : ℕ) by push_cast; ring, Complex.ofReal_mul, cos5]; push_cast; ring

theorem ze6 : Galois.ze 6 + (Galois.ze 6)⁻¹ = 1 := by
  rw [ze_cos, show 2 * Real.pi / (6 : ℕ) = Real.pi / (3 : ℕ) by push_cast; ring, Complex.ofReal_mul, cos3]; push_cast; ring

theorem ze_ne {N : ℕ} : Galois.ze N ≠ 0 := Complex.exp_ne_zero _

theorem inv_pow_of {N a b : ℕ} (hN : 0 < N) (h : a + b = N) : Galois.ze N ^ a = (Galois.ze N ^ b)⁻¹ := by
  exact eq_inv_of_mul_eq_one_left (by rw [← pow_add, h, (ze_prim hN).pow_eq_one])

/-! ## The three types -/
open NCL (ac cmat) in
theorem poly_I2 {W : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))} {α : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))} {s : Fin 2 → W} (hs : NCL.Sys W α s)
    {m : ℕ} (hm : 3 ≤ m) (h01 : orderOf (s 0 * s 1) = m) :
    (cmat (List.ofFn s).prod.1).charpoly = ∏ i, (Polynomial.X - Polynomial.C (Galois.ze m ^ (![1, m - 1] i))) := by
  set p : ℂ := 2 * ((Real.cos (Real.pi / m) : ℝ) : ℂ) with hp
  have g01 : gr α 0 1 = -(p / 2) := by rw [ac_ne hs (by decide) h01, hp]; ring
  have r0 : Rm α 0 = !![-1, p; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Rm, ac_self hs, g01] <;> ring
  have r1 : Rm α 1 = !![1, 0; p, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Rm, ac_self hs, ac_sym 1 0, g01] <;> ring
  have hc : cmat (List.ofFn s).prod.1 * Pm α = Pm α * (Rm α 0 * Rm α 1) := by
    rw [show (List.ofFn s).prod = s 0 * s 1 by simp [List.ofFn_succ], NCL.cmat_mul, mul_assoc, Rm_conj hs, ← mul_assoc, Rm_conj hs, mul_assoc]
  rw [charpoly_conj Pm_unit hc]
  refine charpoly_of_eval fun x => ?_
  have hz := ze_cos m
  have hq : ((2 * Real.cos (2 * Real.pi / m) : ℝ) : ℂ) = p ^ 2 - 2 := by
    rw [show 2 * Real.pi / m = 2 * (Real.pi / m) by ring, Real.cos_two_mul, hp]; push_cast; ring
  rw [hq] at hz
  have h1 : Galois.ze m ^ (m - 1) = (Galois.ze m)⁻¹ := by rw [inv_pow_of (b := 1) (by omega) (by omega), pow_one]
  have h2 := mul_inv_cancel₀ (ze_ne (N := m))
  rw [r0, r1, det_fin_two, Fin.prod_univ_two]
  simp [h1]
  linear_combination x * hz - h2

open NCL (ac cmat) in
theorem poly_H3 {W : Subgroup (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))} {α : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))} {s : Fin 3 → W} (hs : NCL.Sys W α s)
    (h01 : orderOf (s 0 * s 1) = 5) (h12 : orderOf (s 1 * s 2) = 3) (h02 : orderOf (s 0 * s 2) = 2) :
    (cmat (List.ofFn s).prod.1).charpoly = ∏ i, (Polynomial.X - Polynomial.C (Galois.ze 10 ^ (![1, 5, 9] i))) := by
  have g01 : gr α 0 1 = -(ph / 2) := by rw [ac_ne hs (by decide) h01, cos5]
  have g12 : gr α 1 2 = -(1 / 2) := by rw [ac_ne hs (by decide) h12, cos3]
  have g02 : gr α 0 2 = 0 := by rw [ac_ne hs (by decide) h02, cos2, neg_zero]
  have r0 : Rm α 0 = !![-1, ph, 0; 0, 1, 0; 0, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Rm, ac_self hs, g01, g02] <;> ring
  have r1 : Rm α 1 = !![1, 0, 0; ph, -1, 1; 0, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Rm, ac_self hs, ac_sym 1 0, g01, g12] <;> ring
  have r2 : Rm α 2 = !![1, 0, 0; 0, 1, 0; 0, 1, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Rm, ac_self hs, ac_sym 2 0, ac_sym 2 1, g02, g12] <;> ring
  have hc : cmat (List.ofFn s).prod.1 * Pm α = Pm α * (Rm α 0 * (Rm α 1 * Rm α 2)) := by
    rw [show (List.ofFn s).prod = s 0 * (s 1 * s 2) by simp [List.ofFn_succ], NCL.cmat_mul, NCL.cmat_mul, mul_assoc, mul_assoc, Rm_conj hs, ← mul_assoc (cmat (s 1).1), Rm_conj hs, mul_assoc, ← mul_assoc, Rm_conj hs, mul_assoc]
  rw [charpoly_conj Pm_unit hc]
  refine charpoly_of_eval fun x => ?_
  have hz := ze10
  have h1 : Galois.ze 10 ^ 9 = (Galois.ze 10)⁻¹ := by rw [inv_pow_of (b := 1) (by omega) (by omega), pow_one]
  have h5 : Galois.ze 10 ^ 5 = -1 := by
    rw [ze_pow (N := 10) (a := 5) (b := 2) rfl (by norm_num), Galois.ze, show (2 * Real.pi * Complex.I / ((2 : ℕ) : ℂ) : ℂ) = Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
  have h2 := mul_inv_cancel₀ (ze_ne (N := 10))
  rw [r0, r1, r2, det_fin_three, Fin.prod_univ_three]
  simp [h1, h5]
  linear_combination (x + 1) * x * hz - (x + 1) * h2 - (x ^ 2 + x) * ph_sq

open NCL (ac cmat) in
theorem poly_H4 {W : Subgroup (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))} {α : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4))} {s : Fin 4 → W} (hs : NCL.Sys W α s)
    (h01 : orderOf (s 0 * s 1) = 5) (h12 : orderOf (s 1 * s 2) = 3) (h23 : orderOf (s 2 * s 3) = 3) (h02 : orderOf (s 0 * s 2) = 2) (h03 : orderOf (s 0 * s 3) = 2) (h13 : orderOf (s 1 * s 3) = 2) :
    (cmat (List.ofFn s).prod.1).charpoly = ∏ i, (Polynomial.X - Polynomial.C (Galois.ze 30 ^ (![1, 11, 19, 29] i))) := by
  have g01 : gr α 0 1 = -(ph / 2) := by rw [ac_ne hs (by decide) h01, cos5]
  have g12 : gr α 1 2 = -(1 / 2) := by rw [ac_ne hs (by decide) h12, cos3]
  have g23 : gr α 2 3 = -(1 / 2) := by rw [ac_ne hs (by decide) h23, cos3]
  have g02 : gr α 0 2 = 0 := by rw [ac_ne hs (by decide) h02, cos2, neg_zero]
  have g03 : gr α 0 3 = 0 := by rw [ac_ne hs (by decide) h03, cos2, neg_zero]
  have g13 : gr α 1 3 = 0 := by rw [ac_ne hs (by decide) h13, cos2, neg_zero]
  have r0 : Rm α 0 = !![-1, ph, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Rm, ac_self hs, g01, g02, g03] <;> ring
  have r1 : Rm α 1 = !![1, 0, 0, 0; ph, -1, 1, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Rm, ac_self hs, ac_sym 1 0, g01, g12, g13] <;> ring
  have r2 : Rm α 2 = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 1, -1, 1; 0, 0, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Rm, ac_self hs, ac_sym 2 0, ac_sym 2 1, g02, g12, g23] <;> ring
  have r3 : Rm α 3 = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 1, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Rm, ac_self hs, ac_sym 3 0, ac_sym 3 1, ac_sym 3 2, g03, g13, g23] <;> ring
  have hc : cmat (List.ofFn s).prod.1 * Pm α = Pm α * (Rm α 0 * (Rm α 1 * (Rm α 2 * Rm α 3))) := by
    rw [show (List.ofFn s).prod = s 0 * (s 1 * (s 2 * s 3)) by simp [List.ofFn_succ], NCL.cmat_mul, NCL.cmat_mul, NCL.cmat_mul, mul_assoc, mul_assoc, mul_assoc, Rm_conj hs, ← mul_assoc (cmat (s 2).1),
      Rm_conj hs, mul_assoc, ← mul_assoc (cmat (s 1).1), Rm_conj hs, mul_assoc, ← mul_assoc, Rm_conj hs, mul_assoc]
  rw [charpoly_conj Pm_unit hc]
  have hR : Rm α 0 * (Rm α 1 * (Rm α 2 * Rm α 3)) = !![ph ^ 2 - 1, 0, 0, -ph; ph, 0, 0, -1; 0, 1, 0, -1; 0, 0, 1, -1] := by
    rw [r0, r1, r2, r3]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  rw [hR]
  refine charpoly_of_eval fun x => ?_
  have h3 := ze10; have h5 := ze6
  rw [← ze_pow (N := 30) (a := 3) (b := 10) rfl (by norm_num)] at h3
  rw [← ze_pow (N := 30) (a := 5) (b := 6) rfl (by norm_num)] at h5
  have e29 : Galois.ze 30 ^ 29 = (Galois.ze 30)⁻¹ := by rw [inv_pow_of (b := 1) (by omega) (by omega), pow_one]
  have e19 : Galois.ze 30 ^ 19 = (Galois.ze 30)⁻¹ ^ 11 := by rw [inv_pow_of (b := 11) (by omega) (by omega), inv_pow]
  have h2 := mul_inv_cancel₀ (ze_ne (N := 30))
  rw [← inv_pow] at h3 h5
  rw [Fin.prod_univ_four]
  simp only [Matrix.cons_val, pow_one, e29, e19]
  generalize Galois.ze 30 = z at *
  generalize z⁻¹ = y at *
  have k : ∀ j : ℕ, z ^ j * y ^ j = 1 := fun j => by rw [← mul_pow, h2, one_pow]
  have h6 : z ^ 6 + y ^ 6 = ph - 1 := by linear_combination (z ^ 3 + y ^ 3 + ph) * h3 - 2 * k 3 + ph_sq
  have s1 : z + y + (z ^ 11 + y ^ 11) = ph - 1 := by
    linear_combination (z ^ 5 + y ^ 5) * h6 + (ph - 1) * h5 - (z + y) * k 5
  have h12 : z ^ 12 + y ^ 12 = -ph := by linear_combination (z ^ 6 + y ^ 6 + ph - 1) * h6 - 2 * k 6 + ph_sq
  have h10 : z ^ 10 + y ^ 10 = -1 := by linear_combination (z ^ 5 + y ^ 5 + 1) * h5 - 2 * k 5
  have s2 : (z + y) * (z ^ 11 + y ^ 11) = -ph - 1 := by linear_combination h12 + h10 + (z ^ 10 + y ^ 10) * h2
  have k1 := h2
  have k11 := k 11
  have e : (x - z) * (x - z ^ 11) * (x - y ^ 11) * (x - y) = x ^ 4 - (ph - 1) * x ^ 3 + (1 - ph) * x ^ 2 - (ph - 1) * x + 1 := by
    have a1 : (x - z) * (x - y) = x ^ 2 - (z + y) * x + 1 := by linear_combination k1
    have a2 : (x - z ^ 11) * (x - y ^ 11) = x ^ 2 - (z ^ 11 + y ^ 11) * x + 1 := by linear_combination k11
    calc _ = ((x - z) * (x - y)) * ((x - z ^ 11) * (x - y ^ 11)) := by ring
      _ = _ := by rw [a1, a2]; linear_combination (-(x ^ 3 + x)) * s1 + x ^ 2 * s2
  rw [e]
  have d : (Matrix.scalar (Fin 4) x - !![ph ^ 2 - 1, 0, 0, -ph; ph, 0, 0, -1; 0, 1, 0, -1; 0, 0, 1, -1]).det = (x - (ph ^ 2 - 1)) * (x ^ 3 + x ^ 2 + x + 1) + ph ^ 2 := by
    rw [det_succ_row_zero, Fin.sum_univ_four]
    simp [det_fin_three, Fin.succAbove]
    ring
  rw [d]
  linear_combination (-(x ^ 3 + x ^ 2 + x)) * ph_sq

end StrongParking.ExampleExponents
