/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Strong.EverySystem
public import Library.Sieving.CyclicSieving

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Lemma 5.5 of the paper The Strong Parking Conjecture for reflection groups.

Objects. R = C[X_1, ..., X_n]. A polynomial x is regular modulo an ideal I if x*m in I implies m in I. For an ideal I with finite-dimensional quotient, dm(I) is the complex dimension of R/I. For weights b_1, ..., b_n >= 1 the weight of a monomial with the exponents m is the sum of b_i*m_i. The multiplicity of a point z for the ideal I is the dimension of the localization of R/I at the classes of the polynomials that are not 0 at z.

Part A, regular elements and powers. NZ.of_pow: if x^a is regular modulo I (a >= 1) and x*m is in I, then x^a*m is in I, so m is in I. NZ.pow: a product of regular elements is regular. NZ.root: let x be regular modulo I and let y be regular modulo I + (x^a), a >= 1. If y*m = i + x*r with i in I, then y*(x^(a-1)*m) = x^(a-1)*i + x^a*r is in I + (x^a), so x^(a-1)*m = i' + x^a*r' with i' in I. Then x^(a-1)*(m - x*r') = i' is in I, and m - x*r' is in I, as x^(a-1) is regular. So m is in I + (x), and y is regular modulo I + (x). By this, if a family of polynomials has the property that each member is regular modulo each set of the others, then a member that is a power x^a can be replaced by x (prd_root).

Part B, dimensions. Fd.mono: if I is in I' and R/I is finite-dimensional, then R/I' is a quotient of it and is finite-dimensional. For an ideal J and x with R/(J + (x)) finite-dimensional, the exact sequence R/(J+(x^a)) -> R/(J+(x^(a+1))) -> R/(J+(x)) -> 0, with the multiplication by x as the first map, gives dm(J+(x^a)) <= a*dm(J+(x)), and equality if x is regular modulo J (pow_dim). For a family T_1, ..., T_n and exponents a_i >= 1, a change of one member after the other gives dm(T_1^(a_1), ..., T_n^(a_n)) <= (product of the a_i)*dm(T_1, ..., T_n) (root_dim_le), and equality if the powers have the regularity property of Part A (root_dim).

Part C, substitution. Let Ph be the substitution X_i -> X_i^(b_i). R is a free module over the image of Ph with the basis X^r, 0 <= r_i < b_i. So dm(Ph(T_1), ..., Ph(T_n)) = (product of the b_i)*dm(T_1, ..., T_n), and one side is finite if and only if the other is (sub_dim).

Part D, leading forms. Let T_l be weighted homogeneous of weight D_l, and let T_l - Q_l have only monomials of weight less than D_l. If the quotient by the T_l is finite-dimensional, then so is the quotient by the Q_l, and dm(Q) <= dm(T) (lead_dim). Reason: choose monomials whose classes are a basis modulo the T_l. By induction on the weight each polynomial is a combination of these monomials modulo the Q_l: replace in a relation modulo the T_l each T_l by Q_l; the difference has smaller weight.

wbezout_dim. Let T_l be the part of Q_l of weight D_l, and let 0 be the only common zero of the T_l. Put P = product of the D_l, E = 2*P, a_l = E/D_l. The forms f_l = Ph(T_l)^(a_l) are homogeneous of the same degree E, and their only common zero is 0. So they are a regular sequence in each order (hsop_reg), and dm(f) = E^n (quot_finrank and deform_finrank). By root_dim, (product of the a_l)*dm(Ph(T)) = E^n. As (product of the a_l)*P = E^n, dm(Ph(T)) = P. By sub_dim, (product of the b_i)*dm(T) = P. By lead_dim, dm(Q) <= dm(T), so (product of the b_i)*dm(Q) <= P. For the other direction, the polynomials Ph(Q_l)^(a_l) have the leading forms f_l, so dm(Ph(Q)^a) = E^n too (deform_finrank). By root_dim_le, E^n <= (product of the a_l)*dm(Ph(Q)) = (product of the a_l)*(product of the b_i)*dm(Q). So P <= (product of the b_i)*dm(Q).

mlt_eq, mem_VT, fd_pideal translate between common zeros of Q and fixed points of the map T = Q + X (T_i = Q_i + X_i): the ideal of the T_i - X_i is the ideal of the Q_i, so the fixed points, the quotient ring and the multiplicities are the same.

lemma_wbezout. The quotient A = R/(Q_1, ..., Q_r) is finite-dimensional, so it is an Artinian ring and is the product of its localizations at its maximal ideals. The maximal ideals are in bijection with the common zeros (mx_inj, mx_surj; the field is algebraically closed), and the dimension of the localization at the ideal of z is the multiplicity of z (mult_eq). So there are finitely many common zeros, and the sum of the multiplicities is dim A (sum_loc_eq), which is the product of the D_l divided by the product of the b_i.

=== STATEMENTS
* NZ.of_pow : Let I be an ideal of C[X_1, ..., X_n], x a polynomial and a >= 1. If x^a is regular modulo I (x^a*m in I implies m in I, for all m), then x is regular modulo I.
  Reader verdict: FAITHFUL
* NZ.pow : Let I be an ideal of C[X_1, ..., X_n] and x a polynomial that is regular modulo I. Then x^a is regular modulo I for every natural number a (also a = 0).
  Reader verdict: FAITHFUL
* NZ.root : Let I be an ideal of C[X_1, ..., X_n], x, y polynomials and a >= 1. If x is regular modulo I and y is regular modulo I + (x^a), then y is regular modulo I + (x).
  Reader verdict: FAITHFUL
* Fd.mono : Let I and I' be ideals of C[X_1, ..., X_n] with I contained in I'. If the quotient by I has finite dimension over C, then so has the quotient by I'.
  Reader verdict: FAITHFUL
* wbezout_dim : Let b_1, ..., b_n >= 1 and D_1, ..., D_n >= 1 be integers, and Q_1, ..., Q_n in C[X_1, ..., X_n] such that each monomial of Q_l has the weight (sum of b_i*m_i) at most D_l. Suppose that the only common zero in C^n of the parts of Q_l of weight D_l is 0. Then the quotient of the polynomial ring by (Q_1, ..., Q_n) has finite dimension, and (product of the b_i) * (this dimension) = product of the D_l.
  Reader verdict: FAITHFUL
* mlt_eq : For all Q_1, ..., Q_n in C[X_1, ..., X_n] and z in C^n: the multiplicity of z for the map T with T_i = Q_i + X_i (the dimension of the localization of the quotient by the ideal of the T_i - X_i at the classes of the polynomials that are not 0 at z) is equal to the multiplicity of z for Q (the same localization for the ideal of the Q_i). The point z need not be a zero.
  Reader verdict: FAITHFUL
* mem_VT : For all Q_1, ..., Q_n and z in C^n: z is a fixed point of the map T with T_i = Q_i + X_i if and only if Q_l(z) = 0 for all l.
  Reader verdict: FAITHFUL
* fd_pideal : If the quotient of C[X_1, ..., X_n] by (Q_1, ..., Q_n) has finite dimension over C, then so has the quotient by the ideal of the T_i - X_i with T_i = Q_i + X_i.
  Reader verdict: FAITHFUL
* lemma_wbezout : Let b_1, ..., b_r >= 1 and D_1, ..., D_r >= 1 be integers, and Q_1, ..., Q_r in C[z_1, ..., z_r] (as many polynomials as variables) such that each monomial of Q_l has weight at most D_l for the weights b_i of z_i. Suppose that 0 is the only common zero of the parts of weight D_l of the Q_l. Then the set of the common zeros of Q_1, ..., Q_r in C^r is finite, and the sum of the multiplicities of its points is (product of the D_l)/(product of the b_i), as rational numbers. The multiplicity of z is the complex dimension of the localization of C[z_1, ..., z_r]/(Q_1, ..., Q_r) at the classes of the polynomials that are not 0 at z.
  Reader verdict: FAITHFUL
-/

/-! # The weighted theorem of Bezout

-/

set_option linter.unusedSectionVars false

set_option linter.style.haveILetI false

set_option linter.deprecated false

open MvPolynomial Module Matrix

namespace ComplexParking

namespace Printed

open ComplexParking.WBez (wt wt_add wt_zero wt_eq Fl mem_Fl Fl_ex)

variable {n : ℕ}

/-! ## Part A: regular sequences and powers -/
/-- `x` is not a zero divisor modulo `I` -/
def NZ (I : Ideal (MvPolynomial (Fin n) ℂ)) (x : MvPolynomial (Fin n) ℂ) : Prop := ∀ m, x * m ∈ I → m ∈ I

theorem NZ.of_pow {I : Ideal (MvPolynomial (Fin n) ℂ)} {x : MvPolynomial (Fin n) ℂ} {a : ℕ} (ha : 1 ≤ a) (h : NZ I (x ^ a)) : NZ I x := fun m hm => h m (by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  rw [pow_succ, mul_assoc]; exact I.mul_mem_left _ hm)

theorem NZ.pow {I : Ideal (MvPolynomial (Fin n) ℂ)} {x : MvPolynomial (Fin n) ℂ} (h : NZ I x) (a : ℕ) : NZ I (x ^ a) := by
  induction a with
  | zero => intro m hm; rwa [pow_zero, one_mul] at hm
  | succ a ih => intro m hm; rw [pow_succ, mul_assoc] at hm; exact h _ (ih _ hm)

theorem mem_sup_sing {I : Ideal (MvPolynomial (Fin n) ℂ)} {x m : MvPolynomial (Fin n) ℂ} : m ∈ I ⊔ Ideal.span {x} ↔ ∃ i ∈ I, ∃ r, m = i + x * r := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨i, hi, z, hz, rfl⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    exact ⟨i, hi, r, by ring⟩
  · rintro ⟨i, hi, r, rfl⟩
    exact ⟨i, hi, x * r, Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self x), rfl⟩

theorem NZ.root {I : Ideal (MvPolynomial (Fin n) ℂ)} {x y : MvPolynomial (Fin n) ℂ} {a : ℕ} (ha : 1 ≤ a) (hx : NZ I x) (h : NZ (I ⊔ Ideal.span {x ^ a}) y) : NZ (I ⊔ Ideal.span {x}) y := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  intro m hm
  obtain ⟨i, hi, r, h1⟩ := mem_sup_sing.mp hm
  have h2 : x ^ b * m ∈ I ⊔ Ideal.span {x ^ (b + 1)} := h _ (mem_sup_sing.mpr ⟨x ^ b * i, I.mul_mem_left _ hi, r, by
    calc y * (x ^ b * m) = x ^ b * (y * m) := by ring
      _ = _ := by rw [h1]; ring⟩)
  obtain ⟨i', hi', r', h3⟩ := mem_sup_sing.mp h2
  refine mem_sup_sing.mpr ⟨m - x * r', hx.pow b _ ?_, r', by ring⟩
  have : x ^ b * (m - x * r') = i' := by rw [mul_sub, h3]; ring
  rw [this]; exact hi'

/-- every member is not a zero divisor modulo any set of other members -/
def PRd (f : Fin n → MvPolynomial (Fin n) ℂ) : Prop := ∀ (B : Set (Fin n)) (j : Fin n), j ∉ B → NZ (Ideal.span (f '' B)) (f j)

theorem prd_of_reg {f : Fin n → MvPolynomial (Fin n) ℂ} (h : ∀ σ : Equiv.Perm (Fin n), FCKOSZ.IsReg (f ∘ σ)) : PRd f := by
  classical
  intro B j hj
  let κ : Fin n → ℕ := fun i => if i ∈ B then 0 else if i = j then 1 else 2
  have hm : Monotone (κ ∘ Tuple.sort κ) := Tuple.monotone_sort κ
  set σ := Tuple.sort κ
  let p := σ.symm j
  have hp : σ p = j := σ.apply_symm_apply j
  have hκj : κ j = 1 := by simp [κ, hj]
  have e : FCKOSZ.Jc (f ∘ σ) p.val = Ideal.span (f '' B) := by
    unfold FCKOSZ.Jc
    congr 1
    ext g; constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨σ i, ?_, rfl⟩
      have h1 : κ (σ i) ≤ κ (σ p) := hm (show i ≤ p from hi.le)
      rw [hp, hκj] at h1
      by_contra h2
      have h3 : σ i ≠ j := fun h => by rw [← hp] at h; exact hi.ne (congrArg Fin.val (σ.injective h))
      simp [κ, h2, h3] at h1
    · rintro ⟨b, hb, rfl⟩
      refine ⟨σ.symm b, ?_, by simp⟩
      by_contra h1
      have h2 : κ (σ p) ≤ κ (σ (σ.symm b)) := hm (show p ≤ σ.symm b from not_lt.mp h1)
      rw [hp, hκj, σ.apply_symm_apply] at h2
      simp [κ, hb] at h2
  have h1 := h σ p
  rw [e] at h1
  intro m hm; exact h1 m (by change f (σ p) * m ∈ _; rwa [hp])

theorem span_insert_image (f : Fin n → MvPolynomial (Fin n) ℂ) (p : Fin n) (B : Set (Fin n)) : Ideal.span (f '' (insert p B)) = Ideal.span (f '' B) ⊔ Ideal.span {f p} := by
  rw [Set.image_insert_eq, Ideal.span_insert, sup_comm]

theorem image_update (f : Fin n → MvPolynomial (Fin n) ℂ) {p : Fin n} {B : Set (Fin n)} (hp : p ∉ B) (x : MvPolynomial (Fin n) ℂ) : (Function.update f p x) '' B = f '' B :=
  Set.image_congr fun i hi => Function.update_of_ne (fun h => hp (by rw [← h]; exact hi)) _ _

theorem prd_root {f : Fin n → MvPolynomial (Fin n) ℂ} {p : Fin n} {x : MvPolynomial (Fin n) ℂ} {a : ℕ} (ha : 1 ≤ a) (hp : f p = x ^ a) (h : PRd f) : PRd (Function.update f p x) := by
  intro B j hj
  by_cases hpB : p ∈ B
  · have hjp : j ≠ p := fun h => hj (h ▸ hpB)
    have hB : insert p (B \ {p}) = B := Set.insert_sdiff_self_of_mem hpB
    have hp' : p ∉ B \ {p} := by simp
    have h1 := h (B \ {p}) p hp'
    have h2 := h B j hj
    rw [hp] at h1
    rw [← hB, span_insert_image, hp] at h2
    rw [← hB, span_insert_image, image_update f hp', Function.update_self, Function.update_of_ne hjp]
    exact NZ.root ha (h1.of_pow ha) h2
  · rw [image_update f hpB]
    by_cases hjp : j = p
    · subst hjp; rw [Function.update_self]; exact NZ.of_pow ha (by rw [← hp]; exact h B j hj)
    · rw [Function.update_of_ne hjp]; exact h B j hj

/-! ## Part B: dimensions -/
/-- the dimension of the quotient ring -/
noncomputable def dm (I : Ideal (MvPolynomial (Fin n) ℂ)) : ℕ := finrank ℂ (MvPolynomial (Fin n) ℂ ⧸ I)

/-- the quotient ring has finite dimension -/
def Fd (I : Ideal (MvPolynomial (Fin n) ℂ)) : Prop := Module.Finite ℂ (MvPolynomial (Fin n) ℂ ⧸ I)

/-- the linear quotient map -/
noncomputable def qm (I : Ideal (MvPolynomial (Fin n) ℂ)) : MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ ⧸ I := (Ideal.Quotient.mkₐ ℂ I).toLinearMap

theorem qm_surj (I : Ideal (MvPolynomial (Fin n) ℂ)) : Function.Surjective (qm I) := Ideal.Quotient.mkₐ_surjective ℂ I

theorem qm_zero {I : Ideal (MvPolynomial (Fin n) ℂ)} {m : MvPolynomial (Fin n) ℂ} : qm I m = 0 ↔ m ∈ I := Ideal.Quotient.eq_zero_iff_mem

/-- the map between two quotients -/
theorem factor_ex {I I' : Ideal (MvPolynomial (Fin n) ℂ)} (h : I ≤ I') : ∃ ψ : (MvPolynomial (Fin n) ℂ ⧸ I) →ₗ[ℂ] (MvPolynomial (Fin n) ℂ ⧸ I'), ∀ m, ψ (qm I m) = qm I' m :=
  ⟨(Ideal.Quotient.factorₐ ℂ h).toLinearMap, fun _ => rfl⟩

theorem Fd.mono {I I' : Ideal (MvPolynomial (Fin n) ℂ)} (h : I ≤ I') (hI : Fd I) : Fd I' := by
  obtain ⟨ψ, hψ⟩ := factor_ex h
  haveI : Module.Finite ℂ (MvPolynomial (Fin n) ℂ ⧸ I) := hI
  exact Module.Finite.of_surjective ψ fun y => by obtain ⟨m, rfl⟩ := qm_surj I' y; exact ⟨qm I m, hψ m⟩

theorem sup_pow_le (J : Ideal (MvPolynomial (Fin n) ℂ)) (x : MvPolynomial (Fin n) ℂ) {a b : ℕ} (h : a ≤ b) : J ⊔ Ideal.span {x ^ b} ≤ J ⊔ Ideal.span {x ^ a} :=
  sup_le_sup_left (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow x h)) _

/-- one step: the dimension modulo `x^(a+1)` is at most the sum of the dimensions modulo `x` and `x^a`, with equality if `x` is not a zero divisor -/
theorem step_dim (J : Ideal (MvPolynomial (Fin n) ℂ)) (x : MvPolynomial (Fin n) ℂ) (a : ℕ) (h1 : Fd (J ⊔ Ideal.span {x ^ 1})) (h2 : Fd (J ⊔ Ideal.span {x ^ a})) :
    Fd (J ⊔ Ideal.span {x ^ (a + 1)}) ∧ dm (J ⊔ Ideal.span {x ^ (a + 1)}) ≤ dm (J ⊔ Ideal.span {x ^ 1}) + dm (J ⊔ Ideal.span {x ^ a}) ∧
    (NZ J x → dm (J ⊔ Ideal.span {x ^ (a + 1)}) = dm (J ⊔ Ideal.span {x ^ 1}) + dm (J ⊔ Ideal.span {x ^ a})) := by
  set I := J ⊔ Ideal.span {x ^ (a + 1)}
  set I1 := J ⊔ Ideal.span {x ^ 1}
  set Ia := J ⊔ Ideal.span {x ^ a}
  haveI : Module.Finite ℂ (MvPolynomial (Fin n) ℂ ⧸ I1) := h1
  haveI : Module.Finite ℂ (MvPolynomial (Fin n) ℂ ⧸ Ia) := h2
  obtain ⟨ψ, hψ⟩ := factor_ex (sup_pow_le J x (show 1 ≤ a + 1 by omega) : I ≤ I1)
  let φ : MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ ⧸ I := (qm I).comp (LinearMap.mulLeft ℂ x)
  have hφ : ∀ m, φ m = qm I (x * m) := fun _ => rfl
  have hker : Ia.restrictScalars ℂ ≤ LinearMap.ker φ := by
    intro m hm
    obtain ⟨i, hi, r, rfl⟩ := mem_sup_sing.mp hm
    rw [LinearMap.mem_ker, hφ, qm_zero]
    exact mem_sup_sing.mpr ⟨x * i, J.mul_mem_left _ hi, r, by ring⟩
  have hrange : LinearMap.range φ = LinearMap.ker ψ := by
    ext y; constructor
    · rintro ⟨m, rfl⟩
      rw [LinearMap.mem_ker, hφ, hψ, qm_zero]
      exact mem_sup_sing.mpr ⟨0, J.zero_mem, m, by ring⟩
    · intro hy
      obtain ⟨m, rfl⟩ := qm_surj I y
      rw [LinearMap.mem_ker, hψ, qm_zero] at hy
      obtain ⟨i, hi, r, rfl⟩ := mem_sup_sing.mp hy
      refine ⟨r, ?_⟩
      rw [hφ, pow_one, map_add, (qm_zero (I := I)).mpr (Ideal.mem_sup_left hi), zero_add]
  -- the map from the quotient by `x^a` onto the kernel
  let φ' : (MvPolynomial (Fin n) ℂ ⧸ Ia) →ₗ[ℂ] MvPolynomial (Fin n) ℂ ⧸ I := (Submodule.liftQ (Ia.restrictScalars ℂ) φ hker).comp (Submodule.Quotient.restrictScalarsEquiv ℂ Ia).symm.toLinearMap
  have hφ' : ∀ m, φ' (qm Ia m) = φ m := fun m => rfl
  have hr' : LinearMap.range φ' = LinearMap.ker ψ := by
    rw [← hrange]; ext y; constructor
    · rintro ⟨z, rfl⟩; obtain ⟨m, rfl⟩ := qm_surj Ia z; exact ⟨m, (hφ' m).symm⟩
    · rintro ⟨m, rfl⟩; exact ⟨qm Ia m, hφ' m⟩
  haveI hfk : Module.Finite ℂ (LinearMap.ker ψ) := by rw [← hr']; infer_instance
  have hψs : Function.Surjective ψ := fun y => by obtain ⟨m, rfl⟩ := qm_surj I1 y; exact ⟨qm I m, hψ m⟩
  haveI hfI : Module.Finite ℂ (MvPolynomial (Fin n) ℂ ⧸ I) := by
    haveI : Module.Finite ℂ (LinearMap.range ψ) := inferInstance
    haveI : Module.Finite ℂ ((MvPolynomial (Fin n) ℂ ⧸ I) ⧸ LinearMap.ker ψ) := Module.Finite.equiv ψ.quotKerEquivRange.symm
    exact Module.Finite.of_submodule_quotient (LinearMap.ker ψ)
  have h3 := LinearMap.finrank_range_add_finrank_ker ψ
  rw [LinearMap.range_eq_top.mpr hψs, finrank_top] at h3
  have h3 : dm I1 + finrank ℂ (LinearMap.ker ψ) = dm I := h3
  have h4 : finrank ℂ (LinearMap.ker ψ) ≤ dm Ia := by rw [← hr']; exact LinearMap.finrank_range_le φ'
  refine ⟨hfI, by change dm I ≤ dm I1 + dm Ia; omega, fun hx => ?_⟩
  have h5 : Function.Injective φ' := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨m, rfl⟩ := qm_surj Ia z
    rw [hφ', hφ, qm_zero] at hz
    obtain ⟨i, hi, r, h6⟩ := mem_sup_sing.mp hz
    rw [qm_zero]
    refine mem_sup_sing.mpr ⟨m - x ^ a * r, hx _ ?_, r, by ring⟩
    have : x * (m - x ^ a * r) = i := by rw [mul_sub, h6]; ring
    rw [this]; exact hi
  have h6 : finrank ℂ (LinearMap.ker ψ) = dm Ia := by rw [← hr']; exact LinearMap.finrank_range_of_inj h5
  change dm I = dm I1 + dm Ia
  omega

theorem pow_dim (J : Ideal (MvPolynomial (Fin n) ℂ)) (x : MvPolynomial (Fin n) ℂ) (h1 : Fd (J ⊔ Ideal.span {x})) (a : ℕ) :
    Fd (J ⊔ Ideal.span {x ^ a}) ∧ dm (J ⊔ Ideal.span {x ^ a}) ≤ a * dm (J ⊔ Ideal.span {x}) ∧ (NZ J x → dm (J ⊔ Ideal.span {x ^ a}) = a * dm (J ⊔ Ideal.span {x})) := by
  have e : ∀ x : MvPolynomial (Fin n) ℂ, x ^ 1 = x := pow_one
  induction a with
  | zero =>
    have h2 : J ⊔ Ideal.span {x ^ 0} = ⊤ := by rw [pow_zero, Ideal.span_singleton_one, sup_top_eq]
    haveI : Subsingleton (MvPolynomial (Fin n) ℂ ⧸ (⊤ : Ideal (MvPolynomial (Fin n) ℂ))) := Ideal.Quotient.subsingleton_iff.mpr rfl
    have h3 : dm (⊤ : Ideal (MvPolynomial (Fin n) ℂ)) = 0 := finrank_zero_of_subsingleton
    rw [h2, h3]
    exact ⟨show Module.Finite ℂ _ from inferInstance, by omega, fun _ => by omega⟩
  | succ a ih =>
    obtain ⟨h3, h4, h5⟩ := step_dim J x a (by rw [e]; exact h1) ih.1
    rw [e] at h4 h5
    refine ⟨h3, ?_, fun hx => ?_⟩
    · have := ih.2.1; rw [Nat.succ_mul]; omega
    · rw [h5 hx, ih.2.2 hx, Nat.succ_mul]; omega

theorem range_split (f : Fin n → MvPolynomial (Fin n) ℂ) (p : Fin n) : Ideal.span (Set.range f) = Ideal.span (f '' {p}ᶜ) ⊔ Ideal.span {f p} := by
  rw [← span_insert_image, ← Set.image_univ]; congr 2; ext i; simp [em]

theorem range_split_update (f : Fin n → MvPolynomial (Fin n) ℂ) (p : Fin n) (x : MvPolynomial (Fin n) ℂ) :
    Ideal.span (Set.range (Function.update f p x)) = Ideal.span (f '' {p}ᶜ) ⊔ Ideal.span {x} := by
  rw [range_split _ p, image_update f (by simp), Function.update_self]

/-- the family with the powers outside `s` -/
noncomputable def mixP (T : Fin n → MvPolynomial (Fin n) ℂ) (a : Fin n → ℕ) (s : Finset (Fin n)) : Fin n → MvPolynomial (Fin n) ℂ := fun i => if i ∈ s then T i else T i ^ a i

theorem mixP_insert (T : Fin n → MvPolynomial (Fin n) ℂ) (a : Fin n → ℕ) {s : Finset (Fin n)} {p : Fin n} : mixP T a (insert p s) = Function.update (mixP T a s) p (T p) := by
  funext i; by_cases h : i = p
  · subst h; simp [mixP]
  · simp [mixP, h]

/-- the powers of a regular family of equal degree: from the powers to the family -/
theorem root_dim (T : Fin n → MvPolynomial (Fin n) ℂ) (a : Fin n → ℕ) (ha : ∀ i, 1 ≤ a i) (h : PRd (fun i => T i ^ a i)) (hf : Fd (Ideal.span (Set.range fun i => T i ^ a i))) :
    Fd (Ideal.span (Set.range T)) ∧ dm (Ideal.span (Set.range fun i => T i ^ a i)) = (∏ i, a i) * dm (Ideal.span (Set.range T)) := by
  have key : ∀ s : Finset (Fin n), PRd (mixP T a s) ∧ Fd (Ideal.span (Set.range (mixP T a s))) ∧ dm (Ideal.span (Set.range fun i => T i ^ a i)) = (∏ i ∈ s, a i) * dm (Ideal.span (Set.range (mixP T a s))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : mixP T a ∅ = fun i => T i ^ a i := by funext i; simp [mixP]
      rw [this]; exact ⟨h, hf, by simp⟩
    | insert p s hp ih =>
      have h1 : mixP T a s p = T p ^ a p := by simp [mixP, hp]
      have h3 := ih.1 {p}ᶜ p (by simp)
      rw [h1] at h3
      have h4 := ih.2.1
      rw [range_split _ p, h1] at h4
      have h5 : Fd (Ideal.span (mixP T a s '' {p}ᶜ) ⊔ Ideal.span {T p}) := by
        have := sup_pow_le (Ideal.span (mixP T a s '' {p}ᶜ)) (T p) (ha p)
        rw [pow_one] at this
        exact h4.mono this
      rw [mixP_insert]
      refine ⟨prd_root (ha p) h1 ih.1, by rw [range_split_update]; exact h5, ?_⟩
      have h6 := (pow_dim _ _ h5 (a p)).2.2 (h3.of_pow (ha p))
      rw [ih.2.2, range_split_update, range_split _ p, h1, h6, Finset.prod_insert hp]; ring
  have h1 := key Finset.univ
  have h2 : mixP T a Finset.univ = T := by funext i; simp [mixP]
  rw [h2] at h1; exact h1.2

/-- for any family: the dimension for the powers is at most the product of the exponents times the dimension -/
theorem root_dim_le (T : Fin n → MvPolynomial (Fin n) ℂ) (a : Fin n → ℕ) (hf : Fd (Ideal.span (Set.range T))) :
    dm (Ideal.span (Set.range fun i => T i ^ a i)) ≤ (∏ i, a i) * dm (Ideal.span (Set.range T)) := by
  let g : Finset (Fin n) → Fin n → MvPolynomial (Fin n) ℂ := fun s i => if i ∈ s then T i ^ a i else T i
  have key : ∀ s : Finset (Fin n), Fd (Ideal.span (Set.range (g s))) ∧ dm (Ideal.span (Set.range (g s))) ≤ (∏ i ∈ s, a i) * dm (Ideal.span (Set.range T)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : g ∅ = T := by funext i; simp [g]
      rw [this]; exact ⟨hf, by simp⟩
    | insert p s hp ih =>
      have h1 : g s p = T p := by simp [g, hp]
      have h2 : g (insert p s) = Function.update (g s) p (T p ^ a p) := by
        funext i; by_cases h : i = p
        · subst h; simp [g]
        · simp [g, h]
      have h4 := ih.1
      rw [range_split _ p, h1] at h4
      have h6 := pow_dim _ _ h4 (a p)
      rw [h2, range_split_update]
      refine ⟨h6.1, h6.2.1.trans ?_⟩
      have h7 := ih.2
      rw [range_split _ p, h1] at h7
      rw [Finset.prod_insert hp, mul_assoc]; exact Nat.mul_le_mul_left _ h7
  have h1 := key Finset.univ
  have h2 : g Finset.univ = fun i => T i ^ a i := by funext i; simp [g]
  rw [h2] at h1; exact h1.2

section subst

variable (d : Fin n → ℕ)

/-- the substitution -/
noncomputable def Ph : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ := aeval fun i => X i ^ d i

/-- the exponent `d m + r` -/
noncomputable def ex (r : Fin n → ℕ) (m : Fin n →₀ ℕ) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => d i * m i + r i

/-- the exponent `u / d` -/
noncomputable def dv' (u : Fin n →₀ ℕ) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => u i / d i

theorem Ph_mon (m : Fin n →₀ ℕ) (c : ℂ) : Ph d (monomial m c) = monomial (ex d 0 m) c := by
  rw [Ph, aeval_monomial, monomial_eq (s := ex d 0 m), algebraMap_eq, Finsupp.prod_fintype _ _ fun i => pow_zero _, Finsupp.prod_fintype _ _ fun i => pow_zero _]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul]; simp [ex]

theorem eval_Ph (y : Fin n → ℂ) (p : MvPolynomial (Fin n) ℂ) : eval y (Ph d p) = eval (fun i => y i ^ d i) p := by
  rw [Ph, NCL.eval_aeval]; simp

open Classical in
/-- the component of the residue `r` -/
noncomputable def pr (r : Fin n → ℕ) : MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ :=
  (basisMonomials (Fin n) ℂ).constr ℂ fun u => if ∀ i, u i % d i = r i then monomial (dv' d u) 1 else 0

open Classical in
theorem pr_mon (r : Fin n → ℕ) (u : Fin n →₀ ℕ) (c : ℂ) : pr d r (monomial u c) = if ∀ i, u i % d i = r i then monomial (dv' d u) c else 0 := by
  have h1 : (monomial u c : MvPolynomial (Fin n) ℂ) = c • basisMonomials (Fin n) ℂ u := by rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h1, map_smul, pr, Basis.constr_basis]
  split_ifs
  · rw [smul_monomial, smul_eq_mul, mul_one]
  · rw [smul_zero]

variable {d} (hd : ∀ i, 0 < d i)

include hd

theorem pr_mul (r : Fin n → ℕ) (p q : MvPolynomial (Fin n) ℂ) : pr d r (Ph d p * q) = p * pr d r q := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p p' hp hp' => rw [map_add, add_mul, map_add, hp, hp', add_mul]
  | monomial m a =>
    induction q using MvPolynomial.induction_on' with
    | add q q' hq hq' => rw [mul_add, map_add, hq, hq', map_add, mul_add]
    | monomial u c =>
      rw [Ph_mon, monomial_mul, pr_mon, pr_mon]
      have h1 : ∀ i, (ex d 0 m + u) i % d i = u i % d i := fun i => by simp [ex]
      have h2 : dv' d (ex d 0 m + u) = m + dv' d u := by
        ext i; simp [ex, dv', Nat.mul_add_div (hd i)]
      simp only [h1, h2]
      split_ifs
      · rw [monomial_mul]
      · rw [mul_zero]

theorem pr_dec (q : MvPolynomial (Fin n) ℂ) : ∑ r : (∀ i, Fin (d i)), monomial (ex d (fun i => r i) 0) (1 : ℂ) * Ph d (pr d (fun i => r i) q) = q := by
  classical
  induction q using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, mul_add, Finset.sum_add_distrib, hp, hq]
  | monomial u c =>
    let r0 : ∀ i, Fin (d i) := fun i => ⟨u i % d i, Nat.mod_lt _ (hd i)⟩
    rw [Finset.sum_eq_single r0]
    · rw [pr_mon, if_pos fun i => rfl, Ph_mon, monomial_mul, one_mul]
      have : ex d (fun i => (r0 i : ℕ)) 0 + ex d 0 (dv' d u) = u := by
        ext i; simp only [ex, dv', r0, Finsupp.add_apply, Finsupp.equivFunOnFinite_symm_apply_apply, Finsupp.coe_zero, Pi.zero_apply, mul_zero, zero_add, add_zero]
        exact Nat.mod_add_div _ _
      rw [this]
    · intro r _ hr
      rw [pr_mon, if_neg, map_zero, mul_zero]
      intro h; exact hr (funext fun i => Fin.ext (h i).symm)
    · exact fun h => absurd (Finset.mem_univ _) h

theorem pr_one (r r' : ∀ i, Fin (d i)) : pr d (fun i => r' i) (monomial (ex d (fun i => r i) 0) (1 : ℂ)) = if r = r' then 1 else 0 := by
  classical
  rw [pr_mon]
  have h1 : (∀ i, (ex d (fun i => (r i : ℕ)) 0) i % d i = r' i) ↔ r = r' := by
    constructor
    · intro h; funext i; have := h i; simp [ex, Nat.mod_eq_of_lt (r i).2] at this; exact Fin.ext this
    · rintro rfl i; simp [ex, Nat.mod_eq_of_lt (r i).2]
  simp only [h1]
  split_ifs
  · have : dv' d (ex d (fun i => (r i : ℕ)) 0) = 0 := by ext i; simp [ex, dv', Nat.div_eq_of_lt (r i).2]
    rw [this]; rfl
  · rfl

/-- the dimension after the substitution -/
theorem sub_dim (T : Fin n → MvPolynomial (Fin n) ℂ) :
    (Fd (Ideal.span (Set.range fun i => Ph d (T i))) ↔ Fd (Ideal.span (Set.range T))) ∧
    (Fd (Ideal.span (Set.range T)) → dm (Ideal.span (Set.range fun i => Ph d (T i))) = (∏ i, d i) * dm (Ideal.span (Set.range T))) := by
  classical
  set J := Ideal.span (Set.range T)
  set J' := Ideal.span (Set.range fun i => Ph d (T i))
  let Ψ : MvPolynomial (Fin n) ℂ →ₗ[ℂ] (∀ _ : (∀ i, Fin (d i)), MvPolynomial (Fin n) ℂ ⧸ J) := LinearMap.pi fun r => (qm J).comp (pr d fun i => r i)
  have hΨ : ∀ q r, Ψ q r = qm J (pr d (fun i => r i) q) := fun _ _ => rfl
  have hs : Function.Surjective Ψ := by
    intro y
    choose m hm using fun r => qm_surj J (y r)
    refine ⟨∑ r, Ph d (m r) * monomial (ex d (fun i => (r i : ℕ)) 0) 1, funext fun r' => ?_⟩
    rw [hΨ, map_sum]
    simp only [pr_mul hd, pr_one hd]
    rw [Finset.sum_eq_single r']
    · rw [if_pos rfl, mul_one, hm]
    · intro r _ hr; rw [if_neg hr, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  have hJ : ∀ m ∈ J, Ph d m ∈ J' := by
    intro m hm
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hm
    rw [map_sum]; exact Ideal.sum_mem _ fun i _ => by rw [map_mul]; exact J'.mul_mem_left _ (Ideal.subset_span ⟨i, rfl⟩)
  have hk : LinearMap.ker Ψ = J'.restrictScalars ℂ := by
    ext q
    rw [LinearMap.mem_ker, Submodule.restrictScalars_mem]
    constructor
    · intro h
      rw [← pr_dec hd q]
      refine Ideal.sum_mem _ fun r _ => J'.mul_mem_left _ (hJ _ ?_)
      rw [← qm_zero, ← hΨ, h]; rfl
    · intro h
      obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
      funext r
      rw [hΨ, Pi.zero_apply, qm_zero, map_sum]
      refine Ideal.sum_mem _ fun i _ => ?_
      rw [mul_comm, pr_mul hd]; exact J.mul_mem_right _ (Ideal.subset_span ⟨i, rfl⟩)
  let e : (MvPolynomial (Fin n) ℂ ⧸ J') ≃ₗ[ℂ] (∀ _ : (∀ i, Fin (d i)), MvPolynomial (Fin n) ℂ ⧸ J) :=
    ((Submodule.Quotient.restrictScalarsEquiv ℂ J').symm.trans (Submodule.quotEquivOfEq _ _ hk.symm)).trans (Ψ.quotKerEquivOfSurjective hs)
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · haveI : Module.Finite ℂ (MvPolynomial (Fin n) ℂ ⧸ J') := h
    haveI := Module.Finite.equiv e
    exact Module.Finite.of_surjective (LinearMap.proj (R := ℂ) (φ := fun _ : (∀ i, Fin (d i)) => MvPolynomial (Fin n) ℂ ⧸ J) fun i => ⟨0, hd i⟩) fun y => ⟨fun _ => y, rfl⟩
  · haveI : Module.Finite ℂ (MvPolynomial (Fin n) ℂ ⧸ J) := h
    exact Module.Finite.equiv e.symm
  · haveI : Module.Finite ℂ (MvPolynomial (Fin n) ℂ ⧸ J) := h
    unfold dm
    rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_pi, smul_eq_mul]
    simp

end subst

/-! ## Part D: the leading forms -/
theorem split_mon (e k : ℕ) (d : Fin n → ℕ) (q : MvPolynomial (Fin n) ℂ) : ∃ a b : MvPolynomial (Fin n) ℂ, q = a + b ∧ (∀ m ∈ a.support, wt d m + e ≤ k) ∧ ∀ m ∈ b.support, k < wt d m + e := by
  classical
  induction q using MvPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, b, rfl, h1, h2⟩ := hp
    obtain ⟨a', b', rfl, h1', h2'⟩ := hq
    refine ⟨a + a', b + b', by ring, fun m hm => ?_, fun m hm => ?_⟩
    · rcases Finset.mem_union.mp (support_add hm) with h | h
      exacts [h1 m h, h1' m h]
    · rcases Finset.mem_union.mp (support_add hm) with h | h
      exacts [h2 m h, h2' m h]
  | monomial u c =>
    have h3 : ∀ m ∈ (monomial u c : MvPolynomial (Fin n) ℂ).support, m = u := fun m hm => Finset.mem_singleton.mp (support_monomial_subset hm)
    by_cases h : wt d u + e ≤ k
    · exact ⟨monomial u c, 0, by ring, fun m hm => by rw [h3 m hm]; exact h, by simp⟩
    · exact ⟨0, monomial u c, by ring, by simp, fun m hm => by rw [h3 m hm]; omega⟩

/-- the dimension for polynomials is at most the dimension for the leading forms -/
theorem lead_dim {d D : Fin n → ℕ} (Q T : Fin n → MvPolynomial (Fin n) ℂ) (hT : ∀ l, ∀ m ∈ (T l).support, wt d m = D l) (hQ : ∀ l, ∀ m ∈ (T l - Q l).support, wt d m < D l)
    (hf : Fd (Ideal.span (Set.range T))) : Fd (Ideal.span (Set.range Q)) ∧ dm (Ideal.span (Set.range Q)) ≤ dm (Ideal.span (Set.range T)) := by
  classical
  set J := Ideal.span (Set.range T)
  set I := Ideal.span (Set.range Q)
  haveI : Module.Finite ℂ (MvPolynomial (Fin n) ℂ ⧸ J) := hf
  let t : Set (MvPolynomial (Fin n) ℂ ⧸ J) := Set.range fun u : Fin n →₀ ℕ => qm J (monomial u 1)
  have hts : Submodule.span ℂ t = ⊤ := by
    rw [eq_top_iff]; rintro y -
    obtain ⟨m, rfl⟩ := qm_surj J y
    rw [m.as_sum, map_sum]
    refine Submodule.sum_mem _ fun u _ => ?_
    have : (monomial u (m.coeff u) : MvPolynomial (Fin n) ℂ) = m.coeff u • monomial u 1 := by rw [smul_monomial, smul_eq_mul, mul_one]
    rw [this, map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)
  obtain ⟨b, hb1, hb2, hb3⟩ := exists_linearIndependent ℂ t
  have hbf : b.Finite := hb3.setFinite
  haveI : Fintype b := hbf.fintype
  have hcard : Fintype.card b = dm J := (Module.finrank_eq_card_basis (Basis.mk hb3 (by rw [Subtype.range_coe, hb2, hts]))).symm
  choose u hu using fun x : b => hb1 x.2
  let V : Submodule ℂ (MvPolynomial (Fin n) ℂ) := Submodule.span ℂ (Set.range fun x : b => monomial (u x) (1 : ℂ))
  have hVJ : ∀ g, ∃ v ∈ V, g - v ∈ J := by
    intro g
    have h1 : qm J g ∈ V.map (qm J) := by
      have : V.map (qm J) = ⊤ := by
        rw [Submodule.map_span, ← Set.range_comp, ← hts, ← hb2]
        congr 1; ext y; constructor
        · rintro ⟨x, rfl⟩; have := hu x; simp only [Function.comp] at this ⊢; rw [this]; exact x.2
        · intro hy; exact ⟨⟨y, hy⟩, hu ⟨y, hy⟩⟩
      rw [this]; trivial
    obtain ⟨v, hv, h2⟩ := h1
    exact ⟨v, hv, by rw [← qm_zero, map_sub, h2, sub_self]⟩
  have hVs : ∀ (k : ℕ), ∀ v ∈ V, ∃ v1 ∈ V, ∃ v2, v = v1 + v2 ∧ (∀ m ∈ v1.support, wt d m ≤ k) ∧ ∀ m ∈ v2.support, k < wt d m := by
    intro k v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨x, rfl⟩ := hv
      have h3 : ∀ m ∈ (monomial (u x) (1 : ℂ) : MvPolynomial (Fin n) ℂ).support, m = u x := fun m hm => Finset.mem_singleton.mp (support_monomial_subset hm)
      by_cases h : wt d (u x) ≤ k
      · exact ⟨_, Submodule.subset_span ⟨x, rfl⟩, 0, (add_zero _).symm, fun m hm => by rw [h3 m hm]; exact h, by simp⟩
      · exact ⟨0, V.zero_mem, _, (zero_add _).symm, by simp, fun m hm => by rw [h3 m hm]; omega⟩
    | zero => exact ⟨0, V.zero_mem, 0, by simp, by simp, by simp⟩
    | add v w _ _ hv hw =>
      obtain ⟨v1, h1, v2, rfl, h2, h3⟩ := hv
      obtain ⟨w1, k1, w2, rfl, k2, k3⟩ := hw
      refine ⟨v1 + w1, V.add_mem h1 k1, v2 + w2, by ring, fun m hm => ?_, fun m hm => ?_⟩
      · rcases Finset.mem_union.mp (support_add hm) with h | h
        exacts [h2 m h, k2 m h]
      · rcases Finset.mem_union.mp (support_add hm) with h | h
        exacts [h3 m h, k3 m h]
    | smul c v _ hv =>
      obtain ⟨v1, h1, v2, rfl, h2, h3⟩ := hv
      exact ⟨c • v1, V.smul_mem c h1, c • v2, smul_add _ _ _, fun m hm => h2 m (support_smul hm), fun m hm => h3 m (support_smul hm)⟩
  have key : ∀ k : ℕ, ∀ g : MvPolynomial (Fin n) ℂ, (∀ m ∈ g.support, wt d m < k) → ∃ v ∈ V, g - v ∈ I := by
    intro k
    induction k with
    | zero =>
      intro g hg
      have : g = 0 := by
        by_contra h; obtain ⟨m, hm⟩ := support_nonempty.mpr h; exact absurd (hg m hm) (by omega)
      exact ⟨0, V.zero_mem, by rw [this, sub_zero]; exact I.zero_mem⟩
    | succ k ih =>
      intro g hg
      obtain ⟨v, hv, h1⟩ := hVJ g
      obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1
      obtain ⟨v1, hv1, v2, rfl, h2, h3⟩ := hVs k v hv
      choose a b' hab ha hb using fun l => split_mon (D l) k d (c l)
      have h4 : g - v1 - ∑ l, a l * T l = v2 + ∑ l, b' l * T l := by
        have : ∑ l, c l * T l = ∑ l, a l * T l + ∑ l, b' l * T l := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun l _ => by rw [← add_mul, ← hab]
        rw [this] at hc
        linear_combination -hc
      have h5 : g - v1 - ∑ l, a l * T l = 0 := by
        by_contra h
        obtain ⟨m, hm⟩ := support_nonempty.mpr h
        have h6 : wt d m ≤ k := by
          rcases Finset.mem_union.mp (support_sub _ _ _ hm) with h7 | h7
          · rcases Finset.mem_union.mp (support_sub _ _ _ h7) with h8 | h8
            · have := hg m h8; omega
            · exact h2 m h8
          · obtain ⟨l, -, h8⟩ := Finset.mem_biUnion.mp (support_sum h7)
            obtain ⟨m1, h9, m2, h10, rfl⟩ := Finset.mem_add.mp (support_mul _ _ h8)
            rw [wt_add, hT l m2 h10]; exact ha l m1 h9
        have h7 : k < wt d m := by
          rw [h4] at hm
          rcases Finset.mem_union.mp (support_add hm) with h7 | h7
          · exact h3 m h7
          · obtain ⟨l, -, h8⟩ := Finset.mem_biUnion.mp (support_sum h7)
            obtain ⟨m1, h9, m2, h10, rfl⟩ := Finset.mem_add.mp (support_mul _ _ h8)
            rw [wt_add, hT l m2 h10]; exact hb l m1 h9
        omega
      obtain ⟨w, hw, h6⟩ := ih (∑ l, a l * (T l - Q l)) (fun m hm => by
        obtain ⟨l, -, h8⟩ := Finset.mem_biUnion.mp (support_sum hm)
        obtain ⟨m1, h9, m2, h10, rfl⟩ := Finset.mem_add.mp (support_mul _ _ h8)
        have := hQ l m2 h10
        have := ha l m1 h9
        rw [wt_add]; omega)
      refine ⟨v1 + w, V.add_mem hv1 hw, ?_⟩
      have h7 : g - (v1 + w) = ∑ l, a l * Q l + (∑ l, a l * (T l - Q l) - w) := by
        simp only [mul_sub, Finset.sum_sub_distrib]; linear_combination h5
      rw [h7]; exact I.add_mem (Ideal.sum_mem _ fun l _ => I.mul_mem_left _ (Ideal.subset_span ⟨l, rfl⟩)) h6
  haveI hVf : Module.Finite ℂ V := Module.Finite.span_of_finite ℂ (Set.finite_range _)
  have hsur : Function.Surjective ((qm I).comp V.subtype) := by
    intro y
    obtain ⟨g, rfl⟩ := qm_surj I y
    obtain ⟨k, hk⟩ := Fl_ex d g
    obtain ⟨v, hv, h1⟩ := key (k + 1) g fun m hm => by have := mem_Fl.mp hk m hm; omega
    exact ⟨⟨v, hv⟩, by rw [eq_comm, ← sub_eq_zero]; exact (map_sub (qm I) g v).symm.trans (qm_zero.mpr h1)⟩
  refine ⟨Module.Finite.of_surjective _ hsur, ?_⟩
  calc dm I ≤ finrank ℂ V := LinearMap.finrank_le_finrank_of_surjective hsur
    _ ≤ Fintype.card b := finrank_range_le_card _
    _ = dm J := hcard

/-! ## Part E: the theorem -/
theorem Ph_deg {d : Fin n → ℕ} {N : ℕ} (hN : 1 ≤ N) {q : MvPolynomial (Fin n) ℂ} (h : ∀ m ∈ q.support, wt d m < N) : (Ph d q).totalDegree < N := by
  rw [q.as_sum, map_sum]
  refine Nat.lt_of_le_of_lt (m := N - 1) (totalDegree_finsetSum_le fun m hm => ?_) (by omega)
  refine Nat.le_sub_one_of_lt ?_
  rw [Ph_mon]
  refine (totalDegree_monomial_le _ _).trans_lt ?_
  have h1 := h m hm
  rw [Finsupp.sum_fintype _ _ fun _ => rfl]
  simpa [ex, wt] using h1

theorem Ph_hom {d : Fin n → ℕ} {N : ℕ} {q : MvPolynomial (Fin n) ℂ} (h : ∀ m ∈ q.support, wt d m = N) : (Ph d q).IsHomogeneous N := by
  rw [q.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  rw [Ph_mon]
  refine isHomogeneous_monomial _ ?_
  rw [← h m hm, Finsupp.degree_eq_sum]
  simp [ex, wt]

/-- a power of a polynomial with the leading form `t` -/
theorem pow_lead {D : ℕ} {t r : MvPolynomial (Fin n) ℂ} (ht : t.IsHomogeneous D) (hr : r.totalDegree < D) (a : ℕ) : ∃ r', (t + r) ^ (a + 1) = t ^ (a + 1) + r' ∧ r'.totalDegree < D * (a + 1) := by
  induction a with
  | zero => exact ⟨r, by simp, by simpa using hr⟩
  | succ a ih =>
    obtain ⟨r', h1, h2⟩ := ih
    refine ⟨t ^ (a + 1) * r + r' * t + r' * r, by rw [pow_succ, h1, pow_succ t (a + 1)]; ring, ?_⟩
    have h3 : (t ^ (a + 1)).totalDegree ≤ D * (a + 1) := (ht.pow (a + 1)).totalDegree_le
    have h4 : t.totalDegree ≤ D := ht.totalDegree_le
    have h5 := totalDegree_mul (t ^ (a + 1)) r
    have h6 := totalDegree_mul r' t
    have h7 := totalDegree_mul r' r
    have h8 : D * (a + 1 + 1) = D * (a + 1) + D := by ring
    refine (totalDegree_add _ _).trans_lt (max_lt ((totalDegree_add _ _).trans_lt (max_lt ?_ ?_)) ?_) <;> omega

/-- **the dimension form of the weighted theorem of Bezout** -/
theorem wbezout_dim {b D : Fin n → ℕ} (hb : ∀ i, 1 ≤ b i) (hD : ∀ l, 1 ≤ D l) (Q : Fin n → MvPolynomial (Fin n) ℂ) (hQ : ∀ l, ∀ m ∈ (Q l).support, wt b m ≤ D l)
    (h0 : ∀ z : Fin n → ℂ, (∀ l, eval z (weightedHomogeneousComponent b (D l) (Q l)) = 0) → z = 0) :
    Fd (Ideal.span (Set.range Q)) ∧ (∏ i, b i) * dm (Ideal.span (Set.range Q)) = ∏ l, D l := by
  classical
  let T : Fin n → MvPolynomial (Fin n) ℂ := fun l => weightedHomogeneousComponent b (D l) (Q l)
  have hT : ∀ l, ∀ m ∈ (T l).support, wt b m = D l := fun l m hm => by
    rw [← wt_eq]; exact weightedHomogeneousComponent_isWeightedHomogeneous _ _ (MvPolynomial.mem_support_iff.mp hm)
  have hTQ : ∀ l, ∀ m ∈ (T l - Q l).support, wt b m < D l := by
    intro l m hm
    rw [MvPolynomial.mem_support_iff, coeff_sub, coeff_weightedHomogeneousComponent, wt_eq] at hm
    by_cases h1 : wt b m = D l
    · rw [if_pos h1, sub_self] at hm; exact absurd rfl hm
    · rw [if_neg h1, zero_sub, neg_ne_zero] at hm
      exact lt_of_le_of_ne (hQ l m (MvPolynomial.mem_support_iff.mpr hm)) h1
  let P := ∏ l, D l
  have hP : 0 < P := Finset.prod_pos fun l _ => hD l
  let E := 2 * P
  let a : Fin n → ℕ := fun l => E / D l
  have hDa : ∀ l, D l * a l = E := fun l => Nat.mul_div_cancel' (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem D (Finset.mem_univ l)) 2)
  have ha : ∀ l, 1 ≤ a l := fun l => Nat.pos_of_ne_zero fun h => by have := hDa l; rw [h] at this; simp only [E] at this; omega
  have hprod : (∏ l, a l) * P = E ^ n := by
    rw [mul_comm, ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun l _ => hDa l, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- the leading forms after the substitution
  let T' : Fin n → MvPolynomial (Fin n) ℂ := fun l => Ph b (T l)
  let Q' : Fin n → MvPolynomial (Fin n) ℂ := fun l => Ph b (Q l)
  have hT' : ∀ l, (T' l).IsHomogeneous (D l) := fun l => Ph_hom (hT l)
  let f : Fin n → MvPolynomial (Fin n) ℂ := fun l => T' l ^ a l
  have hf : ∀ l, (f l).IsHomogeneous E := fun l => by have := (hT' l).pow (a l); rwa [hDa] at this
  have hf0 : ∀ x : Fin n → ℂ, (∀ l, eval x (f l) = 0) → x = 0 := by
    intro x hx
    have h1 := h0 (fun i => x i ^ b i) fun l => by
      have := hx l
      simp only [f, map_pow, T'] at this
      rw [eval_Ph] at this; exact eq_zero_of_pow_eq_zero this
    funext i; exact eq_zero_of_pow_eq_zero (congrFun h1 i)
  have hreg : ∀ σ : Equiv.Perm (Fin n), FCKOSZ.IsReg (f ∘ σ) := fun σ => N3LAST.hsop_reg (D := E) (by omega) (f ∘ σ) (fun i => hf (σ i)) fun x hx => hf0 x fun l => by
    have := hx (σ.symm l); simpa using this
  have hreg1 : FCKOSZ.IsReg f := hreg 1
  have hE2 : 2 ≤ E := by simp only [E]; omega
  obtain ⟨e1, e2⟩ := PARKDEGEN.quot_finrank hE2 hf hf0
  obtain ⟨e3, e4⟩ := N3LAST.deform_finrank (g := fun i => f i - X i) hf hreg1 (fun i => ⟨-X i, sub_eq_add_neg _ _, by rw [totalDegree_neg, totalDegree_X]; omega⟩) (by omega) hf0
  have e5 : dm (Ideal.span (Set.range f)) = E ^ n := e4.symm.trans e2
  obtain ⟨e6, -⟩ := N3LAST.deform_finrank (g := f) hf hreg1 (fun i => ⟨0, (add_zero _).symm, by rw [totalDegree_zero]; omega⟩) (by omega) hf0
  obtain ⟨r1, r2⟩ := root_dim T' a ha (prd_of_reg hreg) e6
  have hap : 0 < ∏ l, a l := Finset.prod_pos fun l _ => ha l
  have r3 : dm (Ideal.span (Set.range T')) = P := by
    refine Nat.eq_of_mul_eq_mul_left hap ?_
    rw [← r2, hprod]; exact e5
  obtain ⟨s1, s2⟩ := sub_dim hb T
  have hFT := s1.mp r1
  have s3 := s2 hFT
  obtain ⟨u1, u2⟩ := lead_dim Q T hT hTQ hFT

  obtain ⟨w1, w2⟩ := sub_dim hb Q
  have w3 := w1.mpr u1
  have w4 := root_dim_le Q' a w3
  have w5 : dm (Ideal.span (Set.range fun l => Q' l ^ a l)) = E ^ n := by
    obtain ⟨-, v2⟩ := N3LAST.deform_finrank (g := fun l => Q' l ^ a l) hf hreg1 (fun l => by
      have h1 : Q' l = T' l + (-(Ph b (T l - Q l))) := by simp only [Q', T']; rw [map_sub]; ring
      have h2 : (-(Ph b (T l - Q l))).totalDegree < D l := by rw [totalDegree_neg]; exact Ph_deg (hD l) (hTQ l)
      obtain ⟨c, hc⟩ : ∃ c, a l = c + 1 := ⟨a l - 1, by have := ha l; omega⟩
      obtain ⟨r', h3, h4⟩ := pow_lead (hT' l) h2 c
      refine ⟨r', ?_, ?_⟩
      · simp only [f]; rw [h1, hc]; exact h3
      · rw [← hc, hDa] at h4; exact h4) (by omega) hf0
    exact v2.trans e5
  have w6 : dm (Ideal.span (Set.range Q')) = (∏ i, b i) * dm (Ideal.span (Set.range Q)) := w2 u1
  refine ⟨u1, le_antisymm ?_ ?_⟩
  · refine (Nat.mul_le_mul_left _ u2).trans ?_
    rw [← s3]; exact r3.le
  · rw [← w6]
    refine Nat.le_of_mul_le_mul_left ?_ hap
    rw [hprod, ← w5]; exact w4

/-- the multiplicity of the point `z` for the ideal `I`: the dimension of the local ring at `z` of the quotient by `I` (the denominators are the classes of the polynomials that are not 0 at `z`) -/
noncomputable def mltI (I : Ideal (MvPolynomial (Fin n) ℂ)) (z : Fin n → ℂ) : ℕ :=
  finrank ℂ (Localization (Submonoid.map (Ideal.Quotient.mk I) ((Submonoid.comap (eval z) (nonZeroDivisors ℂ)))))

/-- the multiplicity of `z` as a common zero of `Q_1, ..., Q_n` -/
noncomputable def mlt (Q : Fin n → MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ) : ℕ := mltI (Ideal.span (Set.range Q)) z

theorem mlt_eq (Q : Fin n → MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ) : PARKDEGEN.mult (fun i => Q i + X i) z = mlt Q z := by
  have h1 : PARKSTRONG.pideal (fun i => Q i + X i) = Ideal.span (Set.range Q) := by
    unfold PARKSTRONG.pideal; congr 2; funext i; ring
  have h2 : PARKDEGEN.mult (fun i => Q i + X i) z = mltI (PARKSTRONG.pideal fun i => Q i + X i) z := by
    have h3 : PARKDEGEN.denom (fun i => Q i + X i) z = Submonoid.map (Ideal.Quotient.mk (PARKSTRONG.pideal fun i => Q i + X i)) (Submonoid.comap (eval z) (nonZeroDivisors ℂ)) := by
      unfold PARKDEGEN.denom
      congr 1
      ext p; rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]; rfl
    unfold PARKDEGEN.mult mltI
    rw [h3]
  rw [h2, h1]; rfl

theorem mem_VT (Q : Fin n → MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ) : z ∈ VT (fun i => Q i + X i) ↔ ∀ l, eval z (Q l) = 0 := by
  refine forall_congr' fun i => ?_
  rw [map_add, eval_X]; constructor <;> intro h <;> linear_combination h

theorem fd_pideal {Q : Fin n → MvPolynomial (Fin n) ℂ} (h : Fd (Ideal.span (Set.range Q))) : Module.Finite ℂ (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal fun i => Q i + X i) := by
  have h1 : PARKSTRONG.pideal (fun i => Q i + X i) = Ideal.span (Set.range Q) := by
    unfold PARKSTRONG.pideal; congr 2; funext i; ring
  rw [h1]; exact h

/-- **Lemma 5.5 (weighted form of the theorem of Bezout).** `z_1, ..., z_r` have the weights `b_1, ..., b_r ≥ 1`, no monomial of `Q_l` has a weight greater than `D_l ≥ 1`, and `Q_l⁺` is the part of
`Q_l` of the weight `D_l`. If 0 is the only common zero of the `Q_l⁺`, then `Q_1, ..., Q_r` have exactly `∏ D_l / ∏ b_l` common zeros, counted with multiplicity. -/
theorem lemma_wbezout {r : ℕ} {b D : Fin r → ℕ} (hb : ∀ i, 1 ≤ b i) (hD : ∀ l, 1 ≤ D l) (Q : Fin r → MvPolynomial (Fin r) ℂ) (hQ : ∀ l, ∀ m ∈ (Q l).support, Finsupp.weight b m ≤ D l)
    (h0 : ∀ z : Fin r → ℂ, (∀ l, eval z (weightedHomogeneousComponent b (D l) (Q l)) = 0) → z = 0) :
    {z : Fin r → ℂ | ∀ l, eval z (Q l) = 0}.Finite ∧ ((∑ᶠ z ∈ {z : Fin r → ℂ | ∀ l, eval z (Q l) = 0}, mlt Q z : ℕ) : ℚ) = (∏ l, (D l : ℚ)) / ∏ i, (b i : ℚ) := by
  classical
  obtain ⟨hF, hdim⟩ := wbezout_dim hb hD Q (fun l m hm => by rw [← wt_eq]; exact hQ l m hm) h0
  set T : Fin r → MvPolynomial (Fin r) ℂ := fun i => Q i + X i with hT
  haveI := fd_pideal hF
  have hset : {z : Fin r → ℂ | ∀ l, eval z (Q l) = 0} = VT T := Set.ext fun z => (mem_VT Q z).symm
  have hfr : finrank ℂ (MvPolynomial (Fin r) ℂ ⧸ PARKSTRONG.pideal T) = dm (Ideal.span (Set.range Q)) := by
    have h1 : PARKSTRONG.pideal T = Ideal.span (Set.range Q) := by unfold PARKSTRONG.pideal; congr 2; funext i; simp only [hT]; ring
    rw [h1]; rfl
  haveI : IsArtinianRing (MvPolynomial (Fin r) ℂ ⧸ PARKSTRONG.pideal T) := IsArtinianRing.of_finite ℂ _
  haveI : Fintype (MaximalSpectrum (MvPolynomial (Fin r) ℂ ⧸ PARKSTRONG.pideal T)) := Fintype.ofFinite _
  let g : VT T → MaximalSpectrum (MvPolynomial (Fin r) ℂ ⧸ PARKSTRONG.pideal T) := fun v => PARKDEGEN.mx T v.1 v.2
  have hg : Function.Bijective g := ⟨fun v v' h => Subtype.ext (PARKDEGEN.mx_inj T v.2 v'.2 h), fun m => by
    obtain ⟨v, hv, h⟩ := PARKDEGEN.mx_surj T m; exact ⟨⟨v, hv⟩, h⟩⟩
  haveI : Finite (VT T) := Finite.of_injective g hg.1
  have hZ : (VT T).Finite := Set.toFinite _
  haveI : Fintype (VT T) := hZ.fintype
  have hsum : ∑ᶠ z ∈ VT T, mlt Q z = dm (Ideal.span (Set.range Q)) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hZ, ← hfr, ← PARKDEGEN.sum_loc_eq, ← hg.sum_comp fun m => finrank ℂ (Localization.AtPrime m.asIdeal), ← Finset.sum_coe_sort]
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun v => hZ.mem_toFinset) _ _ fun v => ?_
    rw [← mlt_eq]; exact PARKDEGEN.mult_eq T v.1 (hZ.mem_toFinset.mp v.2)
  rw [hset, hsum]
  refine ⟨hZ, ?_⟩
  rw [eq_div_iff (Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (Nat.one_le_iff_ne_zero.mp (hb i))), mul_comm]
  exact_mod_cast hdim

end Printed

end ComplexParking
