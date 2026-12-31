/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.ShortProofs.AppendixBEndNode

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Linear spaces without a system

Printed source: the same appendix, the subsection "Linear spaces without a system", with the statements (1) to (4).

=== HAND PROOF
H is a linear space of fields of the degree m without a system, so each element of H has a zero that is not 0. Let A_1, .., A_N span H.
1. (exists_cone) By elimination the general element tau_1 A_1 + .. + tau_N A_N, with independent variables tau_i, has a zero y, not 0, over an algebraic closure of
C(tau). We can take one coordinate of y equal to 1. Let X be one more variable and P the ideal of the polynomials f with f(X y) = 0. K = KK P is the zero set of P
in C^n. P is a prime ideal (IsConeOf.prime) and holds the homogeneous components of its elements, so K is an irreducible cone (IsConeOf.smul_mem).
2. (IsConeOf.zero) Each T = sum t_i A_i in H has a zero in K, not 0: otherwise the forms T_j and the homogeneous components of generators of P have only the common zero 0;
a valuation ring over the point tau = t then shows y = 0.
3. (IsConeOf.dim), property (1). Let z be in K and r = dim H(z). Take r of the A_i with independent values at z. Then their values at X y are independent
(lift_indep: a determinant that is not 0 at z). So the equation of y gives r of the tau_i as rational functions of X y and the other tau_i. As X, tau_1, .., tau_N
are independent, N + 1 <= trdeg C(X y) + N - r. So dim K >= 1 + r.
4. (IsConeOf.gradient), property (2). Let A_i = grad p_i with p_i of the degree L. By Euler's formula sum tau_i p_i(y) = 0. Differentiate this in tau_i along y: as
sum tau_j grad p_j(y) = 0, it follows that p_i(y) = 0. So p_i is 0 on K, and (grad p_i(z), z) = L p_i(z) = 0.
5. (IsConeOf.functional), property (3). H is the kernel of Upsilon on B. Let G in B have Upsilon(G) = 1. If G(y) were a combination of the A_i(y), then for a new variable
s the general element s G + sum (tau_i - s v_i) A_i of B would have the zero y, and so each element of B would have a zero that is not 0; but B has a system.
So G(X y) is no combination of the A_i(X y) over C(X y), and there is a vector nu with entries in C(X y) with (nu, A_i(X y)) = 0 and (nu, G(X y)) = 1. Write nu with
a common denominator b. These are polynomial relations modulo P. So at each z in K with b(z) not 0 the vector nu(z) has the property.
(IsConeOf.dim_space) dim B(z) <= dim H(z) + 1 <= dim K.
6. (gradient_system), property (4). Suppose that no gradient of an invariant of the degree kh + 2 is a system, and take K for this space H. By 4 each invariant of this degree is 0 on
K. The library has a system T = sum g_i grad f_i. As P is prime, g_i or f_i is 0 on K. So on K the field T is equal to the gradient of the sum of the g_i f_i over
the i for which g_i is not 0 on K. This gradient has a zero in K that is not 0, and T has not, a contradiction.

=== FIDELITY
* exists_cone, IsConeOf.prime, IsConeOf.smul_mem, IsConeOf.zero: the construction of K before (1). IsConeOf.dim: (1). IsConeOf.gradient: (2).
IsConeOf.functional and IsConeOf.dim_space: (3). gradient_system: (4).
Differences:
- The print takes K from an irreducible component of the incidence variety. Here K is the closure of the multiples of the zero of the general element. This is the
cone over the image of a component that is mapped onto H, given by its general point; the proof does not speak of components.
- The dimension of K is the transcendence degree of the coordinate ring C[x]/P.
- The count of the dimensions of the fibres in (1) is the count of the transcendence degrees in 3. The derivative along the incidence variety in (2) is the derivative in the
parameters in 4. The comparison of vector bundles in (3) is the general element of B in 5.
- (1) and the inequality of (3) are proved for all points z of K, and the print states them for general points. In (3) "general" means: outside the zero set of one polynomial b that is not
0 on K.
No published theorem is a hypothesis.

=== STATEMENTS
This file has no numbered statement of the paper. It is one of the four files of the proof of Proposition B.1 along Appendix B; the proposition is in `AppendixBNotReduced.lean`.
The reader saw the Lean statements without their comments and without the paper; the words SAME and STRONGER are the result of a comparison of that reading with the print.
* gradient_system : statement (4) of Section B.3. D is a record of basic invariants of a finite group W of real orthogonal matrices, with the number h, and M >= 1 (the k of the print). Then some invariant of the degree Mh + 2 has a gradient whose only zero is 0. The gradient commutes with W and has the degree Mh + 1, so it is a system.
  Reader: STRONGER
-/

noncomputable section

open Module Matrix NCL MvPolynomial NRK2 PARKRANGE

namespace AppendixB

variable {n : ℕ}

/-- a field whose only zero is `0` -/
def IsSys (T : Fields n) : Prop := ∀ z : Fin n → ℂ, (∀ j, eval z (T j) = 0) → z = 0

/-- the zero set in `ℂ^n` of an ideal -/
def KK (P : Ideal (Pol n)) : Set (Fin n → ℂ) := {z | ∀ f ∈ P, eval z f = 0}

/-- the value of a field at a point -/
def ev (z : Fin n → ℂ) : Fields n →ₗ[ℂ] (Fin n → ℂ) where
  toFun T := fun j => eval z (T j)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' c T := funext fun j => by simp [smul_eq_C_mul]

/-- Hilbert's theorem: the ideal of all polynomials that are `0` on the zero set of a prime ideal is this ideal -/
theorem mem_of_vanish {P : Ideal (Pol n)} (hP : P.IsPrime) {f : Pol n} (h : ∀ z ∈ KK P, eval z f = 0) : f ∈ P := by
  have h1 : f ∈ P.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro z hz
    have := h z fun g hg => by simpa using hz g hg
    simpa using this
  rwa [hP.radical] at h1

theorem exists_point {P : Ideal (Pol n)} (hP : P.IsPrime) {f : Pol n} (h : f ∉ P) : ∃ z ∈ KK P, eval z f ≠ 0 := by
  by_contra hc
  push Not at hc
  exact h (mem_of_vanish hP hc)

section Generic

variable {ι : Type} [Fintype ι]

abbrev tau (i : ι) : Om ι := algebraMap (MvPolynomial ι ℂ) (Om ι) (X i)
/-- `y` is a zero of the general member of the family `A` -/
def Van (A : ι → Fields n) (y : Fin n → Om ι) : Prop := ∀ j, ∑ i, tau i * aeval y (A i j) = 0
def Spans (H : Submodule ℂ (Fields n)) (A : ι → Fields n) : Prop := ∀ T ∈ H, ∃ t : ι → ℂ, ∑ a, t a • A a = T

/-- the field with one more variable -/
abbrev Fx (ι : Type) := FractionRing (Polynomial (Om ι))
def kap (ι : Type) : Om ι →ₐ[ℂ] Fx ι :=
  (IsScalarTower.toAlgHom ℂ (Polynomial (Om ι)) (Fx ι)).comp (IsScalarTower.toAlgHom ℂ (Om ι) (Polynomial (Om ι)))
def TT0 (ι : Type) : Fx ι := algebraMap (Polynomial (Om ι)) (Fx ι) Polynomial.X
/-- the general point of the cone over `y` -/
def eta (y : Fin n → Om ι) : Fin n → Fx ι := fun j => TT0 ι * kap ι (y j)

theorem kap_def (z : Om ι) : kap ι z = algebraMap (Polynomial (Om ι)) (Fx ι) (Polynomial.C z) := rfl

theorem TT0_ne : TT0 ι ≠ 0 := by
  rw [TT0, Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact Polynomial.X_ne_zero

theorem eta_hom (y : Fin n → Om ι) {f : Pol n} {k : ℕ} (hf : f.IsHomogeneous k) : aeval (eta y) f = TT0 ι ^ k * kap ι (aeval y f) := by
  rw [show eta y = fun j => TT0 ι * (fun j => kap ι (y j)) j from rfl, hom_aeval hf]
  congr 1
  rw [← AlgHom.comp_apply, comp_aeval]

theorem eta_zero (y : Fin n → Om ι) {f : Pol n} {k : ℕ} (hf : f.IsHomogeneous k) : aeval (eta y) f = 0 ↔ aeval y f = 0 := by
  rw [eta_hom y hf, mul_eq_zero, map_eq_zero, or_iff_right (pow_ne_zero _ TT0_ne)]

theorem pow_coeff {R : Type*} [Field R] (g : ℕ → R) (S : Finset ℕ) (h : ∑ i ∈ S, Polynomial.C (g i) * Polynomial.X ^ i = 0) {k : ℕ} (hk : k ∈ S) :
    g k = 0 := by
  have h2 := congrArg (Polynomial.lcoeff R k) h
  rw [map_sum, map_zero, Finset.sum_eq_single k (fun i _ hi => by simp [Polynomial.coeff_X_pow, Ne.symm hi]) (fun h => absurd hk h)] at h2
  simpa using h2

/-- the homogeneous components of a relation between the coordinates of `η` are relations -/
theorem eta_comp (y : Fin n → Om ι) {f : Pol n} (hf : aeval (eta y) f = 0) (k : ℕ) : aeval y (homogeneousComponent k f) = 0 := by
  have h1 : ∑ i ∈ Finset.range (f.totalDegree + 1), Polynomial.C (aeval y (homogeneousComponent i f)) * Polynomial.X ^ i = (0 : Polynomial (Om ι)) := by
    apply IsFractionRing.injective (Polynomial (Om ι)) (Fx ι)
    rw [map_zero, ← hf]
    conv_rhs => rw [← sum_homogeneousComponent f]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eta_hom y (homogeneousComponent_isHomogeneous i f), map_mul, map_pow, mul_comm]; rfl
  by_cases hk : k ∈ Finset.range (f.totalDegree + 1)
  · exact pow_coeff (fun i => aeval y (homogeneousComponent i f)) _ h1 hk
  · rw [homogeneousComponent_eq_zero _ _ (by simpa using hk), map_zero]

end Generic

/-- `P` is the ideal of the cone `𝒦` of a linear space `ℋ` of fields of degree `m`: the general member of `ℋ` has a zero `y ≠ 0`
over a larger field, and `P` holds the polynomials that are `0` at all multiples of `y`. -/
def IsConeOf (H : Submodule ℂ (Fields n)) (m : ℕ) (P : Ideal (Pol n)) : Prop :=
  (∀ T ∈ H, ∀ i, (T i).IsHomogeneous m) ∧
  ∃ (N : ℕ) (A : Fin N → Fields n) (y : Fin n → Om (Fin N)) (j0 : Fin n), (∀ a, A a ∈ H) ∧ Spans H A ∧ y j0 = 1 ∧ Van A y ∧
    P = RingHom.ker (aeval (eta y) : Pol n →ₐ[ℂ] Fx (Fin N))

variable {H B : Submodule ℂ (Fields n)} {m : ℕ} {P : Ideal (Pol n)}

/-- **The cone.** If no element of `ℋ` is a system, then there is a cone `𝒦` of `ℋ`. -/
theorem exists_cone (hh : ∀ T ∈ H, ∀ i, (T i).IsHomogeneous m) (hn : ¬ ∃ T ∈ H, IsSys T) : ∃ P, IsConeOf H m P := by
  have h1 : (Submodule.pi Set.univ fun _ : Fin n => homogeneousSubmodule (Fin n) ℂ m).FG :=
    Submodule.fg_pi fun _ => homogeneousSubmodule_fg (Fin n) ℂ _
  have h2 : H.FG := isNoetherian_submodule.mp (isNoetherian_of_fg_of_noetherian _ h1) _ fun T hT j _ => hh T hT j
  obtain ⟨N, A, hA⟩ := Submodule.fg_iff_exists_fin_generating_family.mp h2
  have hm : ∀ a, A a ∈ H := fun a => hA ▸ Submodule.subset_span ⟨a, rfl⟩
  obtain ⟨y, hy, hz⟩ := generic_zero A (fun t => by
    by_contra hc
    refine hn ⟨∑ i, t i • A i, H.sum_mem (fun a _ => H.smul_mem (t a) (hm a)), fun z hz => ?_⟩
    by_contra hne
    exact hc ⟨z, hne, fun j => by simpa only [Finset.sum_apply, Pi.smul_apply, map_sum, smul_eval] using hz j⟩)
  obtain ⟨j0, hj0⟩ : ∃ j, y j ≠ 0 := by
    by_contra hc; push Not at hc; exact hy (funext hc)
  refine ⟨_, hh, N, A, fun j => (y j0)⁻¹ * y j, j0, hm, ?_, inv_mul_cancel₀ hj0, ?_, rfl⟩
  · intro T hT
    rw [← hA] at hT
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).mp hT
  · intro j
    have h3 : ∀ a, aeval (fun j => (y j0)⁻¹ * y j) (A a j) = (y j0)⁻¹ ^ m * aeval y (A a j) := fun a => hom_aeval (hh _ (hm a) j) _ _
    simp only [h3]
    rw [← mul_zero ((y j0)⁻¹ ^ m), ← hz j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring

/-- `𝒦` is irreducible. -/
theorem IsConeOf.prime (h : IsConeOf H m P) : P.IsPrime := by
  obtain ⟨-, N, A, y, j0, -, -, -, -, rfl⟩ := h
  exact RingHom.ker_isPrime _

theorem IsConeOf.comp (h : IsConeOf H m P) {f : Pol n} (hf : f ∈ P) (k : ℕ) : homogeneousComponent k f ∈ P := by
  obtain ⟨-, N, A, y, j0, -, -, -, -, rfl⟩ := h
  rw [RingHom.mem_ker] at hf ⊢
  exact (eta_zero y (homogeneousComponent_isHomogeneous k f)).mpr (eta_comp y hf k)

/-- `𝒦` is a cone. -/
theorem IsConeOf.smul_mem (h : IsConeOf H m P) {z : Fin n → ℂ} (hz : z ∈ KK P) (c : ℂ) : c • z ∈ KK P := by
  intro f hf
  rw [← sum_homogeneousComponent f, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Dat.hom_eval (homogeneousComponent_isHomogeneous i f), hz _ (h.comp hf i), mul_zero]

/-- a general member of a family that has only the zero `0` on the zero set of finitely many forms -/
theorem generic_ne' {Ω : Type*} [Field Ω] [Algebra ℂ Ω] {ι σ : Type*} [Fintype ι] [Fintype σ] (τ : ι → Ω) (hτ : AlgebraicIndependent ℂ τ)
    (Θ : ι → Fin n → MvPolynomial (Fin n) ℂ) (m : ℕ) (hΘ : ∀ a j, (Θ a j).IsHomogeneous m)
    (f : σ → MvPolynomial (Fin n) ℂ) (kf : σ → ℕ) (hf : ∀ s, (f s).IsHomogeneous (kf s)) (t : ι → ℂ)
    (h0 : ∀ x : Fin n → ℂ, (∀ j, ∑ a, t a * eval x (Θ a j) = 0) → (∀ s, eval x (f s) = 0) → x = 0)
    (y : Fin n → Ω) (hy : ∀ j, ∑ a, τ a * aeval y (Θ a j) = 0) (hfy : ∀ s, aeval y (f s) = 0) : y = 0 := by
  classical
  by_contra hy0
  let φ : MvPolynomial ι ℂ →+* Ω := (aeval τ).toRingHom
  have hφ : Function.Injective φ := hτ
  let I : Ideal φ.range := (RingHom.ker (eval t)).map φ.rangeRestrict
  have hI : I ≠ ⊤ := by
    intro h
    have h1 : (1 : φ.range) ∈ I := h ▸ Submodule.mem_top
    obtain ⟨r, hr, hr1⟩ := (Ideal.mem_map_iff_of_surjective φ.rangeRestrict φ.rangeRestrict_surjective).mp h1
    have h2 : φ r = φ 1 := by rw [map_one]; exact congrArg Subtype.val hr1
    rw [hφ h2, RingHom.mem_ker, map_one] at hr
    exact one_ne_zero hr
  obtain ⟨V, hAV, hIV⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have hc : ∀ c : ℂ, algebraMap ℂ Ω c ∈ V := fun c => hAV ⟨C c, by simp [φ]⟩
  have ht : ∀ a, V.valuation (algebraMap ℂ Ω (t a) - τ a) < 1 := fun a => by
    rw [← ValuationSubring.mem_nonunits_iff]
    refine hIV ⟨φ.rangeRestrict (C (t a) - X a), Ideal.mem_map_of_mem _ (by simp [RingHom.mem_ker]), ?_⟩
    change φ (C (t a) - X a) = _
    simp [φ]
  obtain ⟨j0, h1, h2⟩ := exists_max V y hy0
  let T : σ ⊕ Fin n → MvPolynomial (Fin n) ℂ := Sum.elim f (fun j => ∑ a, C (t a) * Θ a j)
  obtain ⟨s, hs⟩ := val_ne T (fun x hx => h0 x (fun j => by simpa [T] using hx (Sum.inr j)) (fun s => by simpa [T] using hx (Sum.inl s)))
    V hc (fun j => (y j0)⁻¹ * y j) h2 j0 (inv_mul_cancel₀ h1)
  refine hs ?_
  cases s with
  | inl s =>
    change V.valuation (aeval _ (f s)) < 1
    rw [hom_aeval (hf s), hfy, mul_zero, map_zero]; exact zero_lt_one
  | inr j =>
    change V.valuation (aeval _ (∑ a, C (t a) * Θ a j)) < 1
    have h3 : ∑ a, τ a * aeval (fun j => (y j0)⁻¹ * y j) (Θ a j) = 0 := by
      have : ∀ a, aeval (fun j => (y j0)⁻¹ * y j) (Θ a j) = (y j0)⁻¹ ^ m * aeval y (Θ a j) := fun a => hom_aeval (hΘ a j) _ _
      simp only [this]
      rw [← mul_zero ((y j0)⁻¹ ^ m), ← hy j, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    have h4 : aeval (fun j => (y j0)⁻¹ * y j) (∑ a, C (t a) * Θ a j) =
        ∑ a, (algebraMap ℂ Ω (t a) - τ a) * aeval (fun j => (y j0)⁻¹ * y j) (Θ a j) := by
      simp only [map_sum, map_mul, sub_mul, Finset.sum_sub_distrib, h3, sub_zero, aeval_C]
    rw [h4]
    refine Valuation.map_sum_lt _ one_ne_zero fun a _ => ?_
    rw [map_mul]
    exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).mpr (mem_aeval V hc _ h2 _))).trans_lt (ht a)

/-- **Every element of `ℋ` has a zero in `𝒦 \\ {0}`.** -/
theorem IsConeOf.zero (h : IsConeOf H m P) {T : Fields n} (hT : T ∈ H) : ∃ z ∈ KK P, z ≠ 0 ∧ ∀ j, eval z (T j) = 0 := by
  classical
  have hcomp := fun {f} (hf : f ∈ P) k => h.comp hf k
  obtain ⟨hh, N, A, y, j0, hm, hs, hy1, hv, hP⟩ := h
  by_contra hcon
  push Not at hcon
  obtain ⟨S, hS⟩ := (isNoetherian_def.mp (inferInstance : IsNoetherian (Pol n) (Pol n))) P
  obtain ⟨t, rfl⟩ := hs T hT
  let σ := Σ g : S, Fin (g.1.totalDegree + 1)
  let f : σ → Pol n := fun s => homogeneousComponent s.2 s.1.1
  have hSP : ∀ g : S, g.1 ∈ P := fun g => hS ▸ Submodule.subset_span g.2
  have h1 := generic_ne' (fun a => tau a) (tau_indep _) A m (fun a j => hh _ (hm a) j) f (fun s => s.2)
    (fun s => homogeneousComponent_isHomogeneous _ _) t (fun x hx hf => by
      by_contra hx0
      have hxK : x ∈ KK P := by
        have h3 : P ≤ RingHom.ker (eval x) := by
          rw [← hS]
          refine Ideal.span_le.mpr fun g hg => ?_
          change eval x g = 0
          rw [← sum_homogeneousComponent g, map_sum]
          exact Finset.sum_eq_zero fun i hi => hf ⟨⟨g, hg⟩, ⟨i, by simpa using hi⟩⟩
        exact fun f hf => h3 hf
      obtain ⟨j, hj⟩ := hcon x hxK hx0
      exact hj (by simpa only [Finset.sum_apply, Pi.smul_apply, map_sum, smul_eval] using hx j)) y hv (fun s => by
      have h3 := hSP s.1
      rw [hP, RingHom.mem_ker] at h3
      exact eta_comp y h3 _)
  rw [h1] at hy1
  exact zero_ne_one hy1

/-! ### Property (1): the dimension -/

theorem exists_dual {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {κ : Type*} [Fintype κ] {v : κ → V}
    (hv : LinearIndependent K v) : ∃ g : V →ₗ[K] (κ → K), ∀ k, g (v k) = fun i => by classical exact if i = k then 1 else 0 := by
  classical
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination K v) (LinearMap.ker_eq_bot'.mpr
    fun x hx => funext (Fintype.linearIndependent_iff.mp hv x (by simpa [Fintype.linearCombination_apply] using hx)))
  refine ⟨g, fun k => ?_⟩
  have h1 := LinearMap.congr_fun hg (Pi.single k 1)
  rw [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul] at h1
  rw [h1]; funext i; simp [Pi.single_apply]

theorem dual_apply {K : Type*} [Field K] {κ : Type*} (g : (Fin n → K) →ₗ[K] (κ → K)) (v : Fin n → K) (k : κ) :
    g v k = ∑ j, v j * g (Pi.single j 1) k := by
  classical
  conv_lhs => rw [← Finset.univ_sum_single v, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (Pi.single i (v i) : Fin n → K) = v i • Pi.single i 1 := by ext j; simp [Pi.single_apply]
  rw [h1, map_smul]; rfl

/-- fields with linearly independent values at one point of the zero set have linearly independent values at the general point -/
theorem lift_indep {F : Type*} [Field F] [Algebra ℂ F] {η : Fin n → F} (hP : P = RingHom.ker (aeval η : Pol n →ₐ[ℂ] F))
    {κ : Type*} [Fintype κ] {T : κ → Fields n} {z : Fin n → ℂ} (hz : z ∈ KK P) (hT : LinearIndependent ℂ fun k => ev z (T k)) :
    LinearIndependent F fun k => (fun j => aeval η (T k j)) := by
  classical
  obtain ⟨g, hg⟩ := exists_dual hT
  let M : Matrix κ κ (Pol n) := of fun k k' => ∑ j, T k' j * C (g (Pi.single j 1) k)
  have h1 : eval z M.det = 1 := by
    rw [RingHom.map_det]
    have : (eval z).mapMatrix M = 1 := by
      ext k k'
      have h2 := congrFun (hg k') k
      rw [dual_apply] at h2
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M, of_apply, map_sum, map_mul, eval_C, Matrix.one_apply]
      exact h2
    rw [this, det_one]
  have h3 : aeval η M.det ≠ 0 := fun h => by
    have h4 : M.det ∈ P := by rw [hP]; exact h
    rw [hz _ h4] at h1; exact zero_ne_one h1
  rw [Fintype.linearIndependent_iff]
  intro x hx
  have h5 : (aeval η : Pol n →ₐ[ℂ] F).toRingHom.mapMatrix M *ᵥ x = 0 := by
    funext k
    simp only [mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, M, of_apply, map_sum, map_mul, Finset.sum_mul, Pi.zero_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h6 := congrFun hx j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h6
    rw [← zero_mul ((aeval η : Pol n →ₐ[ℂ] F).toRingHom (C (g (Pi.single j 1) k))), ← h6, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k' _ => by change aeval η _ * _ * _ = _ * aeval η _ * _; ring
  have h7 := Matrix.eq_zero_of_mulVec_eq_zero (by rw [← RingHom.map_det]; exact h3) h5
  exact fun i => congrFun h7 i

theorem spans_map {ι : Type} [Fintype ι] {A : ι → Fields n} (hm : ∀ a, A a ∈ H) (hs : Spans H A) (z : Fin n → ℂ) :
    H.map (ev z) = Submodule.span ℂ (Set.range fun i => ev z (A i)) := by
  apply le_antisymm
  · rintro _ ⟨T, hT, rfl⟩
    obtain ⟨t, rfl⟩ := hs T hT
    rw [map_sum]
    exact Submodule.sum_mem _ fun i _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨_, hm i, rfl⟩

/-- the parameters of the general member and one more variable are algebraically independent -/
theorem params_indep (N : ℕ) : AlgebraicIndependent ℂ (fun o : Option (Fin N) => o.elim (TT0 (Fin N)) fun i => kap (Fin N) (tau i)) := by
  have h1 := (indep_line (fun i : Fin N => tau i) (tau_indep (Fin N)) 0).map' (f := IsScalarTower.toAlgHom ℂ (Polynomial (Om (Fin N))) (Fx (Fin N)))
    (IsFractionRing.injective _ _)
  convert h1 using 1
  funext o
  cases o with
  | none => rfl
  | some i => simp [kap_def]

/-- the elements of a field that are algebraic over a subalgebra form a subfield -/
def algSub {F : Type*} [Field F] [Algebra ℂ F] (S : Set F) : Subfield F where
  carrier := {x | IsAlgebraic (Algebra.adjoin ℂ S) x}
  mul_mem' h h' := h.mul h'
  one_mem' := isAlgebraic_one
  add_mem' h h' := h.add h'
  zero_mem' := isAlgebraic_zero
  neg_mem' h := h.neg
  inv_mem' _ h := h.inv

/-- **(1)** `dim 𝒦 ≥ 1 + dim ℋ(z)`. The dimension of the irreducible cone `𝒦` is the transcendence degree of its coordinate ring. -/
theorem IsConeOf.dim (h : IsConeOf H m P) {z : Fin n → ℂ} (hz : z ∈ KK P) :
    ((1 + finrank ℂ (H.map (ev z)) : ℕ) : Cardinal) ≤ Algebra.trdeg ℂ (Pol n ⧸ P) := by
  classical
  have hprime := h.prime
  obtain ⟨hh, N, A, y, j0, hm, hs, hy1, hv, hP⟩ := h
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℂ (fun i => ev z (A i))
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hr : finrank ℂ (H.map (ev z)) = Fintype.card κ := by
    rw [spans_map hm hs, ← hspan, finrank_span_eq_card hli]
  have hF := lift_indep hP hz (T := fun k => A (a k)) hli
  set η := eta y with hη
  let F := Fx (Fin N)
  let τ' : Fin N → F := fun i => kap (Fin N) (tau i)
  let S : Set F := Set.range η ∪ τ' '' (Set.range a)ᶜ
  let K' := algSub S
  have hsub : ∀ x ∈ Algebra.adjoin ℂ S, x ∈ K' := fun x hx => isAlgebraic_algebraMap (⟨x, hx⟩ : Algebra.adjoin ℂ S)
  have hηK : ∀ f : Pol n, aeval η f ∈ K' := fun f => hsub _ (by
    have h1 : aeval η f ∈ Algebra.adjoin ℂ (Set.range η) := by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨f, rfl⟩
    exact Algebra.adjoin_mono Set.subset_union_left h1)
  have hτK : ∀ i, i ∉ Set.range a → τ' i ∈ K' := fun i hi => hsub _ (Algebra.subset_adjoin (Or.inr ⟨i, hi, rfl⟩))
  have heq : ∀ j, ∑ i, τ' i * aeval η (A i j) = 0 := fun j => by
    have h1 : ∀ i, τ' i * aeval η (A i j) = TT0 (Fin N) ^ m * kap (Fin N) (tau i * aeval y (A i j)) := fun i => by
      rw [hη, eta_hom y (hh _ (hm i) j), map_mul]; ring
    rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.mul_sum, ← map_sum, hv j, map_zero, mul_zero]
  -- the parameters of an independent part of the family are rational in the other ones and the point
  have hall : ∀ i, τ' i ∈ K' := by
    let v : κ → Fin n → K' := fun k j => ⟨aeval η (A (a k) j), hηK _⟩
    have hv' : LinearIndependent K' v := by
      rw [Fintype.linearIndependent_iff]
      intro x hx
      have h1 := Fintype.linearIndependent_iff.mp hF (fun k => (x k : F)) (by
        funext j
        have h2 := congrArg (Subtype.val : K' → F) (congrFun hx j)
        simpa [v, Finset.sum_apply] using h2)
      exact fun i => Subtype.ext (h1 i)
    obtain ⟨g, hg⟩ := exists_dual hv'
    intro i
    by_cases hi : i ∈ Set.range a
    · obtain ⟨k, rfl⟩ := hi
      let c : Fin n → F := fun j => (g (Pi.single j 1) k : K')
      have hc : ∀ j, c j ∈ K' := fun j => (g (Pi.single j 1) k).2
      have hd : ∀ k', ∑ j, aeval η (A (a k') j) * c j = if k = k' then 1 else 0 := fun k' => by
        have h1 := congrFun (hg k') k
        rw [dual_apply] at h1
        have h2 := congrArg (Subtype.val : K' → F) h1
        rw [apply_ite (Subtype.val : K' → F)] at h2
        simpa [v, c] using h2
      have h1 : ∑ i, τ' i * ∑ j, aeval η (A i j) * c j = 0 := by
        simp only [Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun j _ => by rw [← Finset.sum_mul, heq, zero_mul]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (a k)), hd k, ite_eq_left rfl, mul_one] at h1
      rw [eq_neg_of_add_eq_zero_left h1]
      refine K'.neg_mem (K'.sum_mem fun i hi => ?_)
      by_cases hi' : i ∈ Set.range a
      · obtain ⟨k', rfl⟩ := hi'
        have : k ≠ k' := by rintro rfl; simp at hi
        rw [hd, ite_eq_right this, mul_zero]; exact K'.zero_mem
      · exact K'.mul_mem (hτK i hi') (K'.sum_mem fun j _ => K'.mul_mem (hηK _) (hc j))
    · exact hτK i hi
  have hT0 : TT0 (Fin N) ∈ K' := by
    have h1 := hηK (X j0)
    rwa [aeval_X, hη, eta, hy1, map_one, mul_one] at h1
  let M := AlgebraicIndependent.matroid ℂ F
  let E1 : Set F := Set.range (fun o : Option (Fin N) => o.elim (TT0 (Fin N)) τ')
  have hE1 : M.Indep E1 := AlgebraicIndependent.matroid_indep_iff.mpr (params_indep N).coe_range
  have hE1c : E1.encard = ((N + 1 : ℕ) : ℕ∞) := by
    change (Set.range (fun o : Option (Fin N) => o.elim (TT0 (Fin N)) τ')).encard = _
    rw [← Set.image_univ, (params_indep N).injective.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card]
    simp
  have hcl : E1 ⊆ M.closure S := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨o, rfl⟩
    cases o with
    | none => exact hT0
    | some i => exact hall i
  obtain ⟨I, hI⟩ := M.exists_isBasis (Set.range η) (Set.subset_univ _)
  have hIfin : I.Finite := (Set.finite_range η).subset hI.subset
  have hle : ((N + 1 : ℕ) : ℕ∞) ≤ I.encard + ((Set.range a)ᶜ).encard := by
    calc ((N + 1 : ℕ) : ℕ∞) = M.eRk E1 := by rw [hE1.eRk_eq_encard, hE1c]
      _ ≤ M.eRk (M.closure S) := M.eRk_mono hcl
      _ = M.eRk S := M.eRk_closure_eq S
      _ ≤ M.eRk (Set.range η) + M.eRk (τ' '' (Set.range a)ᶜ) := M.eRk_union_le_eRk_add_eRk _ _
      _ ≤ I.encard + ((Set.range a)ᶜ).encard := by
        rw [← hI.encard_eq_eRk]
        gcongr
        exact (M.eRk_le_encard _).trans (Set.encard_image_le _ _)
  have hcard : 1 + Fintype.card κ ≤ I.ncard := by
    rw [← hIfin.cast_ncard_eq, ← (Set.toFinite _).cast_ncard_eq, ← Nat.cast_add, Nat.cast_le, Set.ncard_compl, Nat.card_eq_fintype_card,
      Fintype.card_fin, ← Set.image_univ, Set.ncard_image_of_injective _ ha, Set.ncard_univ, Nat.card_eq_fintype_card] at hle
    have : Fintype.card κ ≤ N := by simpa using Fintype.card_le_of_injective a ha
    omega
  rw [hr]
  refine (Nat.cast_le.mpr hcard).trans ?_
  -- the coordinates in `I` come from the coordinate ring
  let θ : Pol n ⧸ P →ₐ[ℂ] F := Ideal.Quotient.liftₐ P (aeval η) (fun f hf => by rw [hP] at hf; exact hf)
  have hj : ∀ i : I, ∃ j, η j = i := fun i => hI.subset i.2
  choose j hj using hj
  have h1 : AlgebraicIndependent ℂ (fun i : I => (Ideal.Quotient.mk P (X (j i)) : Pol n ⧸ P)) := by
    refine AlgebraicIndependent.of_comp θ ?_
    have h3 : (⇑θ ∘ fun i : I => (Ideal.Quotient.mk P (X (j i)) : Pol n ⧸ P)) = fun i : I => id (i : F) := by
      funext i
      change aeval η (X (j i)) = _
      rw [aeval_X, hj]; rfl
    rw [h3]
    exact AlgebraicIndependent.matroid_indep_iff.mp hI.indep
  have h2 := h1.lift_cardinalMk_le_trdeg
  rw [Cardinal.lift_id, Cardinal.lift_id] at h2
  have : Finite I := hIfin
  rwa [← Nat.cast_card, Nat.card_coe_set_eq] at h2

/-! ### Property (2): gradients -/

/-- **(2)** If `ℋ` consists of gradients, then `(S(z), z) = 0` for `S ∈ ℋ` and `z ∈ 𝒦`. The equation of the general zero is
multiplied by the coordinates of `y` (Euler's formula) and differentiated in the parameters. -/
theorem IsConeOf.gradient (h : IsConeOf H m P) {L : ℕ} (hL : 0 < L) (hg : ∀ T ∈ H, ∃ p : Pol n, p.IsHomogeneous L ∧ T = gr p)
    {S : Fields n} (hS : S ∈ H) {z : Fin n → ℂ} (hz : z ∈ KK P) : ev z S ⬝ᵥ z = 0 := by
  classical
  obtain ⟨hh, N, A, y, j0, hm, hs, hy1, hv, hP⟩ := h
  choose p hp hA using fun a => hg _ (hm a)
  -- the potentials are 0 at the general zero
  have hzero : ∑ b, tau b * aeval y (p b) = 0 := by
    apply mul_left_cancel₀ (show (L : Om (Fin N)) ≠ 0 by exact_mod_cast hL.ne')
    rw [mul_zero, Finset.mul_sum]
    have h1 (b : Fin N) : (L : Om (Fin N)) * (tau b * aeval y (p b)) = ∑ j, tau b * aeval y (A b j) * y j := by
      rw [mul_left_comm, ← euler_aeval (hp b), Finset.mul_sum, hA]
      exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
    simp only [h1]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => by rw [← Finset.sum_mul, hv j, zero_mul]
  have hpot : ∀ i, aeval y (p i) = 0 := fun i => by
    obtain ⟨δ, hδ⟩ := exists_der i
    have dh := congrArg δ hzero
    rw [map_sum, map_zero] at dh
    simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib] at dh
    have h1 : ∑ b, tau b * δ (aeval y (p b)) = 0 := by
      simp only [der_aeval, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj := hv j
      simp only [hA, gr] at hj
      rw [← Finset.sum_mul, hj, zero_mul]
    rw [h1, zero_add, Finset.sum_eq_single i] at dh
    · simpa [tau, hδ] using dh
    · intro b _ hb
      rw [tau, hδ, pderiv_X_of_ne hb, map_zero, mul_zero]
    · simp
  obtain ⟨t, rfl⟩ := hs S hS
  have hK : ∀ i, eval z (p i) = 0 := fun i => hz _ (by rw [hP, RingHom.mem_ker]; exact (eta_zero y (hp i)).mpr (hpot i))
  rw [map_sum, sum_dotProduct]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, smul_dotProduct, hA]
  have h2 := Dat.euler_eval (hp i) z
  rw [hK, mul_zero, dotProduct_comm] at h2
  rw [show ev z (gr (p i)) ⬝ᵥ z = 0 from h2, smul_zero]

/-! ### Property (3): a hyperplane of a space with a system -/

/-- **(3), first part.** Let `ℋ` be the kernel of a linear form `Υ` on a space `ℬ` that contains a system, `Υ ≠ 0` on `ℬ`. For all points `z` of `𝒦`
outside the zero set of a polynomial `b` that is not `0` on `𝒦`, there is a vector `ν` with `Υ(T) = (ν, T(z))` for all `T ∈ ℬ`. -/
theorem IsConeOf.functional (h : IsConeOf H m P) (Υ : Fields n →ₗ[ℂ] ℂ) (hB : ∀ T ∈ B, ∀ i, (T i).IsHomogeneous m)
    (hH : ∀ T, T ∈ H ↔ T ∈ B ∧ Υ T = 0) (hsys : ∃ S ∈ B, IsSys S) (hG : ∃ G ∈ B, Υ G ≠ 0) :
    ∃ b, b ∉ P ∧ ∀ z ∈ KK P, eval z b ≠ 0 → ∃ ν : Fin n → ℂ, ∀ T ∈ B, Υ T = ν ⬝ᵥ ev z T := by
  classical
  have hprime := h.prime
  obtain ⟨hh, N, A, y, j0, hm, hs, hy1, hv, hP⟩ := h
  obtain ⟨G, hG, hG1⟩ : ∃ G ∈ B, Υ G = 1 := by
    obtain ⟨G, h1, h2⟩ := hG
    exact ⟨(Υ G)⁻¹ • G, B.smul_mem _ h1, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ h2]⟩
  have hy : y ≠ 0 := fun h0 => by rw [h0] at hy1; exact zero_ne_one hy1
  -- the value of `G` at the general zero is no combination of the values of `ℋ`
  have hno : ∀ t : Fin N → Om (Fin N), (Matrix.of fun j a => aeval y (A a j)) *ᵥ t ≠ fun j => aeval y (G j) := by
    intro v h0
    obtain ⟨S, hS, hSs⟩ := hsys
    obtain ⟨t, ht⟩ := hs (S - Υ S • G) ((hH _).mpr ⟨B.sub_mem hS (B.smul_mem _ hG), by rw [map_sub, map_smul, hG1, smul_eq_mul, mul_one, sub_self]⟩)
    refine no_line _ (tau_indep _) A G m (fun a => hh _ (hm a)) (hB G hG) y hy hv v ?_ (Υ S) t ?_
    · intro j
      rw [← congrFun h0 j]
      simp only [mulVec, dotProduct, of_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · intro z hz'
      apply hSs z
      intro j
      have h1 := congrArg (fun F : Fields n => eval z (F j)) ht
      simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, map_sub, map_sum, smul_eval] at h1
      linear_combination hz' j - h1
  obtain ⟨ξ, hξ, hξ'⟩ := exists_dot _ _ hno 1
  -- the coordinate field of the cone
  let L := FractionRing (Pol n ⧸ P)
  let ζ : Fin n → L := fun j => algebraMap (Pol n ⧸ P) L (Ideal.Quotient.mk P (X j))
  have hζ : ∀ f : Pol n, aeval ζ f = algebraMap (Pol n ⧸ P) L (Ideal.Quotient.mk P f) := fun f => by
    have h1 : (aeval ζ : Pol n →ₐ[ℂ] L) = (IsScalarTower.toAlgHom ℂ (Pol n ⧸ P) L).comp (Ideal.Quotient.mkₐ ℂ P) :=
      MvPolynomial.algHom_ext fun j => by rw [aeval_X]; rfl
    exact DFunLike.congr_fun h1 f
  let g : Pol n ⧸ P →+* Fx (Fin N) := Ideal.Quotient.lift P (aeval (eta y) : Pol n →ₐ[ℂ] Fx (Fin N)).toRingHom (fun f hf => by rw [hP] at hf; exact hf)
  have hg : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem, hP]; exact hx
  let θ : L →+* Fx (Fin N) := IsFractionRing.lift hg
  have hθ : ∀ f : Pol n, θ (aeval ζ f) = aeval (eta y) f := fun f => by
    rw [hζ]; exact IsFractionRing.lift_algebraMap hg _
  have hno' : ∀ t : Fin N → L, (Matrix.of fun j a => aeval ζ (A a j)) *ᵥ t ≠ fun j => aeval ζ (G j) := by
    intro t h0
    have h1 : ∀ j, ∑ a, aeval (eta y) (A a j) * θ (t a) = aeval (eta y) (G j) := fun j => by
      have h2 := congrArg θ (congrFun h0 j)
      simp only [mulVec, dotProduct, of_apply, map_sum, map_mul, hθ] at h2
      exact h2
    have h3 : ∑ j, aeval (eta y) (G j) * kap _ (ξ j) = TT0 (Fin N) ^ m := by
      have h4 := congrArg (kap (Fin N)) hξ
      simp only [dotProduct, map_sum, map_mul, map_one] at h4
      rw [← mul_one (TT0 (Fin N) ^ m), ← h4, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [eta_hom y (hB G hG j)]; ring
    have h5 : ∀ a, ∑ j, aeval (eta y) (A a j) * kap _ (ξ j) = 0 := fun a => by
      have h4 := congrArg (kap (Fin N)) (hξ' (Pi.single a 1))
      rw [mulVec_single_one] at h4
      simp only [dotProduct, map_sum, map_mul, map_zero, Matrix.col_apply, of_apply] at h4
      rw [← mul_zero (TT0 (Fin N) ^ m), ← h4, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [eta_hom y (hh _ (hm a) j)]; ring
    refine pow_ne_zero m TT0_ne (h3.symm.trans ?_)
    simp only [← h1, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← mul_zero (θ (t a)), ← h5 a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨ν, hν, hν'⟩ := exists_dot _ _ hno' 1
  -- a common denominator
  obtain ⟨⟨b0, hb0⟩, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (Pol n ⧸ P)) ν
  choose c0 hc0 using hb
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b0
  choose c hc using fun j => Ideal.Quotient.mk_surjective (c0 j)
  have hcν : ∀ j, aeval ζ (c j) = aeval ζ b * ν j := fun j => by
    rw [hζ, hζ, hc, hc0]; exact Algebra.smul_def _ _
  have hmem : ∀ f : Pol n, aeval ζ f = 0 → f ∈ P := fun f hf => by
    rw [hζ, map_eq_zero_iff _ (IsFractionRing.injective _ _)] at hf
    exact Ideal.Quotient.eq_zero_iff_mem.mp hf
  have r1 : ∑ j, c j * G j - b ∈ P := hmem _ (by
    rw [map_sub, map_sum, sub_eq_zero, ← mul_one (aeval ζ b), ← hν, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul, hcν]; ring)
  have r2 : ∀ a, ∑ j, c j * A a j ∈ P := fun a => hmem _ (by
    have h4 := hν' (Pi.single a 1)
    rw [mulVec_single_one] at h4
    rw [map_sum, ← mul_zero (aeval ζ b), ← h4, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul, hcν]; simp only [Matrix.col_apply, of_apply]; ring)
  refine ⟨b, fun hbP => ?_, fun z hz hbz => ⟨fun j => (eval z b)⁻¹ * eval z (c j), fun T hT => ?_⟩⟩
  · exact nonZeroDivisors.ne_zero hb0 (Ideal.Quotient.eq_zero_iff_mem.mpr hbP)
  · have s1 : ∑ j, eval z (c j) * eval z (G j) = eval z b := by
      have h4 := hz _ r1
      rw [map_sub, sub_eq_zero, map_sum] at h4
      rw [← h4]; exact Finset.sum_congr rfl fun j _ => (map_mul _ _ _).symm
    have s2 : ∀ a, ∑ j, eval z (c j) * eval z (A a j) = 0 := fun a => by
      have h4 := hz _ (r2 a)
      rw [map_sum] at h4
      rw [← h4]; exact Finset.sum_congr rfl fun j _ => (map_mul _ _ _).symm
    obtain ⟨t, ht⟩ := hs (T - Υ T • G) ((hH _).mpr ⟨B.sub_mem hT (B.smul_mem _ hG), by rw [map_sub, map_smul, hG1, smul_eq_mul, mul_one, sub_self]⟩)
    have h5 : ∀ j, eval z (T j) = Υ T * eval z (G j) + ∑ a, t a * eval z (A a j) := fun j => by
      have h6 := congrArg (fun F : Fields n => eval z (F j)) ht
      simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, map_sub, map_sum, smul_eval] at h6
      linear_combination -h6
    change Υ T = ∑ j, (eval z b)⁻¹ * eval z (c j) * eval z (T j)
    have h7 : ∑ j, eval z (c j) * eval z (T j) = Υ T * eval z b := by
      simp only [h5, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      rw [Finset.sum_comm, ← s1, Finset.mul_sum]
      have h8 : ∑ a, ∑ j, eval z (c j) * (t a * eval z (A a j)) = 0 := Finset.sum_eq_zero fun a _ => by
        rw [← mul_zero (t a), ← s2 a, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h8, add_zero]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [mul_assoc, ← Finset.mul_sum, h7]
    field_simp

/-- **(3), second part.** `dim 𝒦 ≥ dim ℬ(z)`. -/
theorem IsConeOf.dim_space (h : IsConeOf H m P) (Υ : Fields n →ₗ[ℂ] ℂ) (hH : ∀ T, T ∈ H ↔ T ∈ B ∧ Υ T = 0)
    (hG : ∃ G ∈ B, Υ G ≠ 0) {z : Fin n → ℂ} (hz : z ∈ KK P) :
    ((finrank ℂ (B.map (ev z)) : ℕ) : Cardinal) ≤ Algebra.trdeg ℂ (Pol n ⧸ P) := by
  refine le_trans ?_ (h.dim hz)
  rw [Nat.cast_le]
  obtain ⟨G, hG, hG1⟩ := hG
  have h1 : B.map (ev z) ≤ H.map (ev z) ⊔ Submodule.span ℂ {ev z G} := by
    rintro _ ⟨T, hT, rfl⟩
    have h2 : T = (T - (Υ T / Υ G) • G) + (Υ T / Υ G) • G := by rw [sub_add_cancel]
    rw [h2, map_add]
    refine Submodule.add_mem_sup ⟨_, (hH _).mpr ⟨B.sub_mem hT (B.smul_mem _ hG), ?_⟩, rfl⟩ ?_
    · rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hG1, sub_self]
    · rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have h2 := Submodule.finrank_mono h1
  have h3 := Submodule.finrank_add_le_finrank_add_finrank (H.map (ev z)) (Submodule.span ℂ {ev z G})
  have h4 : finrank ℂ (Submodule.span ℂ {ev z G}) ≤ 1 := (finrank_span_le_card {ev z G}).trans (by simp)
  omega

/-! ### Property (4): a gradient system -/

/-- the gradients of the invariants of one degree -/
def gradSpace {W : Type} [Group W] [Fintype W] (D : Dat (Fin n) W) (L : ℕ) : Submodule ℂ (Fields n) where
  carrier := {T | ∃ f ∈ Inv D.p L, T = gr f}
  zero_mem' := ⟨0, (Inv D.p L).zero_mem, by funext j; simp [gr]⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, (Inv D.p L).add_mem hf hg, by funext j; simp [gr]⟩
  smul_mem' := by
    rintro c _ ⟨f, hf, rfl⟩
    exact ⟨c • f, (Inv D.p L).smul_mem c hf, by funext j; simp [gr, smul_eq_C_mul, pderiv_C_mul]⟩

/-- **(4)** There is a system that is the gradient of an invariant of degree `kh + 2`. -/
theorem gradient_system {W : Type} [Group W] [Fintype W] (D : Dat (Fin n) W) {M : ℕ} (hM : 1 ≤ M) :
    ∃ f ∈ Inv D.p (M*D.h+2), IsSys (gr f) := by
  classical
  by_contra hc
  obtain ⟨P, hP⟩ := exists_cone (H := gradSpace D (M*D.h+2)) (m := M*D.h+1) (by
    rintro _ ⟨f, hf, rfl⟩ j
    exact hf.1.pderiv (i := j)) (by
    rintro ⟨_, ⟨f, hf, rfl⟩, h⟩
    exact hc ⟨f, hf, h⟩)
  have hprime := hP.prime
  -- every invariant of this degree is 0 on the cone
  have hvan : ∀ f ∈ Inv D.p (M*D.h+2), f ∈ P := fun f hf => mem_of_vanish hprime fun z hz => by
    have h1 := hP.gradient (L := M*D.h+2) (by omega) (by rintro _ ⟨f, hf, rfl⟩; exact ⟨f, hf.1, rfl⟩) (S := gr f) ⟨f, hf, rfl⟩ hz
    have h2 := Dat.euler_eval hf.1 z
    rw [dotProduct_comm] at h2
    exact (mul_eq_zero.mp (h2.symm.trans h1)).resolve_left (by exact_mod_cast (by omega : M*D.h+2 ≠ 0))
  let p := fun i => gM D M i * D.p i
  have hp : ∀ i, p i ∈ Inv D.p (M*D.h+2) := fun i => (eM_ge D hM i) ▸ Inv.mul (gM_mem D M i) (gen' D.hom i)
  let U := ∑ i, if gM D M i ∈ P then 0 else p i
  have hU : U ∈ Inv D.p (M*D.h+2) := Submodule.sum_mem _ fun i _ => by
    split_ifs
    · exact Submodule.zero_mem _
    · exact hp i
  obtain ⟨z, hz, hz0, hzU⟩ := hP.zero (T := gr U) ⟨U, hU, rfl⟩
  apply hz0
  refine gM_zero D M z fun j => ?_
  rw [← hzU j]
  simp only [TH, gr, U, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [map_mul, hz _ h]; simp
  · have h1 : eval z (D.p i) = 0 := hz _ ((hprime.mem_or_mem (hvan _ (hp i))).resolve_left h)
    simp only [p, Derivation.leibniz, smul_eq_mul, map_add, map_mul, h1, zero_mul, add_zero]

end AppendixB
