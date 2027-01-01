/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.CherednikZeros
public import StrongParking.Remarks.DunklSystemExists
public import StrongParking.Remarks.CountsForAllRoots
public import StrongParking.ShortProofs.S9_5
public import Library.Noncrossing.RotationNumbers

@[expose] public section
set_option autoImplicit false

/-!
# Lemma 9.6, Corollary 9.7 and Proposition 9.8 with no cited theorem

Place: the paper "The Strong Parking Conjecture for reflection groups", Section 9.2.

## Printed text

Before Lemma 9.6: "The work of Gordon on rational Cherednik algebras gives an injective linear map `ϑ` from `V^*` to the space of homogeneous polynomials of degree `p` in `ℂ[V]`. The map `ϑ` commutes with `W`, and all operators `D_a` vanish on its image. The image of `ϑ`
generates an ideal of finite codimension in `ℂ[V]`. Let `T_ϑ` be the polynomial map with `a(T_ϑ(x)) = ϑ(a)(x)`. It commutes with `W`, and 0 is its only zero, because the ideal has finite codimension. So `T_ϑ` is a system of degree `kh + 1`."
Lemma 9.6: "The map `ϑ` is unique up to a factor in `ℂ^*`. If `μ ∈ ℂ^*` and `ϑ_1 = μ^(kh) ϑ`, then `V^(T_ϑ) = μ V^(T_ϑ1)`. So the set `V^(T_ϑ)` with the actions of `W` and of multiplication by `ω` does not depend on the choice of `ϑ`, up to isomorphism."
Corollary 9.7: "The system `T_ϑ` is reduced. Let `c` and `ω` be as in Theorem 3.1, for example a Coxeter element and `ω = e^(2πi/(kh))`. Then there is a bijection `V^(T_ϑ) → Park_c(k)` that commutes with `W` and carries multiplication by `ω` to `g`."
Proposition 9.8: "(1) Let `W` satisfy (D), let `a^k = 1`, and let `π(x) = -a e_n`. Then `x` is a regular fixed point of `Θ`, and the eigenvalues of `dΘ(x)` are `1 + k d_1, …, 1 + k d_n`. (2) Let `W` be real. At every regular fixed point `x` of `T_ϑ` we have
`dT_ϑ(x) = (kh+1) id`. (3) Let `W` be real and `n ≥ 2`. Then `T_ϑ` is not a multiple of `Θ`."

## Hand proof

(a) Existence of `ϑ`: `DunklExists.vt_exists`. Start with the gradient of the flat invariant of degree 2 and go `k` times from the parameter `c` to `c + 1`.
(b) 0 is the only zero of `T_ϑ`: `CherednikZeros.only_zero`. If `T_ϑ(x) = 0` and `x ≠ 0`, the order `m` of the zero on a line through `x` is `κ` times an eigenvalue of `∑ (1 - r)`, `r ∈ W_x`, which is an algebraic integer. So `kh + 1` divides `m`, `T_ϑ` is invariant under the
translations by the multiples of `x`, and then it is constant, because `W` is irreducible.
(c) The finite codimension: the coordinates of `T_ϑ` have 0 as the only common zero, so by the theorem of Hilbert on zeros a power of each variable is in their ideal, and this ideal is in the ideal of the image of `ϑ`.
(d) Lemma 9.6 is the library theorem `lemma_dunkl` with (a). A multiple `μ ϑ`, `μ ≠ 0`, has the properties of `ϑ`, because they are linear.
(e) Corollary 9.7 is the library theorem `corollary_cherednik`, whose hypothesis on the finite codimension is (c). The example is `example_coxeter_short`.
(f) Proposition 9.8 (1) is `NewFields.theta_special`: with `s = π(x)` the differential of the equation `J(x)(Θ(x) - x) = P(s) R(s)` gives `J dΘ = diag(1 + k d_i) J`. As `J(x)` is invertible and `J(gx) g = J(x)`, no reflection fixes `x`. (2) and (3) are `DunklExists.spectra_real`.

## Fidelity

* The properties of `ϑ` are `IsVt`: linear and injective on `V^*` (identified with `V` by the form), values homogeneous of degree `kh + 1`, commutes with `W`, killed by the operators of Dunkl with the parameter `(kh + 1)/h`. The finite codimension is NOT a property in `IsVt`; it is proved.
So each theorem holds for each `ϑ` with the first printed properties, and it says that such a `ϑ` exists.
* `W` is a finite irreducible real reflection group in orthonormal coordinates (`RealW`). `Setting` is the standing setting: basic invariants `f` of degrees `d`, basic fields `θ`, `d_i + d*_i = h`. The theorems with `_real` have (D) with the number `h` (`IsDuality W h`) in its place,
and `real_duality` proves that each real `W` satisfies (D). `roots_exist` (module `DunklSystemExists`) proves that the `α_r` exist.
* `c` and `ω` as in Theorem 3.1: `ω` is a primitive root of unity of order `kh`, and `c` has an eigenvector on no mirror for the eigenvalue `ω^(-k)`. The last clause of `corollary_9_7` says that a Coxeter element and `ω = e^(2πi/(kh))` are an example.
* `k = m + 1` in 9.7 and 9.8. `Park_c(k)` is `LPark c (m + 1)`, the action of `W` is `Ract`, and `g` is `Rgen c`. Regular: no reflection of `W` fixes `x`. "The eigenvalues are" is a statement on the characteristic polynomial, so the multiplicities are included.
* `Θ` is the map of formula (5.9), and `T` in 9.8 is the list of its coordinates as polynomials; the theorem includes that this list exists and is a system of degree `kh + 1`. `M0`, `M1` are defined by `IsPencil`, and `pencil_exists` proves that they exist and are unique.

Differences from the print: none that make a statement weaker. No cited theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace StrongParking.CherednikSystem

open MvPolynomial Module Matrix
open ComplexParking ComplexParking.Printed
open NCL NCL.CRG NCL.CRG.Rp ComplexParking.WellGen

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}

section
variable [Fintype W] {α : W → Fin n → ℂ}

/-- **0 is the only zero of `T_ϑ`.** HAND PROOF: (b). FIDELITY. Printed: "0 is its only zero", with a cited reason. -/
theorem theta_zero (S : Setting W f d θ ds last h) (hR : RealW W) (hα : IsRoots α) {k : ℕ} {vt : (Fin n → ℂ) →ₗ[ℂ] MvPolynomial (Fin n) ℂ}
    (H : IsVt α (((k : ℂ) * h + 1) / h) (k * h + 1) vt) (x : Fin n → ℂ) (hx : ∀ s, eval x (Tv vt s) = 0) : x = 0 := by
  refine CherednikZeros.only_zero hR hα (Tv_equiv hR H) S.h_pos (fun s => H.hom _) (fun s => H.dunkl _) (s0 := last) (fun h0 => ?_) x hx
  have e2 : (Pi.single last 1 : Fin n → ℂ) = 0 := H.inj (by rw [map_zero]; exact h0)
  have := congrFun e2 last
  simp at this

/-- **The image of `ϑ` generates an ideal of finite codimension.** HAND PROOF: (c). FIDELITY. Printed, with a citation: "The image of `ϑ` generates an ideal of finite codimension in `ℂ[V]`." The Lean statement is for each `ϑ` with the other properties. -/
theorem finite_codimension (S : Setting W f d θ ds last h) (hR : RealW W) (hα : IsRoots α) {k : ℕ} {vt : (Fin n → ℂ) →ₗ[ℂ] MvPolynomial (Fin n) ℂ}
    (H : IsVt α (((k : ℂ) * h + 1) / h) (k * h + 1) vt) : FiniteDimensional ℂ (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range vt)) := by
  have h1 : Module.Finite ℂ (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range (Tv vt))) := C86.finite_quot (theta_zero S hR hα H)
  have h2 : Ideal.span (Set.range (Tv vt)) ≤ Ideal.span (Set.range vt) := Ideal.span_mono (by rintro _ ⟨s, rfl⟩; exact ⟨_, rfl⟩)
  exact Module.Finite.of_surjective (Ideal.Quotient.factorₐ ℂ h2).toLinearMap (Ideal.Quotient.factor_surjective h2)

/-- **The text before Lemma 9.6.** The map `ϑ` exists with all printed properties, and `T_ϑ` is a system of degree `kh + 1`. HAND PROOF: (a), (b), (c). FIDELITY. SAME as the printed text; `k = 0` is included. -/
theorem theta_exists (S : Setting W f d θ ds last h) (hR : RealW W) (hα : IsRoots α) (k : ℕ) :
    ∃ vt : (Fin n → ℂ) →ₗ[ℂ] MvPolynomial (Fin n) ℂ, IsVt α (((k : ℂ) * h + 1) / h) (k * h + 1) vt ∧
      FiniteDimensional ℂ (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range vt)) ∧ IsSys W (k * h + 1) (Tv vt) := by
  obtain ⟨vt, H⟩ := DunklExists.vt_exists S hR hα k
  exact ⟨vt, H, finite_codimension S hR hα H, fun w x => Tv_equiv hR H w x, fun s => H.hom _, theta_zero S hR hα H⟩

/-- **Lemma 9.6, all three sentences, with the existence.** HAND PROOF: (d). FIDELITY. First part: `ϑ` exists, and the maps with its properties are exactly the multiples `μ ϑ`, `μ ≠ 0`. Second part: `V^(T_ϑ) = μ V^(T_ϑ1)` for `ϑ_1 = μ^(kh) ϑ`. Third part: for two maps `ϑ`, `ϑ'` there is a bijection of the sets of fixed points that commutes with the matrices of `W` and with the multiplication by each number `ω`. -/
theorem lemma_9_6 (S : Setting W f d θ ds last h) (hR : RealW W) (hα : IsRoots α) {k : ℕ} (hk : 1 ≤ k) :
    (∃ vt : (Fin n → ℂ) →ₗ[ℂ] MvPolynomial (Fin n) ℂ, IsVt α ((k * h + 1 : ℂ) / h) (k * h + 1) vt ∧
      ∀ vt', IsVt α ((k * h + 1 : ℂ) / h) (k * h + 1) vt' ↔ ∃ μ : ℂ, μ ≠ 0 ∧ vt' = μ • vt) ∧
    (∀ vt vt1 : (Fin n → ℂ) →ₗ[ℂ] MvPolynomial (Fin n) ℂ, IsVt α ((k * h + 1 : ℂ) / h) (k * h + 1) vt → ∀ μ : ℂ, μ ≠ 0 → vt1 = μ ^ (k * h) • vt →
      FixT (Tv vt) = (fun x => μ • x) '' FixT (Tv vt1)) ∧
    ∀ vt vt' : (Fin n → ℂ) →ₗ[ℂ] MvPolynomial (Fin n) ℂ, IsVt α ((k * h + 1 : ℂ) / h) (k * h + 1) vt → IsVt α ((k * h + 1 : ℂ) / h) (k * h + 1) vt' →
      ∃ F : FixT (Tv vt') ≃ FixT (Tv vt), (∀ (w : W) (x y : FixT (Tv vt')), y.1 = mat w *ᵥ x.1 → (F y).1 = mat w *ᵥ (F x).1) ∧
        ∀ (ω : ℂ) (x y : FixT (Tv vt')), y.1 = ω • x.1 → (F y).1 = ω • (F x).1 := by
  obtain ⟨h1, h2, h3⟩ := lemma_dunkl S hR hα hk
  refine ⟨?_, h2, fun vt vt' H H' => ?_⟩
  · obtain ⟨vt, H⟩ := DunklExists.vt_exists S hR hα k
    refine ⟨vt, H, fun vt' => ⟨fun H' => h1 vt vt' H H', ?_⟩⟩
    rintro ⟨μ, hμ, rfl⟩
    refine ⟨fun a b hab => H.inj (smul_right_injective (MvPolynomial (Fin n) ℂ) hμ hab), fun b => ?_, fun w b x => ?_, fun b a x hx => ?_⟩
    · rw [LinearMap.smul_apply, smul_eq_C_mul]; simpa using (isHomogeneous_C (Fin n) μ).mul (H.hom b)
    · rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eval, smul_eval, H.equiv]
    · have h4 := H.dunkl b a x hx
      have e1 : ∑ j, a j * eval x (pderiv j ((μ • vt) b)) = μ * ∑ j, a j * eval x (pderiv j (vt b)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [LinearMap.smul_apply, Derivation.map_smul, smul_eval]; ring
      have e2 : ∀ r : W, eval x ((μ • vt) b) - eval (mat r *ᵥ x) ((μ • vt) b) = μ * (eval x (vt b) - eval (mat r *ᵥ x) (vt b)) := fun r => by
        rw [LinearMap.smul_apply, smul_eval, smul_eval]; ring
      simp only [e1, e2, mul_left_comm _ μ, ← Finset.mul_sum]
      linear_combination μ * h4
  · obtain ⟨μ, hμ, hb, hw, hω⟩ := h3 vt vt' H H'
    refine ⟨hb.equiv _, fun w x y hy => ?_, fun ω x y hy => ?_⟩
    · change μ • y.1 = mat w *ᵥ (μ • x.1)
      rw [hy, hw]
    · change μ • y.1 = ω • (μ • x.1)
      rw [hy, hω]

/-- **Corollary 9.7 with no cited theorem.** HAND PROOF: (e). FIDELITY. SAME as the print; the existence of `ϑ` is a part of the conclusion, and the finite codimension is not a hypothesis. -/
theorem corollary_9_7 (S : Setting W f d θ ds last h) (hR : RealW W) (hα : IsRoots α) (m : ℕ) :
    (∃ vt, IsVt α ((((m + 1 : ℕ) : ℂ) * h + 1) / h) ((m + 1) * h + 1) vt) ∧
    ∀ vt, IsVt α ((((m + 1 : ℕ) : ℂ) * h + 1) / h) ((m + 1) * h + 1) vt →
      IsSys W ((m + 1) * h + 1) (Tv vt) ∧ IsRed (Tv vt) ∧
      (∀ ω : ℂ, IsPrimitiveRoot ω ((m + 1) * h) → ∀ c : W, HasReg W (ω ^ (m + 1))⁻¹ c →
        ∃ Φ : (Fin n → ℂ) → Set W × (Fin (m + 2) → W), Set.BijOn Φ (FixT (Tv vt)) (LPark c (m + 1)) ∧
          (∀ w : W, ∀ x ∈ FixT (Tv vt), mat w *ᵥ x ∈ FixT (Tv vt) ∧ Φ (mat w *ᵥ x) = Ract w (Φ x)) ∧
          (∀ x ∈ FixT (Tv vt), ω • x ∈ FixT (Tv vt) ∧ Φ (ω • x) = Rgen c (Φ x))) ∧
      ∀ c : W, ShortProofs.S9_5.IsCoxEl W c → ∀ ω : ℂ, ω = Complex.exp (2 * Real.pi * Complex.I / (((m + 1 : ℕ) : ℂ) * h)) →
        IsPrimitiveRoot ω ((m + 1) * h) ∧ HasReg W (ω ^ (m + 1))⁻¹ c := by
  refine ⟨DunklExists.vt_exists S hR hα (m + 1), fun vt H => ?_⟩
  obtain ⟨h1, h2, h3⟩ := corollary_cherednik S hR hα m H (finite_codimension S hR hα H)
  exact ⟨h1, h2, h3, fun c hc ω hω => ShortProofs.S9_5.example_coxeter_short S hR hc m hω⟩

omit [Fintype W] in
/-- **Proposition 9.8 (1).** HAND PROOF: (f). FIDELITY. SAME as the print, for each `k ≥ 1`; `Θ` is given by the polynomials `T`. -/
theorem proposition_9_8_one (S : Setting W f d θ ds last h) {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (hM : IsPencil f θ last M0 M1) {k : ℕ} (hk : 1 ≤ k) :
    ∃ T : Fin n → MvPolynomial (Fin n) ℂ, (∀ x, Pm T x = Theta f θ last h M0 M1 k x) ∧ IsSys W (k * h + 1) T ∧
      ∀ a : ℂ, a ^ k = 1 → ∀ x, Pm f x = (-a) • en last →
        x ∈ FixT T ∧ Regular W x ∧ (dT T x).charpoly = ∏ i, (Polynomial.X - Polynomial.C (1 + (k : ℂ) * d i)) := by
  obtain ⟨T, h1, h2, -, -⟩ := proposition_map S hM hk
  refine ⟨T, h1, h2, fun a ha x hx => ?_⟩
  obtain ⟨h3, hdet, -, h4⟩ := NewFields.theta_special S hM hk h1 ha hx
  refine ⟨h3, fun g hg h5 => ?_, h4⟩
  have h6 := NewQuotient.jac_act S g x
  rw [h5] at h6
  have h7 : mat g = 1 := by
    have h8 := congrArg (fun M => (Jac f x)⁻¹ * M) h6
    simpa [← Matrix.mul_assoc, nonsing_inv_mul _ hdet] using h8
  have h8 : (1 - mat g).rank = 1 := hg
  rw [h7, sub_self, Matrix.rank_zero] at h8; exact zero_ne_one h8

/-- **Proposition 9.8 (1), (2), (3) in one statement**, `k = m + 1`. HAND PROOF: (f). FIDELITY. SAME as the print; the existence of `ϑ` is a part of the conclusion. -/
theorem proposition_9_8 (S : Setting W f d θ ds last h) {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (hM : IsPencil f θ last M0 M1) (m : ℕ) :
    ∃ T : Fin n → MvPolynomial (Fin n) ℂ, (∀ x, Pm T x = Theta f θ last h M0 M1 (m + 1) x) ∧ IsSys W ((m + 1) * h + 1) T ∧
      -- (1)
      (∀ a : ℂ, a ^ (m + 1) = 1 → ∀ x, Pm f x = (-a) • en last →
        x ∈ FixT T ∧ Regular W x ∧ (dT T x).charpoly = ∏ i, (Polynomial.X - Polynomial.C (1 + ((m + 1 : ℕ) : ℂ) * d i))) ∧
      (RealW W → IsRoots α →
        (∃ vt, IsVt α ((((m + 1 : ℕ) : ℂ) * h + 1) / h) ((m + 1) * h + 1) vt) ∧
        ∀ vt, IsVt α ((((m + 1 : ℕ) : ℂ) * h + 1) / h) ((m + 1) * h + 1) vt →
          -- (2)
          (∀ x ∈ FixT (Tv vt), Regular W x → dT (Tv vt) x = (((m + 1 : ℕ) : ℂ) * h + 1) • (1 : Matrix (Fin n) (Fin n) ℂ)) ∧
          -- (3)
          (2 ≤ n → ∀ μ : ℂ, Tv vt ≠ fun i => C μ * T i)) := by
  obtain ⟨T, h1, h2, h3⟩ := proposition_9_8_one S hM (Nat.succ_pos m)
  refine ⟨T, h1, h2, h3, fun hR hα => ?_⟩
  obtain ⟨h4, h5⟩ := DunklExists.spectra_real S hM hR hα m
  exact ⟨h4, fun vt H => ⟨(h5 vt H).1, fun hn μ => (h5 vt H).2 hn T h1 μ⟩⟩

end

/-- Each finite irreducible real reflection group satisfies (D) for some `h ≥ 1`. HAND PROOF: `W` is the group of the matrices of a real reflection group (`real_form`), and for it `d_i + d*_i = h` with `h` the order of a Coxeter element (library). FIDELITY: Section 3.3 of the paper says this. -/
theorem real_duality (hR : RealW W) : ∃ h, 1 ≤ h ∧ IsDuality W h := by
  obtain ⟨W₀, hW₀, ⟨c, hc⟩, rfl⟩ := DunklExists.real_form hR
  have := hW₀.fin
  refine ⟨orderOf c, orderOf_pos c, HXP6R95Aux.dual hW₀ hc⟩

section duality
variable [Fintype W] {α : W → Fin n → ℂ}

/-- `theta_exists` from the group and (D) alone. HAND PROOF: a group with (D) has the data of the setting (`setting_ex`). FIDELITY: as `theta_exists`. -/
theorem theta_exists_real (hR : RealW W) (hD : IsDuality W h) (hα : IsRoots α) (k : ℕ) :
    ∃ vt : (Fin n → ℂ) →ₗ[ℂ] MvPolynomial (Fin n) ℂ, IsVt α (((k : ℂ) * h + 1) / h) (k * h + 1) vt ∧
      FiniteDimensional ℂ (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range vt)) ∧ IsSys W (k * h + 1) (Tv vt) := by
  obtain ⟨f, d, θ, ds, last, S⟩ := GapSieve.setting_ex hR.crg hD
  exact theta_exists S hR hα k

/-- **Lemma 9.6 from the group and (D) alone.** HAND PROOF: `setting_ex` and `lemma_9_6`. FIDELITY: as `lemma_9_6`. -/
theorem lemma_9_6_real (hR : RealW W) (hD : IsDuality W h) (hα : IsRoots α) {k : ℕ} (hk : 1 ≤ k) :
    (∃ vt : (Fin n → ℂ) →ₗ[ℂ] MvPolynomial (Fin n) ℂ, IsVt α ((k * h + 1 : ℂ) / h) (k * h + 1) vt ∧
      ∀ vt', IsVt α ((k * h + 1 : ℂ) / h) (k * h + 1) vt' ↔ ∃ μ : ℂ, μ ≠ 0 ∧ vt' = μ • vt) ∧
    (∀ vt vt1 : (Fin n → ℂ) →ₗ[ℂ] MvPolynomial (Fin n) ℂ, IsVt α ((k * h + 1 : ℂ) / h) (k * h + 1) vt → ∀ μ : ℂ, μ ≠ 0 → vt1 = μ ^ (k * h) • vt →
      FixT (Tv vt) = (fun x => μ • x) '' FixT (Tv vt1)) ∧
    ∀ vt vt' : (Fin n → ℂ) →ₗ[ℂ] MvPolynomial (Fin n) ℂ, IsVt α ((k * h + 1 : ℂ) / h) (k * h + 1) vt → IsVt α ((k * h + 1 : ℂ) / h) (k * h + 1) vt' →
      ∃ F : FixT (Tv vt') ≃ FixT (Tv vt), (∀ (w : W) (x y : FixT (Tv vt')), y.1 = mat w *ᵥ x.1 → (F y).1 = mat w *ᵥ (F x).1) ∧
        ∀ (ω : ℂ) (x y : FixT (Tv vt')), y.1 = ω • x.1 → (F y).1 = ω • (F x).1 := by
  obtain ⟨f, d, θ, ds, last, S⟩ := GapSieve.setting_ex hR.crg hD
  exact lemma_9_6 S hR hα hk

/-- **Corollary 9.7 from the group and (D) alone.** HAND PROOF: `setting_ex` and `corollary_9_7`. FIDELITY: as `corollary_9_7`. -/
theorem corollary_9_7_real (hR : RealW W) (hD : IsDuality W h) (hα : IsRoots α) (m : ℕ) :
    (∃ vt, IsVt α ((((m + 1 : ℕ) : ℂ) * h + 1) / h) ((m + 1) * h + 1) vt) ∧
    ∀ vt, IsVt α ((((m + 1 : ℕ) : ℂ) * h + 1) / h) ((m + 1) * h + 1) vt →
      IsSys W ((m + 1) * h + 1) (Tv vt) ∧ IsRed (Tv vt) ∧
      (∀ ω : ℂ, IsPrimitiveRoot ω ((m + 1) * h) → ∀ c : W, HasReg W (ω ^ (m + 1))⁻¹ c →
        ∃ Φ : (Fin n → ℂ) → Set W × (Fin (m + 2) → W), Set.BijOn Φ (FixT (Tv vt)) (LPark c (m + 1)) ∧
          (∀ w : W, ∀ x ∈ FixT (Tv vt), mat w *ᵥ x ∈ FixT (Tv vt) ∧ Φ (mat w *ᵥ x) = Ract w (Φ x)) ∧
          (∀ x ∈ FixT (Tv vt), ω • x ∈ FixT (Tv vt) ∧ Φ (ω • x) = Rgen c (Φ x))) ∧
      ∀ c : W, ShortProofs.S9_5.IsCoxEl W c → ∀ ω : ℂ, ω = Complex.exp (2 * Real.pi * Complex.I / (((m + 1 : ℕ) : ℂ) * h)) →
        IsPrimitiveRoot ω ((m + 1) * h) ∧ HasReg W (ω ^ (m + 1))⁻¹ c := by
  obtain ⟨f, d, θ, ds, last, S⟩ := GapSieve.setting_ex hR.crg hD
  exact corollary_9_7 S hR hα m

end duality

end StrongParking.CherednikSystem
