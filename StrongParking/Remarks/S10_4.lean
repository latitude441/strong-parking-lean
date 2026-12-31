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
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Remark 10.4 of "The Strong Parking Conjecture for reflection groups". The proof is the printed one.

Let k = m + 1, zeta = exp(2 pi i/h) and omega_0 = exp(2 pi i/(kh)), and let c have a regular eigenvector for zeta^(-1).

The count. By Theorem 3.1(3) for omega_0, the number of the elements of Park_c(k) that c g^k fixes is (kh + 1)^e, where e is the dimension of the space of the x with c x = omega_0^(-k) x = zeta^(-1) x. This space has the dimension 1 by Lemma 4.5. So the number is kh + 1. (iterate_mod: the exponent of g counts only modulo kh, because g^(kh) is the identity on Park_c(k).)

The fixed points in V^T. Let omega be a primitive root of unity of order kh such that omega^(-k) is not an eigenvalue of c. If omega^k c x = x with x != 0, then c x = omega^(-k) x, which is excluded. The point 0 is in V^T, because the coordinates of T have a positive degree.

No bijection. Suppose that an injective map Phi from Park_c(k) to V^T commutes with c and carries g to the multiplication by omega. It maps each fixed point of c g^k to a fixed point of omega^k c, so to 0. So c g^k has at most one fixed point. But it has kh + 1 > 1 of them.

=== STATEMENTS
* remark_10_4 : Let W be a finite irreducible complex reflection group with (D), with its basic invariants, basic fields, degrees and the number h, let c have a regular eigenvector for zeta^(-1), and let k = m + 1. (1) Exactly kh + 1 elements a of Park_c(k) have c g^k(a) = a. (2) Let omega be a primitive root of unity of order kh such that omega^(-k) is not an eigenvalue of c. For every system T of degree kh + 1 the only x in V^T with omega^k c x = x is 0, and there is no injective map from Park_c(k) to V^T that commutes with c and carries g to the multiplication by omega.
  Reader verdict: STRONGER. It also says that no injective map that commutes with c and carries g to omega exists.

Differences from the printed text. (1) The printed condition "if (6) fails" is the statement (6) of Theorem 10.1 for u: omega_0^u is the root omega, and (6) says that omega^(-k) is an eigenvalue of c. Here the condition is written for omega directly. (2) The sentence "one element shows it" is made exact by the last clause: the count for the element c g^k alone excludes a bijection. The clause is stronger than the printed one, because the map is only injective and commutes with c only.
-/

namespace StrongParking.Remark104

open MvPolynomial Module Matrix
open ComplexParking
open Printed
open Galois
open WellGen (IsRegEl)

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}

/-- Two powers of `g` with exponents that are equal modulo `k h` agree on the parking functions. -/
theorem iterate_mod {α : Type*} {g : α → α} {N : ℕ} {a : α} (ha : g^[N] a = a) {i j : ℕ} (hij : i ≡ j [MOD N]) : g^[i] a = g^[j] a := by
  have key : ∀ i, g^[i] a = g^[i % N] a := fun i => by
    conv_lhs => rw [← Nat.mod_add_div i N, Function.iterate_add_apply, Function.iterate_mul, Function.iterate_fixed ha]
  rw [key i, key j, hij]

/-- **Remark 10.4.** Let `k = m + 1`, let `c` be regular for `ζ⁻¹`. The element `c g^k` has `k h + 1` fixed points in `Park_c(k)`. Let `ω` be a primitive root of unity
of order `k h` such that `ω^(-k)` is not an eigenvalue of `c`. Then for every system `T` the only fixed point of `ω^k c` in `V^T` is `0`, and so there is no
injective map `Park_c(k) → V^T` that commutes with `c` and carries `g` to the multiplication by `ω`. -/
theorem remark_10_4 (S : Setting W f d θ ds last h) {c : W} (hc : HasReg W (ze h)⁻¹ c) (m : ℕ) :
    {a | a ∈ LPark c (m + 1) ∧ Ract c ((rotG c)^[m + 1] a) = a}.ncard = (m + 1) * h + 1 ∧
    ∀ ω : ℂ, IsPrimitiveRoot ω ((m + 1) * h) → ¬ IsEig c (ω ^ (m + 1))⁻¹ → ∀ T, IsSys W ((m + 1) * h + 1) T →
      {x | x ∈ FixT T ∧ ω ^ (m + 1) • mat c *ᵥ x = x} = {0} ∧
      ¬ ∃ Φ : Set W × (Fin (m + 2) → W) → (Fin n → ℂ), Set.MapsTo Φ (LPark c (m + 1)) (FixT T) ∧ Set.InjOn Φ (LPark c (m + 1)) ∧
        (∀ p ∈ LPark c (m + 1), Φ (Ract c p) = mat c *ᵥ Φ p) ∧ ∀ p ∈ LPark c (m + 1), Φ (rotG c p) = ω • Φ p := by
  have hh := S.h_pos
  have hω0 := om_prim hh m
  have hc0 : HasReg W (om (m + 1) h ^ (m + 1))⁻¹ c := by rw [om_pow_eq hh]; exact hc
  obtain ⟨-, -, -, h4, -, h6⟩ := theorem_main S.crg S.isDual m hω0 hc0
  have hcount : {a | a ∈ LPark c (m + 1) ∧ Ract c ((rotG c)^[m + 1] a) = a}.ncard = (m + 1) * h + 1 := by
    have h7 := h6 c ((m + 1 : ℕ) : ℤ)
    have e1 : om (m + 1) h ^ (-((m + 1 : ℕ) : ℤ)) = (ze h)⁻¹ := by rw [_root_.zpow_neg, zpow_natCast, om_pow_eq hh]
    have hreg : ∃ x : Fin n → ℂ, x ≠ 0 ∧ mat c *ᵥ x = (ze h)⁻¹ • x := by
      obtain ⟨v, hv, hv'⟩ := (hasReg_iff S _ c).1 hc
      obtain ⟨w, hw⟩ := S.fin.nontriv
      exact ⟨v, fun h0 => hw (hv w (by rw [h0, mulVec_zero])), hv'⟩
    rw [e1, (eigen_line S (ze_prim hh).inv hreg).1, pow_one] at h7
    rw [← h7]
    congr 1
    ext a
    refine and_congr_right fun ha => ?_
    rw [iterate_mod (h4 a ha).2.1 (j := ((((m + 1 : ℕ) : ℤ) : ZMod ((m + 1) * h))).val)]
    rw [Int.cast_natCast, ZMod.val_natCast]
    exact (Nat.mod_modEq _ _).symm
  refine ⟨hcount, fun ω hω he T hT => ?_⟩
  have hw0 : ω ≠ 0 := hω.ne_zero (by positivity)
  have hz : (0 : Fin n → ℂ) ∈ FixT T := funext fun i => by
    rw [MvPolynomial.eval_zero, constantCoeff_eq]
    exact (hT.2.1 i).coeff_eq_zero (by simp)
  have hfix : {x | x ∈ FixT T ∧ ω ^ (m + 1) • mat c *ᵥ x = x} = {0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hx => ?_, fun hx => hx ▸ ⟨hz, by simp⟩⟩
    by_contra h0
    exact he ⟨x, h0, by conv_rhs => rw [← hx.2, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hw0), one_smul]⟩
  refine ⟨hfix, ?_⟩
  rintro ⟨Φ, h1, h2, h3, h5⟩
  have hit : ∀ j, ∀ p ∈ LPark c (m + 1), (rotG c)^[j] p ∈ LPark c (m + 1) ∧ Φ ((rotG c)^[j] p) = ω ^ j • Φ p := by
    intro j
    induction j with
    | zero => intro p hp; exact ⟨hp, by simp⟩
    | succ j ih =>
      intro p hp
      rw [Function.iterate_succ_apply']
      exact ⟨(h4 _ (ih p hp).1).1, by rw [h5 _ (ih p hp).1, (ih p hp).2, smul_smul, pow_succ']⟩
  have hle : {a | a ∈ LPark c (m + 1) ∧ Ract c ((rotG c)^[m + 1] a) = a}.ncard ≤ 1 := by
    refine (Set.ncard_le_one (Set.finite_of_ncard_ne_zero (by rw [hcount]; omega))).2 ?_
    · intro a ha b hb
      have key : ∀ a ∈ {a | a ∈ LPark c (m + 1) ∧ Ract c ((rotG c)^[m + 1] a) = a}, Φ a = 0 := fun a ha => by
        have : Φ a ∈ {x | x ∈ FixT T ∧ ω ^ (m + 1) • mat c *ᵥ x = x} := by
          refine ⟨h1 ha.1, ?_⟩
          conv_rhs => rw [← ha.2, h3 _ (hit _ _ ha.1).1, (hit _ _ ha.1).2, mulVec_smul]
        rw [hfix] at this; exact this
      exact h2 ha.1 hb.1 ((key a ha).trans (key b hb).symm)
  rw [hcount] at hle
  have : 0 < (m + 1) * h := by positivity
  omega

end StrongParking.Remark104
