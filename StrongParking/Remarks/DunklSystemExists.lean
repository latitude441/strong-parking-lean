/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FlatStructure.Existence
public import StrongParking.Remarks.CherednikNotMultiple
public import StrongParking.Remarks.TextFlats
public import StrongParking.Remarks.TextRecord
public import StrongParking.Remarks.FrobeniusStructure

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option autoImplicit false

/-!
# The map `ϑ` of the Cherednik system exists: Proposition 9.8 (2), (3) without a cited theorem

Place: the paper "The Strong Parking Conjecture for reflection groups", Section 9 (Lemma 9.6 and Proposition 9.8).

## Printed text

Before Lemma 9.6: "For `r ∈ R` let `α_r` be a vector orthogonal to the mirror of `r` with `(α_r, α_r) = 2`. […] The work of Gordon on rational Cherednik algebras gives an injective linear map `ϑ` from `V^*` to the space of homogeneous polynomials of degree `p` in `ℂ[V]`. The map `ϑ` commutes with `W`, and all operators `D_a` vanish on its image.
The image of `ϑ` generates an ideal of finite codimension in `ℂ[V]`. Let `T_ϑ : V → V` be the polynomial map with `a(T_ϑ(x)) = ϑ(a)(x)`." Here `p = kh + 1`, and the `D_a` are the operators of Dunkl with the parameter `p/h`.
Lemma 9.6: "The map `ϑ` is unique up to a factor in `ℂ^*`."
Proposition 9.8: "(2) Let `W` be real. At every regular fixed point `x` of `T_ϑ` we have `dT_ϑ(x) = (kh+1) id`. (3) Let `W` be real and `n ≥ 2`. Then `T_ϑ` is not a multiple of `Θ`."

The modules `FieldBracketsAndSpectra` and `CherednikNotMultiple` have (2) and (3) for every `ϑ` with these properties (`NewFields.dunkl_regular`, `NewCompare.not_multiple`), and they take the existence of `ϑ` as given. This module proves, for each finite irreducible real reflection group and each `k ≥ 0` and by one argument for all groups, that an injective linear map `ϑ` exists that commutes with `W` and on whose image all `D_a` vanish.
NOT PROVED HERE: that the image of `ϑ` generates an ideal of finite codimension. The definition `IsVt` of the library does not contain this property. Proposition 9.8 (2), (3) does not need it, because both parts hold for every `ϑ` with the other properties; the theorem `corollary_cherednik` for Corollary 9.7 has it as its hypothesis `hfin`. The module `CherednikSystem` proves the finite codimension, and Corollary 9.7 without this hypothesis.

## Hand proof of the existence

Notation. `b_s` is a unit normal of the mirror of the reflection `s`, and `u ⋆ v = ∑_s 2 (b_s, u)(b_s, v)/(b_s, x) b_s` at a point `x` on no mirror. For an equivariant field `T` the equations `D_a T = 0` of Dunkl with the parameter `c` say `∂_u T = c u ⋆ T` for all `u`; this is (9.4).
By the theorem on flat invariants, which the library proves (`FlatStructure.Star.flat_exists`), there are basic invariants `p_1, …, p_n` of the degrees `d_b` with `∂_u ∇p_b = m_b u ⋆ ∇p_b`, `m_b = (d_b - 1)/h`; the product `⋆` is associative; and `E = ∂B/∂p_n` is a constant invertible matrix, where `B = J Jᵀ` is the Gram matrix of the gradients, and `E_ij ≠ 0` only if `m_i + m_j = 1`.

(1) Write `T = ∑ Q_b ∇p_b = Jᵀ Q`, and let `L_u` be the matrix of `u ⋆`. Then `∂_u T = c u ⋆ T` if and only if `Jᵀ ∂_u Q = L_u Jᵀ (c - m) Q`, where `m` is the diagonal matrix of the `m_b`.
(2) The start, `k = 0`. The last row of `E` is not `0` and `d_n = h`, so some `d_b` is `2`. Then `T = ∇p_b` satisfies the equation with `c = m_b = 1/h`.
(3) The step from `c` to `c + 1`. Put `Q' = (c + 1 - m)⁻¹ E⁻¹ B Q`. The numbers `c + 1 - m_b` are not `0` for `c = (kh + 1)/h`, because `d_b ≤ h`. We have `∂_u B = m G_u + G_u m` with `G_u = J L_u Jᵀ`, and by (1) `B ∂_u Q = G_u (c - m) Q`. So `(c + 1 - m) ∂_u Q' = E⁻¹ (m + c) G_u Q`.
The weights of `E` give `E⁻¹ (m + c) = (c + 1 - m) E⁻¹`. Hence `∂_u Q' = E⁻¹ G_u Q`, and `Jᵀ ∂_u Q' = K L_u Jᵀ Q` with `K = Jᵀ E⁻¹ J`. On the other side `L_u Jᵀ (c + 1 - m) Q' = L_u K Jᵀ Q`. For `u = ∂/∂p_n` the matrix `G_u` is `E`, so `K` is the inverse of this `L_u`. The product is associative and commutative, so all `L_u` commute, and `K L_u = L_u K`. So `Q'` satisfies the equation in (1) with `c + 1`.
(4) The `Q_b` are invariant polynomials, because the entries of `B` are. So `T = ∑ Q_b ∇p_b` commutes with `W`. As `x ⋆ v = h v`, the derivative of `T` in the direction `x` is `c h T = (kh + 1) T`, so `T` is homogeneous of degree `kh + 1`. At a point on no mirror `J` and `E⁻¹ B` are invertible, so `T` is not `0` there.
(5) Put `ϑ_b = (b, T)`. It is linear, it commutes with `W`, and by (9.4) the operators of Dunkl kill it. Its kernel is an invariant subspace, and it is not the whole space, so it is `0`.

## Statements

* `roots_exist`: the root vectors of the hypothesis `IsRoots` exist for each real group.
* `vt_exists`: the map `ϑ` exists.
* `vt_exists_unique`: Lemma 9.6, first sentence, with the existence.
* `spectra_real`: Proposition 9.8 (2), (3) with the existence; no published theorem is a hypothesis.

The hypotheses are those of the module `FieldBracketsAndSpectra`: `Setting` is the standing setting of the paper (basic invariants `f`, basic fields `θ`, `d_i + d*_i = h`), `IsPencil` defines the matrices `M_0`, `M_1`, and `RealW W` says that the matrices of `W` are real and orthogonal.

There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace StrongParking.DunklExists

open MvPolynomial Module Matrix
open FlatStructure.Star (st st_apply dot_st tri tri_comm23 Off FlatSys)
open FlatStructure (Refl)

variable {n : ℕ}

/-! ## One step, as linear algebra at one point -/

/-- HAND PROOF. Put `G = J L Jᵀ` and `K = Jᵀ E⁻¹ J`. By `hEm`, `E⁻¹ diag(m + c) = diag(c + 1 - m) E⁻¹`. The bracket in `hdq'` is `diag(m + c) G q` by `hdq`, so `dq' = E⁻¹ G q` and `Jᵀ dq' = K L Jᵀ q`.
By `hq'` the right side is `L K Jᵀ q`. By `hE`, `K` is the inverse of `Ln`, and so it commutes with `L`.
FIDELITY. An auxiliary statement of linear algebra, not printed. -/
theorem step_alg (J Ln L E : Matrix (Fin n) (Fin n) ℂ) (m q dq q' dq' : Fin n → ℂ) (c : ℂ) (hEd : IsUnit E.det)
    (hE : J * Ln * Jᵀ = E) (hcomm : L * Ln = Ln * L) (hEm : ∀ i j, E i j ≠ 0 → m i + m j = 1) (hne : ∀ b, c + 1 - m b ≠ 0)
    (hq' : ∀ b, (c + 1 - m b) * q' b = (E⁻¹ *ᵥ ((J * Jᵀ) *ᵥ q)) b)
    (hdq : Jᵀ *ᵥ dq = L *ᵥ (Jᵀ *ᵥ fun b => (c - m b) * q b))
    (hdq' : ∀ b, (c + 1 - m b) * dq' b = (E⁻¹ *ᵥ ((diagonal m * (J * L * Jᵀ) + (J * L * Jᵀ) * diagonal m) *ᵥ q + (J * Jᵀ) *ᵥ dq)) b) :
    Jᵀ *ᵥ dq' = L *ᵥ (Jᵀ *ᵥ fun b => (c + 1 - m b) * q' b) := by
  have e1 : E * diagonal m = diagonal (fun i => 1 - m i) * E := by
    ext i j
    rw [mul_diagonal, diagonal_mul]
    by_cases h : E i j = 0
    · rw [h]; ring
    · have := hEm i j h; linear_combination E i j * this
  have hI : E⁻¹ * E = 1 := nonsing_inv_mul E hEd
  have hI' : E * E⁻¹ = 1 := mul_nonsing_inv E hEd
  have e2 : diagonal m * E⁻¹ = E⁻¹ * diagonal (fun i => 1 - m i) := by
    calc diagonal m * E⁻¹ = E⁻¹ * (E * diagonal m) * E⁻¹ := by rw [← Matrix.mul_assoc, hI, Matrix.one_mul]
      _ = E⁻¹ * diagonal (fun i => 1 - m i) := by rw [e1, Matrix.mul_assoc, Matrix.mul_assoc, hI', Matrix.mul_one]
  have e3 : ∀ i j, E⁻¹ i j * (m j + c) = (c + 1 - m i) * E⁻¹ i j := fun i j => by
    have h1 := congrFun (congrFun e2 i) j
    rw [mul_diagonal, diagonal_mul] at h1
    linear_combination h1
  let G := J * L * Jᵀ
  have e4 : (diagonal m * G + G * diagonal m) *ᵥ q + (J * Jᵀ) *ᵥ dq = fun i => (m i + c) * (G *ᵥ q) i := by
    have h1 : (J * Jᵀ) *ᵥ dq = G *ᵥ fun b => (c - m b) * q b := by
      rw [← mulVec_mulVec, hdq, mulVec_mulVec, mulVec_mulVec]
    have h2 : (G * diagonal m) *ᵥ q = G *ᵥ fun b => m b * q b := by
      rw [← mulVec_mulVec]; congr 1; funext b; rw [mulVec_diagonal]
    have h3 : (diagonal m * G) *ᵥ q = fun i => m i * (G *ᵥ q) i := by
      rw [← mulVec_mulVec]; funext b; rw [mulVec_diagonal]
    have h4 : (fun b => m b * q b) + (fun b => (c - m b) * q b) = c • q := by funext b; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [add_mulVec, h1, h2, h3, add_assoc, ← mulVec_add, h4, mulVec_smul]
    funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have e5 : dq' = E⁻¹ *ᵥ (G *ᵥ q) := funext fun b => by
    have h1 := hdq' b
    rw [e4] at h1
    refine mul_left_cancel₀ (hne b) (h1.trans ?_)
    rw [mulVec, mulVec, dotProduct, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, e3, mul_assoc]
  have e6 : (fun b => (c + 1 - m b) * q' b) = E⁻¹ *ᵥ ((J * Jᵀ) *ᵥ q) := funext hq'
  have k1 : Jᵀ * E⁻¹ * J * Ln = 1 := by
    have h1 : (J * Ln) * (Jᵀ * E⁻¹) = 1 := by rw [← Matrix.mul_assoc, hE, hI']
    have h2 := mul_eq_one_comm.mp h1
    rw [← h2]; simp only [Matrix.mul_assoc]
  have k2 : Ln * (Jᵀ * E⁻¹ * J) = 1 := mul_eq_one_comm.mp k1
  have k3 : Jᵀ * E⁻¹ * J * L = L * (Jᵀ * E⁻¹ * J) := by
    calc Jᵀ * E⁻¹ * J * L = Jᵀ * E⁻¹ * J * (L * Ln) * (Jᵀ * E⁻¹ * J) := by rw [Matrix.mul_assoc _ (L * Ln), Matrix.mul_assoc L, k2, Matrix.mul_one]
      _ = L * (Jᵀ * E⁻¹ * J) := by rw [hcomm, ← Matrix.mul_assoc _ Ln L, k1, Matrix.one_mul]
  rw [e5, e6]
  simp only [mulVec_mulVec]
  congr 1
  change Jᵀ * (E⁻¹ * (J * L * Jᵀ)) = L * (Jᵀ * (E⁻¹ * (J * Jᵀ)))
  calc Jᵀ * (E⁻¹ * (J * L * Jᵀ)) = (Jᵀ * E⁻¹ * J * L) * Jᵀ := by simp only [Matrix.mul_assoc]
    _ = L * (Jᵀ * (E⁻¹ * (J * Jᵀ))) := by rw [k3]; simp only [Matrix.mul_assoc]

/-! ## The derivative in the direction `u` -/

/-- the derivative of `q` at `x` in the direction `u` -/
noncomputable def dd (u x : Fin n → ℂ) (q : MvPolynomial (Fin n) ℂ) : ℂ := ∑ s, u s * eval x (pderiv s q)

theorem dd_mul (u x : Fin n → ℂ) (f g : MvPolynomial (Fin n) ℂ) : dd u x (f * g) = eval x f * dd u x g + eval x g * dd u x f := by
  rw [dd, dd, dd, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]; ring

theorem dd_C_mul (u x : Fin n → ℂ) (a : ℂ) (g : MvPolynomial (Fin n) ℂ) : dd u x (C a * g) = a * dd u x g := by
  rw [dd_mul, eval_C]
  have : dd u x (C a) = 0 := by rw [dd]; exact Finset.sum_eq_zero fun s _ => by rw [pderiv_C, map_zero, mul_zero]
  rw [this, mul_zero, add_zero]

theorem dd_sum {ι : Type*} (S : Finset ι) (u x : Fin n → ℂ) (g : ι → MvPolynomial (Fin n) ℂ) : dd u x (∑ i ∈ S, g i) = ∑ i ∈ S, dd u x (g i) := by
  simp only [dd]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => by rw [map_sum, map_sum, Finset.mul_sum]

/-! ## The step for polynomials -/

section flat
variable {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} [Fintype W] [Fintype (Refl W)] {β : Refl W → NCL.EV n}

/-- the matrix of the product `v ↦ u ⋆ v` at the point `x` -/
noncomputable def Lm (β : Refl W → NCL.EV n) (x u : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun t r => st β x u (Pi.single r 1) t

theorem Lm_apply (x u : Fin n → ℂ) (t r : Fin n) : Lm β x u t r = ∑ s, 2 * (NCL.cr (β s).ofLp ⬝ᵥ u) / (NCL.cr (β s).ofLp ⬝ᵥ x) * (NCL.cr (β s).ofLp t * NCL.cr (β s).ofLp r) := by
  rw [Lm, Matrix.of_apply, st_apply]
  exact Finset.sum_congr rfl fun s _ => by rw [dotProduct_single_one]; ring

theorem Lm_mulVec (x u v : Fin n → ℂ) : Lm β x u *ᵥ v = st β x u v := funext fun t => by
  rw [st_apply, mulVec, dotProduct]
  simp only [Lm_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have : NCL.cr (β s).ofLp ⬝ᵥ v = ∑ r, NCL.cr (β s).ofLp r * v r := rfl
  rw [this, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ => by ring

theorem gram_L (x u : Fin n → ℂ) (J : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) : (J * Lm β x u * Jᵀ) a b = tri β x u (J a) (J b) := by
  have h1 : (J * Lm β x u * Jᵀ) a b = J a ⬝ᵥ (Lm β x u *ᵥ J b) := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.mul_apply]; rfl
  rw [h1, Lm_mulVec, dot_st, tri_comm23]

variable {last : Fin n} {d : Fin n → ℕ} {h : ℕ} {p : Fin n → MvPolynomial (Fin n) ℂ} {B : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} {E : Matrix (Fin n) (Fin n) ℂ}

/-- the matrix of the gradients of the `p_i` at `x` -/
noncomputable def Jx (p : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i s => eval x (pderiv s (p i))

/-- the number `(d_b - 1)/h` -/
noncomputable def mu (d : Fin n → ℕ) (h : ℕ) (b : Fin n) : ℂ := ((d b : ℂ) - 1) / h

/-- the equation for the coefficients `Q_b` that says that the field `∑ Q_b ∇p_b` satisfies `∂_u T = c u ⋆ T` -/
def Flow (β : Refl W → NCL.EV n) (d : Fin n → ℕ) (h : ℕ) (p Q : Fin n → MvPolynomial (Fin n) ℂ) (c : ℂ) : Prop :=
  ∀ x, Off β x → ∀ u, (Jx p x)ᵀ *ᵥ (fun b => dd u x (Q b)) = Lm β x u *ᵥ ((Jx p x)ᵀ *ᵥ fun b => (c - mu d h b) * eval x (Q b))

/-- the next coefficients: `Q'_b = (c + 1 - (d_b - 1)/h)⁻¹ (E⁻¹ B(p) Q)_b` -/
noncomputable def nxt (d : Fin n → ℕ) (h : ℕ) (p : Fin n → MvPolynomial (Fin n) ℂ) (B : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) (E : Matrix (Fin n) (Fin n) ℂ) (c : ℂ)
    (Q : Fin n → MvPolynomial (Fin n) ℂ) (b : Fin n) : MvPolynomial (Fin n) ℂ :=
  C (c + 1 - mu d h b)⁻¹ * ∑ a, C (E⁻¹ b a) * ∑ e, aeval p (B a e) * Q e

theorem nxt_eval (F : FlatSys β last d h p B E) {c : ℂ} (hne : ∀ b, c + 1 - mu d h b ≠ 0) (Q : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) (b : Fin n) :
    (c + 1 - mu d h b) * eval x (nxt d h p B E c Q b) = (E⁻¹ *ᵥ ((Jx p x * (Jx p x)ᵀ) *ᵥ fun e => eval x (Q e))) b := by
  rw [nxt, map_mul, eval_C, mul_inv_cancel_left₀ (hne b), map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, eval_C, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_mul, F.gram, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun s _ => by rw [map_mul]; rfl

/-- HAND PROOF. Write `J` for the matrix of the gradients, `L_u` for the matrix of `u ⋆`, `m_b = (d_b - 1)/h`, and `G_u = J L_u Jᵀ`. The gradients satisfy `∂_u ∇p_b = m_b u ⋆ ∇p_b`, and `L_u` is symmetric, so `∂_u B = diag(m) G_u + G_u diag(m)` for `B = J Jᵀ`.
For the field `u = ∂/∂p_n` this is `E`. An entry of `E` that is not `0` has `m_i + m_j = 1`, so `E = J L_u Jᵀ` for this `u`. The matrices `L_u` commute, because the product is associative. Now `step_alg` is the claim.
FIDELITY. An auxiliary statement, not printed: if `∑ Q_b ∇p_b` satisfies `∂_u T = c u ⋆ T` for all `u`, then the field with the coefficients `nxt` satisfies it with `c + 1`. -/
theorem flow_step (F : FlatSys β last d h p B E) {Q : Fin n → MvPolynomial (Fin n) ℂ} {c : ℂ} (hne : ∀ b, c + 1 - mu d h b ≠ 0) (H : Flow β d h p Q c) :
    Flow β d h p (nxt d h p B E c Q) (c + 1) := by
  intro x hx u
  have hh : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr F.h0
  obtain ⟨J, ε, γ, hJ, -, -, -, -, hder, -, -, -, -, -⟩ := F.point hx
  have hJx : ∀ a, Jx p x a = J a := fun a => funext fun s => (hJ a s).symm
  refine step_alg (Jx p x) (Lm β x (ε last)) (Lm β x u) E (mu d h) (fun b => eval x (Q b)) (fun b => dd u x (Q b)) _ _ c F.det.isUnit ?_ ?_ ?_ hne (nxt_eval F hne Q x) (H x hx u) fun b => ?_
  · -- `J L Jᵀ = E`
    ext a b
    rw [gram_L, hJx, hJx]
    have h1 := hder last a b
    rw [F.der, eval_C] at h1
    by_cases h2 : E a b = 0
    · rw [h2] at h1 ⊢
      refine (mul_eq_zero.mp h1.symm).resolve_left (div_ne_zero (fun h3 => ?_) hh)
      have h4 : ((d a + d b : ℕ) : ℂ) = ((2 : ℕ) : ℂ) := by push_cast; linear_combination h3
      have h5 : d a + d b = 2 := by exact_mod_cast h4
      have := F.two a; have := F.two b; omega
    · have h3 : ((d a : ℂ) + d b - 2) / h = 1 := by
        have h4 : ((d a + d b : ℕ) : ℂ) = ((h + 2 : ℕ) : ℂ) := by rw [F.wt a b h2]
        push_cast at h4
        rw [div_eq_one_iff_eq hh]; linear_combination h4
      rw [h3, one_mul] at h1; exact h1.symm
  · refine Matrix.mulVec_injective (funext fun v => ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    simp only [Lm_mulVec]
    exact F.ass x hx u (ε last) v
  · intro i j hij
    have h4 : ((d i + d j : ℕ) : ℂ) = ((h + 2 : ℕ) : ℂ) := by rw [F.wt i j hij]
    push_cast at h4
    rw [mu, mu, ← add_div, div_eq_one_iff_eq hh]; linear_combination h4
  · -- the derivative of the next coefficients
    have hB : ∀ a e, eval x (aeval p (B a e)) = (Jx p x * (Jx p x)ᵀ) a e := fun a e => by
      rw [F.gram, map_sum]; exact Finset.sum_congr rfl fun s _ => by rw [map_mul]; rfl
    have hg : ∀ b t, dd u x (pderiv t (p b)) = mu d h b * (Lm β x u *ᵥ Jx p x b) t := fun b t => by
      rw [Lm_mulVec]; exact F.dunkl x hx b u t
    have hdB : ∀ a e, dd u x (aeval p (B a e)) = (diagonal (mu d h) * (Jx p x * Lm β x u * (Jx p x)ᵀ) + (Jx p x * Lm β x u * (Jx p x)ᵀ) * diagonal (mu d h)) a e := fun a e => by
      rw [Matrix.add_apply, diagonal_mul, mul_diagonal, gram_L, F.gram, dd_sum]
      have h1 : ∀ b b', ∑ s, Jx p x b s * (Lm β x u *ᵥ Jx p x b') s = tri β x u (Jx p x b) (Jx p x b') := fun b b' => by
        rw [Lm_mulVec]; exact (dot_st β x u (Jx p x b') (Jx p x b)).trans (tri_comm23 β _ _ _ _)
      have h2 : ∀ s, dd u x (pderiv s (p a) * pderiv s (p e)) = mu d h e * (Jx p x a s * (Lm β x u *ᵥ Jx p x e) s) + mu d h a * (Jx p x e s * (Lm β x u *ᵥ Jx p x a) s) := fun s => by
        rw [dd_mul, hg, hg, show eval x (pderiv s (p a)) = Jx p x a s from rfl, show eval x (pderiv s (p e)) = Jx p x e s from rfl]; ring
      rw [Finset.sum_congr rfl fun s _ => h2 s, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h1, tri_comm23 β x u (Jx p x e) (Jx p x a)]; ring
    rw [nxt, dd_C_mul, mul_inv_cancel_left₀ (hne b), dd_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [dd_C_mul, dd_sum]
    congr 1
    rw [Pi.add_apply, mulVec, mulVec, dotProduct, dotProduct, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by rw [dd_mul, hB, hdB]; ring

/-- the field `T = ∑ Q_b ∇p_b` -/
noncomputable def fieldOf (p Q : Fin n → MvPolynomial (Fin n) ℂ) (s : Fin n) : MvPolynomial (Fin n) ℂ := ∑ b, Q b * pderiv s (p b)

theorem fieldOf_eval (p Q : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) : (fun s => eval x (fieldOf p Q s)) = (Jx p x)ᵀ *ᵥ fun b => eval x (Q b) := funext fun s => by
  rw [fieldOf, map_sum]; exact Finset.sum_congr rfl fun b _ => by rw [map_mul, mul_comm]; rfl

/-- HAND PROOF. `∂_u T = ∑ (∂_u Q_b) ∇p_b + ∑ Q_b m_b u ⋆ ∇p_b = u ⋆ ∑ (c - m_b) Q_b ∇p_b + u ⋆ ∑ m_b Q_b ∇p_b = c u ⋆ T`.
FIDELITY. This is the equation (9.4) of the paper for the field `T = ∑ Q_b ∇p_b`, with `c = p/h`, at each point on no mirror. -/
theorem flow_field (F : FlatSys β last d h p B E) {Q : Fin n → MvPolynomial (Fin n) ℂ} {c : ℂ} (H : Flow β d h p Q c) {x : Fin n → ℂ} (hx : Off β x) (u : Fin n → ℂ) (t : Fin n) :
    dd u x (fieldOf p Q t) = c * st β x u (fun s => eval x (fieldOf p Q s)) t := by
  have hg : ∀ b t, dd u x (pderiv t (p b)) = mu d h b * (Lm β x u *ᵥ Jx p x b) t := fun b t => by
    rw [Lm_mulVec]; exact F.dunkl x hx b u t
  have h0 := congrFun (H x hx u) t
  have h1 : dd u x (fieldOf p Q t) = ((Jx p x)ᵀ *ᵥ fun b => dd u x (Q b)) t + (Lm β x u *ᵥ ((Jx p x)ᵀ *ᵥ fun b => mu d h b * eval x (Q b))) t := by
    have h2 : (Lm β x u *ᵥ ((Jx p x)ᵀ *ᵥ fun b => mu d h b * eval x (Q b))) t = ∑ b, eval x (Q b) * (mu d h b * (Lm β x u *ᵥ Jx p x b) t) := by
      rw [mulVec_mulVec, mulVec, dotProduct]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.mul_apply, show (Lm β x u *ᵥ Jx p x b) t = ∑ r, Lm β x u t r * (Jx p x)ᵀ r b from rfl]; ring
    rw [h2, fieldOf, dd_sum, mulVec, dotProduct, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by rw [dd_mul, hg, show (Jx p x)ᵀ t b = eval x (pderiv t (p b)) from rfl]; ring
  have h3 : (fun b => (c - mu d h b) * eval x (Q b)) + (fun b => mu d h b * eval x (Q b)) = c • fun b => eval x (Q b) := by
    funext b; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [h1, h0, ← Pi.add_apply, ← mulVec_add, ← mulVec_add, h3, mulVec_smul, mulVec_smul, ← fieldOf_eval, Lm_mulVec]; rfl

/-! ## All steps -/

/-- HAND PROOF. Induction on `k`. Some `p_b` has the degree 2, because the last row of `E` is not `0` and `d_n = h`. For `k = 0` take `T = ∇p_b`: its equation has the number `(2 - 1)/h = 1/h`. Each step is `flow_step`; the numbers `(kh + 1)/h - (d_b - 1)/h`, `k ≥ 1`, are not `0` because `d_b ≤ h`.
The next coefficients are not all `0` at a point on no mirror, because `E⁻¹ J Jᵀ` is invertible there. They are invariant, because the `B_ij(p)` are.
FIDELITY. An auxiliary statement, not printed: for each `k` there are invariant polynomials `Q_b`, without a common zero outside the mirrors, such that `∑ Q_b ∇p_b` satisfies `∂_u T = ((kh + 1)/h) u ⋆ T`. -/
theorem flow_exists (F : FlatSys β last d h p B E) (hlast : d last = h) (hle : ∀ b, d b ≤ h) (k : ℕ) :
    ∃ Q : Fin n → MvPolynomial (Fin n) ℂ, Flow β d h p Q (((k : ℂ) * h + 1) / h) ∧ (∀ x, Off β x → ∃ b, eval x (Q b) ≠ 0) ∧
      ∀ A : Matrix (Fin n) (Fin n) ℂ, (∀ i x, eval (A *ᵥ x) (p i) = eval x (p i)) → ∀ b x, eval (A *ᵥ x) (Q b) = eval x (Q b) := by
  have hh : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr F.h0
  induction k with
  | zero =>
    obtain ⟨b, hb⟩ : ∃ b, E last b ≠ 0 := by
      by_contra h0; push Not at h0; exact F.det (det_eq_zero_of_row_eq_zero last h0)
    have hdb : d b = 2 := by have := F.wt _ _ hb; omega
    refine ⟨fun i => C (if i = b then 1 else 0), fun x _ u => ?_, fun x _ => ⟨b, by simp⟩, fun A _ i x => by rw [eval_C, eval_C]⟩
    have h1 : (fun i => dd u x (C (if i = b then 1 else 0) : MvPolynomial (Fin n) ℂ)) = 0 := funext fun i => by
      rw [dd]; exact Finset.sum_eq_zero fun s _ => by rw [pderiv_C, map_zero, mul_zero]
    have h2 : (fun i => ((((0 : ℕ) : ℂ) * h + 1) / h - mu d h i) * eval x (C (if i = b then 1 else 0) : MvPolynomial (Fin n) ℂ)) = 0 := funext fun i => by
      rw [eval_C]
      by_cases hi : i = b
      · subst hi; rw [mu, hdb]; simp; ring
      · simp [hi]
    rw [h1, h2, mulVec_zero, mulVec_zero]
  | succ k ih =>
    obtain ⟨Q, h1, h2, h3⟩ := ih
    have e : (((k + 1 : ℕ) : ℂ) * h + 1) / h = ((k : ℂ) * h + 1) / h + 1 := by push_cast; field_simp; ring
    have hne : ∀ b, ((k : ℂ) * h + 1) / h + 1 - mu d h b ≠ 0 := fun b h0 => by
      have h4 : ((k : ℂ) * h + h + 2) = d b := by
        rw [mu] at h0; field_simp at h0; linear_combination h0
      have h5 : k * h + h + 2 = d b := by exact_mod_cast h4
      have := hle b; omega
    refine ⟨nxt d h p B E (((k : ℂ) * h + 1) / h) Q, by rw [e]; exact flow_step F hne h1, fun x hx => ?_, fun A hA b x => ?_⟩
    · by_contra h0
      push Not at h0
      obtain ⟨b, hb⟩ := h2 x hx
      have h4 : E⁻¹ *ᵥ ((Jx p x * (Jx p x)ᵀ) *ᵥ fun e => eval x (Q e)) = 0 := funext fun b => by
        rw [← nxt_eval F hne, h0, mul_zero]; rfl
      have h5 : (E⁻¹ * (Jx p x * (Jx p x)ᵀ)).det ≠ 0 := by
        rw [det_mul, det_mul, det_transpose]
        exact mul_ne_zero (isUnit_nonsing_inv_det E F.det.isUnit).ne_zero (mul_ne_zero (F.jac x hx) (F.jac x hx))
      rw [mulVec_mulVec] at h4
      exact hb (congrFun (eq_zero_of_mulVec_eq_zero h5 h4) b)
    · have h4 : ∀ a e, eval (A *ᵥ x) (aeval p (B a e)) = eval x (aeval p (B a e)) := fun a e => by
        rw [NCL.eval_aeval, NCL.eval_aeval]; congr 1; congr 1; exact funext fun i => hA i x
      simp only [nxt, map_mul, map_sum, h4, h3 A hA, eval_C]

end flat

/-! ## The group -/

section group
open ComplexParking ComplexParking.Printed
open HXP6R95Aux (e e_surj e_inj mat_e)
open P6R95 (cx)
open scoped RealInnerProductSpace
variable {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} [Fintype (Refl W)] {β : Refl W → NCL.EV n}

/-- a polynomial that is `0` at the points on no mirror is `0` -/
theorem off_ext (hβ1 : ∀ s, ‖β s‖ = 1) {q : MvPolynomial (Fin n) ℂ} (H : ∀ x, Off β x → eval x q = 0) : q = 0 := by
  have h1 : (∏ s, FlatStructure.lf (β s)) * q = 0 := NCL.pext fun x => by
    rw [map_mul, map_zero, map_prod]
    by_cases hx : Off β x
    · rw [H x hx, mul_zero]
    · obtain ⟨s, hs⟩ : ∃ s, NCL.cr (β s).ofLp ⬝ᵥ x = 0 := by
        by_contra h0; push Not at h0; exact hx h0
      rw [Finset.prod_eq_zero (Finset.mem_univ s) (by rw [FlatStructure.eval_lf]; exact hs), zero_mul]
  refine (mul_eq_zero.mp h1).resolve_left (Finset.prod_ne_zero_iff.mpr fun s _ h0 => ?_)
  have h2 := FlatStructure.eval_lf (β s) (NCL.cr (β s).ofLp)
  rw [h0, map_zero, FlatStructure.Star.cr_one (hβ1 s)] at h2
  exact zero_ne_one h2

omit [Fintype (Refl W)] in
/-- the matrices of a finite irreducible real reflection group are real and orthogonal -/
theorem realW_cx {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) : RealW (cx W) where
  crg := HXP6R95Aux.crg hW hc
  orth w := by
    obtain ⟨g, rfl⟩ := e_surj w
    refine Matrix.ext fun i j => ?_
    have h1 := NCL.cmat_dot g (Pi.single i 1) (Pi.single j 1)
    rw [mulVec_single_one, mulVec_single_one, single_one_dotProduct] at h1
    rw [Matrix.one_apply, mat_e]
    refine Eq.trans h1 ?_
    rw [Pi.single_apply]
  real w i j := by
    obtain ⟨g, rfl⟩ := e_surj w
    rw [mat_e]; exact Complex.ofReal_im _

omit [Fintype (Refl W)] in
/-- the two normalizations of the root of a reflection differ by a factor `σ` with `σ² = 2` -/
theorem root_scale (hβ : ∀ s, NCCount.IsReflIn (β s) s.1) (hβ1 : ∀ s, ‖β s‖ = 1) (hR : RealW (cx W)) {α : cx W → Fin n → ℂ} (hα : IsRoots α) (s : Refl W) :
    ∃ σ : ℂ, σ ^ 2 = 2 ∧ α (e W ⟨s.1, s.2.1⟩) = σ • NCL.cr (β s).ofLp := by
  have hr : IsRefl (e W ⟨s.1, s.2.1⟩) := TextFlats.refl_e (W := W) (s := ⟨s.1, s.2.1⟩) s.2.2
  have h1 := refl_eq hR hα hr (NCL.cr (β s).ofLp)
  have h2 := NCL.crefl (hβ s) (hβ1 s) (NCL.cr (β s).ofLp)
  have h3 : NCL.cr (β s).ofLp ⬝ᵥ NCL.cr (β s).ofLp = 1 := FlatStructure.Star.cr_one (hβ1 s)
  rw [mat_e] at h1
  have h4 := h1.symm.trans h2
  rw [h3, sub_right_inj] at h4
  set b := NCL.cr (β s).ofLp
  set a := α (e W ⟨s.1, s.2.1⟩)
  have h5 : (a ⬝ᵥ b) ^ 2 = 2 := by
    have h6 := congrArg (· ⬝ᵥ b) h4
    simp only [smul_dotProduct, smul_eq_mul, h3] at h6
    linear_combination h6
  have h6 : a ⬝ᵥ b ≠ 0 := fun h0 => by rw [h0] at h5; norm_num at h5
  refine ⟨a ⬝ᵥ b, h5, smul_right_injective _ h6 ?_⟩
  change (a ⬝ᵥ b) • a = (a ⬝ᵥ b) • ((a ⬝ᵥ b) • b)
  rw [h4, smul_smul, ← pow_two, h5]; norm_num

omit [Fintype (Refl W)] in
/-- a reflection of a real group of matrices is the matrix of a real reflection. HAND PROOF. `1 - r = α αᵀ` has real entries. For an index `i` with `α_i ≠ 0` the vector `b = α_i α` is a row of this matrix, so it is real, and `(b, b) = 2 α_i²`.
So `r x = x - (α, x) α = x - 2 (b, x)/(b, b) b` for real `x`. -/
theorem refl_core {G : Subgroup (GL (Fin n) ℂ)} (hR : RealW G) {α : G → Fin n → ℂ} (hα : IsRoots α) {r : G} (hr : IsRefl r) {g : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n} (hg : NCL.cmat g = mat r) :
    NCCount.IsRefl g := by
  have h1 := refl_mat hR hα hr
  set a := α r
  have haa : a ⬝ᵥ a = 2 := (hα _ hr).1
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra h0; push Not at h0
    rw [show a = 0 from funext h0, zero_dotProduct] at haa; norm_num at haa
  have hre : ∀ j, ((a i * a j).re : ℂ) = a i * a j := fun j => by
    have h2 := congrFun (congrFun h1 i) j
    rw [vecMulVec_apply, Matrix.sub_apply] at h2
    have h3 : (a i * a j).im = 0 := by
      rw [← h2, Complex.sub_im, hR.real, sub_zero, Matrix.one_apply]; split_ifs <;> simp
    exact Complex.ext (by simp) (by simp [h3])
  let b : NCL.EV n := WithLp.toLp 2 fun j => (a i * a j).re
  have hb : NCL.cr b.ofLp = a i • a := funext fun j => hre j
  have hbb : ((⟪b, b⟫ : ℝ) : ℂ) = 2 * a i ^ 2 := by
    rw [NCL.inner_dot, ← NCL.cr_dot, hb, smul_dotProduct, dotProduct_smul, haa, smul_eq_mul, smul_eq_mul]; ring
  have hb0 : b ≠ 0 := fun h0 => by
    rw [h0, inner_zero_left] at hbb
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hi) (by rw [← hbb]; simp)
  refine ⟨b, hb0, fun x => ?_⟩
  have h2 := refl_eq hR hα hr (NCL.cr x.ofLp)
  rw [← hg, NCL.cmat_cr, NCL.mat_ofLp] at h2
  ext j
  have h3 := congrFun h2 j
  have h4 : ((⟪b, x⟫ : ℝ) : ℂ) = a i * (a ⬝ᵥ NCL.cr x.ofLp) := by
    rw [NCL.inner_dot, ← NCL.cr_dot, hb, smul_dotProduct, smul_eq_mul]
  have h5 : (((g x).ofLp j : ℝ) : ℂ) = (((x - (2 * ⟪b, x⟫ / ⟪b, b⟫) • b).ofLp j : ℝ) : ℂ) := by
    refine h3.trans ?_
    have h6 : ((b.ofLp j : ℝ) : ℂ) = a i * a j := hre j
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [h4, hbb, h6]
    change ((x.ofLp j : ℝ) : ℂ) - (a ⬝ᵥ NCL.cr x.ofLp) * a j = _
    field_simp
  exact_mod_cast h5

omit [Fintype (Refl W)] in
/-- a reflection of the group of matrices is a reflection of the real group -/
theorem refl_real (hR : RealW (cx W)) {α : cx W → Fin n → ℂ} (hα : IsRoots α) {r : cx W} (hr : IsRefl r) : ∃ s : Refl W, e W ⟨s.1, s.2.1⟩ = r := by
  obtain ⟨g, rfl⟩ := e_surj r
  exact ⟨⟨g.1, g.2, refl_core hR hα hr (mat_e g).symm⟩, rfl⟩

open Classical in
/-- the sum over the reflections in the operator of Dunkl is the product `⋆` -/
theorem sum_star [Fintype W] [Fintype (cx W)] (hβ : ∀ s, NCCount.IsReflIn (β s) s.1) (hβ1 : ∀ s, ‖β s‖ = 1) (hR : RealW (cx W)) {α : cx W → Fin n → ℂ} (hα : IsRoots α) (x a y : Fin n → ℂ) (t : Fin n) :
    ∑ r ∈ Finset.univ.filter (fun r : cx W => IsRefl r), (α r ⬝ᵥ a) / (α r ⬝ᵥ x) * ((α r ⬝ᵥ y) * α r t) = st β x a y t := by
  rw [st_apply]
  symm
  refine Finset.sum_bij (fun s _ => e W ⟨s.1, s.2.1⟩) (fun s _ => ?_) (fun s _ s' _ h => ?_) (fun r hr => ?_) fun s _ => ?_
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, TextFlats.refl_e (W := W) (s := ⟨s.1, s.2.1⟩) s.2.2⟩
  · exact Subtype.ext (congrArg (fun w : W => w.1) (e_inj h))
  · obtain ⟨s, hs⟩ := refl_real hR hα (Finset.mem_filter.mp hr).2
    exact ⟨s, Finset.mem_univ _, hs⟩
  · obtain ⟨σ, hσ, h1⟩ := root_scale hβ hβ1 hR hα s
    have h0 : σ ≠ 0 := fun h0 => by rw [h0] at hσ; norm_num at hσ
    rw [h1, smul_dotProduct, smul_dotProduct, smul_dotProduct, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ h0, ← hσ]; ring

variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}

set_option maxHeartbeats 1000000 in
omit [Fintype (Refl W)] in
/-- `vt_exists` for the group of the matrices of a real reflection group `W` with a Coxeter element; the hand proof and the fidelity statement are at `vt_exists` -/
theorem vt_exists_cx [Fintype (cx W)] {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (S : Setting (cx W) f d θ ds last h)
    {α : cx W → Fin n → ℂ} (hα : IsRoots α) (k : ℕ) :
    ∃ vt : (Fin n → ℂ) →ₗ[ℂ] MvPolynomial (Fin n) ℂ, IsVt α (((k : ℂ) * h + 1) / h) (k * h + 1) vt := by
  classical
  have := hW.fin
  let _ : Fintype W := Fintype.ofFinite W
  have := FlatStructure.finRefl hW
  let _ : Fintype (FlatStructure.Refl W) := Fintype.ofFinite _
  have hR := realW_cx hW hc
  obtain ⟨-, hsurj, -, hpos⟩ := inv_facts S
  have hfree := (ComplexParking.basicInv_free S.crg S.inv).1
  have hbas : NCL.BasicInv W f d := ⟨S.inv.hom, hpos, fun g hg x j => S.inv.inv j (e W ⟨g, hg⟩) x, hfree, fun q hq => S.inv.gen q fun w x => by
    obtain ⟨w, rfl⟩ := e_surj w
    exact hq w.1 w.2 x⟩
  obtain ⟨D, hρ, hd⟩ := FlatStructure.Star.exists_dat_deg W c hW hc hbas
  subst hd
  have hlast : last = D.last := by
    by_contra h1
    have h2 := D.d_lt last h1
    have h3 := S.mono (S.le_last D.last)
    rw [D.d_last] at h3; omega
  subst hlast
  have hDh : h = D.h := by rw [S.top, D.d_last]
  subst hDh
  choose β hβ hβ1 using fun s : FlatStructure.Refl W => FlatStructure.Star.unit_normal s.2.2
  obtain ⟨p, B, E, F, -, hq⟩ := FlatStructure.Star.flat_exists D β hβ hρ hβ1 hW hc
  have hh : (D.h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr F.h0
  -- the `p_i` are invariant
  have hpinv : ∀ (w : cx W) i x, eval (mat w *ᵥ x) (p i) = eval x (p i) := fun w i x => by
    obtain ⟨w, rfl⟩ := e_surj w
    obtain ⟨r, hr⟩ := hq i
    rw [hr, NCL.eval_aeval, NCL.eval_aeval]
    have h1 := D.P_act w x
    rw [FlatStructure.act_eq D hρ] at h1
    exact congrArg (fun z => eval z r) h1
  obtain ⟨Q, hQ, hQ0, hQi⟩ := flow_exists F D.d_last (fun b => by rw [← D.d_last]; exact S.mono (S.le_last b)) k
  let T : Fin n → MvPolynomial (Fin n) ℂ := fieldOf p Q
  let Tx : (Fin n → ℂ) → Fin n → ℂ := fun x s => eval x (T s)
  have hTx : ∀ x, Tx x = (Jx p x)ᵀ *ᵥ fun b => eval x (Q b) := fieldOf_eval p Q
  have hflow : ∀ x, Off β x → ∀ u t, dd u x (T t) = (((k : ℂ) * D.h + 1) / D.h) * st β x u (Tx x) t := fun x hx u t => flow_field F hQ hx u t
  have hinvm : ∀ w : cx W, mat w⁻¹ = (mat w)ᵀ := fun w => by
    have e3 : mat w⁻¹ * mat w = 1 := by rw [← mat_mul, inv_mul_cancel, mat_one]
    have e4 := congrArg (· * (mat w)ᵀ) e3
    simp only [Matrix.mul_assoc, orth' hR w, Matrix.mul_one, Matrix.one_mul] at e4; exact e4
  -- `T` commutes with `W`
  have hTw : ∀ (w : cx W) x, Tx (mat w *ᵥ x) = mat w *ᵥ Tx x := fun w x => by
    have h1 : (Jx p (mat w *ᵥ x))ᵀ = mat w * (Jx p x)ᵀ := by
      have h2 : ∀ b, NCL.Dat.grad (p b) x = (mat w)ᵀ *ᵥ NCL.Dat.grad (p b) (mat w *ᵥ x) := fun b => by
        rw [← NCL.Dat.grad_sub]; congr 1
        exact NCL.pext fun y => by rw [NCL.eval_sub, hpinv]
      refine Matrix.ext fun s b => ?_
      have h3 := congrFun (congrArg (mat w *ᵥ ·) (h2 b)) s
      simp only [mulVec_mulVec, orth' hR w, one_mulVec] at h3
      exact h3.symm
    rw [hTx, hTx, h1, ← mulVec_mulVec]
    congr 2; exact funext fun b => hQi (mat w) (hpinv w) b x
  -- the degree of `T`
  have hhom : ∀ t, (T t).IsHomogeneous (k * D.h + 1) := fun t => by
    have h1 : FlatStructure.Star.HX (T t) ((k * D.h + 1 : ℕ) : ℂ) := by
      rw [FlatStructure.Star.HX, ← sub_eq_zero]
      refine off_ext hβ1 fun x hx => ?_
      have h2 := hflow x hx x t
      have h3 : st β x x (Tx x) t = D.h * Tx x t := by
        have h4 := dot_st β x x (Tx x) (Pi.single t 1)
        rw [single_one_dotProduct] at h4
        obtain ⟨J, ε, γ, -, -, -, -, -, -, -, -, -, h5, -⟩ := F.point hx
        rw [h4, h5, dotProduct_single_one]
      rw [map_sub, map_mul, eval_C, FlatStructure.Star.eux_apply, map_sum]
      have h5 : ∑ s, eval x (X s * pderiv s (T t)) = dd x x (T t) := Finset.sum_congr rfl fun s _ => by rw [map_mul, eval_X]
      rw [h5, h2, h3]
      change _ * (_ * eval x (T t)) - _ * eval x (T t) = 0
      push_cast; field_simp; ring
    intro m hm
    have h2 := congrArg (fun r : MvPolynomial (Fin n) ℂ => r.coeff m) h1
    simp only [FlatStructure.Star.coeff_eux, coeff_C_mul] at h2
    have h3 : ((∑ i, m i : ℕ) : ℂ) = ((k * D.h + 1 : ℕ) : ℂ) := mul_right_cancel₀ hm h2
    have h4 : ∑ i, m i = k * D.h + 1 := by exact_mod_cast h3
    rw [← h4, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun i => by simp)]
    exact Finset.sum_congr rfl fun i _ => by simp
  -- the map
  let vt : (Fin n → ℂ) →ₗ[ℂ] MvPolynomial (Fin n) ℂ := Fintype.linearCombination ℂ T
  have hv : ∀ b, vt b = ∑ s, b s • T s := fun b => Fintype.linearCombination_apply ℂ T b
  have hve : ∀ b x, eval x (vt b) = b ⬝ᵥ Tx x := fun b x => by
    rw [hv, map_sum]; exact Finset.sum_congr rfl fun s _ => by rw [smul_eval]
  have heq : ∀ (w : cx W) b x, eval x (vt (mat w *ᵥ b)) = eval (mat w⁻¹ *ᵥ x) (vt b) := fun w b x => by
    rw [hve, hve, hTw, hinvm, dotProduct_mulVec, vecMul_transpose]
  refine ⟨vt, ?_, fun b => ?_, heq, fun b a x hx => ?_⟩
  · -- the kernel is invariant, and `T ≠ 0`
    rw [← LinearMap.ker_eq_bot]
    refine (S.crg.irr (LinearMap.ker vt) fun w b hb => ?_).resolve_right fun htop => ?_
    · rw [LinearMap.mem_ker] at hb ⊢
      exact NCL.pext fun x => by rw [heq, hb, map_zero, map_zero]
    · obtain ⟨x, hx⟩ : ∃ x, Off β x := by
        by_contra h0; push Not at h0
        exact one_ne_zero (off_ext (q := (1 : MvPolynomial (Fin n) ℂ)) hβ1 fun x hx => absurd hx (h0 x))
      obtain ⟨b, hb⟩ := hQ0 x hx
      have h1 : Tx x = 0 := funext fun s => by
        have h2 : vt (Pi.single s 1) = 0 := LinearMap.mem_ker.mp (by rw [htop]; trivial)
        have h3 := hve (Pi.single s 1) x
        rw [h2, map_zero, single_one_dotProduct] at h3; exact h3.symm
      rw [hTx] at h1
      exact hb (congrFun (eq_zero_of_mulVec_eq_zero (by rw [det_transpose]; exact F.jac x hx) h1) b)
  · rw [hv]; exact IsHomogeneous.sum _ _ _ fun s _ => by
      rw [smul_eq_C_mul]; simpa using (isHomogeneous_C (Fin n) (b s)).mul (hhom s)
  · have hoff : Off β x := fun s h0 => by
      obtain ⟨σ, -, h1⟩ := root_scale hβ hβ1 hR hα s
      refine hx _ (TextFlats.refl_e (W := W) (s := ⟨s.1, s.2.1⟩) s.2.2) ?_
      rw [h1, smul_dotProduct, h0, smul_zero]
    have h1 : ∑ j, a j * eval x (pderiv j (vt b)) = ((((k : ℂ) * D.h + 1) / D.h)) * ∑ s, b s * st β x a (Tx x) s := by
      have h2 : dd a x (vt b) = ∑ s, b s * dd a x (T s) := by
        rw [hv, dd_sum]; exact Finset.sum_congr rfl fun s _ => by rw [smul_eq_C_mul, dd_C_mul]
      refine h2.trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [hflow x hoff]; ring
    rw [h1, sub_eq_zero]
    congr 1
    simp only [← sum_star hβ hβ1 hR hα, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr (Finset.filter_congr_decidable _ _ _ |>.trans rfl) fun r hr => ?_
    have hr' : IsRefl r := (Finset.mem_filter.mp hr).2
    have h3 : Tx x - mat r *ᵥ Tx x = (α r ⬝ᵥ Tx x) • α r := by rw [refl_eq hR hα hr', sub_sub_cancel]
    rw [hve, hve, hTw, ← dotProduct_sub, h3, dotProduct_smul, smul_eq_mul]
    have h4 : b ⬝ᵥ α r = ∑ s, b s * α r s := rfl
    rw [h4, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring

end group

/-! ## The theorems for each real group of matrices -/

section main
open ComplexParking ComplexParking.Printed
open P6R95 (cx)
open scoped RealInnerProductSpace
variable {W : Subgroup (GL (Fin n) ℂ)}

/-- the root vectors exist. HAND PROOF. For a reflection `r` take a row `a ≠ 0` of `1 - r`. It is real, so `(a, a) > 0`, and it is orthogonal to each `y` with `r y = y`. Multiply it by the square root of `2/(a, a)`.
FIDELITY. Printed: "For `r ∈ R` let `α_r` be a vector orthogonal to the mirror of `r` with `(α_r, α_r) = 2`." So the hypothesis `IsRoots α` below can always be met. -/
theorem roots_exist (hR : RealW W) : ∃ α : W → Fin n → ℂ, IsRoots α := by
  have key : ∀ r : W, IsRefl r → ∃ a : Fin n → ℂ, a ⬝ᵥ a = 2 ∧ ∀ y, mat r *ᵥ y = y → a ⬝ᵥ y = 0 := fun r hr => by
    have h0 : (1 - mat r) ≠ 0 := fun h => by
      have h1 : (1 - mat r).rank = 1 := hr
      rw [h, Matrix.rank_zero] at h1; exact zero_ne_one h1
    obtain ⟨i, hi⟩ : ∃ i, (1 - mat r) i ≠ 0 := by
      by_contra h; push Not at h; exact h0 (funext h)
    set a : Fin n → ℂ := (1 - mat r) i with ha
    have hre : ∀ j, a j = (((a j).re : ℝ) : ℂ) := fun j => by
      refine Complex.ext (by simp) ?_
      rw [Complex.ofReal_im, ha, Matrix.sub_apply, Complex.sub_im, hR.real, sub_zero, Matrix.one_apply]; split_ifs <;> simp
    have hs : a ⬝ᵥ a = ((∑ j, (a j).re ^ 2 : ℝ) : ℂ) := by
      rw [dotProduct]; push_cast; exact Finset.sum_congr rfl fun j _ => by rw [← hre j]; ring
    have hpos : 0 < ∑ j, (a j).re ^ 2 := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
      refine Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨j, Finset.mem_univ _, ?_⟩
      have : (a j).re ≠ 0 := fun h => hj (by rw [hre j, h]; simp)
      positivity
    refine ⟨((Real.sqrt (2 / ∑ j, (a j).re ^ 2) : ℝ) : ℂ) • a, ?_, fun y hy => ?_⟩
    · rw [smul_dotProduct, dotProduct_smul, hs, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), div_mul_cancel₀ _ hpos.ne']; norm_num
    · have h2 : (1 - mat r) *ᵥ y = 0 := by rw [sub_mulVec, one_mulVec, hy, sub_self]
      rw [smul_dotProduct, show a ⬝ᵥ y = 0 from congrFun h2 i, smul_zero]
  choose! α hα using key
  exact ⟨α, hα⟩

/-! The next definitions are those of `Library.ParkingSpace.CherednikCoxeter` (the real form of `W`), which cannot be imported together with the module `RootSpeed` that `Θ` needs. -/


/-- the real matrix of `w` -/
def Rm (w : W) : Matrix (Fin n) (Fin n) ℝ := (mat w).map Complex.re

theorem Rm_map (hW : RealW W) (w : W) : (Rm w).map (algebraMap ℝ ℂ) = mat w := by
  ext i j; exact Complex.ext rfl (by simpa using (hW.real w i j).symm)

theorem map_inj {A B : Matrix (Fin n) (Fin n) ℝ} (h : A.map (algebraMap ℝ ℂ) = B.map (algebraMap ℝ ℂ)) : A = B := by
  ext i j
  have := congrFun (congrFun h i) j
  simpa using this

theorem Rm_mul (hW : RealW W) (w u : W) : Rm (w * u) = Rm w * Rm u :=
  map_inj (by rw [Matrix.map_mul, Rm_map hW, Rm_map hW, Rm_map hW, mat_mul])

theorem Rm_one (hW : RealW W) : Rm (1 : W) = 1 := map_inj (by rw [Rm_map hW, mat_one]; simp)

theorem Rm_orth (hW : RealW W) (w : W) : (Rm w)ᵀ * Rm w = 1 :=
  map_inj (by rw [Matrix.map_mul, transpose_map, Rm_map hW, hW.orth]; simp)

/-- `w` as an isometry of `ℝ^n` -/
noncomputable def isoW (hW : RealW W) (w : W) : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun := fun x => WithLp.toLp 2 (Rm w *ᵥ x.ofLp)
  invFun := fun x => WithLp.toLp 2 (Rm w⁻¹ *ᵥ x.ofLp)
  map_add' := fun x y => by rw [WithLp.ofLp_add, mulVec_add]; rfl
  map_smul' := fun r x => by rw [WithLp.ofLp_smul, mulVec_smul]; rfl
  left_inv := fun x => by
    apply WithLp.ofLp_injective 2
    change Rm w⁻¹ *ᵥ (Rm w *ᵥ x.ofLp) = x.ofLp
    rw [mulVec_mulVec, ← Rm_mul hW, inv_mul_cancel, Rm_one hW, one_mulVec]
  right_inv := fun x => by
    apply WithLp.ofLp_injective 2
    change Rm w *ᵥ (Rm w⁻¹ *ᵥ x.ofLp) = x.ofLp
    rw [mulVec_mulVec, ← Rm_mul hW, mul_inv_cancel, Rm_one hW, one_mulVec]
  norm_map' := fun x => by
    have h : ⟪(WithLp.toLp 2 (Rm w *ᵥ x.ofLp) : EuclideanSpace ℝ (Fin n)), WithLp.toLp 2 (Rm w *ᵥ x.ofLp)⟫ = ⟪x, x⟫ := by
      rw [NCL.inner_dot, NCL.inner_dot]
      change (Rm w *ᵥ x.ofLp) ⬝ᵥ (Rm w *ᵥ x.ofLp) = _
      rw [dotProduct_mulVec, vecMul_mulVec, Rm_orth hW, vecMul_one]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem isoW_apply (hW : RealW W) (w : W) (x : EuclideanSpace ℝ (Fin n)) : isoW hW w x = WithLp.toLp 2 (Rm w *ᵥ x.ofLp) := rfl

theorem isoW_mat (hW : RealW W) (w : W) : NCL.mat (isoW hW w) = Rm w := NCL.mext fun x => by rw [NCL.mat_ofLp, isoW_apply]

theorem isoW_cmat (hW : RealW W) (w : W) : NCL.cmat (isoW hW w) = mat w := by rw [NCL.cmat, isoW_mat, Rm_map hW]

/-- the homomorphism to the isometries -/
noncomputable def isoH (hW : RealW W) : W →* (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) where
  toFun := isoW hW
  map_one' := LinearIsometryEquiv.ext fun x => by rw [isoW_apply, Rm_one hW, one_mulVec]; rfl
  map_mul' := fun u w => LinearIsometryEquiv.ext fun x => by
    change isoW hW (u * w) x = isoW hW u (isoW hW w x)
    rw [isoW_apply, isoW_apply, isoW_apply, Rm_mul hW, ← mulVec_mulVec]

theorem isoH_inj (hW : RealW W) : Function.Injective (isoH hW) := fun u w h => by
  have h1 : mat u = mat w := by rw [← isoW_cmat hW u, ← isoW_cmat hW w]; exact congrArg NCL.cmat h
  exact Subtype.ext (Units.ext h1)

/-- the real form of `W` -/
noncomputable def eW (hW : RealW W) : W ≃* (isoH hW).range := MonoidHom.ofInjective (isoH_inj hW)

theorem eW_cmat (hW : RealW W) (w : W) : NCL.cmat (eW hW w).1 = mat w := isoW_cmat hW w

/-- a real group of matrices is the group of the matrices of a finite irreducible reflection group on `ℝ^n`, and this group has a Coxeter element.
HAND PROOF. The matrices are real and orthogonal, so `W` acts on `ℝ^n` by isometries. The reflections generate `W`, and each of them is a real reflection (`refl_core`). If `E` is an invariant subspace of `ℝ^n`, then `E + iE` is invariant in `ℂ^n`, so it is `0` or the whole space, and so is `E`.
A simple system exists (`TextRecord.sys_exists`), and the product of its reflections is a Coxeter element. -/
theorem real_form (hR : RealW W) : ∃ (W₀ : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))), NCCount.IsFinIrrRefl W₀ ∧ (∃ c : W₀, NCCount.IsCoxeterElt W₀ c) ∧ cx W₀ = W := by
  obtain ⟨α, hα⟩ := roots_exist hR
  have hW₀ : NCCount.IsFinIrrRefl (isoH hR).range := by
    refine ⟨?_, ?_, ?_, fun E hE => ?_⟩
    · have := hR.crg.finite
      exact Finite.of_equiv W (eW hR).toEquiv
    · refine le_antisymm ((Subgroup.closure_le _).mpr fun g hg => hg.1) ?_
      have h5 : (isoH hR).range = Subgroup.closure (isoH hR '' {r : W | IsRefl r}) := by
        rw [← MonoidHom.map_closure, hR.crg.gen, MonoidHom.range_eq_map]
      conv_lhs => rw [h5]
      refine Subgroup.closure_mono ?_
      rintro _ ⟨r, hr, rfl⟩
      exact ⟨⟨r, rfl⟩, refl_core hR hα hr (eW_cmat hR r)⟩
    · have := nontriv_vec hR.crg.toIsFinIrr
      obtain ⟨x, hx⟩ := exists_ne (0 : Fin n → ℂ)
      obtain ⟨i, -⟩ := Function.ne_iff.mp hx
      exact ⟨⟨WithLp.toLp 2 (Pi.single i 1), 0, fun h => by simpa using congrFun (congrArg WithLp.ofLp h) i⟩⟩
    · let U : Submodule ℂ (Fin n → ℂ) :=
        { carrier := {z | WithLp.toLp 2 (fun i => (z i).re) ∈ E ∧ WithLp.toLp 2 (fun i => (z i).im) ∈ E}
          add_mem' := fun {a b} ha hb => ⟨by simpa using! E.add_mem ha.1 hb.1, by simpa using! E.add_mem ha.2 hb.2⟩
          zero_mem' := ⟨by exact E.zero_mem, by exact E.zero_mem⟩
          smul_mem' := fun t z hz => ⟨by simpa using! E.sub_mem (E.smul_mem t.re hz.1) (E.smul_mem t.im hz.2),
            by simpa using! E.add_mem (E.smul_mem t.re hz.2) (E.smul_mem t.im hz.1)⟩ }
      have key : ∀ (w : W) (z : Fin n → ℂ), (fun i => ((mat w *ᵥ z) i).re) = Rm w *ᵥ (fun i => (z i).re) ∧ (fun i => ((mat w *ᵥ z) i).im) = Rm w *ᵥ (fun i => (z i).im) := fun w z => by
        constructor <;> funext i <;> simp only [mulVec, dotProduct, Complex.re_sum, Complex.im_sum] <;> refine Finset.sum_congr rfl fun j _ => ?_
        · rw [Complex.mul_re, hR.real w i j, zero_mul, sub_zero]; rfl
        · rw [Complex.mul_im, hR.real w i j, zero_mul, add_zero]; rfl
      rcases hR.crg.irr U fun w z hz => ⟨by rw [(key w z).1]; exact hE _ ⟨w, rfl⟩ _ hz.1, by rw [(key w z).2]; exact hE _ ⟨w, rfl⟩ _ hz.2⟩ with h | h
      · left
        refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
        have h1 : NCL.cr x.ofLp ∈ U := ⟨hx, by exact E.zero_mem⟩
        rw [h, Submodule.mem_bot] at h1
        apply WithLp.ofLp_injective 2
        funext i
        have h2 := congrFun h1 i
        simpa [NCL.cr] using h2
      · right
        refine eq_top_iff.mpr fun x _ => ?_
        have h1 : NCL.cr x.ofLp ∈ U := by rw [h]; trivial
        exact h1.1
  have hne : (isoH hR).range ≠ ⊥ := fun h0 => by
    obtain ⟨w, hw⟩ := hR.crg.nontriv
    have h1 : isoH hR w ∈ (isoH hR).range := ⟨w, rfl⟩
    rw [h0, Subgroup.mem_bot] at h1
    exact hw (isoH_inj hR (by rw [h1, map_one]))
  obtain ⟨α', s, hs⟩ := TextRecord.sys_exists hW₀ hne
  obtain ⟨c, hc, -⟩ := TextEndNode.sys_cox hs
  refine ⟨_, hW₀, ⟨c, hc⟩, ?_⟩
  ext g
  constructor
  · rintro ⟨⟨_, w, rfl⟩, rfl⟩
    have : GSTRONG.cρ (isoH hR).range ⟨isoH hR w, w, rfl⟩ = w.1 := Units.ext (eW_cmat hR w)
    rw [this]; exact w.2
  · intro hg
    exact ⟨⟨isoH hR ⟨g, hg⟩, ⟨g, hg⟩, rfl⟩, Units.ext (eW_cmat hR ⟨g, hg⟩)⟩

variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}

/-- **The map `ϑ` exists**, for each finite irreducible real reflection group `W` and each `k`.

HAND PROOF. By `real_form`, `W` is the group of the matrices of a real reflection group with a Coxeter element. The rest is (1) to (5) in the head of this file: start with the gradient of the flat invariant of degree 2 and go `k` times from the parameter `c` to `c + 1` by `Q' = (c + 1 - m)⁻¹ E⁻¹ B Q`.

FIDELITY. Printed, from the work of Gordon: "an injective linear map `ϑ` from `V^*` to the space of homogeneous polynomials of degree `p` in `ℂ[V]`. The map `ϑ` commutes with `W`, and all operators `D_a` vanish on its image", `p = kh + 1`. The Lean statement is the existence of such a map, with the definition `IsVt` of the library (`V^*` is identified with `V` by the form).
Differences: (1) it is proved here and not cited; (2) `k = 0` is included; (3) WEAKER than the printed list of properties in one point: the next printed sentence, "The image of `ϑ` generates an ideal of finite codimension", is not stated and not proved here. -/
theorem vt_exists [Fintype W] (S : Setting W f d θ ds last h) (hR : RealW W) {α : W → Fin n → ℂ} (hα : IsRoots α) (k : ℕ) :
    ∃ vt : (Fin n → ℂ) →ₗ[ℂ] MvPolynomial (Fin n) ℂ, IsVt α (((k : ℂ) * h + 1) / h) (k * h + 1) vt := by
  obtain ⟨W₀, hW₀, ⟨c, hc⟩, rfl⟩ := real_form hR
  exact vt_exists_cx hW₀ hc S hα k

/-- **Lemma 9.6, first sentence, with the existence.** The map `ϑ` exists, and it is unique up to a factor in `ℂ^*`.

HAND PROOF. `vt_exists` and the library theorem `lemma_dunkl`.

FIDELITY. Printed: "The map `ϑ` is unique up to a factor in `ℂ^*`." The Lean statement adds that it exists. Differences: none other. The second sentence of the lemma is in `lemma_dunkl`. -/
theorem vt_exists_unique [Fintype W] (S : Setting W f d θ ds last h) (hR : RealW W) {α : W → Fin n → ℂ} (hα : IsRoots α) {k : ℕ} (hk : 1 ≤ k) :
    ∃ vt : (Fin n → ℂ) →ₗ[ℂ] MvPolynomial (Fin n) ℂ, IsVt α (((k : ℂ) * h + 1) / h) (k * h + 1) vt ∧
      ∀ vt', IsVt α (((k : ℂ) * h + 1) / h) (k * h + 1) vt' → ∃ μ : ℂ, μ ≠ 0 ∧ vt' = μ • vt := by
  obtain ⟨vt, H⟩ := vt_exists S hR hα k
  exact ⟨vt, H, fun vt' H' => (lemma_dunkl S hR hα hk).1 vt vt' H H'⟩

/-- **Proposition 9.8 (2), (3), with the existence of `ϑ`.** `W` is real and `k = m + 1`. The map `ϑ` exists; and for every such `ϑ`: (2) at each regular fixed point `x` of `T_ϑ` the differential is `(kh + 1) id`; (3) for `n ≥ 2` the map `T_ϑ` is not a multiple of `Θ`.

HAND PROOF. The existence is `vt_exists`. (2) Equation (9.4) gives `h dT(x) = p ∑_r q_r(x) (1 - r)` with `q_r(x) = (α_r, T(x))/(α_r, x)`. At a regular fixed point all `q_r(x)` are `1`, and `∑_r (1 - r) = h`, so `dT(x) = p id`, `p = kh + 1`.
(3) Let `T_ϑ = μ Θ`. Then `μ ≠ 0`. Let `π(x) = -e_n`, so `x` is a regular fixed point of `Θ` and `dΘ(x)` has the eigenvalues `1 + k d_i`. For `λ^(kh) = 1/μ` the point `λ x` is a regular fixed point of `T_ϑ` with the differential `dΘ(x)`. By (2) all `d_i` are `h`, but `d_1 < h` for `n ≥ 2`. These are `NewFields.dunkl_regular` and `NewCompare.not_multiple`.

FIDELITY. Printed: "(2) Let `W` be real. At every regular fixed point `x` of `T_ϑ` we have `dT_ϑ(x) = (kh+1) id`. (3) Let `W` be real and `n ≥ 2`. Then `T_ϑ` is not a multiple of `Θ`." Regular: no reflection of `W` fixes `x`. `T` stands for the polynomial map with the values `Θ_k(x)`, and "multiple" means by a complex number `μ`.
Differences: the existence of `ϑ` is a part of the conclusion. `ϑ` is any map with the first three printed properties (injective and linear of degree `kh + 1`, commutes with `W`, killed by the `D_a`); the fourth one, the finite codimension, is not assumed, so (2) and (3) are more general than the print, and it is not proved for the map of the first part. -/
theorem spectra_real [Fintype W] {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) (hR : RealW W)
    {α : W → Fin n → ℂ} (hα : IsRoots α) (m : ℕ) :
    (∃ vt, IsVt α ((((m + 1 : ℕ) : ℂ) * h + 1) / h) ((m + 1) * h + 1) vt) ∧
    ∀ vt, IsVt α ((((m + 1 : ℕ) : ℂ) * h + 1) / h) ((m + 1) * h + 1) vt →
      (∀ x ∈ FixT (Tv vt), (∀ r : W, IsRefl r → mat r *ᵥ x ≠ x) → dT (Tv vt) x = (((m + 1 : ℕ) : ℂ) * h + 1) • (1 : Matrix (Fin n) (Fin n) ℂ)) ∧
      (2 ≤ n → ∀ T : Fin n → MvPolynomial (Fin n) ℂ, (∀ x, Pm T x = Theta f θ last h M0 M1 (m + 1) x) → ∀ μ : ℂ, Tv vt ≠ fun i => C μ * T i) :=
  ⟨vt_exists S hR hα (m + 1), fun _ H => ⟨fun _ hx hreg => NewFields.dunkl_regular S hR hα m H hx hreg,
    fun hn _ hT μ => NewCompare.not_multiple S hM hR hα hn m H hT μ⟩⟩

end main

end StrongParking.DunklExists
