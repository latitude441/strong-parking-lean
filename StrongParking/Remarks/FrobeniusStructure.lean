/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FlatStructure.Existence
public import StrongParking.Remarks.TextRealGroups
public import StrongParking.Remarks.TextSection45

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 5.3: the Frobenius structure on the orbit space of a real group

Place: the paper "The Strong Parking Conjecture for reflection groups".

## Hand proof

Let f be the basic invariants of the setting, with xi_j = grad f_(n+1-j), and t_1, .., t_n flat invariants (module Existence). Write t_i = tau_i(f).
(1) Each f_i is a polynomial in the t_j too, so tau is an automorphism of C^n, and its Jacobian matrix D is invertible at each point.
(2) tau_i has the weight d_i. So tau_i does not contain s_n for i < n, and dtau_n/ds_n is a constant, not 0. Multiply t_n by a constant; then dtau_n/ds_n = 1. So D e_n = e_n, and by Euler D maps h^(-1)(d_i s_i) to h^(-1)(d_i tau_i).
(3) Let G(s) be the Gram matrix of the gradients of the f_i, and B that of the t_i. The chain rule gives D G D^T = B(tau). G is M_0 + s_n M_1 up to the order of the columns. The change from s to s + e_n does not change D, M_0, M_1, and it changes tau to tau + e_n. So D (dG/ds_n) D^T = dB/dt_n = E, a constant matrix.
(4) U = G (dG/ds_n)^(-1), so D U = B(tau) E^(-1) D. By the module FrobeniusStructure, B E^(-1) is the product with the Euler field. So U is the product with the Euler field in the coordinates s, and e_n is the unit.
(5) theta_frobenius. J Theta = (-1)^k h J E(x) U^k e_n = (-1)^k h U^(k+1) e_n, and U^(k+1) e_n is the power k + 1 of the Euler field by (4).
(6) theta_fixed. Theta(x) = x if and only if U X = U e_n at pi(x), X = (-1)^k U^k e_n (the criterion of the theorem on the orbit equation). Let eps = -E = -U e_n. The product with eps is -U, so eps^(k+1) = (-1)^(k+1) U^(k+1) e_n = -U X. So the condition is eps^(k+1) = eps.
real_setting. The gradients of basic invariants are a basis of the equivariant fields, and (d_i - 1) + (d_(n+1-i) - 1) = h (modules TextGradients and TextRealGroups).

## Printed text

(a) Section 5.3: "The matrix $M_1$ becomes $\eta \coloneqq \partial G/\partial s_n$. This is the flat metric of Saito [...]. The matrix $U = G\eta^{-1}$ is multiplication by the Euler field $h^{-1}\sum_i d_is_i\,\partial/\partial s_i$ in his Frobenius structure on the orbit space, and $\partial/\partial s_n$ is the unit field [Dubrovin 1998,
Theorem 1 and Lemma 2.4]. Hence the system $\Theta$ is the lift to $V$ of $(-1)^kh$ times the power $k+1$ of the Euler field for the multiplication of the Frobenius structure. The criterion for a fixed point has a short form in these terms: $x$ is a fixed point of $\Theta$ if and only if the negative $\epsilon$ of the Euler field satisfies $\epsilon^{k+1} = \epsilon$ at $\pi(x)$."
(b) Section 1: "For real $W$ the map has a second description. The orbit space carries the Frobenius structure of Dubrovin, in which $U(s)$ is multiplication by the Euler field [...]. In this language $\Theta$ is the lift to $V$ of $(-1)^kh$ times the power $k+1$ of the Euler field."

## Fidelity statement

* orbit_frobenius : Let W be a real reflection group in the setting of the paper with xi_j = grad f_(n+1-j). There are polynomial coordinates tau on the orbit space, a constant metric eta and polynomials a_ijk that form a Frobenius structure (IsFrobenius) with a potential, such that: tau_i has the weight d_i; the unit field and the Euler field have the same form in s and in tau;
the contravariant metric dG/ds_n is the constant matrix eta^(-1) in the coordinates tau; U(s) is the product with the Euler field; e_n is the unit.
* theta_frobenius : moreover dpi(Theta(x)) = (-1)^k h E^(k+1) at pi(x), E the Euler field, for each k and x; and Theta(x) = x if and only if eps^(k+1) = eps at pi(x), eps = -E.
* theta_fixed : this criterion for each group in the setting and each product in which the multiplication by the Euler field is U.
* real_frobenius : the same from W and basic invariants f of increasing degrees alone; the pencil M_0, M_1 is part of the conclusion, and h is the order of a Coxeter element.
* star is the product in the coordinates s: the product in the coordinates tau, moved by the derivative of tau.

Differences. (1) The theorem of Dubrovin is not a hypothesis; the structure is constructed, and its Frobenius axioms are proved. That it is the structure of Dubrovin is a statement on names: it has his unit field, his Euler field, his flat metric dG/ds_n and his intersection form G (the product with the Euler field is G eta^(-1)), and metric, intersection form
and Euler field determine the product by his construction. (2) The power k + 1 is the (k+1)-fold product with E, applied to the unit e_n. (3) "Lift" means that the derivative of pi maps Theta(x) to the vector at pi(x). (4) The theorems have a Coxeter element c of W as data; the conclusion does not depend on it, except that h is its order.
(5) The sentence on complex groups in Section 5.3 is on the literature and is not stated. A separate reader compared the three theorems with the print, and the definition IsFrobenius with a description in words: MATCH (READERS.md, Section 6).
-/

set_option autoImplicit false

noncomputable section
open MvPolynomial Matrix Module
open ComplexParking (Jac BasicInv)
open P6R95 (cx)
open ComplexParking.Printed

namespace StrongParking.Frobenius
open FlatStructure.Star
variable {n : ℕ}

/-- a polynomial with the constant derivative `a` along the last coordinate is linear in this coordinate -/
theorem eval_shift {last : Fin n} {a : ℂ} {q : MvPolynomial (Fin n) ℂ} (hq : pderiv last q = C a) (s : Fin n → ℂ) (t : ℂ) :
    eval (s + t • en last) q = eval s q + a * t := by
  classical
  let φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Polynomial ℂ := aeval fun i => Polynomial.C (s i) + if i = last then Polynomial.X else 0
  have h1 : ∀ q, Polynomial.derivative (φ q) = φ (pderiv last q) := fun q => by
    induction q using MvPolynomial.induction_on with
    | C a => rw [pderiv_C, map_zero, show φ (C a) = Polynomial.C a from aeval_C _ a, Polynomial.derivative_C]
    | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, Polynomial.derivative_mul, hp, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, pderiv_X]
      have : φ (X i) = Polynomial.C (s i) + if i = last then Polynomial.X else 0 := aeval_X _ i
      rw [this]
      by_cases hi : i = last
      · subst hi; simp; ring
      · rw [ite_eq_right hi, Pi.single_eq_of_ne hi]; simp; ring
  have h2 : ∀ t q, Polynomial.eval t (φ q) = eval (s + t • en last) q := fun t q => by
    induction q using MvPolynomial.induction_on with
    | C a => rw [show φ (C a) = Polynomial.C a from aeval_C _ a]; simp
    | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
    | mul_X p i hp =>
      rw [map_mul, Polynomial.eval_mul, hp, map_mul, eval_X, show φ (X i) = Polynomial.C (s i) + if i = last then Polynomial.X else 0 from aeval_X _ i]
      congr 1
      by_cases hi : i = last
      · subst hi; simp [en]
      · rw [ite_eq_right hi]; simp [en, hi]
  have h3 : Polynomial.derivative (φ q - Polynomial.C a * Polynomial.X) = 0 := by
    rw [Polynomial.derivative_sub, h1, hq, show φ (C a) = Polynomial.C a from aeval_C _ a]; simp
  have h4 := Polynomial.eq_C_of_derivative_eq_zero h3
  have h5 : ∀ t, eval (s + t • en last) q - a * t = (φ q - Polynomial.C a * Polynomial.X).coeff 0 := fun t => by
    have h6 := congrArg (Polynomial.eval t) h4
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, h2, Polynomial.eval_C] at h6
    exact h6
  have h7 := h5 0
  rw [zero_smul, add_zero, mul_zero, sub_zero] at h7
  linear_combination h5 t - h7

/-- the chain rule for the Jacobian matrices -/
theorem jac_comp {f τ p : Fin n → MvPolynomial (Fin n) ℂ} (hp : ∀ i, p i = aeval f (τ i)) (x : Fin n → ℂ) : Jac p x = Jac τ (Pm f x) * Jac f x :=
  Matrix.ext fun i s => by
    rw [Matrix.mul_apply]
    change eval x (pderiv s (p i)) = _
    rw [hp, NCBez.pderiv_aeval, map_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [map_mul, NCL.eval_aeval]; rfl

/-- the product of the Frobenius structure at the point `s` of the orbit space, in the coordinates `s`: the product `mul` in the flat coordinates `τ`, moved by the derivative of `τ` -/
def star (τ : Fin n → MvPolynomial (Fin n) ℂ) (η : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → Fin n → Fin n → MvPolynomial (Fin n) ℂ) (s u v : Fin n → ℂ) : Fin n → ℂ :=
  (Jac τ s)⁻¹ *ᵥ mul η c (Pm τ s) (Jac τ s *ᵥ u) (Jac τ s *ᵥ v)

/-- the Euler field `h⁻¹ ∑ d_i s_i ∂/∂s_i` -/
def Eu (d : Fin n → ℕ) (h : ℕ) (s : Fin n → ℂ) : Fin n → ℂ := (h : ℂ)⁻¹ • fun i => (d i : ℂ) * s i

/-- **The Frobenius structure on the orbit space of a real reflection group.** -/
theorem orbit_frobenius {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c)
    {f : Fin n → MvPolynomial (Fin n) ℂ} {d ds : Fin n → ℕ} {last : Fin n} {h : ℕ} {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
    (S : Setting (cx W) f d (fun j s => pderiv s (f (Fin.rev j))) ds last h) (hM : IsPencil f (fun j s => pderiv s (f (Fin.rev j))) last M0 M1) :
    ∃ (τ : Fin n → MvPolynomial (Fin n) ℂ) (η : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → Fin n → Fin n → MvPolynomial (Fin n) ℂ),
      IsFrobenius last d h η a ∧ (∃ Φ : MvPolynomial (Fin n) ℂ, ∀ i j k, pderiv i (pderiv j (pderiv k Φ)) = a i j k) ∧
      -- `τ` is a system of polynomial coordinates on the orbit space, `τ_i` has the weight `d_i`
      Function.Bijective (aeval τ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ) ∧ (∀ s, (Jac τ s).det ≠ 0) ∧
      (∀ s, Jac τ s *ᵥ Eu d h s = Eu d h (Pm τ s)) ∧ (∀ s, Jac τ s *ᵥ en last = en last) ∧
      -- in the coordinates `τ` the contravariant metric `∂G/∂s_n` is the constant matrix `η⁻¹`
      (∀ s, Jac τ s * (evm M1 s).submatrix id Fin.rev * (Jac τ s)ᵀ = η⁻¹) ∧
      -- `U(s)` is the multiplication by the Euler field, and `e_n` is the unit
      (∀ s u, Um last M0 M1 s *ᵥ u = star τ η a s (Eu d h s) u) ∧ ∀ s u, star τ η a s (en last) u = u := by
  classical
  have := hW.fin
  let _ : Fintype W := Fintype.ofFinite W
  have := FlatStructure.finRefl hW
  let _ : Fintype (FlatStructure.Refl W) := Fintype.ofFinite _
  obtain ⟨-, hsurj, -, hpos⟩ := inv_facts S
  have hfree := (ComplexParking.basicInv_free S.crg S.inv).1
  have hbas : NCL.BasicInv W f d := ⟨S.inv.hom, hpos, fun g hg x j => S.inv.inv j (HXP6R95Aux.e W ⟨g, hg⟩) x, hfree, fun q hq => S.inv.gen q fun w x => by
    obtain ⟨w, rfl⟩ := HXP6R95Aux.e_surj w
    exact hq w.1 w.2 x⟩
  obtain ⟨D, hρ, hd⟩ := exists_dat_deg W c hW hc hbas
  subst hd
  have hlast : last = D.last := by
    by_contra h1
    have h2 := D.d_lt last h1
    have h3 := S.mono (S.le_last D.last)
    rw [D.d_last] at h3; omega
  subst hlast
  have hDh : h = D.h := by rw [S.top, D.d_last]
  subst hDh
  choose β hβ hβ1 using fun s : FlatStructure.Refl W => unit_normal s.2.2
  obtain ⟨p, B, E, F, hr, hq⟩ := flat_exists D β hβ hρ hβ1 hW hc
  have hh := FlatStructure.h_ne D
  -- the invariants `p` in the coordinates `f`, and back
  have hpinv : ∀ i, ∃ q : MvPolynomial (Fin n) ℂ, p i = aeval f q := fun i => S.inv.gen (p i) fun w x => by
    obtain ⟨w, rfl⟩ := HXP6R95Aux.e_surj w
    obtain ⟨r, hr⟩ := hq i
    rw [hr, NCL.eval_aeval, NCL.eval_aeval]
    have h1 := D.P_act w x
    rw [FlatStructure.act_eq D hρ] at h1
    exact congrArg (fun z => eval z r) h1
  have hfp : ∀ i, ∃ q : MvPolynomial (Fin n) ℂ, f i = aeval p q := fun i => by
    obtain ⟨q, hq'⟩ := D.gen (f i) fun w x => by
      have h1 := S.inv.inv i (HXP6R95Aux.e W w) x
      rw [HXP6R95Aux.mat_e] at h1
      have h2 : (D.ρ w).map (algebraMap ℝ ℂ) = NCL.cmat w.1 := by rw [hρ]; rfl
      rw [h2]; exact h1
    choose r hr using hr
    exact ⟨aeval r q, by rw [hq', ← AlgHom.comp_apply, comp_aeval]; congr 2; exact funext hr⟩
  choose τ₀ hτ₀ using hpinv
  -- two mutually inverse substitutions
  have inverse : ∀ (p : Fin n → MvPolynomial (Fin n) ℂ) (B : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) (E : Matrix (Fin n) (Fin n) ℂ) (τ : Fin n → MvPolynomial (Fin n) ℂ),
      FlatSys β D.last D.d D.h p B E → (∀ i, p i = aeval f (τ i)) → (∀ i, ∃ q : MvPolynomial (Fin n) ℂ, f i = aeval p q) →
      Function.Bijective (aeval τ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ) ∧ ∀ s, (Jac τ s).det ≠ 0 := fun p B E τ F hτ hfp => by
    choose κ hκ using hfp
    have hpi : Function.Injective (aeval p : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ) := by
      rw [injective_iff_map_eq_zero]
      exact fun q hq => F.dense q fun x _ => by have := congrArg (eval x) hq; rwa [NCL.eval_aeval, map_zero] at this
    have hcf : ∀ q, aeval p q = aeval f (aeval τ q) := fun q => by
      rw [← AlgHom.comp_apply, comp_aeval]; congr 2; exact funext hτ
    have hcp : ∀ q, aeval f q = aeval p (aeval κ q) := fun q => by
      rw [← AlgHom.comp_apply, comp_aeval]; congr 2; exact funext hκ
    have h1 : ∀ i, aeval τ (κ i) = X i := fun i => hfree (by rw [← hcf, ← hκ, aeval_X])
    have h2 : ∀ q, aeval κ (aeval τ q) = q := fun q => hpi (by rw [← hcp, ← hcf])
    have h3 : ∀ q, aeval τ (aeval κ q) = q := fun q => hfree (by
      change aeval f _ = aeval f _
      rw [← hcf, ← hcp])
    refine ⟨⟨Function.LeftInverse.injective h2, Function.RightInverse.surjective h3⟩, fun s h0 => ?_⟩
    have h4 : (1 : Matrix (Fin n) (Fin n) ℂ) = Jac κ (Pm τ s) * Jac τ s := by
      rw [← jac_comp (p := fun i => X i) (fun i => (h1 i).symm) s]
      refine Matrix.ext fun i j => ?_
      change _ = eval s (pderiv j (X i))
      rw [pderiv_X, Matrix.one_apply, Pi.single_apply]
      split_ifs <;> simp_all
    have h5 := congrArg Matrix.det h4
    rw [det_one, det_mul, h0, mul_zero] at h5
    exact one_ne_zero h5
  -- the weights of `τ₀`
  have heul : ∀ i, WH D (τ₀ i) (D.d i : ℂ) := fun i => by
    change eul D (τ₀ i) = _
    rw [eul_apply]
    refine MvPolynomial.funext fun s => ?_
    obtain ⟨x, rfl⟩ := hsurj s
    have h1 := congrArg (eval x) (F.hom i)
    have h2 : ∀ j, ∑ s, x s * eval x (pderiv s (f j)) = D.d j * eval x (f j) := fun j => by
      have h2 := congrArg (eval x) (S.inv.hom j).sum_X_mul_pderiv
      rw [map_sum, nsmul_eq_mul, map_mul, map_natCast] at h2
      rw [← h2]; exact Finset.sum_congr rfl fun s _ => by rw [map_mul, eval_X]
    rw [map_mul, eval_C, hτ₀ i, NCL.eval_aeval] at h1
    rw [map_mul, eval_C]
    change _ = (D.d i : ℂ) * eval (Pm f x) (τ₀ i)
    refine Eq.trans ?_ h1
    rw [map_sum, map_sum]
    simp only [map_mul, eval_C, eval_X, NCBez.pderiv_aeval, map_sum, NCL.eval_aeval, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (D.d j : ℂ) * eval x (f j) * eval (Pm f x) (pderiv j (τ₀ i)) = _
    rw [← h2 j, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by
      change _ = x s * (eval (Pm f x) (pderiv j (τ₀ i)) * eval x (pderiv s (f j)))
      ring
  have hoff : ∀ i, i ≠ D.last → pderiv D.last (τ₀ i) = 0 := fun i hi => (heul i).pd.zero fun k hk => by
    have h3 := D.d_lt i hi
    have h4 : ((k + D.h : ℕ) : ℂ) = ((D.d i : ℕ) : ℂ) := by push_cast; linear_combination hk
    have h5 : k + D.h = D.d i := by exact_mod_cast h4
    omega
  obtain ⟨l, hl⟩ : ∃ l, pderiv D.last (τ₀ D.last) = C l := ⟨_, ((heul D.last).pd.congr (by rw [D.d_last, sub_self])).const 0⟩
  have hl0 : l ≠ 0 := fun h0 => (inverse p B E τ₀ F hτ₀ hfp).2 0 (det_eq_zero_of_column_eq_zero D.last fun i => by
    change eval 0 (pderiv D.last (τ₀ i)) = 0
    by_cases hi : i = D.last
    · rw [hi, hl, h0, C_0, map_zero]
    · rw [hoff i hi, map_zero])
  -- scale the last invariant
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin n → ℂ, ∀ i, μ i = if i = D.last then l⁻¹ else 1 := ⟨_, fun _ => rfl⟩
  have hμ0 : ∀ i, μ i ≠ 0 := fun i => by rw [hμ]; split_ifs; exacts [inv_ne_zero hl0, one_ne_zero]
  obtain ⟨B', E', F'⟩ := F.scale μ hμ0
  obtain ⟨τ, hτ⟩ : ∃ τ : Fin n → MvPolynomial (Fin n) ℂ, ∀ i, τ i = C (μ i) * τ₀ i := ⟨_, fun _ => rfl⟩
  have hpτ : ∀ i, C (μ i) * p i = aeval f (τ i) := fun i => by rw [hτ, map_mul, ← hτ₀, algHom_C, algebraMap_eq]
  have hfp' : ∀ i, ∃ q : MvPolynomial (Fin n) ℂ, f i = aeval (fun i => C (μ i) * p i) q := fun i => by
    obtain ⟨q, hq⟩ := hfp i
    refine ⟨aeval (fun k => C (μ k)⁻¹ * X k) q, ?_⟩
    rw [hq, ← AlgHom.comp_apply, comp_aeval]
    congr 2
    funext k
    simp only [map_mul, aeval_X, algHom_C, algebraMap_eq]
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ (hμ0 k), C_1, one_mul]
  obtain ⟨hbij, hdet⟩ := inverse _ B' E' τ F' hpτ hfp'
  have hτw : ∀ i, ∑ m, C (D.d m : ℂ) * X m * pderiv m (τ i) = C (D.d i : ℂ) * τ i := fun i => by
    rw [← eul_apply, hτ]; exact (heul i).C_mul (μ i)
  have hτl : ∀ i, pderiv D.last (τ i) = C (if i = D.last then 1 else 0) := fun i => by
    rw [hτ, pderiv_C_mul, hμ]
    split_ifs with hi
    · rw [hi, hl, ← C_mul, inv_mul_cancel₀ hl0]
    · rw [hoff i hi, mul_zero, C_0]
  have hEu : ∀ s, Jac τ s *ᵥ Eu D.d D.h s = Eu D.d D.h (Pm τ s) := fun s => by
    funext i
    have h1 := congrArg (eval s) (hτw i)
    rw [map_sum, map_mul, eval_C] at h1
    simp only [map_mul, eval_C, eval_X] at h1
    rw [Eu, Eu, mulVec_smul, Pi.smul_apply, Pi.smul_apply]
    congr 1
    refine Eq.trans ?_ h1
    change ∑ j, eval s (pderiv j (τ i)) * ((D.d j : ℂ) * s j) = _
    refine Finset.sum_congr rfl fun j _ => ?_
    · change eval s (pderiv j (τ i)) * ((D.d j : ℂ) * s j) = (D.d j : ℂ) * s j * eval s (pderiv j (τ i))
      ring
  have hen : ∀ s, Jac τ s *ᵥ en D.last = en D.last := fun s => by
    funext i
    rw [en, mulVec_single_one]
    change eval s (pderiv D.last (τ i)) = _
    rw [hτl, eval_C, Pi.single_apply]
  -- the Gram matrix in the coordinates `τ`
  let K : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ := fun s => Matrix.of fun j i => Jac τ s i (Fin.rev j)
  have hK : ∀ (A : Matrix (Fin n) (Fin n) ℂ) s, A.submatrix id Fin.rev * (Jac τ s)ᵀ = A * K s := fun A s => Matrix.ext fun i j => by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (Equiv.sum_comp Fin.revPerm fun k => A i k * K s k j)
    change A i (Fin.rev k) * Jac τ s j k = A i (Fin.rev k) * Jac τ s j (Fin.rev (Fin.rev k))
    rw [Fin.rev_rev]
  have hgram : ∀ s, Jac τ s * ((evm M0 s + s D.last • evm M1 s) * K s) = B'.map (eval (Pm τ s)) := fun s => by
    obtain ⟨x, rfl⟩ := hsurj s
    have h1 := hM.eq x
    have h2 : Fm (fun j s => pderiv s (f (Fin.rev j))) x * K (Pm f x) = (Jac τ (Pm f x) * Jac f x)ᵀ := Matrix.ext fun s i => by
      rw [Matrix.mul_apply, transpose_apply, Matrix.mul_apply]
      refine (Equiv.sum_comp Fin.revPerm fun k => Fm (fun j s => pderiv s (f (Fin.rev j))) x s k * K (Pm f x) k i).symm.trans (Finset.sum_congr rfl fun k _ => ?_)
      change eval x (pderiv s (f (Fin.rev (Fin.rev k)))) * Jac τ (Pm f x) i (Fin.rev (Fin.rev k)) = Jac τ (Pm f x) i k * eval x (pderiv s (f k))
      rw [Fin.rev_rev, mul_comm]
    rw [← h1, Matrix.mul_assoc, h2, ← Matrix.mul_assoc, ← jac_comp hpτ]
    refine Matrix.ext fun i j => ?_
    have h3 := congrArg (eval x) (F'.gram i j)
    rw [NCL.eval_aeval, map_sum] at h3
    have h4 : (fun i => eval x (C (μ i) * p i)) = Pm τ (Pm f x) := funext fun i => by rw [hpτ, NCL.eval_aeval]; rfl
    rw [h4] at h3
    rw [Matrix.map_apply, h3, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun s _ => by rw [map_mul]; rfl
  have hmet : ∀ s, Jac τ s * (evm M1 s * K s) = E' := fun s => by
    have h1 := hgram (s + (1 : ℂ) • en D.last)
    have h2 := hgram s
    have h3 : ∀ i j, eval (s + (1 : ℂ) • en D.last) (pderiv j (τ i)) = eval s (pderiv j (τ i)) := fun i j => by
      have h4 := eval_shift (last := D.last) (a := 0) (q := pderiv j (τ i)) (by rw [pd_comm, hτl, pderiv_C, C_0]) s 1
      rw [h4, zero_mul, add_zero]
    have h5 : Jac τ (s + (1 : ℂ) • en D.last) = Jac τ s := Matrix.ext fun i j => h3 i j
    have h6 : K (s + (1 : ℂ) • en D.last) = K s := by simp only [K, h5]
    have h7 : evm M0 (s + (1 : ℂ) • en D.last) = evm M0 s := Matrix.ext fun i j => hM.free0 i j s 1
    have h8 : evm M1 (s + (1 : ℂ) • en D.last) = evm M1 s := Matrix.ext fun i j => hM.free1 i j s 1
    have h9 : Pm τ (s + (1 : ℂ) • en D.last) = Pm τ s + (1 : ℂ) • en D.last := funext fun i => by
      change eval _ (τ i) = eval s (τ i) + _
      rw [eval_shift (hτl i) s 1, Pi.smul_apply, en, Pi.single_apply]; simp
    have h10 : (s + (1 : ℂ) • en D.last) D.last = s D.last + 1 := by simp [en]
    rw [h5, h6, h7, h8, h9, h10] at h1
    have h11 : B'.map (eval (Pm τ s + (1 : ℂ) • en D.last)) = B'.map (eval (Pm τ s)) + E' := Matrix.ext fun i j => by
      rw [Matrix.map_apply, eval_shift (F'.der i j), Matrix.add_apply, Matrix.map_apply, mul_one]
    rw [h11, ← h2] at h1
    have h12 : Jac τ s * ((evm M0 s + (s D.last + 1) • evm M1 s) * K s) = Jac τ s * ((evm M0 s + s D.last • evm M1 s) * K s) + Jac τ s * (evm M1 s * K s) := by
      rw [← Matrix.mul_add, ← Matrix.add_mul, add_smul, one_smul, add_assoc]
    rw [h12] at h1
    exact add_left_cancel h1
  have hII : E'⁻¹⁻¹ = E' := nonsing_inv_nonsing_inv E' F'.det.isUnit
  have hUm : ∀ s, Jac τ s * Um D.last M0 M1 s = B'.map (eval (Pm τ s)) * E'⁻¹ * Jac τ s := fun s => by
    have h1 : (evm M1 s * K s).det ≠ 0 := fun h0 => F'.det (by rw [← hmet s, det_mul, h0, mul_zero])
    have h2 : IsUnit (evm M1 s).det := by
      rw [det_mul] at h1; exact (left_ne_zero_of_mul h1).isUnit
    have h3 : Jac τ s * Um D.last M0 M1 s * (evm M1 s * K s) = B'.map (eval (Pm τ s)) * E'⁻¹ * Jac τ s * (evm M1 s * K s) := by
      rw [Matrix.mul_assoc (B'.map _ * E'⁻¹), hmet, Matrix.mul_assoc _ E'⁻¹, nonsing_inv_mul E' F'.det.isUnit, Matrix.mul_one, ← hgram, Um]
      rw [Matrix.mul_assoc (Jac τ s), Matrix.mul_assoc (evm M0 s + _), ← Matrix.mul_assoc (evm M1 s)⁻¹, nonsing_inv_mul _ h2, Matrix.one_mul]
    have h4 := congrArg (· * (evm M1 s * K s)⁻¹) h3
    rwa [mul_nonsing_inv_cancel_right _ _ h1.isUnit, mul_nonsing_inv_cancel_right _ _ h1.isUnit] at h4
  have hinv : ∀ s (u : Fin n → ℂ), (Jac τ s)⁻¹ *ᵥ (Jac τ s *ᵥ u) = u := fun s u => by
    rw [mulVec_mulVec, nonsing_inv_mul _ (hdet s).isUnit, one_mulVec]
  refine ⟨τ, E'⁻¹, cc D.d D.h B' E', F'.frobenius, F'.potential, hbij, hdet, hEu, hen, fun s => ?_, fun s u => ?_, fun s u => ?_⟩
  · rw [hII, Matrix.mul_assoc, hK, hmet]
  · have h1 := F'.mulE (Pm τ s) (Jac τ s *ᵥ u)
    have h2 : (fun m => (D.h : ℂ)⁻¹ * (D.d m * Pm τ s m)) = Jac τ s *ᵥ Eu D.d D.h s := by rw [hEu]; rfl
    have h3 : Jac τ s *ᵥ (Um D.last M0 M1 s *ᵥ u) = (B'.map (eval (Pm τ s)) * E'⁻¹) *ᵥ (Jac τ s *ᵥ u) := by rw [mulVec_mulVec, hUm, ← mulVec_mulVec]
    rw [star, ← h2, h1, ← h3, hinv]
  · rw [star, hen, en, F'.frobenius.mul_unit, hinv]

/-- `x` is a fixed point of `Θ` if and only if `ε^(k+1) = ε` at `π(x)`, for each product in which the multiplication by the Euler field is `U` -/
theorem theta_fixed {W : Subgroup (GL (Fin n) ℂ)} {f : Fin n → MvPolynomial (Fin n) ℂ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {d ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
    {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1)
    {τ : Fin n → MvPolynomial (Fin n) ℂ} {η : Matrix (Fin n) (Fin n) ℂ} {a : Fin n → Fin n → Fin n → MvPolynomial (Fin n) ℂ}
    (hU : ∀ s u, Um last M0 M1 s *ᵥ u = star τ η a s (Eu d h s) u) (k : ℕ) (x : Fin n → ℂ) :
    Theta f θ last h M0 M1 k x = x ↔ (star τ η a (Pm f x) (-Eu d h (Pm f x)))^[k + 1] (en last) = -Eu d h (Pm f x) := by
  have e0 : ∀ u, star τ η a (Pm f x) (-Eu d h (Pm f x)) u = (-1 : ℂ) • (Um last M0 M1 (Pm f x) *ᵥ u) := fun u => by
    rw [hU, star, star, ← neg_one_smul ℂ (Eu d h (Pm f x)), mulVec_smul, mul_smul_left, mulVec_smul]
  have e1 : ∀ m, (star τ η a (Pm f x) (-Eu d h (Pm f x)))^[m] (en last) = (-1 : ℂ) ^ m • (Um last M0 M1 (Pm f x) ^ m *ᵥ en last) := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', ih, e0, mulVec_smul, mulVec_mulVec, ← pow_succ', smul_smul, ← pow_succ']
  have e2 : Um last M0 M1 (Pm f x) *ᵥ en last = Eu d h (Pm f x) := TextSection45.euler_field S hM _
  let X : Fin n → MvPolynomial (Fin n) ℂ := fun i => C (((-1 : ℂ) ^ k • (Um last M0 M1 (Pm f x) ^ k *ᵥ en last)) i)
  have e3 : ∀ s, Pm X s = (-1 : ℂ) ^ k • (Um last M0 M1 (Pm f x) ^ k *ᵥ en last) := fun s => funext fun i => eval_C _
  have e4 : TX f θ h M1 X x = Theta f θ last h M0 M1 k x := by
    rw [TX, e3, Theta, mulVec_smul, mulVec_mulVec, smul_smul, mul_comm]
  rw [← e4, TX_sub S hM, GX, e3, e1, e2, mulVec_smul, mulVec_mulVec, ← pow_succ', pow_succ (-1 : ℂ) k, mul_neg_one, neg_smul, neg_inj, sub_eq_zero]

/-- **The system `Θ` is the lift of `(-1)^k h E^(k+1)`**, `E` the Euler field and the power for the product of a Frobenius structure on the orbit space (the structure of `orbit_frobenius`) -/
theorem theta_frobenius {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c)
    {f : Fin n → MvPolynomial (Fin n) ℂ} {d ds : Fin n → ℕ} {last : Fin n} {h : ℕ} {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
    (S : Setting (cx W) f d (fun j s => pderiv s (f (Fin.rev j))) ds last h) (hM : IsPencil f (fun j s => pderiv s (f (Fin.rev j))) last M0 M1) :
    ∃ (τ : Fin n → MvPolynomial (Fin n) ℂ) (η : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → Fin n → Fin n → MvPolynomial (Fin n) ℂ),
      IsFrobenius last d h η a ∧ (∃ Φ : MvPolynomial (Fin n) ℂ, ∀ i j k, pderiv i (pderiv j (pderiv k Φ)) = a i j k) ∧
      Function.Bijective (aeval τ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ) ∧ (∀ s, (Jac τ s).det ≠ 0) ∧
      (∀ s, Jac τ s *ᵥ Eu d h s = Eu d h (Pm τ s)) ∧ (∀ s, Jac τ s *ᵥ en last = en last) ∧
      (∀ s, Jac τ s * (evm M1 s).submatrix id Fin.rev * (Jac τ s)ᵀ = η⁻¹) ∧
      (∀ s u, Um last M0 M1 s *ᵥ u = star τ η a s (Eu d h s) u) ∧ (∀ s u, star τ η a s (en last) u = u) ∧
      (∀ (k : ℕ) (x : Fin n → ℂ), Jac f x *ᵥ Theta f (fun j s => pderiv s (f (Fin.rev j))) last h M0 M1 k x =
        ((-1) ^ k * (h : ℂ)) • (star τ η a (Pm f x) (Eu d h (Pm f x)))^[k + 1] (en last)) ∧
      -- `x` is a fixed point of `Θ` if and only if `ε^(k+1) = ε` at `π(x)`, `ε` the negative of the Euler field
      ∀ (k : ℕ) (x : Fin n → ℂ), Theta f (fun j s => pderiv s (f (Fin.rev j))) last h M0 M1 k x = x ↔
        (star τ η a (Pm f x) (-Eu d h (Pm f x)))^[k + 1] (en last) = -Eu d h (Pm f x) := by
  obtain ⟨τ, η, a, h1, h0, h2, h3, h4, h5, h6, h7, h8⟩ := orbit_frobenius hW hc S hM
  refine ⟨τ, η, a, h1, h0, h2, h3, h4, h5, h6, h7, h8, fun k x => ?_, fun k x => ?_⟩
  swap; · exact theta_fixed S hM h7 k x
  have e1 : ∀ m, (star τ η a (Pm f x) (Eu d h (Pm f x)))^[m] (en last) = Um last M0 M1 (Pm f x) ^ m *ᵥ en last := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', ih, ← h7, mulVec_mulVec, ← pow_succ']
  rw [e1, Theta, mulVec_smul, mulVec_mulVec, ← Matrix.mul_assoc, (lemma_linear S hM).2.2.2.1, ← pow_succ']

/-- For a real group the gradients `ξ_j = ∇f_(n+1-j)` of basic invariants of increasing degrees give the setting of the paper, with `h` the order of a Coxeter element -/
theorem real_setting {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c)
    {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hf : BasicInv (cx W) f d) (hd : Monotone d) :
    ∃ last : Fin n, Setting (cx W) f d (fun j s => pderiv s (f (Fin.rev j))) (fun j => d (Fin.rev j) - 2) last (orderOf c) := by
  obtain ⟨h1, h2, -, -, h5⟩ := TextGradients.gradients_basis hW hc hf
  have hn := HXP6R95Aux.n_pos hW
  refine ⟨⟨n - 1, by omega⟩, HXP6R95Aux.crg hW hc, hf, ⟨fun j s => h1.hom (Fin.rev j) s, fun j => h1.equiv (Fin.rev j), fun F hF => ?_⟩, fun i => Fin.mk_le_mk.mpr (by omega), hd,
    ((TextRealGroups.coxeter_spectrum hW hc hf hd).1 _ rfl).symm, fun i => ?_⟩
  · obtain ⟨a, ha⟩ := h1.gen F hF
    refine ⟨fun j => a (Fin.rev j), fun s => ?_⟩
    rw [ha s]
    exact (Equiv.sum_comp Fin.revPerm fun j => aeval f (a j) * pderiv s (f j)).symm
  · have := h5 hd i; have := h2 i; have := h2 (Fin.rev i); omega

/-- **Section 5.3 for each real group, from the group and its basic invariants alone**: the pencil exists, and the conclusions of `theta_frobenius` hold for it -/
theorem real_frobenius {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c)
    {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hf : BasicInv (cx W) f d) (hd : Monotone d) :
    ∃ (last : Fin n) (M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)), IsPencil f (fun j s => pderiv s (f (Fin.rev j))) last M0 M1 ∧
    ∃ (τ : Fin n → MvPolynomial (Fin n) ℂ) (η : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → Fin n → Fin n → MvPolynomial (Fin n) ℂ),
      IsFrobenius last d (orderOf c) η a ∧ (∀ s, (Jac τ s).det ≠ 0) ∧
      (∀ s, Jac τ s * (evm M1 s).submatrix id Fin.rev * (Jac τ s)ᵀ = η⁻¹) ∧
      (∀ s u, Um last M0 M1 s *ᵥ u = star τ η a s (Eu d (orderOf c) s) u) ∧ (∀ s u, star τ η a s (en last) u = u) ∧
      (∀ (k : ℕ) (x : Fin n → ℂ), Jac f x *ᵥ Theta f (fun j s => pderiv s (f (Fin.rev j))) last (orderOf c) M0 M1 k x =
        ((-1) ^ k * (orderOf c : ℂ)) • (star τ η a (Pm f x) (Eu d (orderOf c) (Pm f x)))^[k + 1] (en last)) ∧
      -- `x` is a fixed point of `Θ` if and only if `ε^(k+1) = ε` at `π(x)`, `ε` the negative of the Euler field
      ∀ (k : ℕ) (x : Fin n → ℂ), Theta f (fun j s => pderiv s (f (Fin.rev j))) last (orderOf c) M0 M1 k x = x ↔
        (star τ η a (Pm f x) (-Eu d (orderOf c) (Pm f x)))^[k + 1] (en last) = -Eu d (orderOf c) (Pm f x) := by
  obtain ⟨last, S⟩ := real_setting hW hc hf hd
  obtain ⟨⟨M0, M1⟩, hM, -⟩ := pencil_exists S
  obtain ⟨τ, η, a, h1, -, -, h3, -, -, h6, h7, h8, h9, h10⟩ := theta_frobenius hW hc S hM
  exact ⟨last, M0, M1, hM, τ, η, a, h1, h3, h6, h7, h8, h9, h10⟩

end StrongParking.Frobenius

#print axioms StrongParking.Frobenius.orbit_frobenius
#print axioms StrongParking.Frobenius.theta_frobenius
#print axioms StrongParking.Frobenius.real_frobenius
