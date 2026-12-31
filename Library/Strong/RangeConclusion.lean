/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Strong.Range
public import Library.ComplexReflection.Groups

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Theorem 12.1, The Strong Parking Conjecture for reflection groups.

Objects. W is a finite irreducible real reflection group of R^n, given as a group of linear isometries, c is a Coxeter element, h is the order of c, and k = m+1 with a natural number m >= 0. A choice (Choice) is a vector Theta of n homogeneous polynomials of the degree k*h + 1 with the only common zero 0 (also stated as: the quotient of the polynomial ring by the ideal of the Theta_i has finite dimension) and with Theta(w x) = w Theta(x) for all w in W. In the paper this is a system of (W, k). V^Theta is the set of the x in C^n with Theta(x) = x. A fixed point is simple if the matrix of the partial derivatives of Theta_i - x_i has a determinant that is not 0 there.
The conclusion (Conclusion) for Theta says: V^Theta has (k*h + 1)^n elements, all of them are simple, and there is a bijection from V^Theta onto the set Park of the noncrossing parking functions (pairs of a coset and a tuple) that commutes with W and carries the multiplication by exp(2*pi*i/(k*h)) to the map g. The strong form (Strong) says that the conclusion holds for every choice Theta.

VT_eq. The polynomial Theta_i - X_i has the value 0 at x if and only if Theta_i(x) = x_i.

good_of. All parts of the definition of a good map for the complex matrix group of W (homogeneous, only zero 0, equivariant, simple fixed points) are parts of the definition of a choice or the hypothesis. The two forms of the equivariance are the same after the matrices of W are written out (crho_coe).

conclusion_of_simple. Let all fixed points of Theta be simple. The theorem of Bezout for a homogeneous system of the degree D = k*h + 1 >= 2 with the only zero 0 and with simple fixed points gives D^n fixed points. This is the first clause; the second clause is the hypothesis. For the third clause we take one system Theta_0 of (W, k) with simple fixed points for which the equivariant bijection onto Park is known; the theorem on the existence of a good system gives it. By good_of both Theta and Theta_0 are good maps of the same group and the same degree. The theorem good_iso gives a bijection between their fixed point sets that commutes with W and with the multiplication by exp(2*pi*i/(k*h)). The composition is the bijection for Theta.

strong_iff. Let the strong form hold for (W, c, k). Then every choice has only simple fixed points, by the second clause. By strong_only_if this forces n = 1, or n = 2 and k = 1, or n = 2, k = 2 and h odd. This is the part of the paper for n >= 3 and the computation for n = 2. Conversely let (n, k, h) be in this range. By range_simple every choice Theta has only simple fixed points, and conclusion_of_simple gives the conclusion for Theta.

=== STATEMENTS
* VT_eq : For each n and each vector Theta of n complex polynomials in n variables: the set of the x in C^n at which all Theta_i - X_i have the value 0 is equal to the set of the x with Theta_i(x) = x_i for all i.
  Reader verdict: FAITHFUL
* good_of : Let W be a group of linear isometries of R^n, c in W with the order h, m >= 0 a natural number, and let Theta be a choice for (W, c, m): the Theta_i are homogeneous of the degree (m+1)*h + 1, their only common zero in C^n is 0, the quotient of the polynomial ring by their ideal is finite over C, and Theta(w x) = w Theta(x) for all w in W. Let det(d(Theta_i - x_i)/dx_j) be not 0 at each x with Theta(x) = x. Then Theta is a good map of the degree (m+1)*h + 1 for the group of the complex matrices of W: homogeneous of this degree, with the only zero 0, equivariant, and with simple fixed points only.
  Reader verdict: FAITHFUL
* conclusion_of_simple : Let W be a finite irreducible real reflection group on R^n, c a Coxeter element of the order h, m >= 0 a natural number and k = m+1. Let Theta be a choice for (W, c, m) for which det(d(Theta_i - x_i)/dx_j) is not 0 at each fixed point. Then the fixed point set V^Theta has (k*h + 1)^n elements, all of them are simple, and there is a bijection from V^Theta onto the set of the noncrossing parking functions of (W, c, k) that commutes with W and carries the multiplication by exp(2*pi*i/(k*h)) to the map g of the noncrossing parking functions.
  Reader verdict: FAITHFUL
* strong_iff : Let W be a finite irreducible real reflection group on R^n, c a Coxeter element of the order h, m >= 0 a natural number and k = m+1. The conclusion (V^Theta has (k*h + 1)^n elements, all simple, with a bijection onto the noncrossing parking functions that commutes with W and carries the multiplication by exp(2*pi*i/(k*h)) to g) holds for every choice Theta for (W, c, m) if and only if n = 1, or n = 2 and k = 1, or n = 2, k = 2 and h is odd.
  Reader verdict: FAITHFUL
-/

/-! # From simple zeros to the strong statement

-/

noncomputable section

open MvPolynomial Module Matrix NCCount

open NCL (EV)

namespace PARKRANGE

variable {n : ℕ}

/-- `W` as a group of complex matrices -/
def crho (W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)) : W →* GL (Fin n) ℂ :=
  MonoidHom.toHomUnits { toFun := fun w => NCL.cmat w.1, map_one' := NCL.cmat_one, map_mul' := NCL.cmat_mul }

variable {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)}

theorem crho_coe (w : W) : ((crho W w : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = C86.cM W w := (C86.cM_eq w).symm

theorem VT_eq (θ : Fin n → MvPolynomial (Fin n) ℂ) : C86.VT θ = ComplexParking.VT θ := by
  ext x; simp [C86.VT, ComplexParking.VT, sub_eq_zero]

theorem good_of {c : W} {m : ℕ} {θ : Fin n → MvPolynomial (Fin n) ℂ} (h : PARKSTRONG.Choice W c m θ)
    (h2 : ∀ x ∈ C86.VT θ, (Matrix.of fun i j => eval x (pderiv j (θ i - X i))).det ≠ 0) :
    ComplexParking.IsGoodMap (crho W).range ((m + 1) * orderOf c + 1) θ where
  hom := h.hom
  zero := h.zero
  equiv := by
    rintro ⟨_, w, rfl⟩ x
    funext i
    change eval (((crho W w : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ x) (θ i) = (((crho W w : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ fun s => eval x (θ s)) i
    rw [crho_coe, h.equiv]; rfl
  simple := fun x hx => h2 x (by rw [VT_eq]; exact hx)

/-- a system with only simple fixed points satisfies the conclusion of the conjecture -/
theorem conclusion_of_simple {c : W} {m : ℕ} (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) {θ : Fin n → MvPolynomial (Fin n) ℂ}
    (hθ : PARKSTRONG.Choice W c m θ) (hs : ∀ x ∈ C86.VT θ, (Matrix.of fun i j => eval x (pderiv j (θ i - X i))).det ≠ 0) :
    PARKSTRONG.Conclusion W c m θ := by
  have : Finite W := hW.fin
  have hh : 1 ≤ orderOf c := orderOf_pos c
  have hk : 1 ≤ m + 1 := by omega
  have hD := two_le_deg c m
  refine ⟨?_, hs, ?_⟩
  · have h1 := NCBez.bez θ ((m + 1) * orderOf c + 1) hD hθ.hom hθ.zero (fun x hx => hs x fun i => by rw [map_sub, eval_X, hx, sub_self])
    rw [Fintype.card_fin] at h1
    rw [← h1]; congr 1; ext x; simp [C86.VT, sub_eq_zero]
  · obtain ⟨θ0, a, z, f, e, -, s, Φ, h1, h2, h3⟩ := C86.unit_RHOINT _ W c m hW hc
    have hg0 := good_of (c := c) (m := m) ⟨a, z, f, e⟩ s
    have hg := good_of hθ hs
    obtain ⟨g, f1, f2, f3⟩ := ComplexParking.good_iso hk hh hg hg0
    rw [← VT_eq, ← VT_eq] at f1
    rw [← VT_eq] at f2 f3
    have eo : ComplexParking.om (m + 1) (orderOf c) = Complex.exp (2 * Real.pi * Complex.I / (((m + 1 : ℕ) : ℂ) * orderOf c)) := rfl
    have f2' : ∀ w : W, ∀ x ∈ C86.VT θ, g (C86.cM W w *ᵥ x) = C86.cM W w *ᵥ g x := fun w x hx => by
      have := f2 ⟨crho W w, w, rfl⟩ x hx
      change g (((crho W w : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ x) = ((crho W w : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ g x at this
      rwa [crho_coe] at this
    have self : ∀ x ∈ C86.VT θ, (fun s => eval x (θ s)) = x := fun x hx => by rw [VT_eq] at hx; exact funext hx
    refine ⟨fun x => Φ (g x), h1.comp f1, fun w x hx => ⟨?_, ?_⟩, fun x hx => ⟨?_, ?_⟩⟩
    · rw [VT_eq]; intro i
      have := congrFun (hg.equiv ⟨crho W w, w, rfl⟩ x) i
      change eval (((crho W w : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ x) (θ i) = (((crho W w : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ fun s => eval x (θ s)) i at this
      rwa [crho_coe, self x hx] at this
    · simp only [f2' w x hx]; exact (h2 w _ (f1.1 hx)).2
    · rw [VT_eq, ← eo]; intro i
      have := congrFun (ComplexParking.good_equiv hk hh hg 1 1 x) i
      simp only [zpow_one, ComplexParking.mat_one, one_mulVec] at this
      rw [this, self x hx]
    · rw [← eo]; simp only [f3 x hx]; exact (h3 _ (f1.1 hx)).2

/-- **the strong version of the conjecture holds for `W`, `c` and `k = m + 1` if and only if** `n = 1`, or `n = 2` and `k = 1`, or `n = 2`,
`k = 2` and `h` is odd -/
theorem strong_iff (W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)) (c : W) (m : ℕ) (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) :
    PARKSTRONG.Strong W c m ↔ InRange n (m + 1) (orderOf c) :=
  ⟨strong_only_if W c m hW hc, fun h θ hθ => conclusion_of_simple hW hc hθ ((range_simple W c m hW hc).mpr h θ hθ)⟩

end PARKRANGE

end
