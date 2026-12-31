/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.ShortProofs.AppendixBNotReduced

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Place: the paper "The Strong Parking Conjecture for reflection groups".

=== HAND PROOF
Let m be the degree of the maps of H. As H contains no system, each T in H has a zero that is not 0. The incidence set of the pairs (T, [y]) with T(y) = 0 is closed, and its projection to H is closed and onto. H is irreducible, so one irreducible component I maps onto H. Let K be the cone over the image of I in P(V), and P its prime ideal (AppendixB.exists_cone). Each T in H has a zero in K that is not 0.
(1) The fibre of I over [y] lies in the kernel of T -> T(y) on H. So dim H <= dim I <= dim K - 1 + dim H - dim H(y) for general y. The dimension of H(y) is largest for general y, so the inequality holds for all y of K.
(2) At a general smooth point of I the differential of I -> H is onto. So for S in H there is u with S(y) + dT(y)u = 0. dT(y) is symmetric, because T is a gradient, and dT(y)y = mT(y) = 0. So (S(y), y) = 0.
(3) If dim B(y) = dim H(y) for general y, then the zeros of the maps of B over the general part of K form an irreducible set whose image in B is larger than the hyperplane H. So every map of B has a zero that is not 0, against the system in B. So T(y) = 0 implies Upsilon(T) = 0 on B for general y, Upsilon(T) is a linear form in T(y), and dim B(y) = dim H(y) + 1 at these points; (1) gives the inequality.
The point 0 is in K, because K is not empty and is stable under scalars.

=== PRINTED TEXT
(a) Section B.3: "For a linear subspace $\mathcal H$ of $\mathcal A$ and $y \in V$ put $\mathcal H(y) \coloneqq \{T(y) : T \in \mathcal H\}$. Suppose that $\mathcal H$ contains no system. So every element of $\mathcal H$ has a zero $\ne 0$. The set \[ \{(T,[y]) \in \mathcal H \times \PP(V) : T(y) = 0\} \] is closed, and its projection to $\mathcal H$ is closed and onto. As $\mathcal H$ is irreducible, this set has an irreducible component $\mathcal I$ with the image $\mathcal H$. Let $\mathcal K \subseteq V$ be the irreducible cone over the closure of the image of $\mathcal I$ in $\PP(V)$. So every element of $\mathcal H$ has a zero in $\mathcal K \setminus \{0\}$."
(b) Section B.3 (1): "(1) \emph{For general $y \in \mathcal K$ we have $\dim\mathcal K \ge 1 + \dim\mathcal H(y)$.}"
(c) Section B.3 (2): "(2) \emph{If $\mathcal H$ consists of gradients of invariants, then $(S(y),y) = 0$ for all $S \in \mathcal H$ and $y \in \mathcal K$.}"
(d) Section B.3 (3): "(3) \emph{Let $\mathcal H$ be the kernel of a linear form $\Upsilon \ne 0$ on a subspace $\mathcal B$ of $\mathcal A$ that contains a system. Then for general $y \in \mathcal K$ there is a vector $\nu \in V$ with $\Upsilon(T) = (\nu, T(y))$ for all $T \in \mathcal B$, and $\dim\mathcal K \ge \dim\mathcal B(y)$.}"

=== STATEMENTS
* cone_exists : H is a linear space of polynomial maps C^n -> C^n that are homogeneous of one degree m, and no element of H has 0 as its only zero (hno; for H in the space A of the paper this says that H contains no system). There are a prime ideal P and a set K such that K is the set of the zeros of P and P is the set of the polynomials that are 0 on K (so K is irreducible and closed); 0 is in K; K is stable under scalars; each T in H has a zero in K that is not 0; and
  (1) 1 + dim H(y) <= dim K for all y in K, where dim K is the transcendence degree of the coordinate ring over C;
  (2) if each T in H is the gradient of a homogeneous polynomial of degree m + 1, then (T(y), y) = 0 for T in H and y in K;
  (3) if H is the kernel of a linear form Upsilon, not 0, on a space B that contains a map with the only zero 0, then for all y of K outside the zeros of one polynomial b that is not in P there is nu with Upsilon(T) = (nu, T(y)) for all T in B; and dim B(y) <= dim K for all y in K.

Differences. (1) Equivariance is not needed, so H is any space of homogeneous maps of one degree. (2) The inequalities hold for all y in K, not only for general y. (3) The incidence component I is not in the statement. (4) Upsilon is a linear form on all polynomial maps and only its values on B are used. (5) Statement (4) of Section B.3 is not in this module.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed sentence.
* cone_exists : STRONGER: the bounds hold at each y in K, and H need not be equivariant. Statement (4) of Section B.3 is not in it; it is AppendixB.gradient_system.
-/

namespace StrongParking.TextCone

open MvPolynomial Module Matrix

variable {n : ℕ}

/-- the space `H(y)` of the values at `y` -/
noncomputable def vals (H : Submodule ℂ (Fin n → MvPolynomial (Fin n) ℂ)) (y : Fin n → ℂ) : Submodule ℂ (Fin n → ℂ) :=
  Submodule.span ℂ {x | ∃ T ∈ H, x = fun i => eval y (T i)}

theorem vals_eq (H : Submodule ℂ (Fin n → MvPolynomial (Fin n) ℂ)) (y : Fin n → ℂ) : vals H y = H.map (AppendixB.ev y) := by
  have : {x | ∃ T ∈ H, x = fun i => eval y (T i)} = (H.map (AppendixB.ev y) : Set (Fin n → ℂ)) := Set.ext fun x =>
    ⟨fun ⟨T, hT, h⟩ => ⟨T, hT, h.symm⟩, fun ⟨T, hT, h⟩ => ⟨T, hT, h.symm⟩⟩
  rw [vals, this, Submodule.span_eq]

/-! ## B.3: the cone of a linear space without a system -/
theorem cone_exists (H : Submodule ℂ (Fin n → MvPolynomial (Fin n) ℂ)) (m : ℕ) (hm : ∀ T ∈ H, ∀ i, (T i).IsHomogeneous m)
    (hno : ¬ ∃ T ∈ H, ∀ x : Fin n → ℂ, (∀ i, eval x (T i) = 0) → x = 0) :
    ∃ (P : Ideal (MvPolynomial (Fin n) ℂ)) (K : Set (Fin n → ℂ)), P.IsPrime ∧ (∀ y, y ∈ K ↔ ∀ g ∈ P, eval y g = 0) ∧ (∀ g, g ∈ P ↔ ∀ y ∈ K, eval y g = 0) ∧
      0 ∈ K ∧ (∀ y ∈ K, ∀ a : ℂ, a • y ∈ K) ∧
      (∀ T ∈ H, ∃ y ∈ K, y ≠ 0 ∧ ∀ i, eval y (T i) = 0) ∧
      (∀ y ∈ K, ((1 + finrank ℂ (vals H y) : ℕ) : Cardinal) ≤ Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ P)) ∧
      ((∀ T ∈ H, ∃ p : MvPolynomial (Fin n) ℂ, p.IsHomogeneous (m + 1) ∧ ∀ i, T i = pderiv i p) → ∀ T ∈ H, ∀ y ∈ K, (fun i => eval y (T i)) ⬝ᵥ y = 0) ∧
      ∀ (B : Submodule ℂ (Fin n → MvPolynomial (Fin n) ℂ)) (Υ : (Fin n → MvPolynomial (Fin n) ℂ) →ₗ[ℂ] ℂ), (∀ T ∈ B, ∀ i, (T i).IsHomogeneous m) →
        (∀ T, T ∈ H ↔ T ∈ B ∧ Υ T = 0) → (∃ T ∈ B, Υ T ≠ 0) → (∃ T ∈ B, ∀ x : Fin n → ℂ, (∀ i, eval x (T i) = 0) → x = 0) →
        (∃ b, b ∉ P ∧ ∀ y ∈ K, eval y b ≠ 0 → ∃ ν : Fin n → ℂ, ∀ T ∈ B, Υ T = ν ⬝ᵥ fun i => eval y (T i)) ∧
        ∀ y ∈ K, ((finrank ℂ (vals B y) : ℕ) : Cardinal) ≤ Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ P) := by
  obtain ⟨P, hP⟩ := AppendixB.exists_cone hm hno
  have hp := hP.prime
  refine ⟨P, AppendixB.KK P, hp, fun y => Iff.rfl, fun g => ⟨fun h y hy => hy g h, AppendixB.mem_of_vanish hp⟩, ?_, fun y hy a => hP.smul_mem hy a, fun T hT => hP.zero hT,
    fun y hy => by rw [vals_eq]; exact hP.dim hy, fun hg T hT y hy => ?_, fun B Υ hB hH hG hS => ⟨hP.functional Υ hB hH hS hG, fun y hy => by rw [vals_eq]; exact hP.dim_space Υ hH hG hy⟩⟩
  · obtain ⟨y, hy, -⟩ := hP.zero H.zero_mem
    have := hP.smul_mem hy 0
    rwa [zero_smul] at this
  · exact hP.gradient (Nat.succ_pos m) (fun T hT => by obtain ⟨p, h1, h2⟩ := hg T hT; exact ⟨p, h1, funext h2⟩) hT hy

end StrongParking.TextCone
