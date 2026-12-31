/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.ParkingSpace.Monodromy
public import Library.ParkingSpace.WeightedBezout

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Theorem 9.2 of "The Strong Parking Conjecture for reflection groups". The part (1) is theorem_orbit_one, the part (2) is theorem_orbit_two, and the part (3) is theorem_orbit_three.

Objects. Setting: W is an irreducible complex reflection group on V = C^n, f_1, ..., f_n are basic invariants with the degrees d_1 <= ... <= d_n = h, theta_1, ..., theta_n are basic equivariant fields, and the codegrees satisfy d_i + d*_i = h. pi(x) = (f_1(x), ..., f_n(x)). e_n is the last coordinate vector. J(x) is the Jacobian matrix of f, and F(x) is the matrix with the columns theta_1(x), ..., theta_n(x). IsPencil says: M_0 and M_1 are matrices of polynomials that do not contain the last variable, and J(x) F(x) = M_0(pi(x)) + f_n(x) M_1(pi(x)) for each x. Put U(s) = (M_0(s) + s_n M_1(s)) M_1(s)^(-1) and E(x) = F(x) M_1(pi(x))^(-1). The determinant of M_1 is a constant different from 0, so U and E are polynomial, and h E(x) e_n = x (lemma_linear). X_k is the space of the polynomial maps X from C^n to C^n whose coordinate j is 0 or weighted homogeneous of weight (k-1)h + d_j, where s_i has the weight d_i. For X in X_k put
T_X(x) = h E(x) X(pi(x)), G_X(s) = U(s) X(s) - U(s) e_n.

theorem_orbit_one. (a) T_X is polynomial, commutes with W, and by the weights of E and of X its coordinates are homogeneous of degree kh + 1 (TX_mem).
(b) T_X = 0 implies X = 0: E(x) v = 0 if and only if U(pi(x)) v = 0 (lemma_kernel). det U is a polynomial different from 0, so X(s) = 0 where det U(s) != 0, and X = 0 as a polynomial map.
(c) Each equivariant map T is a sum of a_j(pi(x)) theta_j(x) with polynomials a_j. For T homogeneous of degree kh + 1 the a_j can be taken weighted homogeneous. With X = h^(-1) M_1 a, where a is the vector of the a_j, one has T = T_X and X in X_k. So the map X -> T_X is a linear bijection.
(d) T_X(x) - x = h E(x) (X(pi(x)) - e_n). By lemma_kernel this is 0 if and only if U(pi(x)) (X(pi(x)) - e_n) = 0, that is, G_X(pi(x)) = 0.
(e) pi is onto C^n, and pi(x) = pi(x') if and only if x' = w x for some w in W. So pi maps V^(T_X) onto the zeros of G_X, and its fibres in V^(T_X) are the orbits.

theorem_orbit_three. Let X(s) = (-1)^k U(s)^k e_n. The scaling rule of U gives X in X_k. T_X is the system Theta_k by its definition. G_X(s) = (-1)^k U(s)^(k+1) e_n - U(s) e_n. This is the map A_psi(s) = -psi(-U(s)) e_n for psi(t) = t^(k+1) - t. The polynomials psi and psi' have no common zero, so psi has k + 1 different zeros: 0 and the k-th roots of unity. The theorem on the zeros of A_psi (proposition_zeros_one and proposition_zeros_two) says: G_X(s) = 0 if and only if each root t of s is a zero of psi; all zeros are simple; and their number is the product of the numbers (kh + d_i)/d_i.

theorem_orbit_two. (a) T_X(x) = 0 if and only if U(pi(x)) X(pi(x)) = 0, as in (d). pi is onto, and pi(x) = 0 if and only if x = 0. So T_X has only the zero 0 if and only if s -> U(s) X(s) has only the zero 0. The other conditions of a system hold by (a) of the first part; the value at 0 is 0, because the degree kh + 1 is positive.
(b) Let T_X be a system. The coordinate i of U(s) X(s) is weighted homogeneous of weight kh + d_i, and the coordinate i of U(s) e_n has the weight d_i, which is smaller. So the leading part of G_X is U X, and its only zero is 0. By the weighted theorem of Bezout (lemma_wbezout) G_X has finitely many zeros, and the sum of their multiplicities is the product of the numbers kh + d_i divided by the product of the d_i. Call it N_k.
(c) Reduced and the number of the zeros. For w in W the system T maps Fix(w) to itself and has at most (kh+1)^(dim Fix(w)) fixed points there (fix_le_sub). By the lemma of Burnside the number of the orbits on V^T times |W| is the sum over w of the number of the fixed points in Fix(w), so it is at most the sum of the (kh+1)^(dim Fix(w)). T is reduced if and only if equality holds (orbits_iff): if T is reduced, then each term is equal to its bound; if the sums are equal, then the terms for w = 1 are equal, so T has (kh+1)^n different fixed points, which are then simple (red_iff_count). Apply this to T_X and to the reduced system Theta_k. For both, the number of the orbits is the number of the zeros of G. For Theta_k this number is N_k by theorem_orbit_three. So the sum of the bounds is N_k |W|, and T_X is reduced if and only if G_X has N_k different zeros.
(d) Each zero has a multiplicity of at least 1, and the sum of the multiplicities is N_k. So there are N_k different zeros if and only if each multiplicity is 1 (all_one).

=== STATEMENTS
* theorem_orbit_one : Assume the Setting for W, f, theta, h (an irreducible complex reflection group with basic invariants, basic equivariant fields and the duality of degrees and codegrees), let M_0, M_1 be the pencil, and let k >= 1. There is a linear bijection Phi from X_k to the space of the W-equivariant polynomial maps whose coordinates are 0 or homogeneous of degree kh + 1, with Phi(X)(x) = h E(x) X(pi(x)) for all X and x. For each X in X_k: for each x, Phi(X)(x) = x if and only if G_X(pi(x)) = 0; the image under pi of the set of the fixed points of Phi(X) is the set of the zeros of G_X; and for two fixed points x, x' of Phi(X), pi(x) = pi(x') if and only if x' = w x for some w in W.
  Reader verdict: FAITHFUL
* theorem_orbit_three : Assume the Setting and the pencil, let k >= 1, let X be a family of polynomials with X(s) = (-1)^k U(s)^k e_n for all s, and let G be a family of polynomials with the values G_X(s) = U(s) X(s) - U(s) e_n. Then X is in X_k; T_X(x) = Theta_k(x) for all x; at each zero s of G the differential of G is invertible; G(s) = 0 if and only if each root t of s (that is, each t for which s + t e_n is in the discriminant) satisfies t = 0 or t^k = 1; the set of the zeros of G is finite; and its number of elements, as a rational number, is the product over i of (kh + d_i)/d_i.
  Reader verdict: FAITHFUL
* theorem_orbit_two : Assume the Setting and the pencil, let k >= 1, let X be in X_k, let T be a family of polynomials with the values T_X(x) = h E(x) X(pi(x)), and let G be a family of polynomials with the values G_X(s). Then T is a system of degree kh + 1 if and only if for each s: U(s) X(s) = 0 if and only if s = 0. If T is a system of degree kh + 1, then: the set of the zeros of G is finite; the sum of the multiplicities of the zeros of G, as a rational number, is N_k = the product over i of (kh + d_i)/d_i; T is reduced if and only if each zero of G has the multiplicity 1; and T is reduced if and only if the number of the zeros of G is N_k.
  Reader verdict: FAITHFUL
-/

/-! # The orbits of the zeros

-/

set_option linter.unusedSectionVars false

set_option linter.style.haveILetI false

set_option linter.deprecated false

open MvPolynomial Module Matrix

open scoped ComplexOrder

namespace ComplexParking

namespace Printed

open NCL NCL.CRG NCL.CRG.Rp ComplexParking.WellGen

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}

variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}

/-! ## The number of fixed points in a stable subspace -/
/-- a system maps a stable subspace of the dimension `r` to itself, and it has at most `D^r` fixed points there -/
theorem fix_le_sub (T : Fin n → MvPolynomial (Fin n) ℂ) (D : ℕ) (hD : 2 ≤ D) (hT : ∀ t, (T t).IsHomogeneous D) (h0 : ∀ x : Fin n → ℂ, (∀ t, eval x (T t) = 0) → x = 0)
    (E : Submodule ℂ (Fin n → ℂ)) (hE : ∀ x ∈ E, (fun t => eval x (T t)) ∈ E) : Set.ncard {x : Fin n → ℂ | x ∈ E ∧ ∀ t, eval x (T t) = x t} ≤ D ^ finrank ℂ E := by
  classical
  let b := Module.finBasis ℂ E
  obtain ⟨π, hπ⟩ := E.subtype.exists_leftInverse_of_injective (by simp)
  have hπ' : ∀ x : E, π x.1 = x := fun x => LinearMap.congr_fun hπ x
  let ι : (Fin (finrank ℂ E) → ℂ) →ₗ[ℂ] (Fin n → ℂ) := E.subtype.comp b.equivFun.symm.toLinearMap
  let l : (Fin n → ℂ) →ₗ[ℂ] (Fin (finrank ℂ E) → ℂ) := b.equivFun.toLinearMap.comp π
  have hl : ∀ y, l (ι y) = y := fun y => by
    change b.equivFun (π (b.equivFun.symm y).1) = y
    rw [hπ', LinearEquiv.apply_symm_apply]
  have hιE : ∀ y, ι y ∈ E := fun y => (b.equivFun.symm y).2
  have hl' : ∀ x ∈ E, ι (l x) = x := fun x hx => by
    have := hπ' ⟨x, hx⟩
    simp only [l, ι, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact congrArg Subtype.val this
  let P : Fin n → MvPolynomial (Fin (finrank ℂ E)) ℂ := fun s => ∑ i, C (ι (Pi.single i 1) s) * X i
  have hP : ∀ y s, eval y (P s) = ι y s := by
    intro y s
    rw [NCBez.lin_sum ι y]
    simp only [P, map_sum, map_mul, eval_C, eval_X, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hPh : ∀ s, (P s).IsHomogeneous 1 := fun s => IsHomogeneous.sum _ _ _ fun i _ => by
    simpa using (isHomogeneous_C _ _).mul (isHomogeneous_X ℂ i)
  let TE : Fin (finrank ℂ E) → MvPolynomial (Fin (finrank ℂ E)) ℂ := fun j => ∑ s, C (l (Pi.single s 1) j) * aeval P (T s)
  have hlsum : ∀ (x : Fin n → ℂ) j, ∑ s, l (Pi.single s 1) j * x s = l x j := by
    intro x j
    rw [NCBez.lin_sum l x]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hev : ∀ y (q : MvPolynomial (Fin n) ℂ), eval y (aeval P q) = eval (ι y) q := by
    intro y q
    have : (eval y).comp (aeval P : MvPolynomial (Fin n) ℂ →ₐ[ℂ] _).toRingHom = eval (ι y) := by
      ext s
      · simp
      · simp [hP]
    exact congrArg (fun φ : MvPolynomial (Fin n) ℂ →+* ℂ => φ q) this
  have hTE : ∀ y j, eval y (TE j) = l (fun t => eval (ι y) (T t)) j := by
    intro y j
    rw [← hlsum]; simp only [TE, map_sum, map_mul, eval_C, hev]
  have hTι : ∀ y, ι (fun j => eval y (TE j)) = fun t => eval (ι y) (T t) := by
    intro y; simp only [hTE]; exact hl' _ (hE _ (hιE y))
  have a1 : ∀ j, (TE j).IsHomogeneous D := fun j => IsHomogeneous.sum _ _ _ fun s _ => by
    simpa using (isHomogeneous_C _ _).mul ((hT s).aeval P hPh)
  have a2 : ∀ y : Fin (finrank ℂ E) → ℂ, (∀ j, eval y (TE j) = 0) → y = 0 := fun y hy => by
    have h1 := hTι y
    rw [show (fun j => eval y (TE j)) = 0 from funext hy, map_zero] at h1
    have := h0 (ι y) fun t => (congrFun h1 t).symm
    rw [← hl y, this, map_zero]
  have hfin := PARKDEGEN.VT_finite hD a1 a2
  haveI := (PARKDEGEN.quot_finrank hD a1 a2).1
  have h3 : (VT TE).ncard ≤ D ^ finrank ℂ E := by
    rw [← PARKDEGEN.sum_mult hD a1 a2, Set.ncard_eq_toFinset_card _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun v hv => PARKDEGEN.mult_pos (hfin.mem_toFinset.mp hv)
  refine le_trans ?_ h3
  refine Set.ncard_le_ncard_of_injOn l ?_ ?_ hfin
  · rintro x ⟨hx, hx'⟩ j
    rw [hTE, hl' x hx, show (fun t => eval x (T t)) = x from funext hx']
  · rintro x ⟨hx, -⟩ y ⟨hy, -⟩ hxy
    rw [← hl' x hx, ← hl' y hy, hxy]

/-- numbers `m z ≥ 1` on a finite set have the sum `|Z|` if and only if all of them are 1 -/
theorem all_one {α : Type} {Z : Set α} (hZ : Z.Finite) {m : α → ℕ} (h : ∀ z ∈ Z, 0 < m z) : Z.ncard = ∑ᶠ z ∈ Z, m z ↔ ∀ z ∈ Z, m z = 1 := by
  rw [Set.ncard_eq_toFinset_card _ hZ, finsum_mem_eq_finite_toFinset_sum _ hZ, Finset.card_eq_sum_ones, Finset.sum_eq_sum_iff_of_le fun z hz => h z (hZ.mem_toFinset.mp hz)]
  exact ⟨fun h1 z hz => (h1 z (hZ.mem_toFinset.mpr hz)).symm, fun h1 z hz => (h1 z (hZ.mem_toFinset.mp hz)).symm⟩

/-- the lemma of Burnside for the orbits of `W` in a finite stable set; `π` separates the orbits -/
theorem burnside [Fintype W] (hf : BasicInv W f d) {Y : Set (Fin n → ℂ)} (hY : Y.Finite) (hs : ∀ (w : W), ∀ x ∈ Y, mat w *ᵥ x ∈ Y) :
    (Pm f '' Y).ncard * Fintype.card W = ∑ w : W, {x | x ∈ Y ∧ mat w *ᵥ x = x}.ncard := by
  classical
  letI act : MulAction W Y := { smul := fun w x => ⟨mat w *ᵥ x.1, hs w x.1 x.2⟩, one_smul := fun x => Subtype.ext (by change mat 1 *ᵥ x.1 = x.1; rw [mat_one, one_mulVec]),
                                mul_smul := fun v w x => Subtype.ext (by change mat (v * w) *ᵥ x.1 = mat v *ᵥ (mat w *ᵥ x.1); rw [mat_mulVec]) }
  have hsm : ∀ (w : W) (x : Y), (w • x).1 = mat w *ᵥ x.1 := fun _ _ => rfl
  haveI : Finite Y := hY
  haveI : Fintype Y := Fintype.ofFinite Y
  haveI : Fintype (Quotient (MulAction.orbitRel W Y)) := Fintype.ofFinite _
  have h1 := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group W Y
  have h2 : (Pm f '' Y).ncard = Fintype.card (Quotient (MulAction.orbitRel W Y)) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
    symm
    refine Nat.card_congr (Equiv.ofBijective (Quotient.lift (fun x : Y => (⟨Pm f x.1, x.1, x.2, rfl⟩ : (Pm f '' Y : Set _))) ?_) ⟨?_, ?_⟩)
    · rintro a b hab
      obtain ⟨w, hw⟩ := MulAction.orbitRel_apply.mp hab
      refine Subtype.ext (funext fun i => ?_)
      change eval a.1 (f i) = eval b.1 (f i)
      rw [← hw]; exact hf.inv i w b.1
    · intro a b
      induction a using Quotient.inductionOn
      induction b using Quotient.inductionOn
      rename_i a b
      intro hab
      obtain ⟨w, hw⟩ := orbit_inv (inferInstance : Finite W) hf fun i => (congrFun (congrArg Subtype.val hab) i).symm
      exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨w, Subtype.ext hw⟩)
    · rintro ⟨_, x, hx, rfl⟩
      exact ⟨Quotient.mk _ ⟨x, hx⟩, rfl⟩
  rw [h2, ← h1]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  refine Nat.card_congr ⟨fun x => ⟨x.1.1, x.1.2, congrArg Subtype.val x.2⟩, fun x => ⟨⟨x.1, x.2.1⟩, Subtype.ext x.2.2⟩, fun x => rfl, fun x => rfl⟩

/-- a system is reduced if and only if it has `N^n` different fixed points -/
theorem red_iff_count {N : ℕ} (hN : 2 ≤ N) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : IsSys W N T) : (FixT T).Finite ∧ (IsRed T ↔ (FixT T).ncard = N ^ n) := by
  have e : FixT T = VT T := Set.ext fun x => _root_.funext_iff
  have hfin := PARKDEGEN.VT_finite hN hT.2.1 hT.2.2
  haveI := (PARKDEGEN.quot_finrank hN hT.2.1 hT.2.2).1
  rw [e]
  refine ⟨hfin, ?_⟩
  rw [← PARKDEGEN.sum_mult hN hT.2.1 hT.2.2, all_one hfin fun v hv => PARKDEGEN.mult_pos hv, IsRed, e]
  exact forall₂_congr fun v hv => (PARKDEGEN.mult_eq_one_iff hv).symm

/-- the space of the vectors that `w` fixes -/
noncomputable def FixW (w : W) : Submodule ℂ (Fin n → ℂ) := LinearMap.ker ((mat w).mulVecLin - LinearMap.id)

theorem mem_FixW {w : W} {x : Fin n → ℂ} : x ∈ FixW w ↔ mat w *ᵥ x = x := by
  rw [FixW, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; rfl

/-- the orbits of the fixed points: at most the mean of the numbers `N^(dim Fix(w))`, with equality if and only if the system is reduced -/
theorem orbits_iff [Fintype W] (hf : BasicInv W f d) {N : ℕ} (hN : 2 ≤ N) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : IsSys W N T) :
    IsRed T ↔ (Pm f '' FixT T).ncard * Fintype.card W = ∑ w : W, N ^ finrank ℂ (FixW w) := by
  classical
  obtain ⟨hfin, h1⟩ := red_iff_count hN hT
  have hs : ∀ (w : W), ∀ x ∈ FixT T, mat w *ᵥ x ∈ FixT T := fun w x hx => by
    change (fun s => eval (mat w *ᵥ x) (T s)) = _
    rw [hT.1 w x, show (fun s => eval x (T s)) = x from hx]
  have hE : ∀ (w : W), ∀ x ∈ FixW w, (fun t => eval x (T t)) ∈ FixW w := fun w x hx => by
    rw [mem_FixW] at hx ⊢; rw [← hT.1 w x, hx]
  have hset : ∀ w : W, {x | x ∈ FixT T ∧ mat w *ᵥ x = x} = {x | x ∈ FixW w ∧ ∀ t, eval x (T t) = x t} := fun w => Set.ext fun x => by
    simp only [Set.mem_setOf_eq, mem_FixW]
    exact ⟨fun h => ⟨h.2, congrFun h.1⟩, fun h => ⟨funext h.2, h.1⟩⟩
  rw [burnside hf hfin hs]
  simp only [hset]
  constructor
  · intro hr
    exact Finset.sum_congr rfl fun w _ => NCBez.bez_sub T N hN hT.2.1 hT.2.2 (fun x hx x' hx' => hr x (funext hx) x' (funext hx')) (FixW w) (hE w)
  · intro h2
    have h3 := (Finset.sum_eq_sum_iff_of_le fun w _ => fix_le_sub T N hN hT.2.1 hT.2.2 (FixW w) (hE w)).mp h2 1 (Finset.mem_univ _)
    rw [h1, show N ^ n = N ^ finrank ℂ (FixW (1 : W)) by
      have : FixW (1 : W) = ⊤ := by rw [eq_top_iff]; intro x _; rw [mem_FixW, mat_one, one_mulVec]
      rw [this, finrank_top, finrank_fintype_fun_eq_card, Fintype.card_fin], ← h3]
    congr 1; ext x
    exact ⟨fun h => ⟨by rw [mem_FixW, mat_one, one_mulVec], congrFun h⟩, fun h => funext h.2⟩

/-! ## Theorem 9.2 -/
/-- the space `𝒳_k` of the polynomial maps `X` such that `X_j` is 0 or weighted homogeneous of the weight `(k-1)h + d_j` -/
noncomputable def XX (d : Fin n → ℕ) (h k : ℕ) : Submodule ℂ (Fin n → MvPolynomial (Fin n) ℂ) where
  carrier := {X | ∀ j, (X j).IsWeightedHomogeneous d ((k - 1) * h + d j)}
  add_mem' := fun ha hb j => (weightedHomogeneousSubmodule ℂ d _).add_mem (ha j) (hb j)
  zero_mem' := fun _ => (weightedHomogeneousSubmodule ℂ d _).zero_mem
  smul_mem' := fun c x hx j => (weightedHomogeneousSubmodule ℂ d _).smul_mem c (hx j)

/-- the space of the `W`-equivariant maps `V → V` whose coordinates are 0 or homogeneous polynomials of the degree `N` -/
noncomputable def EqS (W : Subgroup (GL (Fin n) ℂ)) (N : ℕ) : Submodule ℂ (Fin n → MvPolynomial (Fin n) ℂ) where
  carrier := {T | (∀ (w : W) x, Pm T (mat w *ᵥ x) = mat w *ᵥ Pm T x) ∧ ∀ s, (T s).IsHomogeneous N}
  add_mem' := fun {a b} ha hb => ⟨fun w x => by
    have h : ∀ y, Pm (a + b) y = Pm a y + Pm b y := fun y => funext fun i => map_add _ _ _
    rw [h, h, ha.1, hb.1, mulVec_add], fun s => (ha.2 s).add (hb.2 s)⟩
  zero_mem' := ⟨fun w _ => by
    have h : ∀ y, Pm (0 : Fin n → MvPolynomial (Fin n) ℂ) y = 0 := fun y => funext fun i => map_zero _
    rw [h, h, mulVec_zero], fun s => isHomogeneous_zero _ _ _⟩
  smul_mem' := fun c a ha => ⟨fun w x => by
    have h : ∀ y, Pm (c • a) y = c • Pm a y := fun y => funext fun i => smul_eval _ _ _
    rw [h, h, ha.1, mulVec_smul], fun s => (homogeneousSubmodule (Fin n) ℂ N).smul_mem c (ha.2 s)⟩

/-- `T_X(x) = h E(x) X(π(x))` -/
noncomputable def TX (f : Fin n → MvPolynomial (Fin n) ℂ) (θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ) (h : ℕ) (M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) (X : Fin n → MvPolynomial (Fin n) ℂ)
    (x : Fin n → ℂ) : Fin n → ℂ := (h : ℂ) • (Em f θ M1 x *ᵥ Pm X (Pm f x))

/-- `G_X(s) = U(s) X(s) - U(s) e_n` -/
noncomputable def GX (last : Fin n) (M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) (X : Fin n → MvPolynomial (Fin n) ℂ) (s : Fin n → ℂ) : Fin n → ℂ :=
  Um last M0 M1 s *ᵥ Pm X s - Um last M0 M1 s *ᵥ en last

theorem wh_eval {d : Fin n → ℕ} {N : ℕ} {p : MvPolynomial (Fin n) ℂ} (hp : p.IsWeightedHomogeneous d N) (l : ℂ) (s : Fin n → ℂ) : eval (wsc d l s) p = l ^ N * eval s p := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h1 := hp (MvPolynomial.mem_support_iff.mp hm)
  have h2 : ∏ i, wsc d l s i ^ m i = l ^ N * ∏ i, s i ^ m i := by
    rw [← h1, WBez.wt_eq, WBez.wt, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [wsc, mul_pow, ← pow_mul]
  rw [h2]; ring

section lem

variable (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1)

include S

theorem Pm_smul (l : ℂ) (x : Fin n → ℂ) : Pm f (l • x) = wsc d l (Pm f x) := funext fun i => NCL.Dat.hom_eval (S.inv.hom i) l x

theorem Pm_act (w : W) (x : Fin n → ℂ) : Pm f (mat w *ᵥ x) = Pm f x := funext fun i => S.inv.inv i w x

theorem Pm_zero_iff (x : Fin n → ℂ) : Pm f x = 0 ↔ x = 0 := by
  obtain ⟨-, -, h0, -⟩ := inv_facts S
  constructor
  · intro h1
    obtain ⟨w, hw⟩ := orbit_inv S.fin.finite S.inv (x := 0) (x' := x) fun i => by have := congrFun (h0.trans h1.symm) i; exact this
    rw [← hw, mulVec_zero]
  · rintro rfl; exact h0

include hM

/-- a polynomial map `V` with `E(x) V(π(x)) = 0` for all `x` is 0 -/
theorem E_inj {V : Fin n → MvPolynomial (Fin n) ℂ} (hV : ∀ x, Em f θ M1 x *ᵥ Pm V (Pm f x) = 0) : V = 0 := by
  obtain ⟨Up, hUp⟩ := (lemma_linear S hM).2.2.1
  have h1 : ∀ s, Um last M0 M1 s *ᵥ Pm V s = 0 := by
    intro s
    obtain ⟨x, rfl⟩ := (inv_facts S).2.1 s
    have := (lemma_kernel S hM x).le (LinearMap.mem_ker.mpr (hV x)); exact this
  have h2 : ∀ s i, (Um last M0 M1 s).det * Pm V s i = 0 := by
    intro s i
    have h3 := congrArg (fun v => ((Um last M0 M1 s).adjugate *ᵥ v) i) (h1 s)
    simpa [mulVec_mulVec, adjugate_mul, smul_mulVec] using h3
  have h3 : ∀ s, eval s Up.det = (Um last M0 M1 s).det := fun s => by rw [hUp, RingHom.map_det]; rfl
  have h4 : Up.det ≠ 0 := by
    intro h5
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (Rm last M0 M1 0).toFinset
    apply ht
    rw [Multiset.mem_toFinset, ← isRt_iff_mem S hM, IsRt, ← (lemma_linear S hM).2.2.2.2.2.2.2.2.2.2, ← h3, h5, map_zero]
  funext i
  have h5 : Up.det * V i = 0 := pext fun s => by rw [map_mul, h3, map_zero]; exact h2 s i
  exact (mul_eq_zero.mp h5).resolve_left h4

/-- the scaling of `X ∈ 𝒳_k` -/
theorem XX_scale {k : ℕ} {X : Fin n → MvPolynomial (Fin n) ℂ} (hX : X ∈ XX d h k) (l : ℂ) (s : Fin n → ℂ) : Pm X (wsc d l s) = l ^ ((k - 1) * h) • (Sl d l *ᵥ Pm X s) := by
  funext j
  have h1 := wh_eval (hX j) l s
  change eval (wsc d l s) (X j) = _
  rw [Pi.smul_apply, Sl, mulVec_diagonal, smul_eq_mul, ← mul_assoc, ← pow_add]; exact h1

theorem XX_of_scale {k : ℕ} {X : Fin n → MvPolynomial (Fin n) ℂ} (hX : ∀ l : ℂ, l ≠ 0 → ∀ s, Pm X (wsc d l s) = l ^ ((k - 1) * h) • (Sl d l *ᵥ Pm X s)) : X ∈ XX d h k := by
  intro j
  refine wh_of_scale fun l hl s => ?_
  have := congrFun (hX l hl s) j
  rw [Pi.smul_apply, Sl, mulVec_diagonal, smul_eq_mul, ← mul_assoc, ← pow_add] at this; exact this

theorem Sl_det {l : ℂ} (hl : l ≠ 0) : IsUnit (Sl d l).det := by
  rw [Sl, det_diagonal]; exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ hl)

/-- the linear map `X ↦ T_X` -/
theorem TX_poly : ∃ Φ : (Fin n → MvPolynomial (Fin n) ℂ) →ₗ[ℂ] (Fin n → MvPolynomial (Fin n) ℂ), ∀ X x, Pm (Φ X) x = TX f θ h M1 X x := by
  obtain ⟨Ep, hEp⟩ := (lemma_linear S hM).2.1
  refine ⟨{ toFun := fun X i => (h : ℂ) • ∑ j, Ep i j * aeval f (X j), map_add' := fun X Y => funext fun i => ?_, map_smul' := fun c X => funext fun i => ?_ }, fun X x => funext fun i => ?_⟩
  · simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib, smul_add]
  · simp only [Pi.smul_apply, map_smul, RingHom.id_apply, mul_smul_comm, ← Finset.smul_sum]; rw [smul_comm]
  · change eval x ((h : ℂ) • ∑ j, Ep i j * aeval f (X j)) = _
    rw [smul_eval, map_sum, TX, Pi.smul_apply, smul_eq_mul, hEp, mulVec, dotProduct]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, NCL.eval_aeval]; rfl

theorem h_ne : (h : ℂ) ≠ 0 := by exact_mod_cast S.h_pos.ne'

theorem TX_scale {X : Fin n → MvPolynomial (Fin n) ℂ} {l : ℂ} (hl : l ≠ 0) (x : Fin n → ℂ) :
    TX f θ h M1 X (l • x) = (h : ℂ) • l ^ (h + 1) • (Em f θ M1 x *ᵥ ((Sl d l)⁻¹ *ᵥ Pm X (wsc d l (Pm f x)))) := by
  rw [TX, (lemma_linear S hM).2.2.2.2.2.2.1 l hl, Pm_smul S, smul_mulVec, mulVec_mulVec]

theorem TX_mem {k : ℕ} (hk : 1 ≤ k) {X T : Fin n → MvPolynomial (Fin n) ℂ} (hT : ∀ x, Pm T x = TX f θ h M1 X x) : T ∈ EqS W (k * h + 1) ↔ X ∈ XX d h k := by
  have hdeg : ∀ l : ℂ, l ^ (k * h + 1) = l ^ (h + 1) * l ^ ((k - 1) * h) := fun l => by
    rw [← pow_add]; congr 1
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  constructor
  · intro H
    refine XX_of_scale S hM fun l hl s => ?_
    let V : Fin n → MvPolynomial (Fin n) ℂ := fun j => C ((l ^ d j)⁻¹) * aeval (fun i => C (l ^ d i) * MvPolynomial.X i) (X j) - C (l ^ ((k - 1) * h)) * X j
    have hV : ∀ s, Pm V s = (Sl d l)⁻¹ *ᵥ Pm X (wsc d l s) - l ^ ((k - 1) * h) • Pm X s := by
      intro s; funext j
      have hu : (Sl d l)⁻¹ = diagonal fun i => (l ^ d i)⁻¹ := by
        rw [Sl]; refine Matrix.inv_eq_left_inv ?_
        rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact inv_mul_cancel₀ (pow_ne_zero _ hl)
      change eval s (C ((l ^ d j)⁻¹) * aeval (fun i => C (l ^ d i) * MvPolynomial.X i) (X j) - C (l ^ ((k - 1) * h)) * X j) = _
      rw [map_sub, map_mul, map_mul, eval_C, eval_C, NCL.eval_aeval, hu, Pi.sub_apply, mulVec_diagonal]
      simp only [map_mul, eval_C, eval_X]; rfl
    have h1 : V = 0 := by
      refine E_inj S hM fun x => ?_
      have h2 : Pm T (l • x) = l ^ (k * h + 1) • Pm T x := funext fun i => NCL.Dat.hom_eval (H.2 i) l x
      rw [hT, hT, TX_scale S hM hl, TX, smul_comm (l ^ (k * h + 1)), hdeg, mul_smul] at h2
      have h3 := smul_right_injective _ (pow_ne_zero (h + 1) hl) (smul_right_injective _ (h_ne S hM) h2)
      rw [hV, mulVec_sub, mulVec_smul, h3, sub_self]
    have h2 := hV s
    rw [h1, show Pm (0 : Fin n → MvPolynomial (Fin n) ℂ) s = 0 from funext fun i => map_zero _, eq_comm, sub_eq_zero] at h2
    have h3 := congrArg (fun v => Sl d l *ᵥ v) h2
    simp only [mulVec_mulVec, Matrix.mul_nonsing_inv _ (Sl_det S hM hl), one_mulVec, mulVec_smul] at h3
    exact h3
  · intro hX
    refine ⟨fun w x => ?_, fun i => ?_⟩
    · rw [hT, hT, TX, TX, (lemma_linear S hM).2.2.2.2.2.1, Pm_act S, ← mulVec_mulVec, mulVec_smul]
    · refine wh_of_scale (d := 1) fun l hl x => ?_
      have h2 : wsc (1 : Fin n → ℕ) l x = l • x := by funext i; simp [wsc]
      have h3 : Pm T (l • x) = l ^ (k * h + 1) • Pm T x := by
        rw [hT, hT, TX_scale S hM hl, XX_scale S hM hX, mulVec_smul, mulVec_mulVec, Matrix.nonsing_inv_mul _ (Sl_det S hM hl), one_mulVec, mulVec_smul, TX, hdeg,
          smul_comm (l ^ (h + 1) * _) (h : ℂ), mul_smul]
      rw [h2]; exact congrFun h3 i

theorem TX_sub (X : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) : TX f θ h M1 X x = x ↔ GX last M0 M1 X (Pm f x) = 0 := by
  have h1 := (lemma_linear S hM).2.2.2.2.2.2.2.2.1 x
  have h2 : TX f θ h M1 X x = x ↔ Em f θ M1 x *ᵥ (Pm X (Pm f x) - en last) = 0 := by
    rw [mulVec_sub, sub_eq_zero]
    constructor
    · intro h3; rw [TX] at h3; exact smul_right_injective _ (h_ne S hM) (h3.trans h1)
    · intro h3; rw [TX, h3]; exact h1.symm
  rw [h2, GX, ← mulVec_sub]
  exact SetLike.ext_iff.mp (lemma_kernel S hM x) _

theorem TX_zero (X : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) : TX f θ h M1 X x = 0 ↔ Um last M0 M1 (Pm f x) *ᵥ Pm X (Pm f x) = 0 := by
  rw [TX, smul_eq_zero, or_iff_right (h_ne S hM)]
  exact SetLike.ext_iff.mp (lemma_kernel S hM x) _

end lem

/-- **Theorem 9.2 (1).** `X ↦ T_X` is a linear bijection from `𝒳_k` onto the space of the equivariant maps of the degree `k h + 1`. `T_X(x) = x` if and only if `G_X(π(x)) = 0`, and `π` induces
a bijection from the set of the `W`-orbits in `V^(T_X)` onto the set of the zeros of `G_X`. -/
theorem theorem_orbit_one (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {k : ℕ} (hk : 1 ≤ k) :
    ∃ Φ : XX d h k →ₗ[ℂ] EqS W (k * h + 1), Function.Bijective Φ ∧ (∀ X x, Pm (Φ X).1 x = TX f θ h M1 X.1 x) ∧
      ∀ X : XX d h k, (∀ x, x ∈ FixT (Φ X).1 ↔ GX last M0 M1 X.1 (Pm f x) = 0) ∧ Set.SurjOn (Pm f) (FixT (Φ X).1) {s | GX last M0 M1 X.1 s = 0} ∧
        ∀ x ∈ FixT (Φ X).1, ∀ x' ∈ FixT (Φ X).1, Pm f x = Pm f x' ↔ ∃ w : W, mat w *ᵥ x = x' := by
  obtain ⟨Φ0, hΦ⟩ := TX_poly S hM
  have hmem : ∀ X ∈ XX d h k, Φ0 X ∈ EqS W (k * h + 1) := fun X hX => (TX_mem S hM hk (hΦ X)).mpr hX
  have hfix : ∀ X x, x ∈ FixT (Φ0 X) ↔ GX last M0 M1 X (Pm f x) = 0 := fun X x => by
    rw [← TX_sub S hM, ← hΦ]; rfl
  refine ⟨Φ0.restrict hmem, ⟨?_, ?_⟩, fun X x => hΦ X.1 x, fun X => ⟨hfix X.1, ?_, ?_⟩⟩
  · rw [injective_iff_map_eq_zero]
    rintro ⟨X, hX⟩ h0
    refine Subtype.ext (E_inj S hM fun x => ?_)
    have h1 : Φ0 X = 0 := congrArg Subtype.val h0
    have h2 := hΦ X x
    rw [h1, show Pm (0 : Fin n → MvPolynomial (Fin n) ℂ) x = 0 from funext fun i => map_zero _, TX, eq_comm, smul_eq_zero, or_iff_right (h_ne S hM)] at h2
    exact h2
  · rintro ⟨T, hT⟩
    obtain ⟨a, ha⟩ := S.fields.gen T fun w x => hT.1 w x
    obtain ⟨c, hc, hdet⟩ := (lemma_linear S hM).1
    let X : Fin n → MvPolynomial (Fin n) ℂ := fun i => (h : ℂ)⁻¹ • ∑ j, M1 i j * a j
    have hX : ∀ s, Pm X s = (h : ℂ)⁻¹ • (evm M1 s *ᵥ Pm a s) := fun s => funext fun i => by
      change eval s ((h : ℂ)⁻¹ • ∑ j, M1 i j * a j) = _
      rw [smul_eval, map_sum, Pi.smul_apply, smul_eq_mul]
      congr 1; exact Finset.sum_congr rfl fun j _ => map_mul _ _ _
    have hu : ∀ s, IsUnit (evm M1 s).det := fun s => by
      have : (evm M1 s).det = eval s M1.det := by rw [RingHom.map_det]; rfl
      rw [this, hdet, eval_C]; exact isUnit_iff_ne_zero.mpr hc
    have h1 : ∀ x, Pm T x = TX f θ h M1 X x := by
      intro x
      rw [TX, hX, mulVec_smul, smul_smul, mul_inv_cancel₀ (h_ne S hM), one_smul, Em, mulVec_mulVec, mul_assoc, Matrix.nonsing_inv_mul _ (hu _), mul_one]
      funext i
      change eval x (T i) = _
      rw [ha, map_sum, mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, NCL.eval_aeval, mul_comm]; rfl
    refine ⟨⟨X, (TX_mem S hM hk h1).mp hT⟩, Subtype.ext (funext fun i => pext fun x => ?_)⟩
    exact congrFun ((hΦ X x).trans (h1 x).symm) i
  · intro s hs
    obtain ⟨x, rfl⟩ := (inv_facts S).2.1 s
    exact ⟨x, (hfix X.1 x).mpr hs, rfl⟩
  · intro x _ x' _
    constructor
    · intro h1; exact orbit_inv S.fin.finite S.inv (congrFun h1)
    · rintro ⟨w, rfl⟩; exact (Pm_act S w x).symm

/-- the coordinates of `G_X` are polynomials -/
theorem GX_poly (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) (X : Fin n → MvPolynomial (Fin n) ℂ) : ∃! G, IsPoly G (GX last M0 M1 X) := by
  obtain ⟨Up, hUp⟩ := (lemma_linear S hM).2.2.1
  refine ⟨fun i => ∑ j, Up i j * X j - Up i last, fun s => funext fun i => ?_, fun P hP => funext fun i => pext fun s => ?_⟩
  · change eval s (∑ j, Up i j * X j - Up i last) = _
    rw [map_sub, map_sum, GX, Pi.sub_apply, hUp, en, mulVec_single_one]
    congr 1; exact Finset.sum_congr rfl fun j _ => map_mul _ _ _
  · have h1 := congrFun (hP s) i
    change eval s (P i) = _ at h1
    rw [h1, map_sub, map_sum, GX, Pi.sub_apply, hUp, en, mulVec_single_one]
    congr 1; rw [mulVec, dotProduct]; exact Finset.sum_congr rfl fun j _ => (map_mul (eval s) (Up i j) (X j)).symm

/-- the zeros of `G_X` are the images of the fixed points of `T_X` -/
theorem zeros_img (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {X T : Fin n → MvPolynomial (Fin n) ℂ} (hT : ∀ x, Pm T x = TX f θ h M1 X x) :
    Pm f '' FixT T = {s | GX last M0 M1 X s = 0} := by
  have hfix : ∀ x, x ∈ FixT T ↔ GX last M0 M1 X (Pm f x) = 0 := fun x => by rw [← TX_sub S hM, ← hT]; rfl
  ext s; constructor
  · rintro ⟨x, hx, rfl⟩; exact (hfix x).mp hx
  · intro hs
    obtain ⟨x, rfl⟩ := (inv_facts S).2.1 s
    exact ⟨x, (hfix x).mpr hs, rfl⟩

/-- the field `(-1)^k U(s)^k e_n` -/
theorem Xk_ex (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) (k : ℕ) : ∃! X : Fin n → MvPolynomial (Fin n) ℂ, ∀ s, Pm X s = (-1 : ℂ) ^ k • (Um last M0 M1 s ^ k *ᵥ en last) := by
  obtain ⟨P, hP, hu⟩ := apsi_ex S hM ((-1 : ℂ) • Polynomial.X ^ k)
  have h1 : ∀ s, Apsi last M0 M1 ((-1 : ℂ) • Polynomial.X ^ k) s = (-1 : ℂ) ^ k • (Um last M0 M1 s ^ k *ᵥ en last) := fun s => by
    rw [Apsi, map_smul, map_pow, Polynomial.aeval_X, neg_one_smul, neg_mulVec, neg_neg, neg_pow, ← smul_mulVec]
    congr 1
    rcases neg_one_pow_eq_or ℂ k with h | h <;> rcases neg_one_pow_eq_or (Matrix (Fin n) (Fin n) ℂ) k with h' | h' <;> rcases Nat.even_or_odd k with h'' | h'' <;>
      simp [h''.neg_one_pow]
  exact ⟨P, fun s => (hP s).trans (h1 s), fun Q hQ => hu Q fun s => (hQ s).trans (h1 s).symm⟩

/-- **Theorem 9.2 (3).** For `X(s) = (-1)^k U(s)^k e_n`, `X ∈ 𝒳_k`, `T_X` is the system `Θ`, and all zeros of `G_X` are simple. They are the `N_k` points with all roots in `Σ`. -/
theorem theorem_orbit_three (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {k : ℕ} (hk : 1 ≤ k) {X G : Fin n → MvPolynomial (Fin n) ℂ}
    (hX : ∀ s, Pm X s = (-1 : ℂ) ^ k • (Um last M0 M1 s ^ k *ᵥ en last)) (hG : IsPoly G (GX last M0 M1 X)) :
    X ∈ XX d h k ∧ (∀ x, TX f θ h M1 X x = Theta f θ last h M0 M1 k x) ∧ (∀ s, Pm G s = 0 → IsUnit (dT G s)) ∧
      (∀ s, Pm G s = 0 ↔ ∀ t, IsRt W f last s t → t = 0 ∨ t ^ k = 1) ∧ {s | Pm G s = 0}.Finite ∧ (Set.ncard {s | Pm G s = 0} : ℚ) = ∏ i, ((k * h + d i : ℚ) / d i) := by
  have h1 : ∀ x, TX f θ h M1 X x = Theta f θ last h M0 M1 k x := fun x => by
    rw [TX, hX, Theta, mulVec_smul, smul_smul, mul_comm, mulVec_mulVec]
  obtain ⟨T, hT, hs, -, -⟩ := proposition_map S hM hk
  have h2 : X ∈ XX d h k := (TX_mem S hM hk fun x => (hT x).trans (h1 x).symm).mp ⟨hs.1, hs.2.1⟩
  let ψ : Polynomial ℂ := Polynomial.X ^ (k + 1) - Polynomial.X
  have h3 : ∀ s, GX last M0 M1 X s = Apsi last M0 M1 ψ s := fun s => by
    have e1 : (-(Um last M0 M1 s)) ^ (k + 1) = (-1 : ℂ) ^ (k + 1) • Um last M0 M1 s ^ (k + 1) := by
      conv_lhs => rw [← neg_one_smul ℂ, smul_pow]
    rw [GX, hX, Apsi, map_sub, map_pow, Polynomial.aeval_X, e1, sub_mulVec, neg_mulVec, smul_mulVec, mulVec_smul, mulVec_mulVec, ← pow_succ', pow_succ (-1 : ℂ) k, mul_neg_one, neg_smul]
    abel
  have hP : IsPoly G (Apsi last M0 M1 ψ) := fun s => (hG s).trans (h3 s)
  have hψd : ψ.natDegree = k + 1 := by
    simp only [ψ]; rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]; omega), Polynomial.natDegree_X_pow]
  have hψe : ∀ t, ψ.eval t = 0 ↔ t = 0 ∨ t ^ k = 1 := fun t => by
    simp only [ψ, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    rw [show t ^ (k + 1) - t = t * (t ^ k - 1) by ring, mul_eq_zero, sub_eq_zero]
  have hψz : ψ.roots.toFinset.card = k + 1 := by
    have hsep : ψ.Separable := by
      have hk0 : ((k : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hc : (Polynomial.C ((k : ℂ)⁻¹) : Polynomial ℂ) * Polynomial.C (k : ℂ) = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hk0, Polynomial.C_1]
      have hder : Polynomial.derivative ψ = (Polynomial.C (k : ℂ) + 1) * Polynomial.X ^ k - 1 := by
        simp only [ψ, Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X, Nat.add_sub_cancel]
        push_cast; simp
      refine (Polynomial.separable_def' _).mpr ⟨-(Polynomial.C ((k : ℂ)⁻¹) * (Polynomial.C (k : ℂ) + 1) ^ 2 * Polynomial.X ^ j),
        Polynomial.C ((k : ℂ)⁻¹) * (Polynomial.C (k : ℂ) + 1) * Polynomial.X ^ k - 1, ?_⟩
      rw [hder]
      simp only [ψ]
      generalize (Polynomial.C ((k : ℂ)⁻¹) : Polynomial ℂ) = c at hc ⊢
      generalize (Polynomial.C (k : ℂ) : Polynomial ℂ) = K at hc ⊢
      rw [show (Polynomial.X : Polynomial ℂ) ^ (k + 1) = Polynomial.X ^ j * Polynomial.X * Polynomial.X by rw [hj]; ring, show (Polynomial.X : Polynomial ℂ) ^ k = Polynomial.X ^ j * Polynomial.X by rw [hj]; ring]
      linear_combination ((K + 1) * Polynomial.X ^ j * Polynomial.X) * hc
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep), ← hψd]
    exact (IsAlgClosed.splits ψ).natDegree_eq_card_roots.symm
  have h4 := proposition_zeros_two S hM hψd hψz hP
  have h5 : ∀ s, Pm G s = Apsi last M0 M1 ψ s := hP
  refine ⟨h2, h1, fun s hz => h4.2.2 s ((h5 s).symm.trans hz), fun s => ?_, ?_, ?_⟩
  · rw [h5, (proposition_zeros_one S hM).1]; exact forall₂_congr fun t _ => hψe t
  · simp only [h5]; exact h4.1
  · simp only [h5]; exact h4.2.1

/-- **Theorem 9.2 (2).** `T_X` is a system if and only if 0 is the only zero of `s ↦ U(s) X(s)`. If this holds, then `G_X` has `N_k` zeros, counted with multiplicity, and `T_X` is reduced if and only
if all zeros of `G_X` are simple, that is, if and only if `G_X` has `N_k` different zeros. -/
theorem theorem_orbit_two (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {k : ℕ} (hk : 1 ≤ k) {X T G : Fin n → MvPolynomial (Fin n) ℂ} (hX : X ∈ XX d h k)
    (hT : ∀ x, Pm T x = TX f θ h M1 X x) (hG : IsPoly G (GX last M0 M1 X)) :
    (IsSys W (k * h + 1) T ↔ ∀ s, Um last M0 M1 s *ᵥ Pm X s = 0 ↔ s = 0) ∧
    (IsSys W (k * h + 1) T → {s | Pm G s = 0}.Finite ∧ ((∑ᶠ s ∈ {s | Pm G s = 0}, mlt G s : ℕ) : ℚ) = ∏ i, ((k * h + d i : ℚ) / d i) ∧
      (IsRed T ↔ ∀ s, Pm G s = 0 → mlt G s = 1) ∧ (IsRed T ↔ (Set.ncard {s | Pm G s = 0} : ℚ) = ∏ i, ((k * h + d i : ℚ) / d i))) := by
  classical
  haveI := S.fin.finite
  haveI := Fintype.ofFinite W
  have hh := S.h_pos
  have hkh : 0 < k * h := Nat.mul_pos hk hh
  obtain ⟨-, hsurj, hf0, hdp⟩ := inv_facts S
  have hTm := (TX_mem S hM hk hT).mpr hX
  have hz : ∀ x, (∀ s, eval x (T s) = 0) ↔ Um last M0 M1 (Pm f x) *ᵥ Pm X (Pm f x) = 0 := fun x => by
    rw [← TX_zero S hM, ← hT]; exact ⟨fun h => funext h, fun h => congrFun h⟩
  have hsys : IsSys W (k * h + 1) T ↔ ∀ s, Um last M0 M1 s *ᵥ Pm X s = 0 ↔ s = 0 := by
    constructor
    · intro H s
      obtain ⟨x, rfl⟩ := hsurj s
      rw [← hz, Pm_zero_iff S]
      refine ⟨H.2.2 x, ?_⟩
      rintro rfl i
      have h2 := NCL.Dat.hom_eval (hTm.2 i) (0 : ℂ) 0
      rw [zero_smul, zero_pow (by omega), zero_mul] at h2; exact h2
    · intro H
      exact ⟨hTm.1, hTm.2, fun x hx => (Pm_zero_iff S x).mp ((H _).mp ((hz x).mp hx))⟩
  refine ⟨hsys, fun H => ?_⟩
  -- the leading part
  obtain ⟨Up, hUp⟩ := (lemma_linear S hM).2.2.1
  let A : Fin n → MvPolynomial (Fin n) ℂ := fun i => ∑ j, Up i j * X j
  let B : Fin n → MvPolynomial (Fin n) ℂ := fun i => Up i last
  have hA : ∀ s, Pm A s = Um last M0 M1 s *ᵥ Pm X s := fun s => funext fun i => by
    change eval s (∑ j, Up i j * X j) = _
    rw [map_sum, hUp]; exact Finset.sum_congr rfl fun j _ => map_mul _ _ _
  have hB : ∀ s, Pm B s = Am last M0 M1 1 s := fun s => funext fun i => by
    rw [Am, pow_one, hUp, en, mulVec_single_one]; simp; rfl
  have hGAB : ∀ i, G i = A i - B i := fun i => pext fun s => by
    have h1 := congrFun (hG s) i
    change eval s (G i) = _ at h1
    rw [h1, map_sub, GX, Pi.sub_apply, ← hA]
    congr 1
    have := congrFun (hB s) i
    rw [Am, pow_one] at this; change eval s (B i) = _ at this; simpa using this.symm
  have hAw : ∀ i, (A i).IsWeightedHomogeneous d (k * h + d i) := fun i => wh_of_scale fun l hl s => by
    change Pm A _ i = _ * Pm A s i
    rw [hA, hA, (lemma_linear S hM).2.2.2.2.2.2.2.1 l hl, XX_scale S hM hX, mulVec_smul, smul_mulVec, mulVec_mulVec, mul_assoc, Matrix.nonsing_inv_mul _ (Sl_det S hM hl), mul_one, ← mulVec_mulVec, smul_smul,
      Pi.smul_apply, Sl, mulVec_diagonal, smul_eq_mul, ← mul_assoc, ← pow_add, ← pow_add]
    congr 2
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  have hBw : ∀ i, (B i).IsWeightedHomogeneous d (d i) := fun i => wh_of_scale fun l hl s => by
    change Pm B _ i = _ * Pm B s i
    have h1 := Am_scale S hM 1 hl s i
    rw [hB, hB]
    refine mul_left_cancel₀ (pow_ne_zero h hl) (h1.trans ?_)
    rw [one_mul, pow_add, mul_assoc]
  have hGw : ∀ i, ∀ m ∈ (G i).support, Finsupp.weight d m ≤ k * h + d i := by
    intro i m hm
    rw [hGAB] at hm
    rcases Finset.mem_union.mp (support_sub _ _ _ hm) with h1 | h1
    · exact (hAw i (MvPolynomial.mem_support_iff.mp h1)).le
    · rw [hBw i (MvPolynomial.mem_support_iff.mp h1)]; omega
  have hGc : ∀ i, weightedHomogeneousComponent d (k * h + d i) (G i) = A i := by
    intro i
    rw [hGAB, map_sub, weightedHomogeneousComponent_of_mem (hAw i), weightedHomogeneousComponent_of_mem (hBw i), if_pos rfl, if_neg (by omega), sub_zero]
  have hG0 : ∀ z : Fin n → ℂ, (∀ i, eval z (weightedHomogeneousComponent d (k * h + d i) (G i)) = 0) → z = 0 := fun z hz' => by
    refine (hsys.mp H z).mp ?_
    rw [← hA]; funext i; have := hz' i; rw [hGc] at this; exact this
  have hset : {z : Fin n → ℂ | ∀ l, eval z (G l) = 0} = {s | Pm G s = 0} := Set.ext fun z => (_root_.funext_iff).symm
  obtain ⟨c1, c2⟩ := lemma_wbezout (D := fun i => k * h + d i) hdp (fun i => by omega) G hGw hG0
  rw [hset] at c1 c2
  have hN : ((∑ᶠ s ∈ {s | Pm G s = 0}, mlt G s : ℕ) : ℚ) = ∏ i, ((k * h + d i : ℚ) / d i) := by
    rw [c2, Finset.prod_div_distrib]; push_cast; rfl
  have hFd := (wbezout_dim (D := fun i => k * h + d i) hdp (fun i => by omega) G (fun i m hm => by rw [← WBez.wt_eq]; exact hGw i m hm) hG0).1
  haveI := fd_pideal hFd
  have hpos : ∀ z ∈ {s | Pm G s = 0}, 0 < mlt G z := fun z hz' => by
    rw [← mlt_eq]; exact PARKDEGEN.mult_pos ((mem_VT G z).mpr (congrFun hz'))
  have hcount : IsRed T ↔ (Set.ncard {s | Pm G s = 0} : ℚ) = ∏ i, ((k * h + d i : ℚ) / d i) := by
    obtain ⟨X', hX', -⟩ := Xk_ex S hM k
    obtain ⟨G', hG', -⟩ := GX_poly S hM X'
    obtain ⟨T', hT', hs', -, hr'⟩ := proposition_map S hM hk
    have t3 := theorem_orbit_three S hM hk hX' hG'
    have e1 := (orbits_iff S.inv (by omega) hs').mp hr'
    have e2 := orbits_iff S.inv (by omega) H
    have g1 : Pm f '' FixT T = {s | Pm G s = 0} := by rw [zeros_img S hM hT]; ext s; exact Eq.congr_left (hG s).symm
    have g2 : Pm f '' FixT T' = {s | Pm G' s = 0} := by rw [zeros_img S hM fun x => (hT' x).trans (t3.2.1 x).symm]; ext s; exact Eq.congr_left (hG' s).symm
    rw [g1] at e2; rw [g2] at e1
    rw [e2, ← e1, ← t3.2.2.2.2.2]
    have hc : 0 < Fintype.card W := Fintype.card_pos
    exact ⟨fun h => by exact_mod_cast Nat.eq_of_mul_eq_mul_right hc h, fun h => by rw [show Set.ncard {s | Pm G s = 0} = Set.ncard {s | Pm G' s = 0} by exact_mod_cast h]⟩
  refine ⟨c1, hN, ?_, hcount⟩
  rw [hcount, ← hN]
  have := all_one c1 hpos
  exact ⟨fun h => this.mp (by exact_mod_cast h), fun h => by exact_mod_cast this.mpr h⟩

end Printed

end ComplexParking
