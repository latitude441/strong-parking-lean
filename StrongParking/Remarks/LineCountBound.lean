/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.MultiplicityBound

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/-!
# Hand proof and fidelity statement

Place: the paper "The Strong Parking Conjecture for reflection groups".

=== PLACE IN THE PAPER
Proposition B.3 (3), the bound with the number b of the lines:
Let y = sv (s not 0) be a fixed point of a system T with mu = lambda at v, and let b be the number of the lines C wv, w in W. The set {omega^j w y} has exactly b k h elements, each is a fixed point of T of multiplicity at least 2^{n-1}, b >= n, and |V^T| <= (kh+1)^n - (2^{n-1} - 1) b k h.

=== HAND PROOF
T(x) = l x and T has the only zero 0, so l is not 0. Take r with r^{kh} = 1/l. As T is homogeneous of degree kh + 1, T(r x) = r x, and dT(r x) = r^{kh} dT(x) is the identity on the vectors orthogonal to x. So the points omega^j w (r x) are fixed points of multiplicity at least 2^{n-1}, there are at least n k h of them, and the bound holds with their number N in the place of k h b (NewMultiplicity.line_points: the multiplicities add up to (kh+1)^n by the theorem of Bezout).
It remains to show N = k h b. Take one w_l with l = C w_l x for each line l of the orbit. The map (j, l) -> omega^j w_l (r x), j = 0, .., kh - 1, is injective: the line gives l, and the powers of omega are different. It is onto: let y = omega^j w (r x), and let l be its line. Then w (r x) = a w_l (r x) with a number a. Both points are fixed points and not 0, so a^{kh+1} = a and a^{kh} = 1. So a is a power of omega. Last, n k h <= N = k h b gives n <= b.

=== STATEMENTS
* line_bound : W is a finite irreducible real reflection group on R^n, c a Coxeter element, h its order, k = m + 1, T a system of (W, k) (homogeneous of degree kh + 1, only zero 0, equivariant), x in C^n not 0, T(x) = l x, and the derivative of T at x in the direction u is l u for each u with x_1 u_1 + ... + x_n u_n = 0. Let b be the number of the subspaces C w x, w in W, and omega a primitive root of unity of order kh. Then for some r not 0 the point r x is a fixed point of T, the set {omega^j w (r x)} has exactly kh b elements, each of them is a fixed point of T of multiplicity at least 2^(n-1); n <= b; and |V^T| + kh b (2^(n-1) - 1) <= (kh + 1)^n.
* orb_card : the count {omega^j w x} = q b for a homogeneous map of degree q + 1 that fixes the points w x.

Differences. x is any vector with the two properties, not only the vector of an end node; for the vector of an end node and a system in H_v the two properties are part of NewHyperplane.hyperplane. The condition n >= 3 is not needed; for n = 1 the bound says |V^T| <= kh + 1. The last bound is written without subtraction.

No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text above.
* line_bound : STRONGER than the text above, which is (3) of the proposition: b >= n, exactly b k h points, the multiplicities and the bound, for every x with the two properties, every n >= 1 and every primitive root of unity. (1), (2) and that v has the two properties are not in it; NewHyperplane.hyperplane (module EndNodeHyperplane) has them.
The sentences on Example 2.1 are not in it.
-/

set_option autoImplicit false

namespace StrongParking.LineBound

open MvPolynomial Module Matrix
open PARKDEGEN
open ComplexParking (VT)
open NewMultiplicity

variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}

/-- the lines `ℂ w x`, `w ∈ W`: the orbit of the line `ℂ x` -/
def lines (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (x : Fin n → ℂ) : Set (Submodule ℂ (Fin n → ℂ)) := {l | ∃ w : W, l = Submodule.span ℂ {C86.cM W w *ᵥ x}}

theorem cM_ne (w : W) {x : Fin n → ℂ} (hx : x ≠ 0) : C86.cM W w *ᵥ x ≠ 0 := fun h0 => hx (by
  have h1 : C86.cM W w⁻¹ * C86.cM W w = 1 := by
    rw [C86.cM_eq, C86.cM_eq, ← NCL.cmat_mul, inv_mul_cancel, ← C86.cM_eq]; exact cM_one
  rw [← one_mulVec x, ← h1, ← mulVec_mulVec, h0, mulVec_zero])

/-- each line of the orbit contains exactly `q = kh` of the points `ω^j w x`, if these are fixed points of a homogeneous map of degree `q + 1` -/
theorem orb_card {q : ℕ} (hq : 0 < q) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : ∀ i, (T i).IsHomogeneous (q + 1)) {x : Fin n → ℂ} (hx0 : x ≠ 0) (hx : ∀ w : W, C86.cM W w *ᵥ x ∈ VT T)
    {ω : ℂ} (hω : IsPrimitiveRoot ω q) : (orb W ω x).ncard = q * (lines W x).ncard := by
  have hω0 : ω ≠ 0 := hω.ne_zero hq.ne'
  choose w hw using fun l : lines W x => l.2
  let F : Fin q × lines W x → orb W ω x := fun a => ⟨ω ^ (a.1 : ℕ) • (C86.cM W (w a.2) *ᵥ x), a.1, w a.2, rfl⟩
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨i, l⟩ ⟨j, l'⟩ hab
      have h1 : ω ^ (i : ℕ) • (C86.cM W (w l) *ᵥ x) = ω ^ (j : ℕ) • (C86.cM W (w l') *ᵥ x) := congrArg Subtype.val hab
      have h2 : l = l' := Subtype.ext (by
        rw [hw l, hw l', ← Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (pow_ne_zero i hω0)), h1, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (pow_ne_zero j hω0))])
      subst h2
      have h3 := smul_left_injective ℂ (cM_ne (w l) hx0) h1
      rw [Fin.ext (hω.pow_inj i.2 j.2 h3)]
    · rintro ⟨_, j, w', rfl⟩
      let l : lines W x := ⟨_, w', rfl⟩
      have h1 : C86.cM W w' *ᵥ x ∈ Submodule.span ℂ {C86.cM W (w l) *ᵥ x} := by rw [← hw l]; exact Submodule.mem_span_singleton_self _
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp h1
      have h2 : r ^ q = 1 := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp (cM_ne w' hx0)
        have h3 := hx w' i
        have hi' : r * (C86.cM W (w l) *ᵥ x) i = (C86.cM W w' *ᵥ x) i := congrFun hr i
        rw [← hr, NCL.Dat.hom_eval (hT i), hx (w l) i, hr, pow_succ, mul_assoc, hi'] at h3
        exact mul_right_cancel₀ hi (h3.trans (one_mul _).symm)
      have : NeZero q := ⟨hq.ne'⟩
      obtain ⟨i, -, hi⟩ := hω.eq_pow_of_pow_eq_one h2
      refine ⟨(⟨(j + i) % q, Nat.mod_lt _ hq⟩, l), Subtype.ext ?_⟩
      change ω ^ ((j + i) % q) • (C86.cM W (w l) *ᵥ x) = ω ^ j • (C86.cM W w' *ᵥ x)
      have h4 : ω ^ ((j + i) % q) = ω ^ (j + i) := by
        conv_rhs => rw [← Nat.div_add_mod (j + i) q, pow_add, pow_mul, hω.pow_eq_one, one_pow, one_mul]
      rw [← hr, ← hi, smul_smul, ← pow_add, h4]
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_coe_set_eq]

/-- **the bound with the number of the lines.** Let `T` be a system of `(W, k)`, `k = m + 1`, and `x ≠ 0` a vector with `T(x) = l x` such that `dT(x)` is the same scalar `l` on the vectors orthogonal to `x` (`μ = λ`). Let `b` be the number of the lines `ℂ w x`.
Then a multiple `y = r x`, `r ≠ 0`, is a fixed point of `T`; the set of the points `ω^j w y` has exactly `kh b` elements, and they are fixed points of multiplicity at least `2^(n-1)`; `b ≥ n`; and `T` has at most `(kh+1)^n - kh b (2^(n-1) - 1)` fixed points -/
theorem line_bound {m : ℕ} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : PARKSTRONG.Choice W c m T) {x : Fin n → ℂ} (hx0 : x ≠ 0)
    {l : ℂ} (h1 : ∀ i, eval x (T i) = l * x i) (h2 : ∀ u, x ⬝ᵥ u = 0 → ∀ i, NCL.de x u (T i) = l * u i) {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * orderOf c)) :
    (∃ r : ℂ, r ≠ 0 ∧ r • x ∈ VT T ∧ (orb W ω (r • x)).ncard = (m + 1) * orderOf c * (lines W x).ncard ∧ ∀ y ∈ orb W ω (r • x), y ∈ VT T ∧ 2 ^ (n - 1) ≤ mult T y) ∧
    n ≤ (lines W x).ncard ∧ (VT T).ncard + (m + 1) * orderOf c * (lines W x).ncard * (2 ^ (n - 1) - 1) ≤ ((m + 1) * orderOf c + 1) ^ n := by
  have hh0 : 0 < orderOf c := HXP6R95Aux.order_pos hW c
  set q := (m + 1) * orderOf c with hq
  have hq0 : 0 < q := Nat.mul_pos (Nat.succ_pos m) hh0
  have hb0 : l ≠ 0 := fun h => hx0 (hT.zero x fun j => by rw [h1, h, zero_mul])
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq l⁻¹ hq0
  have hr0 : r ≠ 0 := fun h => by rw [h, zero_pow hq0.ne'] at hr; exact inv_ne_zero hb0 hr.symm
  have hr1 : r • x ∈ VT T := fun i => by
    rw [NCL.Dat.hom_eval (hT.hom i), h1, pow_succ, hr, Pi.smul_apply, smul_eq_mul]; field_simp
  have hr2 : ∀ v, (r • x) ⬝ᵥ v = 0 → ∀ i, NCL.de (r • x) v (T i) = v i := fun v hv i => by
    have hv' : x ⬝ᵥ (r⁻¹ • v) = 0 := by
      rw [smul_dotProduct, smul_eq_mul] at hv
      rw [dotProduct_smul, (mul_eq_zero.mp hv).resolve_left hr0, smul_zero]
    have h3 := de_map (M := r • 1) (M' := r ^ (q + 1) • 1) (T := T) (fun y i => by
      rw [smul_mulVec, one_mulVec, NCL.Dat.hom_eval (hT.hom i)]; simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]; rfl) x (r⁻¹ • v) i
    rw [smul_mulVec, smul_mulVec, one_mulVec, one_mulVec, smul_smul, mul_inv_cancel₀ hr0, one_smul] at h3
    rw [h3, Finset.sum_congr rfl fun j _ => by rw [h2 _ hv' j]]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Matrix.smul_apply, Ne.symm hj]) (fun hi => absurd (Finset.mem_univ i) hi)]
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Pi.smul_apply, pow_succ, hr]
    field_simp
  obtain ⟨e1, e2, e3⟩ := line_points hW hc hT (smul_ne_zero hr0 hx0) hr1 hr2 hω
  have hlines : lines W (r • x) = lines W x := by
    ext l'
    refine exists_congr fun w => ?_
    rw [mulVec_smul, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hr0)]
  have hcard := orb_card (W := W) hq0 hT.hom (smul_ne_zero hr0 hx0) (fun w => (e1 _ ⟨0, w, by rw [pow_zero, one_smul]⟩).1) hω
  rw [hlines] at hcard
  rw [hcard] at e2 e3
  refine ⟨⟨r, hr0, hr1, hcard, e1⟩, ?_, e3⟩
  rw [mul_comm n] at e2; exact Nat.le_of_mul_le_mul_left e2 hq0

end StrongParking.LineBound
