/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.ParkingSpace.RootSpeed
public import Library.Strong.HigherLevels

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
This file states Proposition 12.5 of "The Strong Parking Conjecture for reflection groups" for the map T exactly as printed there. The file HigherLevels has the map F = k s Theta'_(k-1) - m (k-1) Theta'_k, where s is the trace of the matrix U and Theta'_j is h times E times U to the power j applied to the last basis vector. The paper has sigma = - trace U and Theta_j = (-1)^j Theta'_j, so its map is T = (-1)^k F.

sum_roots. The multiset of roots of a point is the multiset of roots of the characteristic polynomial of - U. The sum of the roots of the characteristic polynomial of a matrix is its trace. So the sum of the roots is - trace U.

de_smul. Let g be homogeneous of degree N + 1. Each partial derivative of g is homogeneous of degree N, so its value at l x is l^N times its value at x. Summing over the partial derivatives with the weights v_i gives the claim: the derivative of g at l x in the direction v is l^N times the derivative at x.

printed_system. Put N = k h and T = (-1)^k F. First, the printed formula: by sum_roots and the identity trace(M1 M0) = trace(M0 M1) the sum of the roots is minus the trace of U, and Theta_j = (-1)^j Theta'_j; the signs combine to (-1)^k F. Next, T is a multiple of F by 1 or -1, so it is equivariant and homogeneous of degree N + 1, and its only zero is 0 because F has this property when k does not divide m. Finally, F has a fixed point x with a nonzero vector v that the differential of F at x leaves fixed. Take l with l^h = -1, so l^N = (-1)^k and l is not 0. Then T(l x) = (-1)^k l^(N+1) F(x) = l x, so l x is a fixed point of T. By de_smul the differential of T at l x applied to v is (-1)^k l^N v = v. So the fixed point is not simple and T is not reduced.

=== STATEMENTS
* sum_roots : For every point s, the sum of the roots of s (the multiset Rm of the two matrices M0 and M1 at s) is minus the trace of the matrix U made from M0 and M1 at s.
  Reader verdict: FAITHFUL
* de_smul : For a polynomial g in n variables that is homogeneous of degree N + 1, a complex number l and vectors x and v, the derivative of g at l x in the direction v equals l^N times the derivative of g at x in the direction v.
  Reader verdict: FAITHFUL
* printed_system : Let the standing data of the paper be given (the group W, basic invariants f, basic fields theta, degrees d and ds, the last index, the number h) and let M0, M1 be the matrices of the pencil. Let k >= 2, 2 <= m <= n, and let k not divide m. Then there is a polynomial map T such that for every point x the value T(x) equals k times the sum of the roots of the basic invariants of x, times Theta_(k-1)(x), minus m (k-1) times Theta_k(x); T is a system of degree k h + 1; and T is not reduced.
  Reader verdict: FAITHFUL
-/

/-! # The printed formula of a system that is not reduced

`HigherLevels.lean` has the map `fuT D m k = k s Θ'_(k-1) - m (k-1) Θ'_k`, where `s` is the trace of `U` and `Θ'_j = h E U^j e_n`. The paper has
`σ = -tr U` and `Θ_j = (-1)^j h E U^j e_n`, so its map `T = k σ Θ_(k-1) - m (k-1) Θ_k` is `(-1)^k fuT D m k`. This file states and proves the proposition for `T` itself.

Hand proof. Let `N = k h`. `T` is a multiple of `fuT` by `1` or `-1`, so it is equivariant, homogeneous of degree `N + 1`, and has the only zero 0. Let `x_0` be a fixed point of
`fuT` and `v ≠ 0` with `d fuT(x_0) v = v`. Take `l` with `l^h = -1`, so `l^N = (-1)^k` and `l ≠ 0`. Then
`T(l x_0) = (-1)^k l^(N+1) fuT(x_0) = l x_0`. The entries of `dT` are homogeneous of degree `N`, so `dT(l x_0) v = (-1)^k l^N v = v`. So `T` is not reduced.

Fidelity. `Setting` is the standing data of the paper: `W` with (D), basic invariants `f`, basic fields `θ`, the degrees in increasing order. `IsPencil` says that `M0`, `M1` are the matrices of
the pencil. `Rm` is the multiset of the roots of a point, so its sum is the printed `σ(x)`. `Theta .. j` is the printed `Θ_j` for each `j ≥ 0`. `IsSys` is "system", and `IsRed` is "reduced". -/

open MvPolynomial Matrix

namespace NONREAL

open ComplexParking ComplexParking.Printed

open NCL NCL.CRG

open NCL.Dat (hom_eval)

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ}
  {ds : Fin n → ℕ} {last : Fin n} {h : ℕ} {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}

/-- the sum of the roots of a point is `-tr U` -/
theorem sum_roots (s : Fin n → ℂ) : (Rm last M0 M1 s).sum = -(Um last M0 M1 s).trace := by
  rw [Rm, rm_char, ← Matrix.trace_eq_sum_roots_charpoly, Matrix.trace_neg]

/-- the derivative of a homogeneous polynomial at a multiple of a point -/
theorem de_smul {g : MvPolynomial (Fin n) ℂ} {N : ℕ} (hg : g.IsHomogeneous (N + 1)) (l : ℂ) (x v : Fin n → ℂ) : de (l • x) v g = l ^ N * de x v g := by
  rw [de, de, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hom_eval (hg.pderiv (i := i)) l x, Nat.add_sub_cancel, mul_assoc]

/-- **The printed system.** For `k ≥ 2`, `2 ≤ m ≤ n` and `k` not a divisor of `m`, the map `T = k σ Θ_(k-1) - m (k-1) Θ_k` is a system of degree `k h + 1`, and it is not reduced. -/
theorem printed_system (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) (hmn : m ≤ n) (hkm : ¬ k ∣ m) :
    ∃ T : Fin n → MvPolynomial (Fin n) ℂ,
      (∀ x, (fun s => eval x (T s)) = ((k : ℂ) * (Rm last M0 M1 (Pm f x)).sum) • Theta f θ last h M0 M1 (k - 1) x
        - ((m : ℂ) * ((k : ℂ) - 1)) • Theta f θ last h M0 M1 k x) ∧
      IsSys W (k * h + 1) T ∧ ¬ IsRed T := by
  have := S.fin.finite
  have := Fintype.ofFinite W
  obtain ⟨D, μ, hμ, rfl, rfl, rfl, rfl, hR, h6, h7, h8⟩ := S.dat
  have hact : ∀ w x, D.act w x = mat w *ᵥ x := fun w x => by rw [Rp.act_apply, hR]
  have hs0 : ((-1 : ℂ) ^ k) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hss : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hTe : ∀ x s, eval x (C ((-1 : ℂ) ^ k) * fuT D m k s) = (-1 : ℂ) ^ k * eval x (fuT D m k s) := fun x s => by rw [map_mul, eval_C]
  refine ⟨fun s => C ((-1 : ℂ) ^ k) * fuT D m k s, fun x => ?_, ⟨fun w x => ?_, fun s => ?_, fun x hx => ?_⟩, fun hred => ?_⟩
  · have htr : (Um D.last M0 M1 (Pm D.p x)).trace = (D.U (D.P x)).trace := by
      rw [show Pm D.p x = D.P x from rfl, Um_eq hμ h6 h7 hM, Matrix.trace_mul_comm]; rfl
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [sum_roots, htr, Theta_eq hμ h6 h7 hM, Theta_eq hμ h6 h7 hM]
    funext s
    simp only [fuT, map_sub, map_mul, eval_C, Sp_eval, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.add_sub_cancel, CDat.Th]
    push_cast; ring
  · have h1 := fuT_act D m k w x
    rw [hact, hact] at h1
    funext s
    simp only [hTe]
    rw [congrFun h1 s]
    simp only [mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · have h1 := (isHomogeneous_C (Fin n) ((-1 : ℂ) ^ k)).mul (fuT_hom D (by omega : 1 ≤ k) m s)
    rwa [zero_add] at h1
  · refine fuT_zero D hk hkm x (funext fun s => ?_)
    have h1 := hx s
    rw [hTe] at h1
    exact (mul_eq_zero.mp h1).resolve_left hs0
  · obtain ⟨x, hx, v, hv, hdv⟩ := fuT_mult D hk hm (by rwa [Fintype.card_fin])
    obtain ⟨l, hl0, hl⟩ := exists_twist D.h_pos
    have hN : l ^ (k * D.h) = (-1) ^ k := by rw [mul_comm, pow_mul, hl]
    refine hv (hred (l • x) (funext fun s => ?_) v (funext fun s => ?_))
    · change eval (l • x) (C ((-1 : ℂ) ^ k) * fuT D m k s) = l * x s
      rw [hTe, hom_eval (fuT_hom D (by omega : 1 ≤ k) m s) l x, pow_succ, hN, congrFun hx s]
      linear_combination (l * x s) * hss
    · have h1 := de_smul (fuT_hom D (by omega : 1 ≤ k) m s) l x v
      rw [hN, hdv s] at h1
      have h2 : (dT (fun s => C ((-1 : ℂ) ^ k) * fuT D m k s) (l • x) *ᵥ v) s = (-1 : ℂ) ^ k * de (l • x) v (fuT D m k s) := by
        simp only [dT, mulVec, dotProduct, Matrix.of_apply, de, Finset.mul_sum, pderiv_C_mul, map_mul, eval_C, mul_assoc]
      rw [h2, h1, ← mul_assoc, hss, one_mul]

end NONREAL
