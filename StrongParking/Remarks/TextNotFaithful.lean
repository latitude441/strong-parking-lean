/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.TextRotations
public import StrongParking.Remarks.TextDihedral

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Place: the paper "The Strong Parking Conjecture for reflection groups".

=== PRINTED TEXT (after Theorem 11.1)
"The generator of the group of order $kh$ acts as $g$, for $k \ge 1$, and the generator of the group of order $(k+1)h$ acts as $\hat g$. These actions need not be faithful."

=== HAND PROOF
central_power. By Section 11.1, g^k and ghat^(k+1) are the conjugation of all entries by c. So g^(kj) and ghat^((k+1)j) are the conjugation by c^j. If c^j is in the centre of W, this is the identity.
not_faithful. Let W = I_2(4), so h = 4, with c = diag(zeta^(-1), zeta) and zeta = i. Then c^2 = -1 is in the centre. So g^(2k) = 1 on NC^(k) for each k >= 1, but g is the action of a generator of a group of order 4k, and 0 < 2k < 4k. In the same way ghat^(2(k+1)) = 1 for each k >= 0, and 0 < 2(k+1) < 4(k+1). So neither action is faithful.

=== STATEMENTS
* central_power : W is a subgroup of GL_n(C), c in W, j a natural number such that c^j commutes with each element of W. Then g^(kj) fixes each element of NC^(k) for k = m + 1 >= 1, and ghat^((k+1)j) fixes each element of NC^(k) for k >= 0.
* not_faithful : Dih 4 is the group I_2(4) of Section 13.1. (1) It is a finite irreducible complex reflection group with (D) for h = 4; zeta^(-1) is a primitive 4th root of unity, and c = cD 4 is regular for it. (2) For each k = m + 1 >= 1: 0 < 2k < 4k = kh, NC^(k) is not empty, and g^(2k) is the identity on NC^(k). (3) For each k >= 0: 0 < 2(k+1) < 4(k+1) = (k+1)h, NC^(k) is not empty, and ghat^(2(k+1)) is the identity on NC^(k).

Differences. (1) The paper gives no example; the example is ours. (2) central_power gives the general reason. The paper does not state it.

No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the printed sentence.
* not_faithful : STRONGER: an example, W = I_2(4), with all hypotheses of Section 11, for every k; the paper says only "need not be faithful".
* central_power : DIFFERENT: the general reason. The paper does not print it, so CLAIMS.tsv does not list it.
-/

set_option autoImplicit false

namespace StrongParking.TextNotFaithful

open Module Matrix
open ComplexParking ComplexParking.WellGen ComplexParking.PLP8 NCL.CRG.Rp
open ComplexParking.Sieve (NC rotG rotH)
open ComplexParking.Printed hiding rotG

/-- A power of `c` in the centre of `W`: the actions of `g` and of `ĝ` have a smaller order. -/
theorem central_power {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {c : W} {j : ℕ} (hj : ∀ w : W, c ^ j * w = w * c ^ j) :
    (∀ m : ℕ, ∀ v ∈ NC c (m + 1), (rotG c ^ ((m + 1) * j)) v = v) ∧ ∀ k : ℕ, ∀ v ∈ NC c k, (rotH c ^ ((k + 1) * j)) v = v := by
  have hc : ∀ w : W, c ^ j * w * (c ^ j)⁻¹ = w := fun w => by rw [hj, mul_assoc, mul_inv_cancel, mul_one]
  refine ⟨fun m v hv => ?_, fun k v _ => ?_⟩
  · rw [pow_mul, StrongParking.TextClaims.conj_iter c (rotG c ^ (m + 1)) (fun v => (List.ofFn v).prod = c) (fun v hv => StrongParking.TextClaims.rotG_pow_conj hv) (fun v hv => ?_) hv.1 j]
    · exact funext fun i => hc _
    · rw [StrongParking.TextClaims.rotG_pow_conj hv]
      have h1 := map_list_prod (MulAut.conj c) (List.ofFn v)
      rw [hv, List.map_ofFn] at h1
      refine Eq.trans ?_ (h1.symm.trans (by simp))
      rfl
  · rw [pow_mul, StrongParking.TextClaims.conj_iter c (rotH c ^ (k + 1)) (fun _ => True) (fun v _ => StrongParking.TextClaims.rotH_pow_conj c v) (fun _ _ => trivial) trivial j]
    exact funext fun i => hc _

/-- **After Theorem 11.1**: the two cyclic actions need not be faithful. The example is `W = I_2(4)`, `h = 4`, for every `k`. -/
theorem not_faithful :
    IsCRG (Dih 4) ∧ IsDuality (Dih 4) 4 ∧ IsPrimitiveRoot (ze 4)⁻¹ 4 ∧ IsRegEl (cD 4) (ze 4)⁻¹ ∧
    (∀ m : ℕ, (0 < (m + 1) * 2 ∧ (m + 1) * 2 < (m + 1) * 4) ∧ (NC (cD 4) (m + 1)).Nonempty ∧ ∀ v ∈ NC (cD 4) (m + 1), (rotG (cD 4) ^ ((m + 1) * 2)) v = v) ∧
    ∀ k : ℕ, (0 < (k + 1) * 2 ∧ (k + 1) * 2 < (k + 1) * 4) ∧ (NC (cD 4) k).Nonempty ∧ ∀ v ∈ NC (cD 4) k, (rotH (cD 4) ^ ((k + 1) * 2)) v = v := by
  have hW := dih_crg (m := 4) (by norm_num)
  have hD := (dih_setting (m := 4) (by norm_num)).isDual
  have hz := zinv_prim (m := 4) (by norm_num)
  have hc := c_reg (m := 4) (by norm_num)
  have h1 : mat (cD 4 ^ 2) = -1 := by
    have h2 : (ze 4) ^ 2 = -1 := by
      have h3 := (Complex.isPrimitiveRoot_exp 4 (by norm_num)).pow_eq_one
      have h4 := (Complex.isPrimitiveRoot_exp 4 (by norm_num)).pow_ne_one_of_pos_of_lt (l := 2) (by norm_num) (by norm_num)
      change (Complex.exp (2 * Real.pi * Complex.I / (4 : ℕ))) ^ 2 = -1
      have h5 : (Complex.exp (2 * Real.pi * Complex.I / (4 : ℕ)) ^ 2 - 1) * (Complex.exp (2 * Real.pi * Complex.I / (4 : ℕ)) ^ 2 + 1) = 0 := by linear_combination h3
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 h5).resolve_left (sub_ne_zero.2 h4))
    have h0 := ze_ne 4
    refine Matrix.mulVec_injective (funext fun x => ?_)
    rw [Galois.mat_pow, pow_two, ← mulVec_mulVec, v2 x, cD_vec, cD_vec, neg_mulVec, one_mulVec]
    funext i; fin_cases i
    · simp; field_simp; linear_combination (x 0) * h2
    · simp; linear_combination (x 1) * h2
  have h2 : ∀ w : Dih 4, cD 4 ^ 2 * w = w * cD 4 ^ 2 := fun w => mat_inj (by
    change mat (cD 4 ^ 2) * mat w = mat w * mat (cD 4 ^ 2)
    rw [h1]; simp)
  have h3 := central_power h2
  have hl : rlen (cD 4) = (2 : ℕ) := ((isCox_of_regEl hW hD hz hc).toCoxC hW).rlen_c hW.toIsFinIrr (by norm_num)
  have hne : ∀ k, (NC (cD 4) k).Nonempty := fun k => ⟨Fin.cons (cD 4) fun _ => 1, by simp [List.ofFn_succ], by
    rw [Fin.sum_univ_succ]; simp [hl, Galois.rlen_one]⟩
  exact ⟨hW, hD, hz, hc, fun m => ⟨⟨by omega, by omega⟩, hne _, h3.1 m⟩, fun k => ⟨⟨by omega, by omega⟩, hne _, h3.2 k⟩⟩

end StrongParking.TextNotFaithful
