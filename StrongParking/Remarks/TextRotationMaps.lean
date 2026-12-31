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

=== PRINTED TEXT
(a) Section 11.1: "With $b \coloneqq cv_kc^{-1}$ we define two maps from $\mathrm{NC}^{(k)}$ to itself, $g(v_0, v_1, \ldots, v_k) \coloneqq (bv_0b^{-1}, b, v_1, \ldots, v_{k-1})$ $(k \ge 1)$, $\hat g(v_0, v_1, \ldots, v_k) \coloneqq (b, v_0, v_1, \ldots, v_{k-1})$ $(k \ge 0)$. [...] The products of the new tuples are $bv_0 \cdots v_{k-1} = c$, and the lengths do not change. An element of $\mathrm{NC}^{(k)}$ is determined by its last $k$ entries."
(b) Section 13.1: "The mirror of $s_l$ is the line $w = \zeta^l z$. [...] The vector $(1,0)$ lies on no mirror and has the eigenvalue $\zeta^{-1} = \omega_0^{-k}$ for $c$."

=== HAND PROOF
rotations_maps. A conjugate of a reflection of W is a reflection of W, so conjugate elements have the same reflection length. The entries of g(v) and of ghat(v) are the entries of v in another order, some of them replaced by a conjugate. So the sum of the lengths does not change. The product of both new tuples is b v_0 .. v_(k-1), since (b v_0 b^(-1)) b = b v_0. If v_0 .. v_k = c, then v_0 .. v_(k-1) = c v_k^(-1), and b v_0 .. v_(k-1) = c v_k c^(-1) c v_k^(-1) = c. All steps can be reversed, and g and ghat are bijective on the tuples, so both are bijections of NC^(k). If the product is c, then v_0 = c (v_1 .. v_k)^(-1), so the last k entries determine v.
vector_regular. s_l(z,w) = (zeta^(-l) w, zeta^l z), and this is (z,w) if and only if w = zeta^l z. For (z,w) = (1,0) this says 0 = zeta^l, which is false. The reflections of I_2(m) are the s_l, so (1,0) is on no mirror. c(1,0) = (zeta^(-1), 0). As omega_0 = e^(2 pi i/(km)), omega_0^k = zeta.

=== STATEMENTS
* rotations_maps : W is any subgroup of GL_n(C), c any element, NC c k the set NC^(k), rotG c and rotH c the maps g and ghat, where k = m + 1 for g. The two printed formulas; g is a bijection from NC^(k) onto itself for k >= 1 and ghat for k >= 0; two elements of NC^(k) with the same last k entries are equal.
* vector_regular : m >= 3, Dih m = I_2(m) in the coordinates (z,w), sD m l = s_l, cD m = c, ze m = zeta. s_l fixes (z,w) if and only if w = zeta^l z; the reflections of the group are the s_l; no reflection of the group fixes (1,0); c(1,0) = zeta^(-1) (1,0); zeta^(-1) = omega_0^(-k) for k >= 1.

Differences. (1) (a) is stronger: no condition on W and c, and the maps are bijective. (2) That g is the action of the paper on the W-orbits of the parking functions is not stated here.

No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed sentence.
* rotations_maps : WEAKER than the whole text before Theorem 11.1. Missing: g^k and ghat^(k+1) are the conjugation by c, c^h = 1, and (11.4); TextRotations.rotations states these. Missing also: g is the action (3.2) on the W-orbits, and the description of ghat for k = 1; orbit_map and kreweras in the module TextOrbitMap state these two. The two maps, that they send NC^(k) to itself, and the sentence on the last k entries are as printed.
* vector_regular : WEAKER than the whole first paragraph of Section 13.1. Missing: h = m, which TextDihedral.sign_rule and TextDihedral.case_C_two state for basic data of the group; s_l s_(l-1) = c and the m reduced factorizations, which TextDihedral.factorizations states; that there are m reflections; and the words "Coxeter element" for c; dihedral_coxeter in the module TextDihedralCoxeter states these two. The mirror of s_l, the list of the reflections, and the two sentences on (1,0) are as printed.
-/

set_option autoImplicit false

namespace StrongParking.TextClaims

open MvPolynomial Module Matrix
open ComplexParking ComplexParking.Sieve
open NCL NCL.CRG
open WellGen (IsRegEl)

section maps
variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

theorem rlen_conj_le (w g : W) : rlen (g * w * g⁻¹) ≤ rlen w := by
  refine le_iInf fun l => ?_
  have h1 := rlen_le (w := g * w * g⁻¹) (l := l.1.map (MulAut.conj g)) (fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact CoxC.isRefl_conj (l.2.1 y hy) g) (by rw [← map_list_prod, l.2.2]; rfl)
  rwa [List.length_map] at h1

theorem rlen_conj_eq (w g : W) : rlen (g * w * g⁻¹) = rlen w := by
  refine le_antisymm (rlen_conj_le w g) ?_
  have h1 := rlen_conj_le (g * w * g⁻¹) g⁻¹
  rwa [show g⁻¹ * (g * w * g⁻¹) * g⁻¹⁻¹ = w by group] at h1

/-- **Section 11.1**: `g` and `ĝ` map `NC^(k)` to itself, and an element of `NC^(k)` is determined by its last `k` entries. -/
theorem rotations_maps (c : W) :
    (∀ (m : ℕ) (v : Fin (m + 2) → W), rotG c v = Fin.cons (c * v (Fin.last _) * c⁻¹ * v 0 * (c * v (Fin.last _) * c⁻¹)⁻¹)
      (Fin.cons (c * v (Fin.last _) * c⁻¹) fun i : Fin m => v i.succ.castSucc)) ∧
    (∀ (k : ℕ) (v : Fin (k + 1) → W), rotH c v = Fin.cons (c * v (Fin.last _) * c⁻¹) fun i : Fin k => v i.castSucc) ∧
    (∀ m : ℕ, Set.BijOn (rotG c) (NC c (m + 1)) (NC c (m + 1))) ∧
    (∀ k : ℕ, Set.BijOn (rotH c) (NC c k) (NC c k)) ∧
    ∀ k : ℕ, Set.InjOn (fun (v : Fin (k + 1) → W) (i : Fin k) => v i.succ) (NC c k) := by
  have hH : ∀ (k : ℕ) (v : Fin (k + 1) → W), rotH c v ∈ NC c k ↔ v ∈ NC c k := fun k v => by
    have e1 : (List.ofFn (rotH c v)).prod = c * v (Fin.last k) * c⁻¹ * (List.ofFn (Fin.init v)).prod := by rw [prod_tail]; rfl
    have e2 := prod_last v
    have e3 : ∑ i, rlen (rotH c v i) = ∑ i, rlen (v i) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun i => rlen (v i)), add_comm]
      exact congrArg₂ (· + ·) rfl (rlen_conj_eq _ _)
    change _ ∧ _ ↔ _ ∧ _
    rw [e1, e2, e3]
    refine and_congr_left fun _ => ?_
    generalize (List.ofFn (Fin.init v)).prod = p
    generalize v (Fin.last k) = b
    constructor
    · intro h
      have h1 : p = c * b⁻¹ := by
        calc p = (c * b * c⁻¹)⁻¹ * (c * b * c⁻¹ * p) := by group
          _ = c * b⁻¹ := by rw [h]; group
      rw [h1]; group
    · intro h
      have h1 : p = c * b⁻¹ := eq_mul_inv_of_mul_eq h
      rw [h1]; group
  have hG : ∀ (m : ℕ) (v : Fin (m + 2) → W), rotG c v ∈ NC c (m + 1) ↔ v ∈ NC c (m + 1) := fun m v => by
    have e3 : ∑ i, rlen (rotG c v i) = ∑ i, rlen (rotH c v i) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ (fun i => rlen (rotH c v i)), Fin.sum_univ_succ (fun i : Fin (m + 1) => rlen (rotH c v i.succ))]
      rw [← add_assoc, ← add_assoc]
      refine congrArg₂ (· + ·) ?_ rfl
      rw [add_comm]
      exact congrArg₂ (· + ·) rfl (rlen_conj_eq _ _)
    have e4 : (List.ofFn (rotG c v)).prod = (List.ofFn (rotH c v)).prod := by
      rw [prod_tail (rotG c v), prod_tail (Fin.tail (rotG c v)), prod_tail (rotH c v), prod_tail (Fin.tail (rotH c v)), ← mul_assoc, ← mul_assoc]
      refine congrArg₂ (· * ·) ?_ rfl
      change c * v (Fin.last _) * c⁻¹ * v 0 * (c * v (Fin.last _) * c⁻¹)⁻¹ * (c * v (Fin.last _) * c⁻¹) = c * v (Fin.last _) * c⁻¹ * v 0
      group
    rw [← hH _ v]
    change _ ∧ _ ↔ _ ∧ _
    rw [e3, e4]
  have key : ∀ {X : Type} (F : Equiv.Perm X) (S : Set X), (∀ v, F v ∈ S ↔ v ∈ S) → Set.BijOn F S S := fun F S h =>
    ⟨fun v hv => (h v).mpr hv, F.injective.injOn, fun v hv => ⟨F.symm v, (h _).mp (by rw [Equiv.apply_symm_apply]; exact hv), Equiv.apply_symm_apply _ _⟩⟩
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun m => key _ _ (hG m), fun k => key _ _ (hH k), fun k v hv u hu h => ?_⟩
  have h1 := hv.1
  have h2 := hu.1
  have h3 : Fin.tail v = Fin.tail u := h
  rw [prod_tail, h3] at h1
  rw [prod_tail] at h2
  have h4 : v 0 = u 0 := mul_right_cancel (h1.trans h2.symm)
  exact funext fun i => Fin.cases h4 (fun i => congrFun h i) i
end maps

section dihedral
open ComplexParking.Printed ComplexParking.PLP8 NCL.CRG.Rp ComplexParking.WellGen
variable {m : ℕ}

/-- **Section 13.1**: the mirror of `s_l`, and the vector `(1,0)` lies on no mirror and has the eigenvalue `ζ⁻¹ = ω_0^(-k)` for `c`. -/
theorem vector_regular (hm : 3 ≤ m) :
    (∀ (l : ℤ) (z w : ℂ), mat (sD m l) *ᵥ ![z, w] = ![z, w] ↔ w = ze m ^ l * z) ∧
    (∀ r : Dih m, IsRefl r ↔ ∃ l : ℤ, r = sD m l) ∧
    Regular (Dih m) ![1, 0] ∧ mat (cD m) *ᵥ ![1, 0] = (ze m)⁻¹ • ![1, 0] ∧
    ∀ k : ℕ, 1 ≤ k → (ze m)⁻¹ = (Complex.exp (2 * Real.pi * Complex.I / ((k : ℂ) * m)))⁻¹ ^ k := by
  have h1 : ∀ (l : ℤ) (z w : ℂ), mat (sD m l) *ᵥ ![z, w] = ![z, w] ↔ w = ze m ^ l * z := fun l z w => by
    have h2 := zpow_ne_zero l (ze_ne m)
    rw [sD_vec]
    constructor
    · intro h; have := congrFun h 1; simpa using this.symm
    · rintro rfl
      rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]
  refine ⟨h1, refl_iff hm, fun r hr h => ?_, ?_, fun k hk => ?_⟩
  · obtain ⟨l, rfl⟩ := (refl_iff hm r).mp hr
    have := (h1 l 1 0).mp h
    rw [mul_one] at this
    exact zpow_ne_zero l (ze_ne m) this.symm
  · rw [cD_vec]; funext i; fin_cases i <;> simp
  · have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    rw [inv_pow, ← Complex.exp_nat_mul, ze]
    congr 2; field_simp
end dihedral

end StrongParking.TextClaims
