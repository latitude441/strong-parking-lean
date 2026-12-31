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
Printed: Remark 9.5 of "The Strong Parking Conjecture for reflection groups". The proof is the printed one, with one change: the average formula (the equation of the number of the orbits) is proved here from parts (1) and (3) of Theorem 3.1 and the count of the tuples.

Let N_k be the product of the numbers (kh + d_i)/d_i, and let D = kh + 1.

orbit_iff, ncard_orbits. W acts on a parking function (u W_X; v_0, .., v_k) by the left multiplication of the coset. So two parking functions are in one W-orbit if and only if they have the same tuple. So the number of the W-orbits is the number of the tuples of c, and by the theorem on the number of the tuples this is N_k.

average. By Theorem 3.1(3) with j = 0 an element w of W fixes exactly D^(dim Fix(w)) elements of Park_c(k). The sum over W of the numbers of the fixed points is |W| times the number of the orbits (burnside). So N_k is the average of the numbers D^(dim Fix(w)).

remark_9_3. For each k >= 1 there are a primitive root of unity of order kh and an element c as in Theorem 3.1. So the last formula holds for each k >= 1. So the two polynomials (d_1 ... d_n) sum_w q^(dim Fix(w)) and |W| prod_i (q + d_i - 1) agree at infinitely many numbers q = kh + 1, and they are equal. Both sums are monic of degree n: only w = 1 has dim Fix(w) = n (dimFix_eq_iff). The comparison of the coefficients of q^n gives d_1 ... d_n = |W|. We divide by this number and get the formula of Shephard and Todd.

=== STATEMENTS
* average : Let W be a finite irreducible complex reflection group with (D) for h, let k = m + 1, let omega be a primitive root of unity of order kh, and let c have a regular eigenvector for omega^(-k). Then the sum over w in W of (kh + 1)^(dim Fix(w)) is |W| times the number of the W-orbits in Park_c(k).
  Reader verdict: SAME (compared with this clause of the remark only).
* remark_9_3 : Let W be a finite irreducible complex reflection group with (D) for h and degrees d_1, .., d_n. (1) For each k >= 1 the average over W of (kh + 1)^(dim Fix(w)) is the product of the (kh + d_i)/d_i. (2) In Q[q] the sum over W of q^(dim Fix(w)) is the product of the q + d_i - 1. (3) |W| = d_1 ... d_n. (4) For each k >= 1, each primitive root of unity omega of order kh and each c with a regular eigenvector for omega^(-k), the number of the W-orbits in Park_c(k) is the product of the (kh + d_i)/d_i.
  Reader verdict: SAME.

Differences from the printed text. (1) The polynomial identity is an equality in Q[q]. (2) |W| = d_1 ... d_n is proved here again and not taken from Step 2 of the proof of Corollary 7.6. (3) The sentences on the literature (Shephard and Todd for all finite reflection groups, the proof of Solomon) are credits. They are not used and not stated.
-/

namespace StrongParking.Remark93

open Module Matrix
open ComplexParking
open Printed
open Galois
open WellGen (IsRegEl)
open Sieve (NC)

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

/-- The dimension of the space `Fix(w)` of the vectors that `w` fixes. -/
noncomputable def dimFix (w : W) : ℕ := finrank ℂ (LinearMap.ker (mat w - 1).mulVecLin)

/-- The set of the `W`-orbits in `Park_c(k)`. -/
def Orbits (c : W) (k : ℕ) : Set (Set (Set W × (Fin (k + 1) → W))) := {O | ∃ a ∈ LPark c k, O = {b | ∃ w : W, b = Ract w a}}

theorem Ract_one {k : ℕ} (a : Set W × (Fin k → W)) : Ract 1 a = a := by
  refine Prod.ext (Set.ext fun g => ?_) rfl
  simp [Ract]

theorem Ract_mul {k : ℕ} (u w : W) (a : Set W × (Fin k → W)) : Ract (u * w) a = Ract u (Ract w a) := by
  refine Prod.ext (Set.ext fun g => ?_) rfl
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨w * t, ⟨t, ht, rfl⟩, mul_assoc _ _ _⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, (mul_assoc _ _ _).symm⟩

theorem cosetFix_mul (u w x : W) : ({g | ∃ t ∈ cosetFix w x, g = u * t} : Set W) = cosetFix (u * w) x := by
  ext g
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, (mul_assoc _ _ _).symm⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨w * t, ⟨t, ht, rfl⟩, mul_assoc _ _ _⟩

theorem mem_LPark {c : W} {k : ℕ} {v : Fin (k + 1) → W} (hv : v ∈ NC c k) (u : W) : ((cosetFix u (v 0), v) : Set W × (Fin (k + 1) → W)) ∈ LPark c k := ⟨⟨u, rfl⟩, hv⟩

/-- Two parking functions are in one `W`-orbit if and only if they have the same tuple `(v_0, .., v_k)`. -/
theorem orbit_iff {c : W} {k : ℕ} {a b : Set W × (Fin (k + 1) → W)} (ha : a ∈ LPark c k) (hb : b ∈ LPark c k) : (∃ w : W, b = Ract w a) ↔ b.2 = a.2 := by
  constructor
  · rintro ⟨w, rfl⟩; rfl
  · intro h
    obtain ⟨⟨u, hu⟩, -⟩ := ha
    obtain ⟨⟨u', hu'⟩, -⟩ := hb
    refine ⟨u' * u⁻¹, Prod.ext ?_ h⟩
    rw [hu', h]
    change _ = {g | ∃ t ∈ a.1, g = u' * u⁻¹ * t}
    rw [hu, cosetFix_mul, inv_mul_cancel_right]

/-- The `W`-orbits in `Park_c(k)` correspond to the tuples in `NC_c(k)`. -/
theorem ncard_orbits (c : W) (k : ℕ) : (Orbits c k).ncard = (NC c k).ncard := by
  symm
  refine Set.ncard_congr (fun v _ => {b | ∃ w : W, b = Ract w (cosetFix 1 (v 0), v)}) (fun v hv => ⟨_, mem_LPark hv 1, rfl⟩) ?_ ?_
  · intro v v' hv hv' h
    have h1 : ((cosetFix 1 (v 0), v) : Set W × (Fin (k + 1) → W)) ∈ {b | ∃ w : W, b = Ract w (cosetFix 1 (v' 0), v')} := by
      rw [← h]; exact ⟨1, (Ract_one _).symm⟩
    exact (orbit_iff (mem_LPark hv' 1) (mem_LPark hv 1)).1 h1
  · rintro _ ⟨a, ha, rfl⟩
    have hv : ((cosetFix 1 (a.2 0), a.2) : Set W × (Fin (k + 1) → W)) ∈ LPark c k := ⟨⟨1, rfl⟩, ha.2⟩
    refine ⟨a.2, ha.2, Set.ext fun b => ?_⟩
    obtain ⟨u, hu⟩ := (orbit_iff hv ha).2 rfl
    obtain ⟨u', hu'⟩ := (orbit_iff ha hv).2 rfl
    constructor
    · rintro ⟨w, rfl⟩; exact ⟨w * u', by rw [Ract_mul, ← hu']⟩
    · rintro ⟨w, rfl⟩; exact ⟨w * u, by rw [Ract_mul, ← hu]⟩

/-- The count of the orbits with the fixed points of the elements of `W`. -/
theorem burnside [Fintype W] {c : W} {k : ℕ} (hfin : (LPark c k).Finite) (hW : ∀ w : W, ∀ a ∈ LPark c k, Ract w a ∈ LPark c k) :
    ∑ w : W, {a | a ∈ LPark c k ∧ Ract w a = a}.ncard = (Orbits c k).ncard * Fintype.card W := by
  classical
  let _ : MulAction W (LPark c k) :=
    { smul := fun w a => ⟨Ract w a, hW w a a.2⟩
      one_smul := fun a => Subtype.ext (Ract_one _)
      mul_smul := fun u w a => Subtype.ext (Ract_mul u w _) }
  have hs : ∀ (w : W) (a : LPark c k), ((w • a : LPark c k) : Set W × (Fin (k + 1) → W)) = Ract w a := fun _ _ => rfl
  have := hfin.fintype
  have : Fintype (Quotient (MulAction.orbitRel W (LPark c k))) := Fintype.ofFinite _
  have h1 := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group W (LPark c k)
  rw [← Nat.card_eq_fintype_card (α := Quotient _)] at h1
  have h2 : Nat.card (Quotient (MulAction.orbitRel W (LPark c k))) = (Orbits c k).ncard := by
    rw [← Nat.card_coe_set_eq]
    refine Nat.card_congr (Equiv.ofBijective (fun q => Quotient.lift (fun a : LPark c k => (⟨_, a, a.2, rfl⟩ : Orbits c k)) ?_ q) ⟨?_, ?_⟩)
    · rintro a b ⟨w, hw⟩
      refine Subtype.ext (Set.ext fun x => ?_)
      have hw' : Ract w (b : Set W × (Fin (k + 1) → W)) = a := congrArg Subtype.val hw
      constructor
      · rintro ⟨u, rfl⟩; exact ⟨u * w, by rw [Ract_mul, hw']⟩
      · rintro ⟨u, rfl⟩; exact ⟨u * w⁻¹, by rw [Ract_mul, ← hw', ← Ract_mul w⁻¹, inv_mul_cancel, Ract_one]⟩
    · rintro ⟨a⟩ ⟨b⟩ h
      have h3 : (a : Set W × (Fin (k + 1) → W)) ∈ {x | ∃ w : W, x = Ract w (b : Set W × (Fin (k + 1) → W))} := by
        have h4 := congrArg Subtype.val h
        change {x | ∃ w : W, x = Ract w (a : Set W × (Fin (k + 1) → W))} = _ at h4
        change (a : Set W × (Fin (k + 1) → W)) ∈ _
        have h5 : (a : Set W × (Fin (k + 1) → W)) ∈ {x | ∃ w : W, x = Ract w (a : Set W × (Fin (k + 1) → W))} := ⟨1, (Ract_one _).symm⟩
        rw [h4] at h5; exact h5
      obtain ⟨w, hw⟩ := h3
      exact Quotient.sound ⟨w, Subtype.ext hw.symm⟩
    · rintro ⟨_, a, ha, rfl⟩; exact ⟨Quotient.mk _ ⟨a, ha⟩, rfl⟩
  rw [h2] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  refine Nat.card_congr ⟨fun a => ⟨⟨a.1, a.2.1⟩, Subtype.ext a.2.2⟩, fun a => ⟨a.1.1, a.1.2, congrArg Subtype.val a.2⟩, fun _ => rfl, fun _ => rfl⟩

theorem dimFix_eq_iff (w : W) : dimFix w = n ↔ w = 1 := by
  constructor
  · intro h
    have h1 : LinearMap.ker (mat w - 1).mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact h)
    have h2 : (mat w - 1).mulVecLin = 0 := LinearMap.ker_eq_top.1 h1
    have h3 : mat w - 1 = 0 := by
      ext i j
      have := congrFun (LinearMap.congr_fun h2 (Pi.single j 1)) i
      simpa [mulVec_single_one, Matrix.one_apply, Pi.single_apply] using this
    exact Subtype.ext (Units.ext (sub_eq_zero.1 h3))
  · rintro rfl
    have h : mat (1 : W) - 1 = 0 := sub_self _
    have h2 : (0 : Matrix (Fin n) (Fin n) ℂ).mulVecLin = 0 := Matrix.mulVecLin_zero
    rw [dimFix, h, h2, LinearMap.ker_zero, finrank_top, Module.finrank_fin_fun]

/-- A vector with a trivial stabilizer is on no mirror. -/
theorem hasReg_of {c : W} {z : ℂ} (h : IsRegFor W c z) : HasReg W z c := by
  obtain ⟨v, hv, h1⟩ := h
  refine ⟨v, fun r hr h2 => ?_, h1⟩
  have h3 := hv r h2
  rw [h3] at hr
  have h4 : (1 - mat (1 : W)).rank = 1 := hr
  have h5 : (1 : Matrix (Fin n) (Fin n) ℂ) - mat (1 : W) = 0 := sub_self _
  rw [h5, Matrix.rank_zero] at h4
  exact absurd h4 (by norm_num)

/-- The number of the orbits is the average of the numbers `(k h + 1)^(dim Fix(w))`. -/
theorem average [Fintype W] (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) (m : ℕ) {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * h)) {c : W} (hc : HasReg W (ω ^ (m + 1))⁻¹ c) :
    ∑ w : W, ((m + 1) * h + 1) ^ dimFix w = (Orbits c (m + 1)).ncard * Fintype.card W := by
  obtain ⟨-, -, -, h4, -, h6⟩ := theorem_main hW hD m hω hc
  have hN : ∀ w : W, {a | a ∈ LPark c (m + 1) ∧ Ract w a = a}.ncard = ((m + 1) * h + 1) ^ dimFix w := fun w => by
    have h7 := h6 w 0
    have e : ω ^ (-(0 : ℤ)) • (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by rw [_root_.neg_zero, _root_.zpow_zero, one_smul]
    rw [e] at h7
    simp only [Int.cast_zero, ZMod.val_zero, Function.iterate_zero, id_eq] at h7
    exact h7
  have hfin : (LPark c (m + 1)).Finite := by
    have h1 := hN 1
    simp only [Ract_one, and_true, Set.ofPred_mem_eq] at h1
    exact Set.finite_of_ncard_ne_zero (by rw [h1]; positivity)
  rw [← burnside hfin fun w a ha => ((h4 a ha).2.2 w).1]
  exact Finset.sum_congr rfl fun w _ => (hN w).symm

/-- **Remark 9.5.** Let `W` be a finite irreducible reflection group with (D) and `N_k = ∏ (k h + d_i) / d_i`.
(1) `N_k` is the average of `(k h + 1)^(dim Fix(w))` for every `k ≥ 1`; `∑ q^(dim Fix(w)) = ∏ (q + d_i - 1)`; `|W| = ∏ d_i`.
(2) `Park_c(k)` has `N_k` orbits under `W`. -/
theorem remark_9_3 [Fintype W] (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {d : Fin n → ℕ} (hd : IsDegrees W d) :
    (∀ k : ℕ, 1 ≤ k → (1 / Fintype.card W : ℚ) * ∑ w : W, ((k * h + 1 : ℕ) : ℚ) ^ dimFix w = ∏ i, ((k * h + d i : ℚ) / d i)) ∧
    (∑ w : W, (Polynomial.X : Polynomial ℚ) ^ dimFix w = ∏ i, (Polynomial.X + Polynomial.C (d i : ℚ) - 1)) ∧
    Fintype.card W = ∏ i, d i ∧
    ∀ (k : ℕ), 1 ≤ k → ∀ (ω : ℂ), IsPrimitiveRoot ω (k * h) → ∀ c : W, HasReg W (ω ^ k)⁻¹ c → ((Orbits c k).ncard : ℚ) = ∏ i, ((k * h + d i : ℚ) / d i) := by
  have hh := duality_pos hW.toIsFinIrr hD
  have hcard : (Fintype.card W : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  -- the number of the orbits
  have key : ∀ (k : ℕ), 1 ≤ k → ∀ (ω : ℂ), IsPrimitiveRoot ω (k * h) → ∀ c : W, HasReg W (ω ^ k)⁻¹ c →
      ((Orbits c k).ncard : ℚ) = ∏ i, ((k * h + d i : ℚ) / d i) := by
    intro k hk ω hω c hc
    have h1 : IsPrimitiveRoot (ω ^ k)⁻¹ h := (hω.pow (by positivity) rfl).inv
    rw [ncard_orbits]
    exact csp_one hW hD hd ⟨_, h1, hc⟩ k
  have part1 : ∀ k : ℕ, 1 ≤ k → ∑ w : W, ((k * h + 1 : ℕ) : ℚ) ^ dimFix w = Fintype.card W * ∏ i, ((k * h + d i : ℚ) / d i) := by
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hω := om_prim hh m
    obtain ⟨c, hc⟩ := exists_regular hW.toIsFinIrr hD (hω.pow (by positivity) rfl).inv
    have h2 := average hW hD m hω (hasReg_of hc)
    rw [← key _ hk _ hω c (hasReg_of hc), mul_comm (Fintype.card W : ℚ)]
    exact_mod_cast h2
  have hd0 : ∀ i, (d i : ℚ) ≠ 0 := by
    intro i hi
    have h1 := part1 1 le_rfl
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, div_zero]), mul_zero] at h1
    have h2 : (0 : ℚ) < ∑ w : W, ((1 * h + 1 : ℕ) : ℚ) ^ dimFix w := Finset.sum_pos (fun w _ => by positivity) Finset.univ_nonempty
    exact h2.ne' h1
  -- the two polynomials
  have hP : Polynomial.C (∏ i, (d i : ℚ)) * ∑ w : W, (Polynomial.X : Polynomial ℚ) ^ dimFix w =
      Polynomial.C (Fintype.card W : ℚ) * ∏ i, (Polynomial.X + Polynomial.C (d i : ℚ) - 1) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono (s := Set.range fun k : ℕ => (((k + 1) * h + 1 : ℕ) : ℚ)) ?_ (Set.infinite_range_of_injective ?_))
    · rintro _ ⟨k, rfl⟩
      have h1 := part1 (k + 1) (by omega)
      simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one]
      rw [h1, Finset.prod_div_distrib, mul_left_comm, mul_div_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun i _ => hd0 i)]
      congr 1
      exact Finset.prod_congr rfl fun i _ => by push_cast; ring
    · intro a b hab
      have h1 : (a + 1) * h + 1 = (b + 1) * h + 1 := Nat.cast_injective (R := ℚ) hab
      have h2 : (a + 1) * h = (b + 1) * h := by omega
      have := Nat.eq_of_mul_eq_mul_right hh h2
      omega
  have hQ : (∏ i, (Polynomial.X + Polynomial.C (d i : ℚ) - 1) : Polynomial ℚ).coeff n = 1 := by
    have e : (∏ i, (Polynomial.X + Polynomial.C (d i : ℚ) - 1) : Polynomial ℚ) = ∏ i, (Polynomial.X + Polynomial.C ((d i : ℚ) - 1)) :=
      Finset.prod_congr rfl fun i _ => by rw [Polynomial.C_sub, Polynomial.C_1]; ring
    have h1 : (∏ i, (Polynomial.X + Polynomial.C ((d i : ℚ) - 1))).Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_add_C _
    have h2 : (∏ i, (Polynomial.X + Polynomial.C ((d i : ℚ) - 1))).natDegree = n := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_add_C _, Finset.sum_congr rfl fun i _ => Polynomial.natDegree_X_add_C _]
      simp
    rw [e]
    have h3 := h1.coeff_natDegree
    rwa [h2] at h3
  have hS : (∑ w : W, (Polynomial.X : Polynomial ℚ) ^ dimFix w).coeff n = 1 := by
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (1 : W)]
    · rw [(dimFix_eq_iff (1 : W)).2 rfl, Polynomial.coeff_X_pow_self]
    · intro w _ hw
      rw [Polynomial.coeff_X_pow, ite_eq_right fun h => hw ((dimFix_eq_iff w).1 h.symm)]
    · exact fun h => absurd (Finset.mem_univ _) h
  have hC : (∏ i, (d i : ℚ)) = Fintype.card W := by
    have := congrArg (fun p => Polynomial.coeff p n) hP
    simpa only [Polynomial.coeff_C_mul, hQ, hS, mul_one] using this
  refine ⟨fun k hk => ?_, ?_, ?_, key⟩
  · rw [part1 k hk, ← mul_assoc, one_div_mul_cancel hcard, one_mul]
  · rw [hC] at hP
    exact mul_left_cancel₀ (by rwa [Ne, Polynomial.C_eq_zero]) hP
  · exact_mod_cast hC.symm

end StrongParking.Remark93
