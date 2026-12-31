/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.ConstructedMaps

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# A fixed point on a line that is an intersection of mirrors

Place: "The Strong Parking Conjecture for reflection groups", the last paragraph of Section 2.

=== PRINTED TEXT
For a general system the multiplicity one on the line still says something: it singles out one parking function over the point. Indeed, let $v \ne 0$ be a fixed point on such a line, and let $H$ be the stabilizer of $v$ in $W$. Then $V^H$ is the line, and $v$ is simple there. So by Corollary 8.9 exactly one of the parking functions over $v$ is fixed by $H$.
("such a line": "lines that are intersections of mirrors".)

=== PROOF IN WORDS
The reflections of the mirrors fix v, so they are in H, and V^H is contained in the line. H fixes v, so V^H is the line.
T is homogeneous of degree N + 1 with N = kh >= 1, so dT(v) v = (N+1) T(v) = (N+1) v by Euler. A vector zv with dT(v)(zv) = zv has N z = 0, so z = 0: v is a simple fixed point of T on the line, and its multiplicity there is 1.
Corollary 8.9 (`ConstructedMaps.constructed_marks`) for the pairs (w, 0), w in H, says that the number of the elements of Phi^(-1)(v) that H fixes is this multiplicity.

=== WHAT THE THEOREM SAYS
`line_point`: W is a finite irreducible complex reflection group with d_i + d*_i = h, k = m + 1, omega a primitive root of unity of order kh, c has an eigenvector with trivial stabilizer for omega^(-k), and T is a system of degree kh + 1. R is a set of elements of W whose common fixed space is the line of v, and v is a fixed point of T, v not 0. Then
(1) the common fixed space of the stabilizer of v is this line; (2) dT(v) has no fixed vector on the line except 0, that is, v is simple on the line; (3) maps Phi of the proof of Theorem 8.8 exist; (4) for each of them exactly one element of Park_c(k) over v is fixed by the stabilizer of v in W.
`line_point_real`: the same for a real reflection group W, a Coxeter element c and omega = exp(2 pi i/(kh)).

=== WHAT IT DOES NOT SAY
The print has mirrors, that is, R is a set of reflections; the theorem does not need this. It does not say which parking function it is. The sentence "In the example this is the one that S_3 fixes" is `StrongParking.example_marks`.

=== READER
A separate AI reader read the Lean statements and their definitions, not the proofs, and compared them with the printed sentences. This is not a check by a person.
Reader verdict, `line_point`: FAITHFUL, and more general: R is any set of elements of W, T need not be reduced, k is any number >= 1. "Over v" means Phi(a) = v. `line_point_real`: FAITHFUL, without the hypothesis (D).
-/

namespace StrongParking.TextLinePoint

open MvPolynomial Module Matrix
open ComplexParking PARKDEGEN
open StrongParking.ConstructedMaps

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

/-- Euler's formula for a homogeneous map at a fixed point -/
theorem jac_fixed {D : ℕ} {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : ∀ i, (T i).IsHomogeneous D) {v : Fin n → ℂ} (hv : v ∈ VT T) :
    (Matrix.of fun i j => eval v (pderiv j (T i))) *ᵥ v = (D : ℂ) • v := by
  funext i
  have h := congrArg (eval v) (hT i).sum_X_mul_pderiv
  rw [map_sum, nsmul_eq_mul, map_mul, map_natCast, hv i] at h
  rw [Pi.smul_apply, smul_eq_mul, ← h]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, map_mul, eval_X]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem line_point (hW : IsCRG W) {h : ℕ} (hh : 1 ≤ h) (hD : IsDuality W h) (m : ℕ) {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * h)) {c : W} (hc : IsRegFor W c (ω ^ (m + 1))⁻¹)
    {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : IsSystem W ((m + 1) * h + 1) T)
    (R : Set W) {v : Fin n → ℂ} (hv : v ∈ VT T) (hv0 : v ≠ 0) (hline : ∀ x : Fin n → ℂ, (∀ r ∈ R, mat r *ᵥ x = x) ↔ ∃ z : ℂ, x = z • v) :
    (∀ x : Fin n → ℂ, (∀ w : W, mat w *ᵥ v = v → mat w *ᵥ x = x) ↔ ∃ z : ℂ, x = z • v) ∧
    (∀ z : ℂ, (Matrix.of fun i j => eval v (pderiv j (T i))) *ᵥ (z • v) = z • v → z • v = 0) ∧
    (∃ Φ, IsProofMap c m h ω T Φ) ∧
    ∀ Φ, IsProofMap c m h ω T Φ → ∃! a, a ∈ LPark c (m + 1) ∧ Φ a = v ∧ ∀ w : W, mat w *ᵥ v = v → Ract w a = a := by
  have hN : 0 < (m + 1) * h := Nat.mul_pos (Nat.succ_pos m) hh
  have hNc : (((m + 1) * h : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hW' := hW.toIsFinIrr
  have hE : ∀ x : Fin n → ℂ, (∀ w : W, mat w *ᵥ v = v → mat w *ᵥ x = x) ↔ ∃ z : ℂ, x = z • v := fun x => by
    refine ⟨fun H => (hline x).mp fun r hr => H r ((hline v).mpr ⟨1, (one_smul _ v).symm⟩ r hr), ?_⟩
    rintro ⟨z, rfl⟩ w hw
    rw [mulVec_smul, hw]
  have hJ := jac_fixed hT.1.1 hv
  have hs : ∀ z : ℂ, (Matrix.of fun i j => eval v (pderiv j (T i))) *ᵥ (z • v) = z • v → z • v = 0 := fun z hz => by
    rw [mulVec_smul, hJ, smul_smul] at hz
    have h1 := smul_left_injective ℂ hv0 hz
    push_cast at h1 hNc
    have h2 : z * (((m : ℂ) + 1) * h) = 0 := by linear_combination h1
    rw [(mul_eq_zero.mp h2).resolve_right hNc, zero_smul]
  refine ⟨hE, hs, ?_, fun Φ H => ?_⟩
  · obtain ⟨T₁, hT₁⟩ := good_exists hW' hh hD m hω hc
    obtain ⟨a, b, f, Φ, H⟩ := proof_map_exists hW' hh hD hω hc hT hT₁
    exact ⟨Φ, T₁, a, b, f, H⟩
  -- the pairs `(w, 0)` with `w v = v`
  let S : Set (W × ℕ) := {g | g.2 = 0 ∧ mat g.1 *ᵥ v = v}
  have hp0 : ∀ (w : W) x, PLF1.pmat ω (w, 0) *ᵥ x = mat w *ᵥ x := fun w x => by rw [PLF1.pmat_mulVec, pow_zero, one_smul]
  have hSv : ∀ g ∈ S, PLF1.pmat ω g *ᵥ v = v := by rintro ⟨w, j⟩ ⟨h0, hw⟩; obtain rfl : j = 0 := h0; rw [hp0]; exact hw
  have hF : ∀ x, x ∈ PLF1.FixS S ω ↔ ∃ z : ℂ, x = z • v := fun x => by
    rw [PLF1.mem_FixS, ← hE]
    refine ⟨fun H w hw => by rw [← hp0]; exact H (w, 0) ⟨rfl, hw⟩, ?_⟩
    rintro H ⟨w, j⟩ ⟨h0, hw⟩; obtain rfl : j = 0 := h0; rw [hp0]; exact H w hw
  obtain ⟨r, B, A, hBA⟩ := PLF1.exists_coord (PLF1.FixS S ω)
  have hvF : v ∈ PLF1.FixS S ω := (hF v).mpr ⟨1, (one_smul _ v).symm⟩
  have hTE : ∀ x ∈ PLF1.FixS S ω, (fun j => eval x (T j)) ∈ PLF1.FixS S ω := fun x hx => by
    obtain ⟨z, rfl⟩ := (hF x).mp hx
    refine (hF _).mpr ⟨z ^ ((m + 1) * h + 1), funext fun i => ?_⟩
    have h1 : eval (z • v) (T i) = z ^ ((m + 1) * h + 1) * eval v (T i) := N3LAST.homog_scale (hT.1.1 i) z v
    rw [h1, hv i, Pi.smul_apply, smul_eq_mul]
  have hm := constructed_marks hW' hh hD hω hc hT H hv S hSv hBA
  have hAv := PLF1.mem_VT_resT hBA hvF hv
  have hhom := PLF1.resT_hom B A hT.1.1
  have := (quot_finrank (deg_two hh m) hhom (PLF1.resT_zero hBA hTE hT.2)).1
  have hone : mult (PLF1.resT B A T) (A *ᵥ v) = 1 := (mult_eq_one_iff hAv).mpr fun u hu => by
    obtain ⟨z, hz⟩ := (hF _).mp (hBA.mem u)
    have hu' : u = z • (A *ᵥ v) := by rw [← mulVec_smul, ← hz, hBA.AB]
    rw [hu', mulVec_smul, jac_fixed hhom hAv, smul_smul] at hu
    have hA0 : A *ᵥ v ≠ 0 := fun h0 => hv0 (by rw [← hBA.BA hvF, h0, mulVec_zero])
    have h1 := smul_left_injective ℂ hA0 hu
    push_cast at h1 hNc
    have h2 : z * (((m : ℂ) + 1) * h) = 0 := by linear_combination h1
    rw [hu', (mul_eq_zero.mp h2).resolve_right hNc, zero_smul]
  rw [hone, Set.ncard_eq_one] at hm
  obtain ⟨a, ha⟩ := hm
  have hset : ∀ p, (p ∈ LPark c (m + 1) ∧ Φ p = v ∧ ∀ w : W, mat w *ᵥ v = v → Ract w p = p) ↔ p = a := fun p => by
    rw [← Set.mem_singleton_iff (b := a), ← ha, Set.mem_ofPred_eq]
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, fun H w hw => H (w, 0) ⟨rfl, hw⟩⟩
    rintro H ⟨w, j⟩ ⟨h0, hw⟩; obtain rfl : j = 0 := h0; exact H w hw
  exact ⟨a, (hset a).mpr rfl, fun p hp => (hset p).mp hp⟩

/-- the same for a real reflection group `W`, a Coxeter element `c` and `ω = exp(2πi/(kh))` -/
theorem line_point_real {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (m : ℕ)
    {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : IsSystem (P6R95.cx W) ((m + 1) * orderOf c + 1) T)
    (R : Set (P6R95.cx W)) {v : Fin n → ℂ} (hv : v ∈ VT T) (hv0 : v ≠ 0) (hline : ∀ x : Fin n → ℂ, (∀ r ∈ R, mat r *ᵥ x = x) ↔ ∃ z : ℂ, x = z • v) :
    (∀ x : Fin n → ℂ, (∀ w : P6R95.cx W, mat w *ᵥ v = v → mat w *ᵥ x = x) ↔ ∃ z : ℂ, x = z • v) ∧
    (∀ z : ℂ, (Matrix.of fun i j => eval v (pderiv j (T i))) *ᵥ (z • v) = z • v → z • v = 0) ∧
    (∃ Φ, IsProofMap (HXP6R95Aux.e W c) m (orderOf c) (PaperP.omR c m) T Φ) ∧
    ∀ Φ, IsProofMap (HXP6R95Aux.e W c) m (orderOf c) (PaperP.omR c m) T Φ →
      ∃! a, a ∈ LPark (HXP6R95Aux.e W c) (m + 1) ∧ Φ a = v ∧ ∀ w : P6R95.cx W, mat w *ᵥ v = v → Ract w a = a := by
  have hG := HXP6R95Aux.crg hW hc
  have hh := HXP6R95Aux.order_pos hW c
  have hN : (m + 1) * orderOf c ≠ 0 := (Nat.mul_pos (Nat.succ_pos m) hh).ne'
  have hom : PaperP.omR c m = Complex.exp (2 * Real.pi * Complex.I / (((m + 1) * orderOf c : ℕ) : ℂ)) := by rw [PaperP.omR]; push_cast; rfl
  have hpow : PaperP.omR c m ^ (m + 1) = Complex.exp (2 * Real.pi * Complex.I / orderOf c) := by
    have h1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have h2 : (orderOf c : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    rw [PaperP.omR, ← Complex.exp_nat_mul]; congr 1; push_cast; field_simp
  exact line_point hG hh (HXP6R95Aux.dual hW hc) m (by rw [hom]; exact Complex.isPrimitiveRoot_exp _ hN)
    (by rw [hpow]; exact (WellGen.regFor hG _ _).mpr (HXP6R95Aux.regular hW hc)) hT R hv hv0 hline

end StrongParking.TextLinePoint
