/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.HyperplanePointCount

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Place: Appendix B, the text after the proof of Proposition B.3.

=== PRINTED TEXT
"The hyperplane H_v also gives a component of the set of nonreduced systems. Let S in A be the set of systems. It is Zariski open, because its complement is the image of the closed set of all pairs (T,[x]) in A x P(V) with T(x) = 0. By Theorem 8.7 the nonreduced systems form a proper closed subset of S, so all its irreducible components have dimension less than dim A. By (1) to (3) the set H_v cap S consists of nonreduced systems, and it is a non-empty open subset of a hyperplane, so it is irreducible of dimension dim A - 1. It is also closed in S. Therefore H_v cap S is an irreducible component of the set of nonreduced systems."

=== STATEMENT IN WORDS
"The set S of the systems is Zariski open in A, and by Theorem 8.7 the systems that are not reduced form a closed subset S' of S, S' not S. By the proposition H_v cap S is a non-empty closed irreducible subset of S' of codimension one in S. So it is an irreducible component of S'."

=== HAND PROOF
S is open: the condition that n forms have only the common zero 0 is open. S' = S minus the set R of the reduced systems, and R is open and not empty (Theorem 8.7). Let L be the linear form with the kernel H. A system in H has a fixed point of multiplicity at least 2^(n-1) > 1, so H cap S is in S'.
Irreducible: let f(a) and g(b) not be 0 at points a, b of H cap S, and let s be one of the polynomials that define S with s(a) not 0. On the line through a and b, which is in H, the three functions are polynomials that are not 0, so there is one point of the line at which none of them is 0. So f g does not vanish on H cap S.
Maximal: let Z be irreducible with H cap S in Z and Z in S'. Take a polynomial F that vanishes outside R and does not vanish at one point of R. If a polynomial vanishes on H, then it is L times a polynomial. So F = L^k G where G does not vanish on H; the number k is at most the degree of F on a line transversal to H. As F = 0 on Z and Z is irreducible, L^k = 0 or G = 0 on Z. In the second case G = 0 on H cap S, which is dense in H, so G = 0 on H, a contradiction. So k > 0 and L = 0 on Z, that is, Z is in H.

=== STATEMENTS (n >= 3; W a finite irreducible real reflection group, c a Coxeter element, D = (m+1) h + 1; HomW W D = A; a an end node)
* component : there is a linear form U on the maps, with the property of Proposition B.3 (T(x) = l x and dT(x) u = (l + U(T)) u for u orthogonal to x = oc a), such that: the set S of the systems is Zariski open in A; the set RR of the reduced systems is Zariski open, not empty and in S; the set {T in S : U(T) = 0} is in S minus RR; it is irreducible (Irr: not empty, and if a product of two polynomial functions vanishes on it, then one of them does); and each irreducible Z in S minus RR that contains it is equal to it.

Differences. (1) "Irreducible component of S'" is stated as: a maximal irreducible subset. (2) Irreducible is stated with polynomial functions; this is the usual definition for the Zariski topology. (3) That U is not 0 (codimension one) is a clause; the dimensions are not named. (4) The proof of maximality uses the divisor L of a polynomial and not the dimension.
The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed text.
* component : SAME for the conclusion and for the steps on open, closed, not empty and irreducible. WEAKER for the whole paragraph. Missing: the two sentences on dimensions; no theorem states them.
`CLAIMS.tsv` has no row for this theorem.
-/

set_option autoImplicit false

open Module Matrix NCCount NCL MvPolynomial NRK2 PARKRANGE AppendixB
open GSTRONG (PolyFun ZOpen HomW RR)
open scoped RealInnerProductSpace

namespace StrongParking.GapComponent

section abstract

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- irreducible in the Zariski topology: not empty, and if a product of two polynomial functions vanishes on `Z`, then one of them vanishes on `Z` -/
def Irr (Z : Set E) : Prop := Z.Nonempty ∧ ∀ f ∈ PolyFun E, ∀ g ∈ PolyFun E, (∀ z ∈ Z, f z * g z = 0) → (∀ z ∈ Z, f z = 0) ∨ ∀ z ∈ Z, g z = 0

/-- two polynomial functions that are not `0` at `a` and at `b` are both not `0` at one point of the line -/
theorem line_ne {f g : E → ℂ} (hf : f ∈ PolyFun E) (hg : g ∈ PolyFun E) {a b : E} (ha : f a ≠ 0) (hb : g b ≠ 0) : ∃ t : ℂ, f (a + t • (b - a)) ≠ 0 ∧ g (a + t • (b - a)) ≠ 0 := by
  obtain ⟨P, hP⟩ := PARKDEGEN.polyFun_line hf a (b - a)
  obtain ⟨Q, hQ⟩ := PARKDEGEN.polyFun_line hg a (b - a)
  have h1 : P ≠ 0 := by rintro rfl; exact ha (by have := hP 0; rwa [zero_smul, add_zero, Polynomial.eval_zero] at this)
  have h2 : Q ≠ 0 := by rintro rfl; exact hb (by have := hQ 1; rwa [one_smul, add_sub_cancel, Polynomial.eval_zero] at this)
  by_contra hc
  push Not at hc
  refine mul_ne_zero h1 h2 (Polynomial.funext fun t => ?_)
  rw [Polynomial.eval_mul, Polynomial.eval_zero, ← hP, ← hQ]
  by_cases h3 : f (a + t • (b - a)) = 0
  · rw [h3, zero_mul]
  · rw [hc t h3, mul_zero]

theorem poly_lin (L : E →ₗ[ℂ] ℂ) : (L : E → ℂ) ∈ PolyFun E := Algebra.subset_adjoin ⟨L, rfl⟩

/-- the difference of a polynomial function and its value at the projection to the kernel is divisible by the linear form -/
theorem proj_div (L : E →ₗ[ℂ] ℂ) (e : E) {F : E → ℂ} (hF : F ∈ PolyFun E) :
    (fun v => F (v - L v • e)) ∈ PolyFun E ∧ ∃ G ∈ PolyFun E, ∀ v, F v - F (v - L v • e) = L v * G v := by
  induction hF using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨φ, rfl⟩ := hf
    refine ⟨?_, fun _ => φ e, (PolyFun E).algebraMap_mem (φ e), fun v => by simp⟩
    have h1 := (PolyFun E).sub_mem (poly_lin φ) ((PolyFun E).mul_mem (poly_lin L) ((PolyFun E).algebraMap_mem (φ e)))
    convert h1 using 1
    funext v; simp
  | algebraMap r => exact ⟨(PolyFun E).algebraMap_mem r, 0, (PolyFun E).zero_mem, fun v => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨a1, F1, b1, c1⟩ := hf; obtain ⟨a2, F2, b2, c2⟩ := hg
    exact ⟨(PolyFun E).add_mem a1 a2, F1 + F2, (PolyFun E).add_mem b1 b2, fun v => by simp only [Pi.add_apply]; linear_combination c1 v + c2 v⟩
  | mul f g _ hg0 hf hg =>
    obtain ⟨a1, F1, b1, c1⟩ := hf; obtain ⟨a2, F2, b2, c2⟩ := hg
    exact ⟨(PolyFun E).mul_mem a1 a2, F1 * g + (fun v => f (v - L v • e)) * F2, (PolyFun E).add_mem ((PolyFun E).mul_mem b1 hg0) ((PolyFun E).mul_mem a1 b2), fun v => by
      simp only [Pi.add_apply, Pi.mul_apply]; linear_combination g v * c1 v + f (v - L v • e) * c2 v⟩

/-- a polynomial function that is not `0` is a power of the linear form times a function that does not vanish on the kernel -/
theorem factor (L : E →ₗ[ℂ] ℂ) {e : E} (he : L e = 1) {F : E → ℂ} (hF : F ∈ PolyFun E) {p : E} (hp : F p ≠ 0) :
    ∃ (k : ℕ) (G : E → ℂ), G ∈ PolyFun E ∧ (∀ v, F v = L v ^ k * G v) ∧ ∃ v, L v = 0 ∧ G v ≠ 0 := by
  by_contra hc
  push Not at hc
  have h1 : ∀ k : ℕ, ∃ G ∈ PolyFun E, ∀ v, F v = L v ^ k * G v := fun k => by
    induction k with
    | zero => exact ⟨F, hF, fun v => by simp⟩
    | succ k ih =>
      obtain ⟨G, hG, h2⟩ := ih
      obtain ⟨-, G', hG', h3⟩ := proj_div L e hG
      refine ⟨G', hG', fun v => ?_⟩
      have h4 : G (v - L v • e) = 0 := hc k G hG h2 _ (by rw [map_sub, map_smul, he, smul_eq_mul, mul_one, sub_self])
      have h5 := h3 v
      rw [h4, sub_zero] at h5
      rw [h2 v, h5]; ring
  obtain ⟨P, hP⟩ := PARKDEGEN.polyFun_line hF p e
  have hP0 : P ≠ 0 := by rintro rfl; exact hp (by have := hP 0; rwa [zero_smul, add_zero, Polynomial.eval_zero] at this)
  obtain ⟨G, hG, h2⟩ := h1 (P.natDegree + 1)
  obtain ⟨Q, hQ⟩ := PARKDEGEN.polyFun_line hG p e
  have h3 : P = (Polynomial.X + Polynomial.C (L p)) ^ (P.natDegree + 1) * Q := Polynomial.funext fun t => by
    rw [← hP, h2, hQ]
    simp [he, add_comm]
  have hQ0 : Q ≠ 0 := by rintro rfl; exact hP0 (by rw [h3, mul_zero])
  have h4 := congrArg Polynomial.natDegree h3
  rw [Polynomial.natDegree_mul (pow_ne_zero _ (Polynomial.X_add_C_ne_zero _)) hQ0, Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C] at h4
  omega

theorem maximal (L : E →ₗ[ℂ] ℂ) (hL : L ≠ 0) {S R : Set E} (hS : ZOpen S) (hR : ZOpen R) (hR0 : R.Nonempty) (hH : {v | v ∈ S ∧ L v = 0}.Nonempty)
    (hd : ∀ v ∈ S, L v = 0 → v ∉ R) :
    Irr {v | v ∈ S ∧ L v = 0} ∧ ∀ Z : Set E, Irr Z → Z ⊆ S \ R → {v | v ∈ S ∧ L v = 0} ⊆ Z → Z = {v | v ∈ S ∧ L v = 0} := by
  have hline : ∀ {a b : E}, L a = 0 → L b = 0 → ∀ t : ℂ, L (a + t • (b - a)) = 0 := fun ha hb t => by rw [map_add, map_smul, map_sub, ha, hb]; simp
  obtain ⟨A, hA, rfl⟩ := hS
  obtain ⟨B, hB, rfl⟩ := hR
  -- a function that is not `0` at a point of the kernel is not `0` at a point of the kernel in `S`
  have hdense : ∀ G ∈ PolyFun E, ∀ a : E, a ∈ {v | v ∈ {v | ∃ f ∈ A, f v ≠ 0} ∧ L v = 0} → ∀ v, L v = 0 → G v ≠ 0 → ∃ w ∈ {v | v ∈ {v | ∃ f ∈ A, f v ≠ 0} ∧ L v = 0}, G w ≠ 0 := by
    rintro G hG a ⟨⟨s, hs, ha⟩, ha0⟩ v hv hGv
    obtain ⟨t, h1, h2⟩ := line_ne (hA s hs) hG ha hGv
    exact ⟨_, ⟨⟨s, hs, h1⟩, hline ha0 hv t⟩, h2⟩
  refine ⟨⟨hH, fun f hf g hg hfg => ?_⟩, fun Z hZ hZS hHZ => ?_⟩
  · by_contra hc
    push Not at hc
    obtain ⟨⟨a, ⟨⟨s, hs, ha⟩, ha0⟩, hfa⟩, b, ⟨hbS, hb0⟩, hgb⟩ := hc
    obtain ⟨t, h1, h2⟩ := line_ne ((PolyFun E).mul_mem (hA s hs) hf) hg (a := a) (b := b) (mul_ne_zero ha hfa) hgb
    have h3 := mul_ne_zero_iff.mp h1
    exact mul_ne_zero h3.2 h2 (hfg _ ⟨⟨s, hs, h3.1⟩, hline ha0 hb0 t⟩)
  · obtain ⟨p, F, hF, hFp⟩ := hR0
    obtain ⟨e, he⟩ : ∃ e, L e = 1 := by
      obtain ⟨x, hx⟩ : ∃ x, L x ≠ 0 := by
        by_contra h0; push Not at h0
        exact hL (LinearMap.ext h0)
      exact ⟨(L x)⁻¹ • x, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hx]⟩
    obtain ⟨k, G, hG, h1, v, hv, hGv⟩ := factor L he (hB F hF) hFp
    have hF0 : ∀ z ∈ Z, F z = 0 := fun z hz => by
      by_contra hc
      exact (hZS hz).2 ⟨F, hF, hc⟩
    have h2 := hZ.2 (fun v => L v ^ k) ((PolyFun E).pow_mem (poly_lin L) k) G hG fun z hz => by rw [← h1]; exact hF0 z hz
    refine Set.Subset.antisymm (fun z hz => ⟨(hZS hz).1, ?_⟩) hHZ
    rcases h2 with h2 | h2
    · exact (pow_eq_zero_iff fun hk => by have := h2 z hz; rw [hk, pow_zero] at this; exact one_ne_zero this).mp (h2 z hz)
    · obtain ⟨a, ha⟩ := hH
      obtain ⟨w, hw, hGw⟩ := hdense G hG a ha v hv hGv
      exact absurd (h2 w (hHZ hw)) hGw

end abstract

variable {n : ℕ} {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} {c : W}

/-- the systems of the space `𝒜` -/
def Sy (W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)) (D : ℕ) : Set (HomW W D) := {T | ∀ x : Fin n → ℂ, (∀ i, eval x (T.1 i) = 0) → x = 0}

theorem sy_open [NeZero n] {D : ℕ} : ZOpen (Sy W D) :=
  GSTRONG.open_only_zero (fun i (T : HomW W D) => T.1 i) (fun _ => D) (fun i T => T.2.1 i) fun i => GSTRONG.CP.lin ((LinearMap.proj i).comp (HomW W D).subtype)

/-- **the systems of the hyperplane of an end node are an irreducible component of the set of the systems that are not reduced.** -/
theorem component (hn : 3 ≤ n) (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) (m : ℕ)
    {α : Basis (Fin n) ℝ (EV n)} {s : Fin n → W} (hs : Sys W α s) {a t : Fin n} (hat : a ≠ t) (hleaf : ∀ j, j ≠ a → j ≠ t → ⟪α a, α j⟫ = 0) :
    ∃ Υ : (Fin n → MvPolynomial (Fin n) ℂ) →ₗ[ℂ] ℂ,
      (∀ T : HomW W ((m + 1) * orderOf c + 1), ∃ l : ℂ, (∀ i, eval (oc α a) (T.1 i) = l * oc α a i) ∧ ∀ u, oc α a ⬝ᵥ u = 0 → ∀ i, de (oc α a) u (T.1 i) = (l + Υ T.1) * u i) ∧
      (∃ T : HomW W ((m + 1) * orderOf c + 1), Υ T.1 ≠ 0) ∧
      ZOpen (Sy W ((m + 1) * orderOf c + 1)) ∧ ZOpen (RR W ((m + 1) * orderOf c + 1)) ∧ (RR W ((m + 1) * orderOf c + 1)).Nonempty ∧
      RR W ((m + 1) * orderOf c + 1) ⊆ Sy W ((m + 1) * orderOf c + 1) ∧
      {T | T ∈ Sy W ((m + 1) * orderOf c + 1) ∧ Υ T.1 = 0} ⊆ Sy W ((m + 1) * orderOf c + 1) \ RR W ((m + 1) * orderOf c + 1) ∧
      Irr {T | T ∈ Sy W ((m + 1) * orderOf c + 1) ∧ Υ T.1 = 0} ∧
      ∀ Z : Set (HomW W ((m + 1) * orderOf c + 1)), Irr Z → Z ⊆ Sy W ((m + 1) * orderOf c + 1) \ RR W ((m + 1) * orderOf c + 1) →
        {T | T ∈ Sy W ((m + 1) * orderOf c + 1) ∧ Υ T.1 = 0} ⊆ Z → Z = {T | T ∈ Sy W ((m + 1) * orderOf c + 1) ∧ Υ T.1 = 0} := by
  have : NeZero n := ⟨by omega⟩
  have : Finite W := hW.1
  have hD : 2 ≤ (m + 1) * orderOf c + 1 := by have := Nat.mul_le_mul (show 1 ≤ m + 1 by omega) (orderOf_pos c); omega
  obtain ⟨-, -, Υ, h2, ⟨T1, hT1, -, hΥ1⟩, ⟨T2, hT2, hΥ2⟩, h5⟩ := GapMultiplicity.hyperplane_count hn hW hc m hs hat hleaf
  obtain ⟨hR, hR0⟩ := GSTRONG.unit_RR_open W c m hW hc
  let L : HomW W ((m + 1) * orderOf c + 1) →ₗ[ℂ] ℂ := Υ.comp (HomW W ((m + 1) * orderOf c + 1)).subtype
  have hL : L ≠ 0 := fun h0 => hΥ1 (LinearMap.congr_fun h0 ⟨T1, hT1.hom, hT1.equiv⟩)
  have hd : ∀ T ∈ Sy W ((m + 1) * orderOf c + 1), L T = 0 → T ∉ RR W ((m + 1) * orderOf c + 1) := fun T hT h0 hTR => by
    obtain ⟨hfin, -⟩ := PARKDEGEN.quot_finrank hD T.2.1 hT
    have hCh : PARKSTRONG.Choice W c m T.1 := (PaperP.choice_iff c m T.1).mpr ⟨T.2, hT⟩
    obtain ⟨r, -, hr, h6⟩ := h5 T.1 hCh h0
    have hN : (m + 1) * orderOf c ≠ 0 := by omega
    obtain ⟨h7, -⟩ := h6 _ (Complex.isPrimitiveRoot_exp _ hN)
    have h8 := (h7 (r • oc α a) ⟨0, 1, by rw [pow_zero, one_smul, NewMultiplicity.cM_one, one_mulVec]⟩).2
    have h9 : PARKDEGEN.mult T.1 (r • oc α a) = 1 := (PARKDEGEN.mult_eq_one_iff hr).mpr (((PaperP.mem_RR_iff hW m T).mp hTR).2 _ hr)
    have h10 : 2 ^ 2 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨h6, h7⟩ := maximal L hL sy_open hR hR0 ⟨⟨T2, hT2.hom, hT2.equiv⟩, hT2.zero, hΥ2⟩ hd
  exact ⟨Υ, fun T => h2 T.1 T.2, ⟨⟨T1, hT1.hom, hT1.equiv⟩, hΥ1⟩, sy_open, hR, hR0, fun T hT => hT.1, fun T hT => ⟨hT.1, hd T hT.1 hT.2⟩, h6, h7⟩

end StrongParking.GapComponent
