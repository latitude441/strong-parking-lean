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
# Theorem 11.1

This file proves Theorem 11.1 by the proof that the paper prints, except for the steps named under THE LEAN PROOF. The paper prints two proofs of (3) and (4); here is the one with the theorem of Bezout, and the first one, with Proposition 11.7, is `GapSieve.counts_all` in `Remarks/CountsForAllRoots.lean`. The statement is the one of `Statements.lean`. The file does not use the other proof of
Theorem 11.1 in the library; it uses library theorems for other statements.

=== NOTATION
V = ℂ^n. W ⊂ GL_n(ℂ) is a finite irreducible reflection group with the degrees d_1 <= .. <= d_n and the codegrees d*_i. (D) says that
d_i + d*_i = h for all i, h = d_n. f_1, .., f_n are basic invariants, π = (f_1, .., f_n) is the orbit map, J its Jacobian matrix, and
ξ_i are the basic equivariant fields. s is a point of ℂ^n and e_n the last unit vector. U(s) and E(x) are the matrices of Lemma 4.6 with
J(x) E(x) = U(π(x)). The roots of s are the zeros t of det(U(s) + t), with the multiplicity m_t. λ*s = (λ^{d_i} s_i)_i. ℓ is the
reflection length. A system of degree D is an equivariant map T : V -> V whose coordinates are homogeneous of degree D and which has
only the zero 0; V^T is the set of its fixed points, and T is reduced if all fixed points are simple. Park_c(k) is the set of the pairs
(u W_{Fix(v_0)}; v_0, .., v_k) with v_0 .. v_k = c and Σ ℓ(v_i) = ℓ(c), and g is its rotation. All numbers of statements and formulas
are the numbers of the paper "The Strong Parking Conjecture for reflection groups".

=== HAND PROOF
A_m(s) = (-1)^{m+1} U(s)^m e_n = A[t^m](s). NC^(k) is the set of the (v_0, .., v_k) with the product c and Σ ℓ(v_i) = n, and
Cat^(k)(q) = Π_i (1 - q^{kh+d_i})/(1 - q^{d_i}).

A field automorphism that carries the regular eigenvalue of c to ζ^{-1}, ζ = e^{2πi/h}, preserves degrees, codegrees,
lengths and products. So it preserves the tuples and both rotations, for every k, and by Lemma 4.4 we may assume (4.6).

(1). By Proposition 11.2 there is a bijection from the zeros of A_{k+1} - A_0 onto NC^(k). By
Proposition 5.6(2) there are N_k zeros.

(2). By (5.6) the coordinates F_i of A_{k+1} have the weights D_i = kh + d_i, for the variables s_i of the weights d_i. By
Proposition 5.6(1) their only common zero is 0. So they are a homogeneous system of parameters and a regular sequence, and
ℂ[s]/(F_1, .., F_n) has finite dimension and the Hilbert series Π (1 - q^{D_i})/(1 - q^{d_i}) = Cat^(k)(q). So
Cat^(k)(q) is a polynomial with coefficients that are dimensions.

(3) and (4), the space to count on. In (3) put a = 1, λ = ω^j; in (4) put a = 0, λ = η^j. By Proposition 11.2 the power of
the rotation corresponds to s -> λ*s = (λ^{d_i} s_i)_i on the zeros of A = A_{k+1} - A_a; the choice of the primitive root does
not matter, because λ generates the same group as the corresponding power of the standard root. So we count the zeros of A
in E = {s : λ*s = s} = ℂ^I with I = {i : λ^{d_i} = 1}. Put I* = {i : λ^{D_i} = 1}. In (3) λ^{kh} = 1 and I* = I. In (4)
kh + d_i = (k + 1)h - d*_i by (D), so λ^{D_i} = λ^{-d*_i} and I* = {i : λ^{d*_i} = 1}. Since λ^{(k+1-a)h} = 1, both A_{k+1} and
A_a map E into ℂ^{I*}. The order of zero of Cat^(k)(q) at q = λ is |I*| - |I|, and by (2) it is not negative.

Spectral cancellation. Claim: if A has a zero in E, then |I*| = |I| and
Π_{i not in I*} (1 - λ^{D_i}) = Π_{i not in I} (1 - λ^{d_i}).
In (3) this holds factor by factor. In (4) let s = π(x) be such a zero. By Proposition 5.6(1) each root t of s has
t^{k+1} = 1, so no root is 0 and x lies on no mirror. As π(λ x) = λ*s = s, there is w in W with w x = λ x. The fields ξ_i are
equivariant and homogeneous of degree d*_i + 1, so w ξ_i(x) = λ^{d*_i + 1} ξ_i(x). The chain rule for f_i(w y) = f_i(y) gives
J(x) w = diag(λ^{1-d_i}) J(x). By Lemma 4.1 the ξ_i(x) are a basis and J(x) is invertible. So the eigenvalues of w are the
λ^{d*_i + 1}, and they are also the λ^{1-d_i}. Hence the multisets (λ^{-d*_i}) and (λ^{d_i}) are equal. Counting the entries 1, and
multiplying 1 - μ over the other entries μ, gives the claim.

The count. If |I*| > |I|, there is no zero in E by the claim, and Cat^(k)(λ) = 0. If |I*| = |I|, the restriction of A is a map
ℂ^I -> ℂ^{I*} between spaces of the same dimension. The leading parts of its coordinates are the F_i on E, i in I*, of the
weights D_i, since A_a has smaller weights. They have only the common zero 0, because the other F_i vanish on E. At each zero
the differential of A is injective by Proposition 5.6(2), because t^{k+1} - t^a has different zeros. So by Lemma 5.5 the
number of zeros is Π_{i in I*} (kh + d_i) / Π_{i in I} d_i > 0. So there is a zero and the claim holds. In Cat^(k)(q) the
vanishing factors give in the limit q -> λ just this quotient, because the derivative of 1 - q^b at λ is -b/λ if λ^b = 1; the
other factors cancel by the claim. So the number of zeros is Cat^(k)(λ). In (3) I is the set of the i such that kh divides
j d_i, and the other factors are equal to 1, which gives the product.

=== THE LEAN PROOF
(2) is `gradedSeries`, `parameters`, `uniqueCat` and `csp_two_short`. The limit at λ is `lead`, `one_factor`, `all_factors`,
`quotient_value`. The claim is `spectrum`. The count is `line_deriv`, `fixed_count`, `fixed_value`. `sameFixed` compares the
primitive roots.
- To count on E with the weighted Bézout theorem on ℂ^n, the Lean proof adds the equations s_i = 0 for i not in I. Their
  weights d_i cancel in the quotient.
- (1) is also the case j = 0 of the count.

=== FIDELITY
The printed statement:
**(1)** For $k \ge 0$ the set $\mathrm{NC}^{(k)}$ has $N_k = \prod_{i=1}^n \dfrac{kh+d_i}{d_i}$ elements.

**(2)** For $k \ge 0$ the function $\mathrm{Cat}^{(k)}(q)$ is a polynomial in $q$ with non-negative integer coefficients.

**(3)** Let $k \ge 1$, and let $\omega$ be a primitive root of unity of order $kh$. For $j \in \mathbb Z$ the map $g^j$ fixes exactly $\mathrm{Cat}^{(k)}(\omega^j)$ elements of $\mathrm{NC}^{(k)}$. This is the product of the numbers $(kh+d_i)/d_i$ over the $i$ such that $kh$ divides $jd_i$.

**(4)** Let $k \ge 0$, and let $\eta$ be a primitive root of unity of order $(k+1)h$. For $j \in \mathbb Z$ the map $\hat g^j$ fixes exactly $\mathrm{Cat}^{(k)}(\eta^j)$ elements of $\mathrm{NC}^{(k)}$.

The Lean statements in words (these are the words of the list in `Statements.lean`, and names of lemmas in them refer to that list):
* csp_one_short : Let W and h be as in roots_main (with the duality), d a list of the degrees of W, c in W an element that has, for some primitive h-th root of unity, an eigenvector that no reflection fixes, and k a natural number (k = 0 is allowed). Then the number of the tuples (v_0..v_k) of elements of W with product c and reflection length sum n is prod_i (kh + d_i)/d_i, as rational numbers.
  It has the type of the theorem csp_one of the file `Statements.lean`; the last lines of this file check this.
* csp_two_short : Let W and h be as in roots_main (with the duality), d a list of the degrees of W and k a natural number (k = 0 is allowed). Then there is exactly one polynomial P with coefficients in the natural numbers with P prod_i (1 - q^{d_i}) = prod_i (1 - q^{kh+d_i}) in Z[q].
  It has the type of the theorem csp_two of the file `Statements.lean`; the last lines of this file check this.
* csp_three_short : Let W, h, d and c be as in csp_one, m a natural number, k = m + 1, w0 a primitive root of unity of order kh, P a polynomial over the natural numbers with P prod_i (1 - q^{d_i}) = prod_i (1 - q^{kh+d_i}) in Z[q], and j an integer. Then the number of the tuples in NC(c, k) that g^j fixes, g the rotation of the tuples (v_0..v_k) -> (b v_0 b^{-1}, b, v_1..v_{k-1}), b = c v_k c^{-1}, is P(w0^j), and it is also the product over the indices i with kh | j d_i of (kh + d_i)/d_i, as rational numbers.
  It has the type of the theorem csp_three of the file `Statements.lean`; the last lines of this file check this.
* csp_four_short : Let W, h, d and c be as in csp_one, k a natural number (k = 0 is allowed), eta a primitive root of unity of order (k+1)h, P as in csp_three for this k, and j an integer. Then the number of the tuples in NC(c, k) that H^j fixes, H : (v_0..v_k) -> (c v_k c^{-1}, v_0..v_{k-1}), is P(eta^j).
  It has the type of the theorem csp_four of the file `Statements.lean`; the last lines of this file check this.

Differences between the Lean statements and the printed statement:
- One Lean theorem for each of the four parts.
- `Sieve.IsCat` is the equation of `Cat^(k)(q)` without denominators.
No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
-/

set_option linter.deprecated false

namespace ShortProofs.S11_1

noncomputable section

open MvPolynomial Module Matrix
open ComplexParking
open Sieve
open NCL NCL.CRG
open WellGen (IsRegEl)
open HS (Bn H Rey Hsop J)

set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

-- Keep the dimensions and the cutoff in the Hilbert series calculation.
private theorem gradedSeries {A : Submodule ℂ (Bn n)} {ρ : Bn n →ₗ[ℂ] Bn n}
    (hA : Rey A ρ) {ε : Fin n → Bn n} {w : Fin n → ℕ} (hε : Hsop A ε w)
    (hgen : ∀ d, 0 < d → A ⊓ H n d ≤ J A ε n)
    {θ : Fin n → Bn n} {D : Fin n → ℕ} (hθ : Hsop A θ D) :
    ∃ M : ℕ, (∀ d, M ≤ d → A ⊓ H n d ≤ J A θ n) ∧
      (∑ d ∈ Finset.range M, Polynomial.monomial d
        (finrank ℂ ↥(A ⊓ H n d) - finrank ℂ ↥(J A θ n ⊓ H n d))).map
          (Nat.castRingHom ℤ) * ∏ i, (1 - Polynomial.X ^ w i) =
            ∏ i, (1 - Polynomial.X ^ D i) := by
  classical
  have h1 : HS.HH A ε n = 1 := by
    ext d
    rw [HS.HH, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    split_ifs with hd
    · subst hd
      have h2 : J A ε n ⊓ H n 0 = ⊥ := by
        rw [eq_bot_iff]
        rintro f ⟨hf1, hf2⟩
        have h3 := HS.cc0 hA hε n (HS.J_le_I hA hε n hf1)
        have h4 := HS.comp_H (d := 0) hf2
        rw [ite_eq_left rfl, homogeneousComponent_zero, ← constantCoeff_eq, h3, C_0] at h4
        rw [← h4]; exact Submodule.zero_mem _
      have h3 : A ⊓ H n 0 = Submodule.span ℂ {(1 : Bn n)} := by
        apply le_antisymm
        · rintro f ⟨_, hf2⟩
          have h4 := HS.comp_H (d := 0) hf2
          rw [ite_eq_left rfl, homogeneousComponent_zero] at h4
          rw [Submodule.mem_span_singleton]
          exact ⟨f.coeff 0, by rw [← C_mul', mul_one, h4]⟩
        · rw [Submodule.span_singleton_le_iff_mem]; exact ⟨hA.one, isHomogeneous_one _ _⟩
      rw [h2, h3, finrank_bot, finrank_span_singleton one_ne_zero]; simp
    · have h2 : J A ε n ⊓ H n d = A ⊓ H n d := le_antisymm (inf_le_inf_right _ (HS.J_le_A hA hε n)) (le_inf (hgen d (Nat.pos_of_ne_zero hd)) inf_le_right)
      rw [h2, sub_self]
  have h2 := HS.HH_all hA hε
  have h3 := HS.HH_all hA hθ
  rw [h1] at h2
  have h4 : HS.HH A θ n * ∏ i, (1 - PowerSeries.X ^ w i) = ∏ i, (1 - PowerSeries.X ^ D i) := by
    rw [h3, mul_assoc, mul_comm (PowerSeries.mk _), ← h2, mul_one]
  obtain ⟨M, hM⟩ := HS.high hθ.zero
  have hle : ∀ d, J A θ n ⊓ H n d ≤ A ⊓ H n d := fun d => inf_le_inf_right _ (HS.J_le_A hA hθ n)
  have hhigh : ∀ d, M ≤ d → A ⊓ H n d ≤ J A θ n := fun d hd f hf => HS.I_to_J hA hθ n (hM d hd f hf.2) hf.1
  let t : ℕ → ℕ := fun d => Module.finrank ℂ ↥(A ⊓ H n d) - Module.finrank ℂ ↥(J A θ n ⊓ H n d)
  have ht : ∀ d, ((t d : ℕ) : ℤ) = (Module.finrank ℂ ↥(A ⊓ H n d) : ℤ) - Module.finrank ℂ ↥(J A θ n ⊓ H n d) := fun d => Nat.cast_sub (Submodule.finrank_mono (hle d))
  let P : Polynomial ℕ := ∑ d ∈ Finset.range M, Polynomial.monomial d (t d)
  have hP : ((P.map (Nat.castRingHom ℤ) : Polynomial ℤ) : PowerSeries ℤ) = HS.HH A θ n := by
    ext d
    rw [Polynomial.coeff_coe, HS.HH, PowerSeries.coeff_mk, ← ht, Polynomial.coeff_map]
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hd
    · rfl
    · have h5 : J A θ n ⊓ H n d = A ⊓ H n d := le_antisymm (hle d) (le_inf (hhigh d (by simpa using hd)) inf_le_right)
      have : t d = 0 := by simp only [t]; rw [h5, Nat.sub_self]
      rw [this]; rfl
  refine ⟨M, hhigh, Polynomial.coe_injective ℤ ?_⟩
  have hc : ∀ u : Fin n → ℕ, ((∏ i, (1 - Polynomial.X ^ u i) : Polynomial ℤ) : PowerSeries ℤ) = ∏ i, (1 - PowerSeries.X ^ u i) := fun u => by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_sub, map_one, map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  change ((P.map (Nat.castRingHom ℤ) * ∏ i, (1 - Polynomial.X ^ w i) : Polynomial ℤ) : PowerSeries ℤ) = ((∏ i, (1 - Polynomial.X ^ D i) : Polynomial ℤ) : PowerSeries ℤ)
  rw [Polynomial.coe_mul, hP, hc, hc, h4]


-- The concrete model of the weighted polynomial ring.
private def invSpace (W : Subgroup (GL (Fin n) ℂ)) : Submodule ℂ (Bn n) :=
    { carrier := {p | IsInv W p}
      add_mem' := fun ha hb => IsInv.add ha hb
      zero_mem' := IsInv.zero
      smul_mem' := fun c p hp => by rw [Set.mem_ofPred_eq, smul_eq_C_mul]; exact IsInv.mul (IsInv.C c) hp }

private theorem parameters [Fintype W] (D : CDat (Fin n) W)
    (hR : ∀ w, D.R w = mat w) (k : ℕ) :
    Rey (invSpace W) (avg (W := W)) ∧
    (∀ g : Bn n, aeval D.p g ∈ invSpace W) ∧
    Hsop (invSpace W) D.p D.d ∧
    Hsop (invSpace W) (fun i => aeval D.p (D.Gp k i)) (fun i => k * D.h + D.d i) ∧
    ∀ d, 0 < d → invSpace W ⊓ H n d ≤ J (invSpace W) D.p n := by
  classical
  let A := invSpace W
  have hA : Rey A (avg (W := W)) := {
    one := by have := IsInv.C (W := W) (n := n) 1; rwa [C_1] at this
    mul := fun ha hb => IsInv.mul ha hb
    comp := fun hf d => IsInv.comp hf d
    rA := fun f => avg_isInv f
    rid := fun hf => avg_of hf
    rmul := fun ha b => avg_mul ha b }
  have hinv : ∀ g : MvPolynomial (Fin n) ℂ, IsInv W (aeval D.p g) := fun g w x => by
    rw [eval_aeval, eval_aeval]
    have h1 : (fun i => eval (mat w *ᵥ x) (D.p i)) = fun i => eval x (D.p i) := by
      have := D.P_act w x
      rw [Rp.act_apply, hR] at this; exact this
    rw [h1]
  have hε : Hsop A D.p D.d := {
    hom := D.hom
    pos := fun i => by have := D.d_ge i; omega
    mem := fun i => by have := hinv (X i); rwa [aeval_X] at this
    zero := fun z hz => D.P_eq_zero (funext hz) }
  have hθ : Hsop A (fun i => aeval D.p (D.Gp k i)) (fun i => k * D.h + D.d i) := {
    hom := fun i => hom_of_eval fun x => by
      rw [eval_aeval, eval_aeval]
      have h1 := D.Gp_sc k two_ne_zero (D.P x) i
      rw [← D.P_smul] at h1; exact h1
    pos := fun i => by have := D.d_ge i; omega
    mem := fun i => hinv _
    zero := fun z hz => D.P_eq_zero (D.Gp_zero k fun i => by have := hz i; rwa [eval_aeval] at this) }
  refine ⟨hA, hinv, hε, hθ, ?_⟩
  intro d hd
  rintro p ⟨hp, hpd⟩
  change IsInv W p at hp
  obtain ⟨g, hg⟩ := D.gen p (fun w x => by have := hp w x; rw [← hR] at this; exact this)
  refine HS.I_to_J hA hε n ?_ hp
  -- `p = g(p_1, ..., p_n)` without constant term
  have h2 : constantCoeff g = 0 := by
    have h3 : eval 0 p = 0 := by
      have h4 := NCL.Dat.hom_eval hpd 0 (0 : Fin n → ℂ)
      rwa [zero_smul, zero_pow hd.ne', zero_mul] at h4
    rw [hg, eval_aeval] at h3
    have h5 : (fun i => eval (0 : Fin n → ℂ) (D.p i)) = 0 := D.P_zero
    rw [h5] at h3
    rw [← h3, constantCoeff_eq]; simp [constantCoeff_eq]
  rw [hg]
  have h6 : g ∈ HS.m0 n := HS.mem_m0.mpr h2
  have h7 : HS.m0 n ≤ (HS.I D.p n).comap (aeval D.p : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom := by
    apply HS.m0_le
    intro j
    change aeval D.p (X j) ∈ HS.I D.p n
    rw [aeval_X]; exact Ideal.subset_span ⟨j, j.2, rfl⟩
  exact h7 h6

private theorem uniqueCat {d : Fin n → ℕ} (hd : ∀ i, 0 < d i) {h k : ℕ}
    {P Q : Polynomial ℕ} (hp : IsCat d h k P) (hq : IsCat d h k Q) : P = Q := by
  have hn : (∏ i, (1 - Polynomial.X ^ d i) : Polynomial ℤ) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ hi => ?_
    have he := congrArg (Polynomial.eval 0) hi
    rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
      zero_pow (hd i).ne', sub_zero, Polynomial.eval_zero] at he
    exact one_ne_zero he
  exact Polynomial.map_injective _ Nat.cast_injective (mul_right_cancel₀ hn (hp.trans hq.symm))

private theorem powCondition {N : ℕ} {a : ℂ} (ha : IsPrimitiveRoot a N) (j : ℤ) (d : ℕ) :
    (a ^ j) ^ d = 1 ↔ (N : ℤ) ∣ j * d := by
  rw [← ha.zpow_eq_one_iff_dvd, ← zpow_natCast, ← _root_.zpow_mul]

private theorem periodPow {N : ℕ} {a : ℂ} (ha : IsPrimitiveRoot a N) (j : ℤ) :
    (a ^ j) ^ N = 1 :=
  (powCondition ha j N).mpr (dvd_mul_left _ _)

-- Primitive generators give the same fixed points, coordinate by coordinate.
private theorem sameFixed [Fintype W] (D : CDat (Fin n) W) {N : ℕ} {a b : ℂ}
    (ha : IsPrimitiveRoot a N) (hb : IsPrimitiveRoot b N) (j : ℤ) (z : Fin n → ℂ) :
    D.sc (a ^ j) z = z ↔ D.sc (b ^ j) z = z := by
  rw [funext_iff, funext_iff]
  apply forall_congr'
  intro i
  change (a ^ j) ^ D.d i * z i = z i ↔ (b ^ j) ^ D.d i * z i = z i
  by_cases hi : z i = 0
  · simp [hi]
  have he : ∀ x : ℂ, x * z i = z i ↔ x = 1 := fun x =>
    ⟨fun h => mul_right_cancel₀ hi (h.trans (one_mul _).symm), fun h => by rw [h, one_mul]⟩
  rw [he, he, powCondition ha, powCondition hb]


/-! ### The value at a root of unity -/

/-- `1 - q^a` at `l`: the number `1 - l^a`, or the derivative `-a/l` if `l^a = 1`. -/
private def lead (l : ℂ) (a : ℕ) : ℂ := if l ^ a = 1 then -(a / l) else 1 - l ^ a

private theorem lead_ne {l : ℂ} (hl : l ≠ 0) {a : ℕ} (ha : 0 < a) : lead l a ≠ 0 := by
  unfold lead
  split_ifs with h
  · exact neg_ne_zero.mpr (div_ne_zero (by exact_mod_cast ha.ne') hl)
  · exact sub_ne_zero.mpr (Ne.symm h)

/-- One factor, with its linear factor `q - l` split off. -/
private theorem one_factor {l : ℂ} (a : ℕ) :
    ∃ r : Polynomial ℂ, 1 - Polynomial.X ^ a = (if l ^ a = 1 then Polynomial.X - Polynomial.C l else 1) * r ∧
      r.eval l = lead l a := by
  by_cases h : l ^ a = 1
  · obtain ⟨r, hr⟩ : Polynomial.X - Polynomial.C l ∣ (1 - Polynomial.X ^ a : Polynomial ℂ) := by
      rw [Polynomial.dvd_iff_isRoot]
      simp [h]
    refine ⟨r, by rw [if_pos h, hr], ?_⟩
    have e := congrArg (fun p => (Polynomial.derivative p).eval l) hr
    simp only [Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X_pow,
      Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.derivative_C, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero, zero_sub, sub_zero, one_mul] at e
    rw [← e, lead, if_pos h]
    rcases a with _ | a
    · simp
    · have h' : l ^ a = l⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact h)
      rw [Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, Nat.add_sub_cancel, h', div_eq_mul_inv]
  · exact ⟨1 - Polynomial.X ^ a, by rw [if_neg h, one_mul], by simp [lead, h]⟩

/-- The order of a product of the factors at `l`, and its leading coefficient. -/
private theorem all_factors {l : ℂ} (a : Fin n → ℕ) :
    ∃ R : Polynomial ℂ, ∏ i, (1 - Polynomial.X ^ a i) =
      (Polynomial.X - Polynomial.C l) ^ (Finset.univ.filter fun i => l ^ a i = 1).card * R ∧
      R.eval l = ∏ i, lead l (a i) := by
  choose r hr he using fun i => one_factor (a i)
  refine ⟨∏ i, r i, ?_, ?_⟩
  · rw [Finset.prod_congr rfl fun i _ => hr i, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one,
      mul_one, Finset.prod_const]
  · rw [Polynomial.eval_prod]
    exact Finset.prod_congr rfl fun i _ => he i

/-- The value of the quotient at `l` in terms of the orders of the two products. -/
private theorem quotient_value {l : ℂ} (hl : l ≠ 0) {a b : Fin n → ℕ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    {P : Polynomial ℂ} (hP : P * ∏ i, (1 - Polynomial.X ^ a i) = ∏ i, (1 - Polynomial.X ^ b i)) :
    (Finset.univ.filter fun i => l ^ a i = 1).card ≤ (Finset.univ.filter fun i => l ^ b i = 1).card ∧
    ((Finset.univ.filter fun i => l ^ a i = 1).card < (Finset.univ.filter fun i => l ^ b i = 1).card → P.eval l = 0) ∧
    ((Finset.univ.filter fun i => l ^ a i = 1).card = (Finset.univ.filter fun i => l ^ b i = 1).card →
      P.eval l * ∏ i, lead l (a i) = ∏ i, lead l (b i)) := by
  obtain ⟨R, hR, eR⟩ := all_factors a
  obtain ⟨S, hS, eS⟩ := all_factors b
  set r := (Finset.univ.filter fun i => l ^ a i = 1).card
  set s := (Finset.univ.filter fun i => l ^ b i = 1).card
  have R0 : R.eval l ≠ 0 := by rw [eR]; exact Finset.prod_ne_zero_iff.mpr fun i _ => lead_ne hl (ha i)
  have S0 : S.eval l ≠ 0 := by rw [eS]; exact Finset.prod_ne_zero_iff.mpr fun i _ => lead_ne hl (hb i)
  have hx (m : ℕ) : (Polynomial.X - Polynomial.C l) ^ m ≠ 0 := pow_ne_zero _ (Polynomial.X_sub_C_ne_zero l)
  have h0 (m : ℕ) (hm : 0 < m) : ((Polynomial.X - Polynomial.C l) ^ m).eval l = 0 := by
    simp [hm.ne']
  rw [hR, hS] at hP
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · by_contra! h
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt h
    have e : P * (Polynomial.X - Polynomial.C l) ^ (m + 1) * R = S := by
      apply mul_left_cancel₀ (hx s)
      rw [← hP, hm, show s + m + 1 = s + (m + 1) by ring, pow_add]
      ring
    have e' := congrArg (Polynomial.eval l) e
    rw [Polynomial.eval_mul, Polynomial.eval_mul, h0 _ (Nat.succ_pos m), mul_zero, zero_mul] at e'
    exact S0 e'.symm
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt h
    have e : P * R = (Polynomial.X - Polynomial.C l) ^ (m + 1) * S := by
      apply mul_left_cancel₀ (hx r)
      rw [mul_left_comm, hP, hm, show r + m + 1 = r + (m + 1) by ring, pow_add]
      ring
    have e' := congrArg (Polynomial.eval l) e
    rw [Polynomial.eval_mul, Polynomial.eval_mul, h0 _ (Nat.succ_pos m), zero_mul] at e'
    exact (mul_eq_zero.mp e').resolve_right R0
  · have e : P * R = S := by
      apply mul_left_cancel₀ (hx r)
      rw [mul_left_comm, hP, h]
    rw [← eR, ← eS, ← e, Polynomial.eval_mul]

/-! ### Fixed coordinates and the count by weighted Bezout -/

/-- The derivative along a line on which the polynomial is zero. -/
private theorem line_deriv (p : Bn n) (z u : Fin n → ℂ) (h : ∀ s : ℂ, eval (z + s • u) p = 0) :
    ∑ j, eval z (pderiv j p) * u j = 0 := by
  have h1 : HasDerivAt (fun s : ℂ => z + s • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const u).const_add z
  have h2 := (NCL.hasStrictFDerivAt_eval p (z + (0 : ℂ) • u)).hasFDerivAt.comp_hasDerivAt (0 : ℂ) h1
  have h3 : HasDerivAt (fun s : ℂ => eval (z + s • u) p) 0 0 := by
    simp only [h]
    exact hasDerivAt_const _ _
  have h4 := h2.unique h3
  rw [zero_smul, add_zero] at h4
  simpa [ContinuousLinearMap.sum_apply, NCL.Dat.grad] using h4

/-- The number of the zeros of `A_{k+1} - A_a` in the fixed space of `l`, if the space and its image
have the same number of coordinates. The space is cut out by the equations `s_i = 0`, `l^(d_i) ≠ 1`. -/
private theorem fixed_count [Fintype W] (D : CDat (Fin n) W) (M : ℕ) (L : Fin n → Bn n) {l : ℂ} (hl : l ≠ 0)
    (low : ∀ i, ∀ m ∈ (L i).support, WBez.wt D.d m < M * D.h + D.d i)
    (scale : ∀ i z, eval (D.sc l z) (L i) = l ^ (M * D.h + D.d i) * eval z (L i))
    (simple : ∀ z : Fin n → ℂ, (∀ i, eval z (D.Gp M i) = eval z (L i)) →
      ∀ u : Fin n → ℂ, (∀ t, ∑ j, eval z (pderiv j (D.Gp M t - L t)) * u j = 0) → u = 0)
    (card : (Finset.univ.filter fun i => l ^ D.d i = 1).card =
      (Finset.univ.filter fun i => l ^ (M * D.h + D.d i) = 1).card) :
    {z | (∀ i, eval z (D.Gp M i) = eval z (L i)) ∧ D.sc l z = z}.ncard *
      ∏ i with l ^ D.d i = 1, D.d i = ∏ i with l ^ (M * D.h + D.d i) = 1, (M * D.h + D.d i) := by
  classical
  have dpos (i : Fin n) : 0 < D.d i := by have := D.d_ge i; omega
  -- the fixed space
  have fix (z : Fin n → ℂ) : D.sc l z = z ↔ ∀ i, l ^ D.d i ≠ 1 → z i = 0 := by
    rw [funext_iff]
    refine forall_congr' fun i => ?_
    change l ^ D.d i * z i = z i ↔ _
    constructor
    · intro h hi
      have : (l ^ D.d i - 1) * z i = 0 := by linear_combination h
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hi)
    · intro h
      by_cases hi : l ^ D.d i = 1
      · rw [hi, one_mul]
      · rw [h hi, mul_zero]
  -- the other coordinates of both fields are zero on it
  have off {p : Bn n} {i : Fin n} (hi : l ^ (M * D.h + D.d i) ≠ 1)
      (hp : ∀ z, eval (D.sc l z) p = l ^ (M * D.h + D.d i) * eval z p) {z : Fin n → ℂ} (hz : D.sc l z = z) :
      eval z p = 0 := by
    have h := hp z
    rw [hz] at h
    have : (l ^ (M * D.h + D.d i) - 1) * eval z p = 0 := by linear_combination -h
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hi)
  have offG {i : Fin n} (hi : l ^ (M * D.h + D.d i) ≠ 1) {z : Fin n → ℂ} (hz : D.sc l z = z) :=
    off hi (fun z => D.Gp_sc M hl z i) hz
  have offL {i : Fin n} (hi : l ^ (M * D.h + D.d i) ≠ 1) {z : Fin n → ℂ} (hz : D.sc l z = z) :=
    off hi (scale i) hz
  -- a permutation of the coordinates that carries the first set to the second
  obtain ⟨τ, hτ⟩ : ∃ τ : Equiv.Perm (Fin n), ∀ i, l ^ D.d i = 1 ↔ l ^ (M * D.h + D.d (τ i)) = 1 := by
    have e : {i // l ^ D.d i = 1} ≃ {i // l ^ (M * D.h + D.d i) = 1} :=
      Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, card])
    exact ⟨e.extendSubtype, fun i => ⟨fun h => e.extendSubtype_mem i h, fun h => by
      by_contra hi
      exact e.extendSubtype_not_mem i hi h⟩⟩
  have onto {i : Fin n} (hi : l ^ (M * D.h + D.d i) = 1) : ∃ j, l ^ D.d j = 1 ∧ τ j = i :=
    ⟨τ.symm i, (hτ _).mpr (by rwa [τ.apply_symm_apply]), τ.apply_symm_apply i⟩
  let T (i : Fin n) : Bn n := if l ^ D.d i = 1 then D.Gp M (τ i) else X i
  let R (i : Fin n) : Bn n := if l ^ D.d i = 1 then L (τ i) else 0
  let E (i : Fin n) : ℕ := if l ^ D.d i = 1 then M * D.h + D.d (τ i) else D.d i
  have T1 {i} (hi : l ^ D.d i = 1) : T i = D.Gp M (τ i) := if_pos hi
  have T0 {i} (hi : l ^ D.d i ≠ 1) : T i = X i := if_neg hi
  have R1 {i} (hi : l ^ D.d i = 1) : R i = L (τ i) := if_pos hi
  have R0 {i} (hi : l ^ D.d i ≠ 1) : R i = 0 := if_neg hi
  have zeros (z : Fin n → ℂ) : (∀ i, eval z (T i) = eval z (R i)) ↔
      (∀ i, eval z (D.Gp M i) = eval z (L i)) ∧ D.sc l z = z := by
    constructor
    · intro h
      have hz : D.sc l z = z := (fix z).mpr fun i hi => by
        have := h i
        rwa [T0 hi, R0 hi, eval_X, map_zero] at this
      refine ⟨fun i => ?_, hz⟩
      by_cases hi : l ^ (M * D.h + D.d i) = 1
      · obtain ⟨j, hj, rfl⟩ := onto hi
        have := h j
        rwa [T1 hj, R1 hj] at this
      · rw [offG hi hz, offL hi hz]
    · rintro ⟨h, hz⟩ i
      by_cases hi : l ^ D.d i = 1
      · rw [T1 hi, R1 hi, h]
      · rw [T0 hi, R0 hi, eval_X, map_zero, (fix z).mp hz i hi]
  have bez := (WBez.wbez (d := D.d) (e := E) dpos (fun i => by
      have := dpos i
      have := dpos (τ i)
      simp only [E]
      split_ifs <;> omega) T R
    (fun i m hm => by
      by_cases hi : l ^ D.d i = 1
      · rw [T1 hi] at hm
        simp only [E, if_pos hi]
        exact D.Gp_wt M _ m hm
      · rw [T0 hi, support_X, Finset.mem_singleton] at hm
        subst hm
        simp [E, if_neg hi, WBez.wt, Finsupp.single_apply])
    (fun i m hm => by
      by_cases hi : l ^ D.d i = 1
      · rw [R1 hi] at hm
        simp only [E, if_pos hi]
        exact low _ m hm
      · rw [R0 hi, support_zero] at hm
        simp at hm)
    (fun z h => by
      have hz : D.sc l z = z := (fix z).mpr fun i hi => by
        have := h i
        rwa [T0 hi, eval_X] at this
      refine D.Gp_zero M fun i => ?_
      by_cases hi : l ^ (M * D.h + D.d i) = 1
      · obtain ⟨j, hj, rfl⟩ := onto hi
        have := h j
        rwa [T1 hj] at this
      · exact offG hi hz)
    (fun z h u hu => by
      obtain ⟨h1, hz⟩ := (zeros z).mp h
      have hf : D.sc l u = u := (fix u).mpr fun i hi => by
        have := hu i
        rw [T0 hi, R0 hi, sub_zero] at this
        simpa [pderiv_X, Pi.single_apply, apply_ite] using this
      refine simple z h1 u fun i => ?_
      by_cases hi : l ^ (M * D.h + D.d i) = 1
      · obtain ⟨j, hj, rfl⟩ := onto hi
        have := hu j
        rwa [T1 hj, R1 hj] at this
      · refine line_deriv _ z u fun s => ?_
        have hs : D.sc l (z + s • u) = z + s • u := (fix _).mpr fun i hi => by
          simp [(fix z).mp hz i hi, (fix u).mp hf i hi]
        rw [map_sub, offG hi hs, offL hi hs, sub_self])).2
  simp only [zeros] at bez
  -- the weights of the added equations cancel
  have hE : ∏ i, E i = (∏ i with l ^ (M * D.h + D.d i) = 1, (M * D.h + D.d i)) *
      ∏ i with ¬ l ^ D.d i = 1, D.d i := by
    rw [Finset.prod_ite]
    congr 1
    refine Finset.prod_equiv τ (fun i => ?_) fun i _ => rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hτ i
  rw [hE, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => l ^ D.d i = 1), ← mul_assoc] at bez
  exact Nat.eq_of_mul_eq_mul_right (Finset.prod_pos fun i _ => dpos i) bez

/-- The value of the polynomial is the number of the fixed zeros, if a fixed zero implies the
spectral cancellation. -/
private theorem fixed_value [Fintype W] (D : CDat (Fin n) W) (M : ℕ) (L : Fin n → Bn n) {l : ℂ} (hl : l ≠ 0)
    (low : ∀ i, ∀ m ∈ (L i).support, WBez.wt D.d m < M * D.h + D.d i)
    (scale : ∀ i z, eval (D.sc l z) (L i) = l ^ (M * D.h + D.d i) * eval z (L i))
    (simple : ∀ z : Fin n → ℂ, (∀ i, eval z (D.Gp M i) = eval z (L i)) →
      ∀ u : Fin n → ℂ, (∀ t, ∑ j, eval z (pderiv j (D.Gp M t - L t)) * u j = 0) → u = 0)
    (cancel : ∀ z, (∀ i, eval z (D.Gp M i) = eval z (L i)) → D.sc l z = z →
      Finset.univ.val.map (fun i => l ^ D.d i) = Finset.univ.val.map (fun i => l ^ (M * D.h + D.d i)))
    {P : Polynomial ℕ} (hP : IsCat D.d D.h M P) :
    ({z | (∀ i, eval z (D.Gp M i) = eval z (L i)) ∧ D.sc l z = z}.ncard : ℂ) =
      P.eval₂ (Nat.castRingHom ℂ) l := by
  classical
  have dpos (i : Fin n) : 0 < D.d i := by have := D.d_ge i; omega
  obtain ⟨le, lt, eq⟩ := quotient_value hl dpos (fun i => by have := dpos i; omega) (cat_C hP)
  rw [Polynomial.eval_map] at lt eq
  set S := {z | (∀ i, eval z (D.Gp M i) = eval z (L i)) ∧ D.sc l z = z}
  -- the consequences of the cancellation for the numbers of the factors and for the other factors
  have claim (h : S.Nonempty) : (Finset.univ.filter fun i => l ^ D.d i = 1).card =
        (Finset.univ.filter fun i => l ^ (M * D.h + D.d i) = 1).card ∧
      ∏ i with ¬ l ^ D.d i = 1, (1 - l ^ D.d i) = ∏ i with ¬ l ^ (M * D.h + D.d i) = 1, (1 - l ^ (M * D.h + D.d i)) := by
    obtain ⟨z, h1, h2⟩ := h
    have e := cancel z h1 h2
    constructor
    · have := congrArg (Multiset.countP (· = 1)) e
      rw [Multiset.countP_map, Multiset.countP_map] at this
      exact this
    · have := congrArg (fun s => ((s.filter (¬ · = 1)).map (1 - ·)).prod) e
      simp only [Multiset.filter_map, Multiset.map_map] at this
      exact this
  rcases le.lt_or_eq with h | h
  · have : S = ∅ := Set.not_nonempty_iff_eq_empty.mp fun hS => h.ne (claim hS).1
    rw [this, Set.ncard_empty, Nat.cast_zero, lt h]
  · have count := fixed_count D M L hl low scale simple h
    have pos : 0 < ∏ i with l ^ (M * D.h + D.d i) = 1, (M * D.h + D.d i) :=
      Finset.prod_pos fun i _ => by have := dpos i; omega
    have hS : S.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hE
      change S.ncard * _ = _ at count
      rw [hE, Set.ncard_empty, zero_mul] at count
      omega
    have other := (claim hS).2
    have v := eq h
    simp only [lead] at v
    rw [Finset.prod_ite, Finset.prod_ite, ← other] at v
    have o0 : ∏ i with ¬ l ^ D.d i = 1, (1 - l ^ D.d i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr (Ne.symm (Finset.mem_filter.mp hi).2)
    rw [← mul_assoc] at v
    have v' := mul_right_cancel₀ o0 v
    have neg (s : Finset (Fin n)) (a : Fin n → ℕ) : ∏ i ∈ s, -((a i : ℂ) / l) = (-l⁻¹) ^ s.card * ∏ i ∈ s, (a i : ℂ) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by rw [div_eq_mul_inv]; ring
    rw [neg, neg, ← h, mul_left_comm] at v'
    have v'' := mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero hl))) v'
    have d0 : (∏ i with l ^ D.d i = 1, (D.d i : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (dpos i).ne'
    apply mul_right_cancel₀ d0
    rw [v'']
    exact_mod_cast count

/-! ### Spectral cancellation -/

/-- A zero without the root `0` that `l` fixes: the two descriptions of the spectrum of the
element `w` with `w x = l x`. -/
private theorem spectrum [Fintype W] (D : CDat (Fin n) W) (k : ℕ) {l : ℂ} (hl : l ≠ 0)
    (hl1 : l ^ ((k + 1) * D.h) = 1) {z : Fin n → ℂ} (hQ : z ∈ D.Q) (hz : D.sc l z = z) :
    Finset.univ.val.map (fun i => l ^ D.d i) = Finset.univ.val.map (fun i => l ^ (k * D.h + D.d i)) := by
  classical
  obtain ⟨x, rfl⟩ := D.P_surj z
  have reg := (D.mem_Q x).mp hQ
  obtain ⟨w, hw⟩ := D.orbit (show D.P x = D.P (l • x) by rw [D.P_smul, hz])
  -- the fields give eigenvectors, the gradients give eigenvectors of the transpose
  have fields : D.R w * D.Tm x = D.Tm x * diagonal (fun j => l ^ (D.h + 1 - D.d j)) := by
    rw [← CDat.Tm_act, hw]
    ext s j
    rw [mul_diagonal, D.Tm_smul, mul_comm]
  have grads : diagonal (fun j => l ^ (D.d j - 1)) * D.J x * D.R w = D.J x := by
    have hs : D.J (l • x) = diagonal (fun j => l ^ (D.d j - 1)) * D.J x := by
      ext j s
      rw [diagonal_mul, D.J_smul]
    have e := D.J_act w x
    rwa [hw, hs] at e
  have grads' : diagonal (fun j => (l ^ (D.d j - 1))⁻¹) * D.J x = D.J x * D.R w := by
    conv_lhs => rw [← grads]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc, diagonal_mul_diagonal]
    have : (fun j => (l ^ (D.d j - 1))⁻¹ * l ^ (D.d j - 1)) = fun _ => (1 : ℂ) :=
      funext fun j => inv_mul_cancel₀ (pow_ne_zero _ hl)
    rw [this, diagonal_one, Matrix.one_mul]
  have c₁ := Matrix.charpoly_eq_of_mul_eq_mul (D.det_Tm_ne x reg) fields
  have c₂ := Matrix.charpoly_eq_of_mul_eq_mul (D.det_J_ne_zero x reg) grads'
  have roots (f : Fin n → ℂ) : (diagonal f).charpoly.roots = Finset.univ.val.map f := by
    rw [charpoly_diagonal]
    have := Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map f)
    rwa [Multiset.map_map] at this
  have e := congrArg Polynomial.roots (c₂.trans c₁)
  rw [roots, roots] at e
  have e' := congrArg (Multiset.map fun μ => l * μ⁻¹) e
  rw [Multiset.map_map, Multiset.map_map] at e'
  refine Eq.trans (Multiset.map_congr rfl fun i _ => ?_) (e'.trans (Multiset.map_congr rfl fun i _ => ?_))
  · have := D.d_ge i
    rw [Function.comp_apply, inv_inv, ← pow_succ']
    congr 1
    omega
  · have h1 := D.d_ge i
    have h2 := D.d_le i
    rw [Function.comp_apply, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ hl), ← pow_add,
      show k * D.h + D.d i + (D.h + 1 - D.d i) = (k + 1) * D.h + 1 by rw [Nat.succ_mul]; omega,
      pow_succ, hl1, one_mul]

/-! ### The two rotations -/

private def constZeros [Fintype W] (D : CDat (Fin n) W) (k : ℕ) : Set (Fin n → ℂ) :=
  {z | ∀ i, eval z (D.Gp k i) = eval z (D.Lc i)}

private theorem tuplesH [Fintype W] (hW : IsFinIrr W) (D : CDat (Fin n) W)
    (hD : IsDuality W D.h) (hR : ∀ w, D.R w = mat w) (k : ℕ)
    {η : ℂ} (hη : IsPrimitiveRoot η ((k + 1) * D.h)) {c : W}
    (hc : IsRegFor W c (η ^ (k + 1))⁻¹) (j : ℤ) :
    {v | v ∈ NC c k ∧ (rotH c ^ j) v = v}.ncard =
    {z | z ∈ constZeros D k ∧ D.sc (η ^ j) z = z}.ncard := by
  rw [ncard_H hW D hD hR k hη hc j]
  simp only [constZeros, Set.mem_ofPred_eq, D.Lc_iff k]

/-- `A_0` has the weight `0`. -/
private theorem const_low [Fintype W] (D : CDat (Fin n) W) (k : ℕ) (i : Fin n) :
    ∀ m ∈ (D.Lc i).support, WBez.wt D.d m < k * D.h + D.d i := by
  classical
  intro m hm
  have h : m = 0 := by
    by_contra h
    rw [CDat.Lc, MvPolynomial.mem_support_iff, coeff_C, if_neg (Ne.symm h)] at hm
    exact hm rfl
  have := D.d_ge i
  rw [h, WBez.wt_zero]
  omega

private theorem const_scale [Fintype W] (D : CDat (Fin n) W) (k : ℕ) {l : ℂ} (hl1 : l ^ ((k + 1) * D.h) = 1)
    (i : Fin n) (z : Fin n → ℂ) : eval (D.sc l z) (D.Lc i) = l ^ (k * D.h + D.d i) * eval z (D.Lc i) := by
  rw [CDat.Lc, eval_C, eval_C]
  by_cases hi : i = D.last
  · rw [hi, D.d_last, ← Nat.succ_mul, hl1, one_mul]
  · rw [if_neg hi, mul_zero]

theorem csp_one_short (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {d : Fin n → ℕ} (hd : IsDegrees W d) {c : W}
    (hc : ∃ ρ, IsPrimitiveRoot ρ h ∧ IsRegEl c ρ) (k : ℕ) :
    ((NC c k).ncard : ℚ) = ∏ i, ((k * h + d i : ℚ) / d i) := by
  classical
  have := hW.finite
  have := Fintype.ofFinite W
  obtain ⟨D, rfl, hR, s, hs⟩ := exists_data hW hD hd
  obtain ⟨ρ, hρ, hc⟩ := hc
  have hc := (WellGen.regFor hW c ρ).mpr hc
  obtain ⟨η, hη, h1⟩ := exists_om D.h_pos k hρ
  have h2 := tuplesH hW.toIsFinIrr D hD hR k hη (h1.symm ▸ hc) 0
  have h3 : {v | v ∈ NC c k ∧ (rotH c ^ (0 : ℤ)) v = v} = NC c k := by ext v; simp
  rw [h3, zpow_zero] at h2
  have count := fixed_count D k D.Lc one_ne_zero (const_low D k) (const_scale D k (one_pow _))
    (D.Lc_simple bgSplit k) (by simp)
  simp only [one_pow, Finset.filter_true] at count
  rw [h2]
  trans ∏ i, (((k : ℚ) * D.h + D.d i) / D.d i)
  · rw [Finset.prod_div_distrib, eq_div_iff (Finset.prod_ne_zero_iff.mpr fun i _ => by
      have := D.d_ge i
      exact_mod_cast (by omega : D.d i ≠ 0))]
    exact_mod_cast count
  · exact Fintype.prod_equiv s _ _ fun i => by rw [hs]

theorem csp_two_short (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {d : Fin n → ℕ} (hd : IsDegrees W d) (k : ℕ) :
    ∃! P : Polynomial ℕ, IsCat d h k P := by
  classical
  have := hW.finite
  have := Fintype.ofFinite W
  obtain ⟨D, rfl, hR, s, hs⟩ := exists_data hW hD hd
  obtain ⟨hA, _, hε, hθ, hgen⟩ := parameters D hR k
  obtain ⟨M, -, hp⟩ := gradedSeries hA hε hgen hθ
  exact ⟨_, (cat_perm s hs _).mpr hp, fun Q hq =>
    uniqueCat hε.pos ((cat_perm s hs Q).mp hq) hp⟩

theorem csp_three_short (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {d : Fin n → ℕ} (hd : IsDegrees W d) {c : W}
    (hc : ∃ ρ, IsPrimitiveRoot ρ h ∧ IsRegEl c ρ) (m : ℕ) {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * h))
    {P : Polynomial ℕ} (hP : IsCat d h (m + 1) P) (j : ℤ) :
    (({v | v ∈ NC c (m + 1) ∧ (rotG c ^ j) v = v}.ncard : ℂ) = P.eval₂ (Nat.castRingHom ℂ) (ω ^ j)) ∧
    (({v | v ∈ NC c (m + 1) ∧ (rotG c ^ j) v = v}.ncard : ℚ) =
      ∏ i with (((m + 1) * h : ℕ) : ℤ) ∣ j * d i, ((((m + 1 : ℕ) : ℚ) * h + d i) / d i)) := by
  classical
  have := hW.finite
  have := Fintype.ofFinite W
  obtain ⟨D, rfl, hR, s, hs⟩ := exists_data hW hD hd
  obtain ⟨ρ, hρ, hc⟩ := hc
  have hc := (WellGen.regFor hW c ρ).mpr hc
  obtain ⟨ω', hω', h1⟩ := exists_om D.h_pos m hρ
  rw [ncard_G hW.toIsFinIrr D hD hR m hω' (h1.symm ▸ hc) j]
  have hfix : {z | (∀ i, eval z (D.Gp (m + 1) i) = eval z (D.Gp 0 i)) ∧ D.sc (ω' ^ j) z = z} =
      {z | (∀ i, eval z (D.Gp (m + 1) i) = eval z (D.Gp 0 i)) ∧ D.sc (ω ^ j) z = z} := by
    ext z
    exact and_congr_right fun _ => sameFixed D hω' hω j z
  have pos : 0 < (m + 1) * D.h := Nat.mul_pos (Nat.succ_pos _) D.h_pos
  have ht : ω ^ j ≠ 0 := zpow_ne_zero j (hω.ne_zero pos.ne')
  have per : ∀ i, (ω ^ j) ^ ((m + 1) * D.h + D.d i) = (ω ^ j) ^ D.d i := fun i => by
    rw [pow_add, periodPow hω j, one_mul]
  have low : ∀ i, ∀ a ∈ (D.Gp 0 i).support, WBez.wt D.d a < (m + 1) * D.h + D.d i := fun i a ha => by
    rw [D.Gp_wt 0 i a ha]
    omega
  have scale : ∀ i z, eval (D.sc (ω ^ j) z) (D.Gp 0 i) =
      (ω ^ j) ^ ((m + 1) * D.h + D.d i) * eval z (D.Gp 0 i) := fun i z => by
    rw [D.Gp_sc 0 ht, per, zero_mul, zero_add]
  have simple := fun z hz u hu => CDat.Gp_simple (D := D) bgSplit (m + 1) (Nat.succ_pos m) z hz u hu
  have value := fixed_value D (m + 1) (D.Gp 0) ht low scale simple
    (fun z _ _ => by simp only [per]) ((cat_perm s hs P).mp hP)
  have count := fixed_count D (m + 1) (D.Gp 0) ht low scale simple (by simp only [per])
  simp only [per] at count
  rw [hfix]
  refine ⟨value, ?_⟩
  trans ∏ i with (ω ^ j) ^ D.d i = 1, ((((m + 1 : ℕ) : ℚ) * D.h + D.d i) / D.d i)
  · rw [Finset.prod_div_distrib, eq_div_iff (Finset.prod_ne_zero_iff.mpr fun i _ => by
      have := D.d_ge i
      exact_mod_cast (by omega : D.d i ≠ 0))]
    exact_mod_cast count
  · refine Finset.prod_equiv s (fun i => ?_) fun i _ => by rw [hs]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, powCondition hω, hs]

theorem csp_four_short (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {d : Fin n → ℕ} (hd : IsDegrees W d) {c : W}
    (hc : ∃ ρ, IsPrimitiveRoot ρ h ∧ IsRegEl c ρ) (k : ℕ) {η : ℂ} (hη : IsPrimitiveRoot η ((k + 1) * h))
    {P : Polynomial ℕ} (hP : IsCat d h k P) (j : ℤ) :
    ({v | v ∈ NC c k ∧ (rotH c ^ j) v = v}.ncard : ℂ) = P.eval₂ (Nat.castRingHom ℂ) (η ^ j) := by
  classical
  have := hW.finite
  have := Fintype.ofFinite W
  obtain ⟨D, rfl, hR, s, hs⟩ := exists_data hW hD hd
  obtain ⟨ρ, hρ, hc⟩ := hc
  have hc := (WellGen.regFor hW c ρ).mpr hc
  obtain ⟨η', hη', h1⟩ := exists_om D.h_pos k hρ
  rw [tuplesH hW.toIsFinIrr D hD hR k hη' (h1.symm ▸ hc) j]
  have hfix : {z | z ∈ constZeros D k ∧ D.sc (η' ^ j) z = z} = {z | z ∈ constZeros D k ∧ D.sc (η ^ j) z = z} := by
    ext z
    exact and_congr_right fun _ => sameFixed D hη' hη j z
  have pos : 0 < (k + 1) * D.h := Nat.mul_pos (Nat.succ_pos _) D.h_pos
  have ht : η ^ j ≠ 0 := zpow_ne_zero j (hη.ne_zero pos.ne')
  have per := periodPow hη j
  rw [hfix]
  exact fixed_value D k D.Lc ht (const_low D k) (const_scale D k per) (D.Lc_simple bgSplit k)
    (fun z hz hf => spectrum D k ht per ((D.Lc_iff k z).mp hz).2 hf) ((cat_perm s hs P).mp hP)

end

end ShortProofs.S11_1

/-! The statements are the statements of the paper: each theorem has the same type as the theorem for this statement in `Statements.lean` or `Separate.lean`. -/

example : type_of% @StrongParking.csp_one := @ShortProofs.S11_1.csp_one_short
example : type_of% @StrongParking.csp_two := @ShortProofs.S11_1.csp_two_short
example : type_of% @StrongParking.csp_three := @ShortProofs.S11_1.csp_three_short
example : type_of% @StrongParking.csp_four := @ShortProofs.S11_1.csp_four_short
