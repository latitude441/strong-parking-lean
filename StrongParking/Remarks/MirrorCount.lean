/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ComplexReflection.Groups

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The degrees of a complex reflection group from one element and a bound for the number of its reflections

## Hand proof

Let W be a finite group of complex n x n matrices with basic invariants f_1, .., f_n of degrees d_i, and let J be the Jacobian matrix of f.

1. Prescribed jets (exists_jet). Let x0 be a point with the stabilizer W_0, P a polynomial and e a number. Take a polynomial b with b(x0) = 1 and b(w x0) = 0 for w not in W_0, and B = 1 - (1 - b^(e+1))^(e+1).
B is divisible by b^(e+1), and B - 1 by (1 - b^(e+1))^(e+1). The invariant g = sum over w in W of (P B)(w x) has on a line x0 + s q the same gradient as the sum over W_0 of P(w x), up to terms of order s^e.

2. The order of det J at a mirror (jac_order). Let W_0 fix each vector of the hyperplane y = 0, with y(x0) = 0, y(q) = 1, and let W_0 have e > 1 elements. Let pi be the mean of the elements of W_0 and u = q - pi q. Then pi = 1 - u y, and y(w x) = X(w) y(x) with X(w)^e = 1.
Apply step 1 to the n polynomials (x_k + u_k y^e)/e. The matrix of the gradients on the line is pi + e s^(e-1) u y = 1 + (e s^(e-1) - 1) u y up to s^e. Its determinant is e s^(e-1) up to s^e, because y(u) = 1.
Each invariant is a polynomial in f, so by the chain rule this determinant is a multiple of det J on the line. So s^e does not divide det J on the line.

3. The count (sum_le). Take q on no mirror, and p such that the line p + t q does not meet the space Fix(w) and Fix(w') together, if this space has codimension 2 or more, for all w, w' in W. This is possible, because these conditions exclude finitely many proper subspaces.
On the line, det J is a polynomial in t of degree sum (d_i - 1), because det J is homogeneous of this degree and det J(q) is not 0. So it has sum (d_i - 1) zeros with multiplicity.
At a zero t the stabilizer W_t of the point is not trivial, its elements that are not 1 are reflections with one mirror, and by step 2 the multiplicity is at most |W_t| - 1. An element w that is not 1 fixes at most one point of the line, because w q is not q.
So the sum of the |W_t| - 1 is at most the number of the reflections.

4. The characteristic polynomial (charpoly_regular; Springer). If c v = r v and det J(v) is not 0, then J(r v) c = J(v) and J(r v) = diag(r^(d_i - 1)) J(v). So c is conjugate to diag(r^(1 - d_i)).

5. The degrees (degrees_of_count). Let r have the order h, and let the eigenvalues of c be the r^(1 - m_i), 1 <= m_i <= h. By step 4, after a permutation, d_i is congruent to m_i modulo h, so d_i = m_i or d_i >= m_i + h. By step 3 the second case gives at least h + sum (m_i - 1) reflections.
So if there are fewer reflections, then d_i = m_i for all i. If c is also a product of n reflections, then (D) holds for h by the theorem reflection_A of the library (duality_of_count).

## Fidelity statement

* sum_le : for each finite group W of complex matrices with basic invariants of degrees d_i and basic equivariant fields, sum (d_i - 1) <= the number of the r in W with rank(1 - r) = 1. (The printed theorem of Shephard and Todd has equality. Only this inequality is proved and used here.)
* degrees_of_count, duality_of_count : for IsCRG W, h, a primitive h-th root of unity r, numbers 1 <= m_i <= h, a vector v on no mirror, an element c (for (D): a product of n reflections) with c v = r v and the characteristic polynomial prod (X - r^(1 - m_i)).
If W has less than h + sum (m_i - 1) reflections, then IsDegrees W m, and IsDuality W h.
No invariant is a hypothesis, and no published theorem is a hypothesis. The predicates are those of Library.ComplexReflection.Groups. The statements name no single group. G_29, G_32, G_33, G_34 are not treated here.
-/

set_option autoImplicit false

namespace StrongParking.MirrorCount

open MvPolynomial Matrix Module
open ComplexParking (mat IsRefl IsCRG IsFinIrr IsDuality IsDegrees IsCodegrees BasicInv BasicFields Jac Jac_smul)

variable {n : ℕ}

abbrev Sn (n : ℕ) := MvPolynomial (Fin n) ℂ

/-! ## Substitutions and lines -/

/-- the substitution `P(A x)` -/
noncomputable def cmp (A : Matrix (Fin n) (Fin n) ℂ) : Sn n →ₐ[ℂ] Sn n := aeval fun i => ∑ j, C (A i j) * X j

theorem ev_aeval (g : Fin n → Sn n) (P : Sn n) (x : Fin n → ℂ) : eval x (aeval g P) = eval (fun i => eval x (g i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  | mul_X a i ha => rw [map_mul, map_mul, ha, map_mul, aeval_X, eval_X]

theorem cmp_eval (A : Matrix (Fin n) (Fin n) ℂ) (P : Sn n) (x : Fin n → ℂ) : eval x (cmp A P) = eval (A *ᵥ x) P := by
  rw [cmp, ev_aeval]; congr 1; congr 1; funext i; simp [mulVec, dotProduct]

/-- the restriction of a polynomial to the line `p + t q` -/
noncomputable def ln (p q : Fin n → ℂ) : Sn n →ₐ[ℂ] Polynomial ℂ := aeval fun i => Polynomial.C (p i) + Polynomial.X * Polynomial.C (q i)

theorem ln_eval (p q : Fin n → ℂ) (P : Sn n) (t : ℂ) : (ln p q P).eval t = eval (p + t • q) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [ln]
  | add a b ha hb => rw [map_add, Polynomial.eval_add, ha, hb, map_add]
  | mul_X a i ha => rw [map_mul, Polynomial.eval_mul, ha, map_mul, eval_X, ln, aeval_X]; simp; exact Or.inl (mul_comm _ _)

theorem ln_cmp (A : Matrix (Fin n) (Fin n) ℂ) (p q : Fin n → ℂ) (P : Sn n) : ln p q (cmp A P) = ln (A *ᵥ p) (A *ᵥ q) P :=
  Polynomial.funext fun t => by rw [ln_eval, cmp_eval, ln_eval, mulVec_add, mulVec_smul]

theorem ln_C (p q : Fin n → ℂ) (a : ℂ) : ln p q (C a) = Polynomial.C a := Polynomial.funext fun t => by rw [ln_eval]; simp

theorem pderiv_cmp (A : Matrix (Fin n) (Fin n) ℂ) (P : Sn n) (k : Fin n) : pderiv k (cmp A P) = ∑ l, C (A l k) * cmp A (pderiv l P) := by
  rw [cmp, NCBez.pderiv_aeval]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm]; congr 1
  rw [map_sum, Finset.sum_eq_single k]
  · rw [pderiv_C_mul, pderiv_X_self, mul_one]
  · intro j _ hj; rw [pderiv_C_mul, pderiv_X_of_ne hj, mul_zero]
  · intro h; exact absurd (Finset.mem_univ k) h

theorem dvd_pderiv {a P : Sn n} {e : ℕ} (h : a ^ (e + 1) ∣ P) (l : Fin n) : a ^ e ∣ pderiv l P := by
  obtain ⟨R, rfl⟩ := h
  have h1 : pderiv l (a ^ (e + 1) * R) = a ^ e * (a * pderiv l R + R * ((e + 1 : ℕ) : Sn n) * pderiv l a) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow, Nat.add_sub_cancel]
    simp only [smul_eq_mul, nsmul_eq_mul]; ring
  rw [h1]; exact dvd_mul_right _ _

theorem dvd_ln {p q : Fin n → ℂ} {t0 : ℂ} {a : Sn n} (h : eval (p + t0 • q) a = 0) {P : Sn n} {e : ℕ} (hP : a ^ (e + 1) ∣ P) (l : Fin n) :
    (Polynomial.X - Polynomial.C t0) ^ e ∣ ln p q (pderiv l P) := by
  have h1 : (Polynomial.X - Polynomial.C t0) ∣ ln p q a := Polynomial.dvd_iff_isRoot.mpr (by rw [Polynomial.IsRoot, ln_eval, h])
  have h2 := map_dvd (ln p q) (dvd_pderiv hP l)
  rw [map_pow] at h2
  exact (pow_dvd_pow_of_dvd h1 e).trans h2

/-- a polynomial that is `1` at `x0` and `0` at finitely many other points -/
theorem exists_sep {ι : Type} (s : Finset ι) (z : ι → Fin n → ℂ) (x0 : Fin n → ℂ) (h : ∀ i ∈ s, z i ≠ x0) :
    ∃ b : Sn n, eval x0 b = 1 ∧ ∀ i ∈ s, eval (z i) b = 0 := by
  classical
  have h1 : ∀ i, ∃ a : Sn n, i ∈ s → eval x0 a = 1 ∧ eval (z i) a = 0 := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨k, hk⟩ := Function.ne_iff.mp (h i hi)
      refine ⟨C ((x0 k - z i k)⁻¹) * (X k - C (z i k)), fun _ => ⟨?_, ?_⟩⟩
      · simp [inv_mul_cancel₀ (sub_ne_zero.mpr hk.symm)]
      · simp
    · exact ⟨0, fun h => absurd h hi⟩
  choose a ha using h1
  refine ⟨∏ i ∈ s, a i, ?_, fun i hi => ?_⟩
  · rw [map_prod]; exact Finset.prod_eq_one fun i hi => (ha i hi).1
  · rw [map_prod]; exact Finset.prod_eq_zero hi (ha i hi).2

/-- **Invariants with a prescribed jet.** At the point `x0 = p + t0 q` with the stabilizer `W0`, the gradient of a suitable invariant agrees along the line with the gradient of the `W0`-sum of `P`, up to the order `e`. -/
theorem exists_jet {W : Subgroup (GL (Fin n) ℂ)} [Fintype W] (p q : Fin n → ℂ) (t0 : ℂ) (e : ℕ) (P : Sn n) (W0 : Finset W) (hW0 : ∀ w, w ∈ W0 ↔ mat w *ᵥ (p + t0 • q) = p + t0 • q) :
    ∃ g : Sn n, (∀ (w : W) x, eval (mat w *ᵥ x) g = eval x g) ∧
      ∀ k, (Polynomial.X - Polynomial.C t0) ^ e ∣ ln p q (pderiv k g) - ∑ w ∈ W0, ∑ l, Polynomial.C (mat w l k) * ln (mat w *ᵥ p) (mat w *ᵥ q) (pderiv l P) := by
  classical
  obtain ⟨b, hb1, hb0⟩ := exists_sep (Finset.univ.filter fun w : W => w ∉ W0) (fun w => mat w *ᵥ (p + t0 • q)) (p + t0 • q)
    (fun w hw h => (Finset.mem_filter.mp hw).2 ((hW0 w).mpr h))
  let B : Sn n := 1 - (1 - b ^ (e + 1)) ^ (e + 1)
  have hB1 : b ^ (e + 1) ∣ P * B := by
    refine Dvd.dvd.mul_left ?_ P
    have := sub_dvd_pow_sub_pow (1 : Sn n) (1 - b ^ (e + 1)) (e + 1)
    rwa [one_pow, sub_sub_cancel] at this
  have hB2 : (1 - b ^ (e + 1)) ^ (e + 1) ∣ P * B - P := ⟨-P, by simp only [B]; ring⟩
  refine ⟨∑ w : W, cmp (mat w) (P * B), fun w x => ?_, fun k => ?_⟩
  · rw [map_sum, map_sum]
    refine (Finset.sum_congr rfl fun w' _ => ?_).trans (Equiv.sum_comp (Equiv.mulRight w) fun w' => eval x (cmp (mat w') (P * B)))
    rw [cmp_eval, cmp_eval, mulVec_mulVec]; rfl
  · have hpt : ∀ w : W, mat w *ᵥ p + t0 • (mat w *ᵥ q) = mat w *ᵥ (p + t0 • q) := fun w => by rw [mulVec_add, mulVec_smul]
    have h1 : ln p q (pderiv k (∑ w : W, cmp (mat w) (P * B))) = ∑ w : W, ∑ l, Polynomial.C (mat w l k) * ln (mat w *ᵥ p) (mat w *ᵥ q) (pderiv l (P * B)) := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [pderiv_cmp, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, ln_C, ln_cmp]
    have h2 : ∑ w ∈ W0, ∑ l, Polynomial.C (mat w l k) * ln (mat w *ᵥ p) (mat w *ᵥ q) (pderiv l P) =
        ∑ w : W, if w ∈ W0 then ∑ l, Polynomial.C (mat w l k) * ln (mat w *ᵥ p) (mat w *ᵥ q) (pderiv l P) else 0 := by
      rw [← Finset.sum_filter]; congr 1; ext w; simp
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun w _ => ?_
    split_ifs with hw
    · rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun l _ => ?_
      rw [← mul_sub, ← map_sub, ← map_sub]
      refine Dvd.dvd.mul_left (dvd_ln (a := 1 - b ^ (e + 1)) ?_ hB2 l) _
      rw [hpt, (hW0 w).mp hw, map_sub, map_one, map_pow, hb1, one_pow, sub_self]
    · rw [sub_zero]
      refine Finset.dvd_sum fun l _ => Dvd.dvd.mul_left (dvd_ln (a := b) ?_ hB1 l) _
      rw [hpt]; exact hb0 w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩)

theorem det_congr {A B : Matrix (Fin n) (Fin n) (Polynomial ℂ)} {T : Polynomial ℂ} (h : ∀ i j, T ∣ A i j - B i j) : T ∣ A.det - B.det := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, RingHom.map_det, RingHom.map_det]
  congr 1; ext i j
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (h i j))

/-- **The order of the Jacobian determinant at a point of one mirror.** Let the stabilizer `W0` of `x0 = p + t0 q` have an element that is not `1`, and let it fix each vector of the hyperplane `y = 0`, with `y(x0) = 0` and `y(q) = 1`.
Then the Jacobian determinant of basic invariants vanishes along the line `p + t q` at `t0` to an order less than the order of `W0`. -/
theorem jac_order {W : Subgroup (GL (Fin n) ℂ)} [Fintype W] {f : Fin n → Sn n} {d : Fin n → ℕ} (hf : BasicInv W f d) (p q : Fin n → ℂ) (t0 : ℂ) (W0 : Finset W)
    (hW0 : ∀ w, w ∈ W0 ↔ mat w *ᵥ (p + t0 • q) = p + t0 • q) {y : Fin n → ℂ} (hy0 : y ⬝ᵥ (p + t0 • q) = 0) (hyq : y ⬝ᵥ q = 1)
    (hy : ∀ w ∈ W0, ∀ x, y ⬝ᵥ x = 0 → mat w *ᵥ x = x) {r : W} (hr : r ∈ W0) (hr1 : r ≠ 1) :
    ¬ (Polynomial.X - Polynomial.C t0) ^ W0.card ∣ ln p q (Matrix.of fun i s => pderiv s (f i) : Matrix (Fin n) (Fin n) (Sn n)).det := by
  classical
  set T : Polynomial ℂ := Polynomial.X - Polynomial.C t0 with hT
  set e := W0.card with he
  have hepos : 0 < e := Finset.card_pos.mpr ⟨r, hr⟩
  have heC : (e : ℂ) ≠ 0 := by exact_mod_cast hepos.ne'
  have hone : (1 : W) ∈ W0 := (hW0 1).mpr (by change (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ _ = _; rw [one_mulVec])
  have hmul : ∀ a b : W, mat (a * b) = mat a * mat b := fun _ _ => rfl
  have hmem : ∀ a ∈ W0, ∀ b ∈ W0, a * b ∈ W0 := fun a ha b hb => (hW0 _).mpr (by rw [hmul, ← mulVec_mulVec, (hW0 b).mp hb, (hW0 a).mp ha])
  have hinv : ∀ a ∈ W0, a⁻¹ ∈ W0 := fun a ha => (hW0 _).mpr (by
    have h1 : mat (a⁻¹ * a) *ᵥ (p + t0 • q) = p + t0 • q := by rw [inv_mul_cancel]; exact (hW0 1).mp hone
    rwa [hmul, ← mulVec_mulVec, (hW0 a).mp ha] at h1)
  -- each vector is a sum of a vector with `y = 0` and a multiple of `q`
  have hdec : ∀ w ∈ W0, ∀ x, mat w *ᵥ x = x - (y ⬝ᵥ x) • q + (y ⬝ᵥ x) • (mat w *ᵥ q) := fun w hw x => by
    have h1 := hy w hw (x - (y ⬝ᵥ x) • q) (by rw [dotProduct_sub, dotProduct_smul, hyq, smul_eq_mul, mul_one, sub_self])
    rw [mulVec_sub, mulVec_smul] at h1
    rw [← h1]; abel
  let χ : W → ℂ := fun w => y ⬝ᵥ (mat w *ᵥ q)
  have hχ : ∀ w ∈ W0, ∀ x, y ⬝ᵥ (mat w *ᵥ x) = χ w * (y ⬝ᵥ x) := fun w hw x => by
    rw [hdec w hw x, dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_smul, hyq]; simp only [smul_eq_mul, χ]; ring
  have hχe : ∀ w ∈ W0, χ w ^ e = 1 := by
    intro w hw
    let G0 : Subgroup W := { carrier := W0, mul_mem' := fun {a b} ha hb => hmem a ha b hb, one_mem' := hone, inv_mem' := fun {a} ha => hinv a ha }
    have h1 : Nat.card G0 = e := by
      change Nat.card (W0 : Set W) = e
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have h2 : w ^ e = 1 := by
      rw [← h1]; exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨w, hw⟩ : G0)))
    have h3 : ∀ k : ℕ, y ⬝ᵥ (mat (w ^ k) *ᵥ q) = χ w ^ k := by
      intro k
      induction k with
      | zero => rw [pow_zero, pow_zero]; change y ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ q) = 1; rw [one_mulVec, hyq]
      | succ k ih => rw [pow_succ', hmul, ← mulVec_mulVec, hχ w hw, ih, pow_succ']
    have h4 := h3 e
    rw [h2] at h4
    rw [← h4]; change y ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ q) = 1; rw [one_mulVec, hyq]
  -- the mean over the stabilizer
  let π : Matrix (Fin n) (Fin n) ℂ := (e : ℂ)⁻¹ • ∑ w ∈ W0, mat w
  let u : Fin n → ℂ := q - π *ᵥ q
  have hπ : ∀ x, π *ᵥ x = (e : ℂ)⁻¹ • ∑ w ∈ W0, mat w *ᵥ x := fun x => by rw [smul_mulVec, sum_mulVec]
  have hrπ : mat r *ᵥ (π *ᵥ q) = π *ᵥ q := by
    rw [hπ, mulVec_smul, mulVec_sum]; congr 1
    refine Finset.sum_bij (fun w _ => r * w) (fun w hw => hmem r hr w hw) (fun a _ b _ h => mul_left_cancel h) (fun b hb => ⟨r⁻¹ * b, hmem _ (hinv r hr) b hb, mul_inv_cancel_left r b⟩) fun w _ => ?_
    rw [mulVec_mulVec]; rfl
  have hyπ : y ⬝ᵥ (π *ᵥ q) = 0 := by
    by_contra h
    refine hr1 (ComplexParking.mat_ext fun x => ?_)
    have h1 := hy r hr (x - ((y ⬝ᵥ x) / (y ⬝ᵥ (π *ᵥ q))) • (π *ᵥ q)) (by rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ h, sub_self])
    rw [mulVec_sub, mulVec_smul, hrπ] at h1
    exact sub_left_injective h1
  have hyu : y ⬝ᵥ u = 1 := by simp only [u]; rw [dotProduct_sub, hyq, hyπ, sub_zero]
  have hπu : ∀ i j, π i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j - u i * y j := by
    have h1 : π = 1 - vecMulVec u y := by
      refine Matrix.mulVec_injective (funext fun x => ?_)
      change π *ᵥ x = (1 - vecMulVec u y) *ᵥ x
      have h2 : π *ᵥ x = x - (y ⬝ᵥ x) • q + (y ⬝ᵥ x) • (π *ᵥ q) := by
        rw [hπ, hπ, Finset.sum_congr rfl fun w hw => hdec w hw x, Finset.sum_add_distrib, Finset.sum_const, ← he, ← Finset.smul_sum, smul_add, smul_comm (y ⬝ᵥ x), ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ heC]
      rw [h2, sub_mulVec, one_mulVec]
      funext i
      simp only [u, vecMulVec_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]; ring
    intro i j; rw [h1, Matrix.sub_apply, vecMulVec_apply]
  -- the invariants
  let Y : Sn n := ∑ i, C (y i) * X i
  have hYl : ∀ l, pderiv l Y = C (y l) := fun l => by
    rw [map_sum, Finset.sum_eq_single l]
    · rw [pderiv_C_mul, pderiv_X_self, mul_one]
    · intro j _ hj; rw [pderiv_C_mul, pderiv_X_of_ne hj, mul_zero]
    · intro h; exact absurd (Finset.mem_univ l) h
  have hYe : ∀ x, eval x Y = y ⬝ᵥ x := fun x => by simp [Y, dotProduct]
  have hYln : ∀ w ∈ W0, ln (mat w *ᵥ p) (mat w *ᵥ q) Y = T * Polynomial.C (χ w) := fun w hw => Polynomial.funext fun t => by
    have h1 : mat w *ᵥ p + t • (mat w *ᵥ q) = mat w *ᵥ (p + t0 • q) + (t - t0) • (mat w *ᵥ q) := by rw [mulVec_add, mulVec_smul, sub_smul]; abel
    rw [ln_eval, hYe, h1, (hW0 w).mp hw, dotProduct_add, hy0, zero_add, dotProduct_smul]
    simp [hT, χ]
  let Pk : Fin n → Sn n := fun k => C ((e : ℂ)⁻¹) * (X k + C (u k) * Y ^ e)
  have hPk : ∀ k l, pderiv l (Pk k) = C ((e : ℂ)⁻¹) * ((if l = k then 1 else 0) + C (u k * e * y l) * Y ^ (e - 1)) := fun k l => by
    simp only [Pk]
    rw [pderiv_C_mul, map_add, pderiv_C_mul, Derivation.leibniz_pow, hYl]
    congr 2
    · split_ifs with h
      · rw [h, pderiv_X_self]
      · rw [pderiv_X_of_ne fun h' => h h'.symm]
    · simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]; ring
  choose g hginv hgjet using fun k => exists_jet p q t0 e (Pk k) W0 hW0
  have hsum : ∀ k j, ∑ w ∈ W0, ∑ l, Polynomial.C (mat w l j) * ln (mat w *ᵥ p) (mat w *ᵥ q) (pderiv l (Pk k)) =
      Polynomial.C (π k j) + Polynomial.C (u k * y j * e) * T ^ (e - 1) := by
    intro k j
    have h1 : ∀ w ∈ W0, ∑ l, Polynomial.C (mat w l j) * ln (mat w *ᵥ p) (mat w *ᵥ q) (pderiv l (Pk k)) =
        Polynomial.C ((e : ℂ)⁻¹ * mat w k j) + Polynomial.C (u k * y j) * T ^ (e - 1) := by
      intro w hw
      have h2 : ∑ l, y l * mat w l j = χ w * y j := by
        have h3 := hχ w hw (Pi.single j 1)
        rw [mulVec_single_one, dotProduct_single, mul_one] at h3
        exact h3
      have h4 : ∀ l, Polynomial.C (mat w l j) * ln (mat w *ᵥ p) (mat w *ᵥ q) (pderiv l (Pk k)) =
          (if l = k then Polynomial.C ((e : ℂ)⁻¹ * mat w k j) else 0) + Polynomial.C (y l * mat w l j) * (Polynomial.C (u k * χ w ^ (e - 1)) * T ^ (e - 1)) := by
        intro l
        rw [hPk, map_mul, ln_C, map_add, map_mul, ln_C, map_pow, hYln w hw]
        have h5 : (Polynomial.C ((e : ℂ)⁻¹) : Polynomial ℂ) * Polynomial.C (e : ℂ) = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ heC, Polynomial.C_1]
        split_ifs with h
        · subst h; rw [map_one]; simp only [Polynomial.C_mul, Polynomial.C_pow, mul_pow]
          linear_combination (Polynomial.C (mat w l j) * Polynomial.C (u l) * Polynomial.C (y l) * T ^ (e - 1) * Polynomial.C (χ w) ^ (e - 1)) * h5
        · rw [map_zero]; simp only [Polynomial.C_mul, Polynomial.C_pow, mul_pow]
          linear_combination (Polynomial.C (mat w l j) * Polynomial.C (u k) * Polynomial.C (y l) * T ^ (e - 1) * Polynomial.C (χ w) ^ (e - 1)) * h5
      rw [Finset.sum_congr rfl fun l _ => h4 l, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k, ite_eq_left (Finset.mem_univ k), ← Finset.sum_mul, ← map_sum, h2]
      congr 1
      rw [← mul_assoc, ← Polynomial.C_mul]; congr 2
      have h6 : χ w * χ w ^ (e - 1) = 1 := by rw [← pow_succ', Nat.sub_add_cancel hepos, hχe w hw]
      linear_combination (y j * u k) * h6
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← map_sum, Finset.sum_const, ← he, nsmul_eq_mul]
    congr 1
    · congr 1; simp only [π, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
    · rw [← mul_assoc, ← map_natCast Polynomial.C, ← Polynomial.C_mul]; congr 2; ring
  let Jg : Matrix (Fin n) (Fin n) (Polynomial ℂ) := Matrix.of fun k j => ln p q (pderiv j (g k))
  let M : Matrix (Fin n) (Fin n) (Polynomial ℂ) := 1 + Matrix.replicateCol Unit (fun k => Polynomial.C (u k)) * Matrix.replicateRow Unit (fun j => Polynomial.C (y j) * (Polynomial.C (e : ℂ) * T ^ (e - 1) - 1))
  have hM : M.det = Polynomial.C (e : ℂ) * T ^ (e - 1) := by
    simp only [M]
    rw [Matrix.det_one_add_replicateCol_mul_replicateRow]
    have h1 : (∑ j, Polynomial.C (y j) * Polynomial.C (u j) : Polynomial ℂ) = 1 := by
      rw [← Polynomial.C_1, ← hyu, dotProduct, map_sum]; exact Finset.sum_congr rfl fun j _ => (Polynomial.C_mul).symm
    have h2 : (fun j => Polynomial.C (y j) * (Polynomial.C (e : ℂ) * T ^ (e - 1) - 1)) ⬝ᵥ (fun k => Polynomial.C (u k)) = (∑ j, Polynomial.C (y j) * Polynomial.C (u j)) * (Polynomial.C (e : ℂ) * T ^ (e - 1) - 1) := by
      rw [dotProduct, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2, h1]; ring
  have hMJ : T ^ e ∣ Jg.det - M.det := det_congr fun k j => by
    have h1 := hgjet k j
    rw [hsum] at h1
    have h2 : M k j = Polynomial.C (π k j) + Polynomial.C (u k * y j * e) * T ^ (e - 1) := by
      simp only [M]
      rw [Matrix.add_apply, Matrix.mul_apply, hπu]
      simp only [Finset.univ_unique, Finset.sum_singleton, replicateCol_apply, replicateRow_apply, Matrix.one_apply, Polynomial.C_sub, Polynomial.C_mul]
      split_ifs <;> simp <;> ring
    rw [h2]; exact h1
  choose φ hφ using fun k => hf.gen (g k) fun w x => hginv k w x
  have hchain : Jg = (Matrix.of fun k i => ln p q (aeval f (pderiv i (φ k)))) * (Matrix.of fun i s => pderiv s (f i) : Matrix (Fin n) (Fin n) (Sn n)).map (ln p q) := by
    refine Matrix.ext fun k j => ?_
    simp only [Jg, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply]
    rw [hφ k, NCBez.pderiv_aeval, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul]
  intro hdvd
  have h1 : T ^ e ∣ Jg.det := by
    rw [hchain, det_mul]
    refine Dvd.dvd.mul_left ?_ _
    have h2 : ((Matrix.of fun i s => pderiv s (f i) : Matrix (Fin n) (Fin n) (Sn n)).map (ln p q)).det = ln p q (Matrix.of fun i s => pderiv s (f i) : Matrix (Fin n) (Fin n) (Sn n)).det :=
      (RingHom.map_det (ln p q : Sn n →+* Polynomial ℂ) _).symm
    rw [h2]; exact hdvd
  have h3 : T ^ e ∣ Polynomial.C (e : ℂ) * T ^ (e - 1) := by rw [← hM]; exact (dvd_sub_right h1).mp hMJ
  have h4 := Polynomial.natDegree_le_of_dvd h3 (mul_ne_zero (Polynomial.C_ne_zero.mpr heC) (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero t0)))
  rw [Polynomial.natDegree_C_mul heC, Polynomial.natDegree_pow, Polynomial.natDegree_pow, hT, Polynomial.natDegree_X_sub_C] at h4
  omega

/-! ## The count of the reflections -/
section Count

variable {W : Subgroup (GL (Fin n) ℂ)}

/-- the fixed space of an element -/
def fx (w : W) : Submodule ℂ (Fin n → ℂ) := LinearMap.ker (1 - mat w).mulVecLin

theorem mem_fx {w : W} {x : Fin n → ℂ} : x ∈ fx w ↔ mat w *ᵥ x = x := by
  rw [fx, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero, eq_comm]

theorem rank_fx (w : W) : (1 - mat w).rank + finrank ℂ (fx w) = n := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (1 - mat w).mulVecLin
  rw [finrank_fin_fun] at h1
  exact h1

/-- the degree of the restriction of a homogeneous function to a line -/
theorem natDegree_ln {F : Sn n} {D : ℕ} (hF : ∀ (t : ℂ) x, eval (t • x) F = t ^ D * eval x F) (p : Fin n → ℂ) {q : Fin n → ℂ} (hq : eval q F ≠ 0) :
    ln p q F ≠ 0 ∧ (ln p q F).natDegree = D := by
  set j := ln p q F with hj
  set k := ln q p F with hk
  have hk0 : k.coeff 0 = eval q F := by rw [Polynomial.coeff_zero_eq_eval_zero, hk, ln_eval, zero_smul, add_zero]
  have hk1 : k ≠ 0 := fun h => hq (by rw [← hk0, h, Polynomial.coeff_zero])
  have key : Polynomial.X ^ k.natDegree * j = Polynomial.X ^ D * k.reverse := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono (s := {0}ᶜ) (fun t ht => ?_) (Set.finite_singleton (0 : ℂ)).infinite_compl)
    have ht : t ≠ 0 := ht
    let := invertibleOfNonzero (inv_ne_zero ht)
    have h1 := Polynomial.eval₂_reverse_mul_pow (RingHom.id ℂ) t⁻¹ k
    rw [invOf_eq_inv, inv_inv, Polynomial.eval₂_id, Polynomial.eval₂_id] at h1
    have h2 : p + t • q = t • (q + t⁻¹ • p) := by rw [smul_add, smul_inv_smul₀ ht, add_comm]
    change Polynomial.eval t _ = Polynomial.eval t _
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_X, hj, ln_eval, h2, hF, ← ln_eval, ← hk, ← h1, inv_pow]
    field_simp
  have hr : k.reverse ≠ 0 := fun h => hk1 (Polynomial.reverse_eq_zero.mp h)
  have hj0 : j ≠ 0 := by
    rintro h; rw [h, mul_zero] at key
    exact mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hr key.symm
  refine ⟨hj0, ?_⟩
  have h3 := congrArg Polynomial.natDegree key
  have h4 : k.natTrailingDegree = 0 := Nat.le_zero.mp (Polynomial.natTrailingDegree_le_of_ne_zero (by rw [hk0]; exact hq))
  rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hj0, Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hr, Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow,
    Polynomial.reverse_natDegree, h4] at h3
  omega

/-- **The degrees and the reflections.** For a finite group with basic invariants of the degrees `d_i`, the sum of the `d_i - 1` is at most the number of the reflections. -/
theorem sum_le (hfin : Finite W) {f : Fin n → Sn n} {d : Fin n → ℕ} {θ : Fin n → Fin n → Sn n} {ds : Fin n → ℕ} (hf : BasicInv W f d) (hθ : BasicFields W f θ ds) :
    ∑ i, (d i - 1) ≤ Nat.card {r : W // IsRefl r} := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨q, hq⟩ := ComplexParking.exists_reg hfin
  set F : Sn n := (Matrix.of fun i s => pderiv s (f i) : Matrix (Fin n) (Fin n) (Sn n)).det with hFdef
  have hF : ∀ x, eval x F = (Jac f x).det := fun x => by rw [hFdef, RingHom.map_det]; rfl
  have hFs : ∀ (t : ℂ) x, eval (t • x) F = t ^ (∑ i, (d i - 1)) * eval x F := fun t x => by
    rw [hF, hF, Jac_smul hf.hom, det_mul, det_diagonal, Finset.prod_pow_eq_pow_sum]
  have hFq : eval q F ≠ 0 := by rw [hF]; exact (ComplexParking.Jac_ne hfin hf hθ hq).1
  let U : W × W → Submodule ℂ (Fin n → ℂ) := fun a => (fx a.1 ⊓ fx a.2) ⊔ Submodule.span ℂ {q}
  obtain ⟨p, hp⟩ : ∃ p, ∀ a : W × W, finrank ℂ (fx a.1 ⊓ fx a.2 : Submodule ℂ (Fin n → ℂ)) + 1 < n → p ∉ U a := by
    by_contra hcon
    push Not at hcon
    let s : Finset (Subspace ℂ (Fin n → ℂ)) := (Finset.univ.filter fun a : W × W => finrank ℂ (fx a.1 ⊓ fx a.2 : Submodule ℂ (Fin n → ℂ)) + 1 < n).image U
    have h1 : ⊤ ∈ s := by
      refine Subspace.top_mem_of_biUnion_eq_univ (s := s) (Set.eq_univ_of_forall fun x => ?_)
      obtain ⟨a, ha, hx⟩ := hcon x
      exact Set.mem_biUnion (x := U a) (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩) hx
    obtain ⟨a, ha, hat⟩ := Finset.mem_image.mp h1
    have h2 := (Finset.mem_filter.mp ha).2
    have h3 : finrank ℂ (U a) ≤ finrank ℂ (fx a.1 ⊓ fx a.2 : Submodule ℂ (Fin n → ℂ)) + 1 :=
      (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ((finrank_span_le_card ({q} : Set (Fin n → ℂ))).trans (by simp)) _)
    rw [hat, finrank_top, finrank_fin_fun] at h3
    omega
  obtain ⟨hj0, hj⟩ := natDegree_ln hFs p hFq
  set j := ln p q F with hjdef
  have hcard : Multiset.card j.roots = ∑ i, (d i - 1) := by rw [← hj]; exact Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits j)
  let St : ℂ → Finset W := fun t => Finset.univ.filter fun w => mat w *ᵥ (p + t • q) = p + t • q
  have hSt : ∀ t w, w ∈ St t ↔ mat w *ᵥ (p + t • q) = p + t • q := fun t w => by simp [St]
  have hone : ∀ t, (1 : W) ∈ St t := fun t => (hSt t 1).mpr (by change (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ _ = _; rw [one_mulVec])
  have hloc : ∀ t, j.IsRoot t → j.rootMultiplicity t ≤ ((St t).erase 1).card ∧ ∀ w ∈ (St t).erase 1, IsRefl w := by
    intro t ht
    have hsub : ∀ r ∈ St t, r ≠ 1 → (∀ w ∈ St t, fx r ≤ fx w) ∧ finrank ℂ (fx r) + 1 = n := by
      intro r hr hr1
      have hlt : finrank ℂ (fx r) < n := by
        have h1 := Submodule.finrank_lt (s := fx r) (fun h => hr1 (ComplexParking.mat_ext fun x => mem_fx.mp (by rw [h]; trivial)))
        rwa [finrank_fin_fun] at h1
      have h2 : ∀ w ∈ St t, n ≤ finrank ℂ (fx r ⊓ fx w : Submodule ℂ (Fin n → ℂ)) + 1 := by
        intro w hw
        by_contra hcon
        refine hp (r, w) (by simpa using hcon) ?_
        have h3 : p = (p + t • q) + (-t) • q := by rw [neg_smul, add_neg_cancel_right]
        rw [h3]
        exact Submodule.add_mem_sup ⟨mem_fx.mpr ((hSt t r).mp hr), mem_fx.mpr ((hSt t w).mp hw)⟩ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self q))
      refine ⟨fun w hw => ?_, ?_⟩
      · have h4 := h2 w hw
        have h5 : fx r ⊓ fx w = fx r := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
        exact inf_eq_left.mp h5
      · have h4 := h2 r hr
        rw [inf_idem] at h4; omega
    have hrefl : ∀ w ∈ (St t).erase 1, IsRefl w := by
      intro w hw
      obtain ⟨hw1, hw⟩ := Finset.mem_erase.mp hw
      have h1 := (hsub w hw hw1).2
      have h2 := rank_fx w
      change (1 - mat w).rank = 1
      omega
    refine ⟨?_, hrefl⟩
    obtain ⟨r, hr, hr1⟩ : ∃ r ∈ St t, r ≠ 1 := by
      by_contra hcon; push Not at hcon
      refine (ComplexParking.Jac_ne hfin hf hθ (v := p + t • q) fun w hw => hcon w ((hSt t w).mpr hw)).1 ?_
      rw [← hF, ← ln_eval]; exact ht
    obtain ⟨hle, hfr⟩ := hsub r hr hr1
    have hqr : q ∉ fx r := fun h => hr1 (hq r (mem_fx.mp h))
    obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top (fx r) (lt_top_iff_ne_top.mpr fun h => hqr (by rw [h]; trivial))
    have hker : fx r = LinearMap.ker φ := by
      refine Submodule.eq_of_le_of_finrank_le hφ ?_
      have h1 := Submodule.finrank_lt (s := LinearMap.ker φ) (fun h => hφ0 (LinearMap.ker_eq_top.mp h))
      rw [finrank_fin_fun] at h1; omega
    have hφq : φ q ≠ 0 := fun h => hqr (by rw [hker]; exact h)
    let y : Fin n → ℂ := fun i => φ (fun k => if i = k then 1 else 0) / φ q
    have hy : ∀ x, y ⬝ᵥ x = φ x / φ q := fun x => by
      rw [LinearMap.pi_apply_eq_sum_univ φ x, Finset.sum_div, dotProduct]
      exact Finset.sum_congr rfl fun i _ => by simp only [y, smul_eq_mul]; ring
    have hyk : ∀ x, y ⬝ᵥ x = 0 → x ∈ fx r := fun x hx => by
      rw [hker, LinearMap.mem_ker]
      rw [hy, div_eq_zero_iff] at hx; exact hx.resolve_right hφq
    have hmain := jac_order hf p q t (St t) (hSt t) (y := y)
      (by rw [hy, show φ (p + t • q) = 0 from by have h1 : p + t • q ∈ fx r := mem_fx.mpr ((hSt t r).mp hr); rwa [hker] at h1, zero_div])
      (by rw [hy, div_self hφq]) (fun w hw x hx => mem_fx.mp (hle w hw (hyk x hx))) hr hr1
    rw [Finset.card_erase_of_mem (hone t)]
    have h1 : j.rootMultiplicity t < (St t).card := by
      by_contra h; push Not at h
      exact hmain ((Polynomial.le_rootMultiplicity_iff hj0).mp h)
    omega
  have hdisj : ∀ t ∈ j.roots.toFinset, ∀ t' ∈ j.roots.toFinset, t ≠ t' → Disjoint ((St t).erase 1) ((St t').erase 1) := by
    intro t _ t' _ htt
    rw [Finset.disjoint_left]
    intro w hw hw'
    obtain ⟨hw1, hw⟩ := Finset.mem_erase.mp hw
    obtain ⟨-, hw'⟩ := Finset.mem_erase.mp hw'
    have h1 := (hSt t w).mp hw
    have h2 := (hSt t' w).mp hw'
    refine hw1 (hq w ?_)
    have h3 : (t - t') • (mat w *ᵥ q) = (t - t') • q := by
      have h4 : mat w *ᵥ ((p + t • q) - (p + t' • q)) = (p + t • q) - (p + t' • q) := by rw [mulVec_sub, h1, h2]
      rw [add_sub_add_left_eq_sub, ← sub_smul, mulVec_smul] at h4
      exact h4
    exact smul_right_injective _ (sub_ne_zero.mpr htt) h3
  rw [← hcard, ← Multiset.toFinset_sum_count_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc ∑ t ∈ j.roots.toFinset, j.roots.count t ≤ ∑ t ∈ j.roots.toFinset, ((St t).erase 1).card :=
        Finset.sum_le_sum fun t ht => by
          rw [Polynomial.count_roots]
          exact (hloc t (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp ht))).1
    _ = (j.roots.toFinset.biUnion fun t => (St t).erase 1).card := (Finset.card_biUnion hdisj).symm
    _ ≤ _ := Finset.card_le_card fun w hw => by
        obtain ⟨t, ht, hw⟩ := Finset.mem_biUnion.mp hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hloc t (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp ht))).2 w hw⟩

end Count

/-! ## The degrees from the characteristic polynomial of one element -/
section Degrees

variable {W : Subgroup (GL (Fin n) ℂ)}

theorem jac_mul {f : Fin n → Sn n} {d : Fin n → ℕ} (hf : BasicInv W f d) (w : W) (x : Fin n → ℂ) : Jac f (mat w *ᵥ x) * mat w = Jac f x := by
  refine Matrix.ext fun i k => ?_
  have h1 : cmp (mat w) (f i) = f i := MvPolynomial.funext fun z => by rw [cmp_eval]; exact hf.inv i w z
  have h2 := congrArg (fun P => eval x (pderiv k P)) h1
  simp only [pderiv_cmp, map_sum, map_mul, eval_C, cmp_eval] at h2
  rw [Matrix.mul_apply]
  refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) h2
  exact mul_comm _ _

theorem exists_perm {α : Type} [DecidableEq α] (a b : Fin n → α) (h : Finset.univ.val.map a = Finset.univ.val.map b) : ∃ σ : Equiv.Perm (Fin n), ∀ i, b (σ i) = a i := by
  have hc : ∀ z, Fintype.card {i // a i = z} = Fintype.card {i // b i = z} := fun z => by
    have h1 := congrArg (Multiset.count z) h
    rw [Multiset.count_map, Multiset.count_map] at h1
    have h2 : ∀ g : Fin n → α, Fintype.card {i // g i = z} = Multiset.card (Multiset.filter (fun i => z = g i) Finset.univ.val) := fun g => by
      rw [Fintype.card_subtype, Finset.card_def, Finset.filter_val]
      congr 1; exact Multiset.filter_congr fun i _ => eq_comm
    rw [h2, h2, h1]
  let E : ∀ z, {i // a i = z} ≃ {i // b i = z} := fun z => Fintype.equivOfCardEq (hc z)
  let s : Fin n → Fin n := fun i => (E (a i) ⟨i, rfl⟩ : Fin n)
  have h1 : ∀ i, b (s i) = a i := fun i => (E (a i) ⟨i, rfl⟩).2
  have h2 : ∀ j z (hz : a j = z), (E z ⟨j, hz⟩ : Fin n) = s j := by rintro j _ rfl; rfl
  have hinj : Function.Injective s := by
    intro i j hij
    have h3 : a i = a j := by rw [← h1, ← h1 j, hij]
    have h4 : (E (a j) ⟨i, h3⟩ : Fin n) = E (a j) ⟨j, rfl⟩ := by rw [h2, h2, hij]
    exact congrArg Subtype.val ((E (a j)).injective (Subtype.ext h4))
  exact ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.mp hinj), h1⟩

theorem basicInv_perm {f : Fin n → Sn n} {d : Fin n → ℕ} (hf : BasicInv W f d) (σ : Equiv.Perm (Fin n)) : BasicInv W (f ∘ σ) (d ∘ σ) := by
  refine ⟨fun i => hf.hom (σ i), fun i => hf.inv (σ i), fun p hp => ?_⟩
  obtain ⟨q, hq⟩ := hf.gen p hp
  refine ⟨rename σ.symm q, ?_⟩
  rw [aeval_rename, hq]; congr 2; funext i; simp

open Polynomial in
/-- the characteristic polynomial of an element with a regular eigenvector (Springer) -/
theorem charpoly_regular {f : Fin n → Sn n} {d : Fin n → ℕ} (hf : BasicInv W f d) {v : Fin n → ℂ} (hJ : (Jac f v).det ≠ 0) {ρ : ℂ} (hρ : ρ ≠ 0) {c : W} (hc : mat c *ᵥ v = ρ • v) :
    (mat c).charpoly = ∏ i, (Polynomial.X - Polynomial.C (ρ⁻¹ ^ (d i - 1))) := by
  have h1 := jac_mul hf c v
  rw [hc, Jac_smul hf.hom] at h1
  obtain ⟨U, hU⟩ : IsUnit (Jac f v) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hJ)
  rw [← hU] at h1
  have h2 : (diagonal fun i => ρ⁻¹ ^ (d i - 1)) * (diagonal fun i => ρ ^ (d i - 1)) = (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; rw [← mul_pow, inv_mul_cancel₀ hρ, one_pow]
  have h3 : (U : Matrix (Fin n) (Fin n) ℂ) * mat c * (U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) = diagonal fun i => ρ⁻¹ ^ (d i - 1) := by
    have h4 : (U : Matrix (Fin n) (Fin n) ℂ) * mat c = (diagonal fun i => ρ⁻¹ ^ (d i - 1)) * (U : Matrix (Fin n) (Fin n) ℂ) := by
      calc (U : Matrix (Fin n) (Fin n) ℂ) * mat c = ((diagonal fun i => ρ⁻¹ ^ (d i - 1)) * (diagonal fun i => ρ ^ (d i - 1))) * (U * mat c) := by rw [h2, one_mul]
        _ = (diagonal fun i => ρ⁻¹ ^ (d i - 1)) * ((diagonal fun i => ρ ^ (d i - 1)) * U * mat c) := by simp only [mul_assoc]
        _ = _ := by rw [h1]
    rw [h4, mul_assoc, Units.mul_inv, mul_one]
  rw [← Matrix.charpoly_units_conj U (mat c), ← Matrix.coe_units_inv, h3, Matrix.charpoly_of_upperTriangular _ (Matrix.blockTriangular_diagonal _)]
  exact Finset.prod_congr rfl fun i _ => by rw [diagonal_apply_eq]

/-- **The degrees from one element and a bound for the number of the reflections.** Let `W` be a finite irreducible reflection group, let `v` be on no mirror and `c v = ρ v` with `c` in `W` and `ρ` a primitive `h`-th root of unity.
Let the eigenvalues of `c` be the numbers `ρ^(1 - m_i)` with `1 ≤ m_i ≤ h`. If `W` has less than `h + ∑ (m_i - 1)` reflections, then the `m_i` are the degrees of `W`. No invariant is needed. -/
theorem degrees_of_count (hW : IsCRG W) {h : ℕ} {ρ : ℂ} (hρ : IsPrimitiveRoot ρ h) {m : Fin n → ℕ} (h1 : ∀ i, 1 ≤ m i) (hmh : ∀ i, m i ≤ h)
    {v : Fin n → ℂ} (hv : ∀ r : W, IsRefl r → mat r *ᵥ v ≠ v) {c : W} (hc : mat c *ᵥ v = ρ • v) (hχ : (mat c).charpoly = ∏ i, (Polynomial.X - Polynomial.C (ρ⁻¹ ^ (m i - 1))))
    (hN : Nat.card {r : W // IsRefl r} < h + ∑ i, (m i - 1)) : IsDegrees W m := by
  classical
  obtain ⟨f, d, θ, ds, hf, hθ⟩ := ComplexParking.exists_basic hW.toIsFinIrr hW.gen
  have hpos := ComplexParking.deg_pos hW.finite hf hθ
  have hle := sum_le hW.finite hf hθ
  have hv' := (ComplexParking.reg_iff_mirror hW.finite ⟨f, d, θ, ds, hf, hθ⟩ v).mpr hv
  have hh : 0 < h := by
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · have hn : ∀ i : Fin n, False := fun i => by have := h1 i; have := hmh i; omega
      have : ∑ i, (m i - 1) = 0 := Finset.sum_eq_zero fun i _ => (hn i).elim
      omega
    · exact h0
  have hρ0 : ρ ≠ 0 := hρ.ne_zero hh.ne'
  have h2 := (charpoly_regular hf (ComplexParking.Jac_ne hW.finite hf hθ hv').1 hρ0 hc).symm.trans hχ
  have h3 : ∀ a : Fin n → ℂ, (∏ i, (Polynomial.X - Polynomial.C (a i))).roots = Finset.univ.val.map a := fun a => by
    have := Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map a)
    rwa [Multiset.map_map] at this
  have h4 := congrArg Polynomial.roots h2
  rw [h3, h3] at h4
  obtain ⟨σ, hσ⟩ := exists_perm _ _ h4
  have h5 : ∀ i, d i = m (σ i) ∨ m (σ i) + h ≤ d i := by
    intro i
    have h6 : ρ⁻¹ ^ (m (σ i) - 1) = ρ⁻¹ ^ (d i - 1) := hσ i
    have a1 := h1 (σ i); have a2 := hmh (σ i); have a3 := hpos i
    rcases le_or_gt (m (σ i)) (d i) with h7 | h7
    · have h8 : ρ⁻¹ ^ (d i - m (σ i)) = 1 := by
        rw [show d i - 1 = (d i - m (σ i)) + (m (σ i) - 1) by omega, pow_add] at h6
        exact mul_right_cancel₀ (pow_ne_zero _ (inv_ne_zero hρ0)) (h6.symm.trans (one_mul _).symm)
      have h9 := (hρ.inv.pow_eq_one_iff_dvd _).mp h8
      rcases Nat.eq_zero_or_pos (d i - m (σ i)) with h10 | h10
      · left; omega
      · right; have := Nat.le_of_dvd h10 h9; omega
    · have := hρ.inv.pow_inj (by omega) (by omega) h6
      omega
  have h6 : ∀ i, d i = m (σ i) := by
    intro i0
    refine (h5 i0).resolve_right fun h7 => ?_
    have h8 : ∑ i, ((m (σ i) - 1) + if i = i0 then h else 0) ≤ ∑ i, (d i - 1) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have a1 := h1 (σ i)
      split_ifs with hi
      · subst hi; omega
      · rcases h5 i with h9 | h9 <;> omega
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i0, ite_eq_left (Finset.mem_univ i0), Equiv.sum_comp σ fun i => m i - 1] at h8
    omega
  refine ⟨f ∘ σ.symm, ?_⟩
  have h7 : d ∘ σ.symm = m := funext fun i => by rw [Function.comp, h6, Equiv.apply_symm_apply]
  rw [← h7]; exact basicInv_perm hf σ.symm

/-- **The condition (D) from one product of reflections and a bound for the number of the reflections.** In addition, let `c` be a product of `n` reflections. Then `W` satisfies (D) for `h`. -/
theorem duality_of_count (hW : IsCRG W) {h : ℕ} (hh : 0 < h) {ρ : ℂ} (hρ : IsPrimitiveRoot ρ h) {m : Fin n → ℕ} (h1 : ∀ i, 1 ≤ m i) (hmh : ∀ i, m i ≤ h)
    {v : Fin n → ℂ} (hv : ∀ r : W, IsRefl r → mat r *ᵥ v ≠ v) {t : Fin n → W} (ht : ∀ i, IsRefl (t i)) (hc : mat (List.ofFn t).prod *ᵥ v = ρ • v)
    (hχ : (mat (List.ofFn t).prod).charpoly = ∏ i, (Polynomial.X - Polynomial.C (ρ⁻¹ ^ (m i - 1))))
    (hN : Nat.card {r : W // IsRefl r} < h + ∑ i, (m i - 1)) : IsDuality W h ∧ IsDegrees W m := by
  have hdeg := degrees_of_count hW hρ h1 hmh hv hc hχ hN
  obtain ⟨-, ds, hds⟩ := ComplexParking.exists_degrees hW
  refine ⟨?_, hdeg⟩
  rw [ComplexParking.duality_iff_lists hW hdeg hds]
  exact (ComplexParking.reflection_A hW hh hρ hdeg hds).mpr ⟨(List.ofFn t).prod, hρ, ⟨m, hdeg, hmh⟩, ⟨v, hv, hc⟩, t, ht, rfl⟩

end Degrees

end StrongParking.MirrorCount
