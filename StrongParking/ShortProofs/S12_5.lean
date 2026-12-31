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
# Proposition 12.6

This file proves Proposition 12.6 by the proof that the paper prints. The statement is the one of `Statements.lean`. The file does not use the other proof of
Proposition 12.6 in the library; it uses library theorems for other statements.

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
Put D = kh + 1, u ∧ v = u_1 v_2 - u_2 v_1. By (D), d*_1 = h - d_1 and d*_2 = h - d_2 = 0, d_2 = h, and d_1 < h by Lemma 4.2. So the
basic fields can be taken as ξ of the degree h + 1 - d_1 and the identity. Every equivariant map of the degree D is
    T = g ξ + g' id,    β(x) = T(x) ∧ x = g(x) β_0(x),    β_0(x) = ξ(x) ∧ x,
with invariants g, g' of the degrees (k - 1)h + d_1 and kh, or 0. By Lemma 4.1 the zeros of β_0 are the mirrors.

The criterion. If T is a system, then β is not 0: g = 0 would give a radial map g' id, which has a zero besides 0. By the argument
with homogeneity in the proof of Proposition 12.2 the zeros of β are the lines through the fixed points that are not 0, and T is
reduced if and only if β has only simple zeros in the projective line.

The cases k = 1, and k = 2 with d_1 not dividing h. The degree of g is d_1, or h + d_1. The only monomials f_1^a f_2^b of these
degrees are f_1, and f_1 f_2: a d_1 + b h = h + d_1 with b = 0 would give that d_1 divides h. So β is determined up to a
nonzero factor, the same for all systems. The system Θ_k is reduced (Propositions 5.7 and 5.9), so its β has simple zeros.
So every system is reduced.

Scaling on the mirrors. Suppose that d_1 does not divide h. Let y be a nonzero point on a mirror. Then V^{W_y} = ℂy, so by
Lemma 4.8(1) the roots of π(y) are 0 and one number t that is not 0. First, f_2(y) is not 0. Otherwise a primitive d_1-th root of
unity λ has λ*π(y) = π(y), because λ^{d_1} = 1 and the second coordinate is 0. But λ* multiplies the roots by λ^h, and
λ^h is not 1. Second, det U(s) is a monic polynomial of the degree 2 in s_2 and has the weight 2h. A term linear in s_2 would
have a coefficient of the weight h in s_1 alone, against the assumption on d_1. So det U(s) = s_2² + c s_1^{2h/d_1}, with the
second term only if d_1 divides 2h. As det U(π(y)) = 0 and f_2(y) is not 0, the second term is there. So d_1 divides 2h.

The other cases. Put
    g = f_1^e with e = 1 + (k - 1)h/d_1, if d_1 divides (k - 1)h;    g = f_1 f_2^{k-1} otherwise.
In the first case e > 1, since k > 1. In the second case d_1 does not divide h, so d_1 divides 2h, so k - 1 is odd and k is even;
k = 2 is excluded, so k >= 4 and k - 1 >= 3. So g, and with it β = g β_0, has a multiple zero in the projective line.
Now choose g' = b' f_2^k + b f_1^{kh/d_1}, without the second term if d_1 does not divide kh. The form β does not depend on g'. A
nonzero zero of T is a zero of g β_0, so it lies on one of finitely many lines ℂy. On each such line one of the monomials of g' is not
0 at y: if both are available, this holds because π(y) is not 0. If the second one is omitted, then d_1 does not divide kh; so d_1
does not divide h, and k is odd because d_1 divides 2h. Then k - 1 is even, d_1 divides (k - 1)h, and g = f_1^e. If f_1(y) = 0, then
f_2(y) is not 0; if y is on a mirror, f_2(y) is not 0 by the scaling. On the line ℂy the vector g(y) ξ(y) is a multiple of
y, so T(y) = 0 is one affine condition on (b, b') whose linear part is not 0. Choose (b, b') outside these finitely many lines
of the parameter plane. Then T has only the zero 0. So T is a system, and it is not reduced.

The text after the proposition. For G(m, 1, 2) the degrees are m and 2m, so d_1 divides h = 2m, and every system is reduced
if and only if k = 1. For the degrees 4 and 6, d_1 = 4 does not divide h = 6, and every system is reduced if and only if
k <= 2.

=== THE LEAN PROOF
`reduced_iff_simple` and the lemmas before it are the criterion; `common_wedge` and `simple_low` are the first cases;
`mirror_roots`, `det_weight`, `mirror_scale`, `last_mirror` and `dvd_double` are the scaling on the mirrors; `double_zero`,
`avoid_lines`, `radial_correction` and `other_cases` are the other cases.

=== FIDELITY
The printed statement:
Let $n = 2$. Every system of degree $kh+1$ is reduced if and only if $k = 1$, or $k = 2$ and $d_1$ does not divide $h$.

The Lean statements in words (these are the words of the list in `Statements.lean`, and names of lemmas in them refer to that list):
* rank_two_short : Let W be a finite irreducible non-trivial subgroup of GL_2(C) generated by its reflections, with basic invariants and basic fields such that d_i + d*_i = h for all i, d = (d_1, d_2) a list of its degrees, and k >= 1. Then every system of degree kh + 1 is reduced if and only if k = 1, or k = 2 and min(d_1, d_2) does not divide h.
  It has the type of the theorem rank_two of the file `Statements.lean`; the last lines of this file check this.
* Gm12_short : Let m >= 2 and k >= 1. For W = G(m, 1, 2) (monomial 2 x 2 matrices whose entries are m-th roots of unity) every system of degree k 2m + 1 is reduced if and only if k = 1.
  It has the type of the theorem Gm12 of the file `Statements.lean`; the last lines of this file check this.
* degrees_four_six_short : Let W be a finite irreducible non-trivial subgroup of GL_2(C) generated by its reflections, with basic invariants and basic fields such that d_i + d*_i = 6 for i = 1, 2, with the degrees (4, 6), and k >= 1. Then every system of degree 6k + 1 is reduced if and only if k <= 2.
  It has the type of the theorem degrees_four_six of the file `Statements.lean`; the last lines of this file check this.

Differences between the Lean statements and the printed statement:
- `min (d 0) (d 1)` is `d_1` of the paper.
- `Gm12` and `degrees_four_six` are cases from the text after the proposition: the groups `G(d,1,2)`, and every group with the degrees 4 and 6. That `G_4` has these degrees is cited in the paper and is not in Lean. The other groups of that list have no Lean statement.
No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ShortProofs.S12_5

open MvPolynomial Matrix
open NONREAL
open ComplexParking (mat IsFinIrr IsCRG IsDuality IsDegrees IsEquiv VT IsInv IsRefl)
open PARKDEGEN (EqMaps IsSystem RedSys)
open NCL NCL.CRG

private abbrev Plane := Fin 2 → ℂ
private abbrev Form₂ := MvPolynomial (Fin 2) ℂ

private noncomputable def wedgeForm (T : Fin 2 → Form₂) : Form₂ :=
  T 0 * X 1 - T 1 * X 0

private def SimpleLines (B : Form₂) : Prop :=
  ∀ v : Plane, v ≠ 0 → eval v B = 0 → ∀ u : Plane, de v u B = 0 →
    v 0 * u 1 - v 1 * u 0 = 0

private theorem transverseDir {v : Plane} (hv : v ≠ 0) :
    ∃ u : Plane, v 0 * u 1 - v 1 * u 0 ≠ 0 := by
  by_cases h : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun h1 => hv (funext (Fin.forall_fin_two.mpr ⟨h, h1⟩))
    exact ⟨![1, 0], by simp [h1]⟩
  · exact ⟨![0, 1], by simp [h]⟩

private theorem wedge_eval (T : Fin 2 → Form₂) (v : Plane) :
    eval v (wedgeForm T) = eval v (T 0) * v 1 - eval v (T 1) * v 0 := by
  simp [wedgeForm]

private theorem wedge_deriv (T : Fin 2 → Form₂) (v u : Plane) (l : ℂ)
    (hv : ∀ i, eval v (T i) = l * v i) :
    de v u (wedgeForm T) =
      (de v u (T 0) - l * u 0) * v 1 - (de v u (T 1) - l * u 1) * v 0 := by
  rw [wedgeForm, sub_eq_add_neg, NCL.de_add, NONREAL.de_neg, NCL.de_mul,
    NCL.de_mul, NCL.de_X, NCL.de_X, eval_X, eval_X, hv, hv]
  ring

private theorem wedge_factor {T ξ : Fin 2 → Form₂} {g f : Form₂}
    (h : ∀ i, T i = ξ i * g + X i * f) :
    wedgeForm T = g * wedgeForm ξ := by
  unfold wedgeForm
  rw [h, h]
  ring

private theorem simple_scale (B : Form₂) {c : ℂ} (hc : c ≠ 0) :
    SimpleLines (C c * B) ↔ SimpleLines B := by
  simp only [SimpleLines, map_mul, eval_C, NCL.de_mul, NCL.de_C, zero_mul,
    zero_add, mul_eq_zero, hc, false_or]

variable {W : Subgroup (GL (Fin 2) ℂ)}

private theorem reduced_iff_simple {N : ℕ} (hN : 0 < N) (T : EqMaps W (N + 1))
    (hT : IsSystem W (N + 1) T.1) :
    T ∈ RedSys W (N + 1) ↔ SimpleLines (wedgeForm T.1) := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  constructor
  · intro hr v hv hz u hu
    rw [wedge_eval] at hz
    obtain ⟨l, hl⟩ := prop_of_cross (y := fun i => eval v (T.1 i)) hv hz
    have he : ∀ i, eval v (T.1 i) = l * v i := fun i => congrFun hl i
    have hl0 : l ≠ 0 := fun h => hv (hT.2 v fun i => by rw [he, h, zero_mul])
    rw [wedge_deriv T.1 v u l he] at hu
    obtain ⟨a, ha⟩ := prop_of_cross
      (y := fun i => de v u (T.1 i) - l * u i) hv hu
    let s := -a / ((N : ℂ) * l)
    have hs : s * ((N : ℂ) * l) = -a := div_mul_cancel₀ _ (mul_ne_zero hn hl0)
    have heig : u + s • v = 0 := red_line hN T hr hl0 he fun i => by
      have hi : de v u (T.1 i) - l * u i = a * v i := congrFun ha i
      rw [de_lin, de_euler (T.2.1 i), he, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      linear_combination hi + v i * hs
    rw [eq_neg_of_add_eq_zero_left heig]
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · intro hs
    refine ⟨hT, fun v hv u hu => ?_⟩
    rw [jac_de] at hu
    have hd : ∀ i, de v u (T.1 i) = u i := fun i => congrFun hu i
    by_cases hv0 : v = 0
    · subst v
      funext i
      have h := de_homog (T.2.1 i) 0 0 u
      rw [smul_zero, zero_pow hN.ne', zero_mul] at h
      exact (hd i).symm.trans h
    have he : ∀ i, eval v (T.1 i) = 1 * v i := fun i => by rw [one_mul]; exact hv i
    have hz : eval v (wedgeForm T.1) = 0 := by rw [wedge_eval, he, he]; ring
    have du : de v u (wedgeForm T.1) = 0 := by
      rw [wedge_deriv T.1 v u 1 he, hd, hd]
      ring
    have hc := hs v hv0 hz u du
    obtain ⟨a, ha⟩ := prop_of_cross (y := u) hv0 (by linear_combination -hc)
    funext i
    have hi := hd i
    have hd' := de_lin v 0 v a (T.1 i)
    rw [zero_add, ← ha, de_euler (T.2.1 i), he] at hd'
    have h0 : de v 0 (T.1 i) = 0 := by simp [de]
    rw [h0] at hd'
    have hau : u i = a * v i := congrFun ha i
    exact (mul_eq_zero.mp (show (N : ℂ) * u i = 0 from by
      push_cast at hd'
      linear_combination hi - hd' + ((N : ℂ) + 1) * hau)).resolve_left hn

-- Use the affine chart v + t • w together with its point at infinity.
private theorem finite_lines {B : Form₂} {n : ℕ} (hB : B.IsHomogeneous n)
    {v : Plane} (hv : v ≠ 0) (hb : eval v B ≠ 0) :
    ∃ S : Finset Plane, ∀ y : Plane, y ≠ 0 → eval y B = 0 →
      ∃ z ∈ S, ∃ a : ℂ, a ≠ 0 ∧ y = a • z := by
  classical
  obtain ⟨w, hw⟩ := transverseDir hv
  let P := onLine B v w
  have hp : P ≠ 0 := by
    intro e
    have h : P.eval 0 = 0 := by rw [e, Polynomial.eval_zero]
    change (onLine B v w).eval 0 = 0 at h
    rw [onLine_eval, zero_smul, add_zero] at h
    exact hb h
  refine ⟨insert w (P.roots.toFinset.image fun t => v + t • w), ?_⟩
  intro y hy hz
  let a := (y 0 * w 1 - y 1 * w 0) / (v 0 * w 1 - v 1 * w 0)
  let b := (v 0 * y 1 - v 1 * y 0) / (v 0 * w 1 - v 1 * w 0)
  have h : y = a • v + b • w := by
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
      simp only [a, b, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hw] <;> ring
  by_cases ha : a = 0
  · rw [ha, zero_smul, zero_add] at h
    exact ⟨w, Finset.mem_insert_self _ _, b, fun e => hy (by rw [h, e, zero_smul]), h⟩
  · have e : y = a • (v + (b / a) • w) := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ ha]
      exact h
    rw [e, NCL.Dat.hom_eval hB] at hz
    have hr : b / a ∈ P.roots := by
      apply (Polynomial.mem_roots hp).mpr
      change (onLine B v w).eval (b / a) = 0
      rw [onLine_eval]
      exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ ha)
    exact ⟨v + (b / a) • w, Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨b / a, Multiset.mem_toFinset.mpr hr, rfl⟩), a, ha, e⟩

private theorem low_weight {d h k : ℕ} (hd : 0 < d) (hlt : d < h)
    (hk : k = 1 ∨ k = 2 ∧ ¬ d ∣ h) (i j : ℕ)
    (hij : d * i + h * j = (k - 1) * h + d) : i = 1 ∧ j = k - 1 := by
  have hj : j = k - 1 := by
    rcases hk with rfl | ⟨rfl, hnd⟩
    · cases j with
      | zero => rfl
      | succ j => rw [Nat.mul_succ] at hij; simp at hij; omega
    · have h2 : j < 2 := by
        by_contra! hj
        have he := Nat.mul_le_mul_left h hj
        simp at hij
        omega
      by_cases hj : j = 0
      · rw [hj, mul_zero, add_zero] at hij
        have he : d ∣ (2 - 1) * h + d := ⟨i, hij.symm⟩
        exact (hnd (by simpa using (Nat.dvd_add_left (dvd_refl d)).mp he)).elim
      · omega
  refine ⟨Nat.mul_left_cancel hd ?_, hj⟩
  rw [hj, mul_comm h] at hij
  rw [mul_one]
  omega

section Data

variable [Fintype W] (D : CDat (Fin 2) W) (hR : ∀ w, D.R w = mat w)
  {o : Fin 2} (ho : o ≠ D.last)

include hR ho

private theorem basic_wedge_ne : eval D.v (wedgeForm (D.q o)) ≠ 0 := by
  intro hz
  rw [wedge_eval] at hz
  obtain ⟨c, hc⟩ := prop_of_cross (y := fun i => eval D.v (D.q o i)) D.v_ne hz
  let a : Fin 2 → ℂ := fun j => if j = o then 1 else -c
  apply D.det_Tm_ne D.v D.v_reg
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨a, ?_, ?_⟩
  · intro he
    have h := congrFun he o
    simp [a] at h
  · funext i
    change (∑ j, eval D.v (D.q j i) * a j) = 0
    have hi : eval D.v (D.q o i) = c * D.v i := congrFun hc i
    rw [two_sum D hR ho, D.q_last, eval_X, hi]
    simp only [a, ite_eq_left (rfl : o = o), ite_eq_right ho.symm]
    ring

private theorem common_wedge {k : ℕ} (hk : 1 ≤ k)
    (hl : k = 1 ∨ k = 2 ∧ ¬ D.d o ∣ D.h)
    (T : EqMaps W (k * D.h + 1)) (hT : IsSystem W (k * D.h + 1) T.1) :
    ∃ c : ℂ, c ≠ 0 ∧ wedgeForm T.1 =
      C c * ((D.p o ^ 1 * D.p D.last ^ (k - 1)) * wedgeForm (D.q o)) := by
  obtain ⟨g, f, hg, -, hgh, hfh, h⟩ := normal D hR ho hk T.2
  have hd := D.d_ge o
  obtain ⟨c, hc⟩ := one_mono D hR ho
    (low_weight (d := D.d o) (by omega) (D.d_lt o ho) hl) hg hgh
  refine ⟨c, ?_, by rw [wedge_factor h, hc, mul_assoc]⟩
  intro h0
  obtain ⟨v, hv, hf⟩ := binary_zero (Nat.mul_pos hk D.h_pos) hfh
  apply hv
  apply hT.2
  intro i
  simp [h i, hc, h0, hf]

private theorem simple_low {k : ℕ} (hk : 1 ≤ k)
    (hl : k = 1 ∨ k = 2 ∧ ¬ D.d o ∣ D.h)
    (T : EqMaps W (k * D.h + 1)) (hT : IsSystem W (k * D.h + 1) T.1) :
    T ∈ RedSys W (k * D.h + 1) := by
  have hN := Nat.mul_pos hk D.h_pos
  have hg := ComplexParking.Sieve.good D hR hk
  let S : EqMaps W (k * D.h + 1) := ⟨D.Tp k, hg.hom, hg.equiv⟩
  have hs : S ∈ RedSys W (k * D.h + 1) := (PARKDEGEN.mem_redSys S).mpr hg
  obtain ⟨c, hc, ec⟩ := common_wedge D hR ho hk hl T hT
  obtain ⟨b, hb, eb⟩ := common_wedge D hR ho hk hl S hs.1
  have h := (reduced_iff_simple hN S hs.1).mp hs
  rw [eb, simple_scale _ hb] at h
  rw [reduced_iff_simple hN T hT, ec, simple_scale _ hc]
  exact h


omit hR in
private theorem values_ne {y : Plane} (hy : y ≠ 0) (h : eval y (D.p o) = 0) :
    eval y (D.p D.last) ≠ 0 := by
  intro h'
  apply hy
  apply D.P_eq_zero
  funext j
  by_cases hj : j = o
  · rw [hj]; exact h
  · have hl : j = D.last := by
      by_contra hne
      exact NONREAL.fin2 ho ⟨hj, hne⟩
    rw [hl]; exact h'

/-! ### Scaling on the mirrors -/

omit hR ho in
/-- The matrix of the pencil is not invertible at a point of a mirror. -/
private theorem det_mirror {y : Plane} (hm : ∃ w : W, w ≠ 1 ∧ D.act w y = y) :
    (D.B (D.P y)).det = 0 := by
  obtain ⟨w, hw, h⟩ := hm
  by_contra hn
  exact hw ((D.mem_Q y).mp hn w h)

omit hR ho in
/-- On a mirror the roots of `π(y)` are `0` and a number `t ≠ 0`; the determinant along the last
coordinate is a constant times the quadratic polynomial with these two roots. -/
private theorem mirror_roots {y : Plane} (hy : y ≠ 0) (h0 : (D.B (D.P y)).det = 0) :
    ∃ c t : ℂ, c ≠ 0 ∧ t ≠ 0 ∧ ∀ s : ℂ, (D.B (D.P y + s • D.e)).det = c * (s * (s + t)) := by
  obtain ⟨C, μ, hC, hU⟩ := D.eigC (D.P y)
  have hη := D.det_eta_unit (D.P y)
  have hB : D.B (D.P y) = D.eta (D.P y) * D.U (D.P y) := by
    rw [CDat.U, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hη, Matrix.one_mul]
  -- the determinant along the line, from the diagonal form
  have line (s : ℂ) : (D.B (D.P y + s • D.e)).det = (D.eta (D.P y)).det * ((μ 0 + s) * (μ 1 + s)) := by
    have e : (D.U (D.P y) + s • 1) * C = C * diagonal (fun i => μ i + s) := by
      rw [Matrix.add_mul, hU, Matrix.smul_mul, Matrix.one_mul]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul]
      ring
    have e' := congrArg Matrix.det e
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two, mul_comm] at e'
    have e'' := mul_left_cancel₀ hC.ne_zero e'
    rw [D.B_line, hB, ← e'', ← Matrix.det_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
  have prod : μ 0 * μ 1 = 0 := by
    have e := line 0
    rw [zero_smul, add_zero, h0, add_zero, add_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left hη.ne_zero
  -- not both roots are zero: the Euler field is not killed by the differential of `π`
  have some : ¬ (μ 0 = 0 ∧ μ 1 = 0) := by
    rintro ⟨m0, m1⟩
    have hμ : diagonal μ = 0 := by
      have : μ = 0 := funext (Fin.forall_fin_two.mpr ⟨m0, m1⟩)
      rw [this]
      exact Matrix.diagonal_zero
    rw [hμ, Matrix.mul_zero] at hU
    have hU0 : D.U (D.P y) = 0 := by
      have := congrArg (· * C⁻¹) hU
      simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hC, Matrix.mul_one, Matrix.zero_mul] using this
    rw [hU0, Matrix.mul_zero, D.B_P] at hB
    apply hy
    apply D.P_eq_zero
    funext j
    have e := congrFun (congrFun hB j) D.last
    rw [Matrix.mul_apply] at e
    have eu : (D.d j : ℂ) * eval y (D.p j) = 0 := by
      rw [← de_euler (D.hom j) y, de, Matrix.zero_apply] at *
      rw [← e]
      refine Finset.sum_congr rfl fun s _ => ?_
      change _ = eval y (pderiv s (D.p j)) * eval y (D.q D.last s)
      rw [D.q_last, eval_X]
    have dj := D.d_ge j
    exact (mul_eq_zero.mp eu).resolve_left (by exact_mod_cast (by omega : D.d j ≠ 0))
  rcases mul_eq_zero.mp prod with m | m
  · refine ⟨_, μ 1, hη.ne_zero, fun h => some ⟨m, h⟩, fun s => ?_⟩
    rw [line, m, zero_add, add_comm (μ 1)]
  · refine ⟨_, μ 0, hη.ne_zero, fun h => some ⟨h, m⟩, fun s => ?_⟩
    rw [line, m, zero_add, add_comm (μ 0), mul_comm (s + μ 0)]

omit hR ho in
/-- The determinant has the weight `2h`. -/
private theorem det_weight (l : ℂ) (z : Plane) :
    (D.B (D.sc l z)).det = l ^ (2 * D.h) * (D.B z).det := by
  have d0 := D.d_le 0
  have d1 := D.d_le 1
  rw [Matrix.det_fin_two, Matrix.det_fin_two, D.B_sc, D.B_sc, D.B_sc, D.B_sc]
  have p0 : l ^ (D.d 0 + D.h - D.d 0) = l ^ D.h := by congr 1; omega
  have p1 : l ^ (D.d 1 + D.h - D.d 1) = l ^ D.h := by congr 1; omega
  have p : l ^ (D.d 0 + D.h - D.d 1) * l ^ (D.d 1 + D.h - D.d 0) = l ^ (2 * D.h) := by
    rw [← pow_add]; congr 1; omega
  have q : l ^ D.h * l ^ D.h = l ^ (2 * D.h) := by rw [← pow_add]; congr 1; omega
  rw [p0, p1]
  linear_combination (D.B z 0 0 * D.B z 1 1) * q - (D.B z 0 1 * D.B z 1 0) * p

omit hR in
/-- The quadratic polynomial on a mirror and its behaviour under the numbers `l` with `l^(d₁) = 1`. -/
private theorem mirror_scale {y : Plane} (hy : y ≠ 0) (h0 : (D.B (D.P y)).det = 0) {l : ℂ}
    (hl1 : l ^ D.d o = 1) :
    ∃ t : ℂ, t ≠ 0 ∧ ∀ x : ℂ, (l ^ D.h * x - eval y (D.p D.last)) * (l ^ D.h * x - eval y (D.p D.last) + t) =
      l ^ (2 * D.h) * ((x - eval y (D.p D.last)) * (x - eval y (D.p D.last) + t)) := by
  obtain ⟨c, t, hc, ht, line⟩ := mirror_roots D hy h0
  refine ⟨t, ht, fun x => ?_⟩
  set b := eval y (D.p D.last)
  have move : D.sc l (D.P y + (x - b) • D.e) = D.P y + (l ^ D.h * x - b) • D.e := by
    rw [D.sc_line]
    funext j
    by_cases hj : j = o
    · subst hj
      simp [CDat.sc, CDat.e, hl1, ho]
    · have hj' : j = D.last := by
        by_contra hne
        exact NONREAL.fin2 ho ⟨hj, hne⟩
      subst hj'
      have hb : D.P y D.last = b := rfl
      simp only [CDat.sc, CDat.e, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
        D.d_last, hb]
      ring
  have e := det_weight D l (D.P y + (x - b) • D.e)
  rw [move, line, line] at e
  apply mul_left_cancel₀ hc
  linear_combination e

omit hR in
/-- If `d₁` does not divide `h`, the invariant of the degree `h` is not zero on the mirrors. -/
private theorem last_mirror (hd : ¬ D.d o ∣ D.h) {y : Plane} (hy : y ≠ 0)
    (h0 : (D.B (D.P y)).det = 0) : eval y (D.p D.last) ≠ 0 := by
  intro hb
  have d0 := D.d_ge o
  have prim := Complex.isPrimitiveRoot_exp (D.d o) (by omega)
  have l0 := prim.ne_zero (by omega)
  obtain ⟨t, ht, e⟩ := mirror_scale D ho hy h0 prim.pow_eq_one
  set l := Complex.exp (2 * Real.pi * Complex.I / D.d o)
  have e1 := e 1
  rw [hb, two_mul, pow_add] at e1
  apply hd
  apply prim.dvd_of_pow_eq_one
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero D.h l0) ht)
  linear_combination -e1

/-- If `d₁` does not divide `h`, then it divides `2h`: the determinant has no linear term in the
last coordinate, so a pure power of the first coordinate occurs. -/
private theorem dvd_double (hW : IsCRG W) (hd : ¬ D.d o ∣ D.h) : D.d o ∣ 2 * D.h := by
  obtain ⟨y, hy, hm⟩ : ∃ y : Plane, y ≠ 0 ∧ ∃ w : W, w ≠ 1 ∧ D.act w y = y := by
    obtain ⟨r, hr⟩ : ∃ r : W, IsRefl r := by
      by_contra! h
      have h1 : {r : W | IsRefl r} = ∅ := Set.eq_empty_of_forall_notMem h
      have h2 := hW.gen
      rw [h1, Subgroup.closure_empty] at h2
      obtain ⟨w, hw⟩ := hW.nontriv
      exact hw (Subgroup.mem_bot.mp (h2 ▸ Subgroup.mem_top w))
    have rk : (1 - mat r).rank = 1 := hr
    have det0 : (1 - mat r).det = 0 := by
      by_contra hn
      rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)),
        Fintype.card_fin] at rk
      omega
    obtain ⟨y, hy, e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr det0
    refine ⟨y, hy, r, ?_, ?_⟩
    · rintro rfl
      rw [show mat (1 : W) = 1 from rfl, sub_self, Matrix.rank_zero] at rk
      exact zero_ne_one rk
    · rw [sub_mulVec, one_mulVec, sub_eq_zero] at e
      rw [Rp.act_apply, hR, ← e]
  have h0 := det_mirror D hm
  have hb := last_mirror D ho hd hy h0
  have d0 := D.d_ge o
  have prim := Complex.isPrimitiveRoot_exp (D.d o) (by omega)
  have l0 := prim.ne_zero (by omega)
  obtain ⟨t, -, e⟩ := mirror_scale D ho hy h0 prim.pow_eq_one
  set l := Complex.exp (2 * Real.pi * Complex.I / D.d o)
  set b := eval y (D.p D.last)
  have L0 : l ^ D.h ≠ 0 := pow_ne_zero _ l0
  have L1 : l ^ D.h ≠ 1 := fun h => hd (prim.dvd_of_pow_eq_one _ h)
  have linear : t - 2 * b = 0 := by
    have e1 := e 1
    have e2 := e (-1)
    rw [two_mul, pow_add] at e1 e2
    have : (l ^ D.h * (1 - l ^ D.h)) * (t - 2 * b) = 0 := by linear_combination (e1 - e2) / 2
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero L0 (sub_ne_zero.mpr (Ne.symm L1)))
  have e0 := e 0
  apply prim.dvd_of_pow_eq_one
  apply mul_left_cancel₀ (pow_ne_zero 2 hb)
  linear_combination e0 + (b - l ^ (2 * D.h) * b) * linear

/-! ### The other cases -/

omit [Fintype W] D hR ho in
/-- A binary form with a square factor of positive degree has a multiple projective zero. -/
private theorem double_zero {a b : Form₂} {n m : ℕ} (ha : a.IsHomogeneous n) (hn : 0 < n) :
    ¬ SimpleLines (a ^ (m + 1 + 1) * b) := by
  intro hs
  obtain ⟨v, hv, hz⟩ := binary_zero hn ha
  obtain ⟨u, hu⟩ := transverseDir hv
  apply hu
  refine hs v hv (by rw [map_mul, map_pow, hz, zero_pow (by omega), zero_mul]) u ?_
  rw [NCL.de_mul, NONREAL.de_pow, map_pow, hz, zero_pow (by omega), zero_pow (by omega)]
  ring

omit [Fintype W] D hR ho in
/-- Finitely many proper affine lines do not cover the plane of the coefficients. -/
private theorem avoid_lines (S : Finset Plane) (α β γ : Plane → ℂ) :
    ∃ b' b : ℂ, ∀ z ∈ S, (α z ≠ 0 ∨ β z ≠ 0) → b' * α z + b * β z + γ z ≠ 0 := by
  classical
  obtain ⟨b', h'⟩ := Infinite.exists_notMem_finset (S.image fun z => -γ z / α z)
  obtain ⟨b, h⟩ := Infinite.exists_notMem_finset (S.image fun z => -(b' * α z + γ z) / β z)
  refine ⟨b', b, fun z hz hne e => ?_⟩
  by_cases hβ : β z = 0
  · have hα := hne.resolve_right (not_not.mpr hβ)
    apply h'
    refine Finset.mem_image.mpr ⟨z, hz, ?_⟩
    rw [div_eq_iff hα]
    rw [hβ] at e
    linear_combination -e
  · apply h
    refine Finset.mem_image.mpr ⟨z, hz, ?_⟩
    rw [div_eq_iff hβ]
    linear_combination -e

/-- The radial correction. Let `g` be an invariant and `m₁`, `m₂` two invariants of the degree of
the radial coefficient such that one of them is not zero at each non-zero zero of `g β₀`. Then
some combination gives a system with the binary form `g β₀`. -/
private theorem radial_correction {k : ℕ} (hk : 1 ≤ k) {g m₁ m₂ : Form₂} (g0 : g ≠ 0)
    (hg : g.IsHomogeneous ((k - 1) * D.h + D.d o)) (h₁ : m₁.IsHomogeneous (k * D.h))
    (h₂ : m₂.IsHomogeneous (k * D.h)) (ig : IsInv W g) (i₁ : IsInv W m₁) (i₂ : IsInv W m₂)
    (ne : ∀ y : Plane, y ≠ 0 → eval y g = 0 ∨ eval y (wedgeForm (D.q o)) = 0 →
      eval y m₁ ≠ 0 ∨ eval y m₂ ≠ 0) :
    ∃ T : EqMaps W (k * D.h + 1), IsSystem W (k * D.h + 1) T.1 ∧
      wedgeForm T.1 = g * wedgeForm (D.q o) := by
  classical
  have dl := D.d_le o
  have d0 := D.d_ge o
  let β := g * wedgeForm (D.q o)
  have hβ0 : (wedgeForm (D.q o)).IsHomogeneous (D.h + 1 - D.d o + 1) :=
    ((D.qhom o 0).mul (isHomogeneous_X ℂ (1 : Fin 2))).sub
      ((D.qhom o 1).mul (isHomogeneous_X ℂ (0 : Fin 2)))
  have hβ : β.IsHomogeneous (k * D.h + 1 + 1) := by
    have h := hg.mul hβ0
    rwa [show (k - 1) * D.h + D.d o + (D.h + 1 - D.d o + 1) = k * D.h + 1 + 1 by
      obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.succ_mul]; omega] at h
  have βne : β ≠ 0 := mul_ne_zero g0 fun h => basic_wedge_ne D hR ho (by rw [h, map_zero])
  obtain ⟨v, hv⟩ : ∃ v, eval v β ≠ 0 := by
    by_contra! h
    exact βne (MvPolynomial.funext fun x => by rw [h, map_zero])
  have v0 : v ≠ 0 := by
    rintro rfl
    apply hv
    have h := NCL.Dat.hom_eval hβ 0 0
    rwa [smul_zero, zero_pow (by omega), zero_mul] at h
  obtain ⟨S, hS⟩ := finite_lines hβ v0 hv
  -- on a line of the zero set `g ξ` is a multiple of the vector
  have mult (z : Plane) : ∃ a : ℂ, z ≠ 0 → eval z β = 0 → ∀ i, eval z (D.q o i) * eval z g = a * z i := by
    by_cases hz : z ≠ 0 ∧ eval z β = 0
    · obtain ⟨a, ha⟩ := prop_of_cross (y := fun i => eval z (D.q o i) * eval z g) hz.1 (by
        have h := hz.2
        rw [map_mul, wedge_eval] at h
        linear_combination h)
      exact ⟨a, fun _ _ i => congrFun ha i⟩
    · exact ⟨0, fun h h' => (hz ⟨h, h'⟩).elim⟩
  choose a ha using mult
  obtain ⟨b', b, hb⟩ := avoid_lines S (fun z => eval z m₁) (fun z => eval z m₂) a
  let f := C b' * m₁ + C b * m₂
  let T (i : Fin 2) : Form₂ := D.q o i * g + X i * f
  have hf : f.IsHomogeneous (k * D.h) := by
    have h := (isHomogeneous_C (Fin 2) b').mul h₁
    have h' := (isHomogeneous_C (Fin 2) b).mul h₂
    rw [zero_add] at h h'
    exact h.add h'
  have homT (i : Fin 2) : (T i).IsHomogeneous (k * D.h + 1) := by
    have h := (D.qhom o i).mul hg
    have h' := (isHomogeneous_X ℂ i).mul hf
    rw [show D.h + 1 - D.d o + ((k - 1) * D.h + D.d o) = k * D.h + 1 by
      obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.succ_mul]; omega] at h
    rw [add_comm] at h'
    exact h.add h'
  have valT (x : Plane) : (fun i => eval x (T i)) =
      eval x g • (fun i => eval x (D.q o i)) + eval x f • x := by
    funext i
    simp only [T, map_add, map_mul, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have eqT : IsEquiv W T := by
    intro w x
    have h := D.qinv w x o
    rw [show D.ρ w = mat w from hR w] at h
    have hf' : eval (mat w *ᵥ x) f = eval x f := by
      simp only [f, map_add, map_mul, eval_C, i₁ w x, i₂ w x]
    rw [valT (mat w *ᵥ x), valT x, ig w x, hf', h, mulVec_add, mulVec_smul, mulVec_smul]
  have form : wedgeForm T = β := wedge_factor (f := f) fun _ => rfl
  refine ⟨⟨T, homT, eqT⟩, ⟨⟨homT, eqT⟩, fun y hy => ?_⟩, form⟩
  change ∀ i, eval y (T i) = 0 at hy
  by_contra hy0
  have hz : eval y β = 0 := by rw [← form, wedge_eval, hy, hy]; ring
  obtain ⟨z, hzS, c, hc, ey⟩ := hS y hy0 hz
  have z0 : z ≠ 0 := fun h => hy0 (by rw [ey, h, smul_zero])
  have zβ : eval z β = 0 := by
    rw [ey, NCL.Dat.hom_eval hβ] at hz
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hc)
  apply hb z hzS (ne z z0 (by rw [map_mul] at zβ; exact mul_eq_zero.mp zβ))
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := Function.ne_iff.mp z0
  have e := hy i
  rw [ey, NCL.Dat.hom_eval (homT i)] at e
  have e' := (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hc)
  simp only [T, f, map_add, map_mul, eval_C, eval_X] at e'
  apply (mul_eq_zero.mp (?_ : z i * _ = 0)).resolve_left hi
  linear_combination e' - ha z z0 zβ i

/-- Outside of the least degrees there is a system that is not reduced. -/
private theorem other_cases (hW : IsCRG W) {k : ℕ} (hk : 1 ≤ k)
    (hn : ¬ (k = 1 ∨ k = 2 ∧ ¬ D.d o ∣ D.h)) :
    ∃ T : EqMaps W (k * D.h + 1), IsSystem W (k * D.h + 1) T.1 ∧ T ∉ RedSys W (k * D.h + 1) := by
  have hh := D.h_pos
  have d0 := D.d_ge o
  have pos : 0 < k * D.h := Nat.mul_pos hk hh
  have ip (j : Fin 2) : IsInv W (D.p j) := fun w x => by
    have h := D.inv w x j
    rwa [show D.ρ w = mat w from hR w] at h
  have ipow {p : Form₂} (hp : IsInv W p) (r : ℕ) : IsInv W (p ^ r) := fun w x => by
    rw [map_pow, map_pow, hp w x]
  have hl : (D.p D.last).IsHomogeneous D.h := by
    have h := D.hom D.last
    rwa [D.d_last] at h
  have pl0 : D.p D.last ≠ 0 := by
    intro h
    obtain ⟨x, hx, hx0⟩ := binary_zero (by omega) (D.hom o)
    exact values_ne D ho hx hx0 (by rw [h, map_zero])
  have po0 : D.p o ≠ 0 := by
    intro h
    obtain ⟨x, hx, hx0⟩ := binary_zero hh hl
    exact values_ne D ho hx (by rw [h, map_zero]) hx0
  have h₁ : (D.p D.last ^ k).IsHomogeneous (k * D.h) := by
    rw [mul_comm]
    exact hl.pow k
  -- the zeros of the basic form are on the mirrors
  have mirror (y : Plane) (h : eval y (wedgeForm (D.q o)) = 0) : (D.B (D.P y)).det = 0 := by
    by_contra hn'
    apply D.det_Tm_ne y ((D.mem_Q y).mp hn')
    by_cases hy : y = 0
    · rw [D.B_P, Matrix.det_mul] at hn'
      subst hy
      refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun j => if j = D.last then 1 else 0, ?_, ?_⟩
      · intro e
        have := congrFun e D.last
        simp at this
      · funext i
        change (∑ j, eval 0 (D.q j i) * if j = D.last then (1 : ℂ) else 0) = 0
        rw [two_sum D hR ho, ite_eq_right ho, ite_eq_left rfl, D.q_last, eval_X]
        simp
    rw [wedge_eval] at h
    obtain ⟨c, hc⟩ := prop_of_cross (y := fun i => eval y (D.q o i)) hy h
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun j => if j = o then 1 else -c, ?_, ?_⟩
    · intro e
      have := congrFun e o
      simp at this
    · funext i
      change (∑ j, eval y (D.q j i) * if j = o then (1 : ℂ) else -c) = 0
      have hi : eval y (D.q o i) = c * y i := congrFun hc i
      rw [two_sum D hR ho, D.q_last, eval_X, hi, ite_eq_left rfl, ite_eq_right ho.symm]
      ring
  -- the second monomial of the radial coefficient, zero if it is not available
  obtain ⟨m, hm, im, am⟩ : ∃ m : Form₂, m.IsHomogeneous (k * D.h) ∧ IsInv W m ∧
      (D.d o ∣ k * D.h → ∀ y, eval y (D.p o) ≠ 0 → eval y m ≠ 0) := by
    by_cases h : D.d o ∣ k * D.h
    · obtain ⟨r, hr⟩ := h
      refine ⟨D.p o ^ r, by rw [hr]; exact (D.hom o).pow r, ipow (ip o) r, fun _ y hy => ?_⟩
      rw [map_pow]
      exact pow_ne_zero _ hy
    · exact ⟨0, isHomogeneous_zero _ _ _, fun w x => by rw [map_zero, map_zero], fun h' => (h h').elim⟩
  have finish {g : Form₂} (hs : ¬ SimpleLines (g * wedgeForm (D.q o)))
      (h : ∃ T : EqMaps W (k * D.h + 1), IsSystem W (k * D.h + 1) T.1 ∧
        wedgeForm T.1 = g * wedgeForm (D.q o)) :
      ∃ T : EqMaps W (k * D.h + 1), IsSystem W (k * D.h + 1) T.1 ∧ T ∉ RedSys W (k * D.h + 1) := by
    obtain ⟨T, hT, form⟩ := h
    refine ⟨T, hT, fun hr => hs ?_⟩
    rw [← form]
    exact (reduced_iff_simple pos T hT).mp hr
  by_cases hA : D.d o ∣ (k - 1) * D.h
  · -- `g = f₁^e` with `e > 1`
    obtain ⟨r, hr⟩ := hA
    have k2 : 2 ≤ k := by omega
    obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := by
      refine ⟨r - 1, ?_⟩
      have : 0 < (k - 1) * D.h := Nat.mul_pos (by omega) hh
      have : r ≠ 0 := by
        rintro rfl
        omega
      omega
    have hg : (D.p o ^ (q + 1 + 1)).IsHomogeneous ((k - 1) * D.h + D.d o) := by
      rw [hr, ← Nat.mul_succ]
      exact (D.hom o).pow _
    refine finish (double_zero (D.hom o) (by omega))
      (radial_correction D hR ho hk (pow_ne_zero _ po0) hg h₁ hm (ipow (ip o) _) (ipow (ip _) k) im ?_)
    intro y hy hz
    by_cases hb : eval y (D.p D.last) = 0
    swap
    · left
      rw [map_pow]
      exact pow_ne_zero _ hb
    have ha : eval y (D.p o) ≠ 0 := fun h => values_ne D ho hy h hb
    right
    by_cases hd : D.d o ∣ k * D.h
    · exact am hd y ha
    -- the second monomial is not available: the first is not zero on the mirrors
    have hd' : ¬ D.d o ∣ D.h := fun h => hd (h.mul_left k)
    refine (last_mirror D ho hd' hy (mirror y (hz.resolve_left ?_)) hb).elim
    rw [map_pow]
    exact pow_ne_zero _ ha
  · -- `g = f₁ f₂^(k-1)` with `k` even, `k ≥ 4`
    have hd : ¬ D.d o ∣ D.h := fun h => hA (h.mul_left _)
    have h2 := dvd_double D hR ho hW hd
    have ev : Even k := by
      by_contra hod
      obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp hod
      apply hA
      rw [Nat.add_sub_cancel, mul_comm 2 r, mul_assoc]
      exact h2.mul_left r
    obtain ⟨r, rfl⟩ := ev
    have r2 : 2 ≤ r := by
      by_contra! hr
      exact hn (Or.inr ⟨by omega, hd⟩)
    obtain ⟨q, hq⟩ : ∃ q, r + r - 1 = q + 1 + 1 := ⟨r + r - 3, by omega⟩
    have hdk : D.d o ∣ (r + r) * D.h := by
      rw [← two_mul, mul_comm 2 r, mul_assoc]
      exact h2.mul_left r
    have hg : (D.p D.last ^ (r + r - 1) * D.p o).IsHomogeneous ((r + r - 1) * D.h + D.d o) := by
      rw [mul_comm (r + r - 1) D.h]
      exact (hl.pow _).mul (D.hom o)
    refine finish (g := D.p D.last ^ (r + r - 1) * D.p o) ?_
      (radial_correction D hR ho hk (mul_ne_zero (pow_ne_zero _ pl0) po0) hg h₁ hm ?_ (ipow (ip _) _) im ?_)
    · rw [hq, mul_assoc]
      exact double_zero hl hh
    · intro w x
      rw [map_mul, map_mul, ipow (ip _) _ w x, ip o w x]
    · intro y hy _
      by_cases hb : eval y (D.p D.last) = 0
      · exact Or.inr (am hdk y fun h => values_ne D ho hy h hb)
      · left
        rw [map_pow]
        exact pow_ne_zero _ hb

end Data

theorem rank_two_short {W : Subgroup (GL (Fin 2) ℂ)} (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {d : Fin 2 → ℕ} (hd : IsDegrees W d) {k : ℕ} (hk : 1 ≤ k) :
    (∀ T : EqMaps W (k * h + 1), IsSystem W (k * h + 1) T.1 → T ∈ RedSys W (k * h + 1)) ↔ k = 1 ∨ k = 2 ∧ ¬ min (d 0) (d 1) ∣ h := by
  have := hW.finite
  have := Fintype.ofFinite W
  obtain ⟨D, rfl, hR, s, hs⟩ := ComplexParking.Sieve.exists_data hW hD hd
  obtain ⟨o, ho⟩ : ∃ o, o ≠ D.last := exists_ne _
  have hmin : min (d 0) (d 1) = D.d o := by
    have hinj : s o ≠ s D.last := fun e => ho (s.injective e)
    have hlo := hs o
    have hhi : D.h = d (s D.last) := D.d_last.symm.trans (hs D.last)
    have hlt := D.d_lt o ho
    have pair : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp
    rcases pair _ _ hinj with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      rw [ha] at hlo <;> rw [hb] at hhi <;> omega
  rw [hmin]
  constructor
  · intro H
    by_contra hn
    obtain ⟨T, ht, bad⟩ := other_cases D hR ho hW hk hn
    exact bad (H T ht)
  · intro hl T hT
    exact simple_low D hR ho hk hl T hT

theorem Gm12_short {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (hk : 1 ≤ k) :
    (∀ T : EqMaps (ComplexParking.Fam.G m) (k * (2 * m) + 1), IsSystem (ComplexParking.Fam.G m) (k * (2 * m) + 1) T.1 → T ∈ RedSys (ComplexParking.Fam.G m) (k * (2 * m) + 1)) ↔ k = 1 := by
  obtain ⟨hW, hD, hd, -⟩ := ComplexParking.Sieve.fam_ok hm
  rw [rank_two_short hW hD hd hk]
  have hmin : min (![m, 2 * m] 0) (![m, 2 * m] 1) = m :=
    min_eq_left (show m ≤ 2 * m by omega)
  rw [hmin]
  have hdv : m ∣ 2 * m := Dvd.intro_left 2 rfl
  simp [hdv]

theorem degrees_four_six_short {W : Subgroup (GL (Fin 2) ℂ)} (hW : IsCRG W) (hD : IsDuality W 6) (hd : IsDegrees W ![4, 6]) {k : ℕ} (hk : 1 ≤ k) :
    (∀ T : EqMaps W (k * 6 + 1), IsSystem W (k * 6 + 1) T.1 → T ∈ RedSys W (k * 6 + 1)) ↔ k ≤ 2 := by
  rw [rank_two_short hW hD hd hk]
  constructor
  · rintro (h1 | ⟨h2, _⟩) <;> omega
  · intro hle
    by_cases h1 : k = 1
    · exact Or.inl h1
    · refine Or.inr ⟨by omega, ?_⟩
      change ¬ (4 : ℕ) ∣ 6
      omega

end ShortProofs.S12_5

/-! The statements are the statements of the paper: each theorem has the same type as the theorem for this statement in `Statements.lean` or `Separate.lean`. -/

example : type_of% @StrongParking.rank_two := @ShortProofs.S12_5.rank_two_short
example : type_of% @StrongParking.Gm12 := @ShortProofs.S12_5.Gm12_short
example : type_of% @StrongParking.degrees_four_six := @ShortProofs.S12_5.degrees_four_six_short
