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
# Theorem 9.2

This file proves Theorem 9.2 by the proof that the paper prints. The statement is the one of `Statements.lean`. The file does not use the other proof of
Theorem 9.2 in the library; it uses library theorems for other statements.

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
N_k = Π (kh + d_i)/d_i. 𝒳_k is the space of the polynomial fields X on ℂ^n whose coordinate X_i is 0 or weighted
homogeneous of the weight (k - 1)h + d_i, for the variables s_i of the weight d_i. T_X(x) = h E(x) X(π(x)), and
G_X(s) = U(s) X(s) - U(s) e_n.

(1). det M_1 is a nonzero constant, so the columns E_j of E are a basis of the equivariant fields over the invariants.
E_j has the degree h + 1 - d_j by (4.4). So the coefficients of an equivariant map of degree kh + 1 are uniquely determined
invariants, and they have the form h X_j ∘ π with X in 𝒳_k. This is the linear bijection. Let s = π(x) and b = 0 or 1. By
Euler's identity (4.5), x = h E(x) e_n, and by Lemma 9.1 E(x) and U(s) have the same kernel. So
    T_X(x) = b x  <=>  E(x)(X(s) - b e_n) = 0  <=>  U(s)(X(s) - b e_n) = 0.
For b = 1 the last condition is G_X(π(x)) = 0. The map π is onto and its fibres are the W-orbits, so π induces the stated
bijection of orbits.

(2), first part. The case b = 0 says that T_X has only the zero 0 if and only if U X has only the zero 0. Let this hold. The
i-th coordinate of G_X has the part (U X)_i of the weight kh + d_i, and the subtracted term has the smaller weight d_i.
So the leading parts have only the common zero 0, and by weighted Bézout (Lemma 5.5) G_X has Π (kh + d_i)/d_i = N_k zeros
with multiplicity.

(3). Let X = -A_k, that is X(s) = (-1)^k U(s)^k e_n. By (5.6) X is in 𝒳_k. Then T_X = Θ and
G_X = A_{k+1} - A_1 = A[t^{k+1} - t]. The polynomial t^{k+1} - t has k + 1 different zeros, and they form Σ. By
Proposition 5.6 the zeros of G_X are the points with all roots in Σ and all these zeros are simple. By (2) there are
N_k of them. Θ is a system by Proposition 5.7.

(2), second part. Let T be any system of degree kh + 1. For w in W the space Fix(w) is T-stable, and T has only the zero 0
on it. By Bézout T has at most (kh + 1)^{dim Fix(w)} fixed points on Fix(w). Counting orbits gives
    |V^T/W| = (1/|W|) Σ_w |V^T ∩ Fix(w)| <= (1/|W|) Σ_w (kh + 1)^{dim Fix(w)}.
If T is reduced, all fixed points of T on Fix(w) are simple there, and equality holds. Conversely, equality forces equality
for w = 1. Then T has (kh + 1)^n different fixed points, so each has the multiplicity 1 and T is reduced. Θ is reduced by
Proposition 5.9, so by (1) and (3) the right side is N_k. For T = T_X the left side is the number of the different zeros
of G_X by (1). So T_X is reduced if and only if G_X has N_k different zeros, that is, if and only if all zeros are
simple.

=== THE LEAN PROOF
`changeFrame` to `expandField` give the expansion, `theorem_orbit_one_short` is (1); `psiRoots`, `specialG`,
`theorem_orbit_three_short` are (3); `lengths` to `compareOrbits`, `referenceSystem`, `systemTest`, `leadingWeight`,
`weightedCount` and `theorem_orbit_two_short` are (2). The steps are those of the text.

=== FIDELITY
The printed statement:
Let $W$ satisfy (D) and let $k \ge 1$.

**(1)** The map $X \mapsto T_X$ is a linear bijection from $\mathcal X_k$ onto the space of the $W$-equivariant maps $V \to V$ whose coordinates are $0$ or homogeneous polynomials of degree $kh+1$. For $x \in V$, $T_X(x) = x$ if and only if $G_X(\pi(x)) = 0$. So $\pi$ induces a bijection from the set of the $W$-orbits in $V^{T_X}$ onto the set of the zeros of $G_X$.

**(2)** $T_X$ is a system if and only if $0$ is the only zero of the field $s \mapsto U(s)X(s)$. Let this hold. Then $G_X$ has $N_k$ zeros, counted with multiplicity. Also $T_X$ is reduced if and only if all zeros of $G_X$ are simple, that is, if and only if $G_X$ has $N_k$ different zeros.

**(3)** For $X(s) = (-1)^kU(s)^ke_n$, $T_X$ is the system $\Theta$ of (5.9), and all zeros of $G_X$ are simple. They are the $N_k$ points $s \in \mathbb C^n$ with all roots in $\Sigma$.

The Lean statements in words (these are the words of the list in `Statements.lean`, and names of lemmas in them refer to that list):
* theorem_orbit_one_short : In the setting of the paper with a pencil let k >= 1. Let XX be the space of the families X = (X_1..X_n) of polynomials in s where X_j is 0 or weighted homogeneous of the weight (k-1)h + d_j (s_i has the weight d_i), T_X(x) = h E(x) X(pi(x)) and G_X(s) = U(s) X(s) - U(s) e_n. Then X -> T_X gives a linear bijection from XX to the space of the W-equivariant polynomial maps with coordinates homogeneous of degree kh + 1; and for each X in XX: x is a fixed point of T_X if and only if G_X(pi(x)) = 0; pi maps the fixed points of T_X onto the zeros of G_X; and two fixed points x, x' have pi(x) = pi(x') if and only if w x = x' for some w in W.
  It has the type of the theorem theorem_orbit_one of the file `Statements.lean`; the last lines of this file check this.
* theorem_orbit_two_short : In the setting of the paper with a pencil let k >= 1, X in XX (theorem_orbit_one), T a polynomial map with the values T_X, and G a polynomial map with the values G_X(s) = U(s) X(s) - U(s) e_n. Then T is a system of degree kh + 1 if and only if, for all s, U(s) X(s) = 0 exactly for s = 0. If T is a system of degree kh + 1, then G has a finite number of zeros, and the sum of their multiplicities is prod_i (kh + d_i)/d_i; T is reduced if and only if each zero of G has the multiplicity 1, and also if and only if the number of the different zeros of G is prod_i (kh + d_i)/d_i.
  It has the type of the theorem theorem_orbit_two of the file `Statements.lean`; the last lines of this file check this.
* theorem_orbit_three_short : In the setting of the paper with a pencil let k >= 1, X a polynomial map with the values X(s) = (-1)^k U(s)^k e_n, and G a polynomial map with the values U(s) X(s) - U(s) e_n. Then X is in XX (theorem_orbit_one); T_X(x) = h E(x) X(pi(x)) is Theta(x) = (-1)^k h E(x) U(pi(x))^k e_n for all x; the Jacobian matrix of G is invertible at each zero of G; G(s) = 0 if and only if each root t of s satisfies t = 0 or t^k = 1; and G has a finite number of zeros, exactly prod_i (kh + d_i)/d_i.
  It has the type of the theorem theorem_orbit_three of the file `Statements.lean`; the last lines of this file check this.

Differences between the Lean statements and the printed statement:
- One Lean theorem for each of the three parts.
- `Setting` holds the standing data of Section 4: basic invariants, basic fields, the degrees in increasing order, and the condition (D). `M0` and `M1` are the matrices of (4.2).
No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ShortProofs.S9_2

open MvPolynomial Module Matrix
open scoped ComplexOrder
open ComplexParking
open Printed
open NCL NCL.CRG NCL.CRG.Rp ComplexParking.WellGen

set_option maxHeartbeats 1000000

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}

private theorem pmExt {P Q : Fin n → MvPolynomial (Fin n) ℂ}
    (e : ∀ x, Pm P x = Pm Q x) : P = Q :=
  funext fun i => NCL.pext fun x => congrFun (e x) i

private theorem evalVec (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ))
    (P : Fin n → MvPolynomial (Fin n) ℂ) (s : Fin n → ℂ) :
    Pm (A *ᵥ P) s = evm A s *ᵥ Pm P s := by
  funext i
  change eval s (∑ j, A i j * P j) = ∑ j, eval s (A i j) * eval s (P j)
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_mul _ _ _

private theorem evalScalar (c : ℂ) (P : Fin n → MvPolynomial (Fin n) ℂ) (s : Fin n → ℂ) :
    Pm (c • P) s = c • Pm P s := funext fun _ => smul_eval _ _ _

private theorem fibre (S : Setting W f d θ ds last h) (x y : Fin n → ℂ) :
    Pm f x = Pm f y ↔ ∃ w : W, mat w *ᵥ x = y := by
  constructor
  · exact fun e => orbit_inv S.fin.finite S.inv (congrFun e)
  · rintro ⟨w, rfl⟩
    exact funext fun i => (S.inv.inv i w x).symm

private theorem changeFrame (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1)
    (x : Fin n → ℂ) : Em f θ M1 x * evm M1 (Pm f x) = Fm θ x := by
  obtain ⟨c, hc, e⟩ := (lemma_linear S hM).1
  have u : IsUnit (evm M1 (Pm f x)).det := by
    have a : (evm M1 (Pm f x)).det = eval (Pm f x) M1.det := by
      rw [RingHom.map_det]; rfl
    rw [a, e, eval_C]
    exact isUnit_iff_ne_zero.mpr hc
  rw [Em, mul_assoc, Matrix.nonsing_inv_mul _ u, mul_one]

-- Independence over the polynomial ring, before restricting to any degree.
private theorem uniqueCoeffs (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1)
    {P Q : Fin n → MvPolynomial (Fin n) ℂ}
    (e : ∀ x, Em f θ M1 x *ᵥ Pm P (Pm f x) = Em f θ M1 x *ᵥ Pm Q (Pm f x)) :
    P = Q := by
  obtain ⟨B, hB⟩ := (lemma_linear S hM).2.1
  have nz : B.det ≠ 0 := by
    obtain ⟨v, hv⟩ := ComplexParking.exists_reg S.fin.finite
    have hn : (Fm θ v).det ≠ 0 := (ComplexParking.Jac_ne S.fin.finite S.inv S.fields hv).2
    have eb : (evm B v).det = eval v B.det := by rw [RingHom.map_det]; rfl
    intro he
    apply hn
    rw [← changeFrame S hM v, det_mul, hB, eb, he, map_zero, zero_mul]
  have a : B *ᵥ Ff f P = B *ᵥ Ff f Q := by
    apply pmExt
    intro x
    rw [evalVec, evalVec, Ff_eval, Ff_eval, ← hB, e]
  have b := congrArg (fun z => B.adjugate *ᵥ z) a
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec] at b
  have c : Ff f P = Ff f Q := by
    funext i
    have bi := congrFun b i
    exact mul_left_cancel₀ nz bi
  apply pmExt
  intro s
  obtain ⟨x, rfl⟩ := (inv_facts S).2.1 s
  rw [← Ff_eval f P x, ← Ff_eval f Q x, c]

private theorem dilate (S : Setting W f d θ ds last h) (l : ℂ) (x : Fin n → ℂ) :
    Pm f (l • x) = wsc d l (Pm f x) :=
  funext fun i => NCL.Dat.hom_eval (S.inv.hom i) l x

private theorem weightScale (S : Setting W f d θ ds last h) {k : ℕ}
    {P : Fin n → MvPolynomial (Fin n) ℂ} (hp : P ∈ XX d h k) (l : ℂ) (s : Fin n → ℂ) :
    Pm P (wsc d l s) = l ^ ((k - 1) * h) • (Sl d l *ᵥ Pm P s) := by
  obtain ⟨x, rfl⟩ := (inv_facts S).2.1 s
  rw [← dilate S, ← Ff_eval f P (l • x), ← Ff_eval f P x]
  funext i
  rw [Pi.smul_apply, Sl, mulVec_diagonal, smul_eq_mul, ← mul_assoc, ← pow_add]
  exact NCL.Dat.hom_eval (NCL.Chev.RAct.wh_aeval S.inv.hom (hp i)) l x

private theorem diagUnit {l : ℂ} (hl : l ≠ 0) (d : Fin n → ℕ) : IsUnit (Sl d l).det := by
  rw [Sl, det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ hl

private theorem degreeSplit {k : ℕ} (hk : 1 ≤ k) (h : ℕ) :
    h + (k - 1) * h = k * h := by
  rw [Nat.sub_mul, one_mul]
  have := Nat.mul_le_mul_right h hk
  rw [one_mul] at this
  omega

private theorem fieldDegree (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1)
    {k : ℕ} (hk : 1 ≤ k) {P T : Fin n → MvPolynomial (Fin n) ℂ}
    (e : ∀ x, Pm T x = TX f θ h M1 P x) (hp : P ∈ XX d h k) :
    T ∈ EqS W (k * h + 1) := by
  obtain ⟨_, _, _, _, _, act, sc, _⟩ := lemma_linear S hM
  refine ⟨fun w x => ?_, fun i => wh_of_scale (d := 1) fun l hl x => ?_⟩
  · have a : Pm f (mat w *ᵥ x) = Pm f x := funext fun i => S.inv.inv i w x
    rw [e, e, TX, TX, act, a, ← mulVec_mulVec, mulVec_smul]
  · have a : wsc (1 : Fin n → ℕ) l x = l • x := by funext j; simp [wsc]
    have b : Pm T (l • x) = l ^ (k * h + 1) • Pm T x := by
      rw [e, e, TX, TX, sc l hl, dilate S, weightScale S hp, mulVec_smul,
        smul_mulVec, mulVec_mulVec, mul_assoc, Matrix.nonsing_inv_mul _ (diagUnit hl d),
        mul_one, smul_comm (l ^ (k * h + 1)) (h : ℂ),
        show k * h + 1 = (k - 1) * h + (h + 1) by have := degreeSplit hk h; omega,
        pow_add l ((k - 1) * h) (h + 1), mul_smul]
    rw [a]
    exact congrFun b i


private theorem coeffDegree (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1)
    {k : ℕ} (hk : 1 ≤ k) {P T : Fin n → MvPolynomial (Fin n) ℂ}
    (e : ∀ x, Pm T x = TX f θ h M1 P x) (ht : T ∈ EqS W (k * h + 1)) :
    P ∈ XX d h k := by
  intro i
  refine wh_of_scale fun l hl s => ?_
  let L : Fin n → MvPolynomial (Fin n) ℂ := fun j => C (l ^ d j) * MvPolynomial.X j
  let B : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ) := ((Sl d l)⁻¹).map C
  let Y := B *ᵥ Ff L P
  have ey : ∀ z, Pm Y z = (Sl d l)⁻¹ *ᵥ Pm P (wsc d l z) := by
    intro z
    have eb : evm B z = (Sl d l)⁻¹ := by ext a b; simp [B, evm]
    have el : Pm L z = wsc d l z := by funext j; simp [Pm, L, wsc]
    unfold Y
    rw [evalVec, Ff_eval, eb, el]
  have hh : (h : ℂ) ≠ 0 := by exact_mod_cast S.h_pos.ne'
  have hy : Y = l ^ ((k - 1) * h) • P := by
    apply uniqueCoeffs S hM
    intro x
    have ht' : Pm T (l • x) = l ^ (k * h + 1) • Pm T x :=
      funext fun j => NCL.Dat.hom_eval (ht.2 j) l x
    have deg : l ^ (k * h + 1) = l ^ (h + 1) * l ^ ((k - 1) * h) := by
      rw [← pow_add, show h + 1 + (k - 1) * h = k * h + 1 by have := degreeSplit hk h; omega]
    rw [e, e, TX, TX, (lemma_linear S hM).2.2.2.2.2.2.1 l hl, dilate S,
      smul_mulVec, ← mulVec_mulVec, smul_comm (l ^ (k * h + 1)) (h : ℂ), deg, mul_smul] at ht'
    rw [ey, evalScalar, mulVec_smul]
    exact smul_right_injective _ (pow_ne_zero (h + 1) hl) (smul_right_injective _ hh ht')
  have he : Sl d l *ᵥ ((Sl d l)⁻¹ *ᵥ Pm P (wsc d l s)) = Sl d l *ᵥ Pm Y s :=
    congrArg (fun v => Sl d l *ᵥ v) (ey s).symm
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (diagUnit hl d), one_mulVec,
    hy, evalScalar, mulVec_smul] at he
  change Pm P (wsc d l s) i = _ * Pm P s i
  rw [he, Pi.smul_apply, Sl, mulVec_diagonal, smul_eq_mul, ← mul_assoc, ← pow_add]

private theorem expandField (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1)
    {T : Fin n → MvPolynomial (Fin n) ℂ} (ht : IsEquiv W T) :
    ∃ P, ∀ x, Pm T x = TX f θ h M1 P x := by
  obtain ⟨a, ha⟩ := S.fields.gen T ht
  have hh : (h : ℂ) ≠ 0 := by exact_mod_cast S.h_pos.ne'
  refine ⟨(h : ℂ)⁻¹ • (M1 *ᵥ a), fun x => ?_⟩
  rw [TX, evalScalar, evalVec, mulVec_smul, smul_smul, mul_inv_cancel₀ hh, one_smul,
    mulVec_mulVec, changeFrame S hM]
  funext i
  change eval x (T i) = _
  rw [ha, map_sum, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, NCL.eval_aeval, mul_comm]
  rfl

-- The same kernel calculation handles a fixed point and a zero.
private theorem fieldLevel (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1)
    (P : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) (b : ℂ) :
    TX f θ h M1 P x = b • x ↔
      Um last M0 M1 (Pm f x) *ᵥ (Pm P (Pm f x) - b • en last) = 0 := by
  have hh : (h : ℂ) ≠ 0 := by exact_mod_cast S.h_pos.ne'
  have eu : b • x = (h : ℂ) • (Em f θ M1 x *ᵥ (b • en last)) := by
    rw [mulVec_smul, smul_comm (h : ℂ), ← (lemma_linear S hM).2.2.2.2.2.2.2.2.1 x]
  have ker : ∀ v, Em f θ M1 x *ᵥ v = 0 ↔ Um last M0 M1 (Pm f x) *ᵥ v = 0 :=
    fun v => SetLike.ext_iff.mp (lemma_kernel S hM x) v
  rw [← ker, mulVec_sub, sub_eq_zero, eu, TX]
  exact (smul_right_injective _ hh).eq_iff

private theorem fixed (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1)
    {P T : Fin n → MvPolynomial (Fin n) ℂ} (e : ∀ x, Pm T x = TX f θ h M1 P x)
    (x : Fin n → ℂ) : x ∈ FixT T ↔ GX last M0 M1 P (Pm f x) = 0 := by
  change Pm T x = x ↔ _
  rw [e]
  simpa only [one_smul, mulVec_sub, GX] using fieldLevel S hM P x 1

theorem theorem_orbit_one_short (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {k : ℕ} (hk : 1 ≤ k) :
    ∃ Φ : XX d h k →ₗ[ℂ] EqS W (k * h + 1), Function.Bijective Φ ∧ (∀ X x, Pm (Φ X).1 x = TX f θ h M1 X.1 x) ∧
      ∀ X : XX d h k, (∀ x, x ∈ FixT (Φ X).1 ↔ GX last M0 M1 X.1 (Pm f x) = 0) ∧ Set.SurjOn (Pm f) (FixT (Φ X).1) {s | GX last M0 M1 X.1 s = 0} ∧
        ∀ x ∈ FixT (Φ X).1, ∀ x' ∈ FixT (Φ X).1, Pm f x = Pm f x' ↔ ∃ w : W, mat w *ᵥ x = x' := by
  obtain ⟨B, hb⟩ := (lemma_linear S hM).2.1
  let L : (Fin n → MvPolynomial (Fin n) ℂ) →ₗ[ℂ] (Fin n → MvPolynomial (Fin n) ℂ) :=
    { toFun := fun P => (h : ℂ) • (B *ᵥ Ff f P)
      map_add' := by
        intro P Q
        have a : Ff f (P + Q) = Ff f P + Ff f Q :=
          funext fun i => map_add (aeval f) (P i) (Q i)
        rw [a, mulVec_add, smul_add]
      map_smul' := by
        intro c P
        have a : Ff f (c • P) = c • Ff f P := funext fun i => map_smul (aeval f) c (P i)
        rw [a, mulVec_smul, RingHom.id_apply, smul_comm] }
  have val : ∀ P x, Pm (L P) x = TX f θ h M1 P x := by
    intro P x
    change Pm ((h : ℂ) • (B *ᵥ Ff f P)) x = _
    rw [evalScalar, evalVec, Ff_eval, TX, hb]
  have mem : ∀ P ∈ XX d h k, L P ∈ EqS W (k * h + 1) :=
    fun P hp => fieldDegree S hM hk (val P) hp
  refine ⟨L.restrict mem, ⟨?_, ?_⟩, fun P => val P.1, fun P => ?_⟩
  · intro P Q eq
    have a : L P.1 = L Q.1 := congrArg Subtype.val eq
    have hh : (h : ℂ) ≠ 0 := by exact_mod_cast S.h_pos.ne'
    refine Subtype.ext (uniqueCoeffs S hM fun x => smul_right_injective _ hh ?_)
    exact (val P.1 x).symm.trans ((congrArg (fun R => Pm R x) a).trans (val Q.1 x))
  · intro T
    obtain ⟨P, e⟩ := expandField S hM (T := T.1) T.2.1
    have eq : L P = T.1 := pmExt fun x => (val P x).trans (e x).symm
    exact ⟨⟨P, coeffDegree S hM hk e T.2⟩, Subtype.ext eq⟩
  · have a := fixed S hM (val P.1)
    refine ⟨a, ?_, fun x _ y _ => fibre S x y⟩
    intro s hs
    obtain ⟨x, rfl⟩ := (inv_facts S).2.1 s
    exact ⟨x, (a x).mpr hs, rfl⟩


private noncomputable def psi (k : ℕ) : Polynomial ℂ :=
  Polynomial.X ^ (k + 1) - Polynomial.X

private theorem psiEval (k : ℕ) (t : ℂ) :
    (psi k).eval t = 0 ↔ t = 0 ∨ t ^ k = 1 := by
  rw [psi, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    show t ^ (k + 1) - t = t * (t ^ k - 1) by ring, mul_eq_zero, sub_eq_zero]

private theorem psiRoots {k : ℕ} (hk : 1 ≤ k) :
    (psi k).natDegree = k + 1 ∧ (psi k).roots.toFinset.card = k + 1 := by
  classical
  have deg : (psi k).natDegree = k + 1 := by
    rw [psi, Polynomial.natDegree_sub_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]; omega),
      Polynomial.natDegree_X_pow]
  have nz : psi k ≠ 0 := by
    intro e
    rw [e, Polynomial.natDegree_zero] at deg
    omega
  let q : Polynomial ℂ := Polynomial.X ^ k - 1
  have dq : q.natDegree = k := by
    unfold q
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one]; omega),
      Polynomial.natDegree_X_pow]
  have nq : q ≠ 0 := by
    intro e
    rw [e, Polynomial.natDegree_zero] at dq
    omega
  have sep : q.Separable := by
    have kn : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    simpa only [Polynomial.C_1, q] using
      (Polynomial.separable_X_pow_sub_C (F := ℂ) (n := k) 1 kn one_ne_zero)
  have mem : ∀ t, t ∈ q.roots.toFinset ↔ t ^ k = 1 := by
    intro t
    rw [Multiset.mem_toFinset, Polynomial.mem_roots nq, Polynomial.IsRoot]
    simp [q, sub_eq_zero]
  have notRoot : (0 : ℂ) ∉ q.roots.toFinset := by
    rw [mem, zero_pow (by omega : k ≠ 0)]
    exact zero_ne_one
  have ins : (psi k).roots.toFinset = insert 0 q.roots.toFinset := by
    ext t
    rw [Finset.mem_insert, mem, Multiset.mem_toFinset, Polynomial.mem_roots nz,
      Polynomial.IsRoot, psiEval]
  refine ⟨deg, ?_⟩
  rw [ins, Finset.card_insert_of_notMem notRoot, Multiset.toFinset_card_of_nodup
    (Polynomial.nodup_roots sep), ← (IsAlgClosed.splits q).natDegree_eq_card_roots, dq]

private theorem amWeight (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1)
    {m : ℕ} (hm : 1 ≤ m) {l : ℂ} (hl : l ≠ 0) (s : Fin n → ℂ) (i : Fin n) :
    Am last M0 M1 m (wsc d l s) i =
      l ^ ((m - 1) * h + d i) * Am last M0 M1 m s i := by
  apply mul_left_cancel₀ (pow_ne_zero h hl)
  rw [Am_scale S hM m hl, ← mul_assoc, ← pow_add, ← Nat.add_assoc, degreeSplit hm]

private theorem specialG {k : ℕ} {P : Fin n → MvPolynomial (Fin n) ℂ}
    (hp : ∀ s, Pm P s = (-1 : ℂ) ^ k • (Um last M0 M1 s ^ k *ᵥ en last))
    (s : Fin n → ℂ) : GX last M0 M1 P s = Apsi last M0 M1 (psi k) s := by
  have one : Apsi last M0 M1 Polynomial.X s = Um last M0 M1 s *ᵥ en last := by
    simpa [Am] using (Apsi_X (last := last) (M0 := M0) (M1 := M1) 1 s)
  have succ : Um last M0 M1 s *ᵥ Pm P s = Am last M0 M1 (k + 1) s := by
    rw [hp, mulVec_smul, mulVec_mulVec, Am, ← pow_succ', pow_succ (-1 : ℂ) (k + 1),
      pow_succ (-1 : ℂ) k, mul_neg_one, mul_neg_one, neg_neg]
  rw [GX, succ, ← one, sub_eq_iff_eq_add, ← Apsi_add, psi, sub_add_cancel, Apsi_X]

theorem theorem_orbit_three_short (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {k : ℕ} (hk : 1 ≤ k) {X G : Fin n → MvPolynomial (Fin n) ℂ}
    (hX : ∀ s, Pm X s = (-1 : ℂ) ^ k • (Um last M0 M1 s ^ k *ᵥ en last)) (hG : IsPoly G (GX last M0 M1 X)) :
    X ∈ XX d h k ∧ (∀ x, TX f θ h M1 X x = Theta f θ last h M0 M1 k x) ∧ (∀ s, Pm G s = 0 → IsUnit (dT G s)) ∧
      (∀ s, Pm G s = 0 ↔ ∀ t, IsRt W f last s t → t = 0 ∨ t ^ k = 1) ∧ {s | Pm G s = 0}.Finite ∧ (Set.ncard {s | Pm G s = 0} : ℚ) = ∏ i, ((k * h + d i : ℚ) / d i) := by
  have minus : ∀ s, Pm X s = -Am last M0 M1 k s := by
    intro s
    rw [hX, Am, pow_succ, mul_neg_one, neg_smul, neg_neg]
  have weight : X ∈ XX d h k := by
    intro i
    refine wh_of_scale fun l hl s => ?_
    change Pm X (wsc d l s) i = _ * Pm X s i
    rw [minus, minus, Pi.neg_apply, Pi.neg_apply, amWeight S hM hk hl, mul_neg]
  have th : ∀ x, TX f θ h M1 X x = Theta f θ last h M0 M1 k x := by
    intro x
    rw [TX, hX, Theta, mulVec_smul, mulVec_mulVec, smul_smul, mul_comm]
  have ep : IsPoly G (Apsi last M0 M1 (psi k)) :=
    fun s => (hG s).trans (specialG hX s)
  obtain ⟨hd, hc⟩ := psiRoots hk
  obtain ⟨fin, num, reg⟩ := proposition_zeros_two S hM hd hc ep
  have eq : Pm G = Apsi last M0 M1 (psi k) := funext ep
  refine ⟨weight, th, fun s hs => reg s ((ep s).symm.trans hs), ?_, ?_⟩
  · intro s
    rw [eq, (proposition_zeros_one S hM).1]
    exact forall₂_congr fun t _ => psiEval k t
  · rw [eq]
    exact ⟨fin, num⟩


-- Counting a finite set with strictly positive local lengths.
private theorem lengths {α : Type} {Z : Set α} (fin : Z.Finite) {m : α → ℕ}
    (pos : ∀ x ∈ Z, 0 < m x) :
    Z.ncard ≤ (∑ᶠ x ∈ Z, m x) ∧
      (Z.ncard = (∑ᶠ x ∈ Z, m x) ↔ ∀ x ∈ Z, m x = 1) := by
  classical
  have le : ∀ x ∈ fin.toFinset, 1 ≤ m x := fun x hx => pos x (fin.mem_toFinset.mp hx)
  rw [Set.ncard_eq_toFinset_card _ fin, finsum_mem_eq_finite_toFinset_sum _ fin,
    Finset.card_eq_sum_ones]
  refine ⟨Finset.sum_le_sum le, ?_⟩
  rw [Finset.sum_eq_sum_iff_of_le le]
  exact ⟨fun e x hx => (e x (fin.mem_toFinset.mpr hx)).symm,
    fun e x hx => (e x (fin.mem_toFinset.mp hx)).symm⟩

private theorem affineCount {D : ℕ} (hd : 2 ≤ D) {T : Fin n → MvPolynomial (Fin n) ℂ}
    (hom : ∀ i, (T i).IsHomogeneous D)
    (zero : ∀ x, (∀ i, eval x (T i) = 0) → x = 0) :
    (FixT T).Finite ∧ (FixT T).ncard ≤ D ^ n ∧ ((FixT T).ncard = D ^ n → IsRed T) := by
  have e : FixT T = VT T := Set.ext fun _ => _root_.funext_iff
  have fin := PARKDEGEN.VT_finite hd hom zero
  haveI := (PARKDEGEN.quot_finrank hd hom zero).1
  have pos : ∀ x ∈ VT T, 0 < PARKDEGEN.mult T x := fun x hx => PARKDEGEN.mult_pos hx
  have l := lengths fin pos
  rw [PARKDEGEN.sum_mult hd hom zero] at l
  rw [e]
  refine ⟨fin, l.1, fun eq x hx => ?_⟩
  have hv : x ∈ VT T := e ▸ hx
  exact (PARKDEGEN.mult_eq_one_iff hv).mp (l.2.mp eq x hv)

private theorem coords {r : ℕ} (L : (Fin n → ℂ) →ₗ[ℂ] (Fin r → ℂ)) (x : Fin n → ℂ)
    (j : Fin r) : ∑ i, L (Pi.single i 1) j * x i = L x j := by
  rw [NCBez.lin_sum L x]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

-- Write the restriction in coordinates. The inclusion reflects zero, so the
-- highest forms of its fixed point equations have no common projective zero.
private theorem restrictBound {D : ℕ} (hd : 2 ≤ D) {T : Fin n → MvPolynomial (Fin n) ℂ}
    (sys : IsSys W D T) (E : Submodule ℂ (Fin n → ℂ))
    (stable : ∀ x ∈ E, Pm T x ∈ E) :
    {x | x ∈ E ∧ ∀ i, eval x (T i) = x i}.ncard ≤ D ^ finrank ℂ E := by
  classical
  let b := (Module.finBasis ℂ E).equivFun
  obtain ⟨p, hp⟩ := E.subtype.exists_leftInverse_of_injective (by simp)
  have retract : ∀ v : E, p v.1 = v := fun v => LinearMap.congr_fun hp v
  let I := E.subtype.comp b.symm.toLinearMap
  let L := b.toLinearMap.comp p
  have li : ∀ y, L (I y) = y := by
    intro y
    change b (p (b.symm y).1) = y
    rw [retract, LinearEquiv.apply_symm_apply]
  have il : ∀ x ∈ E, I (L x) = x := by
    intro x hx
    change (b.symm (b (p x))).1 = x
    rw [LinearEquiv.symm_apply_apply]
    exact congrArg Subtype.val (retract ⟨x, hx⟩)
  let P : Fin n → MvPolynomial (Fin (finrank ℂ E)) ℂ :=
    fun i => ∑ j, C (I (Pi.single j 1) i) * MvPolynomial.X j
  have ep : ∀ y i, eval y (P i) = I y i := by
    intro y i
    simp only [P, map_sum, map_mul, eval_C, eval_X]
    exact coords I y i
  have ph : ∀ i, (P i).IsHomogeneous 1 := fun i => IsHomogeneous.sum _ _ _ fun j _ => by
    simpa using (isHomogeneous_C _ _).mul (isHomogeneous_X ℂ j)
  let R : Fin (finrank ℂ E) → MvPolynomial (Fin (finrank ℂ E)) ℂ :=
    fun j => ∑ i, C (L (Pi.single i 1) j) * aeval P (T i)
  have er : ∀ y, Pm R y = L (Pm T (I y)) := by
    intro y
    funext j
    change eval y (R j) = _
    simp only [R, map_sum, map_mul, eval_C, NCL.eval_aeval, ep]
    exact coords L (Pm T (I y)) j
  have rh : ∀ j, (R j).IsHomogeneous D := fun j => IsHomogeneous.sum _ _ _ fun i _ => by
    simpa using (isHomogeneous_C _ _).mul ((sys.2.1 i).aeval P ph)
  have rz : ∀ y, (∀ j, eval y (R j) = 0) → y = 0 := by
    intro y hz
    have h0 : Pm R y = 0 := funext hz
    have z : Pm T (I y) = 0 := by
      rw [← il _ (stable (I y) (b.symm y).2), ← er, h0, map_zero]
    have iy := sys.2.2 (I y) (congrFun z)
    rw [← li y, iy, map_zero]
  obtain ⟨fin, bound, _⟩ := affineCount hd rh rz
  refine le_trans (Set.ncard_le_ncard_of_injOn L ?_ ?_ fin) bound
  · rintro x ⟨hx, fx⟩
    change Pm R (L x) = L x
    rw [er, il x hx, show Pm T x = x from funext fx]
  · rintro x ⟨hx, _⟩ y ⟨hy, _⟩ eq
    exact (il x hx).symm.trans ((congrArg I eq).trans (il y hy))


private theorem countImage [Fintype W] (S : Setting W f d θ ds last h)
    (Y : Set (Fin n → ℂ)) (fin : Y.Finite) (stable : ∀ w : W, ∀ x ∈ Y, mat w *ᵥ x ∈ Y) :
    (Pm f '' Y).ncard * Fintype.card W = ∑ w : W, {x | x ∈ Y ∧ mat w *ᵥ x = x}.ncard := by
  classical
  letI : MulAction W Y :=
    { smul := fun w x => ⟨mat w *ᵥ x.val, stable w x.val x.property⟩
      one_smul := fun x => Subtype.ext (by
        change mat (1 : W) *ᵥ x.val = x.val
        rw [mat_one, one_mulVec])
      mul_smul := fun u v x => Subtype.ext (mat_mulVec u v x.val) }
  letI : Finite Y := fin
  letI : Fintype Y := Fintype.ofFinite Y
  letI : Fintype (Quotient (MulAction.orbitRel W Y)) := Fintype.ofFinite _
  let point : Y → (Pm f '' Y : Set _) := fun x => ⟨Pm f x.val, x.val, x.property, rfl⟩
  have rel : ∀ a b : Y, (MulAction.orbitRel W Y).r a b ↔ point a = point b := by
    intro a b
    constructor
    · intro e
      obtain ⟨w, hw⟩ := MulAction.orbitRel_apply.mp e
      exact Subtype.ext (((fibre S b.val a.val).mpr ⟨w, congrArg Subtype.val hw⟩).symm)
    · intro e
      obtain ⟨w, hw⟩ := (fibre S b.val a.val).mp (congrArg Subtype.val e.symm)
      exact MulAction.orbitRel_apply.mpr ⟨w, Subtype.ext hw⟩
  let q : Quotient (MulAction.orbitRel W Y) → (Pm f '' Y : Set _) :=
    Quotient.lift point (fun a b e => (rel a b).mp e)
  have bij : Function.Bijective q := by
    constructor
    · intro a b
      induction a using Quotient.inductionOn
      induction b using Quotient.inductionOn
      rename_i a b
      exact fun e => Quotient.sound ((rel a b).mpr e)
    · rintro ⟨_, x, hx, rfl⟩
      exact ⟨Quotient.mk _ ⟨x, hx⟩, rfl⟩
  have card : (Pm f '' Y).ncard = Fintype.card (Quotient (MulAction.orbitRel W Y)) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
    exact (Nat.card_congr (Equiv.ofBijective q bij)).symm
  rw [card, ← MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group W Y]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  exact Nat.card_congr
    ⟨fun z => ⟨z.1.1, z.1.2, congrArg Subtype.val z.2⟩,
     fun z => ⟨⟨z.1, z.2.1⟩, Subtype.ext z.2.2⟩, fun _ => rfl, fun _ => rfl⟩

private def common (T : Fin n → MvPolynomial (Fin n) ℂ) (w : W) : Set (Fin n → ℂ) :=
  {x | x ∈ FixT T ∧ mat w *ᵥ x = x}

private theorem orbitSum [Fintype W] (S : Setting W f d θ ds last h)
    {D : ℕ} (hd : 2 ≤ D) {T : Fin n → MvPolynomial (Fin n) ℂ} (sys : IsSys W D T) :
    (Pm f '' FixT T).ncard * Fintype.card W = ∑ w : W, (common T w).ncard := by
  refine countImage S _ (affineCount hd sys.2.1 sys.2.2).1 ?_
  intro w x hx
  change (fun i => eval (mat w *ᵥ x) (T i)) = mat w *ᵥ x
  rw [sys.1 w x, show (fun i => eval x (T i)) = x from hx]

private theorem termBound {D : ℕ} (hd : 2 ≤ D)
    {T : Fin n → MvPolynomial (Fin n) ℂ} (sys : IsSys W D T) (w : W) :
    (common T w).ncard ≤ D ^ finrank ℂ (FixW w) ∧
      (IsRed T → (common T w).ncard = D ^ finrank ℂ (FixW w)) := by
  have mem : ∀ x, x ∈ FixW w ↔ mat w *ᵥ x = x := by
    intro x
    rw [FixW, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    rfl
  have st : ∀ x ∈ FixW w, Pm T x ∈ FixW w := by
    intro x hx
    rw [mem]
    have eq : Pm T (mat w *ᵥ x) = mat w *ᵥ Pm T x := sys.1 w x
    rw [← eq, (mem x).mp hx]
  have eq : common T w = {x | x ∈ FixW w ∧ ∀ i, eval x (T i) = x i} := by
    ext x
    exact ⟨fun a => ⟨(mem x).mpr a.2, congrFun a.1⟩, fun a => ⟨funext a.2, (mem x).mp a.1⟩⟩
  rw [eq]
  exact ⟨restrictBound hd sys _ st, fun red => NCBez.bez_sub T D hd sys.2.1 sys.2.2
    (fun x hx u hu => red x (funext hx) u (funext hu)) (FixW w) st⟩

-- The comparison uses the same group on two systems. Equality of their sums
-- makes the identity term maximal, even when the other stabilizers vary.
private theorem compareOrbits [Fintype W] (S : Setting W f d θ ds last h)
    {D : ℕ} (hd : 2 ≤ D) {T R : Fin n → MvPolynomial (Fin n) ℂ}
    (sys : IsSys W D T) (refsys : IsSys W D R) (red : IsRed R) :
    IsRed T ↔ (Pm f '' FixT T).ncard = (Pm f '' FixT R).ncard := by
  classical
  have sharp := fun w : W => (termBound hd refsys w).2 red
  have le : ∀ w ∈ (Finset.univ : Finset W), (common T w).ncard ≤ (common R w).ncard :=
    fun w _ => (termBound hd sys w).1.trans_eq (sharp w).symm
  constructor
  · intro rt
    apply Nat.eq_of_mul_eq_mul_right (show 0 < Fintype.card W from Fintype.card_pos)
    rw [orbitSum S hd sys, orbitSum S hd refsys]
    exact Finset.sum_congr rfl fun w _ => ((termBound hd sys w).2 rt).trans (sharp w).symm
  · intro eq
    have sums := (orbitSum S hd sys).symm.trans
      ((congrArg (fun a => a * Fintype.card W) eq).trans (orbitSum S hd refsys))
    have atOne := ((Finset.sum_eq_sum_iff_of_le le).mp sums 1 (Finset.mem_univ _)).trans (sharp 1)
    have top : FixW (1 : W) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      rw [FixW, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, mulVecLin_apply,
        mat_one, one_mulVec, LinearMap.id_apply]
    have idSet : common T (1 : W) = FixT T := by
      ext x
      simp [common, mat_one]
    rw [idSet, top, finrank_top, finrank_fintype_fun_eq_card, Fintype.card_fin] at atOne
    exact (affineCount hd sys.2.1 sys.2.2).2.2 atOne


private theorem imageEq (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1)
    {P T G : Fin n → MvPolynomial (Fin n) ℂ}
    (e : ∀ x, Pm T x = TX f θ h M1 P x) (g : IsPoly G (GX last M0 M1 P)) :
    Pm f '' FixT T = {s | Pm G s = 0} := by
  have atX : ∀ x, x ∈ FixT T ↔ Pm G (Pm f x) = 0 := by
    intro x
    rw [g (Pm f x)]
    exact fixed S hM e x
  ext s
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (atX x).mp hx
  · intro hs
    obtain ⟨x, rfl⟩ := (inv_facts S).2.1 s
    exact ⟨x, (atX x).mpr hs, rfl⟩

private theorem referenceSystem (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ R, IsSys W (k * h + 1) R ∧ IsRed R ∧
      ((Pm f '' FixT R).ncard : ℚ) = ∏ i, ((k * h + d i : ℚ) / d i) := by
  obtain ⟨P, ep, _⟩ := apsi_ex S hM (Polynomial.X ^ k)
  let Q := (-1 : ℂ) • P
  have eq : ∀ s, Pm Q s = (-1 : ℂ) ^ k • (Um last M0 M1 s ^ k *ᵥ en last) := by
    intro s
    unfold Q
    rw [evalScalar, neg_one_smul, ep s, Apsi_X, Am, pow_succ, mul_neg_one, neg_smul, neg_neg]
  obtain ⟨G, eg, _⟩ := apsi_ex S hM (psi k)
  have g : IsPoly G (GX last M0 M1 Q) := fun s => (eg s).trans (specialG eq s).symm
  obtain ⟨_, th, _, _, _, num⟩ := theorem_orbit_three_short S hM hk eq g
  obtain ⟨R, er, sys, _, red⟩ := proposition_map S hM hk
  have e : ∀ x, Pm R x = TX f θ h M1 Q x := fun x => (er x).trans (th x).symm
  exact ⟨R, sys, red, by rw [imageEq S hM e g]; exact num⟩

private theorem systemTest (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1)
    {k : ℕ} (hk : 1 ≤ k) {P T : Fin n → MvPolynomial (Fin n) ℂ}
    (hp : P ∈ XX d h k) (e : ∀ x, Pm T x = TX f θ h M1 P x) :
    IsSys W (k * h + 1) T ↔ ∀ s, Um last M0 M1 s *ᵥ Pm P s = 0 ↔ s = 0 := by
  have ht := fieldDegree S hM hk e hp
  obtain ⟨_, surj, z, _⟩ := inv_facts S
  have origin : ∀ x, Pm f x = 0 ↔ x = 0 := by
    intro x
    constructor
    · intro hx
      obtain ⟨w, hw⟩ := (fibre S 0 x).mp (z.trans hx.symm)
      exact hw.symm.trans (mulVec_zero _)
    · rintro rfl
      exact z
  have test : ∀ x, Pm T x = 0 ↔ Um last M0 M1 (Pm f x) *ᵥ Pm P (Pm f x) = 0 := by
    intro x
    rw [e]
    simpa only [zero_smul, sub_zero] using fieldLevel S hM P x 0
  constructor
  · intro sys s
    obtain ⟨x, rfl⟩ := surj s
    rw [← test, origin]
    refine ⟨fun hx => sys.2.2 x (congrFun hx), ?_⟩
    rintro rfl
    funext i
    have h0 := NCL.Dat.hom_eval (ht.2 i) (0 : ℂ) 0
    rw [zero_smul, zero_pow (by omega), zero_mul] at h0
    exact h0
  · intro u
    exact ⟨ht.1, ht.2, fun x hx => (origin x).mp ((u _).mp ((test x).mp (funext hx)))⟩

private theorem leadingWeight (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1)
    {k : ℕ} (hk : 1 ≤ k) {P A : Fin n → MvPolynomial (Fin n) ℂ} (hp : P ∈ XX d h k)
    (a : ∀ s, Pm A s = Um last M0 M1 s *ᵥ Pm P s) (i : Fin n) :
    (A i).IsWeightedHomogeneous d (k * h + d i) := by
  refine wh_of_scale fun l hl s => ?_
  have sc : Pm A (wsc d l s) = l ^ (k * h) • (Sl d l *ᵥ Pm A s) := by
    rw [a, a, (lemma_linear S hM).2.2.2.2.2.2.2.1 l hl, weightScale S hp,
      mulVec_smul, smul_mulVec, mulVec_mulVec, mul_assoc,
      Matrix.nonsing_inv_mul _ (diagUnit hl d), mul_one, ← mulVec_mulVec,
      smul_smul, ← pow_add, Nat.add_comm ((k - 1) * h) h, degreeSplit hk]
  change Pm A (wsc d l s) i = _ * Pm A s i
  rw [sc, Pi.smul_apply, Sl, mulVec_diagonal, smul_eq_mul, ← mul_assoc, ← pow_add]

private theorem weightedCount (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1)
    {k : ℕ} (hk : 1 ≤ k) {P G : Fin n → MvPolynomial (Fin n) ℂ}
    (hp : P ∈ XX d h k) (g : IsPoly G (GX last M0 M1 P))
    (zero : ∀ s, Um last M0 M1 s *ᵥ Pm P s = 0 ↔ s = 0) :
    {s | Pm G s = 0}.Finite ∧
    ((∑ᶠ s ∈ {s | Pm G s = 0}, mlt G s : ℕ) : ℚ) = ∏ i, ((k * h + d i : ℚ) / d i) ∧
    ∀ s ∈ {s | Pm G s = 0}, 0 < mlt G s := by
  classical
  have kh : 0 < k * h := Nat.mul_pos hk S.h_pos
  obtain ⟨U, hu⟩ := (lemma_linear S hM).2.2.1
  let A := U *ᵥ P
  let B := fun i => U i last
  have a : ∀ s, Pm A s = Um last M0 M1 s *ᵥ Pm P s := by
    intro s
    rw [hu]
    exact evalVec U P s
  have b : ∀ s, Pm B s = Um last M0 M1 s *ᵥ en last := by
    intro s
    rw [hu, en, mulVec_single_one] <;> rfl
  have ge : ∀ i, G i = A i - B i := by
    intro i
    apply NCL.pext
    intro s
    rw [map_sub]
    change Pm G s i = Pm A s i - Pm B s i
    rw [g s, GX, a, b, Pi.sub_apply]
  have aw := leadingWeight S hM hk hp a
  have bw : ∀ i, (B i).IsWeightedHomogeneous d (d i) := by
    intro i
    refine wh_of_scale fun l hl s => ?_
    change Pm B (wsc d l s) i = _ * Pm B s i
    rw [b, b]
    simpa [Am] using amWeight S hM (m := 1) le_rfl hl s i
  let D := fun i => k * h + d i
  have high : ∀ i, weightedHomogeneousComponent d (D i) (G i) = A i := by
    intro i
    unfold D
    rw [ge, map_sub, weightedHomogeneousComponent_of_mem (aw i),
      weightedHomogeneousComponent_of_mem (bw i), if_pos rfl, if_neg (by omega), sub_zero]
  have bounded : ∀ i, ∀ m ∈ (G i).support, Finsupp.weight d m ≤ D i := by
    intro i m hm
    rw [ge] at hm
    rcases Finset.mem_union.mp (support_sub _ _ _ hm) with ha | hb
    · exact (aw i (MvPolynomial.mem_support_iff.mp ha)).le
    · rw [bw i (MvPolynomial.mem_support_iff.mp hb)]
      unfold D
      omega
  have isolated : ∀ z, (∀ i, eval z (weightedHomogeneousComponent d (D i) (G i)) = 0) → z = 0 := by
    intro z hz
    apply (zero z).mp
    rw [← a]
    funext i
    have hi := hz i
    rw [high] at hi
    exact hi
  have dp := (inv_facts S).2.2.2
  have dp' : ∀ i, 1 ≤ D i := fun i => by unfold D; omega
  obtain ⟨fin, num⟩ := lemma_wbezout dp dp' G bounded isolated
  have sets : {z | ∀ i, eval z (G i) = 0} = {z | Pm G z = 0} :=
    Set.ext fun _ => (_root_.funext_iff).symm
  rw [sets] at fin num
  refine ⟨fin, ?_, ?_⟩
  · rw [num, Finset.prod_div_distrib]
    simp only [D, Nat.cast_add, Nat.cast_mul]
  · have fd := (wbezout_dim dp dp' G
      (fun i m hm => by rw [← WBez.wt_eq]; exact bounded i m hm) isolated).1
    haveI := fd_pideal fd
    intro s hs
    rw [← mlt_eq]
    exact PARKDEGEN.mult_pos ((mem_VT G s).mpr (congrFun hs))

theorem theorem_orbit_two_short (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {k : ℕ} (hk : 1 ≤ k) {X T G : Fin n → MvPolynomial (Fin n) ℂ} (hX : X ∈ XX d h k)
    (hT : ∀ x, Pm T x = TX f θ h M1 X x) (hG : IsPoly G (GX last M0 M1 X)) :
    (IsSys W (k * h + 1) T ↔ ∀ s, Um last M0 M1 s *ᵥ Pm X s = 0 ↔ s = 0) ∧
    (IsSys W (k * h + 1) T → {s | Pm G s = 0}.Finite ∧ ((∑ᶠ s ∈ {s | Pm G s = 0}, mlt G s : ℕ) : ℚ) = ∏ i, ((k * h + d i : ℚ) / d i) ∧
      (IsRed T ↔ ∀ s, Pm G s = 0 → mlt G s = 1) ∧ (IsRed T ↔ (Set.ncard {s | Pm G s = 0} : ℚ) = ∏ i, ((k * h + d i : ℚ) / d i))) := by
  classical
  haveI := S.fin.finite
  letI := Fintype.ofFinite W
  have test := systemTest S hM hk hX hT
  refine ⟨test, fun sys => ?_⟩
  obtain ⟨fin, num, pos⟩ := weightedCount S hM hk hX hG (test.mp sys)
  obtain ⟨R, refsys, red, card⟩ := referenceSystem S hM hk
  have kh : 0 < k * h := Nat.mul_pos hk S.h_pos
  have cmp := compareOrbits S (by omega) sys refsys red
  rw [imageEq S hM hT hG] at cmp
  have distinct : IsRed T ↔ (Set.ncard {s | Pm G s = 0} : ℚ) = ∏ i, ((k * h + d i : ℚ) / d i) := by
    rw [← card, Nat.cast_inj]
    exact cmp
  refine ⟨fin, num, ?_, distinct⟩
  rw [distinct, ← num, Nat.cast_inj]
  exact (lengths fin pos).2


end ShortProofs.S9_2

/-! The statements are the statements of the paper: each theorem has the same type as the theorem for this statement in `Statements.lean` or `Separate.lean`. -/

example : type_of% @StrongParking.theorem_orbit_one := @ShortProofs.S9_2.theorem_orbit_one_short
example : type_of% @StrongParking.theorem_orbit_two := @ShortProofs.S9_2.theorem_orbit_two_short
example : type_of% @StrongParking.theorem_orbit_three := @ShortProofs.S9_2.theorem_orbit_three_short
