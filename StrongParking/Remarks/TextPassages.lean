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

Place: the paper "The Strong Parking Conjecture for reflection groups".

=== HAND PROOF
chains_one. The reflection length of 1 is 0. So (1, v_0, .., v_k) and (v_0, .., v_k) have the same product and the same sum of the reflection lengths. Both conditions of NC^(k+1) for the first tuple are the conditions of NC^(k) for the second. A tuple u with u_0 = 1 is (1, tail u). The first rotation (v_0, v_1, .., v_(k+1)) -> (v_0, c v_(k+1) c^-1, v_1, .., v_k) keeps v_0 = 1, and on the other entries it is the second rotation.

disc_algebraic. The matrix U = M_0 M_1^-1 has polynomial entries. Lemma 4.6 gives U(s + t e_n) = U(s) + t, and s is in D if and only if det U(s) = 0. Put Delta = det U. If Delta = 0, then det(U(0) + t) = 0 for every t, but this is a monic polynomial in t of degree n. So Delta is not 0.

jac_field. J E = U(pi) is (4.3). So J(x) L_r(x) = U r(-U) e_n at pi(x). For psi = t r the definition of A[psi] gives -(-U) r(-U) e_n = U r(-U) e_n.

lifted_circle. The curve phi -> z + (p(y) - z) e^(i phi) stays outside Z: its points have the distance |p(y) - z| > 0 from z, and each other point of Z has a larger distance from z. The path lifting property of the covering gives a lift from y on each interval [-N, N]; lifts from one point are equal, so they fit together to one lift l on R. The points l(2 pi) and y lie over the same point p(y). The universal covering is Galois and its deck group acts freely. So there is exactly one delta with l(2 pi) = delta y.

=== PRINTED TEXT
(a) Section 1.3, after Theorem 1.5: "The second rotation on $\mathrm{NC}^{(k)}$ is the first rotation on the tuples of $\mathrm{NC}^{(k+1)}$ with $v_0 = 1$"
(b) Section 4.1: "\mathcal D \coloneqq \pi(\{x \in V : W_x \ne 1\}) . \] This is a closed algebraic subset of $\C^n$."
(c) Section 5.3: "L_r(x) \coloneqq E(x)\,r(-U(\pi(x)))\,e_n \qquad (x \in V) . \end{equation} This is a polynomial map $V \to V$. By (4.3) and (5.3), \[ J(x)L_r(x) = U(\pi(x))\,r(-U(\pi(x)))\,e_n = A[tr](\pi(x)) . \]"
(d) Section 6.2: "Let $z \in Z$. A lift of a small positive circle around $z$ that starts at $y$ ends at $\delta y$ for one $\delta \in \Pi_Z$."

=== STATEMENTS
* chains_one : (a). W is a subgroup of GL_n(C), c is in W, k is a natural number. (1) v is in NC^(k) if and only if (1, v) is in NC^(k+1). (2) v -> (1, v) is a bijection of NC^(k) onto the tuples of NC^(k+1) with v_0 = 1. (3) The first rotation of (1, v) is (1, second rotation of v).
* disc_algebraic : (b). In the setting of Section 4 (S : Setting ..) there is a polynomial Delta, not 0, whose set of zeros is D.
* jac_field : (c). For each pencil M_0 + s_n M_1 of the setting, each polynomial r and each x: both equalities of the display.
* lifted_circle : (d). p : Y -> C - Z is a universal covering (IsUCov). For y with 0 < |p(y) - z| < |z' - z| for all other z' in Z there is exactly one continuous lift l on R with l(0) = y of the positive circle of centre z through p(y), and exactly one deck transformation delta with l(2 pi) = delta y.

Differences. (1) lifted_circle holds for each z, also for z not in Z; then the circle is small if it encloses no point of Z. (2) The conjugacy class of the elements delta is not part of lifted_circle; it is TextDeckClass.turn_class.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed sentence.
* chains_one : STRONGER: any subgroup W and any c in W.
* disc_algebraic : STRONGER: D is the set of the zeros of one polynomial that is not 0.
* jac_field : SAME.
* lifted_circle : WEAKER. Missing: the elements delta for the different y are one conjugacy class. TextDeckClass.turn_class has the whole text.
-/

namespace StrongParking.TextPassages

open MvPolynomial Module Matrix Topology Filter
open ComplexParking
open Printed

/-! ## After Theorem 1.5: the second rotation as a first rotation -/
theorem chains_one {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} (c : W) (k : ℕ) :
    (∀ v : Fin (k + 1) → W, v ∈ Sieve.NC c k ↔ (Fin.cons 1 v : Fin (k + 2) → W) ∈ Sieve.NC c (k + 1)) ∧
    Set.BijOn (fun v : Fin (k + 1) → W => (Fin.cons 1 v : Fin (k + 2) → W)) (Sieve.NC c k) {u | u ∈ Sieve.NC c (k + 1) ∧ u 0 = 1} ∧
    ∀ v : Fin (k + 1) → W, Sieve.rotG c (Fin.cons 1 v : Fin (k + 2) → W) = Fin.cons 1 (Sieve.rotH c v) := by
  have h1 : ∀ v : Fin (k + 1) → W, v ∈ Sieve.NC c k ↔ (Fin.cons 1 v : Fin (k + 2) → W) ∈ Sieve.NC c (k + 1) := fun v => by
    have e1 : (List.ofFn (Fin.cons 1 v : Fin (k + 2) → W)).prod = (List.ofFn v).prod := by rw [List.ofFn_succ]; simp
    have e2 : ∑ i, rlen ((Fin.cons 1 v : Fin (k + 2) → W) i) = ∑ i, rlen (v i) := by
      rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, Sieve.rlen_nil, zero_add]
    change ((List.ofFn v).prod = c ∧ ∑ i, rlen (v i) = n) ↔ ((List.ofFn (Fin.cons 1 v : Fin (k + 2) → W)).prod = c ∧ ∑ i, rlen ((Fin.cons 1 v : Fin (k + 2) → W) i) = n)
    rw [e1, e2]
  refine ⟨h1, ⟨fun v hv => ⟨(h1 v).mp hv, rfl⟩, fun v _ v' _ h => ?_, ?_⟩, Sieve.cons_rot c⟩
  · exact (Fin.cons_injective2 h).2
  · rintro u ⟨hu, hu0⟩
    have e : (Fin.cons 1 (Fin.tail u) : Fin (k + 2) → W) = u := by rw [← hu0]; exact Fin.cons_self_tail u
    exact ⟨Fin.tail u, (h1 _).mpr (by rw [e]; exact hu), e⟩

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}

/-! ## Section 4.1: the set `D` is algebraic -/
theorem disc_algebraic (S : Setting W f d θ ds last h) :
    ∃ Δ : MvPolynomial (Fin n) ℂ, Δ ≠ 0 ∧ ∀ s : Fin n → ℂ, s ∈ Disc W f ↔ eval s Δ = 0 := by
  obtain ⟨⟨M0, M1⟩, hM, -⟩ := pencil_exists S
  have hL := lemma_linear S hM
  obtain ⟨Up, hUp⟩ := hL.2.2.1
  have key : ∀ s : Fin n → ℂ, eval s Up.det = (Um last M0 M1 s).det := fun s => by
    rw [hUp, RingHom.map_det]; rfl
  refine ⟨Up.det, fun h0 => ?_, fun s => ?_⟩
  · have h1 : ∀ t : ℂ, (Um last M0 M1 (0 + t • en last)).det = 0 := fun t => by rw [← key, h0, map_zero]
    have h2 : (-(Um last M0 M1 0)).charpoly = 0 := Polynomial.funext fun t => by
      rw [Matrix.eval_charpoly, Polynomial.eval_zero, ← h1 t, hL.2.2.2.2.1, sub_neg_eq_add, add_comm, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
    exact (Matrix.charpoly_monic _).ne_zero h2
  · rw [key]; exact (hL.2.2.2.2.2.2.2.2.2.2 s).symm

/-! ## Section 5.3: the display before (5.8) -/
theorem jac_field (S : Setting W f d θ ds last h) {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (hM : IsPencil f θ last M0 M1)
    (r : Polynomial ℂ) (x : Fin n → ℂ) :
    Jac f x *ᵥ ((Em f θ M1 x * Polynomial.aeval (-(Um last M0 M1 (Pm f x))) r) *ᵥ en last) =
      (Um last M0 M1 (Pm f x) * Polynomial.aeval (-(Um last M0 M1 (Pm f x))) r) *ᵥ en last ∧
    (Um last M0 M1 (Pm f x) * Polynomial.aeval (-(Um last M0 M1 (Pm f x))) r) *ᵥ en last = Apsi last M0 M1 (Polynomial.X * r) (Pm f x) := by
  constructor
  · rw [mulVec_mulVec, ← mul_assoc, (lemma_linear S hM).2.2.2.1]
  · rw [Apsi, map_mul, Polynomial.aeval_X, neg_mul, neg_mulVec, neg_neg]

/-! ## Section 6.2: the lift of a small circle from any point -/
theorem lifted_circle {Z : Finset ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Bs Z} (H : IsUCov Z p) (z : ℂ) (y : Y)
    (hr : ∀ z' ∈ Z, z' ≠ z → ‖(p y : ℂ) - z‖ < ‖z' - z‖) (hy : (p y : ℂ) ≠ z) :
    ∃ l : ℝ → Y, (Continuous l ∧ l 0 = y ∧ ∀ φ : ℝ, (p (l φ) : ℂ) = z + ((p y : ℂ) - z) * Complex.exp (φ * Complex.I)) ∧
      (∀ l' : ℝ → Y, (Continuous l' ∧ l' 0 = y ∧ ∀ φ : ℝ, (p (l' φ) : ℂ) = z + ((p y : ℂ) - z) * Complex.exp (φ * Complex.I)) → l' = l) ∧
      ∃! δ : deck p, l (2 * Real.pi) = δ • y := by
  let q : ℝ → ℂ := fun φ => z + ((p y : ℂ) - z) * Complex.exp (φ * Complex.I)
  have hq : Continuous q := by fun_prop
  have hne : (p y : ℂ) - z ≠ 0 := sub_ne_zero.mpr hy
  have hqZ : ∀ φ, q φ ∉ Z := fun φ hφ => by
    have h1 : q φ - z = ((p y : ℂ) - z) * Complex.exp (φ * Complex.I) := by simp [q]
    have h2 : q φ ≠ z := fun h => by
      rw [h, sub_self] at h1; exact mul_ne_zero hne (Complex.exp_ne_zero _) h1.symm
    have h3 := hr _ hφ h2
    rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] at h3
    exact lt_irrefl _ h3
  have hq0 : q 0 = p y := by simp [q]
  obtain ⟨l, hl, hl0⟩ := Lft.exists (E := ℝ) (Ω := Set.univ) H convex_univ isOpen_univ hq.continuousOn (fun φ _ => hqZ φ) (Set.mem_univ 0) (y0 := y) hq0.symm
  have hq2 : q (2 * Real.pi) = p y := by simp [q, Complex.exp_two_pi_mul_I]
  refine ⟨l, ⟨continuousOn_univ.mp hl.1, hl0, fun φ => hl.2 φ trivial⟩, fun l' ⟨h1, h2, h3⟩ => ?_, ?_⟩
  · exact funext fun φ => Lft.eq H (g := l') (g' := l) ⟨h1.continuousOn, fun φ _ => h3 φ⟩ hl isPreconnected_univ (Set.mem_univ 0) (h2.trans hl0.symm) φ trivial
  · obtain ⟨δ, hδ⟩ := H.trans (y := y) (y' := l (2 * Real.pi)) (Subtype.ext (hq2.symm.trans (hl.2 _ trivial).symm))
    exact ⟨δ, hδ.symm, fun δ' hδ' => H.free (y := y) (hδ'.symm.trans hδ.symm)⟩

end StrongParking.TextPassages
