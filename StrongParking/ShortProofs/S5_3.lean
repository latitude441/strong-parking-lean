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
# Lemma 5.4

This file proves Lemma 5.4 by the proof that the paper prints, except for the steps named under THE LEAN PROOF. The statement is the one of `Statements.lean`. The file does not use the other proof of
Lemma 5.4 in the library; it uses library theorems for other statements.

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
Write Φ_s for the flow of a field at the time s. The hypothesis dG_x A(x) = B_ψ(G(x)) says that G carries trajectories of
A to trajectories of B_ψ. On the numbers t_1, .., t_n the field B_ψ is dt_j/ds = ψ(t_j).

Proof of (1). If A(x) = 0, then B_ψ(G(x)) = 0. Conversely let B_ψ(G(x)) = 0. Then the trajectory of A through x stays in
the fibre of G over G(x). This fibre is finite, so the trajectory is constant and A(x) = 0. By Lemma 5.2(1),
B_ψ(G(x)) = 0 if and only if ψ(a) = 0 for all a in 𝒯(x).

Proof of (2). Take small disjoint open discs about the different numbers a in 𝒯(x). Near a we have
ψ(t) = (t - a)(1 + O(t - a)). So along dt/ds = -ψ(t) in the disc about a,
    d/ds |t - a|² = -2 Re(ψ(t) conj(t - a)) <= -|t - a|².
Hence for s >= 0 the discs are invariant and the solutions tend uniformly to the centres. The roots of a monic
polynomial are continuous in its coefficients. So the points whose roots lie in these discs, each disc with its original
number of roots, form an open neighbourhood Q of G(x), and Q is as small as we want. The flow of -B_ψ preserves Q and
tends uniformly on Q to G(x).
Choose a closed ball K about x that meets the fibre of x only in x, and choose Q disjoint from G(∂K). A trajectory of -A
that starts in the interior of K at a point of G^{-1}(Q) keeps its image in Q, so it cannot reach ∂K; it stays in K and
exists for all s >= 0. On K the only point over G(x) is x, and K is compact, so G ∘ Φ_s -> G(x) uniformly gives
Φ_s -> x uniformly near x. The maps Φ_s are holomorphic with Φ_s(x) = x by (1), so Cauchy's estimates give
    exp(-s dA(x)) = dΦ_s(x) -> 0   (s -> ∞).
But exp(-s dA(x)) fixes each vector of the kernel of dA(x). So this kernel is 0 and dA(x) is invertible.

=== THE LEAN PROOF
Part (1) is `local_error` to `stationary` and `lemma_zeros_one_short`; part (2) is `root_step` to `kernel_fixed` and
`lemma_zeros_two_short`.
- The flows are replaced by Euler polygons with small steps. The projected polygons of A and of B_ψ agree to first order
  in the step, and a uniform bound for the error replaces the uniqueness of trajectories.
- The step maps x -> x - ε A(x) are polynomial and their derivatives at x fix the kernel of dA(x) exactly. So the
  derivatives of the iterated maps, which Cauchy's estimate on a line makes small, take the place of exp(-s dA(x)).

=== FIDELITY
The printed statement:
Let $\psi \in \mathbb C[t]$, let $G \colon \mathbb C^n \to \mathbb C^n$ be a finite polynomial map, and let $A$ be a polynomial vector field on $\mathbb C^n$ with

$$dG_x\,A(x) = B_\psi(G(x)) \qquad (x \in \mathbb C^n) .$$

For $x \in \mathbb C^n$ let $\mathcal T(x)$ be the set of the numbers $t_1, \ldots, t_n$ whose elementary symmetric functions are the coordinates of $G(x)$.

**(1)** $A(x) = 0$ if and only if $\psi(a) = 0$ for every $a \in \mathcal T(x)$.

**(2)** If $\psi(a) = 0$ and $\psi'(a) = 1$ for every $a \in \mathcal T(x)$, then $dA(x)$ is invertible.

The Lean statements in words (these are the words of the list in `Statements.lean`, and names of lemmas in them refer to that list):
* lemma_zeros_one_short : Let psi and B be as in lemma_speed_one, G = (G_1..G_n) polynomials that define a finite map C^n -> C^n (C[x] is a finite module over C[G_1..G_n]), and A = (A_1..A_n) polynomials with sum_j (dG_i/dx_j)(x) A_j(x) = B_i(G(x)) for all x and i. Let x and t be in C^n with e_i(t) = G_i(x) for all i. Then A_i(x) = 0 for all i if and only if psi(t_j) = 0 for all j.
  It has the type of the theorem lemma_zeros_one of the file `Statements.lean`; the last lines of this file check this.
* lemma_zeros_two_short : Let psi, B, G, A, x and t be as in lemma_zeros_one, and let psi(t_j) = 0 and psi'(t_j) = 1 for all j. Then the Jacobian matrix of A at x is invertible.
  It has the type of the theorem lemma_zeros_two of the file `Statements.lean`; the last lines of this file check this.

Differences between the Lean statements and the printed statement:
- One Lean theorem for each of the two parts.
- The numbers `t_1, .., t_n` are given with the hypothesis that their elementary symmetric functions are the coordinates of `G(x)`.
No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ShortProofs.S5_3
noncomputable section
open MvPolynomial Module Matrix Topology Filter
open scoped ComplexOrder
open ComplexParking
open Printed
open NCL NCL.CRG

variable {n : ℕ}
private abbrev V (n : ℕ) := Fin n → ℂ
private abbrev P (n : ℕ) := Fin n → MvPolynomial (Fin n) ℂ

set_option maxHeartbeats 800000

private theorem tri (x y z : V n) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

private theorem smaller {E : Type} [MetricSpace E] {x : E} {U : Set E} (h : U ∈ 𝓝 x) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ U := by
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp h
  exact ⟨r/2,half_pos hr,fun z hz => he (Metric.mem_ball.mpr
    ((Metric.mem_closedBall.mp hz).trans_lt (half_lt_self hr)))⟩

private theorem pm_cont (F : P n) : Continuous (Pm F) :=
  continuous_pi fun i => MvPolynomial.continuous_eval (F i)

private theorem es_cont : Continuous (esv (n := n)) :=
  continuous_pi fun i => MvPolynomial.continuous_eval (esymm (Fin n) ℂ (i+1))

private def step (f : V n → V n) (h : ℝ) (z : V n) := z - (h : ℂ) • f z

private theorem slope_poly (p : MvPolynomial (Fin n) ℂ) (f : V n → V n)
    (hf : Continuous f) :
    ∃ D : ℝ × V n → ℂ, Continuous D ∧ (∀ z, D (0,z) = de z (f z) p) ∧
      ∀ (h : ℝ) z, eval (step f h z) p = eval z p - (h : ℂ) * D (h,z) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨fun _ => 0, continuous_const, by simp [de_C], by simp⟩
  | add p q hp hq =>
    obtain ⟨D,cD,hD,eD⟩ := hp
    obtain ⟨E,cE,hE,eE⟩ := hq
    refine ⟨fun a => D a + E a, cD.add cE, fun z => ?_, fun h z => ?_⟩
    · change D (0,z) + E (0,z) = de z (f z) (p + q)
      rw [hD, hE, de_add]
    · rw [map_add, map_add, eD, eE]; ring
  | mul_X p i hp =>
    obtain ⟨D,cD,hD,eD⟩ := hp
    refine ⟨fun a => D a * (a.2 i - (a.1 : ℂ) * f a.2 i) + eval a.2 p * f a.2 i,
      ?_, fun z => ?_, fun h z => ?_⟩
    · have cp := MvPolynomial.continuous_eval p
      exact (cD.mul (((continuous_apply i).comp continuous_snd).sub
        ((Complex.continuous_ofReal.comp continuous_fst).mul
          ((continuous_apply i).comp (hf.comp continuous_snd))))).add
        ((cp.comp continuous_snd).mul ((continuous_apply i).comp (hf.comp continuous_snd)))
    · simp [hD, de_mul, de_X]
    · rw [map_mul, map_mul, eval_X, eval_X, eD]
      simp only [step, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring

private theorem lip_poly (p : MvPolynomial (Fin n) ℂ) {K : Set (V n)}
    (hK : IsCompact K) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ a ∈ K, ∀ b ∈ K, ‖eval a p - eval b p‖ ≤ L * ‖a-b‖ := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, le_rfl, by simp⟩
  | add p q hp hq =>
    obtain ⟨L,hL,eL⟩ := hp
    obtain ⟨M,hM,eM⟩ := hq
    refine ⟨L+M, by positivity, fun a ha b hb => ?_⟩
    rw [map_add, map_add, add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (eL a ha b hb) (eM a ha b hb))
  | mul_X p i hp =>
    obtain ⟨L,hL,eL⟩ := hp
    obtain ⟨C,hC⟩ := hK.isBounded.exists_norm_le
    obtain ⟨M,hM⟩ := (hK.image (MvPolynomial.continuous_eval p)).isBounded.exists_norm_le
    refine ⟨L*|C|+|M|, by positivity, fun a ha b hb => ?_⟩
    rw [map_mul, map_mul, eval_X, eval_X,
      show eval a p * a i - eval b p * b i =
        (eval a p - eval b p) * a i + eval b p * (a i - b i) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, add_mul, mul_right_comm L]
    exact add_le_add (mul_le_mul (eL a ha b hb)
      ((norm_le_pi_norm a i).trans ((hC a ha).trans (le_abs_self C))) (norm_nonneg _) (by positivity))
      (mul_le_mul ((hM _ ⟨b,hb,rfl⟩).trans (le_abs_self M))
        (norm_le_pi_norm (a-b) i) (norm_nonneg _) (abs_nonneg _))

private theorem lip_pm (B : P n) {K : Set (V n)} (hK : IsCompact K) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ a ∈ K, ∀ b ∈ K, ‖Pm B a - Pm B b‖ ≤ L * ‖a-b‖ := by
  choose l hl el using fun i => lip_poly (B i) hK
  have hp : 0 ≤ ∑ i, l i := Finset.sum_nonneg fun i _ => hl i
  refine ⟨1 + ∑ i, l i, by linarith, fun a ha b hb =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_⟩
  have hi : l i ≤ ∑ j, l j := Finset.single_le_sum (f := l) (fun j _ => hl j) (Finset.mem_univ i)
  exact (el i a ha b hb).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

private theorem local_error (G B : P n) (f : V n → V n) (hf : Continuous f)
    (lies : ∀ z i, de z (f z) (G i) = Pm B (Pm G z) i)
    {K : Set (V n)} (hK : IsCompact K) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ h : ℝ in 𝓝 0, ∀ z ∈ K,
      ‖Pm G (step f h z) - step (Pm B) h (Pm G z)‖ ≤ |h| * b := by
  choose D cD hD eD using fun i => slope_poly (G i) f hf
  have hc : Continuous (fun a : ℝ × V n => Pm B (Pm G a.2) - fun i => D i a) :=
    ((pm_cont B).comp ((pm_cont G).comp continuous_snd)).sub (continuous_pi cD)
  have E : ∀ᶠ h : ℝ in 𝓝 0, ∀ z ∈ K, ‖Pm B (Pm G z) - fun i => D i (h,z)‖ < b := by
    refine hK.eventually_forall_of_forall_eventually
      (P := fun h z => ‖Pm B (Pm G z) - fun i => D i (h,z)‖ < b) fun z _ => ?_
    refine (hc.norm.tendsto (0,z)).eventually_lt_const ?_
    have eq : (fun i => D i (0,z)) = Pm B (Pm G z) := funext fun i => (hD i z).trans (lies z i)
    change ‖Pm B (Pm G z) - fun i => D i (0,z)‖ < b
    rw [eq, sub_self, norm_zero]
    exact hb
  filter_upwards [E] with h eh z hz
  have eq : Pm G (step f h z) - step (Pm B) h (Pm G z) =
      (h : ℂ) • (Pm B (Pm G z) - fun i => D i (h,z)) := by
    funext i
    change eval (step f h z) (G i) - (eval z (G i) - (h : ℂ) * Pm B (Pm G z) i) =
      (h : ℂ) * (Pm B (Pm G z) i - D i (h,z))
    rw [eD]; ring
  rw [eq, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (eh z hz).le (abs_nonneg _)

private theorem isolate {G : P n} (hG : IsFinMap G) (x : V n)
    {U : Set (V n)} (hU : U ∈ 𝓝 x) :
    ∃ K : Set (V n), IsCompact K ∧ K ∈ 𝓝 x ∧ K ⊆ U ∧
      ∀ z ∈ K, Pm G z = Pm G x → z = x := by
  let S := {z | Pm G z = Pm G x} \ {x}
  have hs : IsClosed S := ((fin_fibre hG (Pm G x)).subset
    (show S ⊆ _ from fun _ h => h.1)).isClosed
  obtain ⟨r,hr,he⟩ := smaller
    (inter_mem hU (hs.isOpen_compl.mem_nhds (show x ∈ Sᶜ by simp [S])))
  exact ⟨_, isCompact_closedBall x r, Metric.closedBall_mem_nhds x hr,
    fun _ hz => (he hz).1, fun _ hz eq => by
      by_contra ne
      exact (he hz).2 ⟨eq,ne⟩⟩

private theorem near_fibre {G : P n} {x : V n} {K : Set (V n)} (hK : IsCompact K)
    (hi : ∀ z ∈ K, Pm G z = Pm G x → z = x) {U : Set (V n)} (hU : U ∈ 𝓝 x) :
    ∃ d : ℝ, 0 < d ∧ ∀ z ∈ K, ‖Pm G z - Pm G x‖ < d → z ∈ U := by
  have hc : IsClosed (Pm G '' (K ∩ (interior U)ᶜ)) :=
    ((hK.inter_right isOpen_interior.isClosed_compl).image (pm_cont G)).isClosed
  have h : Pm G x ∈ (Pm G '' (K ∩ (interior U)ᶜ))ᶜ := by
    rintro ⟨z,⟨hz,hn⟩,he⟩
    apply hn
    rw [hi z hz he]
    exact mem_interior_iff_mem_nhds.mpr hU
  obtain ⟨d,hd,he⟩ := Metric.isOpen_iff.mp hc.isOpen_compl _ h
  refine ⟨d,hd, fun z hz hsmall => interior_subset ?_⟩
  by_contra hn
  have hm : Pm G z ∈ Metric.ball (Pm G x) d := by rwa [Metric.mem_ball,dist_eq_norm]
  exact he hm ⟨z,⟨hz,hn⟩,rfl⟩

private theorem barrier {G A : P n} {x : V n} {K : Set (V n)} (hK : IsCompact K)
    (hk : K ∈ 𝓝 x) (hi : ∀ z ∈ K, Pm G z = Pm G x → z = x) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ h : ℝ in 𝓝 0, ∀ z ∈ K,
      ‖Pm G z - Pm G x‖ < 2*d → step (Pm A) h z ∈ K := by
  obtain ⟨a,ha,he⟩ := near_fibre hK hi (isOpen_interior.mem_nhds
    (mem_interior_iff_mem_nhds.mpr hk))
  let S := K ∩ {z | ‖Pm G z - Pm G x‖ ≤ a/2}
  have hs : IsCompact S := hK.inter_right
    (isClosed_le ((pm_cont G).sub continuous_const).norm continuous_const)
  have hc : Continuous (fun p : ℝ × V n => step (Pm A) p.1 p.2) :=
    continuous_snd.sub ((Complex.continuous_ofReal.comp continuous_fst).smul
      ((pm_cont A).comp continuous_snd))
  have e : ∀ᶠ h : ℝ in 𝓝 0, ∀ z ∈ S, step (Pm A) h z ∈ K := by
    refine hs.eventually_forall_of_forall_eventually
      (P := fun h z => step (Pm A) h z ∈ K) fun z hz => ?_
    refine hc.continuousAt.eventually_mem ?_
    have hle : ‖Pm G z - Pm G x‖ ≤ a/2 := hz.2
    have hh := he z hz.1 (hle.trans_lt (by linarith))
    simpa [step] using (mem_interior_iff_mem_nhds.mp hh)
  refine ⟨a/4, by positivity, ?_⟩
  filter_upwards [e] with h eh z hz hsmall
  have hle : ‖Pm G z - Pm G x‖ ≤ a / 2 := by linarith only [hsmall]
  exact eh z ⟨hz,hle⟩

private def rootsField (ψ : Polynomial ℂ) (u : V n) : V n := fun i => ψ.eval (u i)

private theorem one_step {G A B : P n} {ψ : Polynomial ℂ}
    (hB : IsBf ψ B) (hA : Lies G A B) {K J : Set (V n)}
    (hK : IsCompact K) (hJ : IsCompact J) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ b : ℝ, 0 < b → ∀ᶠ h : ℝ in 𝓝 0, 0 < h →
      ∀ z ∈ K, ∀ u ∈ J,
      ‖Pm G (step (Pm A) h z) - esv (step (rootsField ψ) h u)‖ + b ≤
        Real.exp (h*L) * (‖Pm G z - esv u‖ + b) := by
  obtain ⟨L,hL,hl⟩ := lip_pm B ((hK.image (pm_cont G)).union (hJ.image es_cont))
  refine ⟨L,hL,fun b hb => ?_⟩
  let E : P n := fun i => esymm (Fin n) ℂ (i+1)
  have hr : Continuous (rootsField (n := n) ψ) :=
    continuous_pi fun i => ψ.continuous.comp (continuous_apply i)
  have he : ∀ u i, de u (rootsField ψ u) (E i) = Pm B (Pm E u) i := by
    intro u i
    change _ = eval (esv u) (B i)
    rw [hB u i, de]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have e₁ := local_error G B (Pm A) (pm_cont A) hA hK (half_pos hb)
  have e₂ := local_error E B (rootsField ψ) hr he hJ (half_pos hb)
  filter_upwards [e₁,e₂] with h e₁ e₂ hh z hz u hu
  let a := Pm G z
  let c := esv u
  let f := step (Pm B) h
  have hlip : ‖Pm B a - Pm B c‖ ≤ L * ‖a-c‖ :=
    hl a (Or.inl ⟨z,hz,rfl⟩) c (Or.inr ⟨u,hu,rfl⟩)
  have hf : ‖f a - f c‖ ≤ ‖a-c‖ + h * (L * ‖a-c‖) := by
    dsimp only [f,step]
    rw [sub_sub_sub_comm, ← smul_sub]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hh.le]
    exact mul_le_mul_of_nonneg_left hlip hh.le
  let a' := Pm G (step (Pm A) h z)
  let c' := esv (step (rootsField ψ) h u)
  have ha : ‖a' - f a‖ ≤ h * (b/2) := by
    have e := e₁ z hz
    rw [abs_of_pos hh] at e
    exact e
  have hc : ‖f c - c'‖ ≤ h * (b/2) := by
    rw [norm_sub_rev]
    have e := e₂ u hu
    rw [abs_of_pos hh] at e
    exact e
  calc
    ‖a' - c'‖ + b ≤ (h*(b/2) + (‖a-c‖ + h * (L * ‖a-c‖) + h*(b/2))) + b := by
      exact add_le_add ((tri a' (f a) c').trans
        (add_le_add ha ((tri (f a) (f c) c').trans
          (add_le_add hf hc)))) le_rfl
    _ ≤ (h*L + 1) * (‖a-c‖ + b) := by nlinarith [mul_nonneg (mul_pos hh hb).le (sub_nonneg.mpr hL)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by positivity)

-- The same mesh works simultaneously for all the permitted initial data.
private theorem track {G A B : P n} {ψ : Polynomial ℂ}
    (hB : IsBf ψ B) (hA : Lies G A B) {K J : Set (V n)} (hK : IsCompact K)
    (hJ : IsCompact J) {y : V n} {d : ℝ} (hd : 0 < d)
    (wall : ∀ᶠ h : ℝ in 𝓝 0, ∀ z ∈ K, ‖Pm G z - y‖ < 2*d → step (Pm A) h z ∈ K)
    {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    ∃ (h : ℝ) (N : ℕ), 0 < h ∧ h ≤ 1 ∧ (N : ℝ)*h = T ∧
      ∀ z ∈ K, ∀ u, Pm G z = esv u →
      (∀ k : ℕ, (step (rootsField ψ) h)^[k] u ∈ J ∧
        ‖esv ((step (rootsField ψ) h)^[k] u) - y‖ < d) →
      ∀ k : ℕ, k ≤ N →
        (step (Pm A) h)^[k] z ∈ K ∧
        ‖Pm G ((step (Pm A) h)^[k] z) - esv ((step (rootsField ψ) h)^[k] u)‖ < ε := by
  obtain ⟨L,hL,eL⟩ := one_step hB hA hK hJ
  let b := min d ε / Real.exp (T*L)
  have hb : 0 < b := by unfold b; positivity
  have eb : Real.exp (T*L) * b = min d ε := mul_div_cancel₀ _ (Real.exp_pos _).ne'
  obtain ⟨δ,hδ,eδ⟩ := Metric.eventually_nhds_iff_ball.mp
    (wall.and ((eL b hb).and (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))))
  obtain ⟨N,hN⟩ := exists_nat_gt (T/δ)
  have hn : 0 < (N : ℝ) := (by positivity : 0 < T/δ).trans hN
  let h := T / (N : ℝ)
  have hh : 0 < h := div_pos hT hn
  have ht : (N : ℝ) * h = T := mul_div_cancel₀ _ hn.ne'
  have hs : h < δ := (div_lt_iff₀ hn).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hN)
  obtain ⟨hw,he,h1⟩ := eδ h (by rwa [Metric.mem_ball,dist_zero_right,Real.norm_of_nonneg hh.le])
  refine ⟨h,N,hh,le_of_lt h1,ht,fun z hz u hu run => ?_⟩
  let Z := fun k : ℕ => (step (Pm A) h)^[k] z
  let U := fun k : ℕ => (step (rootsField ψ) h)^[k] u
  have small : ∀ k : ℕ, k ≤ N → ‖Pm G (Z k) - esv (U k)‖ + b ≤
      Real.exp ((k:ℝ)*h*L)*b → ‖Pm G (Z k) - esv (U k)‖ < min d ε := by
    intro k hk hbound
    have hk' : (k:ℝ)*h ≤ T := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh.le).trans ht.le
    have hle : Real.exp ((k:ℝ)*h*L)*b ≤ Real.exp (T*L)*b :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hk' (by linarith))) hb.le
    exact (lt_add_of_pos_right _ hb).trans_le (hbound.trans (hle.trans eb.le))
  have est : ∀ k : ℕ, k ≤ N → Z k ∈ K ∧ ‖Pm G (Z k) - esv (U k)‖ + b ≤
      Real.exp ((k:ℝ)*h*L)*b := by
    intro k hk
    induction k with
    | zero => exact ⟨hz, by simp [Z,U,hu]⟩
    | succ k ih =>
      have hk' := Nat.le_of_succ_le hk
      obtain ⟨hkK,hkE⟩ := ih hk'
      have close := (lt_min_iff.mp (small k hk' hkE)).1
      have hw' : ‖Pm G (Z k) - y‖ < 2*d := by
        refine (tri _ (esv (U k)) _).trans_lt ?_
        rw [two_mul]; exact add_lt_add close (run k).2
      have zS : Z (k+1) = step (Pm A) h (Z k) := Function.iterate_succ_apply' _ _ _
      have uS : U (k+1) = step (rootsField ψ) h (U k) := Function.iterate_succ_apply' _ _ _
      rw [zS,uS]
      refine ⟨hw _ hkK hw', (he hh _ hkK _ (run k).1).trans ?_⟩
      rw [Nat.cast_succ, show ((k:ℝ)+1)*h*L = h*L + (k:ℝ)*h*L by ring,
        Real.exp_add, mul_assoc (Real.exp _) (Real.exp _) b]
      exact mul_le_mul_of_nonneg_left hkE (Real.exp_pos _).le
  intro k hk
  exact ⟨(est k hk).1, (lt_min_iff.mp (small k hk (est k hk).2)).2⟩

private theorem stationary {G A B : P n} {ψ : Polynomial ℂ}
    (hB : IsBf ψ B) (hG : IsFinMap G) (hA : Lies G A B) {x t : V n}
    (ht : esv t = Pm G x) (h0 : ∀ j, ψ.eval (t j) = 0) : Pm A x = 0 := by
  by_contra hn
  let r := ‖Pm A x‖ / 3
  have hr : 0 < r := div_pos (norm_pos_iff.mpr hn) (by norm_num)
  have hu := inter_mem (Metric.ball_mem_nhds x hr)
    ((pm_cont A).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (Pm A x) hr))
  obtain ⟨K,hK,hk,hsub,hi⟩ := isolate hG x hu
  obtain ⟨d,hd,hw⟩ := barrier (A := A) hK hk hi
  obtain ⟨h,N,hh,_,htime,he⟩ := track hB hA hK (isCompact_singleton (x := t)) hd hw
    (T := 1) (ε := 1) one_pos one_pos
  have hfix : step (rootsField ψ) h t = t := by
    have hzero : rootsField ψ t = 0 := funext h0
    simp [step,hzero]
  let Z := fun k : ℕ => (step (Pm A) h)^[k] x
  have stay : ∀ k : ℕ, k ≤ N → ‖Z k - x‖ < r ∧ ‖Pm A (Z k) - Pm A x‖ < r := by
    intro k hk'
    have e := he x (mem_of_mem_nhds hk) t ht.symm
      (fun j => by rw [Function.iterate_fixed hfix j, ht]; simp [hd]) k hk'
    have hh' := hsub e.1
    exact ⟨by simpa only [Metric.mem_ball,dist_eq_norm] using hh'.1,
      by simpa only [Set.mem_preimage,Metric.mem_ball,dist_eq_norm] using hh'.2⟩
  have drift : ∀ k : ℕ, k ≤ N →
      ‖Z k - x + (((k:ℝ)*h : ℝ) : ℂ) • Pm A x‖ ≤ (k:ℝ)*h*r := by
    intro k hk'
    induction k with
    | zero => simp [Z]
    | succ k ih =>
      have hk0 := Nat.le_of_succ_le hk'
      have hs : Z (k+1) = Z k - (h : ℂ) • Pm A (Z k) := Function.iterate_succ_apply' _ _ _
      rw [hs, show Z k - (h : ℂ) • Pm A (Z k) - x + ((((k+1:ℕ):ℝ)*h : ℝ) : ℂ) • Pm A x =
        (Z k - x + (((k:ℝ)*h : ℝ) : ℂ) • Pm A x) -
        (h : ℂ) • (Pm A (Z k) - Pm A x) by push_cast; module]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hh.le, Nat.cast_succ]
      nlinarith [ih hk0, mul_le_mul_of_nonneg_left (stay k hk0).2.le hh.le]
  have ef := drift N le_rfl
  rw [htime, Complex.ofReal_one, one_smul, one_mul] at ef
  have e := norm_sub_le (Z N - x + Pm A x) (Z N - x)
  rw [add_sub_cancel_left] at e
  have lt := (stay N le_rfl).1
  unfold r at ef lt
  linarith only [ef, e, lt, norm_nonneg (Pm A x)]

theorem lemma_zeros_one_short {ψ : Polynomial ℂ} {G A B : Fin n → MvPolynomial (Fin n) ℂ} (hB : IsBf ψ B) (hG : IsFinMap G) (hA : Lies G A B) {x t : Fin n → ℂ} (ht : esv t = Pm G x) :
    (∀ i, eval x (A i) = 0) ↔ ∀ j, ψ.eval (t j) = 0 := by
  constructor
  · intro h
    apply (lemma_speed_one hB t).mp
    intro i
    rw [ht, ← hA x i]
    simp [h]
  · intro h j
    exact congrFun (stationary hB hG hA ht h) j

-- Properness turns simultaneous open discs for all orderings into a
-- neighbourhood downstairs, including at a multiple root.
private theorem es_proper [Nonempty (Fin n)] : IsProperMap (esv (n := n)) := by
  obtain ⟨u,hu,hmin⟩ := (isCompact_sphere (0 : V n) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) es_cont.norm.continuousOn
  have hp : 0 < ‖esv u‖ := by
    rw [norm_pos_iff]
    intro h
    rw [esv_zero_imp h] at hu
    simp at hu
  rw [isProperMap_iff_tendsto_cocompact]
  refine ⟨es_cont, ?_⟩
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  refine Filter.tendsto_atTop_mono' _ ?_
    (Filter.Tendsto.const_mul_atTop hp tendsto_norm_cobounded_atTop)
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with x hx
  have hx0 : ‖x‖ ≠ 0 := by linarith
  let y : V n := ((‖x‖ : ℂ)⁻¹) • x
  have hy : y ∈ Metric.sphere (0 : V n) 1 := by simp [y,norm_smul,inv_mul_cancel₀ hx0]
  have h1 : ‖esv u‖ ≤ ‖esv y‖ := hmin hy
  obtain ⟨j,hj⟩ : ∃ j, ‖esv y‖ = ‖esv y j‖ := by
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin n))
      (fun j => ‖esv y j‖)
    refine ⟨j, le_antisymm ?_ (norm_le_pi_norm _ j)⟩
    rw [← hj]
    exact (pi_norm_le_iff_of_nonempty _).mpr fun i =>
      Finset.le_sup' (fun j => ‖esv y j‖) (Finset.mem_univ i)
  have h2 : x = (‖x‖ : ℂ) • y := by
    simp only [y, smul_smul]; rw [mul_inv_cancel₀ (by exact_mod_cast hx0), one_smul]
  have h3 : ‖esv x j‖ = ‖x‖ ^ (j.val + 1) * ‖esv y j‖ := by
    conv_lhs => rw [h2]
    have e : esv ((‖x‖ : ℂ) • y) j = (‖x‖ : ℂ) ^ (j.val + 1) * esv y j :=
      esymm_scale y _ _
    rw [e,norm_mul,norm_pow,Complex.norm_real,norm_norm]
  calc ‖esv u‖ * ‖x‖ ≤ ‖esv y j‖ * ‖x‖ :=
          mul_le_mul_of_nonneg_right (h1.trans hj.le) (norm_nonneg _)
    _ ≤ ‖esv y j‖ * ‖x‖ ^ (j.val + 1) :=
          mul_le_mul_of_nonneg_left (le_self_pow₀ hx (by omega)) (norm_nonneg _)
    _ = ‖esv x j‖ := by rw [h3,mul_comm]
    _ ≤ _ := norm_le_pi_norm _ j

private theorem root_near (ψ : Polynomial ℂ) (a : ℂ)
    (ha : ψ.eval a = 0) (ha' : (Polynomial.derivative ψ).eval a = 1) :
    ∀ᶠ w : ℂ in 𝓝 a, ‖ψ.eval w - (w-a)‖ ≤ 1/2 * ‖w-a‖ := by
  let f := fun z => ψ.eval z
  have hf : HasDerivAt f 1 a := by rw [← ha']; exact ψ.hasDerivAt a
  have hc : ContinuousAt (dslope f a) a := continuousAt_dslope_same.mpr hf.differentiableAt
  have hlim : Tendsto (dslope f a) (𝓝 a) (𝓝 1) := by
    simpa [dslope, hf.deriv] using hc.tendsto
  filter_upwards [hlim.eventually (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ) < 1/2))]
    with w hw
  rw [dist_eq_norm] at hw
  have e := sub_smul_dslope f a w
  change (w-a) * dslope f a w = ψ.eval w - ψ.eval a at e
  rw [ha,sub_zero] at e
  rw [← e, show (w-a)*dslope f a w - (w-a) = (dslope f a w - 1)*(w-a) by ring, norm_mul]
  exact mul_le_mul_of_nonneg_right hw.le (norm_nonneg _)

private theorem root_step {ψ : Polynomial ℂ} {u c : V n} {h : ℝ}
    (hh : 0 < h) (h1 : h ≤ 1)
    (he : ∀ i, ‖ψ.eval (u i) - (u i - c i)‖ ≤ 1/2 * ‖u i - c i‖) :
    ‖step (rootsField ψ) h u - c‖ ≤ (1 - h/2) * ‖u-c‖ := by
  have hpos : 0 ≤ 1-h/2 := by linarith
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  change ‖u i - (h:ℂ) * ψ.eval (u i) - c i‖ ≤ _
  rw [show u i - (h:ℂ) * ψ.eval (u i) - c i =
    ((1-h : ℝ) : ℂ) * (u i - c i) - (h:ℂ) * (ψ.eval (u i) - (u i - c i)) by
      push_cast; ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr h1), Real.norm_of_nonneg hh.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (norm_le_pi_norm (u-c) i) hpos)
  change _ ≤ (1-h/2) * ‖u i - c i‖
  nlinarith [mul_le_mul_of_nonneg_left (he i) hh.le]

private theorem centres {t : V n} {ψ : Polynomial ℂ}
    (h0 : ∀ j, ψ.eval (t j) = 0) (h1 : ∀ j, (Polynomial.derivative ψ).eval (t j) = 1) :
    {c | esv c = esv t}.Finite ∧ ∀ c : V n, esv c = esv t →
      ∀ i, ψ.eval (c i) = 0 ∧ (Polynomial.derivative ψ).eval (c i) = 1 := by
  classical
  have transfer : ∀ φ : Polynomial ℂ, (∀ j, φ.eval (t j) = 0) →
      ∀ c : V n, esv c = esv t → ∀ i, φ.eval (c i) = 0 := by
    intro φ hh c hc
    obtain ⟨B,hB,_⟩ := bf_exists (n := n) φ
    apply (lemma_speed_one hB c).mp
    rw [hc]
    exact (lemma_speed_one hB t).mpr hh
  constructor
  · let χ := ∏ j, (Polynomial.X - Polynomial.C (t j))
    have hχ : ∀ j, χ.eval (t j) = 0 := by
      intro j
      unfold χ
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    refine (Set.Finite.pi' (t := fun _ : Fin n => Set.range t)
      (fun _ => Set.finite_range t)).subset fun c hc i => ?_
    have hh := transfer χ hχ c hc i
    unfold χ at hh
    rw [Polynomial.eval_prod] at hh
    obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp hh
    exact ⟨j, (sub_eq_zero.mp (by simpa using hj : c i - t j = 0)).symm⟩
  · intro c hc i
    refine ⟨transfer ψ h0 c hc i, ?_⟩
    have hh := transfer (Polynomial.derivative ψ - 1) (fun j => by simp [h1]) c hc i
    simpa [sub_eq_zero] using hh

private theorem root_run {ψ : Polynomial ℂ} {c u : V n} {r h : ℝ}
    (he : ∀ w : V n, ‖w-c‖ < r →
      ∀ i, ‖ψ.eval (w i) - (w i - c i)‖ ≤ 1/2 * ‖w i - c i‖)
    (hu : ‖u-c‖ < r) (hh : 0 < h) (h1 : h ≤ 1) (k : ℕ) :
    ‖(step (rootsField ψ) h)^[k] u - c‖ < r ∧
    (1 + (k:ℝ)*h/2) * ‖(step (rootsField ψ) h)^[k] u - c‖ < r := by
  induction k with
  | zero => simpa using hu
  | succ k ih =>
    let w := (step (rootsField ψ) h)^[k] u
    have hs : ‖step (rootsField ψ) h w - c‖ ≤ (1 - h/2) * ‖w-c‖ :=
      root_step hh h1 (he w ih.1)
    rw [Function.iterate_succ_apply']
    refine ⟨hs.trans_lt (lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
      (by linarith)) ih.1), ?_⟩
    rw [Nat.cast_succ]
    refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans_lt ?_
    rw [← mul_assoc]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) ih.2
    nlinarith [show 0 ≤ (k:ℝ)*h^2 by positivity]

set_option maxHeartbeats 3200000 in
private theorem uniform_es {S : Set (V n)} (hs : S.Finite) {y : V n}
    (ce : ∀ c : S, esv c.val = y) {a : ℝ} (ha : 0 < a) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ c : S, ∀ u : V n, ‖u-c.val‖ < ρ → ‖esv u - y‖ < a := by
  classical
  let _ : Fintype S := hs.fintype
  have ev : ∀ᶠ w : V n in 𝓝 0, ∀ c : S, ‖esv (w + c.val) - y‖ < a := by
    refine eventually_all.mpr fun c => ?_
    have e : Continuous (fun w : V n => esv (w + c.val)) :=
      es_cont.comp (continuous_id.add continuous_const)
    refine ((e.sub (continuous_const (y := y))).norm.tendsto 0).eventually_lt_const ?_
    change ‖esv (0 + c.val) - y‖ < a
    rw [zero_add, ce c, sub_self, norm_zero]
    exact ha
  obtain ⟨ρ,hρ,eρ⟩ := Metric.eventually_nhds_iff_ball.mp ev
  refine ⟨ρ,hρ,fun c u hu => ?_⟩
  have hm : u - c.val ∈ Metric.ball 0 ρ := by rwa [Metric.mem_ball,dist_zero_right]
  simpa only [sub_add_cancel] using eρ (u-c.val) hm c

set_option maxHeartbeats 3200000 in
private theorem uniform_discs {S : Set (V n)} (hs : S.Finite) {ψ : Polynomial ℂ}
    (hc : ∀ c : S, ∀ i, ψ.eval (c.val i) = 0 ∧ (Polynomial.derivative ψ).eval (c.val i) = 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ c : S, ∀ w : V n, ‖w-c.val‖ < r →
      ∀ i, ‖ψ.eval (w i) - (w i - c.val i)‖ ≤ 1/2 * ‖w i - c.val i‖ := by
  classical
  let _ : Fintype S := hs.fintype
  have ev : ∀ᶠ w : V n in 𝓝 0, ∀ c : S, ∀ i,
      ‖ψ.eval ((w+c.val) i) - ((w+c.val) i - c.val i)‖ ≤
        1/2 * ‖(w+c.val) i - c.val i‖ := by
    refine eventually_all.mpr fun c => eventually_all.mpr fun i => ?_
    obtain ⟨hz,ho⟩ := hc c i
    have hlim : Tendsto (fun w : V n => (w+c.val) i) (𝓝 0) (𝓝 (c.val i)) := by
      have h : Continuous (fun w : V n => (w+c.val) i) :=
        (continuous_apply i).comp (continuous_id.add continuous_const)
      simpa using h.tendsto 0
    exact hlim.eventually (root_near ψ _ hz ho)
  obtain ⟨r,hr,er⟩ := Metric.eventually_nhds_iff_ball.mp ev
  refine ⟨r,hr,fun c w he => ?_⟩
  have hm : w - c.val ∈ Metric.ball 0 r := by rwa [Metric.mem_ball,dist_zero_right]
  simpa only [sub_add_cancel] using er (w-c.val) hm c

private theorem root_neighbourhood [Nonempty (Fin n)] {t y : V n} (ht : esv t = y)
    {r : ℝ} (hr : 0 < r) :
    ∃ Q ∈ 𝓝 y, ∀ u : V n, esv u ∈ Q → ∃ c : {c : V n // esv c = esv t}, ‖u-c.val‖ < r := by
  let S := {c : V n | esv c = esv t}
  let O := ⋃ c : S, Metric.ball c.val r
  have hO : IsOpen O := isOpen_iUnion fun _ => Metric.isOpen_ball
  let Q := (esv '' Oᶜ)ᶜ
  have hQ : IsOpen Q := (es_proper.isClosedMap _ hO.isClosed_compl).isOpen_compl
  have hqy : y ∈ Q := by
    rintro ⟨u,hu,he⟩
    let c : S := ⟨u,he.trans ht.symm⟩
    have hm : u ∈ Metric.ball c.val r := Metric.mem_ball_self hr
    have hin : u ∈ O := Set.mem_iUnion.mpr ⟨c,hm⟩
    exact hu hin
  refine ⟨Q,hQ.mem_nhds hqy,fun u hu => ?_⟩
  have huo : u ∈ O := by
    by_contra hn
    exact hu ⟨u,hn,rfl⟩
  obtain ⟨c,hcu⟩ := Set.mem_iUnion.mp huo
  refine ⟨c,?_⟩
  rw [← dist_eq_norm]
  exact Metric.mem_ball.mp hcu

private theorem end_radius {r ρ t z : ℝ} (ht : 0 < t) (hz : 0 ≤ z)
    (he : (1+t/2)*z < r) (eq : t*ρ = 2*r) : z < ρ := by
  by_contra! hbad
  linarith only [he, eq, hz, mul_le_mul_of_nonneg_left hbad ht.le]

-- A single open set of coefficients works for all terminal tolerances.
set_option maxHeartbeats 3200000 in
private theorem root_control [Nonempty (Fin n)] {ψ : Polynomial ℂ} {t y : V n}
    (ht : esv t = y) (h0 : ∀ j, ψ.eval (t j) = 0)
    (h1 : ∀ j, (Polynomial.derivative ψ).eval (t j) = 1) {d : ℝ} (hd : 0 < d) :
    ∃ Q ∈ 𝓝 y, ∀ b : ℝ, 0 < b → ∃ T : ℝ, 0 < T ∧
      ∀ (h : ℝ) (N : ℕ), 0 < h → h ≤ 1 → (N : ℝ)*h = T →
      ∀ u : V n, esv u ∈ Q →
        (∀ k : ℕ, ‖esv ((step (rootsField ψ) h)^[k] u) - y‖ < d) ∧
        ‖esv ((step (rootsField ψ) h)^[N] u) - y‖ < b := by
  let S := {c : V n | esv c = esv t}
  obtain ⟨hs,hc⟩ := centres h0 h1
  have ce : ∀ c : S, esv c.val = y := fun c => Eq.trans c.property ht
  obtain ⟨r₀,hr₀,er₀⟩ := uniform_es hs ce hd
  obtain ⟨r₁,hr₁,er₁⟩ := uniform_discs (ψ := ψ) hs (fun c => hc c.val c.property)
  let r := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  obtain ⟨Q,hQ,hLift⟩ := root_neighbourhood ht hr
  refine ⟨Q,hQ,fun b hb => ?_⟩
  obtain ⟨ρ,hρ,eρ⟩ := uniform_es hs ce hb
  let T := 2*r/ρ
  have hT : 0 < T := div_pos (mul_pos (by norm_num) hr) hρ
  refine ⟨T,hT,fun h N hh hh1 hN u hu => ?_⟩
  obtain ⟨c,hcu⟩ := hLift u hu
  let W := fun k : ℕ => (step (rootsField ψ) h)^[k] u
  have est : ∀ k : ℕ, ‖W k - c.val‖ < r ∧
      (1+(k:ℝ)*h/2) * ‖W k - c.val‖ < r := by
    intro k
    exact root_run (ψ := ψ) (c := c.val) (r := r)
      (fun w he => er₁ c w (lt_min_iff.mp he).2) hcu hh hh1 k
  refine ⟨fun k => er₀ c (W k) (lt_min_iff.mp (est k).1).1, eρ c (W N) ?_⟩
  have he := (est N).2
  rw [hN] at he
  exact end_radius hT (norm_nonneg _) he (div_mul_cancel₀ _ hρ.ne')

set_option maxHeartbeats 3200000 in
private theorem contraction [Nonempty (Fin n)] {ψ : Polynomial ℂ} {G A B : P n}
    (hB : IsBf ψ B) (hG : IsFinMap G) (hA : Lies G A B) {x t : V n}
    (ht : esv t = Pm G x) (h0 : ∀ j, ψ.eval (t j) = 0)
    (h1 : ∀ j, (Polynomial.derivative ψ).eval (t j) = 1) :
    ∃ U ∈ 𝓝 x, ∀ ε : ℝ, 0 < ε → ∃ (h : ℝ) (N : ℕ),
      ∀ z ∈ U, ‖(step (Pm A) h)^[N] z - x‖ < ε := by
  classical
  obtain ⟨K,hK,hk,_,hi⟩ := isolate hG x (Filter.univ_mem : Set.univ ∈ 𝓝 x)
  obtain ⟨d,hd,hw⟩ := barrier (A := A) hK hk hi
  obtain ⟨Q,hQ,control⟩ := root_control ht h0 h1 hd
  have hpre : Pm G ⁻¹' Q ∈ 𝓝 x := (pm_cont G).continuousAt.preimage_mem_nhds hQ
  refine ⟨K ∩ Pm G ⁻¹' Q, inter_mem hk hpre, fun ε hε => ?_⟩
  obtain ⟨a,ha,ea⟩ := near_fibre hK hi (Metric.ball_mem_nhds x hε)
  obtain ⟨T,hT,base⟩ := control (a/2) (half_pos ha)
  let J := esv ⁻¹' Metric.closedBall (Pm G x) d
  have hJ : IsCompact J := es_proper.isCompact_preimage (isCompact_closedBall _ _)
  obtain ⟨h,N,hh,hh1,hN,run⟩ := track hB hA hK hJ hd hw hT (half_pos ha)
  refine ⟨h,N,fun z hz => ?_⟩
  obtain ⟨u,hu⟩ := esv_surj (Pm G z)
  have huQ : esv u ∈ Q := by rw [hu]; exact hz.2
  obtain ⟨stays,close⟩ := base h N hh hh1 hN u huQ
  let W := fun k : ℕ => (step (rootsField ψ) h)^[k] u
  have inJ : ∀ k, W k ∈ J := by
    intro k
    change esv (W k) ∈ Metric.closedBall (Pm G x) d
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact (stays k).le
  obtain ⟨hkN,heN⟩ := run z hz.1 u hu.symm (fun k => ⟨inJ k,stays k⟩) N le_rfl
  have near : ‖Pm G ((step (Pm A) h)^[N] z) - Pm G x‖ < a :=
    (tri _ (esv (W N)) _).trans_lt ((add_lt_add heN close).trans_eq (add_halves a))
  have hend := Metric.mem_ball.mp (ea _ hkN near)
  rwa [dist_eq_norm] at hend

private theorem dstep {A : P n} (h : ℝ) {f : ℂ → V n} {v : V n}
    {a : ℂ} (hf : HasDerivAt f v a) :
    HasDerivAt (fun w => step (Pm A) h (f w))
      (v - (h:ℂ) • (dT A (f a) *ᵥ v)) a := by
  refine hasDerivAt_pi.mpr fun i => ?_
  exact (hasDerivAt_pi.mp hf i).sub ((deriv_curve (A i) hf).const_mul (h:ℂ))

private theorem kernel_fixed {A : P n} {x v : V n} (hx : Pm A x = 0)
    (hv : dT A x *ᵥ v = 0) (h : ℝ) (N : ℕ) :
    (∀ a : ℂ, ∃ p, HasDerivAt (fun w : ℂ => (step (Pm A) h)^[N] (x + w • v)) p a) ∧
    HasDerivAt (fun w : ℂ => (step (Pm A) h)^[N] (x + w • v)) v 0 := by
  have hf : step (Pm A) h x = x := by simp [step,hx]
  induction N with
  | zero =>
    have line : ∀ a : ℂ, HasDerivAt (fun w : ℂ => x + w • v) v a :=
      fun a => by simpa using ((hasDerivAt_id a).smul_const v).const_add x
    exact ⟨fun a => ⟨v,line a⟩,line 0⟩
  | succ N ih =>
    simp only [Function.iterate_succ_apply']
    constructor
    · intro a
      obtain ⟨p,hp⟩ := ih.1 a
      exact ⟨_, dstep (A := A) h hp⟩
    · simpa only [zero_smul,add_zero,Function.iterate_fixed hf N,hv,smul_zero,sub_zero]
        using dstep (A := A) h ih.2

theorem lemma_zeros_two_short {ψ : Polynomial ℂ} {G A B : Fin n → MvPolynomial (Fin n) ℂ} (hB : IsBf ψ B) (hG : IsFinMap G) (hA : Lies G A B) {x t : Fin n → ℂ} (ht : esv t = Pm G x)
    (h0 : ∀ j, ψ.eval (t j) = 0) (h1 : ∀ j, (Polynomial.derivative ψ).eval (t j) = 1) : IsUnit (dT A x) := by
  classical
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v,hv,hker⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  apply hv
  funext i
  let _ : Nonempty (Fin n) := ⟨i⟩
  have hx : Pm A x = 0 := funext ((lemma_zeros_one_short hB hG hA ht).mpr h0)
  obtain ⟨U,hU,shrink⟩ := contraction hB hG hA ht h0 h1
  have hl : Continuous (fun w : ℂ => x + w • v) := by fun_prop
  have hu : (fun w : ℂ => x + w • v) ⁻¹' U ∈ 𝓝 (0 : ℂ) :=
    (hl.tendsto 0) (show U ∈ 𝓝 (x + (0:ℂ) • v) by simpa using hU)
  obtain ⟨r,hr,er⟩ := smaller hu
  change v i = 0
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  obtain ⟨h,N,e⟩ := shrink (‖v i‖ * r / 2) (by positivity)
  let f := fun w : ℂ => ((step (Pm A) h)^[N] (x + w • v)) i - x i
  obtain ⟨ha,hd⟩ := kernel_fixed hx hker h N
  have hf : HasDerivAt f (v i) 0 := (hasDerivAt_pi.mp hd i).sub_const (x i)
  have bound : ‖deriv f 0‖ ≤ (‖v i‖ * r / 2) / r := by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr ?_ fun w hw => ?_
    · refine DifferentiableOn.diffContOnCl fun w _ => ?_
      obtain ⟨p,hp'⟩ := ha w
      exact ((hasDerivAt_pi.mp hp' i).sub_const (x i)).differentiableAt.differentiableWithinAt
    · exact (norm_le_pi_norm ((step (Pm A) h)^[N] (x + w • v) - x) i).trans
        (e _ (er (Metric.sphere_subset_closedBall hw))).le
  rw [hf.deriv, le_div_iff₀ hr] at bound
  nlinarith [mul_pos hp hr]

end
end ShortProofs.S5_3

/-! The statements are the statements of the paper: each theorem has the same type as the theorem for this statement in `Statements.lean` or `Separate.lean`. -/

example : type_of% @StrongParking.lemma_zeros_one := @ShortProofs.S5_3.lemma_zeros_one_short
example : type_of% @StrongParking.lemma_zeros_two := @ShortProofs.S5_3.lemma_zeros_two_short
