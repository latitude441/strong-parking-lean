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
# Lemma 4.8

This file proves Lemma 4.8 by the proof that the paper prints, except for the steps named under THE LEAN PROOF. The statement is the one of `Statements.lean`. The file does not use the other proof of
Lemma 4.8 in the library; it uses library theorems for other statements.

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
Write D for the discriminant locus, the image under π of the union of the mirrors, λ*s for the weighted dilation
(λ^{d_i} s_i)_i, and c for the element with c v = ζ^{-1} v, π(v) = e_n, ζ = e^{2πi/h}. The roots of λ*s are the
numbers λ^h t, t a root of s.

Step 1, a large circle. Take ϱ > max|t|. The circles λ*s + ϱ e^{iφ} e_n, 0 <= λ <= 1, avoid D and give a free homotopy.
At λ = 0 the lift ϱ^{1/h} e^{iφ/h} v ends at c^{-1} times its start. Remove small open discs about the different roots
from the large disc and cut along disjoint arcs that join each inner circle to the outer one. The result is a disc.
Reading its boundary expresses c^{-1} as a product of conjugates of the w_t, one for each root t.

Step 2, a small circle. For x in V take an open ball B about x in an invariant norm, with a diameter smaller than all
nonzero distances between points of the orbit W x. Then w B = B for w in W_x, and w B does not meet B otherwise. The
map π is open and its fibres are the orbits. So π^{-1}(π(B)) is the disjoint union of the balls w B, and π induces a
homeomorphism from B/W_x onto an open neighbourhood of π(x). A lift of a loop in π(B) \ D that starts in B stays in B.
For x = x_t this shows that w_t is conjugate to an element of W_{x_t}.

Step 3, the ranks. By Lemma 4.6, U(s) + t = J(x_t) E(x_t). Its rank is at most n - r_t: the columns of E(x_t) lie in
the fixed space of W_{x_t}, which has the dimension n - r_t. A conjugate of w_t fixes this space, so
    rk(1 - w_t) <= r_t <= dim ker(U(s) + t) <= m_t,
the last because a geometric multiplicity is at most the algebraic one. Now rk(1 - uv) <= rk(1 - u) + rk(1 - v), so by
Step 1 and Lemma 4.4
    n = rk(1 - c^{-1}) <= Σ_t rk(1 - w_t) <= Σ_t m_t = n.
Hence every inequality is an equality. This proves (1), and rk(1 - w_t) = m_t.

Step 4, proof of (3). Let P run through the finitely many subgroups of W with dim V^P <= n - 2. On V^P the n - 1
polynomials f_1, .., f_{n-1} depend on at most n - 2 variables, so they satisfy a nonzero polynomial relation; count
the monomials of degree at most N in n - 1 letters against the polynomials of degree at most hN in n - 2 variables. If s
has a multiple root t, then dim V^{W_{x_t}} <= n - 2 by (1), and (s_1, .., s_{n-1}) satisfies the relation for
P = W_{x_t}. A point that avoids the finitely many relations has n different roots. So the discriminant of det(U(s) + t)
in t is a nonzero polynomial. The set where it is not zero is open and dense, and connected, because a complex line that
meets it leaves it in finitely many points only. The roots of s + a e_n are the roots of s moved by -a, so this set does
not change under translation along e_n.

Step 5, the lengths. Move s along a short segment into the set U of (3). The roots are continuous with multiplicity:
they are bounded as eigenvalues of -U(s), and each limit of lists of roots is the list of roots of the limit. So each
small circle avoids the roots all the time, and in the end it encloses m_t simple roots. Cut its disc as in Step 1.
Up to conjugacy w_t is a product of m_t monodromies at simple roots; these have rk(1 - w) = 1 by Step 3, so they are
reflections. Hence ℓ(w_t) <= m_t, and ℓ(w_t) >= rk(1 - w_t) = m_t.

Step 6, proof of (4). At s = 0 the only root is 0, with the multiplicity n, and the circle of Step 1 is the small circle.
So ℓ(c^{-1}) = rk(1 - c^{-1}) = n. The inverse of a reflection is a reflection, so the same holds for c.

=== THE LEAN PROOF
Step 1 is `outer`, `global_cut` and `sharp`; Step 2 is `cut_disk` and `center`; Step 3 is `bound`, `upper`, `sharp`
and `lemma_monodromy_one_short`; Step 4 is `relation`, `generic_line` and `lemma_monodromy_three_short`; Step 5 is
`split_length` and `lemma_monodromy_two_short`; Step 6 is `lemma_monodromy_four_short`.
- The circles are lifted in families over the punctured disc, as functions of the angle. The limit of the lift at the
  centre replaces the invariant ball of Step 2; it is a point of the fibre fixed by the monodromy.
- The polynomial relation of Step 4 comes from the transcendence degree of a polynomial ring instead of the count of
  monomials.

=== FIDELITY
The printed statement:
Let $s \in \mathbb C^n$. For every root $t$ of $s$ let $x_t \in V$ be a point over $s + te_n$, let $r_t \coloneqq n - \dim V^{W_{x_t}}$, and let $w_t \in W$ be the monodromy of $\pi$ along a small positive circle around $t$ in the line $s + \mathbb C e_n$.

**(1)** $r_t = m_t$ for every root $t$.

**(2)** $w_t$ is conjugate to an element of $W_{x_t}$, and $\operatorname{rk}(1-w_t) = \ell(w_t) = m_t$.

**(3)** The set $\mathcal U$ of the points of $\mathbb C^n$ with $n$ different roots is the complement of an algebraic hypersurface or is $\mathbb C^n$. It is open, dense and connected, and $\mathcal U + \mathbb C e_n = \mathcal U$.

**(4)** $\ell(c) = \operatorname{rk}(1-c) = n$.

The Lean statements in words (these are the words of the list in `Statements.lean`, and names of lemmas in them refer to that list):
* lemma_monodromy_one_short : In the setting of the paper with a pencil M_0, M_1: let s and x be in C^n and t a complex number with pi(x) = s + t e_n. Then n - dim V^{W_x} (natural subtraction) is the multiplicity of t as a root of s, that is, as a zero of the polynomial det(U(s) + X) in X.
  It has the type of the theorem lemma_monodromy_one of the file `Statements.lean`; the last lines of this file check this.
* lemma_monodromy_two_short : In the setting of the paper with a pencil: let s and x_t be in C^n and t a complex number with pi(x_t) = s + t e_n (t need not be a root), and let r > 0 be a real number such that every root t' of s with t' not t has |t' - t| > r. Then there is a continuous map gamma from R to C^n with pi(gamma(phi)) = s + (t + r e^{i phi}) e_n for all phi. For each such gamma there is exactly one w in W with gamma(2 pi) = w gamma(0); and for this w: some g in W has (g w g^{-1}) x_t = x_t, and the rank of 1 - w and the reflection length of w are both the multiplicity of t as a root of s.
  It has the type of the theorem lemma_monodromy_two of the file `Statements.lean`; the last lines of this file check this.
* lemma_monodromy_three_short : Let (W, f, d, theta, ds, last, h) be the setting of the paper and M_0, M_1 the matrices of its pencil. Let U_reg be the set of the points s in C^n for which the polynomial det(U(s) + X) in X has no multiple root. Then there is a polynomial g, not 0, with U_reg = {s : g(s) not 0}; U_reg is open, dense and connected (in the usual topology, and not empty); and for all s in U_reg and all complex a the point s + a e_n is in U_reg.
  It has the type of the theorem lemma_monodromy_three of the file `Statements.lean`; the last lines of this file check this.
* lemma_monodromy_four_short : Let (W, f, d, theta, ds, last, h) be the setting of the paper and c in W an element with an eigenvector for the eigenvalue exp(2 pi i/h)^-1 that no reflection of W fixes. Then the reflection length of c is n and the rank of 1 - c is n.
  It has the type of the theorem lemma_monodromy_four of the file `Statements.lean`; the last lines of this file check this.

Differences between the Lean statements and the printed statement:
- One Lean theorem for each of the four parts.
- (1) For a number `t` that is not a root both sides are 0.
- (2) The circle and its lift are written as functions of the angle.
- The hypothesis on the small radius r is that all other roots have a distance larger than r from t.
No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ShortProofs.S4_8

open MvPolynomial Module Matrix Topology Filter
open scoped ComplexOrder
open ComplexParking
open Printed
open NCL NCL.CRG NCL.CRG.Rp ComplexParking.WellGen
open NCL.CRG.CDat

noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ}
variable {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ}
variable {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}

private def turn (a : ℝ) : ℂ := Complex.exp (a * Complex.I)
private theorem turn_norm (a : ℝ) : ‖turn a‖ = 1 := Complex.norm_exp_ofReal_mul_I _
private theorem turn_end : turn (2 * Real.pi) = turn 0 := by simp [turn]

section
variable [Fintype W] {D : CDat (Fin n) W}

private def Moves (D : CDat (Fin n) W) (q : ℝ → Fin n → ℂ) (w : W) :=
  ∃ g : ℝ → Fin n → ℂ, Continuous g ∧ (∀ a, D.P (g a) = q a) ∧
    g (2 * Real.pi) = D.act w (g 0)

private theorem compare_moves {q : ℝ → Fin n → ℂ} (hq : ∀ a, q a ∈ D.Q)
    {u w : W} (hu : Moves D q u) (hw : Moves D q w) :
    ∃ b : W, w = b * u * b⁻¹ := by
  obtain ⟨g, cg, pg, eg⟩ := hu
  obtain ⟨k, ck, pk, ek⟩ := hw
  obtain ⟨b, hb⟩ := D.lift_uniqueE isPreconnected_univ Set.univ_nonempty
    (q := q) (f := g) (g := k) (fun a _ => hq a)
    ⟨cg.continuousOn, fun a _ => pg a⟩ ⟨ck.continuousOn, fun a _ => pk a⟩
  refine ⟨b, reg_unique (hq 0) (pk 0) ?_⟩
  rw [← ek, hb _ trivial, eg, hb 0 trivial, act_mul, act_inv_act, act_mul]

-- Restrict a lift of the cylinder first to a vertical line and then to
-- the two horizontal sections at the endpoints of a turn.
private theorem rows {B : Set (Fin n → ℂ)}
    {Q F : (Fin n → ℂ) × ℝ → Fin n → ℂ}
    (hf : D.LiftOn (B ×ˢ Set.univ) Q F) {b : Fin n → ℂ} (hb : b ∈ B) :
    D.LiftOn Set.univ (fun a : ℝ => Q (b,a)) (fun a => F (b,a)) := by
  have hc : Continuous (fun a : ℝ => (b,a)) := continuous_const.prodMk continuous_id
  have maps : Set.MapsTo (fun a : ℝ => (b,a)) Set.univ (B ×ˢ Set.univ) :=
    fun _ _ => ⟨hb, trivial⟩
  exact ⟨hf.1.comp hc.continuousOn maps, fun a _ => hf.2 (b,a) ⟨hb, trivial⟩⟩

private theorem columns {B : Set (Fin n → ℂ)}
    {Q F : (Fin n → ℂ) × ℝ → Fin n → ℂ}
    (hf : D.LiftOn (B ×ˢ Set.univ) Q F) (a : ℝ) :
    D.LiftOn B (fun b => Q (b,a)) (fun b => F (b,a)) := by
  have hc : Continuous (fun b : Fin n → ℂ => (b,a)) := continuous_id.prodMk continuous_const
  have maps : Set.MapsTo (fun b => (b,a)) B (B ×ˢ Set.univ) :=
    fun _ hb => ⟨hb, trivial⟩
  exact ⟨hf.1.comp hc.continuousOn maps, fun b hb => hf.2 (b,a) ⟨hb, trivial⟩⟩

private theorem family_moves {B : Set (Fin n → ℂ)} (hc : Convex ℝ B) (ho : IsOpen B)
    {s : Fin n → ℂ} (hs : s ∈ B) {Q : (Fin n → ℂ) × ℝ → Fin n → ℂ}
    (cont : Continuous Q) (reg : ∀ b ∈ B, ∀ a, Q (b,a) ∈ D.Q)
    (per : ∀ b, Q (b, 2 * Real.pi) = Q (b,0))
    {w : W} (hm : Moves D (fun a => Q (s,a)) w) :
    ∀ b ∈ B, Moves D (fun a => Q (b,a)) w := by
  obtain ⟨g, cg, pg, eg⟩ := hm
  have cv : Convex ℝ (B ×ˢ (Set.univ : Set ℝ)) := hc.prod convex_univ
  have op : IsOpen (B ×ˢ (Set.univ : Set ℝ)) := ho.prod isOpen_univ
  obtain ⟨F, hF, h0⟩ := D.exists_liftE cv op cont.continuousOn
    (fun p hp => reg p.1 hp.1 p.2) (u0 := (s,0)) ⟨hs,trivial⟩ (x0 := g 0) (pg 0)
  have hg : D.LiftOn Set.univ (fun a => Q (s,a)) g :=
    ⟨cg.continuousOn, fun a _ => pg a⟩
  have hsg : F (s, 2 * Real.pi) = g (2 * Real.pi) :=
    lift_eqE (D := D) (q := fun a => Q (s,a)) isPreconnected_univ
      (fun a _ => reg s hs a) (rows hF hs) hg
      (Set.mem_univ (0 : ℝ)) h0 (2 * Real.pi) trivial
  have lastRow : D.LiftOn B (fun b => Q (b,0)) (fun b => F (b,2 * Real.pi)) :=
    ⟨(columns hF (2 * Real.pi)).1, fun b hb =>
      (hF.2 (b,2 * Real.pi) ⟨hb,trivial⟩).trans (per b)⟩
  have initial : F (s,2 * Real.pi) = D.act w (F (s,0)) := by rw [hsg, eg, h0]
  have ends := lift_eqE (D := D) (q := fun b => Q (b,0))
    hc.isPreconnected (fun b hb => reg b hb 0) lastRow
    ((columns hF 0).act w) hs initial
  intro b hb
  have h := rows hF hb
  exact ⟨fun a => F (b,a), continuousOn_univ.mp h.1, fun a => h.2 a trivial, ends b hb⟩

private theorem regular_tube {s : Fin n → ℂ} {z : ℂ} {r : ℝ}
    (hq : ∀ u : ℂ, ‖u‖ = 1 → s + (z + r * u) • en D.last ∈ D.Q) :
    ∃ δ > 0, ∀ b ∈ Metric.ball s δ, ∀ u : ℂ, ‖u‖ = 1 →
      b + (z + r * u) • en D.last ∈ D.Q := by
  let f : ℂ → ℂ := fun u => -(z + r * u)
  have cf : Continuous f := by unfold f; fun_prop
  have hK := (isCompact_sphere (0 : ℂ) 1).image cf
  have eq : ∀ (b : Fin n → ℂ) (u : ℂ), D.ql b (f u) = b + (z + r * u) • en D.last := by
    intro b u
    simp only [ql, f, neg_smul, sub_neg_eq_add, en, e]
  have reg : ∀ v ∈ f '' Metric.sphere (0 : ℂ) 1, D.ql s v ∈ D.Q := by
    rintro _ ⟨u, hu, rfl⟩
    rw [eq]
    exact hq u (by simpa [Metric.mem_sphere] using hu)
  obtain ⟨δ, hd, hδ⟩ := tube_Q (D := D) (z0 := s) hK reg
  refine ⟨δ, hd, fun b hb u hu => ?_⟩
  rw [← eq]
  exact hδ b hb (f u) ⟨u, by simpa [Metric.mem_sphere] using hu, rfl⟩

private theorem nearby {s : Fin n → ℂ} {z : ℂ} {r : ℝ} {w : W}
    (hq : ∀ u : ℂ, ‖u‖ = 1 → s + (z + r * u) • en D.last ∈ D.Q)
    (hm : Moves D (fun a => s + (z + r * turn a) • en D.last) w) :
    ∀ᶠ b in 𝓝 s, (∀ u : ℂ, ‖u‖ = 1 → b + (z + r * u) • en D.last ∈ D.Q) ∧
      Moves D (fun a => b + (z + r * turn a) • en D.last) w := by
  obtain ⟨δ, hd, ok⟩ := regular_tube (D := D) (s := s) (z := z) (r := r) hq
  let Q : (Fin n → ℂ) × ℝ → Fin n → ℂ :=
    fun p => p.1 + (z + r * turn p.2) • en D.last
  have ct : Continuous turn := by unfold turn; fun_prop
  have cq : Continuous Q := by
    have ck : Continuous (fun a : ℝ => (z + r * turn a) • en D.last) :=
      (continuous_const.add (continuous_const.mul ct)).smul continuous_const
    exact continuous_fst.add (ck.comp continuous_snd)
  have per : ∀ b, Q (b,2 * Real.pi) = Q (b,0) := by
    intro b
    simp only [Q, turn_end]
  have reg : ∀ b ∈ Metric.ball s δ, ∀ a, Q (b,a) ∈ D.Q :=
    fun b hb a => ok b hb _ (turn_norm a)
  have fam := family_moves (D := D) (convex_ball s δ) Metric.isOpen_ball
    (Metric.mem_ball_self hd) cq reg per hm
  filter_upwards [Metric.ball_mem_nhds s hd] with b hb
  exact ⟨ok b hb, fam b hb⟩

private theorem cut_disk (hR : ∀ w, D.R w = mat w)
    (Z : Finset ℂ) (q : ℂ → Fin n → ℂ) (cq : Continuous q)
    (hq : ∀ u ∉ Z, q u ∈ D.Q) (r : ℂ → ℝ)
    (hr : ∀ z ∈ Z, 0 < r z ∧ ∀ u ∈ Z, u ≠ z → r z < ‖u - z‖)
    {R : ℝ} (hpos : 0 < R) (hbig : RZ Z < R) {w : W}
    (hw : Moves D (fun a => q (R * turn a)) w) :
    ∃ m : ℂ → W, (∀ z ∈ Z, Moves D (fun a => q (z + r z * turn a)) (m z)) ∧
      (1 - mat w).rank ≤ ∑ z ∈ Z, (1 - mat (m z)).rank ∧
      ((∀ z ∈ Z, (1 - mat (m z)).rank = 1) → rlen w ≤ Z.card) := by
  classical
  obtain ⟨Y, _, p, H⟩ := ucov_exists Z
  obtain ⟨j, hj⟩ := end_exists H
  obtain ⟨δ, hδ, -⟩ := dinf_exists H hj
  let a : ℝ → ℂ := fun t => Real.log R + t * Complex.I
  have ao : ∀ t, a t ∈ Out (RZ Z) := by
    intro t
    change RZ Z < Real.exp (a t).re
    simpa [a, Real.exp_log hpos] using hbig
  have jp : ∀ t, (p (j (a t)) : ℂ) = R * turn t := by
    intro t
    rw [hj.2 _ (ao t)]
    unfold a turn
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hpos]
  let Q := fun y => q (p y)
  have cQ : Continuous Q := cq.comp (continuous_subtype_val.comp H.cov.continuous)
  have reg : ∀ y, Q y ∈ D.Q := fun y => hq _ (p y).2
  obtain ⟨g, cg, pg, eg⟩ := hw
  obtain ⟨x, ⟨x0, xp⟩, -⟩ := ylift (D := D) H cQ reg (j (a 0)) (x0 := g 0)
    ((pg 0).trans (congrArg q (jp 0).symm))
  have px : ∀ y, D.P (x y) = Q y := fun y => congrFun xp y
  have acts : ∀ b : deck p, ∃! u : W, ∀ y, x (b • y) = D.act u (x y) := by
    intro b
    refine ylift_uniq (D := D) H cQ reg x.continuous
      (x.continuous.comp (smul_cont b)) px fun y => ?_
    exact (px (b • y)).trans (congrArg (fun u : Bs Z => q (u : ℂ)) (deck.proj_smul b y))
  choose v hv uv using acts
  let ρ : deck p →* W := MonoidHom.mk' v (fun b c =>
    (uv _ _ (fun y => by rw [mul_smul, hv, hv, act_mul])).symm)
  have eqv : ∀ b y, x (b • y) = D.act (ρ b) (x y) := hv
  have agree : ∀ t, x (j (a t)) = g t := by
    intro t
    exact lift_eqE (D := D) isPreconnected_univ (f := fun t => x (j (a t))) (g := g)
      (q := fun t => Q (j (a t))) (fun t _ => reg _)
      ⟨x.continuous.comp_continuousOn (hj.1.comp (f := a) (by unfold a; fun_prop) (fun t _ => ao t)),
        fun t _ => px _⟩
      ⟨cg.continuousOn, fun t _ => (pg t).trans (congrArg q (jp t).symm)⟩
      (Set.mem_univ (0 : ℝ)) x0 t trivial
  have inf : ρ δ = w := by
    refine reg_unique (reg (j (a 0))) (px _) ?_
    rw [← eqv, hδ _ (ao 0), show a 0 + 2 * Real.pi * Complex.I = a (2 * Real.pi) by
      simp [a], agree, agree, eg]
  have localLoop : ∀ z, ∃ b : deck p, z ∈ Z →
      IsLoop p z b ∧ Moves D (fun t => q (z + r z * turn t)) (ρ b) := by
    intro z
    by_cases hz : z ∈ Z
    · obtain ⟨hp, hs⟩ := hr z hz
      have hc : Continuous fun t => z + r z * turn t := by unfold turn; fun_prop
      obtain ⟨l, hl⟩ := Lft.exists' H (convex_univ (E := ℝ)) isOpen_univ hc.continuousOn
        (fun t _ => disc_nmem hp hs (Complex.exp_ne_zero _) (turn_norm t).le) Set.univ_nonempty
      obtain ⟨b, hb⟩ := H.trans (y := l 0) (y' := l (2 * Real.pi))
        (Subtype.ext (by
          rw [hl.2 _ trivial, hl.2 _ trivial]
          exact congrArg (fun u : ℂ => z + r z * u) turn_end.symm))
      have cl := continuousOn_univ.mp hl.1
      refine ⟨b, fun _ => ⟨⟨r z, hp, hs, l, cl, fun t => hl.2 t trivial, hb.symm⟩,
        fun t => x (l t), x.continuous.comp cl, ?_, ?_⟩⟩
      · exact fun t => (px (l t)).trans (congrArg q (hl.2 t trivial))
      · exact (congrArg (fun y => x y) hb.symm).trans (eqv b (l 0))
    · exact ⟨1, fun h => (hz h).elim⟩
  choose b hb using localLoop
  obtain ⟨L, nod, mem, prod⟩ := dinf_prod H hj hδ (dz := b) (fun z hz => (hb z hz).1)
  let F := fun y : ℂ × deck p => ρ (y.2 * b y.1 * y.2⁻¹)
  have fp : (L.map F).prod = w := by rw [← inf, prod, map_list_prod, List.map_map]; rfl
  have fr : ∀ y, D.cod (F y) = (1 - mat (ρ (b y.1))).rank := by
    intro y
    simp only [F, cod_rank hR, map_mul, map_inv, rank_conj]
  refine ⟨fun z => ρ (b z), fun z hz => (hb z hz).2, ?_, fun hs => ?_⟩
  · have k := CDat.cod_list (D := D) (L.map F)
    rw [fp, cod_rank hR, List.map_map] at k
    rw [← list_sum nod mem (fun z => (1 - mat (ρ (b z))).rank)]
    refine k.trans_eq ?_
    congr 1
    exact List.map_congr_left fun y _ => fr y
  · have len : (L.map F).length = Z.card := by
      have e : Z = (L.map Prod.fst).toFinset := by ext z; rw [List.mem_toFinset, mem]
      have card := congrArg Finset.card e
      rw [List.toFinset_card_of_nodup nod, List.length_map] at card
      rw [List.length_map]
      exact card.symm
    rw [← len]
    refine rlen_le (fun u hu => ?_) fp
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hu
    rw [IsRefl, ← cod_rank hR, fr]
    exact hs y.1 ((mem y.1).mp (List.mem_map_of_mem (f := Prod.fst) hy))

private theorem small_regular (hR : ∀ w, D.R w = mat w) {s : Fin n → ℂ}
    {z : ℂ} {r : ℝ} (hr : SmallR W D.p D.last s z r)
    {u : ℂ} (hu : u ≠ 0) (hle : ‖u‖ ≤ 1) :
    s + (z + r * u) • en D.last ∈ D.Q := by
  apply (nrt_Q hR).mp
  intro hh
  have kn := hr.2 _ hh (by simpa using ⟨hr.1.ne', hu⟩)
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le] at kn
  nlinarith [hr.1]

private theorem center (hR : ∀ w, D.R w = mat w) {s : Fin n → ℂ}
    {z : ℂ} {r : ℝ} (hr : SmallR W D.p D.last s z r)
    {w : W} (hm : Moves D (fun t => s + (z + r * turn t) • en D.last) w) :
    ∃ y, D.P y = s + z • en D.last ∧ D.act w y = y := by
  let q := fun u : ℂ => s + (z + r * Complex.exp (lam u)) • en D.last
  have cq : Continuous q := by have := lam_cont; unfold q; fun_prop
  have reg : ∀ u : ℂ, q u ∈ D.Q := fun u =>
    small_regular hR hr (Complex.exp_ne_zero (lam u)) (by rw [Complex.norm_exp]; simp [lam])
  obtain ⟨x0, hx0⟩ := D.P_surj (q 0)
  obtain ⟨F, hF, -⟩ := D.exists_lift convex_univ isOpen_univ cq.continuousOn
    (fun u _ => reg u) (Set.mem_univ 0) hx0
  have cF := continuousOn_univ.mp hF.1
  let T := fun u : ℂ => u + 2 * Real.pi * Complex.I
  obtain ⟨b, hb⟩ := D.lift_unique isPreconnected_univ Set.univ_nonempty
    (q := q) (g := fun u => F (T u)) (fun u _ => reg u) hF
    ⟨(cF.comp (by unfold T; fun_prop : Continuous T)).continuousOn, by
      intro u _
      change D.P (F (T u)) = q u
      rw [hF.2 (T u) trivial]
      simp only [q, T, lam_shift, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]⟩
  have per : ∀ u, F (T u) = D.act b (F u) := fun u => hb u trivial
  have eq : ∀ t : ℝ, q (t * Complex.I) = s + (z + r * turn t) • en D.last := by
    intro t; unfold q turn; rw [lam_eq (by simp)]
  have mb : Moves D (fun t => s + (z + r * turn t) • en D.last) b := by
    have cc : Continuous fun t : ℝ => (t : ℂ) * Complex.I := by fun_prop
    refine ⟨fun t => F (t * Complex.I), cF.comp cc, fun t =>
      (hF.2 (t * Complex.I) trivial).trans (eq t), ?_⟩
    simpa [T] using per 0
  have boundary : ∀ t : ℝ, s + (z + r * turn t) • en D.last ∈ D.Q := by
    intro t
    rw [← eq t]
    exact reg _
  obtain ⟨a, ha⟩ := compare_moves (D := D) boundary mb hm
  let l := comap Complex.re atBot
  have basis : l.HasBasis (fun r : ℝ => r < 0) (fun r => {u : ℂ | u.re < r}) := by
    have e : (atBot : Filter ℝ).HasBasis (fun r => r < 0) Set.Iio := by
      refine atBot_basis_Iio.to_hasBasis (fun r _ =>
        ⟨min r (-1), (min_le_right _ _).trans_lt (by norm_num), Set.Iio_subset_Iio (min_le_left _ _)⟩)
        (fun r _ => ⟨r, trivial, subset_rfl⟩)
    exact e.comap Complex.re
  have ne : ∀ r : ℝ, {u : ℂ | u.re < r}.Nonempty :=
    fun r => ⟨((r - 1 : ℝ) : ℂ), by simp⟩
  haveI : l.NeBot := by
    unfold l
    refine Filter.comap_neBot fun t ht => ?_
    obtain ⟨a, ha⟩ := (atBot_neBot : (atBot : Filter ℝ).NeBot).nonempty_of_mem ht
    exact ⟨(a : ℂ), by simpa using ha⟩
  have lim : Tendsto (fun u => Complex.exp (lam u)) l (𝓝 0) := by
    refine Complex.tendsto_exp_comap_re_atBot.congr' ?_
    filter_upwards [(tendsto_comap (f := Complex.re) (x := atBot)).eventually_le_atBot 0]
      with u hu
    rw [lam_eq hu]
  have limq : Tendsto q l (𝓝 (s + z • en D.last)) := by
    have k := ((lim.const_mul (r : ℂ)).const_add z).smul_const (en D.last) |>.const_add s
    rwa [mul_zero, add_zero] at k
  obtain ⟨y, py, ly⟩ := lift_limit' (D := D) (f := F) basis
    (fun r => (convex_halfSpace_re_lt r).isPreconnected) ne limq
    (fun r _ => ⟨cF.continuousOn, fun u _ => hF.2 u trivial⟩)
  have ts : Tendsto T l l := by
    unfold l
    rw [tendsto_comap_iff]
    refine tendsto_comap.congr fun u => ?_
    simp [T]
  have actLim := ((D.act b).continuous_of_finiteDimensional.tendsto y).comp ly
  have fix : D.act b y = y :=
    tendsto_nhds_unique (actLim.congr (fun u => (per u).symm)) (ly.comp ts)
  exact ⟨D.act a y, (D.P_act a y).trans py, by rw [ha, act_mul, act_inv_act, act_mul, fix]⟩

private theorem outer (hR : ∀ w, D.R w = mat w)
    (S : Setting W D.p D.d θ ds D.last D.h) {c : W}
    (hc : HasReg W (Complex.exp (2 * Real.pi * Complex.I / D.h))⁻¹ c)
    (s : Fin n → ℂ) (B : ℝ) :
    ∃ R : ℝ, 0 < R ∧ B < R ∧ Moves D (fun t => s + (R * turn t) • en D.last) c⁻¹ := by
  obtain ⟨v0, hv0, cv0⟩ := hc
  have hz := (Complex.isPrimitiveRoot_exp D.h S.h_pos.ne').inv
  obtain ⟨zero, nz, -, -⟩ := (lemma_springer S hz).2 c v0 hv0 cv0
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (eval v0 (D.p D.last))⁻¹ S.h_pos
  let v := a • v0
  have pv : D.P v = D.e := by
    funext i
    change eval (a • v0) (D.p i) = D.e i
    rw [NCL.Dat.hom_eval (S.inv.hom i)]
    by_cases hi : i = D.last
    · subst i; rw [D.d_last, ha, inv_mul_cancel₀ nz]; simp [e]
    · rw [zero i (lt_of_le_of_ne (S.le_last i) hi), mul_zero, e, Pi.single_eq_of_ne hi]
  have reg : D.P v ∈ D.Q := by
    refine (D.mem_Q _).mpr fun w hw => (free_iff S v).mpr (lemma_regular S v pv) w ?_
    rwa [act_apply, hR] at hw
  have cv : D.act c⁻¹ v = Complex.exp (2 * Real.pi * Complex.I / D.h) • v := by
    apply D.act_injective c
    rw [act_act_inv, map_smul, act_apply, hR]
    unfold v
    rw [mulVec_smul, cv0, smul_comm a, smul_smul, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_smul]
  have pp : ∀ b : ℂ, D.P (b • v) = b ^ D.h • en D.last := by
    intro b
    rw [D.P_smul, pv]
    funext i
    by_cases hi : i = D.last
    · subst i; simp [sc, en, e, D.d_last]
    · simp [sc, en, e, hi]
  have ok : ∀ u : ℂ, ‖u‖ = 1 →
      (0 : Fin n → ℂ) + ((0 : ℂ) + (↑(1 : ℝ) : ℂ) * u) • en D.last ∈ D.Q := by
    intro u hu
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq u S.h_pos
    have bn : b ≠ 0 := by
      intro h0; rw [h0, zero_pow S.h_pos.ne'] at hb
      rw [← hb, norm_zero] at hu; exact zero_ne_one hu
    simpa [pp, hb] using D.smul_Q bn reg
  have m : Moves D (fun t => (0 : Fin n → ℂ) +
      ((0 : ℂ) + (↑(1 : ℝ) : ℂ) * turn t) • en D.last) c⁻¹ := by
    refine ⟨fun t => Complex.exp (t * Complex.I / D.h) • v, by fun_prop, ?_, ?_⟩
    · intro t
      have hh : (D.h : ℂ) ≠ 0 := by exact_mod_cast D.h_pos.ne'
      beta_reduce
      rw [pp, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hh]
      simp [turn]
    · simpa using cv.symm
  have lim : Tendsto (fun b : ℝ => D.sc (↑(b⁻¹) : ℂ) s) atTop (𝓝 0) := by
    have lim0 : Tendsto (fun b : ℝ => (↑(b⁻¹) : ℂ)) atTop (𝓝 0) := by
      have hlim : Tendsto (fun b : ℝ => b⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      have hc := (Complex.continuous_ofReal.tendsto 0).comp hlim
      rw [Complex.ofReal_zero] at hc
      exact hc
    rw [tendsto_pi_nhds]
    intro i
    have hi : D.d i ≠ 0 := by have := D.d_ge i; omega
    simpa [sc, zero_pow hi] using (lim0.pow (D.d i)).mul_const (s i)
  obtain ⟨b, ⟨-, g, cg, pg, eg⟩, hb, hb'⟩ :=
    ((lim.eventually (nearby ok m)).and ((eventually_gt_atTop (1 : ℝ)).and
      (eventually_gt_atTop B))).exists
  have bp : 0 < b := by linarith
  have endpoint : (b : ℂ) • g (2 * Real.pi) = D.act c⁻¹ ((b : ℂ) • g 0) := by
    rw [eg, map_smul]
  refine ⟨b ^ D.h, pow_pos bp _, hb'.trans_le (le_self_pow₀ hb.le D.h_pos.ne'),
    fun t => (b : ℂ) • g t, by fun_prop, ?_, endpoint⟩
  intro t
  have e1 : D.sc (b : ℂ) (D.sc (↑(b⁻¹) : ℂ) s) = s := by
    rw [← D.sc_mul, Complex.ofReal_inv, mul_inv_cancel₀ (by exact_mod_cast bp.ne')]
    funext i; simp [sc]
  have pgt : D.P (g t) = D.sc (↑(b⁻¹) : ℂ) s + turn t • D.e := by
    simpa only [Complex.ofReal_one, one_mul, zero_add, en, e] using pg t
  change D.P ((b : ℂ) • g t) = s + ((↑(b ^ D.h) : ℂ) * turn t) • D.e
  rw [D.P_smul, pgt, D.sc_line, e1, Complex.ofReal_pow]

end

private theorem degree (last : Fin n)
    (M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) (s : Fin n → ℂ) :
    (Rm last M0 M1 s).card = n := by
  rw [Rm, rm_char, IsAlgClosed.card_roots_eq_natDegree,
    Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

private theorem upper (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1)
    (s : Fin n → ℂ) (z : ℂ) (x : Fin n → ℂ) (hx : Pm f x = s + z • en last) :
    n - finrank ℂ (VW W x) ≤ (Rm last M0 M1 s).count z := by
  have L := lemma_linear S hM
  let A := Um last M0 M1 s
  let E := (Em f θ M1 x).mulVecLin
  have dim : finrank ℂ (LinearMap.range E) = finrank ℂ (VW W x) := by
    have he : LinearMap.range E = Submodule.span ℂ (Set.range (Em f θ M1 x)ᵀ) :=
      Matrix.range_mulVecLin (Em f θ M1 x)
    rw [he, L.2.2.2.2.2.2.2.2.2.1 x]
  have sub : LinearMap.ker E ≤ Module.End.eigenspace (Matrix.toLin' (-A)) z := by
    intro u hu
    have hu' : Em f θ M1 x *ᵥ u = 0 := hu
    have hz := congrArg (fun B : Matrix (Fin n) (Fin n) ℂ => B *ᵥ u) (L.2.2.2.1 x)
    simp only [hx, L.2.2.2.2.1, ← mulVec_mulVec, hu', mulVec_zero,
      add_mulVec, smul_mulVec, one_mulVec] at hz
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, neg_mulVec]
    rw [neg_eq_iff_add_eq_zero]
    simpa only [A, add_comm] using hz.symm
  have le := (Submodule.finrank_mono sub).trans (LinearMap.finrank_eigenspace_le _ _)
  rw [Matrix.charpoly_toLin', ← Polynomial.count_roots] at le
  have eq := LinearMap.finrank_range_add_finrank_ker E
  rw [dim, Module.finrank_pi, Fintype.card_fin] at eq
  rw [Rm, rm_char]
  exact le_trans (by omega : n - finrank ℂ (VW W x) ≤ finrank ℂ (LinearMap.ker E)) le

section
variable [Fintype W] {D : CDat (Fin n) W}

private theorem bound (hR : ∀ w, D.R w = mat w)
    {s x : Fin n → ℂ} {z : ℂ} {r : ℝ} (hr : SmallR W D.p D.last s z r)
    {w : W} (hm : Moves D (fun t => s + (z + r * turn t) • en D.last) w)
    (hx : D.P x = s + z • en D.last) :
    (∃ g : W, mat (g * w * g⁻¹) *ᵥ x = x) ∧ (1 - mat w).rank ≤ n - finrank ℂ (VW W x) := by
  obtain ⟨y, py, fy⟩ := center hR hr hm
  obtain ⟨g, hg⟩ := D.orbit (py.trans hx.symm)
  have fix : D.act (g * w * g⁻¹) x = x := by
    rw [← hg, act_mul, act_inv_act, act_mul, fy]
  rw [act_apply, hR] at fix
  refine ⟨⟨g, fix⟩, ?_⟩
  have inc : VW W x ≤ D.fixS (g * w * g⁻¹) := fun u hu =>
    D.mem_fixS.mpr (by rw [act_apply, hR]; exact hu _ fix)
  rw [← rank_conj g w, ← cod_rank hR, Rp.cod, Fintype.card_fin]
  exact Nat.sub_le_sub_left (Submodule.finrank_mono inc) _

private theorem global_cut (hR : ∀ w, D.R w = mat w)
    (S : Setting W D.p D.d θ ds D.last D.h)
    {c : W} (hc : HasReg W (Complex.exp (2 * Real.pi * Complex.I / D.h))⁻¹ c)
    (Z : Finset ℂ) {s : Fin n → ℂ} (hs : RtsIn W D.p D.last Z s)
    (r : ℂ → ℝ) (hr : ∀ z ∈ Z, 0 < r z ∧ ∀ u ∈ Z, u ≠ z → r z < ‖u - z‖) :
    ∃ m : ℂ → W, (∀ z ∈ Z, Moves D (fun t => s + (z + r z * turn t) • en D.last) (m z)) ∧
      n ≤ ∑ z ∈ Z, (1 - mat (m z)).rank ∧
      ((∀ z ∈ Z, (1 - mat (m z)).rank = 1) → rlen c ≤ Z.card) := by
  obtain ⟨R, hp, hb, hw⟩ := outer hR S hc s (RZ Z)
  obtain ⟨m, hm, lo, hi⟩ := cut_disk hR Z (fun u => s + u • en D.last) (by fun_prop)
    (fun u hu => (nrt_Q hR).mp (fun h => hu (hs u h))) r hr hp hb hw
  obtain ⟨v, hv, cv⟩ := hc
  have hz := (Complex.isPrimitiveRoot_exp D.h S.h_pos.ne').inv
  rw [rank_inv, ((lemma_springer S hz).2 c v hv cv).2.2.2] at lo
  rw [rlen_inv] at hi
  exact ⟨m, hm, lo, hi⟩

private theorem sharp (hR : ∀ w, D.R w = mat w)
    (S : Setting W D.p D.d θ ds D.last D.h) (hM : IsPencil D.p θ D.last M0 M1)
    {s : Fin n → ℂ} {z : ℂ} {r : ℝ} (hr : SmallR W D.p D.last s z r) :
    (∃ w, Moves D (fun t => s + (z + r * turn t) • en D.last) w) ∧
    ∀ w, Moves D (fun t => s + (z + r * turn t) • en D.last) w →
      (1 - mat w).rank = (Rm D.last M0 M1 s).count z := by
  classical
  let A := Rm D.last M0 M1 s
  let Z := insert z A.toFinset
  have sub : RtsIn W D.p D.last Z s := fun u hu =>
    Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr ((isRt_iff_mem S hM s u).mp hu))
  choose b hb hb' using loop_rad Z
  let d := Function.update b z r
  have dz : d z = r := by simp [d]
  have hd : ∀ u ∈ Z, 0 < d u ∧ ∀ v ∈ Z, v ≠ u → d u < ‖v - u‖ := by
    intro u _
    by_cases hu : u = z
    · subst u; rw [dz]
      refine ⟨hr.1, fun v hv hn => hr.2 _ ((isRt_iff_mem S hM s v).mpr ?_) hn⟩
      exact Multiset.mem_toFinset.mp ((Finset.mem_insert.mp hv).resolve_left hn)
    · simp only [d, Function.update_of_ne hu]; exact ⟨hb u, hb' u⟩
  obtain ⟨c, hc, -⟩ := (lemma_springer S (Complex.isPrimitiveRoot_exp D.h S.h_pos.ne').inv).1
  obtain ⟨m, hm, lo, -⟩ := global_cut hR S hc Z sub d hd
  have key : ∀ u ∈ Z, (1 - mat (m u)).rank ≤ A.count u := by
    intro u hu
    obtain ⟨x, hx⟩ := D.P_surj (s + u • en D.last)
    have small : SmallR W D.p D.last s u (d u) :=
      ⟨(hd u hu).1, fun v hv => (hd u hu).2 v (sub v hv)⟩
    exact (bound hR small (hm u hu) hx).2.trans (upper S hM s u x hx)
  have tot : ∑ u ∈ Z, A.count u ≤ n := by
    refine (Finset.sum_le_sum_of_ne_zero fun u _ hu => ?_).trans
      ((Multiset.toFinset_sum_count_eq A).trans (degree D.last M0 M1 s)).le
    exact Multiset.mem_toFinset.mpr (Multiset.count_ne_zero.mp hu)
  have eq := (Finset.sum_eq_sum_iff_of_le key).mp (le_antisymm (Finset.sum_le_sum key) (tot.trans lo))
  have hz : z ∈ Z := Finset.mem_insert_self _ _
  have mov := hm z hz
  rw [dz] at mov
  refine ⟨⟨_, mov⟩, fun w hw => ?_⟩
  obtain ⟨g, hg⟩ := compare_moves (D := D) (q := fun a => s + (z + r * turn a) • en D.last)
    (fun a => small_regular hR hr (u := turn a) (Complex.exp_ne_zero _) (turn_norm a).le) mov hw
  rw [hg, rank_conj]; exact eq z hz

end

theorem lemma_monodromy_one_short (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) (s : Fin n → ℂ) (t : ℂ) (x : Fin n → ℂ) (hx : Pm f x = s + t • en last) :
    n - finrank ℂ (VW W x) = (Rm last M0 M1 s).count t := by
  classical
  haveI := S.fin.finite
  haveI := Fintype.ofFinite W
  refine le_antisymm (upper S hM s t x hx) ?_
  obtain ⟨D, μ, -, rfl, rfl, rfl, rfl, hR, -⟩ := S.dat
  obtain ⟨r, hp, hs⟩ := loop_rad (Rm D.last M0 M1 s).toFinset t
  have hr : SmallR W D.p D.last s t r := ⟨hp, fun u hu =>
    hs _ (Multiset.mem_toFinset.mpr ((isRt_iff_mem S hM s u).mp hu))⟩
  obtain ⟨⟨w, hw⟩, eq⟩ := sharp hR S hM hr
  rw [← eq w hw]
  exact (bound hR hr hw hx).2

-- The extra variable records translation along the last coordinate.
private theorem relation (V : Submodule ℂ (Fin n → ℂ)) (small : finrank ℂ V + 1 < n)
    (f : Fin n → MvPolynomial (Fin n) ℂ) (last : Fin n) :
    ∃ g : MvPolynomial (Fin n) ℂ, g ≠ 0 ∧
      ∀ x ∈ V, ∀ t : ℂ, eval (Pm f x - t • en last) g = 0 := by
  classical
  let m := finrank ℂ V
  let B := Module.finBasis ℂ V
  let Y : Fin n → MvPolynomial (Option (Fin m)) ℂ :=
    fun j => ∑ i : Fin m, X (some i) * C ((B i).val j)
  let F : Fin n → MvPolynomial (Option (Fin m)) ℂ :=
    fun j => aeval Y (f j) - X none * C (en last j)
  have dep : ¬ AlgebraicIndependent ℂ F := by
    intro h
    have k := h.cardinalMk_le_trdeg
    rw [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fintype,
      Cardinal.mk_fintype, Fintype.card_option, Fintype.card_fin, Fintype.card_fin] at k
    have bad : n ≤ m + 1 := by exact_mod_cast k
    exact (not_le.mpr small) bad
  have ker : ∃ p : MvPolynomial (Fin n) ℂ, p ≠ 0 ∧ aeval F p = 0 := by
    by_contra! h
    apply dep
    intro p q eq
    by_contra hn
    exact h (p - q) (sub_ne_zero.mpr hn) (by rw [map_sub, eq, sub_self])
  obtain ⟨p, hp, he⟩ := ker
  refine ⟨p, hp, ?_⟩
  intro x hx t
  let v : V := ⟨x, hx⟩
  let y : Option (Fin m) → ℂ := fun i => Option.elim i t (fun k => B.repr v k)
  have ey : (fun j => eval y (Y j)) = x := by
    funext j
    have k := congrArg (fun u : V => u.val j) (B.sum_repr v)
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul,
      Pi.smul_apply, smul_eq_mul] at k
    simp only [Y, map_sum, map_mul, eval_X, eval_C]
    exact k
  have ef : (fun j => eval y (F j)) = Pm f x - t • en last := by
    funext j
    simp only [F, map_sub, NCL.eval_aeval, ey, map_mul, eval_X, eval_C]
    rfl
  have k := congrArg (eval y) he
  rwa [NCL.eval_aeval, ef, map_zero] at k

private theorem generic_line (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) :
    ∃ s, s ∈ Ug last M0 M1 := by
  classical
  haveI := S.fin.finite
  let fixed := fun A : Set W => (⨅ w : A, LinearMap.ker
    ((mat w.val).mulVecLin - LinearMap.id) : Submodule ℂ (Fin n → ℂ))
  have van : ∀ A : Set W, ∃ g : MvPolynomial (Fin n) ℂ, g ≠ 0 ∧
      (finrank ℂ (fixed A) + 1 < n → ∀ x ∈ fixed A, ∀ t : ℂ,
        eval (Pm f x - t • en last) g = 0) := by
    intro A
    by_cases k : finrank ℂ (fixed A) + 1 < n
    · obtain ⟨g, hg, eg⟩ := relation (fixed A) k f last
      exact ⟨g, hg, fun _ => eg⟩
    · exact ⟨1, one_ne_zero, fun h => (k h).elim⟩
  choose g hg eg using van
  haveI := Fintype.ofFinite (Set W)
  have nz : (∏ A, g A) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun A _ => hg A)
  obtain ⟨s, hs⟩ := (compl_hyp nz).2.2.nonempty
  change eval s (∏ A, g A) ≠ 0 at hs
  rw [map_prod, Finset.prod_ne_zero_iff] at hs
  refine ⟨s, ?_⟩
  change (Rm last M0 M1 s).Nodup
  apply Multiset.nodup_iff_count_le_one.mpr
  intro t
  obtain ⟨x, hx⟩ := (inv_facts S).2.1 (s + t • en last)
  rw [← lemma_monodromy_one_short S hM s t x hx]
  let A := {w : W | mat w *ᵥ x = x}
  have eq : fixed A = VW W x := by
    ext u
    simp only [fixed, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
      mulVecLin_apply, LinearMap.id_apply, sub_eq_zero]
    exact ⟨fun h w hw => h ⟨w,hw⟩, fun h w => h _ w.property⟩
  by_contra! bad
  have k : finrank ℂ (fixed A) + 1 < n := by rw [eq]; omega
  have ex := eg A k x (by rw [eq]; exact fun _ h => h) t
  rw [hx, add_sub_cancel_right] at ex
  exact hs A (Finset.mem_univ _) ex

private theorem enumerate_roots (A : Multiset ℂ) (hA : A.card = n) :
    ∃ u : Fin n → ℂ, Finset.univ.val.map u = A := by
  obtain ⟨l, hl⟩ := Quot.exists_rep A
  have e : (l : Multiset ℂ) = A := hl
  have k : l.length = n := by rw [← hA, ← e]; rfl
  subst k
  exact ⟨l.get, by rw [← e, ← List.ofFn_get l]; simp⟩

private theorem differences (n : ℕ) :
    ∃ q : MvPolynomial (Fin n) ℂ, ∀ u : Fin n → ℂ,
      eval (esv u) q ≠ 0 ↔ (Finset.univ.val.map u).Nodup := by
  classical
  let p : MvPolynomial (Fin n) ℂ := ∏ i, ∏ j ∈ Finset.univ.erase i, (X i - X j)
  have sym : p.IsSymmetric := by
    intro e
    unfold p
    rw [map_prod]
    refine Fintype.prod_equiv e _ _ fun i => ?_
    rw [map_prod]
    refine Finset.prod_bij (fun j _ => e j) ?_ (fun _ _ _ _ h => e.injective h)
      (fun b hb => ⟨e.symm b, ?_, by simp⟩) (fun j _ => by simp)
    · intro j hj
      exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hj).1 (e.injective h), Finset.mem_univ _⟩
    · exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hb).1 (by rw [← h]; simp), Finset.mem_univ _⟩
  obtain ⟨q, hq⟩ := sym_ex sym
  refine ⟨q, fun u => ?_⟩
  have val : eval (esv u) q = ∏ i, ∏ j ∈ Finset.univ.erase i, (u i - u j) := by
    rw [← eval_sym, hq]; simp [p]
  rw [val, Finset.prod_ne_zero_iff]
  constructor
  · intro hn
    apply Finset.univ.nodup.map
    intro i j eq
    by_contra ne
    exact Finset.prod_ne_zero_iff.mp (hn i (Finset.mem_univ _)) j
      (Finset.mem_erase.mpr ⟨Ne.symm ne, Finset.mem_univ _⟩) (sub_eq_zero.mpr eq)
  · intro hu i _
    refine Finset.prod_ne_zero_iff.mpr fun j hj h => (Finset.mem_erase.mp hj).1 ?_
    exact Multiset.inj_on_of_nodup_map hu j (Finset.mem_univ_val _) i
      (Finset.mem_univ_val _) (sub_eq_zero.mp h).symm

-- Vieta's formula for the pencil only requires splitting over ℂ.
private theorem coefficients (S : Setting W f d θ ds last h)
    (hM : IsPencil f θ last M0 M1) : ∃ Λ, IsLL last M0 M1 Λ := by
  obtain ⟨U, eU⟩ := (lemma_linear S hM).2.2.1
  refine ⟨fun i => C ((-1) ^ ((i : ℕ) + 1)) * (-U).charpoly.coeff (n - (i + 1)), ?_⟩
  intro s i
  change eval s (C ((-1) ^ ((i : ℕ) + 1)) * (-U).charpoly.coeff (n - (i + 1))) =
    (Rm last M0 M1 s).esymm (i + 1)
  let p := (-(Um last M0 M1 s)).charpoly
  have fac : (p.roots.map fun a => Polynomial.X - Polynomial.C a).prod = p := by
    have hp : p.Monic := Matrix.charpoly_monic _
    have split := (IsAlgClosed.splits p).eq_prod_roots
    rw [hp.leadingCoeff, Polynomial.C_1, one_mul] at split
    exact split.symm
  have card : p.roots.card = n := by
    unfold p
    rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hi := i.isLt
  have vieta := Multiset.prod_X_sub_C_coeff p.roots (k := n - (i + 1)) (by rw [card]; omega)
  rw [fac, card, show n - (n - ((i : ℕ) + 1)) = i + 1 by omega] at vieta
  have ev : p.coeff (n - (i + 1)) = eval s ((-U).charpoly.coeff (n - (i + 1))) := by
    have a : -(Um last M0 M1 s) = (eval s).mapMatrix (-U) := by rw [map_neg, eU]; rfl
    unfold p
    rw [a, RingHom.mapMatrix_apply, Matrix.charpoly_map, Polynomial.coeff_map]
  rw [map_mul, eval_C, ← ev, vieta, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg,
    one_pow, one_mul, Rm, rm_char]

theorem lemma_monodromy_three_short (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) :
    (∃ g : MvPolynomial (Fin n) ℂ, g ≠ 0 ∧ Ug last M0 M1 = {s | eval s g ≠ 0}) ∧ IsOpen (Ug last M0 M1) ∧ Dense (Ug last M0 M1) ∧ IsConnected (Ug last M0 M1) ∧
    ∀ (s : Fin n → ℂ) (a : ℂ), s ∈ Ug last M0 M1 → s + a • en last ∈ Ug last M0 M1 := by
  classical
  obtain ⟨Λ, hΛ⟩ := coefficients S hM
  obtain ⟨q, hq⟩ := differences n
  let g := aeval Λ q
  have test : Ug last M0 M1 = {s | eval s g ≠ 0} := by
    ext s
    obtain ⟨u, hu⟩ := enumerate_roots _ (degree last M0 M1 s)
    have e : esv u = Pm Λ s := HasT.esv_eq hΛ (s := s) (t := u) hu
    change (Rm last M0 M1 s).Nodup ↔ eval s (aeval Λ q) ≠ 0
    rw [NCL.eval_aeval]
    change _ ↔ eval (Pm Λ s) q ≠ 0
    rw [← e, hq, hu]
  have ng : g ≠ 0 := by
    obtain ⟨s, hs⟩ := generic_line S hM
    intro hg
    rw [test, Set.mem_ofPred_eq, hg, map_zero] at hs
    exact hs rfl
  have top := compl_hyp ng
  rw [← test] at top
  refine ⟨⟨g, ng, test⟩, top.1, top.2.1, top.2.2, fun s a hs => ?_⟩
  change (Rm last M0 M1 s).Nodup at hs
  change (Rm last M0 M1 (s + a • en last)).Nodup
  refine Multiset.nodup_iff_count_le_one.mpr fun t => ?_
  obtain ⟨x, hx⟩ := (inv_facts S).2.1 (s + (a + t) • en last)
  have ht : Pm f x = s + a • en last + t • en last := by rw [hx, add_smul, add_assoc]
  rw [← lemma_monodromy_one_short S hM (s + a • en last) t x ht,
    lemma_monodromy_one_short S hM s (a + t) x hx]
  exact Multiset.nodup_iff_count_le_one.mp hs (a + t)

section
variable [Fintype W] {D : CDat (Fin n) W}

private theorem simple_rank (hR : ∀ w, D.R w = mat w)
    (S : Setting W D.p D.d θ ds D.last D.h) (hM : IsPencil D.p θ D.last M0 M1)
    {s : Fin n → ℂ} (hs : s ∈ Ug D.last M0 M1)
    {z : ℂ} (hz : z ∈ Rm D.last M0 M1 s) {r : ℝ}
    (hr : SmallR W D.p D.last s z r) {w : W}
    (hw : Moves D (fun t => s + (z + r * turn t) • en D.last) w) :
    (1 - mat w).rank = 1 := by
  rw [(sharp hR S hM hr).2 w hw]
  change (Rm D.last M0 M1 s).Nodup at hs
  exact le_antisymm (Multiset.nodup_iff_count_le_one.mp hs z)
    (Nat.one_le_iff_ne_zero.mpr (Multiset.count_ne_zero.mpr hz))

-- Collapse the exterior of a disk radially to its boundary. Cutting in the
-- resulting plane only involves punctures in the original open disk.
private def clip (r : ℝ) (u : ℂ) : ℂ := (↑(r / max r ‖u‖) : ℂ) * u

private theorem clip_eq {r : ℝ} (hr : 0 < r) {u : ℂ} (hu : ‖u‖ ≤ r) :
    clip r u = u := by simp [clip, max_eq_left hu, hr.ne']

private theorem clip_norm {r : ℝ} (hr : 0 < r) {u : ℂ} (hu : r ≤ ‖u‖) :
    ‖clip r u‖ = r := by
  have h := hr.trans_le hu
  rw [clip, max_eq_right hu, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (div_nonneg hr.le h.le), div_mul_cancel₀ _ h.ne']

private theorem local_cut (hR : ∀ w, D.R w = mat w)
    (S : Setting W D.p D.d θ ds D.last D.h) (hM : IsPencil D.p θ D.last M0 M1)
    {s : Fin n → ℂ} (hs : s ∈ Ug D.last M0 M1)
    {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hq : ∀ u : ℂ, ‖u‖ = 1 → s + (z + r * u) • en D.last ∈ D.Q)
    {w : W} (hw : Moves D (fun t => s + (z + r * turn t) • en D.last) w) :
    rlen w ≤ ((Rm D.last M0 M1 s).toFinset.filter (fun u => ‖u - z‖ < r)).card := by
  classical
  let A := (Rm D.last M0 M1 s).toFinset
  let B := A.filter (fun u => ‖u - z‖ < r)
  let Z := B.image (fun u => u - z)
  let q := fun u => s + (z + clip r u) • en D.last
  have cclip : Continuous (clip r) := by
    have hc : Continuous fun u : ℂ => r / max r ‖u‖ :=
      continuous_const.div (continuous_const.max continuous_norm)
        (fun u => (hr.trans_le (le_max_left _ _)).ne')
    exact (Complex.continuous_ofReal.comp hc).mul continuous_id
  have cq : Continuous q := by unfold q; fun_prop
  have reg : ∀ u ∉ Z, q u ∈ D.Q := by
    intro u hu
    rcases lt_or_ge ‖u‖ r with h | h
    · unfold q
      rw [clip_eq hr h.le]
      apply (nrt_Q hR).mp
      intro h0
      exact hu (Finset.mem_image.mpr ⟨z + u, Finset.mem_filter.mpr
        ⟨Multiset.mem_toFinset.mpr ((isRt_iff_mem S hM _ _).mp h0),
          by simpa using h⟩, by abel⟩)
    · have nz : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      have k := hq (clip r u / r) (by
        rw [norm_div, clip_norm hr h, Complex.norm_real, Real.norm_of_nonneg hr.le, div_self hr.ne'])
      rw [mul_div_cancel₀ _ nz] at k
      exact k
  choose b bp bs using loop_rad A
  choose d dp ds' using loop_rad Z
  let rad := fun u => min (d u) (min (b (z + u)) (r - ‖u‖))
  have inside : ∀ u ∈ Z, z + u ∈ A ∧ ‖u‖ < r := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    rw [show z + (v - z) = v by abel]
    exact Finset.mem_filter.mp hv
  have radii : ∀ u ∈ Z, 0 < rad u ∧ ∀ v ∈ Z, v ≠ u → rad u < ‖v - u‖ := by
    intro u hu
    exact ⟨lt_min (dp u) (lt_min (bp _) (sub_pos.mpr (inside u hu).2)),
      fun v hv hn => lt_of_le_of_lt (min_le_left _ _) (ds' u v hv hn)⟩
  obtain ⟨R, hb⟩ := exists_gt (max (RZ Z) r)
  have big := (le_max_left _ _).trans_lt hb
  have large := (le_max_right _ _).trans_lt hb
  have pos := hr.trans large
  have loop : Moves D (fun t => q (R * turn t)) w := by
    have e : ∀ t, clip r (R * turn t) = r * turn t := by
      intro t
      have norm : ‖(R : ℂ) * turn t‖ = R := by
        rw [norm_mul, turn_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg pos.le]
      rw [clip, norm, max_eq_right large.le, Complex.ofReal_div, ← mul_assoc,
        div_mul_cancel₀ _ (by exact_mod_cast pos.ne')]
    simpa only [q, e] using hw
  obtain ⟨m, hm, -, hi⟩ := cut_disk hR Z q cq reg rad radii pos big loop
  have card : Z.card = B.card := Finset.card_image_of_injective _ (fun _ _ e => sub_left_inj.mp e)
  change rlen w ≤ (B.card : ℕ∞)
  rw [← card]
  apply hi
  intro u hu
  have sm : SmallR W D.p D.last s (z + u) (rad u) := by
    refine ⟨(radii u hu).1, fun v hv hn => ?_⟩
    have va : v ∈ A := Multiset.mem_toFinset.mpr ((isRt_iff_mem S hM _ _).mp hv)
    exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (bs _ v va hn)
  have hq' : ∀ t, q (u + rad u * turn t) =
      s + (z + u + rad u * turn t) • en D.last := by
    intro t
    have h : ‖u + rad u * turn t‖ ≤ r := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, turn_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg sm.1.le]
      have le : rad u ≤ r - ‖u‖ := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    unfold q; rw [clip_eq hr h, add_assoc z]
  refine simple_rank hR S hM hs (Multiset.mem_toFinset.mp (inside u hu).1) sm ?_
  simpa only [hq'] using hm u hu

private theorem split_length (hR : ∀ w, D.R w = mat w)
    (S : Setting W D.p D.d θ ds D.last D.h) (hM : IsPencil D.p θ D.last M0 M1)
    {s : Fin n → ℂ} {t : ℂ} {r : ℝ} (hr : SmallR W D.p D.last s t r)
    {w : W} (hw : Moves D (fun a => s + (t + r * turn a) • en D.last) w) :
    rlen w = (Rm D.last M0 M1 s).count t := by
  classical
  let A := Rm D.last M0 M1 s
  let Z := insert t A.toFinset
  have ht : t ∈ Z := Finset.mem_insert_self _ _
  have sep : ∀ z ∈ Z, z ≠ t → r < ‖z - t‖ := by
    intro z hz hn
    exact hr.2 _ ((isRt_iff_mem S hM _ _).mpr
      (Multiset.mem_toFinset.mp ((Finset.mem_insert.mp hz).resolve_left hn))) hn
  choose b bp bs using loop_rad Z
  let d := fun z => if z = t then r else min (b z / 2) (‖z - t‖ - r)
  have dt : d t = r := ite_eq_left rfl
  have pos : ∀ z ∈ Z, 0 < d z := by
    intro z hz
    by_cases hn : z = t
    · subst z; rw [dt]; exact hr.1
    · simp only [d, ite_eq_right hn]
      exact lt_min (half_pos (bp z)) (sub_pos.mpr (sep z hz hn))
  have apart : ∀ z ∈ Z, ∀ u ∈ Z, z ≠ u → d z + d u ≤ ‖u - z‖ := by
    intro z hz u hu ne
    by_cases zt : z = t
    · subst z
      simp only [d, ite_eq_left rfl, ite_eq_right ne.symm]
      linarith [min_le_right (b u / 2) (‖u - t‖ - r)]
    by_cases ut : u = t
    · subst u
      rw [norm_sub_rev]
      simp only [d, ite_eq_left rfl, ite_eq_right zt]
      linarith [min_le_right (b z / 2) (‖z - t‖ - r)]
    have k := bs u z hz ne
    rw [norm_sub_rev] at k
    simp only [d, ite_eq_right zt, ite_eq_right ut]
    linarith [bs z u hu ne.symm, min_le_left (b z / 2) (‖z - t‖ - r),
      min_le_left (b u / 2) (‖u - t‖ - r)]
  have small : ∀ z ∈ Z, SmallR W D.p D.last s z (d z) := by
    intro z hz
    refine ⟨pos z hz, fun u hu ne => ?_⟩
    have uz : u ∈ Z := Finset.mem_insert_of_mem
      (Multiset.mem_toFinset.mpr ((isRt_iff_mem S hM _ _).mp hu))
    exact lt_of_lt_of_le (lt_add_of_pos_right _ (pos u uz)) (apart z hz u uz ne.symm)
  have ex : ∀ z, ∃ m : W, (z = t → m = w) ∧ (z ∈ Z →
      Moves D (fun a => s + (z + d z * turn a) • en D.last) m) := by
    intro z
    by_cases h : z = t
    · subst z; exact ⟨w, fun _ => rfl, fun _ => by rw [dt]; exact hw⟩
    by_cases hz : z ∈ Z
    · obtain ⟨m, hm⟩ := (sharp hR S hM (small z hz)).1
      exact ⟨m, fun k => (h k).elim, fun _ => hm⟩
    · exact ⟨1, fun k => (h k).elim, fun k => (hz k).elim⟩
  choose m mt hm using ex
  have ev : ∀ᶠ y in 𝓝 s, ∀ z ∈ Z,
      (∀ u : ℂ, ‖u‖ = 1 → y + (z + d z * u) • en D.last ∈ D.Q) ∧
      Moves D (fun a => y + (z + d z * turn a) • en D.last) (m z) := by
    rw [Filter.eventually_all_finset]
    intro z hz
    refine nearby (D := D) (s := s) (z := z) (r := d z)
      (fun u hu => small_regular hR (small z hz) (u := u) ?_ hu.le) (hm z hz)
    exact norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have dense := (lemma_monodromy_three_short S hM).2.2.1
  obtain ⟨y, hy, ey⟩ := ((mem_closure_iff_frequently.mp (dense s)).and_eventually ev).exists
  let B := (Rm D.last M0 M1 y).toFinset
  let sets := fun z => B.filter (fun u => ‖u - z‖ < d z)
  have hi : ∀ z ∈ Z, rlen (m z) ≤ ((sets z).card : ℕ∞) := fun z hz =>
    local_cut hR S hM hy (pos z hz) (ey z hz).1 (ey z hz).2
  have lo : ∀ z ∈ Z, (A.count z : ℕ∞) ≤ rlen (m z) := by
    intro z hz
    have eq := (sharp hR S hM (small z hz)).2 _ (hm z hz)
    exact (congrArg (Nat.cast : ℕ → ℕ∞) eq.symm).le.trans (rk_le_rlen hR _)
  have le : ∀ z ∈ Z, A.count z ≤ (sets z).card := by
    intro z hz
    exact_mod_cast (lo z hz).trans (hi z hz)
  have total : ∑ z ∈ Z, (sets z).card ≤ n := by
    have dis : (Z : Set ℂ).PairwiseDisjoint sets := by
      intro z hz u hu ne
      rw [Function.onFun, Finset.disjoint_left]
      intro a h1 h2
      have h3 : ‖a - z‖ < d z := (Finset.mem_filter.mp h1).2
      have h4 : ‖a - u‖ < d u := (Finset.mem_filter.mp h2).2
      rw [norm_sub_rev] at h4
      have e := dist_triangle u a z
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at e
      linarith [apart z hz u hu ne]
    rw [← Finset.card_biUnion dis]
    have sub : Z.biUnion sets ⊆ B := by
      intro a ha
      obtain ⟨z, -, h⟩ := Finset.mem_biUnion.mp ha
      exact (Finset.mem_filter.mp h).1
    have nod : (Rm D.last M0 M1 y).Nodup := hy
    have card : B.card = n := (Multiset.toFinset_card_of_nodup nod).trans (degree D.last M0 M1 y)
    exact (Finset.card_le_card sub).trans_eq card
  have bot : n ≤ ∑ z ∈ Z, A.count z := by
    have k : ∑ z ∈ A.toFinset, A.count z = n :=
      (Multiset.toFinset_sum_count_eq A).trans (degree D.last M0 M1 s)
    exact k.ge.trans (Finset.sum_le_sum_of_subset (Finset.subset_insert _ _))
  have eq := (Finset.sum_eq_sum_iff_of_le le).mp
    (le_antisymm (Finset.sum_le_sum le) (total.trans bot)) t ht
  have k := hi t ht
  rw [← eq] at k
  have out := le_antisymm k (lo t ht)
  rw [mt t rfl] at out
  exact out

end

theorem lemma_monodromy_two_short (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) (s : Fin n → ℂ) (t : ℂ) (xt : Fin n → ℂ) (hxt : Pm f xt = s + t • en last) {r : ℝ} (hr : SmallR W f last s t r) :
    (∃ γ, IsCirc f last s t r γ) ∧ ∀ γ, IsCirc f last s t r γ → (∃! w : W, γ (2 * Real.pi) = mat w *ᵥ γ 0) ∧
      ∀ w : W, γ (2 * Real.pi) = mat w *ᵥ γ 0 → (∃ g : W, mat (g * w * g⁻¹) *ᵥ xt = xt) ∧ (1 - mat w).rank = (Rm last M0 M1 s).count t ∧ rlen w = (Rm last M0 M1 s).count t := by
  classical
  haveI := S.fin.finite
  haveI := Fintype.ofFinite W
  obtain ⟨D, μ, -, rfl, rfl, rfl, rfl, hR, -⟩ := S.dat
  obtain ⟨⟨u, g, cg, pg, -⟩, sharpRank⟩ := sharp hR S hM hr
  refine ⟨⟨g, cg, pg⟩, fun γ hγ => ⟨?_, fun w hw => ?_⟩⟩
  · have same : D.P (γ 0) = D.P (γ (2 * Real.pi)) := by
      change Pm D.p _ = Pm D.p _
      rw [hγ.2, hγ.2]; simp
    obtain ⟨w, hw⟩ := D.orbit same
    have reg := small_regular hR hr (u := turn 0) (Complex.exp_ne_zero _) (turn_norm 0).le
    refine ⟨w, by beta_reduce; rw [← hw, act_apply, hR], fun v hv => ?_⟩
    refine reg_unique reg (hγ.2 0) ?_
    rw [hw, act_apply, hR]; exact hv.symm
  · have mov : Moves D (fun a => s + (t + r * turn a) • en D.last) w :=
      ⟨γ, hγ.1, hγ.2, by rw [act_apply, hR]; exact hw⟩
    exact ⟨(bound hR hr mov hxt).1, sharpRank w mov, split_length hR S hM hr mov⟩

theorem lemma_monodromy_four_short (S : Setting W f d θ ds last h) {c : W} (hc : HasReg W (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ c) : rlen c = n ∧ (1 - mat c).rank = n := by
  classical
  haveI := S.fin.finite
  haveI := Fintype.ofFinite W
  obtain ⟨M, hM, -⟩ := pencil_exists S
  obtain ⟨s, hs⟩ := generic_line S hM
  obtain ⟨D, μ, -, rfl, rfl, rfl, rfl, hR, -⟩ := S.dat
  let Z := (Rm D.last M.1 M.2 s).toFinset
  have sub : RtsIn W D.p D.last Z s := fun u hu =>
    Multiset.mem_toFinset.mpr ((isRt_iff_mem S hM _ _).mp hu)
  choose b bp bs using loop_rad Z
  obtain ⟨m, hm, -, hi⟩ := global_cut hR S hc Z sub b (fun z _ => ⟨bp z, bs z⟩)
  have upperLen := hi (fun z hz =>
    simple_rank hR S hM hs (Multiset.mem_toFinset.mp hz)
      ⟨bp z, fun u hu => bs z u (sub u hu)⟩ (hm z hz))
  have nod : (Rm D.last M.1 M.2 s).Nodup := hs
  have card : Z.card = n := (Multiset.toFinset_card_of_nodup nod).trans (degree D.last M.1 M.2 s)
  rw [card] at upperLen
  obtain ⟨v, hv, hcv⟩ := hc
  have rk := ((lemma_springer S (Complex.isPrimitiveRoot_exp D.h S.h_pos.ne').inv).2 c v hv hcv).2.2.2
  have lo := rk_le_rlen hR c
  rw [rk] at lo
  exact ⟨le_antisymm upperLen lo, rk⟩

end
end ShortProofs.S4_8

/-! The statements are the statements of the paper: each theorem has the same type as the theorem for this statement in `Statements.lean` or `Separate.lean`. -/

example : type_of% @StrongParking.lemma_monodromy_one := @ShortProofs.S4_8.lemma_monodromy_one_short
example : type_of% @StrongParking.lemma_monodromy_two := @ShortProofs.S4_8.lemma_monodromy_two_short
example : type_of% @StrongParking.lemma_monodromy_three := @ShortProofs.S4_8.lemma_monodromy_three_short
example : type_of% @StrongParking.lemma_monodromy_four := @ShortProofs.S4_8.lemma_monodromy_four_short
