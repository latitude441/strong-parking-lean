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
# Lemma A.2

This file proves Lemma A.2 by the proof that the paper prints, except for the group G; see THE LEAN PROOF. The statement is the one of `Statements.lean`. The file does not use the other proof of
Lemma A.2 in the library; it uses library theorems for other statements.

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
[1, c] is the set of the p with p <= c, where p <= q means ℓ(p) + ℓ(p^{-1} q) = ℓ(q). X = Fix(p), and W_X is the pointwise
stabilizer of X. D is the discriminant locus.

The easy part. Let r be a reflection with r <= p. Then r <= c, and by Lemma A.1 X = Fix(p) is contained in Fix(r). So r is in W_X. It
remains to show that these r generate W_X. Put m = ℓ(p). If m = 0, then p = 1 and W_X = 1. Let m > 0.

A point for p. After a field automorphism, which preserves fixed spaces, stabilizers, lengths and (D), and a scaling of the
regular eigenvector we may assume (4.6). By (A.1) and Proposition 7.5 for k = 1 there is a point s with all roots in {0, 1} and the
label (p; p^{-1} c). By Lemma 6.6 the root 0 has the multiplicity m, and the lift x_s(R, π) at the angle π tends for R -> 0 to a
point x with W_x = W_X.

One disc is enough (a local form of the theorem of Zariski and van Kampen). Let 0 < a < 1, let 𝔻 be the disc |t| <= a and b = -a.
Take a small ball H about s in the hyperplane of the points with the last coordinate s_n, so small that every s' in H has m roots
in 𝔻 with multiplicity and none on the boundary. Let N be the set of the s' + t e_n, s' in H, t in 𝔻, and let F_{s'} be the part
of the disc s' + 𝔻 e_n outside D. The section t = b is contractible and outside D. Along it the loops of F_{s'} give a subgroup
L_{s'} of G = π_1(N \ D, s + b e_n).
Let H' be the set of the s' in H with n different roots. By Lemma 4.8(3) it is dense and path connected: a complex line through a point
of H' leaves H' in finitely many points only. For s' in H' the meridians about the m roots in 𝔻, along arcs that are disjoint
except at b, generate the group of F_{s'}, and in a suitable order their product is the positive boundary circle. The same loops
work for all points near s', and their classes in G do not change. So L_{s'} is the same group L for all s' in H'. A loop
in F_{s'} for any s' in H is compact, so it persists for points near s', also in H'. So L_{s'} is contained in L for all s'.
Moreover L = G. Take a loop in N \ D at the base point. At each time join its current point by a path in its fibre to the
section and go back along the section. This closes the first part of the loop to an element g of G. The coset gL does not depend
on the choice of the path in the fibre, because two choices differ by a loop of the fibre. The coset is locally constant in the
time, since a path in a fibre persists nearby. So the cosets at the two ends are equal, and the class of the loop is in L.

The reflections. Consider the monodromy at the lift over s + b e_n. Its image contains W_x: let w be in W_x. Lift the segment from
b to -R for a small R > 0. The points x_s(R, π) and w x_s(R, π) lie in a small W_x-invariant ball about x that π maps into N.
Join them there by a path outside all mirrors; on the complex line through the two points only finitely many points must be
avoided. The image of this path in N \ D, with the segment in front and behind, is a loop with the monodromy w.
Now fix one s' in H'. By L = G its m meridians have monodromies r_1, .., r_m that generate a group which contains W_x. They are
reflections by Lemma 4.8(2). Their product is the monodromy of the boundary circle, which slides back to the circle at s. By
Lemma 6.5(2) and (6.7) it is p^{-1}. So p = r_m^{-1} .. r_1^{-1} is a product of ℓ(p) reflections. Each factor can be moved to the
front without a change of itself, by y r = r (r^{-1} y r), so r_i^{-1} <= p. Hence
    W_X = W_x ⊂ <r_1^{-1}, .., r_m^{-1}> ⊂ <reflections r <= p> ⊂ W_X.

=== THE LEAN PROOF
`local_generation` is the main step, `normalized` the case (4.6), `lemma_parabolic_short` the general case.
- The Lean proof keeps the argument of the text but does not form the group G and its subgroup L. It works directly with the sheets
  over N \ D modulo the subgroup K of W generated by the reflections r <= p: each regular point gets a class of sheets
  modulo K, by an access path in its fibre from the section. `compare_access` shows that the class does not depend on the path,
  because the monodromies of the ordered meridians on one side of a separating line multiply to p (`meridians`, `wedge`) and
  each is a reflection r <= p. `mark_local` says that the class is locally constant. This replaces the equation L = G.
- Lemma A.1 is `order_lemma`; it comes from the library lemma on the order below a regular element.
- `join_mark` and `central_cut` are the last step: two points of the small ball that W_x joins have the same class, and W acts
  freely on regular points, so W_x is contained in K.

=== FIDELITY
The printed statement:
Let $p \in [1,c]$ and $X \coloneqq \operatorname{Fix}(p)$. A reflection $r \in \mathcal R$ with $r \le p$ lies in $W_X$, and the reflections $r \le p$ generate $W_X$.

The Lean statements in words (these are the words of the list in `Statements.lean`, and names of lemmas in them refer to that list):
* lemma_parabolic_short : Under the same hypotheses on W, h, rho and c, let p in W with p <= c. Then (1) each reflection r of W with r <= p satisfies r y = y for every y with p y = y; and (2) the subgroup of W generated by the reflections r with r <= p is equal, as a set, to {g in W : g y = y for all y with p y = y}.
  It has the type of the theorem lemma_parabolic of the file `Statements.lean`; the last lines of this file check this.

Differences between the Lean statements and the printed statement:
- No difference in content.
No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ShortProofs.SA_2
open MvPolynomial Module Matrix ComplexParking ComplexParking.PLP8
open NCL NCL.CRG NCL.CRG.Rp ComplexParking.WellGen
open Topology Filter NCL.CRG.CDat
open NCL.Dat (st le_basis)
open scoped Classical

noncomputable section
set_option maxHeartbeats 1200000

section Lines
variable {σ G : Type} [Fintype σ] [DecidableEq σ] [Group G] [Fintype G]
variable {D : CDat σ G} {z : σ → ℂ} {θ φ : ℝ} {t : ℂ}

private abbrev north : ℝ := Real.pi / 2

private lemma coordinates (θ : ℝ) (s : ℂ) : pt θ (Xc θ s) (Yc θ s) = s := by
  apply Complex.ext <;> simp only [pt, Xc, Yc]
  · linear_combination s.re * Real.sin_sq_add_cos_sq θ
  · linear_combination s.im * Real.sin_sq_add_cos_sq θ

private lemma cross (h : θ < φ) (h' : φ < θ + Real.pi) (s : ℂ) :
    ip θ φ (Yc θ s) (Yc φ s) = s := by
  have hs : 0 < Real.sin (φ - θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  unfold ip
  rw [show (Yc θ s - Real.cos (φ - θ) * Yc φ s) / Real.sin (φ - θ) = Xc φ s by
    rw [div_eq_iff hs.ne']; linear_combination Yc_change θ φ s, coordinates]

-- The value reached from the normalized end of a free line.
private def access (D : CDat σ G) (z : σ → ℂ) (θ : ℝ) (t : ℂ) : σ → ℂ :=
  Classical.epsilon fun x => ∃ ρ ξ w f, D.IsCh z ρ ξ ∧
    D.OmF z ξ (Real.exp ρ) θ (Yc θ t) w f ∧ f t = x

private lemma access_eq (h : D.Free z θ (Yc θ t)) {ρ : ℝ} {ξ f : ℂ → σ → ℂ} {w : G}
    (hc : D.IsCh z ρ ξ) (hf : D.OmF z ξ (Real.exp ρ) θ (Yc θ t) w f) :
    access D z θ t = f t := by
  have hex : ∃ x, ∃ r g a u, D.IsCh z r g ∧
      D.OmF z g (Real.exp r) θ (Yc θ t) a u ∧ u t = x :=
    ⟨_, ρ, ξ, w, f, hc, hf, rfl⟩
  obtain ⟨r, g, a, u, hg, hu, he⟩ := Classical.epsilon_spec hex
  change u t = access D z θ t at he
  let B := max (Real.exp r) (Real.exp ρ) + 1
  have b₁ : Real.exp r < B := by unfold B; linarith [le_max_left (Real.exp r) (Real.exp ρ)]
  have b₂ : Real.exp ρ < B := by unfold B; linarith [le_max_right (Real.exp r) (Real.exp ρ)]
  let s := pt θ B (Yc θ t)
  have hs : s ∈ Ln θ (Yc θ t) := Yc_pt _ _ _
  have hs' : Xc θ s = B := Xc_pt _ _ _
  rw [← he]
  refine lift_eqE (D := D) (Ln_convex _ _).isPreconnected h hu.lift hf.lift hs ?_ t rfl
  rw [hu.right _ hs (by rw [hs']; exact b₁),
      hf.right _ hs (by rw [hs']; exact b₂)]
  exact ch_uniq hg hc _ (max_lt (lm_big (by rw [hs']; exact b₁)) (lm_big (by rw [hs']; exact b₂)))

private lemma access_P (h : D.Free z θ (Yc θ t)) : D.P (access D z θ t) = D.ql z t := by
  obtain ⟨ρ, ξ, hc, -⟩ := D.inftyU z
  have h0 := hc z (Metric.mem_ball_self one_pos)
  obtain ⟨w, hw⟩ := Om_ex h
  obtain ⟨f, hf⟩ := hw.with h0 le_rfl
  rw [access_eq h h0 hf]
  exact hf.lift.2 _ rfl

private lemma free_near (h : D.Free z θ (Yc θ t)) :
    ∀ᶠ z' in 𝓝 z, D.Free z' θ (Yc θ t) := by
  obtain ⟨_, he⟩ := Om_near h
  exact he.mono fun _ hz => hz.1

-- Normalize a lift on an entire slice of a product. Uniqueness on the
-- parameter set fixes that slice, then uniqueness on each line fixes its end.
set_option maxHeartbeats 4000000 in
private lemma endpoint_cont {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {b₀ : E} (hc : Convex ℝ U) (ho : IsOpen U) (hb₀ : b₀ ∈ U)
    {q : E × ℝ → σ → ℂ} (hq : Continuous q)
    (hQ : ∀ b ∈ U, ∀ r, q (b,r) ∈ D.Q)
    {A B : ℝ} {firstVal lastVal : E → σ → ℂ}
    (hstart : D.LiftOn U (fun b => q (b,A)) firstVal)
    (hline : ∀ b ∈ U, ∃ f : ℝ → σ → ℂ,
      D.LiftOn Set.univ (fun r => q (b,r)) f ∧ f A = firstVal b ∧ f B = lastVal b) :
    ContinuousAt lastVal b₀ := by
  let V := U ×ˢ (Set.univ : Set ℝ)
  have cv : Convex ℝ V := hc.prod convex_univ
  have ov : IsOpen V := ho.prod isOpen_univ
  have reg : ∀ e ∈ V, q e ∈ D.Q := fun e he => hQ e.1 he.1 e.2
  obtain ⟨F,hF,h0⟩ := D.exists_liftE (E := E × ℝ) (Ω := V) (q := q)
    cv ov hq.continuousOn reg (u0 := (b₀,A)) ⟨hb₀,Set.mem_univ A⟩
    (x0 := firstVal b₀) (hstart.2 b₀ hb₀)
  have slice : ∀ r : ℝ, D.LiftOn U (fun b => q (b,r)) (fun b => F (b,r)) := by
    intro r
    have c : ContinuousOn (fun b : E => (b,r)) U := continuousOn_id.prodMk continuousOn_const
    have m : Set.MapsTo (fun b : E => (b,r)) U V := fun b hb => ⟨hb,Set.mem_univ r⟩
    exact ⟨hF.1.comp c m, fun b hb => hF.2 (b,r) (m hb)⟩
  have initial : ∀ b ∈ U, F (b,A) = firstVal b :=
    lift_eqE (D := D) (q := fun b => q (b,A)) hc.isPreconnected
      (fun b hb => hQ b hb A) (slice A) hstart hb₀ h0
  refine ((slice B).1.continuousAt (ho.mem_nhds hb₀)).congr ?_
  filter_upwards [ho.mem_nhds hb₀] with b hb
  obtain ⟨f,hf,fa,fb⟩ := hline b hb
  have vert : D.LiftOn Set.univ (fun r => q (b,r)) (fun r => F (b,r)) := by
    have c : ContinuousOn (fun r : ℝ => (b,r)) Set.univ := continuousOn_const.prodMk continuousOn_id
    have m : Set.MapsTo (fun r : ℝ => (b,r)) Set.univ V := fun r hr => ⟨hb,hr⟩
    exact ⟨hF.1.comp c m, fun r hr => hF.2 (b,r) (m hr)⟩
  have eq : F (b,B) = f B :=
    lift_eqE (D := D) (q := fun r => q (b,r))
      (convex_univ : Convex ℝ (Set.univ : Set ℝ)).isPreconnected
      (fun r _ => hQ b hb r) vert hf (Set.mem_univ A)
      ((initial b hb).trans fa.symm) B (Set.mem_univ B)
  exact eq.trans fb

-- Lift a product of a ball and the real parameter line, fixing its far end.
set_option maxHeartbeats 4000000 in
private lemma access_cont (h : D.Free z θ (Yc θ t)) :
    ContinuousAt (fun b => access D b θ t) z := by
  obtain ⟨ρ, ξ, hc, hξ⟩ := D.inftyU z
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.mp
    ((free_near h).and (Metric.ball_mem_nhds z one_pos : ∀ᶠ b in 𝓝 z, b ∈ Metric.ball z 1))
  let U := Metric.ball z δ
  have hz : z ∈ U := Metric.mem_ball_self hδ
  let l := fun a => pt θ a (Yc θ t)
  have hl : Continuous l := by
    rw [show l = fun a => ((l a).re : ℂ) + (l a).im * Complex.I from
      funext fun a => (Complex.re_add_im (l a)).symm]
    simp only [l, pt]
    fun_prop
  have hm : ∀ a, l a ∈ Ln θ (Yc θ t) := fun a => Yc_pt _ _ _
  let A := Real.exp ρ + 1
  have ha : Real.exp ρ < Xc θ (l A) := by unfold l A; rw [Xc_pt]; linarith
  let v := lm θ (l A)
  have hv : ρ < v.re := lm_big ha
  let q := fun e : (σ → ℂ) × ℝ => D.ql e.1 (l e.2)
  have hq : Continuous q := by
    unfold q ql
    exact continuous_fst.sub ((hl.comp continuous_snd).smul continuous_const)
  have hU : Convex ℝ U := convex_ball z δ
  have hQ : ∀ b ∈ U, ∀ r, q (b,r) ∈ D.Q :=
    fun b hu r => (hb b hu).1 (l r) (hm r)
  have firstVal : D.LiftOn U (fun b => q (b,A)) (fun b => ξ b v) := by
    have c : ContinuousOn (fun b : σ → ℂ => (b,v)) U :=
      continuousOn_id.prodMk continuousOn_const
    have m : Set.MapsTo (fun b : σ → ℂ => (b,v)) U
        (Metric.ball z 1 ×ˢ {w : ℂ | ρ < w.re}) :=
      fun b hu => ⟨(hb b hu).2,hv⟩
    refine ⟨hξ.comp c m, fun b hu => ?_⟩
    exact ((hc b (hb b hu).2).half le_rfl θ).2 (l A) ha
  refine endpoint_cont (D := D) (E := σ → ℂ) (U := U) (q := q)
    (A := A) (B := Xc θ t) (firstVal := fun b => ξ b v)
    (lastVal := fun b => access D b θ t) hU Metric.isOpen_ball hz hq hQ firstVal ?_
  intro b hu
  have hch := hc b (hb b hu).2
  have hfr := (hb b hu).1
  obtain ⟨w, hw⟩ := Om_ex hfr
  obtain ⟨f, hf⟩ := hw.with hch le_rfl
  refine ⟨fun r => f (l r), ?_, hf.right (l A) (hm A) ha, ?_⟩
  · have m : Set.MapsTo l Set.univ (Ln θ (Yc θ t)) := fun r _ => hm r
    exact ⟨hf.lift.1.comp hl.continuousOn m, fun r _ => hf.lift.2 (l r) (hm r)⟩
  · change f (l (Xc θ t)) = access D b θ t
    rw [show l (Xc θ t) = t from coordinates θ t, access_eq hfr hch hf]

private lemma persist {E : Type} [TopologicalSpace E] {e : E}
    {u v : E → σ → ℂ} (hu : ContinuousAt u e) (hv : ContinuousAt v e)
    (hq : D.P (u e) ∈ D.Q) (he : u e = v e)
    (hp : ∀ᶠ b in 𝓝 e, D.P (u b) = D.P (v b)) :
    ∀ᶠ b in 𝓝 e, u b = v b := by
  let L := (D.hasStrict' _ hq).toOpenPartialHomeomorph D.P
  have hL : u e ∈ L.source := (D.hasStrict' _ hq).mem_toOpenPartialHomeomorph_source
  have hL' : v e ∈ L.source := by rwa [← he]
  filter_upwards [hu.eventually_mem (L.open_source.mem_nhds hL),
    hv.eventually_mem (L.open_source.mem_nhds hL'), hp] with b hb hb' he'
  exact L.injOn hb hb' he'

private lemma split_height {L : List ℂ} (hL : D.Srt z φ L) (hf : D.Free z φ (Yc φ t)) :
    ∃ u l : List ℂ, L = u ++ l ∧ (∀ r ∈ l, Yc φ r < Yc φ t) ∧ (∀ r ∈ u, Yc φ t < Yc φ r) := by
  have hn : ∀ r ∈ L, Yc φ r ≠ Yc φ t := fun r hr e => (hL.2 r).mp hr (hf r e)
  have hs := hL.1
  clear hL
  induction L with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons x L ih =>
    obtain ⟨h1,h2⟩ := List.pairwise_cons.mp hs
    rcases lt_or_gt_of_ne (hn x (by simp)) with hx | hx
    · refine ⟨[], x :: L, rfl, ?_, by simp⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hx
      exact (h1 r hr).trans hx
    · obtain ⟨u,l,e,a,b⟩ := ih (fun r hr => hn r (List.mem_cons_of_mem _ hr)) h2
      refine ⟨x :: u, l, by rw [e, List.cons_append], a, ?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hx
      exact b r hr

private def Cut (D : CDat σ G) (p : G) (z : σ → ℂ) : Prop :=
  D.Free z north (-(1/2)) ∧ D.Om z north (-(1/2)) p⁻¹

private lemma Cut.near {p : G} (hc : Cut D p z) : ∀ᶠ b in 𝓝 z, Cut D p b := by
  obtain ⟨w, hw⟩ := Om_near hc.1
  have e := hw.self_of_nhds.2.uniq hc.2 hc.1
  rw [e] at hw
  exact hw

-- No root on the far side of the cut can enter the comparison product.
private def Safe (D : CDat σ G) (z : σ → ℂ) (t : ℂ) (θ : ℝ) : Prop :=
  north < θ ∧ θ < Real.pi ∧ D.Free z θ (Yc θ t) ∧
    ∀ r, D.ql z r ∉ D.Q → Yc θ t < Yc θ r → -(1/2) < Yc north r

private lemma Safe.near (h : Safe D z t θ) : ∀ᶠ b in 𝓝 z, Safe D b t θ := by
  obtain ⟨ρ, ξ, hc, -⟩ := D.inftyU z
  let K := Metric.closedBall (0 : ℂ) (Real.exp ρ) ∩
    ({r | Yc θ t ≤ Yc θ r} ∩ {r | Yc north r ≤ -(1/2)})
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right
    ((isClosed_le continuous_const (Yc_cont θ)).inter (isClosed_le (Yc_cont north) continuous_const))
  obtain ⟨δ,hδ,hb⟩ := tube_Q (D := D) (z0 := z) hk (fun r hr => by
    by_contra hn
    have e : Yc θ r ≠ Yc θ t := fun he => hn (h.2.2.1 r he)
    exact (not_lt.mpr hr.2.2) (h.2.2.2 r hn (lt_of_le_of_ne hr.2.1 (Ne.symm e))))
  filter_upwards [Metric.ball_mem_nhds z hδ, Metric.ball_mem_nhds z one_pos,
    free_near h.2.2.1] with b h1 h2 h3
  refine ⟨h.1,h.2.1,h3,fun r hr ht => ?_⟩
  by_contra! hn
  exact hr (hb b h1 r ⟨mem_closedBall_zero_iff.mpr
    (le_of_not_gt fun e => hr ((hc b h2).far e)), ht.le, hn⟩)

private lemma safe_exists (hq : D.ql z t ∈ D.Q) (ht : -(1/2) < Yc north t) :
    ∃ θ, Safe D z t θ := by
  let F := {r | D.ql z r ∉ D.Q}
  have hf : F.Finite := roots_fin (D := D) z
  have ev : ∀ᶠ θ in 𝓝 north, ∀ r ∈ hf.toFinset, Yc north r ≤ -(1/2) → Yc θ r < Yc θ t := by
    rw [Filter.eventually_all_finset]
    intro r _
    by_cases hr : Yc north r ≤ -(1/2)
    · have h1 : Continuous fun θ => Yc θ r := by unfold Yc; fun_prop
      have h2 : Continuous fun θ => Yc θ t := by unfold Yc; fun_prop
      filter_upwards [(isOpen_lt h1 h2).mem_nhds (hr.trans_lt ht)] with θ hθ
      exact fun _ => hθ
    exact Eventually.of_forall fun _ h' => (hr h').elim
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff_ball.mp ev
  obtain ⟨θ,a,b,hθ⟩ := gen_ex (insert t F) (hf.insert t)
    (a := north) (b := min Real.pi (north + δ))
    (lt_min (by unfold north; linarith [Real.pi_pos]) (by linarith))
    ((min_le_left _ _).trans (by unfold north; linarith [Real.pi_pos]))
  have hb := lt_min_iff.mp b
  refine ⟨θ,a,hb.1,fun r hr => ?_,fun r hr he => ?_⟩
  · by_contra hn
    have e := hθ r (Or.inr hn) t (Or.inl rfl) hr
    exact hn (by rwa [e])
  · by_contra! hn
    have hmem : θ ∈ Metric.ball north δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr a)]
      linarith [hb.2]
    exact (hd θ hmem r (hf.mem_toFinset.mpr hr) hn).not_ge he.le

variable {H : Subgroup G} {p : G}

private def Factors (D : CDat σ G) (p : G) (H : Subgroup G) : Prop :=
  ∀ l : List G, l.prod = p → l.length = D.cod p → (∀ x ∈ l, D.cod x = 1) → ∀ x ∈ l, x ∈ H

private lemma meridians (gen : Factors D p H) (cut : Cut D p z) (good : D.Good z)
    {L : List ℂ} (sort : D.Srt z φ L) (ha : north < φ) (hb : φ < Real.pi) :
    ∀ r ∈ L, -(1/2) < Yc north r → D.rho z φ r ∈ H := by
  have e := prodY ha (by unfold north at *; linarith [Real.pi_pos]) cut.2 cut.1 sort
  rw [inv_inv] at e
  have one := rho_refl sort (good.len sort)
  have bound := cod_rest (D := D) L (fun r => -(1/2) < Yc north r) (D.rho z φ)
    (fun r hr => (one r hr).le)
  rw [← e, rho_prod sort, good.len sort] at bound
  let l := (L.filter fun r => decide (-(1/2) < Yc north r)).map (D.rho z φ)
  have hl : ∀ x ∈ l, D.cod x = 1 := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    exact one r (List.mem_of_mem_filter hr)
  have low := cod_list (D := D) l
  have lp : l.prod = p := e.symm
  rw [lp, List.map_congr_left (g := fun _ => 1) hl] at low
  have lo : D.cod p ≤ l.length := by simpa using low
  have sub := D.cod_mul p (p⁻¹ * D.c)
  rw [mul_inv_cancel_left, D.cod_c] at sub
  have len : l.length = D.cod p := by
    refine le_antisymm ?_ lo
    unfold l
    rw [List.length_map]
    omega
  intro r hr he
  exact gen l lp len hl _ (List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, by simpa using he⟩, rfl⟩)

private lemma wedge (gen : Factors D p H) (cut : Cut D p z) (good : D.Good z)
    (h : Safe D z t θ) {L : List ℂ} (sort : D.Srt z φ L) (ha : θ < φ) (hb : φ < Real.pi)
    (free : D.Free z φ (Yc φ t)) :
    ∃ k ∈ H, access D z θ t = D.act k (access D z φ t) := by
  obtain ⟨u,l,e,hl,hu⟩ := split_height sort free
  subst L
  have hs := h.2.2.1
  have hpi : φ < θ + Real.pi := by have := h.1; unfold north at this; linarith [Real.pi_pos]
  obtain ⟨ρ,ξ,hξ,-⟩ := D.inftyU z
  have hc := hξ z (Metric.mem_ball_self one_pos)
  obtain ⟨a,ha'⟩ := Om_ex hs
  obtain ⟨b,hb'⟩ := Om_ex free
  obtain ⟨f,hf⟩ := ha'.with hc le_rfl
  obtain ⟨g,hg⟩ := hb'.with hc le_rfl
  rw [access_eq hs hc hf, access_eq free hc hg]
  obtain ⟨k,hk⟩ := lift_rel (z := z) (D := D) (hf.lift.2 t rfl) (hg.lift.2 t rfl)
  have rel := prodX hc ha hpi hf hs l u sort _ free hl hu b k g hg (by rw [cross ha hpi]; exact hk)
  refine ⟨k, ?_, hk⟩
  suffices hkinv : k⁻¹ ∈ H by simpa only [inv_inv] using H.inv_mem hkinv
  rw [rel]
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
  obtain ⟨hr,hy⟩ := List.mem_filter.mp hr
  have hr' : r ∈ u ++ l := List.mem_append.mpr (Or.inr hr)
  exact meridians gen cut good sort (h.1.trans ha) hb r hr'
    (h.2.2.2 r ((sort.2 r).mp hr') (by simpa using hy))

private lemma compare_access (gen : Factors D p H) (cut : Cut D p z)
    (h : Safe D z t θ) (h' : Safe D z t φ) {k : G}
    (e : access D z θ t = D.act k (access D z φ t)) : k ∈ H := by
  have hq := h.2.2.1 t rfl
  have he : ∀ᶠ b in 𝓝 z, access D b θ t = D.act k (access D b φ t) := by
    refine persist (D := D) (access_cont h.2.2.1)
      (((D.act k).continuous_of_finiteDimensional).continuousAt.comp (access_cont h'.2.2.1))
      (by rw [access_P h.2.2.1]; exact hq) e ?_
    filter_upwards [free_near h.2.2.1, free_near h'.2.2.1] with b hb hb'
    simp only [P_act, access_P hb, access_P hb']
  obtain ⟨b, ⟨cu, a, a', eq⟩, good⟩ := good_dense (D := D) bgSplit z
    (cut.near.and (h.near.and (h'.near.and he)))
  let F := {r | D.ql b r ∉ D.Q}
  obtain ⟨ψ, hψ, hπ, hinj⟩ := gen_ex (insert t F) ((roots_fin (D := D) b).insert t)
    (a := max θ φ) (b := Real.pi) (max_lt h.2.1 h'.2.1)
    (by have := h.1; unfold north at this; linarith [le_max_left θ φ, Real.pi_pos])
  obtain ⟨L,hL⟩ := Srt_ex (D := D) (z := b) (θ := ψ)
    (fun r hr s hs => hinj r (Or.inr hr) s (Or.inr hs))
  have free : D.Free b ψ (Yc ψ t) := by
    intro r hr
    by_contra hn
    have er := hinj r (Or.inr hn) t (Or.inl rfl) hr
    subst r
    exact hn (a.2.2.1 _ rfl)
  obtain ⟨i,hi,ei⟩ := wedge gen cu good a hL ((le_max_left _ _).trans_lt hψ) hπ free
  obtain ⟨j,hj,ej⟩ := wedge gen cu good a' hL ((le_max_right _ _).trans_lt hψ) hπ free
  rw [ei, ej, ← act_mul] at eq
  have kij := reg_unique (free t rfl) (access_P free) eq
  rw [show k = i * j⁻¹ by rw [kij]; group]
  exact H.mul_mem hi (H.inv_mem hj)

private def base (D : CDat σ G) (t : ℂ) (x : σ → ℂ) := D.P x + t • D.e

private lemma base_eq (D : CDat σ G) (t : ℂ) (x : σ → ℂ) : D.ql (base D t x) t = D.P x :=
  add_sub_cancel_right _ _

private def marked (D : CDat σ G) (H : Subgroup G) (t : ℂ) (x : σ → ℂ) : Prop :=
  ∃ θ, Safe D (base D t x) t θ ∧ ∃ k ∈ H, x = D.act k (access D (base D t x) θ t)

private lemma mark_iff (gen : Factors D p H) {x : σ → ℂ}
    (cut : Cut D p (base D t x)) (h : Safe D (base D t x) t θ)
    {k : G} (e : x = D.act k (access D (base D t x) θ t)) :
    marked D H t x ↔ k ∈ H := by
  refine ⟨?_, fun hk => ⟨θ,h,k,hk,e⟩⟩
  rintro ⟨φ,h',j,hj,e'⟩
  have rel : access D (base D t x) φ t = D.act (j⁻¹ * k) (access D (base D t x) θ t) := by
    rw [act_mul, ← e]
    exact ((congrArg (D.act j⁻¹) e').trans (D.act_inv_act _ _)).symm
  have := H.mul_mem hj (compare_access gen cut h' h rel)
  rwa [mul_inv_cancel_left] at this

private lemma mark_local (gen : Factors D p H) (ht : -(1/2) < Yc north t)
    {x : σ → ℂ} (cut : Cut D p (base D t x)) (hx : D.P x ∈ D.Q) :
    ∀ᶠ y in 𝓝 x, marked D H t x ↔ marked D H t y := by
  obtain ⟨θ,h⟩ := safe_exists (D := D) (z := base D t x) (by rw [base_eq]; exact hx) ht
  have hc : Continuous (base D t) := D.continuous_P.add continuous_const
  have ep : D.P (access D (base D t x) θ t) = D.P x := (access_P h.2.2.1).trans (base_eq D t x)
  obtain ⟨k,ek⟩ := D.orbit ep
  have ev : ∀ᶠ y in 𝓝 x, y = D.act k (access D (base D t y) θ t) := by
    refine persist (D := D) (u := id) (v := fun y => D.act k (access D (base D t y) θ t))
      continuousAt_id (((D.act k).continuous_of_finiteDimensional).continuousAt.comp
        ((access_cont h.2.2.1).comp hc.continuousAt)) hx ek.symm ?_
    filter_upwards [(hc.tendsto x).eventually h.near] with y hy
    simp only [P_act, access_P hy.2.2.1, base_eq, id_eq]
  filter_upwards [(hc.tendsto x).eventually cut.near, (hc.tendsto x).eventually h.near, ev]
    with y cu hy ey
  exact (mark_iff gen cut h ek.symm).trans (mark_iff gen cu hy ey).symm

-- A bounded parametrization of the joining line, fixing parameters 0 and 1.
private def shrink (s : ℂ) : ℂ := (2 / (1 + ‖s‖) : ℝ) • s

private lemma shrink_norm (s : ℂ) : ‖shrink s‖ = 2 * ‖s‖ / (1 + ‖s‖) := by
  rw [shrink, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < 2 / (1 + ‖s‖))]
  ring

private lemma shrink_inj : Function.Injective shrink := by
  intro a b h
  have e := congrArg norm h
  have ha : 1 + ‖a‖ ≠ 0 := by positivity
  have hb : 1 + ‖b‖ ≠ 0 := by positivity
  rw [shrink_norm, shrink_norm, div_eq_iff ha, div_mul_eq_mul_div, eq_div_iff hb] at e
  have en : ‖a‖ = ‖b‖ := by nlinarith
  unfold shrink at h
  rw [en] at h
  exact (smul_right_injective ℂ (by positivity : (2 / (1 + ‖b‖) : ℝ) ≠ 0)) h

private lemma join_mark (gen : Factors D p H) (ht : -(1/2) < Yc north t)
    {x y : σ → ℂ} (hx : D.P x ∈ D.Q) (hy : D.P y ∈ D.Q)
    (small : ∀ s : ℂ, ‖s‖ < 2 → Cut D p (base D t (x + s • (y - x)))) :
    marked D H t x ↔ marked D H t y := by
  let v := y - x
  let f := fun s : ℂ => x + shrink s • v
  have cf : Continuous f := by
    have cs : Continuous shrink := by
      have cr : Continuous (fun s : ℂ => (2 / (1 + ‖s‖) : ℝ)) :=
        continuous_const.div (continuous_const.add continuous_norm) (fun s => by positivity)
      exact cr.smul continuous_id
    exact continuous_const.add (cs.smul continuous_const)
  have f0 : f 0 = x := by simp [f,shrink]
  have f1 : f 1 = y := by
    have e : shrink 1 = 1 := by norm_num [shrink]
    simp only [f,e,one_smul,v]; abel
  let B := fun g : G => {s | g ≠ 1 ∧ D.act g (f s) = f s}
  have fin : ∀ g, (B g).Finite := by
    intro g
    apply Set.Subsingleton.finite
    intro a ha b hb
    by_contra hn
    have lin : ∀ s ∈ B g, shrink s • (D.act g v - v) = x - D.act g x := by
      intro s hs
      have e := hs.2
      simp only [f,map_add,map_smul] at e
      rw [smul_sub]
      calc
        _ = (D.act g x + shrink s • D.act g v) - shrink s • v - D.act g x := by abel
        _ = x - D.act g x := by rw [e,add_sub_cancel_right]
    have e : (shrink a - shrink b) • (D.act g v - v) = 0 := by
      rw [sub_smul,lin a ha,lin b hb,sub_self]
    have fix := sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (shrink_inj.ne hn)))
    have ex := lin a ha
    rw [fix,sub_self,smul_zero] at ex
    exact ha.1 ((D.mem_Q x).mp hx g (sub_eq_zero.mp ex.symm).symm)
  let S := (⋃ g, B g)ᶜ
  have hs : ∀ s, s ∈ S ↔ D.P (f s) ∈ D.Q := by
    intro s
    rw [D.mem_Q]
    constructor
    · intro h g hg
      by_contra hn
      exact h (Set.mem_iUnion.mpr ⟨g,hn,hg⟩)
    · intro h he
      obtain ⟨g,hg⟩ := Set.mem_iUnion.mp he
      exact hg.1 (h _ hg.2)
  have conn : IsPreconnected S := by
    refine (Set.Countable.isPathConnected_compl_of_one_lt_rank ?_
      (Set.finite_iUnion fin).countable).isConnected.isPreconnected
    rw [Complex.rank_real_complex]; norm_num
  have cu : ∀ s, Cut D p (base D t (f s)) := by
    intro s
    refine small (shrink s) ?_
    rw [shrink_norm, div_lt_iff₀ (by positivity)]
    linarith
  have e := conn.induction₂ (fun a b => marked D H t (f a) ↔ marked D H t (f b))
    (fun a ha => ((cf.tendsto a).eventually (mark_local gen ht (cu a)
      ((hs a).mp ha))).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h => h.symm)
    (x := 0) (y := 1) ((hs 0).mpr (by rwa [f0])) ((hs 1).mpr (by rwa [f1]))
  rwa [f0,f1] at e

-- The vertical line Re s = 1/2 separates the two possible roots.
private lemma central_cut {a : ℤ → G} {f : ℂ → σ → ℂ}
    (w : D.WL 1 a z f) (roots : D.Rts 1 z) (jump : a 0 = D.c⁻¹ * p) :
    Cut D p z := by
  have pi := Real.pi_pos
  have re : ∀ s ∈ Ln north (-(1/2)), s.re = 1/2 := by
    intro s hs
    change Yc north s = -(1/2) at hs
    simp only [Yc,north,Real.cos_pi_div_two,Real.sin_pi_div_two,zero_mul,one_mul] at hs
    linarith
  have pos : ∀ s ∈ Ln north (-(1/2)), 0 < Xc 0 s := by
    intro s hs
    norm_num [Xc,re s hs]
  have off : ∀ u : ℂ, |u.im| < Real.pi / 2 → u.im ≠ 0 → ∀ j, u.im ≠ st 1 j := by
    intro u hu hn
    obtain ⟨b,c⟩ := abs_lt.mp hu
    rcases lt_or_gt_of_ne hn with h | h
    · apply NCL.Dat.strip_ne (M := 1) (j := -1) (show 1 ≤ 1 from le_rfl)
      constructor <;> norm_num [st] <;> linarith
    · apply NCL.Dat.strip_ne (M := 1) (j := 0) (show 1 ≤ 1 from le_rfl)
      constructor <;> norm_num [st] <;> linarith
  let F := fun u : ℂ => if u.im < st 1 0 then f u else D.act (a 0) (f u)
  have aux : ∀ s ∈ Ln north (-(1/2)), ContinuousAt F (lm 0 s) ∧
      D.P (F (lm 0 s)) = D.ql z s := by
    intro s hs
    let u := lm 0 s
    have hu : |u.im| < Real.pi / 2 := by simpa [u] using lm_im (pos s hs)
    have ex : Complex.exp u = s := lm_exp _ (ne_of_X (pos s hs))
    have he : u.im = 0 → u.re < 0 := by
      intro he
      have er := congrArg Complex.re ex
      rw [Complex.exp_re, he, Real.cos_zero, mul_one, re s hs] at er
      exact Real.exp_lt_exp.mp (by rw [er,Real.exp_zero]; norm_num)
    have hP : D.P (f u) = D.ql z s := by
      have hr : u.re ≠ 0 ∨ ∀ j, u.im ≠ st 1 j := by
        by_cases h : u.im = 0
        · exact Or.inl (he h).ne
        exact Or.inr (off u hu h)
      rw [w.lift u hr, qe, ex, ql]
    change ContinuousAt F u ∧ D.P (F u) = _
    constructor
    · rcases lt_trichotomy u.im (st 1 0) with h | h | h
      · have ha := w.an1 u (off u hu (by simpa [st] using h.ne))
        refine ha.continuousAt.congr ?_
        filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds h] with b hb
        unfold F
        rw [ite_eq_left (show b.im < st 1 0 from hb)]
      · exact (w.an3 0 u h (he (by simpa [st] using h))).continuousAt
      · have ha := w.an1 u (off u hu (by simpa [st] using h.ne'))
        have ca : ContinuousAt (fun b => D.act (a 0) (f b)) u :=
          ((D.act (a 0)).continuous_of_finiteDimensional).continuousAt.comp ha.continuousAt
        refine ca.congr ?_
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds h] with b hb
        have h' : st 1 0 < b.im := hb
        unfold F
        rw [ite_eq_right (not_lt.mpr h'.le)]
    · unfold F
      split_ifs
      · exact hP
      rw [P_act,hP]
  have hlift : D.LiftOn (Ln north (-(1/2))) (D.ql z) (fun s => F (lm 0 s)) :=
    ⟨fun s hs => ((aux s hs).1.comp
      ((lm_cont 0).continuousAt ((isOpen_lt continuous_const
        (show Continuous (Xc 0) by unfold Xc; fun_prop)).mem_nhds (pos s hs)))).continuousWithinAt,
      fun s hs => (aux s hs).2⟩
  refine ⟨?_, 0,f,Real.exp 0,_, w.ch (show 1 ≤ 1 from le_rfl) roots, le_rfl,
    hlift.act (a 0)⁻¹, ?_, ?_⟩
  · intro s hs
    by_contra hn
    have er := re s hs
    have hr := roots s hn
    rw [pow_one, mul_eq_zero,sub_eq_zero] at hr
    rcases hr with rfl | rfl <;> norm_num at er
  · intro s hs hx
    have hx' := (Real.exp_pos 0).trans hx
    have eq := lm_eq (θ := 0) (θ' := north) (by rw [abs_lt]; unfold north; constructor <;> linarith)
      (pos s hs) hx'
    have hi := (abs_lt.mp (lm_im hx')).1
    have h : ¬ (lm 0 s).im < st 1 0 := by
      rw [eq]; simp only [st,Int.cast_zero,mul_zero,zero_div]
      unfold north at *; linarith
    beta_reduce
    rw [show F (lm 0 s) = D.act (a 0) (f (lm 0 s)) from ite_eq_right h, act_inv_act, eq]
  · intro s hs hx
    have hx' : 0 < Xc (north - Real.pi) s := by
      rw [show north - Real.pi = -(Real.pi / 2) by unfold north; ring]
      simp [Xc,north] at hx ⊢
      linarith
    have eq := lm_eq (θ := 0) (θ' := north - Real.pi)
      (by rw [abs_lt]; unfold north; constructor <;> linarith) (pos s hs) hx'
    have hi := (abs_lt.mp (lm_im hx')).2
    have h : (lm 0 s).im < st 1 0 := by
      rw [eq]; simp only [st,Int.cast_zero,mul_zero,zero_div]
      unfold north at *; linarith
    beta_reduce
    rw [show F (lm 0 s) = f (lm 0 s) from ite_eq_left h, eq, lm_turn north hx', w.per,
      ← act_mul, jump, _root_.mul_inv_rev, inv_inv]

-- On the negative radius the access sheet is the original sector lift.
private lemma radial {a : ℤ → G} {f : ℂ → σ → ℂ}
    (w : D.WL 1 a z f) (roots : D.Rts 1 z) (h : Safe D z t θ) (ht : t.re < 0) :
    access D z θ t = f (lm Real.pi t) := by
  have hπ := Real.pi_pos
  have hθ := h.1
  unfold north at hθ
  have hθ' := h.2.1
  have hc := w.ch (show 1 ≤ 1 from le_rfl) roots
  have hf := h.2.2.1
  obtain ⟨g,hg⟩ := Om_ex hf
  obtain ⟨u,hu⟩ := hg.with hc le_rfl
  let A := Ln θ (Yc θ t) ∩ {s | 0 < Xc Real.pi s}
  have hm : ∀ s ∈ A, lm Real.pi s ∈ NCL.strip (st 1 0) (st 1 (0 + 1)) := by
    intro s hs
    have hp : 0 < Xc Real.pi s := hs.2
    obtain ⟨b,c⟩ := abs_lt.mp (lm_im hp)
    constructor <;> norm_num [st] <;> linarith
  have ha := w.onA (show 1 ≤ 1 from le_rfl) 0
  have hv : D.LiftOn A (D.ql z) (fun s => f (lm Real.pi s)) := by
    refine ⟨ha.1.comp ((lm_cont _).mono Set.inter_subset_right) hm, fun s hs => ?_⟩
    rw [ha.2 _ (hm s hs), qe, lm_exp _ (ne_of_X (show 0 < Xc Real.pi s from hs.2)), ql]
  let B := max (Real.exp 0) (Xc θ t) + 1
  have hB : Real.exp 0 < B := by unfold B; linarith [le_max_left (Real.exp 0) (Xc θ t)]
  have htB : Xc θ t < B := by unfold B; linarith [le_max_right (Real.exp 0) (Xc θ t)]
  let s := pt θ B (Yc θ t)
  have hX : Real.exp 0 < Xc θ s := by unfold s; rw [Xc_pt]; exact hB
  have hs : s ∈ A := by
    refine ⟨Yc_pt _ _ _, ?_⟩
    have neg : Real.cos θ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt
      hθ (by linarith)
    have e := congrArg Complex.re (coordinates θ t)
    change 0 < Xc Real.pi s
    simp only [Xc, Real.cos_pi, Real.sin_pi, neg_one_mul,zero_mul,add_zero]
    change 0 < -(B * Real.cos θ - Yc θ t * Real.sin θ)
    change Xc θ t * Real.cos θ - Yc θ t * Real.sin θ = t.re at e
    linarith [mul_lt_mul_of_neg_right htB neg]
  rw [access_eq hf hc hu]
  refine lift_eqE (D := D) ((Ln_convex _ _).inter (half_convex _ _)).isPreconnected
    (fun r hr => hf r hr.1) (hu.lift.mono Set.inter_subset_left) hv hs ?_ t
    ⟨rfl, by simp [Xc,ht]⟩
  rw [hu.right _ hs.1 hX, lm_eq (θ' := Real.pi) (by rw [abs_lt]; constructor <;> linarith)
    ((Real.exp_pos 0).trans hX) (show 0 < Xc Real.pi s from hs.2)]


private lemma local_generation (gen : Factors D p H)
    (hp : D.cod p + D.cod (p⁻¹ * D.c) = Fintype.card σ)
    {g : G} (hg : ∀ y, D.act p y = y → D.act g y = y) : g ∈ H := by
  let q := D.c * p⁻¹
  let y : Fin 1 → G := fun _ => q
  have er : rp y = q := by simp [rp, List.ofFn_succ, y]
  have ep : (rp y)⁻¹ * D.c = p := by rw [er]; unfold q; group
  have hy : D.Len y := by
    have eq : D.cod q = D.cod (p⁻¹ * D.c) := by
      rw [show q = p * (p⁻¹ * D.c) * p⁻¹ by unfold q; group, cod_conj]
    rw [Len, ep, Finset.univ_unique, Finset.sum_singleton]
    exact (congrArg (D.cod p + ·) eq).trans hp
  obtain ⟨P,hP⟩ := B_exists bgSplit (show 1 ≤ 1 from le_rfl) hy
  have fix := (B_fix (show 1 ≤ 1 from le_rfl) hP).1
  rw [ep, mem_fixS] at fix
  have fg := hg P fix
  obtain ⟨b,f,w,roots,lim⟩ := hP
  have Pb : D.P P = b := by
    obtain ⟨Y,e,hY,-⟩ := lims (show 1 ≤ 1 from le_rfl) w lim
    rw [← e,hY]
  have jump : D.lab (show 1 ≤ 1 from le_rfl) y 0 = D.c⁻¹ * p := by
    have per := D.lab_per (show 1 ≤ 1 from le_rfl) y 0
    have one := D.lab_succ (show 1 ≤ 1 from le_rfl) y 0
    change D.lab (show 1 ≤ 1 from le_rfl) y 1 = D.c * D.lab (show 1 ≤ 1 from le_rfl) y 0 * D.c⁻¹ at per
    change D.lab (show 1 ≤ 1 from le_rfl) y 1 = q⁻¹ at one
    have e := per.symm.trans one
    calc
      _ = D.c⁻¹ * (D.c * D.lab le_rfl y 0 * D.c⁻¹) * D.c := by group
      _ = _ := by rw [e]; unfold q; group
  have cut := central_cut w roots jump
  let J := fun v : ((σ → ℂ) × ℂ) × ℂ =>
    base D v.1.2 (v.1.1 + v.2 • (D.act g v.1.1 - v.1.1))
  have cj : Continuous J := by
    have ca := (D.act g).continuous_of_finiteDimensional
    have cx : Continuous (fun v : ((σ → ℂ) × ℂ) × ℂ => v.1.1) :=
      continuous_fst.comp continuous_fst
    have ct : Continuous (fun v : ((σ → ℂ) × ℂ) × ℂ => v.1.2) :=
      continuous_snd.comp continuous_fst
    unfold J base
    exact (D.continuous_P.comp (cx.add (continuous_snd.smul ((ca.comp cx).sub cx)))).add
      (ct.smul continuous_const)
  have small : ∀ᶠ v : (σ → ℂ) × ℂ in 𝓝 (P,0), ∀ s ∈ Metric.closedBall (0:ℂ) 2,
      Cut D p (J (v,s)) := by
    refine (isCompact_closedBall (0:ℂ) 2).eventually_forall_of_forall_eventually
      (P := fun v s => Cut D p (J (v,s))) ?_
    intro s _
    apply (cj.tendsto ((P,0),s)).eventually
    have e : J ((P,0),s) = b := by simp [J,base,fg,Pb]
    rw [e]
    exact cut.near
  have et : Tendsto Complex.exp (NCL.Dat.le (st 1 0) (st 1 (0 + 1))) (𝓝 0) :=
    Complex.tendsto_exp_comap_re_atBot.mono_left inf_le_left
  obtain ⟨R,hR,hsmall⟩ := (le_basis _ _).eventually_iff.mp
    ((lim.prodMk_nhds et).eventually small)
  let u : ℂ := ⟨R-1,Real.pi⟩
  have hu : u ∈ NCL.strip (st 1 0) (st 1 (0 + 1)) ∩ {v | v.re < R} := by
    refine ⟨⟨?_,?_⟩,?_⟩ <;> norm_num [u,st] <;> linarith [Real.pi_pos]
  let s := Complex.exp u
  let x := f u
  have hs : s.re < 0 := by simp [s,u,Complex.exp_re,Real.exp_pos]
  have ht : -(1/2) < Yc north s := by
    simp only [Yc,north,Real.cos_pi_div_two,Real.sin_pi_div_two,zero_mul,one_mul]
    linarith
  have px : D.P x = D.ql b s := (w.onA (show 1 ≤ 1 from le_rfl) 0).2 u hu.1
  have hq : D.ql b s ∈ D.Q := by
    by_contra hn
    have h := roots s hn
    rw [pow_one, mul_eq_zero,sub_eq_zero] at h
    rcases h with h | h <;> rw [h] at hs <;> norm_num at hs
  have hx : D.P x ∈ D.Q := by rwa [px]
  have hbase : base D s x = b := by rw [base,px,ql,sub_add_cancel]
  have hbase' : base D s (D.act g x) = b := by rw [base,P_act]; exact hbase
  obtain ⟨θ,ha⟩ := safe_exists hq ht
  have eq : access D b θ s = x := by
    rw [radial w roots ha hs]
    have e : lm Real.pi s = u := by
      refine log_eq (lm_exp _ (Complex.exp_ne_zero u)) ?_
      have hX : 0 < Xc Real.pi s := by simp [Xc,hs]
      exact (lm_im hX).trans (by linarith [Real.pi_pos])
    rw [e]
  have mark : marked D H s x := by
    refine ⟨θ, by rwa [hbase], 1, H.one_mem, ?_⟩
    rw [act_one,hbase,eq]
  have m := (join_mark gen ht hx (y := D.act g x) (by rwa [P_act])
    (fun a ha => hsmall hu a (mem_closedBall_zero_iff.mpr ha.le))).mp mark
  exact (mark_iff gen (x := D.act g x) (t := s) (θ := θ) (k := g)
    (by rwa [hbase']) (by rwa [hbase']) (by rw [hbase',eq])).mp m

end Lines

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {h : ℕ} {ρ : ℂ} {c : W}

private lemma normalized (hW : IsFinIrr W) (hD : IsDuality W h)
    (hc : IsRegFor W c (Complex.exp (2 * Real.pi * Complex.I / h)))
    {p : W} (hp : (1 - mat p).rank + (1 - mat (p⁻¹ * c)).rank = n)
    {g : W} (hg : ∀ y : Fin n → ℂ, mat p *ᵥ y = y → mat g *ᵥ y = y) :
    g ∈ Subgroup.closure {r : W | IsRefl r ∧ absLe r p} := by
  have := hW.finite
  have := Fintype.ofFinite W
  obtain ⟨D,-,dc,hR⟩ := exists_datum hW hD hc
  apply local_generation (D := D) (p := p)
  · intro l prod len one x hx
    have refl : ∀ u ∈ l, IsRefl u := fun u hu => (cod_rank hR u).symm.trans (one u hu)
    have hl : (l.length : ℕ∞) = rlen p := by
      refine le_antisymm ?_ (rlen_le refl prod)
      rw [len,cod_rank hR]
      exact ComplexParking.Printed.rk_le_rlen hR p
    exact Subgroup.subset_closure ⟨refl x hx, CoxC.below_of_mem refl prod hl hx⟩
  · rw [dc,cod_rank hR,cod_rank hR,Fintype.card_fin]; exact hp
  · intro y hy
    rw [act_apply,hR] at hy ⊢
    exact hg y hy

/-- The length of `c` is `n`. -/
theorem length_c (hW : IsCRG W) (hD : IsDuality W h) (hρ : IsPrimitiveRoot ρ h) (hc : IsRegEl c ρ) : rlen c = n :=
  ((isCox_of_regEl hW hD hρ hc).toCoxC hW).rlen_c hW.toIsFinIrr (duality_pos hW.toIsFinIrr hD)

theorem nc_iff (hW : IsCRG W) (hD : IsDuality W h) (hρ : IsPrimitiveRoot ρ h) (hc : IsRegEl c ρ) (p : W) :
    absLe p c ↔ p ∈ NCpart c := by
  rw [absLe, length_c hW hD hρ hc]; rfl

/-- Lemma A.1, from the order lemma for a regular element. -/
theorem order_lemma (hW : IsCRG W) (hD : IsDuality W h) (hρ : IsPrimitiveRoot ρ h) (hc : IsRegEl c ρ) {p q : W}
    (hp : absLe p c) (hq : absLe q c) :
    ({y : Fin n → ℂ | mat p *ᵥ y = y} = {y | mat q *ᵥ y = y} → p = q) ∧
    (absLe p q ↔ {y : Fin n → ℂ | mat q *ᵥ y = y} ⊆ {y | mat p *ᵥ y = y}) := by
  have H := ((isCox_of_regEl hW hD hρ hc).toCoxC hW).order hW.toIsFinIrr (duality_pos hW.toIsFinIrr hD)
    ((nc_iff hW hD hρ hc p).mp hp) ((nc_iff hW hD hρ hc q).mp hq)
  exact ⟨fun h1 => H.2 fun y => (Set.ext_iff.mp h1 y).symm, H.1⟩

theorem lemma_parabolic_short (hW : IsCRG W) (hD : IsDuality W h) (hρ : IsPrimitiveRoot ρ h) (hc : IsRegEl c ρ) {p : W} (hp : absLe p c) :
    (∀ r : W, IsRefl r → absLe r p → ∀ y : Fin n → ℂ, mat p *ᵥ y = y → mat r *ᵥ y = y) ∧
    (Subgroup.closure {r : W | IsRefl r ∧ absLe r p} : Set W) = {g : W | ∀ y : Fin n → ℂ, mat p *ᵥ y = y → mat g *ᵥ y = y} := by
  have := hW.finite
  have := Fintype.ofFinite W
  have hh := duality_pos hW.toIsFinIrr hD
  have C := (isCox_of_regEl hW hD hρ hc).toCoxC hW
  have nc := (nc_iff hW hD hρ hc p).mp hp
  have first : ∀ r : W, IsRefl r → absLe r p → ∀ y : Fin n → ℂ,
      mat p *ᵥ y = y → mat r *ᵥ y = y := by
    intro r _ hr y hy
    have rc := (nc_iff hW hD hρ hc r).mpr (C.mem_of_below hW.toIsFinIrr hh nc hr)
    exact (order_lemma hW hD hρ hc rc hp).2.mp hr hy
  refine ⟨first, Set.ext fun g => ⟨?_, ?_⟩⟩
  · intro hg
    change g ∈ Subgroup.closure {r : W | IsRefl r ∧ absLe r p} at hg
    intro y hy
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact first x hx.1 hx.2 y hy
    | one => exact one_mulVec y
    | mul a b _ _ ha hb => rw [ComplexParking.mat_mulVec, hb, ha]
    | inv a _ ha => exact mat_inv_mulVec ha
  · intro hg
    change ∀ y : Fin n → ℂ, mat p *ᵥ y = y → mat g *ᵥ y = y at hg
    have ranks := (C.mem_NC hW.toIsFinIrr hh p).mp nc
    rw [CoxC.Rep_cod,CoxC.Rep_cod,Fintype.card_fin] at ranks
    obtain ⟨τ,hτ⟩ := exists_tau hh hρ
    have reg := t_reg τ C.reg
    rw [hτ] at reg
    have mem := normalized (t_fin τ hW.toIsFinIrr) (t_dual τ hD) reg (p := ti τ W p)
      (by rw [← map_inv, ← map_mul, ti_refl, ti_refl]; exact ranks)
      (g := ti τ W g) (fun y hy => by
        have e : y = tv τ (tv τ.symm y) := (tv_symm τ y).symm
        rw [e,ti_act] at hy ⊢
        rw [hg _ (tv_inj τ hy)])
    let H := Subgroup.closure {r : W | IsRefl r ∧ absLe r p}
    have sub : Subgroup.closure {r : tW τ W | IsRefl r ∧ absLe r (ti τ W p)} ≤
        H.map (ti τ W).toMonoidHom := by
      rw [Subgroup.closure_le]
      intro r hr
      obtain ⟨x,rfl⟩ := (ti τ W).surjective r
      have hx : absLe (ti τ W x) (ti τ W p) := hr.2
      rw [absLe, ← map_inv, ← map_mul, ti_rlen, ti_rlen, ti_rlen] at hx
      exact ⟨x, Subgroup.subset_closure ⟨(ti_refl' τ x).mp hr.1,hx⟩,rfl⟩
    obtain ⟨x,hx,he⟩ := sub mem
    have e : x = g := (ti τ W).injective he
    subst x
    exact hx

end
end ShortProofs.SA_2

/-! The statements are the statements of the paper: each theorem has the same type as the theorem for this statement in `Statements.lean` or `Separate.lean`. -/

example : type_of% @StrongParking.lemma_parabolic := @ShortProofs.SA_2.lemma_parabolic_short
