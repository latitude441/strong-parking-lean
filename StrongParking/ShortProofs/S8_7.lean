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
# Theorem 8.8

This file proves Theorem 8.8 by the proof that the paper prints, except for the steps named under THE LEAN PROOF. The statement is the one of `Statements.lean`. The file does not use the other proof of
Theorem 8.8 in the library; it uses library theorems for other statements.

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
Put D = kh + 1, N = D^n, and G = W × C_{kh}, where the generator of C_{kh} acts on V as ω.

The path. Choose a reduced system T_1 of degree D and put T_t = (1 - t) T + t T_1. By Theorem 8.7 reduced systems exist,
and the parameters t for which T_t is a reduced system form a Zariski open subset of ℂ. It contains 1, so its complement
is finite, and it contains an interval (0, a] with a > 0.

The branches. For t in (0, a] the system T_t has exactly N fixed points, all simple, by Theorem 3.1(2). At a simple fixed
point the implicit function theorem gives a local branch of fixed points. The N local branches at a parameter are disjoint
and, because there are N fixed points at each parameter, they are all the fixed points near it. So the fixed points over
(0, a] form a covering of (0, a] with N sheets. The interval is simply connected; matching from a downwards gives
continuous branches v_1, .., v_N on (0, a], and through each fixed point at each parameter there passes exactly one.
Every T_t is equivariant and homogeneous of degree kh + 1 and ω^{kh+1} = ω, so T_t commutes with G. If v_j is a branch
and γ is in G, then γ v_j is a branch. So G permutes the branches.

The limits. Choose disjoint closed balls about the points of V^T; let K be the ball at v. For small t there is no fixed
point of T_t outside the open balls: near 0 the fixed points of T_t stay in a bounded set because T has only the zero 0,
and a limit of fixed points for t -> 0 is a fixed point of T. For small t > 0 the ball K contains exactly mult(v) fixed
points of T_t. This is the conservation of the local multiplicity (Arnold, Gusein-Zade, Varchenko, Singularities of
Differentiable Maps I, Section 5.2, Theorem 1). It can also be seen in this way: the fixed points of T_t near v are at
most mult(v), because dim of the local ring can only go up at t = 0, and the numbers in all balls have the sum
N = Σ mult(v) by Bézout, so equality holds in each ball. For small t a branch is connected and stays in the union of the
disjoint balls, so it stays in one ball. The balls can be as small as we want, so the branch tends to the centre.

The map. Put Φ_a(v_j(a)) = lim_{t -> 0} v_j(t). This is a map from V^{T_a} to V^T. It commutes with G, because G
permutes the branches and acts by continuous maps. The fibre over v has the elements of the branches in the ball at v, so
it has mult(v) >= 1 elements; so Φ_a is surjective. By Theorem 3.1(2) for the reduced system T_a there is a bijection f
from V^{T_a} onto Park_c(k) that commutes with W and carries ω to g. Then Φ = Φ_a ∘ f^{-1} has all the stated
properties.

=== THE LEAN PROOF
`local_chart` is the implicit function theorem, `covering`, `branch_exists` and `branch_unique` give the branches, `near`
gives the balls, `ball_count` and `collision` the count and the limits.
- The conservation of the local multiplicity is not a hypothesis. It is proved in the second way of the text above: the
  bound in one ball by semicontinuity, and equality from the sum of all multiplicities.
- The covering is over (0, a]. The paths are written as functions of min(t, a).

=== FIDELITY
The printed statement:
Let $W$, $k$, $\omega$ and $c$ be as in Theorem 3.1. For every system $T$ of degree $kh+1$ there is a surjective map $\Phi \colon \mathrm{Park}_c(k) \to V^T$ that commutes with $W$ and carries $g$ to the multiplication by $\omega$, such that $|\Phi^{-1}(v)| = \operatorname{mult}(v)$ for every $v \in V^T$.

The Lean statements in words (these are the words of the list in `Statements.lean`, and names of lemmas in them refer to that list):
* theorem_every_short : Let W, h, d, d* and m be as in theorem_generic, k = m + 1, w0 a primitive root of unity of order kh, c in W with an eigenvector for w0^{-k} that no reflection fixes, and T a system of degree kh + 1. Then there is a function Phi that maps LPark(c, k) onto the set of the fixed points of T, with Phi(w a) = w Phi(a) and Phi(g a) = w0 Phi(a) for all a in LPark(c, k) and w in W, and with exactly mult T v parking functions a with Phi(a) = v for each fixed point v.
  It has the type of the theorem theorem_every of the file `Statements.lean`; the last lines of this file check this.

Differences between the Lean statements and the printed statement:
- `mult T v` is the dimension of the local ring at `v` of the equations `T(x) = x`.
- Rgen is the rotation g of Park_c(k), written for the tuples with the product c.
No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
-/

set_option linter.deprecated false

namespace ShortProofs.S8_7

open MvPolynomial Module Matrix
open scoped Topology
open PARKDEGEN
open ComplexParking (mat IsFinIrr IsCRG IsDuality IsRegFor IsEquiv IsGoodMap VT LPark Ract Rgen IsRefl IsDegrees IsCodegrees)

noncomputable section

set_option maxHeartbeats 1600000

private abbrev Pol (n : ℕ) := MvPolynomial (Fin n) ℂ
private abbrev Pt (n : ℕ) := Fin n → ℂ
private abbrev Form (n : ℕ) := Pol n →ₗ[ℂ] ℂ

variable {n : ℕ} {A : Type}

private def SupportedAt (S : Finset A) (x : A → Pt n) (L : Form n) : Prop :=
  ∀ p : Pol n, (∀ a ∈ S, eval (x a) p = 0) → L p = 0

private def center (L : Form n) (y : Pt n) (s : Pol n) : Form n :=
  L.comp (LinearMap.mulLeft ℂ (s - C (eval y s)))

private lemma center_apply (L : Form n) (y : Pt n) (s p : Pol n) :
    center L y s p = L (s * p) - eval y s * L p := by
  change L ((s - C (eval y s)) * p) = _
  rw [sub_mul, map_sub, ← smul_eq_C_mul, map_smul, smul_eq_mul]

private lemma drop_point [DecidableEq A] {a : A} {S : Finset A}
    {x : A → Pt n} {L : Form n} (h : SupportedAt (insert a S) x L) (s : Pol n) :
    SupportedAt S x (center L (x a) s) := by
  intro p hp
  change L ((s - C (eval (x a) s)) * p) = 0
  refine h _ ?_
  intro b hb
  rcases Finset.mem_insert.mp hb with rfl | hb
  · rw [map_mul, map_sub, eval_C, sub_self, zero_mul]
  · rw [map_mul, hp b hb, mul_zero]

private def Converges (U : Ultrafilter ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ z, Filter.Tendsto f U (𝓝 z)

/-- Low monomial tests suffice both for exact vanishing and for convergence.
The predicate is closed under linear combinations with converging coefficients. -/
private lemma low_tests (n : ℕ) (S : Finset A) (U : Ultrafilter ℂ) :
    ∃ E : Finset (Pol n), ∀ (x : ℂ → A → Pt n) (L : ℂ → Form n)
      (P : (ℂ → ℂ) → Prop),
      P (fun _ => 0) →
      (∀ f g, P f → P g → P (fun t => f t + g t)) →
      (∀ f g, P f → P g → P (fun t => f t - g t)) →
      (∀ f g, Converges U f → P g → P (fun t => f t * g t)) →
      (∀ a i, Converges U (fun t => x t a i)) →
      (∀ t, SupportedAt S (x t) (L t)) →
      (∀ p ∈ E, P (fun t => L t p)) → ∀ p, P (fun t => L t p) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨∅, fun x L P hz _ _ _ _ hs _ p => ?_⟩
    have e : (fun t => L t p) = fun _ => 0 := funext fun t => hs t p (by simp)
    rw [e]
    exact hz
  | insert a S _ ih =>
    obtain ⟨E, hE⟩ := ih
    let B := (Finset.univ : Finset (Fin n)).biUnion fun i =>
      E.image fun p => (X i : Pol n) * p
    refine ⟨insert 1 (E ∪ B), ?_⟩
    intro x L P hz ha hs hm hx hL hlow
    have hd (i : Fin n) (p : Pol n) :
        P (fun t => center (L t) (x t a) (X i) p) := by
      refine hE x (fun t => center (L t) (x t a) (X i)) P hz ha hs hm hx
        (fun t => drop_point (hL t) _) ?_ p
      intro q hq
      simp only [center_apply, eval_X]
      refine hs _ _ (hlow (X i * q) (Finset.mem_insert_of_mem (Finset.mem_union_right E ?_)))
        (hm _ _ (hx a i) (hlow q (Finset.mem_insert_of_mem (Finset.mem_union_left B hq))))
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨q, hq, rfl⟩⟩
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      have e : (fun t => L t (C c)) = fun t => c * L t 1 := by
        funext t
        rw [← smul_eq_mul, ← map_smul, smul_eq_C_mul, mul_one]
      rw [e]
      exact hm _ _ ⟨c, tendsto_const_nhds⟩ (hlow _ (Finset.mem_insert_self _ _))
    | add p q hp hq =>
      simp only [map_add]
      exact ha _ _ hp hq
    | mul_X p i hp =>
      have e : (fun t => L t (p * X i)) =
          fun t => center (L t) (x t a) (X i) p + x t a i * L t p := by
        funext t
        rw [center_apply, eval_X, sub_add_cancel, mul_comm p]
      rw [e]
      exact ha _ _ (hd i p) (hm _ _ (hx a i) hp)

/-- The moving product ideal specializes to the power of the point ideal.
Here we need only the product with the same polynomial in every factor. -/
private lemma power_limit (U : Ultrafilter ℂ) {v : Pt n} {x : ℂ → A → Pt n}
    (hx : ∀ a, Filter.Tendsto (fun t => x t a) U (𝓝 v))
    (s : Pol n) (S : Finset A) (L : ℂ → Form n)
    (hs : ∀ t, SupportedAt S (x t) (L t))
    (hc : ∀ p, Converges U (fun t => L t p)) (p : Pol n) :
    Filter.Tendsto (fun t => L t ((s - C (eval v s)) ^ S.card * p)) U (𝓝 0) := by
  classical
  induction S using Finset.induction_on generalizing L with
  | empty =>
    exact tendsto_const_nhds.congr fun t => (hs t _ (by simp)).symm
  | insert a S ha ih =>
    have he : Filter.Tendsto (fun t => eval (x t a) s) U (𝓝 (eval v s)) :=
      ((MvPolynomial.continuous_eval s).tendsto _).comp (hx a)
    let K := fun t => center (L t) (x t a) s
    have hk (q : Pol n) : Converges U (fun t => K t q) := by
      obtain ⟨z, hz⟩ := hc (s * q)
      obtain ⟨w, hw⟩ := hc q
      exact ⟨z - eval v s * w, (hz.sub (he.mul hw)).congr fun t =>
        (center_apply (L t) (x t a) s q).symm⟩
    have hi := ih K (fun t => drop_point (hs t) s) hk
    let q := (s - C (eval v s)) ^ S.card * p
    obtain ⟨w, hw⟩ := hc q
    have hd : Filter.Tendsto (fun t => eval (x t a) s - eval v s) U (𝓝 0) := by
      simpa only [sub_self] using he.sub (tendsto_const_nhds (x := eval v s))
    have ht := hi.add (hd.mul hw)
    rw [zero_mul, zero_add] at ht
    rw [Finset.card_insert_of_notMem ha, pow_succ', mul_assoc]
    refine ht.congr fun t => ?_
    change center (L t) (x t a) s q + (eval (x t a) s - eval v s) * L t q =
      L t ((s - C (eval v s)) * q)
    rw [center_apply, sub_mul, sub_mul, map_sub, ← smul_eq_C_mul, map_smul, smul_eq_mul]
    ring

/-- The evaluation matrix has independent rows by interpolation. -/
private lemma null_form [Fintype A] {d : ℕ} (b : Fin d → Pol n)
    (hd : d < Fintype.card A) (x : A → Pt n) (hx : Function.Injective x) :
    ∃ L : Form n, SupportedAt Finset.univ x L ∧ (∀ k, L (b k) = 0) ∧ ∃ p, L p ≠ 0 := by
  classical
  let M : (A → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun c k => ∑ a, c a * eval (x a) (b k)
      map_add' := by
        intro c e
        funext k
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro z c
        funext k
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc] }
  have hM : ¬ Function.Injective M := by
    intro h
    have hle := LinearMap.finrank_le_finrank_of_injective h
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fin_fun] at hle
    exact hd.not_ge hle
  rw [injective_iff_map_eq_zero] at hM
  push Not at hM
  obtain ⟨c, hc, hn⟩ := hM
  let L : Form n :=
    { toFun := fun p => ∑ a, c a * eval (x a) p
      map_add' := by
        intro p q
        simp only [map_add, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro z p
        simp only [RingHom.id_apply, smul_eval, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _ }
  have he (p : Pol n) : L p = ∑ a, c a * eval (x a) p := rfl
  refine ⟨L, ?_, fun k => (he _).trans (congrFun hc k), ?_⟩
  · intro p hp
    rw [he]
    exact Finset.sum_eq_zero fun a ha => by rw [hp a ha, mul_zero]
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hn
  have sep (u : A) : ∃ g : Pol n, u ≠ a → eval (x a) g ≠ 0 ∧ eval (x u) g = 0 := by
    by_cases hu : u = a
    · exact ⟨0, fun h => absurd hu h⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (show x a ≠ x u from fun e => hu (hx e).symm)
    exact ⟨X i - C (x u i), fun _ => ⟨by simpa [sub_eq_zero] using hi, by simp⟩⟩
  choose g hg using sep
  let p := ∏ u ∈ Finset.univ.erase a, g u
  refine ⟨p, ?_⟩
  rw [he, Finset.sum_eq_single a]
  · apply mul_ne_zero ha
    dsimp only [p]
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun u hu => (hg u (Finset.ne_of_mem_erase hu)).1
  · intro u _ hu
    dsimp only [p]
    have hz : ∏ i ∈ Finset.univ.erase a, eval (x u) (g i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩) (hg u hu).2
    rw [map_prod, hz, mul_zero]
  · exact fun h => absurd (Finset.mem_univ a) h

/-- Specialize the evaluation relations by keeping their restriction to the
low monomials on the unit sphere. -/
private lemma specialize_forms [Fintype A] {d : ℕ} (b : Fin d → Pol n)
    (hd : d < Fintype.card A) (U : Ultrafilter ℂ) (x : ℂ → A → Pt n)
    (hi : ∀ᶠ t in (U : Filter ℂ), Function.Injective (x t))
    {v : Pt n} (hx : ∀ a, Filter.Tendsto (fun t => x t a) U (𝓝 v)) :
    ∃ (L : ℂ → Form n) (l : Form n), (∀ t, SupportedAt Finset.univ (x t) (L t)) ∧
      (∀ p, Filter.Tendsto (fun t => L t p) U (𝓝 (l p))) ∧
      (∀ k, l (b k) = 0) ∧ l ≠ 0 := by
  classical
  obtain ⟨E, hE⟩ := low_tests n (Finset.univ : Finset A) U
  let res : Form n → (↥E → ℂ) := fun L p => L p.1
  have htest (t : ℂ) (L : Form n) (hs : SupportedAt Finset.univ (x t) L)
      (hn : ∃ p, L p ≠ 0) : res L ≠ 0 := by
    intro h
    obtain ⟨p, hp⟩ := hn
    have hz := hE (fun _ => x t) (fun _ => L) (fun f => ∀ u, f u = 0)
      (fun _ => rfl)
      (fun f g hf hg u => by
        change f u + g u = 0
        rw [hf u, hg u, add_zero])
      (fun f g hf hg u => by
        change f u - g u = 0
        rw [hf u, hg u, sub_zero])
      (fun f g _ hg u => by
        change f u * g u = 0
        rw [hg u, mul_zero])
      (fun a i => ⟨_, tendsto_const_nhds⟩) (fun _ => hs)
      (fun q hq _ => congrFun h ⟨q, hq⟩) p 0
    exact hp hz
  have hex (t : ℂ) : ∃ L : Form n, SupportedAt Finset.univ (x t) L ∧
      (∀ k, L (b k) = 0) ∧ (Function.Injective (x t) → ‖res L‖ = 1) := by
    by_cases ht : Function.Injective (x t)
    · obtain ⟨M, hs, hk, hn⟩ := null_form b hd (x t) ht
      have hpos := norm_pos_iff.mpr (htest t M hs hn)
      let z := (‖res M‖ : ℂ)⁻¹
      refine ⟨z • M, fun p hp => ?_, fun k => ?_, fun _ => ?_⟩
      · rw [LinearMap.smul_apply, hs p hp, smul_zero]
      · rw [LinearMap.smul_apply, hk, smul_zero]
      · change ‖z • res M‖ = 1
        dsimp only [z]
        rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
          inv_mul_cancel₀ hpos.ne']
    · exact ⟨0, fun _ _ => rfl, fun _ => rfl, fun h => absurd h ht⟩
  choose L hL using hex
  have hunit : ∀ᶠ t in (U : Filter ℂ), res (L t) ∈ Metric.sphere (0 : ↥E → ℂ) 1 :=
    hi.mono fun t ht => mem_sphere_zero_iff_norm.mpr ((hL t).2.2 ht)
  obtain ⟨y, hy, hlim⟩ := (isCompact_sphere (0 : ↥E → ℂ) 1).ultrafilter_le_nhds
    (U.map fun t => res (L t)) (Filter.le_principal_iff.mpr hunit)
  have hres : Filter.Tendsto (fun t => res (L t)) U (𝓝 y) := hlim
  have hc : ∀ p, Converges U (fun t => L t p) := by
    refine hE x L (Converges U) ⟨0, tendsto_const_nhds⟩ ?_ ?_ ?_ ?_
      (fun t => (hL t).1) ?_
    · rintro f g ⟨z, hz⟩ ⟨w, hw⟩
      exact ⟨_, hz.add hw⟩
    · rintro f g ⟨z, hz⟩ ⟨w, hw⟩
      exact ⟨_, hz.sub hw⟩
    · rintro f g ⟨z, hz⟩ ⟨w, hw⟩
      exact ⟨_, hz.mul hw⟩
    · exact fun a i => ⟨v i, (tendsto_pi_nhds.mp (hx a)) i⟩
    · exact fun p hp => ⟨y ⟨p, hp⟩, (tendsto_pi_nhds.mp hres) ⟨p, hp⟩⟩
  unfold Converges at hc
  choose l hl using hc
  let φ : Form n :=
    { toFun := l
      map_add' := fun p q => tendsto_nhds_unique (hl (p + q))
        (((hl p).add (hl q)).congr fun t => (map_add (L t) p q).symm)
      map_smul' := fun z p => by
        change l (z • p) = z * l p
        exact tendsto_nhds_unique (hl (z • p))
          (((hl p).const_mul z).congr fun t => (map_smul (L t) z p).symm) }
  refine ⟨L, φ, fun t => (hL t).1, hl, fun k => ?_, ?_⟩
  · exact tendsto_nhds_unique (hl (b k))
      (tendsto_const_nhds.congr fun t => ((hL t).2.1 k).symm)
  · intro h
    have e : y = 0 := by
      funext p
      have eq : y p = φ p.1 :=
        tendsto_nhds_unique ((tendsto_pi_nhds.mp hres) p) (hl p.1)
      simpa only [h, LinearMap.zero_apply, Pi.zero_apply] using eq
    rw [e] at hy
    simp at hy

private lemma local_bound [Fintype A] (T T' : Fin n → Pol n)
    [Module.Finite ℂ (Pol n ⧸ PARKSTRONG.pideal T)] (v : Pt n)
    (U : Ultrafilter ℂ) (hU : Filter.Tendsto (fun t : ℂ => t) U (𝓝 0))
    (x : ℂ → A → Pt n)
    (hf : ∀ᶠ t in (U : Filter ℂ), Function.Injective (x t) ∧
      ∀ a i, eval (x t a) (T i) + t * (eval (x t a) (T' i) - eval (x t a) (T i)) = x t a i)
    (hx : ∀ a, Filter.Tendsto (fun t => x t a) U (𝓝 v)) :
    Fintype.card A ≤ mult T v := by
  classical
  have : IsArtinianRing (Pol n ⧸ PARKSTRONG.pideal T) := IsArtinianRing.of_finite ℂ _
  let π := (IsScalarTower.toAlgHom ℂ (Pol n ⧸ PARKSTRONG.pideal T)
    (Localization (denom T v))).toLinearMap
  have hπ : Function.Surjective π :=
    IsArtinianRing.localization_surjective (denom T v) (Localization (denom T v))
  have : Module.Finite ℂ (Localization (denom T v)) := Module.Finite.of_surjective π hπ
  let B := Module.finBasis ℂ (Localization (denom T v))
  have hsur : Function.Surjective (cl T v) := cl_surj
  choose b hb using fun k => hsur (B k)
  by_contra! hd
  obtain ⟨L, l, hs, hl, hk, hn⟩ := specialize_forms b hd U x (hf.mono fun _ h => h.1) hx
  -- Every fixed polynomial multiplier is allowed in the limiting equations.
  have hI (p : Pol n) (hp : p ∈ PARKSTRONG.pideal T) : l p = 0 := by
    unfold PARKSTRONG.pideal at hp
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    let q := c i * (T i - T' i)
    have he : ∀ᶠ t in (U : Filter ℂ), L t (c i * (T i - X i)) = t * L t q := by
      refine hf.mono fun t ht => ?_
      change L t (c i * (T i - X i)) = t • L t q
      rw [← map_smul, ← sub_eq_zero, ← map_sub]
      refine hs t _ ?_
      intro a _
      dsimp only [q]
      rw [map_sub, map_mul, map_sub, eval_X, smul_eval, map_mul, map_sub, ← ht.2 a i]
      ring
    have hzero := hU.mul (hl q)
    rw [zero_mul] at hzero
    exact tendsto_nhds_unique ((hl _).congr' he) hzero
  -- Modulo the centered powers, multiplication by s with s(v) ≠ 0
  -- can be cancelled, one power at a time.
  have hker (p : Pol n) (hp : cl T v p = 0) : l p = 0 := by
    obtain ⟨s, hs0, hsp⟩ := cl_eq_zero.mp hp
    let u := s - C (eval v s)
    have hpow : l (u ^ (Finset.univ : Finset A).card * p) = 0 :=
      tendsto_nhds_unique (hl _) (power_limit U hx s Finset.univ L hs
        (fun q => ⟨_, hl q⟩) p)
    have descend (j : ℕ) : l (u ^ j * p) = 0 → l p = 0 := by
      induction j with
      | zero => simp
      | succ j ih =>
        intro hj
        apply ih
        have he : l (s * (u ^ j * p)) = 0 := by
          apply hI
          rw [mul_left_comm]
          exact Ideal.mul_mem_left _ _ hsp
        rw [pow_succ', mul_assoc, show u = s - C (eval v s) from rfl,
          sub_mul, map_sub, ← smul_eq_C_mul, map_smul, smul_eq_mul] at hj
        have he' : eval v s * l (u ^ j * p) = 0 := (sub_eq_zero.mp hj).symm.trans he
        exact (mul_eq_zero.mp he').resolve_left hs0
    exact descend _ hpow
  apply hn
  apply LinearMap.ext
  intro p
  let r := ∑ k, B.repr (cl T v p) k • b k
  have hr : cl T v (p - r) = 0 := by
    simp only [r, map_sub, map_sum, map_smul, hb, B.sum_repr, sub_self]
  have he := hker _ hr
  rw [map_sub, sub_eq_zero] at he
  change l p = 0
  rw [he]
  simp only [r, map_sum, map_smul, hk, smul_zero, Finset.sum_const_zero]


/-! ### The path of systems and its branches -/

/-- The equation of the fixed points of `T_t = (1 - t) T + t T'`. -/
private def F (T T' : Fin n → Pol n) (p : ℝ × Pt n) : Pt n := fun i =>
  eval p.2 (T i) + (p.1 : ℂ) * (eval p.2 (T' i) - eval p.2 (T i)) - p.2 i

/-- The fixed points at the parameter `t`. -/
private def Z (T T' : Fin n → Pol n) (t : ℝ) : Set (Pt n) := {x | F T T' (t, x) = 0}

private lemma Z_eq (T T' : Fin n → Pol n) (t : ℝ) : Z T T' t = VT (T + (t : ℂ) • (T' - T)) := by
  rw [line_VT]
  ext x
  simp only [Z, F, Set.mem_setOf_eq, funext_iff, Pi.zero_apply, sub_eq_zero]

private lemma Z_zero (T T' : Fin n → Pol n) : Z T T' 0 = VT T := by
  rw [Z_eq, Complex.ofReal_zero, zero_smul, add_zero]

private lemma F_cont (T T' : Fin n → Pol n) : Continuous (F T T') := by
  refine continuous_pi fun i => ?_
  have h (p : Pol n) : Continuous fun q : ℝ × Pt n => eval q.2 p :=
    (MvPolynomial.continuous_eval p).comp continuous_snd
  have h' : Continuous fun q : ℝ × Pt n => (q.1 : ℂ) := Complex.continuous_ofReal.comp continuous_fst
  exact ((h (T i)).add (h'.mul ((h (T' i)).sub (h (T i))))).sub ((continuous_apply i).comp continuous_snd)

/-- The interval `(0, a]` has only simple fixed points, which stay bounded up to `0`. -/
private structure Path (T T' : Fin n → Pol n) (a : ℝ) : Prop where
  pos : 0 < a
  simple : ∀ t ∈ Set.Ioc 0 a, ∀ x ∈ Z T T' t,
    (Matrix.of fun i j => eval x (pderiv j ((T + (t : ℂ) • (T' - T)) i - X i))).det ≠ 0
  bounded : ∃ R : ℝ, ∀ t ∈ Set.Icc 0 a, ∀ x ∈ Z T T' t, ‖x‖ ≤ R

private lemma diff_eval (p : Pol n) (x : Pt n) :
    HasStrictFDerivAt (fun y : Pt n => eval y p)
      ((∑ s, eval x (pderiv s p) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) s).restrictScalars ℝ) x :=
  (NCL.hasStrictFDerivAt_eval p x).restrictScalars ℝ

/-- The implicit function theorem: `(t, x) ↦ (t, F(t, x))` is a local homeomorphism at a simple
fixed point. -/
private lemma local_chart {T T' : Fin n → Pol n} {t : ℝ} {x : Pt n}
    (hs : (Matrix.of fun i j => eval x (pderiv j ((T + (t : ℂ) • (T' - T)) i - X i))).det ≠ 0) :
    ∃ φ : OpenPartialHomeomorph (ℝ × Pt n) (ℝ × Pt n), (t, x) ∈ φ.source ∧
      ∀ p, φ p = (p.1, F T T' p) := by
  let Φ : ℝ × Pt n → ℝ × Pt n := fun p => (p.1, F T T' p)
  obtain ⟨L, hL⟩ : ∃ L : ℝ × Pt n →L[ℝ] ℝ × Pt n, HasStrictFDerivAt Φ L (t, x) := by
    have hsnd : HasStrictFDerivAt (fun p : ℝ × Pt n => p.2) (ContinuousLinearMap.snd ℝ ℝ (Pt n)) (t, x) :=
      hasStrictFDerivAt_snd
    have hfst : HasStrictFDerivAt (fun p : ℝ × Pt n => p.1) (ContinuousLinearMap.fst ℝ ℝ (Pt n)) (t, x) :=
      hasStrictFDerivAt_fst
    have h (p : Pol n) := HasStrictFDerivAt.comp (t, x) (g := fun y : Pt n => eval y p)
      (f := fun q : ℝ × Pt n => q.2) (diff_eval p x) hsnd
    have h' := HasStrictFDerivAt.comp (t, x) (g := fun s : ℝ => (s : ℂ)) (f := fun q : ℝ × Pt n => q.1)
      Complex.ofRealCLM.hasStrictFDerivAt hfst
    have hc (i : Fin n) := HasStrictFDerivAt.comp (t, x) (g := fun y : Pt n => y i)
      (f := fun q : ℝ × Pt n => q.2) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) i).hasStrictFDerivAt hsnd
    exact ⟨_, hfst.prodMk (hasStrictFDerivAt_pi.mpr fun i =>
      ((h (T i)).add (h'.mul ((h (T' i)).sub (h (T i))))).sub (hc i))⟩
  -- the differential is injective, because the fixed point is simple
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨τ, u⟩ h
    have h1 : τ = 0 := by
      have e : HasFDerivAt (fun p : ℝ × Pt n => p.1) ((ContinuousLinearMap.fst ℝ ℝ (Pt n)).comp L) (t, x) :=
        HasFDerivAt.comp (t, x) (f := Φ) (g := fun p : ℝ × Pt n => p.1)
          (ContinuousLinearMap.fst ℝ ℝ (Pt n)).hasFDerivAt hL.hasFDerivAt
      have e' := e.unique hasFDerivAt_fst
      have := DFunLike.congr_fun e' (τ, u)
      simpa [h] using this.symm
    subst h1
    have hx : HasFDerivAt (fun y : Pt n => (t, y)) (ContinuousLinearMap.inr ℝ ℝ (Pt n)) x :=
      hasFDerivAt_prodMk_right t x
    have e : HasFDerivAt (fun y : Pt n => F T T' (t, y))
        ((ContinuousLinearMap.snd ℝ ℝ (Pt n)).comp (L.comp (ContinuousLinearMap.inr ℝ ℝ (Pt n)))) x :=
      (ContinuousLinearMap.snd ℝ ℝ (Pt n)).hasFDerivAt.comp x (hL.hasFDerivAt.comp x hx)
    have e2 : ∀ i, HasFDerivAt (fun y : Pt n => F T T' (t, y) i)
        ((∑ s, eval x (pderiv s ((T + (t : ℂ) • (T' - T)) i - X i)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) s).restrictScalars ℝ) x := fun i => by
      refine (diff_eval ((T + (t : ℂ) • (T' - T)) i - X i) x).hasFDerivAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => ?_)
      simp only [F, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, map_sub, map_add, smul_eval, eval_X]
    have hM : (Matrix.of fun i j => eval x (pderiv j ((T + (t : ℂ) • (T' - T)) i - X i))) *ᵥ u = 0 := by
      funext i
      have e3 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) i).hasFDerivAt.comp x e).unique (e2 i)
      have e4 := DFunLike.congr_fun e3 u
      have e5 : (L (0, u)).2 i = 0 := by rw [h]; rfl
      have e6 : (0 : ℂ) = ∑ s, eval x (pderiv s ((T + (t : ℂ) • (T' - T)) i - X i)) * u s := by
        rw [← e5]
        simpa [ContinuousLinearMap.sum_apply] using e4
      exact e6.symm
    have : u = 0 := by
      by_contra hu
      exact hs (Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hu, hM⟩)
    rw [this]
    rfl
  let E := (LinearEquiv.ofInjectiveEndo (L : ℝ × Pt n →ₗ[ℝ] ℝ × Pt n) hinj).toContinuousLinearEquiv
  have hE : HasStrictFDerivAt Φ (E : ℝ × Pt n →L[ℝ] ℝ × Pt n) (t, x) := hL.congr_fderiv (by ext v <;> rfl)
  exact ⟨hE.toOpenPartialHomeomorph Φ, hE.mem_toOpenPartialHomeomorph_source, fun p => rfl⟩

section Branches

variable {T T' : Fin n → Pol n} {a : ℝ}

/-- All fixed points over the closed interval `[0, a]`. -/
private def Tot (T T' : Fin n → Pol n) (a : ℝ) : Set (ℝ × Pt n) := {p | p.1 ∈ Set.Icc 0 a ∧ F T T' p = 0}

private lemma tot_compact (P : Path T T' a) : IsCompact (Tot T T' a) := by
  obtain ⟨R, hR⟩ := P.bounded
  refine ((isCompact_Icc (a := 0) (b := a)).prod (isCompact_closedBall (0 : Pt n) R)).of_isClosed_subset
    (((isClosed_Icc (a := 0) (b := a)).preimage continuous_fst).inter (isClosed_singleton.preimage (F_cont T T'))) ?_
  exact fun p hp => ⟨hp.1, mem_closedBall_zero_iff.mpr (hR p.1 hp.1 p.2 hp.2)⟩

private def base (T T' : Fin n → Pol n) (a : ℝ) (e : Tot T T' a) : Set.Icc (0 : ℝ) a := ⟨e.1.1, e.2.1⟩

/-- Over `(0, a]` the fixed points form a covering. -/
private lemma covering (P : Path T T' a) : IsCoveringMapOn (base T T' a) {t | 0 < t.1} := by
  classical
  have : CompactSpace (Tot T T' a) := isCompact_iff_compactSpace.mp (tot_compact P)
  have hb : Continuous (base T T' a) := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  refine IsCoveringMapOn.of_isLocalHomeomorphOn hb fun e he => ?_
  obtain ⟨φ, hφ, eφ⟩ := local_chart (P.simple e.1.1 ⟨he, e.2.1.2⟩ e.1.2 e.2.2)
  have inv {t : ℝ} (ht : (t, (0 : Pt n)) ∈ φ.target) :
      (φ.symm (t, 0)).1 = t ∧ F T T' (φ.symm (t, 0)) = 0 := by
    have h := φ.right_inv ht
    rw [eφ] at h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have pair (e : Tot T T' a) : φ e.1 = (e.1.1, 0) := by rw [eφ, e.2.2]
  have cp : Continuous fun t : Set.Icc (0 : ℝ) a => ((t.1, 0) : ℝ × Pt n) := by fun_prop
  let ψ : OpenPartialHomeomorph (Tot T T' a) (Set.Icc (0 : ℝ) a) :=
    { toFun := base T T' a
      invFun := fun t => if h : (t.1, (0 : Pt n)) ∈ φ.target then
        ⟨φ.symm (t.1, 0), by rw [(inv h).1]; exact t.2, (inv h).2⟩ else e
      source := {e | e.1 ∈ φ.source}
      target := {t | (t.1, (0 : Pt n)) ∈ φ.target}
      map_source' := fun e' he' => by
        change (e'.1.1, (0 : Pt n)) ∈ φ.target
        rw [← pair]
        exact φ.map_source he'
      map_target' := fun t ht => by
        have ht' : (t.1, (0 : Pt n)) ∈ φ.target := ht
        simp only [Set.mem_setOf_eq, dite_eq_left ht']
        exact φ.map_target ht'
      left_inv' := fun e' he' => by
        have ht' : ((base T T' a e').1, (0 : Pt n)) ∈ φ.target := by
          change (e'.1.1, (0 : Pt n)) ∈ φ.target
          rw [← pair]
          exact φ.map_source he'
        simp only [dite_eq_left ht']
        apply Subtype.ext
        change φ.symm (e'.1.1, 0) = e'.1
        rw [← pair]
        exact φ.left_inv he'
      right_inv' := fun t ht => by
        have ht' : (t.1, (0 : Pt n)) ∈ φ.target := ht
        simp only [dite_eq_left ht']
        exact Subtype.ext (inv ht').1
      open_source := φ.open_source.preimage continuous_subtype_val
      open_target := φ.open_target.preimage cp
      continuousOn_toFun := hb.continuousOn
      continuousOn_invFun := by
        rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
        refine (φ.continuousOn_symm.comp cp.continuousOn fun t ht => ht).congr fun t ht => ?_
        have ht' : (t.1, (0 : Pt n)) ∈ φ.target := ht
        simp only [Function.comp_apply, dite_eq_left ht'] }
  exact ⟨ψ, hφ, rfl⟩

/-- A continuous branch of fixed points on `(0, a]`. -/
private def IsBranch (T T' : Fin n → Pol n) (a : ℝ) (β : ℝ → Pt n) : Prop :=
  ContinuousOn β (Set.Ioc 0 a) ∧ ∀ t ∈ Set.Ioc 0 a, β t ∈ Z T T' t

private def clip (h : 0 < a) (t : Set.Ioi (0 : ℝ)) : Set.Icc (0 : ℝ) a :=
  ⟨min t.1 a, le_min t.2.le h.le, min_le_right _ _⟩

private lemma lift_unique (P : Path T T' a) {t₀ : ℝ} (ht : t₀ ∈ Set.Ioc 0 a) {x : Pt n} (hx : x ∈ Z T T' t₀) :
    ∃! G : C(Set.Ioi (0 : ℝ), Tot T T' a), G ⟨t₀, ht.1⟩ = ⟨(t₀, x), ⟨ht.1.le, ht.2⟩, hx⟩ ∧
      base T T' a ∘ G = clip P.pos := by
  have : LocallyPathConnectedSpace (Set.Ioi (0 : ℝ)) := isOpen_Ioi.locallyPathConnectedSpace
  have : ContractibleSpace (Set.Ioi (0 : ℝ)) := (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, Set.mem_Ioi.mpr one_pos⟩
  have hc : Continuous (clip (a := a) P.pos) :=
    (continuous_subtype_val.min continuous_const).subtype_mk _
  refine (covering P).existsUnique_continuousMap_lifts ⟨clip P.pos, hc⟩ ?_ fun t => lt_min t.2 P.pos
  apply Subtype.ext
  change t₀ = min t₀ a
  rw [min_eq_left ht.2]

/-- Through each fixed point over `(0, a]` there is a continuous branch. -/
private lemma branch_exists (P : Path T T' a) {t₀ : ℝ} (ht : t₀ ∈ Set.Ioc 0 a) {x : Pt n}
    (hx : x ∈ Z T T' t₀) : ∃ β, IsBranch T T' a β ∧ β t₀ = x := by
  classical
  obtain ⟨G, ⟨h0, hG⟩, -⟩ := lift_unique P ht hx
  have hv (t : ℝ) (h : t ∈ Set.Ioc 0 a) : (G ⟨t, h.1⟩).1.1 = t := by
    have := congrArg Subtype.val (congrFun hG ⟨t, h.1⟩)
    change (G ⟨t, h.1⟩).1.1 = min t a at this
    rwa [min_eq_left h.2] at this
  refine ⟨fun t => if h : 0 < t then (G ⟨t, h⟩).1.2 else 0, ⟨?_, fun t h => ?_⟩, ?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    have : Continuous fun t : Set.Ioc (0 : ℝ) a => (G ⟨t.1, t.2.1⟩).1.2 :=
      continuous_snd.comp (continuous_subtype_val.comp
        (G.continuous.comp (continuous_subtype_val.subtype_mk fun t : Set.Ioc (0 : ℝ) a => t.2.1)))
    refine this.congr fun t => ?_
    simp only [Set.restrict_apply, dite_eq_left t.2.1]
  · simp only [dite_eq_left h.1]
    change F T T' (t, _) = 0
    have e := (G ⟨t, h.1⟩).2.2
    rwa [show (G ⟨t, h.1⟩).1 = (t, (G ⟨t, h.1⟩).1.2) from Prod.ext (hv t h) rfl] at e
  · simp only [dite_eq_left ht.1, h0]

/-- Two branches that agree at one parameter agree on the interval. -/
private lemma branch_unique (P : Path T T' a) {β γ : ℝ → Pt n} (hβ : IsBranch T T' a β)
    (hγ : IsBranch T T' a γ) {t₀ : ℝ} (ht : t₀ ∈ Set.Ioc 0 a) (h : β t₀ = γ t₀) :
    ∀ t ∈ Set.Ioc 0 a, β t = γ t := by
  have hc : Continuous (fun t : Set.Ioi (0 : ℝ) => min t.1 a) := continuous_subtype_val.min continuous_const
  have hm (t : Set.Ioi (0 : ℝ)) : min t.1 a ∈ Set.Ioc 0 a := ⟨lt_min t.2 P.pos, min_le_right _ _⟩
  let G (β : ℝ → Pt n) (hβ : IsBranch T T' a β) : C(Set.Ioi (0 : ℝ), Tot T T' a) :=
    ⟨fun t => ⟨(min t.1 a, β (min t.1 a)), ⟨(hm t).1.le, (hm t).2⟩, hβ.2 _ (hm t)⟩,
      (hc.prodMk (hβ.1.comp_continuous hc hm)).subtype_mk _⟩
  obtain ⟨_, _, hu⟩ := lift_unique P ht (hβ.2 t₀ ht)
  have e₁ := hu (G β hβ) ⟨Subtype.ext (by simp only [G, ContinuousMap.coe_mk, min_eq_left ht.2]), rfl⟩
  have e₂ := hu (G γ hγ) ⟨Subtype.ext (by simp only [G, ContinuousMap.coe_mk, min_eq_left ht.2, h]), rfl⟩
  intro t hs
  have e := congrArg (fun H : C(Set.Ioi (0 : ℝ), Tot T T' a) => (H ⟨t, hs.1⟩).1.2) (e₁.trans e₂.symm)
  simpa only [G, ContinuousMap.coe_mk, min_eq_left hs.2] using e

/-! ### The balls at the fixed points of `T` -/

/-- For small parameters all fixed points are in the balls at the fixed points of `T`. -/
private lemma near (P : Path T T' a) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ δ ≤ a ∧ ∀ t ∈ Set.Ioo 0 δ, ∀ x ∈ Z T T' t, ∃ v ∈ VT T, dist x v < ε := by
  let K := Tot T T' a ∩ {p | ∀ v ∈ VT T, ε ≤ dist p.2 v}
  have hK : IsCompact K := by
    refine (tot_compact P).inter_right ?_
    rw [Set.setOf_forall]
    refine isClosed_iInter fun v => ?_
    rw [Set.setOf_forall]
    exact isClosed_iInter fun _ => isClosed_le continuous_const (continuous_snd.dist continuous_const)
  have key (δ : ℝ) (ha : δ ≤ a) (h : ∀ p ∈ K, δ ≤ p.1) :
      ∀ t ∈ Set.Ioo 0 δ, ∀ x ∈ Z T T' t, ∃ v ∈ VT T, dist x v < ε := by
    intro t ht x hx
    by_contra! hn
    exact (h (t, x) ⟨⟨⟨ht.1.le, ht.2.le.trans ha⟩, hx⟩, hn⟩).not_gt ht.2
  rcases K.eq_empty_or_nonempty with he | hne
  · exact ⟨a, P.pos, le_rfl, key a le_rfl fun p hp => by rw [he] at hp; exact hp.elim⟩
  · obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne continuous_fst.continuousOn
    refine ⟨p.1, lt_of_le_of_ne hp.1.1.1 fun h0 => ?_, hp.1.1.2, key _ hp.1.1.2 fun q hq => hmin hq⟩
    have hz : p.2 ∈ VT T := by
      rw [← Z_zero T T']
      change F T T' (0, p.2) = 0
      rw [h0]
      exact hp.1.2
    have := hp.2 p.2 hz
    rw [dist_self] at this
    exact this.not_gt hε

/-- For small parameters the ball at `v` holds at most `mult(v)` fixed points. -/
private lemma ball_count [Module.Finite ℂ (Pol n ⧸ PARKSTRONG.pideal T)] {v : Pt n} {ε : ℝ}
    (hv : ∀ w ∈ VT T, dist w v ≤ ε → w = v) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, {x | x ∈ Z T T' t ∧ dist x v ≤ ε}.ncard ≤ mult T v := by
  classical
  by_contra hf
  rw [Filter.not_eventually] at hf
  let q := mult T v + 1
  let bad : Set ℝ := {t | ¬ {x | x ∈ Z T T' t ∧ dist x v ≤ ε}.ncard ≤ mult T v}
  have ne : Filter.NeBot (𝓝[>] (0 : ℝ) ⊓ Filter.principal bad) := Filter.frequently_mem_iff_neBot.mp hf
  let U₀ : Ultrafilter ℝ := Ultrafilter.of (𝓝[>] (0 : ℝ) ⊓ Filter.principal bad)
  have hU₀ : (U₀ : Filter ℝ) ≤ 𝓝[>] (0 : ℝ) ⊓ Filter.principal bad := Ultrafilter.of_le _
  have hbad : ∀ᶠ t in (U₀ : Filter ℝ), t ∈ bad := Filter.le_principal_iff.mp (hU₀.trans inf_le_right)
  have h0 : Filter.Tendsto (fun t : ℝ => t) U₀ (𝓝 0) := (hU₀.trans inf_le_left).trans nhdsWithin_le_nhds
  have ex (t : ℝ) : ∃ x : Fin q → Pt n, t ∈ bad →
      Function.Injective x ∧ ∀ i, x i ∈ Z T T' t ∧ dist (x i) v ≤ ε := by
    by_cases ht : t ∈ bad
    · have hlt : q ≤ {x | x ∈ Z T T' t ∧ dist x v ≤ ε}.ncard := not_le.mp ht
      obtain ⟨S, hS, hc⟩ := Set.exists_subset_card_eq hlt
      have hSf : S.Finite := Set.finite_of_ncard_pos (by rw [hc]; exact Nat.succ_pos _)
      have := hSf.fintype
      have hcard : Fintype.card S = q := by rw [← hc, Set.ncard_eq_toFinset_card', Set.toFinset_card]
      let e := (Fintype.equivFinOfCardEq hcard).symm
      exact ⟨fun i => (e i).1, fun _ => ⟨Subtype.val_injective.comp e.injective, fun i => hS (e i).2⟩⟩
    · exact ⟨0, fun h => (ht h).elim⟩
  choose x hx using ex
  have lim (i : Fin q) : Filter.Tendsto (fun t => x t i) U₀ (𝓝 v) := by
    obtain ⟨z, hz, hl⟩ := (isCompact_closedBall v ε).ultrafilter_le_nhds (U₀.map fun t => x t i)
      (Filter.le_principal_iff.mpr (hbad.mono fun t ht => ((hx t ht).2 i).2))
    have hl' : Filter.Tendsto (fun t => x t i) U₀ (𝓝 z) := hl
    have e : Filter.Tendsto (fun t => F T T' (t, x t i)) U₀ (𝓝 (F T T' (0, z))) :=
      ((F_cont T T').tendsto _).comp (h0.prodMk_nhds hl')
    have e0 : F T T' (0, z) = 0 := tendsto_nhds_unique
      (e.congr' (hbad.mono fun t ht => ((hx t ht).2 i).1)) tendsto_const_nhds
    have hzv := hv z (by rw [← Z_zero T T']; exact e0) hz
    rwa [hzv] at hl'
  let U : Ultrafilter ℂ := U₀.map Complex.ofReal
  have := local_bound (A := Fin q) T T' v U
    (by
      change Filter.map _ (Filter.map Complex.ofReal (U₀ : Filter ℝ)) ≤ _
      rw [Filter.map_map]
      have := (Complex.continuous_ofReal.tendsto 0).comp h0
      rwa [Complex.ofReal_zero] at this)
    (fun z => x z.re)
    (by
      change ∀ᶠ z in Filter.map Complex.ofReal (U₀ : Filter ℝ), _
      rw [Filter.eventually_map]
      refine hbad.mono fun t ht => ?_
      rw [Complex.ofReal_re]
      exact ⟨(hx t ht).1, fun i j => sub_eq_zero.mp (congrFun ((hx t ht).2 i).1 j)⟩)
    (fun i => by
      change Filter.map _ (Filter.map Complex.ofReal (U₀ : Filter ℝ)) ≤ _
      rw [Filter.map_map]
      exact lim i)
  rw [Fintype.card_fin] at this
  omega

/-- The limits of the branches: a map from the fixed points at `a` onto the fixed points of `T`,
with fibres of `mult(v)` elements, that commutes with each symmetry of the path. -/
private lemma collision (P : Path T T' a) {D : ℕ} (hD : 2 ≤ D) (hT : ∀ i, (T i).IsHomogeneous D)
    (h0 : ∀ x, (∀ i, eval x (T i) = 0) → x = 0)
    (hN : ∀ t ∈ Set.Ioc 0 a, (Z T T' t).ncard = D ^ n) :
    ∃ Ψ : Pt n → Pt n, Set.MapsTo Ψ (Z T T' a) (VT T) ∧
      (∀ v ∈ VT T, {x | x ∈ Z T T' a ∧ Ψ x = v}.ncard = mult T v) ∧
      ∀ g : Matrix (Fin n) (Fin n) ℂ, (∀ t ∈ Set.Ioc 0 a, ∀ x ∈ Z T T' t, g *ᵥ x ∈ Z T T' t) →
        ∀ x ∈ Z T T' a, Ψ (g *ᵥ x) = g *ᵥ Ψ x := by
  classical
  have hZ := VT_finite hD hT h0
  have := (quot_finrank hD hT h0).1
  have ha : a ∈ Set.Ioc 0 a := ⟨P.pos, le_rfl⟩
  -- disjoint balls
  obtain ⟨ε, hε, sep⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ v ∈ VT T, ∀ w ∈ VT T, v ≠ w → 2 * ε < dist v w := by
    have h : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p ∈ hZ.toFinset.offDiag, 2 * ε < dist p.1 p.2 := by
      rw [Filter.eventually_all_finset]
      intro p hp
      have hne := (Finset.mem_offDiag.mp hp).2.2
      have hl : Filter.Tendsto (fun ε : ℝ => 2 * ε) (𝓝[>] 0) (𝓝 (2 * 0)) :=
        ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
      rw [mul_zero] at hl
      exact hl.eventually (gt_mem_nhds (dist_pos.mpr hne))
    obtain ⟨ε, h, hε⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨ε, hε, fun v hv w hw hne => h (v, w)
      (Finset.mem_offDiag.mpr ⟨hZ.mem_toFinset.mpr hv, hZ.mem_toFinset.mpr hw, hne⟩)⟩
  have same {x v w : Pt n} (hv : v ∈ VT T) (hw : w ∈ VT T) (h : dist x v ≤ ε) (h' : dist x w ≤ ε) : v = w := by
    by_contra hne
    have := sep v hv w hw hne
    have := dist_triangle_left v w x
    linarith
  obtain ⟨δ, hδ, hδa, hnear⟩ := near P hε
  -- a small parameter with the exact counts
  obtain ⟨t₀, ht₀, hle⟩ : ∃ t₀ ∈ Set.Ioo 0 δ, ∀ v ∈ hZ.toFinset,
      {x | x ∈ Z T T' t₀ ∧ dist x v ≤ ε}.ncard ≤ mult T v := by
    have h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ v ∈ hZ.toFinset,
        {x | x ∈ Z T T' t ∧ dist x v ≤ ε}.ncard ≤ mult T v := by
      rw [Filter.eventually_all_finset]
      exact fun v hv => ball_count fun w hw h =>
        same (x := w) hw (hZ.mem_toFinset.mp hv) (by rw [dist_self]; exact hε.le) h
    obtain ⟨t, h, ht⟩ := (h.and (Ioo_mem_nhdsGT hδ)).exists
    exact ⟨t, ht, h⟩
  have ht₀a : t₀ ∈ Set.Ioc 0 a := ⟨ht₀.1, ht₀.2.le.trans hδa⟩
  have hfin : (Z T T' t₀).Finite := Set.finite_of_ncard_pos (by rw [hN t₀ ht₀a]; positivity)
  -- conservation of the multiplicity: the counts have the same sum as the multiplicities
  have hcount : ∀ v ∈ VT T, {x | x ∈ Z T T' t₀ ∧ dist x v ≤ ε}.ncard = mult T v := by
    have cen (x : Pt n) : ∃ v, x ∈ Z T T' t₀ → v ∈ VT T ∧ dist x v < ε := by
      by_cases hx : x ∈ Z T T' t₀
      · obtain ⟨v, hv, h⟩ := hnear t₀ ht₀ x hx
        exact ⟨v, fun _ => ⟨hv, h⟩⟩
      · exact ⟨0, fun h => (hx h).elim⟩
    choose κ hκ using cen
    have hset (v : Pt n) (hv : v ∈ VT T) :
        {x | x ∈ Z T T' t₀ ∧ dist x v ≤ ε} = ((hfin.toFinset.filter fun x => κ x = v : Finset (Pt n)) : Set (Pt n)) := by
      ext x
      simp only [Set.mem_setOf_eq, Finset.coe_filter, hfin.mem_toFinset]
      refine and_congr_right fun hx => ⟨fun h => same (hκ x hx).1 hv (hκ x hx).2.le h, ?_⟩
      rintro rfl
      exact (hκ x hx).2.le
    have hsum := sum_mult hD hT h0
    rw [finsum_mem_eq_finite_toFinset_sum _ hZ] at hsum
    have hle' : ∀ v ∈ hZ.toFinset, (hfin.toFinset.filter fun x => κ x = v).card ≤ mult T v := by
      intro v hv
      have h := hle v hv
      rwa [hset v (hZ.mem_toFinset.mp hv), Set.ncard_coe_finset] at h
    have he : ∑ v ∈ hZ.toFinset, (hfin.toFinset.filter fun x => κ x = v).card = D ^ n := by
      rw [← hN t₀ ht₀a, Set.ncard_eq_toFinset_card _ hfin]
      exact (Finset.card_eq_sum_card_fiberwise fun x hx =>
        hZ.mem_toFinset.mpr (hκ x (hfin.mem_toFinset.mp hx)).1).symm
    intro v hv
    rw [hset v hv, Set.ncard_coe_finset]
    exact (Finset.sum_eq_sum_iff_of_le hle').mp (he.trans hsum.symm) v (hZ.mem_toFinset.mpr hv)
  -- each branch stays in one ball near zero and converges to its centre
  have hlim {β : ℝ → Pt n} (hβ : IsBranch T T' a β) : ∃ v ∈ VT T,
      Filter.Tendsto β (𝓝[>] 0) (𝓝 v) ∧ ∀ t ∈ Set.Ioo 0 δ, dist (β t) v < ε := by
    have hsub : Set.Ioo 0 δ ⊆ Set.Ioc 0 a := fun t ht => ⟨ht.1, ht.2.le.trans hδa⟩
    obtain ⟨v, hv, h1⟩ := hnear t₀ ht₀ _ (hβ.2 t₀ ht₀a)
    have stay : ∀ t ∈ Set.Ioo 0 δ, dist (β t) v < ε := by
      have hpre : IsPreconnected (β '' Set.Ioo 0 δ) := isPreconnected_Ioo.image β (hβ.1.mono hsub)
      have hsubset := hpre.subset_left_of_subset_union (s := β '' Set.Ioo 0 δ) (u := Metric.ball v ε)
        (v := ⋃ w ∈ VT T \ {v}, Metric.ball w ε) Metric.isOpen_ball
        (isOpen_biUnion fun _ _ => Metric.isOpen_ball)
        (by
          rw [Set.disjoint_iUnion₂_right]
          intro w hw
          rw [Set.disjoint_left]
          intro x hx hx'
          exact hw.2 (same hw.1 hv (Metric.mem_ball.mp hx').le (Metric.mem_ball.mp hx).le))
        (by
          rintro _ ⟨t, ht, rfl⟩
          obtain ⟨w, hw, h⟩ := hnear t ht _ (hβ.2 t (hsub ht))
          by_cases hwv : w = v
          · subst hwv
            exact Or.inl h
          · exact Or.inr (Set.mem_iUnion₂.mpr ⟨w, ⟨hw, hwv⟩, h⟩))
        ⟨β t₀, ⟨t₀, ht₀, rfl⟩, h1⟩
      exact fun t ht => hsubset ⟨t, ht, rfl⟩
    refine ⟨v, hv, ?_, stay⟩
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨δ', hδ', hδa', hn⟩ := near P (lt_min hη hε)
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hδ')] with t ht
    have ht1 : t ∈ Set.Ioo 0 δ := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
    obtain ⟨w, hw, h⟩ := hn t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩ _ (hβ.2 t (hsub ht1))
    have : w = v := same hw hv (h.le.trans (min_le_right _ _)) (stay t ht1).le
    rw [← this]
    exact h.trans_le (min_le_left _ _)
  have ex (x : Pt n) : ∃ (β : ℝ → Pt n) (v : Pt n), x ∈ Z T T' a → IsBranch T T' a β ∧ β a = x ∧
      v ∈ VT T ∧ Filter.Tendsto β (𝓝[>] 0) (𝓝 v) ∧ ∀ t ∈ Set.Ioo 0 δ, dist (β t) v < ε := by
    by_cases hx : x ∈ Z T T' a
    · obtain ⟨β, hβ, e⟩ := branch_exists P ha hx
      obtain ⟨v, hv, h1, h2⟩ := hlim hβ
      exact ⟨β, v, fun _ => ⟨hβ, e, hv, h1, h2⟩⟩
    · exact ⟨0, 0, fun h => (hx h).elim⟩
  choose β Ψ h using ex
  refine ⟨Ψ, fun x hx => (h x hx).2.2.1, fun v hv => ?_, fun g hg x hx => ?_⟩
  · rw [← hcount v hv]
    refine Set.ncard_congr (fun x _ => β x t₀) (fun x hx => ?_) (fun x y hx hy e => ?_) fun y hy => ?_
    · obtain ⟨b1, -, -, -, b2⟩ := h x hx.1
      refine ⟨b1.2 t₀ ht₀a, ?_⟩
      rw [← hx.2]
      exact (b2 t₀ ht₀).le
    · have := branch_unique P (h x hx.1).1 (h y hy.1).1 ht₀a e a ha
      rwa [(h x hx.1).2.1, (h y hy.1).2.1] at this
    · obtain ⟨γ, hγ, e⟩ := branch_exists P ht₀a hy.1
      have hx : γ a ∈ Z T T' a := hγ.2 a ha
      obtain ⟨b1, b2, b3, -, b4⟩ := h _ hx
      have e' := branch_unique P b1 hγ ha b2 t₀ ht₀a
      refine ⟨γ a, ⟨hx, ?_⟩, e'.trans e⟩
      have h4 := b4 t₀ ht₀
      rw [e', e] at h4
      exact same b3 hv h4.le hy.2
  · -- the symmetry carries branches to branches
    obtain ⟨b1, b2, -, b4, -⟩ := h x hx
    obtain ⟨c1, c2, -, c4, -⟩ := h _ (hg a ha x hx)
    have hgc : Continuous fun y : Pt n => g *ᵥ y := Continuous.matrix_mulVec continuous_const continuous_id
    have hb : IsBranch T T' a fun t => g *ᵥ β x t :=
      ⟨hgc.comp_continuousOn b1.1, fun t ht => hg t ht _ (b1.2 t ht)⟩
    have e := branch_unique P c1 hb ha (by rw [c2, b2])
    refine tendsto_nhds_unique c4 (((hgc.tendsto _).comp b4).congr' ?_)
    filter_upwards [Ioc_mem_nhdsGT P.pos] with t ht
    exact (e t ht).symm

end Branches

variable {W : Subgroup (GL (Fin n) ℂ)}

/-- Theorem 8.8. -/
theorem theorem_every_short (hW : IsCRG W) {h : ℕ} (hh : 0 < h) {d ds : Fin n → ℕ} (hd : IsDegrees W d) (hds : IsCodegrees W ds) (hD : ∃ σ : Equiv.Perm (Fin n), ∀ i, d i + ds (σ i) = h)
    (m : ℕ) {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * h)) {c : W}
    (hc : ∃ v : Fin n → ℂ, (∀ r : W, IsRefl r → mat r *ᵥ v ≠ v) ∧ mat c *ᵥ v = (ω ^ (m + 1))⁻¹ • v) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : IsSystem W ((m + 1) * h + 1) T) :
    ∃ Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ, Set.MapsTo Φ (LPark c (m + 1)) (VT T) ∧ Set.SurjOn Φ (LPark c (m + 1)) (VT T) ∧
      (∀ w : W, ∀ a ∈ LPark c (m + 1), Φ (Ract w a) = mat w *ᵥ Φ a) ∧ (∀ a ∈ LPark c (m + 1), Φ (Rgen c a) = ω • Φ a) ∧
      ∀ v ∈ VT T, {a | a ∈ LPark c (m + 1) ∧ Φ a = v}.ncard = mult T v := by
  classical
  have hdeg := deg_two hh m
  have park := ComplexParking.WellGen.parkingSpaces_of_duality hW
    ((ComplexParking.duality_iff_lists hW hd hds).mpr hD)
  have hcard := park.card m ω hω c hc
  obtain ⟨hop, S, hS⟩ := theorem_generic hW hh hd hds hD m
  let T₀ : EqMaps W ((m + 1) * h + 1) := ⟨T, hT.1⟩
  have hline := line_open hop (v := T₀) (w := S - T₀) (by rw [add_sub_cancel]; exact hS)
  -- the parameters `(0, a]` with reduced systems
  obtain ⟨a, ha, hred, R, hR⟩ : ∃ a : ℝ, 0 < a ∧
      (∀ t ∈ Set.Ioc 0 a, IsGoodMap W ((m + 1) * h + 1) (T + (t : ℂ) • (S.val - T))) ∧
      ∃ R : ℝ, ∀ t ∈ Set.Icc 0 a, ∀ x ∈ Z T S.val t, ‖x‖ ≤ R := by
    obtain ⟨R, hR⟩ := PARKDEGEN.bounded hdeg hT.1.1 S.2.1 hT.2
    have l₀ : Filter.Tendsto Complex.ofReal (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      rwa [Complex.ofReal_zero] at this
    have l₁ : Filter.Tendsto Complex.ofReal (𝓝[>] (0 : ℝ)) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨l₀, Filter.eventually_of_mem self_mem_nhdsWithin fun t ht =>
        Complex.ofReal_ne_zero.mpr (ne_of_gt ht)⟩
    obtain ⟨a, ha, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp ((l₁.eventually hline).and (l₀.eventually hR))
    refine ⟨a, ha, fun t ht => (mem_redSys _).mp (hsub ht).1, R, fun t ht x hx => ?_⟩
    have hx' (i : Fin n) : eval x (T i) + (t : ℂ) * (eval x (S.val i) - eval x (T i)) = x i :=
      sub_eq_zero.mp (congrFun hx i)
    rcases ht.1.eq_or_lt with h0 | h0
    · have h00 := hR.self_of_nhds
      exact h00 x (by rw [← h0, Complex.ofReal_zero] at hx'; exact hx')
    · exact (hsub ⟨h0, ht.2⟩).2 x hx'
  have P : Path T S.val a := ⟨ha, fun t ht x hx => (hred t ht).simple x (by rw [← Z_eq]; exact hx), R, hR⟩
  -- the group `W × C_kh` acts on the fixed points of each system of the path
  have act (t : ℝ) (ht : t ∈ Set.Ioc 0 a) (k : Option W) : ∀ x ∈ Z T S.val t, lin ω k *ᵥ x ∈ Z T S.val t := by
    obtain ⟨Ψ, -, hw, hg⟩ := park.parking m ω hω c hc _ (hred t ht)
    intro x hx
    rw [Z_eq] at hx ⊢
    cases k with
    | some w => exact (hw w x hx).1
    | none => simpa [lin, smul_mulVec, one_mulVec] using (hg x hx).1
  have hN (t : ℝ) (ht : t ∈ Set.Ioc 0 a) : (Z T S.val t).ncard = ((m + 1) * h + 1) ^ n := by
    obtain ⟨Ψ, hb, -, -⟩ := park.parking m ω hω c hc _ (hred t ht)
    rw [← hcard, ← hb.image_eq, Z_eq, hb.injOn.ncard_image]
  obtain ⟨Ψ, hm, hcount, hequiv⟩ := collision P hdeg hT.1.1 hT.2 hN
  -- the isomorphism of the fixed points at `a` with the parking functions
  obtain ⟨f, hb, hf⟩ : ∃ f : Set W × (Fin (m + 2) → W) → Pt n,
      Set.BijOn f (LPark c (m + 1)) (Z T S.val a) ∧
      ∀ k, ∀ p ∈ LPark c (m + 1), ops c m k p ∈ LPark c (m + 1) ∧ f (ops c m k p) = lin ω k *ᵥ f p := by
    obtain ⟨Ψ, hb, hw, hg⟩ := park.parking m ω hω c hc _ (hred a ⟨ha, le_rfl⟩)
    have hi := inv_equivariant hb (fun k x => lin (W := W) ω k *ᵥ x) (ops c m)
      (fun k x hx => by
        cases k with
        | some w => exact hw w x hx
        | none => simpa [lin, ops, smul_mulVec, one_mulVec] using hg x hx)
    rw [Z_eq]
    exact ⟨_, hi⟩
  have hΦ (k : Option W) (p) (hp : p ∈ LPark c (m + 1)) : Ψ (f (ops c m k p)) = lin ω k *ᵥ Ψ (f p) := by
    rw [(hf k p hp).2]
    exact hequiv _ (fun t ht => act t ht k) _ (hb.mapsTo hp)
  have hfib (v) (hv : v ∈ VT T) : {p | p ∈ LPark c (m + 1) ∧ Ψ (f p) = v}.ncard = mult T v := by
    rw [← hcount v hv]
    have e : {x | x ∈ Z T S.val a ∧ Ψ x = v} = f '' {p | p ∈ LPark c (m + 1) ∧ Ψ (f p) = v} := by
      ext x
      constructor
      · rintro ⟨hx, hv'⟩
        obtain ⟨p, hp, rfl⟩ := hb.surjOn hx
        exact ⟨p, ⟨hp, hv'⟩, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨hb.mapsTo hp.1, hp.2⟩
    rw [e, (hb.injOn.mono fun p hp => hp.1 : Set.InjOn f {p | p ∈ LPark c (m + 1) ∧ Ψ (f p) = v}).ncard_image]
  refine ⟨Ψ ∘ f, fun p hp => hm (hb.mapsTo hp), fun v hv => ?_, fun w p hp => hΦ (some w) p hp, ?_, hfib⟩
  · have := (quot_finrank hdeg hT.1.1 hT.2).1
    have hpos := mult_pos hv
    rw [← hfib v hv] at hpos
    obtain ⟨p, hp, e⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
    exact ⟨p, hp, e⟩
  · intro p hp
    simpa [lin, ops, smul_mulVec, one_mulVec] using hΦ none p hp

end

end ShortProofs.S8_7

/-! The statements are the statements of the paper: each theorem has the same type as the theorem for this statement in `Statements.lean` or `Separate.lean`. -/

example : type_of% @StrongParking.theorem_every := @ShortProofs.S8_7.theorem_every_short
