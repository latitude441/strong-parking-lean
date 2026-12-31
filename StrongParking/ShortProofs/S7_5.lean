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
# Corollary 7.6

This file proves Corollary 7.6. Step 1 is the printed step; steps 2 and 3 reach the printed conclusions by other
arguments, named under THE LEAN PROOF. The statement is the one of `Statements.lean`. The file does not use the other proof of
Corollary 7.6 in the library; it uses library theorems for other statements.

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
By a field automorphism the given eigenvalue becomes ζ^{-1}, ζ = e^{2πi/h}. The transport of the matrix entries preserves
irreducibility, regularity, reflections and products, it commutes with the braid moves, and it does not change the
degrees and codegrees. So (D) holds after it, and by Lemma 4.4 we may assume π(v) = e_n and c v = ζ^{-1} v.
Red(c) is the set of the n-tuples of reflections with the product c. Λ maps s to the elementary symmetric functions of
its roots.

Step 1, a fibre of Λ. Let Z be a set of n different numbers. Take positive meridians along arcs from a point R larger
than all |z| to the points of Z, disjoint except at R, in the order in which their product is the positive outer circle.
They give free generators μ_1, .., μ_n of the group of the covering, with the product δ_∞. By Lemma 6.3, "all roots of s
are simple" means that each ρ_s(μ_i) is a reflection. By Proposition 7.3 the map
    s -> (ρ_s(μ_n)^{-1}, .., ρ_s(μ_1)^{-1})
is a bijection from the points s with the roots Z onto Red(c): the reversed inverses of a factorization prescribe a
homomorphism with the product c^{-1} and the rank sum n.

Step 2, the number. Let s have n different roots. The differentials of the roots are independent, because they are
nonzero left eigenvectors for different eigenvalues, so Λ is locally biholomorphic at s. The coordinates of π have the
degrees d_i, those of Λ have the weights h, 2h, .., nh for variables of the weights d_i, and both maps have only 0 over 0.
So each unramified fibre has a number of points given by the quotient of the products of weights:
    |W| = Π d_i,     |Red(c)| = Π (i h) / Π d_i = n! h^n / |W|.
(The text takes these numbers from the Hilbert series of free modules; weighted Bézout, Lemma 5.5, gives the same.)

Step 3, transitivity. Let 𝒰 be the set of the points with n different roots and 𝒞 the space of the n-element subsets
of ℂ. By Lemma 4.8(3) 𝒰 is connected, and 𝒰 -> 𝒞 is a finite covering. So the braid group of 𝒞 acts transitively on
the fibre over Z. Lift an elementary half twist inside |t| < R to a path of points s, and carry the meridians along with
R fixed. The base lift x_s(R) is continuous in s: for 0 < λ <= 1 the path λ x_s(R/λ^h) lifts λ*s + R e_n and tends to
R^{1/h} v for λ -> 0. So the monodromies along the moving meridians are constant, since they are continuous with values
in a finite group. Choose the half twist that carries the first of two adjacent meridians to the second one. It fixes
their product and the other meridians, so it replaces (μ_i, μ_{i+1}) by (μ_{i+1}, μ_{i+1}^{-1} μ_i μ_{i+1}). If the images
were (a, b), the new images of the first pair are (a b a^{-1}, a). After reversal and inversion this is the printed braid
move at the place n - i. The half twists generate the braid group, so the action on Red(c) is transitive.

=== THE LEAN PROOF
The transport of the setting is in `twistSetting`, `twistCard`, `mapMoves`; Step 1 is `nodesInj` to `labelledFibre`; Step 2 is
`fibreDegree`, `groupDegree`, `rootDifferential`, `simpleDegree`, `countNormalized`; Step 3 is `realizeCuts` to
`orbitNormalized`.
- Step 1 uses the n-th roots of unity as Z and the sheet description of the meridians.
- Step 2 counts both simple fibres with weighted Bézout, as in the bracket above, not with Hilbert series.
- Step 3 does not use the space 𝒞 and its loops. The set of points with n different roots is covered by charts given by
  parallel cuts between the roots. In a fixed chart the monodromies between adjacent cuts are locally constant. A
  change of the direction of the cuts acts by adjacent braid moves. Two points are joined on a complex line that
  meets the bad set in finitely many points, and the local comparisons along the path are composed.

=== FIDELITY
The printed statement:
Let $W$ satisfy (D), and let $c \in W$ have a regular eigenvector whose eigenvalue is a primitive root of unity of order $h$. Then $|\mathrm{Red}(c)| = n!\,h^n/|W|$, and the braid group acts transitively on $\mathrm{Red}(c)$.

The Lean statements in words (these are the words of the list in `Statements.lean`, and names of lemmas in them refer to that list):
* corollary_factor_short : In the setting of the paper let z be a primitive h-th root of unity, c in W and v in C^n a vector that no reflection fixes, with c v = z v. Then the number of the n-tuples (r_1..r_n) of reflections of W with r_1...r_n = c is n! h^n/|W| (as rational numbers), and for any two such n-tuples there is a chain of the moves (.., a, b, ..) -> (.., b, b^{-1} a b, ..) at two neighbours, and their inverses, from one to the other.
  It has the type of the theorem corollary_factor of the file `Statements.lean`; the last lines of this file check this.

Differences between the Lean statements and the printed statement:
- The number is an equation of rational numbers.
- The orbits of the braid group are the classes of the equivalence relation that the printed moves generate. The Lean relation uses the printed move itself.
No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ShortProofs.S7_5

open MvPolynomial Module Matrix Topology Filter
open scoped ComplexOrder
open ComplexParking
open Printed
open LabelCov
open NCL NCL.CRG NCL.CRG.Rp ComplexParking.WellGen
open NCL.CRG.CDat
open NCL.Dat (st le le_basis le_neBot)

set_option maxHeartbeats 1600000

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
variable {Λ : Fin n → MvPolynomial (Fin n) ℂ}

private theorem normalizeVector (S : Setting W f d θ ds last h)
    {z : ℂ} (hz : IsPrimitiveRoot z h) {c : W} (hc : IsRegFor W c z) :
    ∃ v, mat c *ᵥ v = z • v ∧ Pm f v = en last := by
  obtain ⟨u, hu, hcu⟩ := hc
  obtain ⟨hlo, htop, -⟩ :=
    (lemma_springer S hz).2 c u ((free_iff S u).mp hu) hcu
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (eval u (f last))⁻¹ S.h_pos
  refine ⟨a • u, by rw [mulVec_smul, hcu, smul_comm], ?_⟩
  funext i
  rw [Pm, NCL.Dat.hom_eval (S.inv.hom i)]
  by_cases hi : i = last
  · subst i
    rw [← S.top, ha, inv_mul_cancel₀ htop, en, Pi.single_eq_same]
  · rw [hlo i (lt_of_le_of_ne (S.le_last i) hi), mul_zero, en, Pi.single_eq_of_ne hi]

/- Step 1. Recovering the fibre from its support. -/

private theorem fullRoots {t : Fin n → ℂ} (ht : Function.Injective t)
    {R : Multiset ℂ} (hc : R.card = n) (hm : ∀ i, t i ∈ R) :
    Finset.univ.val.map t = R := by
  have hle : Finset.univ.val.map t ≤ R := by
    rw [Multiset.le_iff_subset (Finset.univ.nodup.map ht)]
    intro a ha
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp ha
    exact hm i
  obtain ⟨u, hu⟩ := exists_add_of_le hle
  have hz : u = 0 := by
    rw [hu, Multiset.card_add, Multiset.card_map] at hc
    have hc' : (Finset.univ : Finset (Fin n)).val.card = n := by simp
    have hu0 : u.card = 0 := by omega
    simpa using hu0
  rw [hu, hz, add_zero]

private theorem fibreRoots (S : Setting W f d θ ds last h)
    (hM : IsPencil f θ last M0 M1) (hΛ : IsLL last M0 M1 Λ)
    {s t : Fin n → ℂ} (ht : Function.Injective t) :
    Pm Λ s = esv t ↔ IsRts last M0 M1 s t := by
  refine ⟨fun hs => ?_, fun hr => (HasT.esv_eq hΛ hr).symm⟩
  obtain ⟨u, H⟩ := hasT_ex S hM s
  have he := (HasT.esv_eq hΛ H.isRts).trans hs
  let p : Polynomial ℂ := ∏ j, (Polynomial.X - Polynomial.C (u j))
  obtain ⟨B, hB, -⟩ := bf_exists (n := n) p
  have h0 : ∀ i, eval (esv u) (B i) = 0 := by
    apply (lemma_speed_one hB u).mpr
    intro j
    unfold p
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  rw [he] at h0
  have hp := (lemma_speed_one hB t).mp h0
  have hu : Finset.univ.val.map u = Rm last M0 M1 s := H.isRts
  rw [IsRts, ← hu]
  refine fullRoots ht (by simp) fun i => ?_
  have hi := hp i
  simp only [p, Polynomial.eval_prod, Finset.prod_eq_zero_iff, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
  obtain ⟨j, -, hj⟩ := hi
  exact Multiset.mem_map.mpr ⟨j, Finset.mem_univ_val j, hj.symm⟩

private noncomputable def nodes (m : ℕ) (i : Fin (m + 1)) := sgp m i.succ

private theorem nodesInj (m : ℕ) : Function.Injective (nodes m) := by
  intro i j he
  exact Fin.succ_injective _ (sgp_inj m he)

private theorem nodesPow (m : ℕ) (i : Fin (m + 1)) : nodes m i ^ (m + 1) = 1 := by
  have hz := Complex.isPrimitiveRoot_exp (m + 1) (Nat.succ_ne_zero m)
  have he : nodes m i = Complex.exp (2 * Real.pi * Complex.I / (m + 1 : ℕ)) ^ (i.val + 1) := by
    rw [nodes, sgp, Fin.cons_succ, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [he, ← pow_mul, mul_comm (i.val + 1), pow_mul, hz.pow_eq_one, one_pow]

private theorem nodeCount {m : ℕ} {R : Multiset ℂ}
    (hr : Finset.univ.val.map (nodes m) = R) (j : Fin (m + 2)) :
    R.count (sgp m j) = if j = 0 then 0 else 1 := by
  have hnd : R.Nodup := hr ▸ Finset.univ.nodup.map (nodesInj m)
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [if_pos rfl, Multiset.count_eq_zero, ← hr]
    intro hmem
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp hmem
    exact Fin.succ_ne_zero i (sgp_inj m hi)
  · rw [if_neg (Fin.succ_ne_zero i)]
    have hmem : sgp m i.succ ∈ R := by
      rw [← hr]
      exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ_val i, rfl⟩
    exact le_antisymm (Multiset.nodup_iff_count_le_one.mp hnd _)
      (Nat.one_le_iff_ne_zero.mpr (Multiset.count_ne_zero.mpr hmem))

private theorem labelledFibre {m : ℕ} {W : Subgroup (GL (Fin (m + 1)) ℂ)}
    {f Λ : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℂ}
    {d ds : Fin (m + 1) → ℕ} {last : Fin (m + 1)}
    {θ : Fin (m + 1) → Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℂ}
    {M0 M1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial (Fin (m + 1)) ℂ)}
    (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1)
    (hΛ : IsLL last M0 M1 Λ) {c : W} {v : Fin (m + 1) → ℂ}
    (hcv : mat c *ᵥ v = (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ • v)
    (hv : Pm f v = en last) :
    Set.ncard {r : Fin (m + 1) → W | (∀ i, IsRefl (r i)) ∧ (List.ofFn r).prod = c} =
      Set.ncard {s | Pm Λ s = esv (nodes m)} := by
  classical
  haveI := S.fin.finite
  haveI := Fintype.ofFinite W
  obtain ⟨D, μ, l, hμ, rfl, rfl, rfl, rfl, hR, h6, h7, hc, hl0, hl, hv1⟩ := dat' S hcv hv
  have hm : 1 ≤ m + 1 := by omega
  have ranks : ∀ {s L}, IsLab D.p D.last D.h c v m s L →
      ∀ j, (1 - mat (L j)).rank = (Rm D.last M0 M1 s).count (sgp m j) := by
    rintro s L ⟨a, x, hx, rfl⟩ j
    exact ((lemma_limit S hM hcv hv m hx).1 j).2
  let T := {r : Fin (m + 1) → W | (∀ i, IsRefl (r i)) ∧ (List.ofFn r).prod = c}
  have realize : ∀ r ∈ T, ∃ s, IsLab D.p D.last D.h c v m s (Fin.cons 1 r) := by
    rintro r ⟨hr, hp⟩
    have hp' : (List.ofFn (Fin.cons (1 : W) r : Fin (m + 2) → W)).prod = c := by
      rw [List.ofFn_succ, List.prod_cons, Fin.cons_zero, one_mul]
      simpa only [Fin.cons_succ] using hp
    have hs : ∑ i : Fin (m + 2),
        (1 - mat ((Fin.cons (1 : W) r : Fin (m + 2) → W) i)).rank = m + 1 := by
      have h1 : (1 - mat (1 : W)).rank = 0 := (cod_rank hR _).symm.trans D.cod_one
      have hr' : ∀ i, (1 - mat (r i)).rank = 1 := hr
      rw [Fin.sum_univ_succ]
      simp [h1, hr']
    obtain ⟨s, P, a, x, H, he, -⟩ := lab_surj hR hc hl0 hl hv1 m hm hp' hs
    exact ⟨s, a, x, H, he⟩
  choose F hF using realize
  refine Set.ncard_congr F ?_ ?_ ?_
  · intro r hr
    apply (fibreRoots S hM hΛ (s := F r hr) (nodesInj m)).mpr
    obtain ⟨u, H⟩ := hasT_ex S hM (F r hr)
    unfold IsRts
    refine fullRoots (nodesInj m) ?_ ?_
    · have hu : Finset.univ.val.map u = Rm D.last M0 M1 (F r hr) := H.isRts
      rw [← hu]; simp
    intro i
    apply Multiset.count_ne_zero.mp
    change (Rm D.last M0 M1 (F r hr)).count (sgp m i.succ) ≠ 0
    rw [← ranks (hF r hr) i.succ, Fin.cons_succ, show (1 - mat (r i)).rank = 1 from hr.1 i]
    exact one_ne_zero
  · intro r r' hr hr' he
    have H := hF r hr
    rw [he] at H
    have eq := lab_uniq hR hc hl0 hl hv1 m hm H (hF r' hr')
    funext i
    simpa only [Fin.cons_succ] using congrFun eq i.succ
  · intro s hs
    have ht : Finset.univ.val.map (nodes m) = Rm D.last M0 M1 s :=
      (fibreRoots S hM hΛ (nodesInj m)).mp hs
    have hsig : InSig W D.p D.last m s := by
      intro t hrt
      rw [isRt_iff_mem S hM, ← ht] at hrt
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hrt
      rw [nodesPow, sub_self, mul_zero]
    obtain ⟨L, H⟩ := lab_exist hR hc hl0 hl hv1 m hm hsig
    have h0 : L 0 = 1 := by
      apply cod_zero (D := D)
      rw [cod_rank hR, ranks H, nodeCount ht, if_pos rfl]
    have hp := (lab_len hR hc hl0 hl hv1 m hm H).1
    rw [List.ofFn_succ, List.prod_cons, h0, one_mul] at hp
    have ht' : Fin.tail L ∈ T := by
      refine ⟨fun i => ?_, hp⟩
      change (1 - mat (L i.succ)).rank = 1
      rw [ranks H, nodeCount ht, if_neg (Fin.succ_ne_zero i)]
    refine ⟨Fin.tail L, ht', lab_det hR hc hl0 hl hv1 m hm (hF _ ht') ?_⟩
    rw [← h0, Fin.cons_self_tail]
    exact H

/- Step 2. A weighted homogeneous map with an unramified fibre. -/

private theorem fibreDegree {b e : Fin n → ℕ} (hb : ∀ i, 0 < b i) (he : ∀ i, 0 < e i)
    (G : Fin n → MvPolynomial (Fin n) ℂ) (y : Fin n → ℂ)
    (hw : ∀ i, ∀ a ∈ (G i).support, WBez.wt b a = e i)
    (hz : ∀ x, Pm G x = 0 → x = 0)
    (hs : ∀ x, Pm G x = y → IsUnit (dT G x)) :
    Set.ncard {x | Pm G x = y} * ∏ i, b i = ∏ i, e i := by
  let L : Fin n → MvPolynomial (Fin n) ℂ := fun i => C (y i)
  have hl : ∀ i, ∀ a ∈ (L i).support, WBez.wt b a < e i := by
    intro i a ha
    simp only [L, MvPolynomial.mem_support_iff, coeff_C] at ha
    have ha0 : a = 0 := by by_contra h; exact ha (if_neg (Ne.symm h))
    rw [ha0, WBez.wt_zero]
    exact he i
  have eq : ∀ x, (∀ i, eval x (G i) = eval x (L i)) ↔ Pm G x = y := by
    intro x
    simp only [L, eval_C, Pm, _root_.funext_iff]
  have H := WBez.wbez hb he G L hw hl (fun x hx => hz x (funext hx))
    (fun x hx u hu => by
      apply Matrix.mulVec_injective_iff_isUnit.mpr (hs x ((eq x).mp hx))
      rw [mulVec_zero]
      funext i
      have hi := hu i
      simp only [L, map_sub, pderiv_C, sub_zero] at hi
      exact hi)
  have eSet : {x | ∀ i, eval x (G i) = eval x (L i)} = {x | Pm G x = y} :=
    Set.ext fun x => eq x
  rw [← eSet]
  exact H.2

private theorem groupDegree (S : Setting W f d θ ds last h) :
    Nat.card W = ∏ i, d i := by
  haveI := S.fin.finite
  haveI := Fintype.ofFinite W
  obtain ⟨D, μ, hμ, rfl, rfl, rfl, rfl, hR, h6, h7, h8⟩ := S.dat
  have hw : ∀ i, ∀ a ∈ (D.p i).support, WBez.wt (fun _ => 1) a = D.d i := by
    intro i
    apply WBez.wt_of_sc
    intro z
    simp only [pow_one]
    exact NCL.Dat.hom_eval (D.hom i) 2 z
  have hs : ∀ x, Pm D.p x = D.P D.v → IsUnit (dT D.p x) := by
    intro x hx
    have hq : D.P x ∈ D.Q := by
      change D.P x = D.P D.v at hx
      rw [hx]
      exact (D.mem_Q _).mpr D.v_reg
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr (D.det_J_ne_zero x ((D.mem_Q _).mp hq))
  have hcard : Nat.card W = Set.ncard {x | Pm D.p x = D.P D.v} := by
    rw [← Set.ncard_univ]
    refine Set.ncard_congr (fun w _ => D.act w D.v) (fun w _ => D.P_act w D.v) ?_ ?_
    · intro w w' _ _ he
      apply inv_mul_eq_one.mp
      refine D.v_reg _ ?_
      change D.act (w⁻¹ * w') D.v = D.v
      rw [act_mul, ← he, act_inv_act]
    · intro x hx
      obtain ⟨w, hw⟩ := D.orbit (x := D.v) (x' := x) (Eq.symm hx)
      exact ⟨w, Set.mem_univ _, hw⟩
  rw [hcard]
  simpa using fibreDegree (fun _ : Fin n => Nat.zero_lt_one) (inv_facts S).2.2.2
    D.p (D.P D.v) hw (fun _ hx => D.P_eq_zero hx) hs

private theorem rootDifferential (S : Setting W f d θ ds last h)
    (hM : IsPencil f θ last M0 M1) (hΛ : IsLL last M0 M1 Λ)
    {s t : Fin n → ℂ} (H : HasT last M0 M1 s t) (ht : Function.Injective t) :
    IsUnit (dT Λ s) := by
  classical
  let E : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i j => eval t (pderiv j (esymm (Fin n) ℂ (i + 1)))
  have interp : ∀ u : Fin n → ℂ, ∃ p : Polynomial ℂ, ∀ j, p.eval (t j) = u j := by
    intro u
    exact ⟨Lagrange.interpolate Finset.univ t u, fun j =>
      Lagrange.eval_interpolate_at_node (v := t) u ht.injOn (Finset.mem_univ j)⟩
  have applyE : ∀ (p : Polynomial ℂ) (u : Fin n → ℂ), (∀ j, p.eval (t j) = u j) →
      ∀ i, (E *ᵥ u) i = ∑ j, p.eval (t j) * eval t (pderiv j (esymm (Fin n) ℂ (i + 1))) := by
    intro p u hp i
    rw [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hp]
    exact mul_comm _ _
  have hE : IsUnit E := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro x y he
    obtain ⟨p, hp⟩ := interp (x - y)
    obtain ⟨B, hB, -⟩ := bf_exists (n := n) p
    have hz : E *ᵥ (x - y) = 0 := by rw [mulVec_sub, he, sub_self]
    have h0 : ∀ i, eval (esv t) (B i) = 0 := by
      intro i
      rw [hB t i, ← applyE p _ hp i, hz, Pi.zero_apply]
    apply sub_eq_zero.mp
    exact funext fun j => (hp j).symm.trans ((lemma_speed_one hB t).mp h0 j)
  rw [← Matrix.mulVec_surjective_iff_isUnit]
  intro y
  obtain ⟨u, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hE y
  obtain ⟨p, hp⟩ := interp u
  exact ⟨Apsi last M0 M1 p s, (speed_psi S hM hΛ H p).trans (funext (applyE p u hp)).symm⟩

private theorem indexProduct (k : ℕ) : (∏ i : Fin k, (i.val + 1)) = k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc, Nat.factorial_succ]
    simp only [Fin.val_castSucc, Fin.val_last, ih, mul_comm]

private theorem simpleDegree (S : Setting W f d θ ds last h)
    (hM : IsPencil f θ last M0 M1) (hΛ : IsLL last M0 M1 Λ)
    {t : Fin n → ℂ} (ht : Function.Injective t) :
    Set.ncard {s | Pm Λ s = esv t} * Nat.card W = n.factorial * h ^ n := by
  obtain ⟨-, hw, hz, -⟩ := lemma_finite S hM hΛ
  have hs : ∀ s, Pm Λ s = esv t → IsUnit (dT Λ s) := by
    intro s hs
    obtain ⟨u, H⟩ := hasT_ex S hM s
    apply rootDifferential S hM hΛ H
    have hr : Finset.univ.val.map t = Rm last M0 M1 s := (fibreRoots S hM hΛ ht).mp hs
    have hu : Finset.univ.val.map u = Rm last M0 M1 s := H.isRts
    have hn : (Finset.univ.val.map u).Nodup := by
      rw [hu, ← hr]
      exact Finset.univ.nodup.map ht
    exact fun i j hij =>
      Multiset.inj_on_of_nodup_map hn i (Finset.mem_univ_val i) j (Finset.mem_univ_val j) hij
  have he : ∀ i : Fin n, 0 < (i.val + 1) * h :=
    fun i => Nat.mul_pos (Nat.succ_pos _) S.h_pos
  have hd := fibreDegree (inv_facts S).2.2.2 he Λ (esv t)
    (fun i a ha => by
      rw [← WBez.wt_eq]
      exact hw i (MvPolynomial.mem_support_iff.mp ha))
    (fun s => (hz s).mp) hs
  rw [groupDegree S, hd, Finset.prod_mul_distrib, indexProduct, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

private theorem countNormalized (S : Setting W f d θ ds last h) {c : W}
    {v : Fin n → ℂ} (hcv : mat c *ᵥ v = (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ • v)
    (hv : Pm f v = en last) :
    Set.ncard {r : Fin n → W | (∀ i, IsRefl (r i)) ∧ (List.ofFn r).prod = c} *
      Nat.card W = n.factorial * h ^ n := by
  cases n with
  | zero => exact Fin.elim0 last
  | succ m =>
    obtain ⟨M, hM, -⟩ := pencil_exists S
    obtain ⟨Λ, hΛ, -⟩ := ll_exists S hM
    rw [labelledFibre S hM hΛ hcv hv]
    exact simpleDegree S hM hΛ (nodesInj m)

/- Step 3. Transport of meridian words. In the chart of the internal datum
   the product is c⁻¹. The change of convention is made after transport. -/

section Cuts
variable {G : Type} [Group G] [Fintype G] {D : CDat (Fin n) G}

private theorem realizeCuts {r : Fin n → G} (hr : ∀ i, D.cod (r i) = 1)
    (hp : (List.ofFn r).prod = D.c) :
    ∃ z L, D.Good z ∧ D.Srt z 0 L ∧ L.map (D.rho z 0) = List.ofFn r := by
  classical
  have hn : n = Fintype.card (Fin n) := (Fintype.card_fin n).symm
  obtain ⟨z, t, w, ht, hlines, -, step⟩ :=
    web_lines (D := D) NCL.bgSplit r (by simp [hr]) hp
  have hsep : ∀ i : Fin n, w i.castSucc ≠ w i.succ := by
    intro i he
    rw [step] at he
    have he' : (r i)⁻¹ = 1 := right_eq_mul.mp he
    have hu := hr i
    rw [inv_eq_one.mp he', cod_one] at hu
    omega
  obtain ⟨L, hs, hlen, hl⟩ := recog hn ht (fun i => (hlines i).1)
    (fun i => (hlines i).2) hsep
  have hg : D.Good z := by
    refine ⟨L.toFinset, ?_, fun a ha => (hs.2 a).mp (by simpa using ha)⟩
    exact (List.toFinset_card_of_nodup hs.nodup).trans (hlen.trans hn)
  refine ⟨z, L, hg, hs, ?_⟩
  rw [hl]
  congr 1
  funext i
  rw [step]
  group

private theorem continueCuts {z z' : Fin n → ℂ} {L L' : List ℂ}
    (hz : D.Good z) (hz' : D.Good z') (hs : D.Srt z 0 L) (hs' : D.Srt z' 0 L') :
    HE (L.map (D.rho z 0)) (L'.map (D.rho z' 0)) := by
  classical
  choose α K ha hb hk using fun p : Fin n → ℂ =>
    Srt_ex' (D := D) p Real.pi_pos (by linarith)
  let word := fun p => (K p).map (D.rho p (α p))
  have near : ∀ p, D.Good p → ∀ᶠ q in 𝓝 p, HE (word p) (word q) := by
    intro p hgood
    filter_upwards [tup_near (hk p) (hgood.len (hk p))] with q hq
    obtain ⟨J, hJ, -, hword⟩ := hq
    change HE ((K p).map (D.rho p (α p))) _
    rw [← hword]
    exact cmp' (ha p) (hb p) (ha q) (hb q) hJ (hk q)
  let line := fun a : ℂ => z + a • (z' - z)
  let U : Set ℂ := {a | ¬ D.Good (line a)}ᶜ
  have hc : IsPreconnected U := by
    refine (Set.Countable.isPathConnected_compl_of_one_lt_rank ?_
      (bad_finite (v := z' - z) hz).countable).isConnected.isPreconnected
    rw [Complex.rank_real_complex]
    norm_num
  have hcont : Continuous line := by unfold line; fun_prop
  have hline : HE (word (line 0)) (word (line 1)) := by
    refine hc.induction₂ (fun a b => HE (word (line a)) (word (line b)))
      (fun a ha' => ?_) (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂)
      (fun _ _ _ _ h₁ => h₁.symm) (x := 0) (y := 1)
      (by simpa [U, line] using hz) (by simpa [U, line] using hz')
    have hg : D.Good (line a) := by simpa [U] using ha'
    exact ((hcont.tendsto a).eventually (near _ hg)).filter_mono nhdsWithin_le_nhds
  have he : HE (word z) (word z') := by simpa [line] using hline
  have first : HE (L.map (D.rho z 0)) (word z) :=
    CDat.cmp (ha z) (by simpa using hb z) hs (hk z)
  have lastMove : HE (L'.map (D.rho z' 0)) (word z') :=
    CDat.cmp (ha z') (by simpa using hb z') hs' (hk z')
  exact (first.trans he).trans lastMove.symm

end Cuts

private def turn {G : Type} [Group G] (l : List G) : List G :=
  (l.map fun a => a⁻¹).reverse

private theorem turnMove {u u' : List W} (he : HE u u') :
    Relation.EqvGen Hur (turn u) (turn u') := by
  induction he with
  | rel x y hxy =>
    obtain ⟨l, a, b, r, rfl, rfl⟩ := hxy
    exact Relation.EqvGen.rel _ _
      ⟨turn r, b⁻¹, a⁻¹, turn l, by simp [turn, List.append_assoc],
        by simp [turn, List.append_assoc, mul_assoc]⟩
  | refl x => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

private theorem turnFn {G : Type} [Group G] (r : Fin n → G) :
    turn (List.ofFn r) = List.ofFn (fun i => (r (Fin.rev i))⁻¹) := by
  simp only [turn, List.map_ofFn, ComplexParking.rev_ofFn, Function.comp_def]

private theorem orbitNormalized (S : Setting W f d θ ds last h) {c : W}
    {v : Fin n → ℂ} (hcv : mat c *ᵥ v = (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ • v)
    (hv : Pm f v = en last)
    (r r' : Fin n → W) (hr : ∀ i, IsRefl (r i)) (hp : (List.ofFn r).prod = c)
    (hr' : ∀ i, IsRefl (r' i)) (hp' : (List.ofFn r').prod = c) :
    Relation.EqvGen Hur (List.ofFn r) (List.ofFn r') := by
  haveI := S.fin.finite
  haveI := Fintype.ofFinite W
  obtain ⟨D, μ, l, hμ, rfl, rfl, rfl, rfl, hR, h6, h7, hc, hl0, hl, hv1⟩ := dat' S hcv hv
  have realize : ∀ a : Fin n → W, (∀ i, IsRefl (a i)) → (List.ofFn a).prod = c →
      ∃ z L, D.Good z ∧ D.Srt z 0 L ∧ L.map (D.rho z 0) = turn (List.ofFn a) := by
    intro a ha hprod
    rw [turnFn]
    refine realizeCuts (D := D) (r := fun i => (a (Fin.rev i))⁻¹) (fun i => ?_) ?_
    · rw [cod_inv, cod_rank hR]
      exact ha _
    · rw [← turnFn a, turn, ← List.prod_inv_reverse, hprod, hc]
  obtain ⟨z, L, hz, hs, hlab⟩ := realize r hr hp
  obtain ⟨z', L', hz', hs', hlab'⟩ := realize r' hr' hp'
  have hpath := continueCuts hz hz' hs hs'
  rw [hlab, hlab'] at hpath
  have twice : ∀ a : List W, turn (turn a) = a := by
    intro a
    simp [turn, List.map_reverse, List.map_map, Function.comp_def]
  simpa only [twice] using turnMove hpath

/- Transport the setting, the fibre cardinality and the moves. -/

private theorem twistSetting (τ : ℂ ≃+* ℂ) (S : Setting W f d θ ds last h) :
    Setting (tW τ W) (fun i => tp τ (f i)) d (fun i j => tp τ (θ i j)) ds last h := by
  obtain ⟨hf, hθ⟩ := t_basic τ S.inv S.fields
  refine ⟨⟨t_fin τ S.fin, ?_⟩, hf, hθ, S.le_last, S.mono, S.top, S.dual⟩
  let K := Subgroup.closure {r : tW τ W | IsRefl r}
  have hle : Subgroup.closure {r : W | IsRefl r} ≤ K.comap (ti τ W).toMonoidHom := by
    refine (Subgroup.closure_le _).mpr fun r hr => ?_
    change ti τ W r ∈ Subgroup.closure {a : tW τ W | IsRefl a}
    apply Subgroup.subset_closure
    exact (ti_refl' τ r).mpr hr
  rw [S.crg.gen] at hle
  refine top_le_iff.mp fun g _ => ?_
  obtain ⟨r, rfl⟩ := (ti τ W).surjective g
  exact hle (show r ∈ (⊤ : Subgroup W) from trivial)

private theorem twistCard (τ : ℂ ≃+* ℂ) (c : W) :
    Set.ncard {r : Fin n → W | (∀ i, IsRefl (r i)) ∧ (List.ofFn r).prod = c} =
    Set.ncard {r : Fin n → tW τ W | (∀ i, IsRefl (r i)) ∧ (List.ofFn r).prod = ti τ W c} := by
  let F := fun r : Fin n → W => fun i => ti τ W (r i)
  have ok : ∀ r, ((∀ i, IsRefl (F r i)) ∧ (List.ofFn (F r)).prod = ti τ W c) ↔
      ((∀ i, IsRefl (r i)) ∧ (List.ofFn r).prod = c) := by
    intro r
    unfold F
    rw [t_prod]
    exact and_congr (forall_congr' fun i => ti_refl' τ _) (ti τ W).injective.eq_iff
  refine Set.ncard_congr (fun r _ => F r) (fun r hr => (ok r).mpr hr) ?_ ?_
  · intro r r' _ _ he
    exact funext fun i => (ti τ W).injective (congrFun he i)
  · intro b hb
    let r := fun i => (ti τ W).symm (b i)
    have he : F r = b := funext fun i => MulEquiv.apply_symm_apply _ _
    refine ⟨r, (ok r).mp ?_, he⟩
    rw [he]
    exact hb

private theorem mapMoves {W' : Subgroup (GL (Fin n) ℂ)} (e : W ≃* W')
    {a b : List W} (hab : Relation.EqvGen Hur a b) :
    Relation.EqvGen Hur (a.map e) (b.map e) := by
  induction hab with
  | rel _ _ h =>
    obtain ⟨u, x, y, v, rfl, rfl⟩ := h
    exact Relation.EqvGen.rel _ _ ⟨u.map e, e x, e y, v.map e, by simp, by simp⟩
  | refl x => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

/-- Corollary 7.6. -/
theorem corollary_factor_short (S : Setting W f d θ ds last h) {ζ' : ℂ} (hζ : IsPrimitiveRoot ζ' h) {c : W} {v : Fin n → ℂ} (hv : Regular W v) (hcv : mat c *ᵥ v = ζ' • v) :
    (Set.ncard {r : Fin n → W | (∀ i, IsRefl (r i)) ∧ (List.ofFn r).prod = c} : ℚ) = n.factorial * h ^ n / Nat.card W ∧
    ∀ r r' : Fin n → W, (∀ i, IsRefl (r i)) → (List.ofFn r).prod = c → (∀ i, IsRefl (r' i)) → (List.ofFn r').prod = c → Relation.EqvGen Hur (List.ofFn r) (List.ofFn r') := by
  haveI := S.fin.finite
  have hz := (Complex.isPrimitiveRoot_exp h S.h_pos.ne').inv
  obtain ⟨τ, hτ⟩ := NCAut.exists_aut S.h_pos hζ hz
  have S' := twistSetting τ S
  have hc : IsRegFor W c ζ' := ⟨v, (free_iff S v).mpr hv, hcv⟩
  have hc' := t_reg τ hc
  rw [hτ] at hc'
  obtain ⟨u, hu, hπ⟩ := normalizeVector S' hz hc'
  constructor
  · have h0 : (Nat.card W : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    rw [eq_div_iff h0, twistCard τ c, Nat.card_congr (ti τ W).toEquiv]
    exact_mod_cast countNormalized S' hu hπ
  · intro r r' hr hp hr' hp'
    have H := orbitNormalized S' hu hπ (fun i => ti τ W (r i)) (fun i => ti τ W (r' i))
      (fun i => (ti_refl' τ _).mpr (hr i)) (by rw [t_prod, hp])
      (fun i => (ti_refl' τ _).mpr (hr' i)) (by rw [t_prod, hp'])
    have back : ∀ a : Fin n → W,
        (List.ofFn fun i => ti τ W (a i)).map (ti τ W).symm = List.ofFn a := by
      intro a
      rw [List.map_ofFn]
      congr 1
      funext i
      exact MulEquiv.symm_apply_apply _ _
    simpa only [back] using mapMoves (ti τ W).symm H

end ShortProofs.S7_5

/-! The statements are the statements of the paper: each theorem has the same type as the theorem for this statement in `Statements.lean` or `Separate.lean`. -/

example : type_of% @StrongParking.corollary_factor := @ShortProofs.S7_5.corollary_factor_short
