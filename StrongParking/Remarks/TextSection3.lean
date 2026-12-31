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
subadd. 1 - ww' = (1-w) + w(1-w'), the rank of a sum is at most the sum of the ranks, and rk(w(1-w')) <= rk(1-w'). A reflection r has rk(1-r) = 1, so induction on the length of a word gives rk(1-w) <= the length.

quotient_map. C[V] is integral over the ring of the invariants and finitely generated as an algebra, so it is a finite module. The map is onto and its fibres are the orbits (Chevalley, proved in the repository). Properness: the zero of pi is only 0, so |pi(u)| >= delta > 0 on the unit sphere; for |x| >= 1 the coordinates of pi are homogeneous of degree >= 2, so |pi(x)| >= delta |x|. So pi is proper. A proper map is closed; a closed continuous map onto a space is a quotient map. For an open set U the set pi^{-1}(pi(U)) is the union of the open sets w^{-1}U, so pi(U) is open.

system_iff. Let the T_i be homogeneous of degree N >= 2. If T has the only zero 0, the quotient by (T_i) has finite dimension (Nullstellensatz). Conversely, let the quotient have finite dimension and T(x) = 0. Each coordinate x_s satisfies a monic equation q(x_s) = 0 in the quotient. All points tx are zeros of T, so q(t x_s) = 0 for each t, and x_s = 0. The map x_i -> theta_i commutes with W on linear forms if and only if T(wx) = wT(x): compare values at all points. The point x is fixed by T if and only if all T_i - x_i are 0 at x. For the last part, the quotient by (T_i - x_i) is finite, and it is reduced if and only if its local rings have dimension 1, if and only if det(dT(x) - 1) is not 0 at each fixed point.

=== PRINTED TEXT
(a) Section 3.1, equation (subadd): $\rk(1-ww') \le \rk(1-w) + \rk(1-w')$ and $\rk(1-w) \le$ the reflection length of $w$.
(b) Section 3.1: the map $\pi$ "is finite and onto, and its fibres are the $W$-orbits. So $\pi$ is proper and open."
(c) Section 3.2: "Then $T$ is a system if and only if the $\theta_i$ form a homogeneous system of parameters of degree $kh+1$ and the linear map $x_i \mapsto \theta_i$ commutes with $W$. The set $V^T$ is the common zero set of the polynomials $\theta_i - x_i$, and by the Jacobian criterion $T$ is reduced if and only if these polynomials generate a radical ideal."

=== STATEMENTS
* subadd : (a), for each subgroup W of GL_n(C) and all w, w' in W. rlen w is the least length of a word of reflections of W with the product w; it is infinite if there is none.
* quotient_map : (b), for a finite irreducible complex reflection group W and each system f of basic invariants: the ring map is finite, pi is onto, pi(x) = pi(y) if and only if y = wx for some w, pi is proper, and pi is open.
* system_iff : (c), for each subgroup W of GL_n(C), each tuple T of n polynomials and each degree N >= 2 (N = kh+1 in the paper).

Differences. (1) "Homogeneous system of parameters of degree N" is stated as: each theta_i is homogeneous of degree N and C[V]/(theta_1, .., theta_n) has finite dimension. (2) "Commutes with W" (Commutes) is stated on all linear forms, with the action (wp)(x) = p(w^{-1}x). (3) In quotient_map, "finite" is finiteness of C[V] as a module over the polynomial ring.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed sentence.
* subadd : SAME.
* quotient_map : SAME.
* system_iff : SAME.
-/

namespace StrongParking.TextSection3

open MvPolynomial Module Matrix Filter Topology
open ComplexParking
open Printed (Pm IsFinMap IsSys IsRed FixT)

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

/-! ## Section 3.1: ranks -/
theorem rank_add_le (A B : Matrix (Fin n) (Fin n) ℂ) : (A + B).rank ≤ A.rank + B.rank := by
  have h1 : LinearMap.range (A + B).mulVecLin ≤ LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [mulVecLin_apply, add_mulVec]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  exact (Submodule.finrank_mono h1).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem eval_smul_hom {p : MvPolynomial (Fin n) ℂ} {N : ℕ} (hp : p.IsHomogeneous N) (l : ℂ) (x : Fin n → ℂ) : eval (l • x) p = l ^ N * eval x p := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h1 : ∑ i ∈ m.support, m i = N := by
    have := hp (mem_support_iff.mp hm)
    rwa [Finsupp.weight_apply, Finsupp.sum, Finset.sum_congr rfl fun i _ => by rw [Pi.one_apply, smul_eq_mul, mul_one]] at this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1]
  ring

theorem rank_subadd (w w' : W) : (1 - mat (w * w')).rank ≤ (1 - mat w).rank + (1 - mat w').rank := by
  have h1 : (1 - mat (w * w') : Matrix (Fin n) (Fin n) ℂ) = (1 - mat w) + mat w * (1 - mat w') := by
    rw [show mat (w * w') = mat w * mat w' from rfl]; noncomm_ring
  rw [h1]
  exact (rank_add_le _ _).trans (Nat.add_le_add_left (Matrix.rank_mul_le_right _ _) _)

theorem rank_le_length (w : W) : ((1 - mat w).rank : ℕ∞) ≤ rlen w := by
  have key : ∀ l : List W, (∀ x ∈ l, IsRefl x) → (1 - mat l.prod).rank ≤ l.length := by
   intro l hl
   induction l with
   | nil => simp [mat]
   | cons r l ih =>
    rw [List.prod_cons, List.length_cons, add_comm]
    have h1 := rank_subadd r l.prod
    rw [show (1 - mat r).rank = 1 from hl r List.mem_cons_self] at h1
    exact h1.trans (Nat.add_le_add_left (ih fun x hx => hl x (List.mem_cons_of_mem _ hx)) _)
  refine le_iInf fun l => ?_
  have h2 := key l.1 l.2.1
  rw [l.2.2] at h2
  exact_mod_cast h2

theorem subadd : (∀ w w' : W, (1 - mat (w * w')).rank ≤ (1 - mat w).rank + (1 - mat w').rank) ∧ ∀ w : W, ((1 - mat w).rank : ℕ∞) ≤ rlen w :=
  ⟨rank_subadd, rank_le_length⟩

/-! ## Section 3.1: the quotient map -/
theorem quotient_map (hW : IsCRG W) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hf : BasicInv W f d) :
    IsFinMap f ∧ Function.Surjective (Pm f) ∧ (∀ x y, Pm f x = Pm f y ↔ ∃ w : W, mat w *ᵥ x = y) ∧ IsProperMap (Pm f) ∧ IsOpenMap (Pm f) := by
  classical
  haveI := hW.finite
  haveI := Fintype.ofFinite W
  obtain ⟨f', d', θ, ds, hf', hθ'⟩ := exists_basic hW.toIsFinIrr hW.gen
  have hθ := fields_change hf hf' hθ'
  obtain ⟨v, hv⟩ := exists_reg hW.finite
  have hd := degree_ge_two hW.toIsFinIrr hf hθ hv
  let D : NCL.CRG.PDat (Fin n) W := { ρ := (Units.coeHom (Matrix (Fin n) (Fin n) ℂ)).comp W.subtype, c := 1, p := f, q := θ, gen := fun p hp => hf.gen p hp, qgen := fun F hF => hθ.gen F hF }
  have hsurj : Function.Surjective (Pm f) := D.P_surj
  have horb : ∀ x y, Pm f x = Pm f y ↔ ∃ w : W, mat w *ᵥ x = y := fun x y =>
    ⟨fun h => D.orbit h, fun ⟨w, hw⟩ => by rw [← hw]; exact funext fun i => (hf.inv i w x).symm⟩
  have hcont : Continuous (Pm f) := continuous_pi fun i => MvPolynomial.continuous_eval (f i)
  have hint : (aeval f : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom.IsIntegral := D.integral
  have hfin : IsFinMap f := by
    refine hint.to_finite ?_
    refine RingHom.FiniteType.of_comp_finiteType (f := (algebraMap ℂ (MvPolynomial (Fin n) ℂ))) ?_
    have : ((aeval f : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom.comp (algebraMap ℂ (MvPolynomial (Fin n) ℂ))) = algebraMap ℂ (MvPolynomial (Fin n) ℂ) := (aeval f).comp_algebraMap
    rw [this]
    exact (RingHom.finiteType_algebraMap).mpr inferInstance
  have hsm : ∀ (l : ℂ) x j, Pm f (l • x) j = l ^ d j * Pm f x j := fun l x j => by
    exact eval_smul_hom (hf.hom j) l x
  have hzero : Pm f 0 = 0 := funext fun j => by
    have := hsm 0 0 j
    rw [smul_zero, zero_pow (by have := hd j; omega), zero_mul] at this; exact this
  have hz : ∀ x, Pm f x = 0 → x = 0 := fun x h => by
    obtain ⟨w, hw⟩ := (horb 0 x).mp (hzero.trans h.symm)
    rw [← hw, mulVec_zero]
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · obtain ⟨w, hw⟩ := hW.nontriv
      exact absurd (Subtype.ext (Units.ext (Subsingleton.elim _ _))) hw
    · exact h
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hb : ∃ δ : ℝ, 0 < δ ∧ ∀ x : Fin n → ℂ, 1 ≤ ‖x‖ → δ * ‖x‖ ≤ ‖Pm f x‖ := by
    obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : Fin n → ℂ) 1).exists_isMinOn (NormedSpace.sphere_nonempty.mpr zero_le_one) hcont.norm.continuousOn
    have hu0 : 0 < ‖Pm f u‖ := by
      rw [norm_pos_iff]; intro h
      rw [hz u h] at hu; simp at hu
    refine ⟨‖Pm f u‖, hu0, fun x hx => ?_⟩
    have hx0 : ‖x‖ ≠ 0 := by linarith
    let y : Fin n → ℂ := ((‖x‖ : ℂ)⁻¹) • x
    have hy : y ∈ Metric.sphere (0 : Fin n → ℂ) 1 := by simp [y, norm_smul, inv_mul_cancel₀ hx0]
    have h1 : ‖Pm f u‖ ≤ ‖Pm f y‖ := hmin hy
    obtain ⟨j, hj⟩ : ∃ j, ‖Pm f y‖ = ‖Pm f y j‖ := by
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin n)) (fun j => ‖Pm f y j‖)
      refine ⟨j, le_antisymm ?_ (norm_le_pi_norm _ j)⟩
      rw [← hj]
      exact (pi_norm_le_iff_of_nonempty _).mpr fun i => Finset.le_sup' (fun j => ‖Pm f y j‖) (Finset.mem_univ i)
    have h2 : x = (‖x‖ : ℂ) • y := by simp only [y, smul_smul]; rw [mul_inv_cancel₀ (by exact_mod_cast hx0), one_smul]
    have h3 : ‖Pm f x j‖ = ‖x‖ ^ d j * ‖Pm f y j‖ := by
      conv_lhs => rw [h2, hsm]
      simp
    calc ‖Pm f u‖ * ‖x‖ ≤ ‖Pm f y j‖ * ‖x‖ := by gcongr; rwa [← hj]
      _ ≤ ‖Pm f y j‖ * ‖x‖ ^ d j := by
          gcongr; exact le_self_pow₀ hx (by have := hd j; omega)
      _ = ‖Pm f x j‖ := by rw [h3]; ring
      _ ≤ _ := norm_le_pi_norm _ j
  have hprop : IsProperMap (Pm f) := by
    rw [isProperMap_iff_tendsto_cocompact]
    refine ⟨hcont, ?_⟩
    obtain ⟨δ, hδ, h⟩ := hb
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    refine Filter.tendsto_atTop_mono' _ ?_ (Filter.Tendsto.const_mul_atTop hδ tendsto_norm_cobounded_atTop)
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with x hx using h x hx
  refine ⟨hfin, hsurj, horb, hprop, fun U hU => ?_⟩
  have hq := hprop.isClosedMap.isQuotientMap hcont hsurj
  rw [← hq.isOpen_preimage]
  have : Pm f ⁻¹' (Pm f '' U) = ⋃ w : W, (fun x => mat w *ᵥ x) ⁻¹' U := by
    ext y
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨w, hw⟩ := (horb y x).mp hxy.symm
      exact ⟨w, by rw [hw]; exact hx⟩
    · rintro ⟨w, hw⟩
      exact ⟨_, hw, ((horb y _).mpr ⟨w, rfl⟩).symm⟩
  rw [this]
  exact isOpen_iUnion fun w => hU.preimage (Continuous.matrix_mulVec continuous_const continuous_id)

/-! ## Section 3.2: systems and systems of parameters -/
/-- the action of `w` on the polynomials: `(w p)(x) = p(w⁻¹ x)` -/
noncomputable def act (w : W) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ := aeval fun s => ∑ j, C (mat w⁻¹ s j) * X j

theorem eval_act (w : W) (p : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) : eval x (act w p) = eval (mat w⁻¹ *ᵥ x) p := by
  rw [act, NCL.eval_aeval]
  exact congrArg (fun y => eval y p) (funext fun s => by simp [mulVec, dotProduct])

/-- the linear form `∑ l_i x_i` -/
noncomputable def lin (l : Fin n → ℂ) : MvPolynomial (Fin n) ℂ := ∑ i, C (l i) * X i

theorem eval_lin (l x : Fin n → ℂ) : eval x (lin l) = l ⬝ᵥ x := by simp [lin, dotProduct]

/-- the linear map `x_i ↦ θ_i` commutes with `W` -/
def Commutes (W : Subgroup (GL (Fin n) ℂ)) (T : Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ (w : W) (l : Fin n → ℂ), aeval T (act w (lin l)) = act w (aeval T (lin l))

theorem inv_mv (w : W) (x : Fin n → ℂ) : mat w⁻¹ *ᵥ (mat w *ᵥ x) = x ∧ mat w *ᵥ (mat w⁻¹ *ᵥ x) = x := by
  constructor
  · rw [mulVec_mulVec, ← show mat (w⁻¹ * w) = mat w⁻¹ * mat w from rfl, inv_mul_cancel, show mat (1 : W) = 1 from rfl, one_mulVec]
  · rw [mulVec_mulVec, ← show mat (w * w⁻¹) = mat w * mat w⁻¹ from rfl, mul_inv_cancel, show mat (1 : W) = 1 from rfl, one_mulVec]

theorem commutes_iff (T : Fin n → MvPolynomial (Fin n) ℂ) :
    Commutes W T ↔ ∀ (w : W) x, (fun s => eval (mat w *ᵥ x) (T s)) = mat w *ᵥ fun s => eval x (T s) := by
  have h1 : ∀ (w : W) l x, eval x (aeval T (act w (lin l))) = l ⬝ᵥ (mat w⁻¹ *ᵥ fun s => eval x (T s)) := fun w l x => by
    rw [NCL.eval_aeval, eval_act, eval_lin]
  have h2 : ∀ (w : W) l x, eval x (act w (aeval T (lin l))) = l ⬝ᵥ fun s => eval (mat w⁻¹ *ᵥ x) (T s) := fun w l x => by
    rw [eval_act, NCL.eval_aeval, eval_lin]
  constructor
  · intro h w x
    have h3 : (mat w⁻¹ *ᵥ fun s => eval (mat w *ᵥ x) (T s)) = fun s => eval x (T s) := by
      funext s
      have := congrArg (eval (mat w *ᵥ x)) (h w (Pi.single s 1))
      rw [h1, h2, (inv_mv w x).1, single_one_dotProduct, single_one_dotProduct] at this
      exact this
    rw [← h3, (inv_mv w _).2]
  · intro h w l
    refine MvPolynomial.funext fun x => ?_
    rw [h1, h2, h w⁻¹ x]

theorem finite_iff_zero (T : Fin n → MvPolynomial (Fin n) ℂ) {N : ℕ} (hT : ∀ s, (T s).IsHomogeneous N) (hN : N ≠ 0) :
    Module.Finite ℂ (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range T)) ↔ ∀ x, (∀ s, eval x (T s) = 0) → x = 0 := by
  refine ⟨fun hfin x hx => ?_, C86.finite_quot⟩
  by_contra hx0
  obtain ⟨s, hs⟩ : ∃ s, x s ≠ 0 := by by_contra h; push Not at h; exact hx0 (funext h)
  obtain ⟨q, hq, h0⟩ := (Algebra.IsIntegral.of_finite ℂ (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range T))).isIntegral (Ideal.Quotient.mk _ (X s))
  have h1 : Polynomial.aeval (X s : MvPolynomial (Fin n) ℂ) q ∈ Ideal.span (Set.range T) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk ℂ, ← Polynomial.aeval_algHom_apply]
    exact h0
  have h2 : ∀ t : ℂ, q.eval (t * x s) = 0 := fun t => by
    have h3 : ∀ p ∈ Ideal.span (Set.range T), eval (t • x) p = 0 := fun p hp => by
      have : Ideal.span (Set.range T) ≤ RingHom.ker (eval (t • x)) := Ideal.span_le.mpr (by
        rintro _ ⟨i, rfl⟩
        change eval (t • x) (T i) = 0
        rw [eval_smul_hom (hT i), hx, mul_zero])
      exact this hp
    have h4 := h3 _ h1
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, eval_X] at h4
    have h5 : (eval (t • x)).comp (algebraMap ℂ (MvPolynomial (Fin n) ℂ)) = RingHom.id ℂ := by ext c; simp [algebraMap_eq]
    rw [h5] at h4; exact h4
  refine hq.ne_zero (Polynomial.funext fun y => ?_)
  have := h2 (y / x s)
  rwa [div_mul_cancel₀ _ hs, ← Polynomial.eval_zero (x := y)] at this

theorem system_iff (T : Fin n → MvPolynomial (Fin n) ℂ) {N : ℕ} (hN : 2 ≤ N) :
    (IsSys W N T ↔ ((∀ s, (T s).IsHomogeneous N) ∧ Module.Finite ℂ (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range T))) ∧ Commutes W T) ∧
    FixT T = {x | ∀ i, eval x (T i - X i) = 0} ∧
    (IsSys W N T → (IsRed T ↔ (Ideal.span (Set.range fun i => T i - X i)).IsRadical)) := by
  have e1 : FixT T = {x | ∀ i, eval x (T i - X i) = 0} := Set.ext fun x => by
    change (fun s => eval x (T s)) = x ↔ _
    simp [_root_.funext_iff, sub_eq_zero]
  refine ⟨?_, e1, fun hT => ?_⟩
  · rw [commutes_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h2, (finite_iff_zero T h2 (by omega)).mpr h3⟩, h1⟩
    · rintro ⟨⟨h2, h3⟩, h1⟩; exact ⟨h1, h2, (finite_iff_zero T h2 (by omega)).mp h3⟩
  · rw [Ideal.isRadical_iff_quotient_reduced]
    have h1 := GSTRONG.reduced_iff hN hT.2.1 hT.2.2
    rw [show Ideal.span (Set.range fun i => T i - X i) = PARKSTRONG.pideal T from rfl, h1, IsRed, e1]
    exact forall₂_congr fun x _ => PARKDEGEN.det_iff T x

end StrongParking.TextSection3
