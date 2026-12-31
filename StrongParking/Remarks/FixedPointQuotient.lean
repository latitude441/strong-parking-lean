/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.TextOnlyMap
public import StrongParking.Remarks.TextSection45

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Place: the paper "The Strong Parking Conjecture for reflection groups".

=== PRINTED TEXT
Proposition 9.3:
For $p \in \mathbb C[s_1, \ldots, s_n]$ the polynomial $p(f_1, \ldots, f_n)$ is in $I_X$ if and only if $p \in J_X$. The map $p \mapsto p(f_1, \ldots, f_n)$ induces an isomorphism
$$\mathbb C[s_1, \ldots, s_n]/J_X \longrightarrow \bigl(\mathbb C[V]/I_X\bigr)^W .$$

=== HAND PROOF
d pi_x(T_X(x) - x) = h G_X(pi(x)), so the coordinates of G_X o pi are in I_X. Conversely let p o pi = sum_j a_j (T_X - id)_j. As T_X - id is equivariant, we can replace the one-form alpha = sum a_j dx_j by its average, which is invariant. By Solomon's theorem alpha = sum_i (q_i o pi) df_i. So p o pi = h sum_i (q_i o pi)(G_X)_i o pi. A class that is invariant modulo I_X contains the average of its elements.
Solomon's theorem under the duality: alpha E is a row of invariant polynomials, so alpha E = beta o pi. At each x the row alpha(x) is 0 on ker J(x): the average of u in ker J(x) over W_x lies in V^{W_x} and in ker J(x), so it is 0, and alpha(x) takes the same value on u and on its average. As J E adj(U) = det(U) = 0 at the points with det U = 0, the row beta adj(U) = alpha E adj(U) is 0 there. The polynomial det U is squarefree, because a line in the direction e_n through a point with n different roots meets its zero set in n different points. So det U divides beta adj(U), that is, beta adj(U) = det(U) c with a polynomial row c. So beta = c U, alpha E = (c o pi) J E, and alpha = (c o pi) J where det E is not 0, hence everywhere.

=== STATEMENTS
* one_forms : in a Setting with a pencil, let alpha be a row of n polynomials on C^n with alpha(wx) w = alpha(x) for all w in W. Then there are polynomials c_i with alpha(x) = c(pi(x)) J(x).
* quotient : let X' be any polynomial map C^n -> C^n, T a polynomial map with the values T_{X'} and G one with the values G_{X'}. Then for each p, p(f_1, ..., f_n) is in the ideal of the T_i - x_i if and only if p is in the ideal of the G_i. If q - q o w is in the first ideal for all w in W, then q is congruent to some p(f_1, ..., f_n) modulo this ideal.

Differences. (1) X' need not be weighted homogeneous. (2) The isomorphism is stated in two parts: the kernel and the image. (3) Solomon's theorem is proved here for the groups with the duality; the paper cites it.

No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed statement.
* one_forms : SAME, for the step of the proof that cites Solomon: an invariant one-form is the sum of the (q_i o pi) df_i. It is for the groups with the condition (D), and it is not the theorem of Solomon for all p-forms and all reflection groups.
* quotient : STRONGER: X is any polynomial map, not only an element of X_k. The kernel J_X and the surjectivity onto the invariant classes are the isomorphism.
-/

set_option autoImplicit false

namespace StrongParking.NewQuotient

open MvPolynomial Module Matrix
open ComplexParking
open Printed
open NCL NCL.CRG NCL.CRG.Rp ComplexParking.WellGen

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}

theorem mats_mul (v w : W) : mat (v * w) = mat v * mat w := rfl

theorem mats_inv (w : W) : mat w⁻¹ * mat w = 1 := by rw [← mats_mul, inv_mul_cancel]; rfl

/-- `J(wx) w = J(x)` -/
theorem jac_act (S : Setting W f d θ ds last h) (w : W) (x : Fin n → ℂ) : Jac f (mat w *ᵥ x) * mat w = Jac f x := by
  let L : Fin n → MvPolynomial (Fin n) ℂ := fun i => ∑ j, C (mat w i j) * X j
  have h1 : ∀ y, Pm L y = mat w *ᵥ y := fun y => funext fun i => by
    simp only [L, Pm, map_sum, map_mul, eval_C, eval_X]; rfl
  have h2 : ∀ y, Jac L y = mat w := fun y => by
    ext i j
    change eval y (pderiv j (∑ l, C (mat w i l) * X l)) = _
    rw [map_sum, map_sum, Finset.sum_eq_single j]
    · simp [Derivation.leibniz]
    · intro l _ hl; simp [Derivation.leibniz, pderiv_X_of_ne hl]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have h3 := TextClaims.jac_comp L f x
  rw [h1, h2] at h3
  rw [← h3]
  congr 1
  funext i
  exact MvPolynomial.funext fun y => by
    rw [NCL.eval_aeval]; exact (congrArg (fun z => eval z (f i)) (h1 y)).trans (S.inv.inv i w y)

/-- a polynomial without a zero is a unit -/
theorem unit_of_no_zero {q : MvPolynomial (Fin n) ℂ} (h : ∀ s, eval s q ≠ 0) : IsUnit q := by
  have h1 := vanishingIdeal_zeroLocus_eq_radical (K := ℂ) (Ideal.span {q})
  have h2 : zeroLocus ℂ (Ideal.span {q}) = ∅ := Set.eq_empty_of_forall_notMem fun s hs => h s (by
    have := hs q (Ideal.mem_span_singleton_self q); rwa [aeval_eq_eval] at this)
  rw [h2] at h1
  have h3 : (Ideal.span {q}).radical = ⊤ := (Ideal.eq_top_iff_one _).mpr (by rw [← h1]; exact fun s hs => absurd hs (Set.notMem_empty s))
  rw [Ideal.radical_eq_top] at h3
  exact Ideal.span_singleton_eq_top.mp h3

theorem line_det (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {Up : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (hUp : ∀ s, Um last M0 M1 s = evm Up s) (s : Fin n → ℂ) (t : ℂ) :
    eval (s + t • en last) Up.det = ((-(Um last M0 M1 s)).charpoly).eval t := by
  have h1 : eval (s + t • en last) Up.det = (Um last M0 M1 (s + t • en last)).det := by
    rw [hUp]; exact (eval (s + t • en last)).map_det Up
  rw [h1, (lemma_linear S hM).2.2.2.2.1, Matrix.eval_charpoly, sub_neg_eq_add, add_comm, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]

/-- the polynomial `det U` has no multiple factor -/
theorem det_squarefree (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {Up : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (hUp : ∀ s, Um last M0 M1 s = evm Up s) : Squarefree Up.det := by
  rintro q ⟨r, hr⟩
  -- the restrictions to the lines in the direction of the last coordinate
  have hline : ∀ s, ∃ qs rs : Polynomial ℂ, (∀ t, qs.eval t = eval (s + t • en last) q) ∧ (-(Um last M0 M1 s)).charpoly = qs * qs * rs := fun s => by
    obtain ⟨qs, h1⟩ := line_poly q s (en last)
    obtain ⟨rs, h2⟩ := line_poly r s (en last)
    exact ⟨qs, rs, h1, Polynomial.funext fun t => by rw [← line_det S hM hUp, hr, Polynomial.eval_mul, Polynomial.eval_mul, h1, h2, map_mul, map_mul]⟩
  have hgen : ∀ s ∈ Ug last M0 M1, ∀ t, eval (s + t • en last) q = eval s q := fun s hs t => by
    obtain ⟨qs, rs, h1, h2⟩ := hline s
    have hmon := Matrix.charpoly_monic (-(Um last M0 M1 s))
    have hq0 : qs ≠ 0 := fun h0 => hmon.ne_zero (by rw [h2, h0, zero_mul, zero_mul])
    have h3 : ∀ a, ¬ qs.IsRoot a := fun a ha => by
      have h4 : (Rm last M0 M1 s).Nodup := hs
      rw [Rm, rm_char, h2] at h4
      have h5 : qs * qs * rs ≠ 0 := h2 ▸ hmon.ne_zero
      rw [Polynomial.roots_mul h5, Polynomial.roots_mul (left_ne_zero_of_mul h5)] at h4
      have h6 := Multiset.nodup_iff_count_le_one.mp h4 a
      have h7 : 1 ≤ qs.roots.count a := Multiset.one_le_count_iff_mem.mpr ((Polynomial.mem_roots hq0).mpr ha)
      rw [Multiset.count_add, Multiset.count_add] at h6; omega
    have h8 : qs.degree = 0 := by
      by_contra hd
      obtain ⟨a, ha⟩ := IsAlgClosed.exists_root qs hd
      exact h3 a ha
    have h9 := Polynomial.eq_C_of_degree_eq_zero h8
    have e0 := h1 0
    rw [zero_smul, add_zero] at e0
    rw [← h1, ← e0, h9, Polynomial.eval_C, Polynomial.eval_C]
  have hall : ∀ (s : Fin n → ℂ) (t : ℂ), eval (s + t • en last) q = eval s q := fun s t => by
    obtain ⟨-, -, hd, -⟩ := lemma_monodromy_three S hM
    have hc1 : Continuous fun s : Fin n → ℂ => eval (s + t • en last) q := (MvPolynomial.continuous_eval q).comp (by fun_prop)
    exact congrFun (hc1.ext_on hd (MvPolynomial.continuous_eval q) fun s hs => hgen s hs t) s
  refine unit_of_no_zero fun s h0 => ?_
  obtain ⟨qs, rs, h1, h2⟩ := hline s
  refine (Matrix.charpoly_monic (-(Um last M0 M1 s))).ne_zero ?_
  have h3 : qs = 0 := Polynomial.funext fun t => by rw [h1, hall, h0, Polynomial.eval_zero]
  rw [h2, h3, zero_mul, zero_mul]

theorem dvd_of_zero (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {Up : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (hUp : ∀ s, Um last M0 M1 s = evm Up s)
    {p : MvPolynomial (Fin n) ℂ} (hp : ∀ s, (Um last M0 M1 s).det = 0 → eval s p = 0) : Up.det ∣ p := by
  have h1 : p ∈ vanishingIdeal ℂ (zeroLocus ℂ (Ideal.span {Up.det})) := by
    intro s hs
    have h2 := hs Up.det (Ideal.mem_span_singleton_self _)
    rw [aeval_eq_eval] at h2 ⊢
    refine hp s ?_
    rw [hUp]; exact ((eval s).map_det Up).symm.trans h2
  rw [vanishingIdeal_zeroLocus_eq_radical] at h1
  obtain ⟨m, hm⟩ := h1
  rw [Ideal.mem_span_singleton] at hm
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rw [pow_zero] at hm; exact (isUnit_of_dvd_one hm).dvd
  · exact ((det_squarefree S hM hUp).dvd_pow_iff_dvd hm0.ne').mp hm

/-- **the invariant one-forms** (Solomon): if `α = ∑ α_j dx_j` is invariant under `W`, then `α = ∑ (c_i ∘ π) df_i` with polynomials `c_i` -/
theorem one_forms (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {α : Fin n → MvPolynomial (Fin n) ℂ} (hα : ∀ (w : W) x, Pm α (mat w *ᵥ x) ᵥ* mat w = Pm α x) :
    ∃ c : Fin n → MvPolynomial (Fin n) ℂ, ∀ x, Pm α x = Pm c (Pm f x) ᵥ* Jac f x := by
  classical
  haveI := S.fin.finite
  haveI := Fintype.ofFinite W
  obtain ⟨-, ⟨Ep, hEp⟩, ⟨Up, hUp⟩, hJE, -, hEact, -⟩ := lemma_linear S hM
  -- `α E` is a function of the invariants
  have hb : ∀ k, ∃ β, ∑ i, α i * Ep i k = aeval f β := fun k => S.inv.gen _ fun w x => by
    have h1 : ∀ y, eval y (∑ i, α i * Ep i k) = (Pm α y ᵥ* Em f θ M1 y) k := fun y => by
      rw [map_sum, hEp]; exact Finset.sum_congr rfl fun i _ => map_mul _ _ _
    rw [h1, h1, hEact, ← vecMul_vecMul, hα]
  choose β hβ using hb
  have hβ' : ∀ x, Pm β (Pm f x) = Pm α x ᵥ* Em f θ M1 x := fun x => funext fun k => by
    have h1 := congrArg (eval x) (hβ k)
    rw [NCL.eval_aeval, map_sum] at h1
    refine h1.symm.trans ?_
    rw [hEp]; exact Finset.sum_congr rfl fun i _ => map_mul _ _ _
  -- `α(x)` kills the kernel of `J(x)`
  have hker : ∀ x u, Jac f x *ᵥ u = 0 → Pm α x ⬝ᵥ u = 0 := fun x u hu => by
    let F : Finset W := Finset.univ.filter fun w => mat w *ᵥ x = x
    have hF : (F.card : ℂ) ≠ 0 := by
      have : (1 : W) ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [show mat (1 : W) = 1 from rfl, one_mulVec]⟩
      exact_mod_cast (Finset.card_pos.mpr ⟨1, this⟩).ne'
    let ub : Fin n → ℂ := ∑ w ∈ F, mat w *ᵥ u
    have h1 : ub ∈ VW W x := fun v hv => by
      rw [mulVec_sum]
      refine Finset.sum_bij (fun w _ => v * w) (fun w hw => ?_) (fun w _ w' _ hww => mul_left_cancel hww) (fun w hw => ⟨v⁻¹ * w, ?_, by group⟩) fun w _ => by rw [mats_mul, mulVec_mulVec]
      · have := (Finset.mem_filter.mp hw).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [mats_mul, ← mulVec_mulVec, this, hv]⟩
      · have := (Finset.mem_filter.mp hw).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [mats_mul, ← mulVec_mulVec, this]
        conv_lhs => rw [← hv]
        rw [mulVec_mulVec, mats_inv, one_mulVec]
    have h2 : Jac f x *ᵥ ub = 0 := by
      rw [mulVec_sum]
      refine Finset.sum_eq_zero fun w hw => ?_
      have h3 := jac_act S w x
      rw [(Finset.mem_filter.mp hw).2] at h3
      rw [mulVec_mulVec, h3, hu]
    have h3 := (lemma_average S.fin.finite S.inv S.fields x).2.1 ub h1 h2
    have h4 : Pm α x ⬝ᵥ ub = F.card * (Pm α x ⬝ᵥ u) := by
      rw [dotProduct_sum, Finset.sum_congr rfl fun w hw => ?_, Finset.sum_const, nsmul_eq_mul]
      have h5 := hα w x
      rw [(Finset.mem_filter.mp hw).2] at h5
      rw [dotProduct_mulVec, h5]
    rw [h3, dotProduct_zero] at h4
    exact (mul_eq_zero.mp h4.symm).resolve_left hF
  -- division by the determinant
  have hdiv : ∀ k, Up.det ∣ ∑ i, β i * Up.adjugate i k := fun k => dvd_of_zero S hM hUp fun s hs => by
    obtain ⟨x, rfl⟩ := (inv_facts S).2.1 s
    have h1 : eval (Pm f x) (∑ i, β i * Up.adjugate i k) = (Pm β (Pm f x) ᵥ* (Um last M0 M1 (Pm f x)).adjugate) k := by
      rw [map_sum, hUp, show (evm Up (Pm f x)).adjugate = evm Up.adjugate (Pm f x) from ((eval (Pm f x)).map_adjugate Up).symm]
      exact Finset.sum_congr rfl fun i _ => map_mul _ _ _
    rw [h1, hβ', vecMul_vecMul]
    refine hker x _ ?_
    funext i
    have h2 : Jac f x * (Em f θ M1 x * (Um last M0 M1 (Pm f x)).adjugate) = 0 := by rw [← mul_assoc, hJE, mul_adjugate, hs, zero_smul]
    exact congrFun (congrFun h2 i) k
  choose c hc using hdiv
  refine ⟨c, fun x => ?_⟩
  have hD0 : Up.det ≠ 0 := (det_squarefree S hM hUp).ne_zero
  -- away from the zeros of the determinant
  have key : ∀ x, (Um last M0 M1 (Pm f x)).det ≠ 0 → Pm α x = Pm c (Pm f x) ᵥ* Jac f x := fun x hx => by
    have h1 : Pm β (Pm f x) ᵥ* (Um last M0 M1 (Pm f x)).adjugate = (Um last M0 M1 (Pm f x)).det • Pm c (Pm f x) := funext fun k => by
      have h2 := congrArg (eval (Pm f x)) (hc k)
      rw [map_sum, map_mul] at h2
      rw [hUp, show (evm Up (Pm f x)).adjugate = evm Up.adjugate (Pm f x) from ((eval (Pm f x)).map_adjugate Up).symm, show (evm Up (Pm f x)).det = eval (Pm f x) Up.det from ((eval (Pm f x)).map_det Up).symm]
      refine Eq.trans ?_ h2
      change ∑ i, eval (Pm f x) (β i) * eval (Pm f x) (Up.adjugate i k) = _
      exact Finset.sum_congr rfl fun i _ => (map_mul (eval (Pm f x)) (β i) (Up.adjugate i k)).symm
    have h2 : Pm β (Pm f x) = Pm c (Pm f x) ᵥ* Um last M0 M1 (Pm f x) := by
      have h3 := congrArg (· ᵥ* Um last M0 M1 (Pm f x)) h1
      simp only [vecMul_vecMul, adjugate_mul, vecMul_smul, vecMul_one, smul_vecMul] at h3
      have h4 := congrArg ((Um last M0 M1 (Pm f x)).det⁻¹ • ·) h3
      simpa only [smul_smul, inv_mul_cancel₀ hx, one_smul] using h4
    rw [hβ', ← hJE, ← vecMul_vecMul] at h2
    have hE : IsUnit (Em f θ M1 x).det := isUnit_iff_ne_zero.mpr fun h0 => hx (by rw [← hJE, det_mul, h0, mul_zero])
    have h5 := congrArg (· ᵥ* (Em f θ M1 x)⁻¹) h2
    simpa only [vecMul_vecMul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hE, vecMul_one, Matrix.mul_one] using h5
  funext j
  have h1 : α j = ∑ i, aeval f (c i) * pderiv j (f i) := by
    have h2 : (aeval f Up.det) * (α j - ∑ i, aeval f (c i) * pderiv j (f i)) = 0 := MvPolynomial.funext fun y => by
      rw [map_mul, map_zero, NCL.eval_aeval]
      by_cases hy : (Um last M0 M1 (Pm f y)).det = 0
      · have : eval (Pm f y) Up.det = 0 := by rw [← hy, hUp]; exact (eval (Pm f y)).map_det Up
        rw [show (fun i => eval y (f i)) = Pm f y from rfl, this, zero_mul]
      · refine mul_eq_zero_of_right _ ?_
        rw [map_sub, map_sum, sub_eq_zero]
        refine (congrFun (key y hy) j).trans ?_
        change ∑ i, Pm c (Pm f y) i * Jac f y i j = _
        exact Finset.sum_congr rfl fun i _ => by rw [map_mul, NCL.eval_aeval]; rfl
    refine sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left fun h0 => hD0 ?_)
    refine MvPolynomial.funext fun s => ?_
    obtain ⟨y, rfl⟩ := (inv_facts S).2.1 s
    have := congrArg (eval y) h0
    rwa [NCL.eval_aeval, map_zero] at this
  change eval x (α j) = _
  rw [h1, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, NCL.eval_aeval]; rfl

/-- the composition of a polynomial with an element of `W` -/
noncomputable def cmp (w : W) (p : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℂ := aeval (fun i => ∑ j, C (mat w i j) * X j) p

theorem eval_cmp (w : W) (p : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) : eval x (cmp w p) = eval (mat w *ᵥ x) p := by
  rw [cmp, NCL.eval_aeval]
  congr 2
  funext i
  simp only [map_sum, map_mul, eval_C, eval_X]; rfl

/-- **the quotient of the scheme of the fixed points by `W`**: let `T = T_X`. An invariant `p(f_1, .., f_n)` lies in the ideal of the coordinates of `T - id` if and only if `p` lies in the ideal of the coordinates of `G_X`; and
each `q` whose class modulo the first ideal is invariant under `W` is congruent to an invariant. So `(ℂ[V]/(T - id))^W = ℂ[s]/(G_X)` -/
theorem quotient (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {X' T G : Fin n → MvPolynomial (Fin n) ℂ}
    (hT : ∀ x, Pm T x = TX f θ h M1 X' x) (hG : IsPoly G (GX last M0 M1 X')) :
    (∀ p : MvPolynomial (Fin n) ℂ, (aeval f p : MvPolynomial (Fin n) ℂ) ∈ Ideal.span (Set.range fun i => T i - X i) ↔ p ∈ Ideal.span (Set.range G)) ∧
    ∀ q : MvPolynomial (Fin n) ℂ, (∀ w : W, cmp w q - q ∈ Ideal.span (Set.range fun i => T i - X i)) → ∃ p : MvPolynomial (Fin n) ℂ, q - aeval f p ∈ Ideal.span (Set.range fun i => T i - X i) := by
  classical
  haveI := S.fin.finite
  haveI := Fintype.ofFinite W
  have hh : (h : ℂ) ≠ 0 := by exact_mod_cast S.h_pos.ne'
  have hN : (Fintype.card W : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  obtain ⟨-, -, -, hJE, -, hEact, -, -, hid, -⟩ := lemma_linear S hM
  -- `J (T - id) = h G(π)`
  have hJT : ∀ x, Jac f x *ᵥ (Pm T x - x) = (h : ℂ) • Pm G (Pm f x) := fun x => by
    have h1 : Jac f x *ᵥ x = (h : ℂ) • (Um last M0 M1 (Pm f x) *ᵥ en last) := by
      have h2 : Jac f x *ᵥ ((h : ℂ) • (Em f θ M1 x *ᵥ en last)) = (h : ℂ) • (Um last M0 M1 (Pm f x) *ᵥ en last) := by rw [mulVec_smul, mulVec_mulVec, hJE]
      rwa [← hid x] at h2
    rw [mulVec_sub, h1, hT, TX, mulVec_smul, mulVec_mulVec, hJE, ← smul_sub, hG]; rfl
  have hTact : ∀ (w : W) x, Pm T (mat w *ᵥ x) = mat w *ᵥ Pm T x := fun w x => by
    rw [hT, hT, TX, TX, hEact, show Pm f (mat w *ᵥ x) = Pm f x from funext fun i => S.inv.inv i w x, mulVec_smul, mulVec_mulVec]
  have hGmem : ∀ i, aeval f (G i) ∈ Ideal.span (Set.range fun i => T i - X i) := fun i => by
    have h1 : aeval f (G i) = ∑ j, (C ((h : ℂ)⁻¹) * pderiv j (f i)) * (T j - X j) := MvPolynomial.funext fun x => by
      have h2 := congrFun (hJT x) i
      rw [NCL.eval_aeval, map_sum]
      have h3 : eval (fun i => eval x (f i)) (G i) = (h : ℂ)⁻¹ * (Jac f x *ᵥ (Pm T x - x)) i := by rw [h2, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hh]; rfl
      rw [h3, mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul, map_mul, map_sub, eval_C, eval_X, mul_assoc]; rfl
    rw [h1]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  refine ⟨fun p => ⟨fun hp => ?_, fun hp => ?_⟩, fun q hq => ?_⟩
  · obtain ⟨a, ha⟩ := (Ideal.mem_span_range_iff_exists_fun).mp hp
    -- the average of the coefficients
    let α : Fin n → MvPolynomial (Fin n) ℂ := fun j => C ((Fintype.card W : ℂ)⁻¹) * ∑ w : W, ∑ i, C (mat w i j) * cmp w (a i)
    have hαe : ∀ x, Pm α x = (Fintype.card W : ℂ)⁻¹ • ∑ w : W, Pm a (mat w *ᵥ x) ᵥ* mat w := fun x => funext fun j => by
      change eval x (C _ * _) = _
      rw [map_mul, eval_C, map_sum, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, eval_C, eval_cmp, mul_comm]; rfl
    have hαi : ∀ (w : W) x, Pm α (mat w *ᵥ x) ᵥ* mat w = Pm α x := fun v x => by
      rw [hαe, hαe, smul_vecMul, sum_vecMul]
      congr 1
      refine Fintype.sum_equiv (Equiv.mulRight v) _ _ fun w => ?_
      rw [vecMul_vecMul, mulVec_mulVec, ← mats_mul]; rfl
    obtain ⟨c, hc⟩ := one_forms S hM hαi
    refine (Ideal.mem_span_range_iff_exists_fun).mpr ⟨fun i => C (h : ℂ) * c i, MvPolynomial.funext fun s => ?_⟩
    obtain ⟨x, rfl⟩ := (inv_facts S).2.1 s
    have h1 : ∀ y, eval (Pm f y) p = Pm a y ⬝ᵥ (Pm T y - y) := fun y => by
      have h2 := congrArg (eval y) ha
      rw [NCL.eval_aeval, map_sum] at h2
      refine h2.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [map_mul, map_sub, eval_X]; rfl
    have h2 : ∀ w : W, eval (Pm f x) p = (Pm a (mat w *ᵥ x) ᵥ* mat w) ⬝ᵥ (Pm T x - x) := fun w => by
      have h3 := h1 (mat w *ᵥ x)
      rw [show Pm f (mat w *ᵥ x) = Pm f x from funext fun i => S.inv.inv i w x, hTact, ← mulVec_sub] at h3
      rw [h3, dotProduct_mulVec]
    have h3 : eval (Pm f x) p = Pm α x ⬝ᵥ (Pm T x - x) := by
      rw [hαe, smul_dotProduct, sum_dotProduct, Finset.sum_congr rfl fun w _ => (h2 w).symm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul, inv_mul_cancel_left₀ hN]
    rw [h3, hc, ← dotProduct_mulVec, hJT, map_sum, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, eval_C, Pi.smul_apply, smul_eq_mul]
    change (h : ℂ) * Pm c (Pm f x) i * Pm G (Pm f x) i = _
    ring
  · refine (Ideal.span_le.mpr ?_ : Ideal.span (Set.range G) ≤ (Ideal.span (Set.range fun i => T i - X i)).comap (aeval f : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom) hp
    rintro _ ⟨i, rfl⟩; exact hGmem i
  · let qb : MvPolynomial (Fin n) ℂ := C ((Fintype.card W : ℂ)⁻¹) * ∑ w : W, cmp w q
    have h1 : ∀ (v : W) x, eval (mat v *ᵥ x) qb = eval x qb := fun v x => by
      simp only [qb, map_mul, eval_C, map_sum, eval_cmp]
      congr 1
      refine Fintype.sum_equiv (Equiv.mulRight v) _ _ fun w => ?_
      rw [mulVec_mulVec, ← mats_mul]; rfl
    obtain ⟨p, hp⟩ := S.inv.gen qb h1
    refine ⟨p, ?_⟩
    rw [← hp]
    have h2 : q - qb = -(C ((Fintype.card W : ℂ)⁻¹) * ∑ w : W, (cmp w q - q)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub, ← mul_assoc]
      have h3 : C ((Fintype.card W : ℂ)⁻¹) * ((Fintype.card W : ℕ) : MvPolynomial (Fin n) ℂ) = 1 := by
        rw [← map_natCast (C : ℂ →+* MvPolynomial (Fin n) ℂ), ← map_mul, inv_mul_cancel₀ hN, map_one]
      rw [h3, one_mul]; ring
    rw [h2]
    exact neg_mem (Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun w _ => hq w))

end StrongParking.NewQuotient
