/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.TextOnlyMap

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Paper: "The Strong Parking Conjecture for reflection groups".

=== PRINTED TEXT
* Section 13.3, third paragraph (change_invariants) :
We now show that $\sys$ depends on the choice of the basic invariants only through a factor. Let $f'_1, \ldots, f'_n$ be other basic invariants. By Lemma 4.2, $d_i < h$ for $i < n$. So $f'_i$ is a polynomial in $f_1, \ldots, f_{n-1}$ for $i < n$, and $f'_n = \lambda f_n + p(f_1, \ldots, f_{n-1})$ with $\lambda \in \C^*$. Hence the lines in the direction $e_n$ are the same for both choices, and each root $t$ of $\pi(x)$ is replaced by $\lambda t$. If $x$ moves with the velocity $\lambda^k\sys(x)$, then $\lambda t$ moves with the speed $\lambda^{k+1}ht^{k+1} = h(\lambda t)^{k+1}$. So $\sys$ is replaced by $\lambda^k\sys$.

=== HAND PROOF
Both systems have the same degrees up to order, d_i < h for i < n, and h is the last degree, so h' = h and the last indices agree (degrees_top). A homogeneous invariant is a weighted homogeneous polynomial in f_1, .., f_n (wh_rep'). For a weight below h the variable s_n does not occur, and for the weight h it occurs only in a term l s_n (wh_last). The same holds for f in terms of f', so l != 0. So pi'(x) = q(pi(x)) with q(s + t e_n) = q(s) + l t e_n, and t is a root of pi(x) if and only if l t is a root of pi'(x). The derivative of q maps e_n to l e_n, and q changes the discriminant to the discriminant. The matrices U and U' are related by this change, and the display for Theta gives Theta' = l^k Theta.

=== STATEMENTS
* change_invariants: for two settings of the same group W with any basic invariants, basic fields and pencils: the last index and h agree, f'_i is a polynomial in f_1, .., f_(n-1) for i != last, f'_n = l f_n + p(f_1, .., f_(n-1)) with l != 0, t is a root of pi(x) if and only if l t is a root of pi'(x), and Theta' = l^k Theta for every k. NoLast p says that the last variable does not occur in p.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed sentence.
* change_invariants : SAME.
-/

set_option autoImplicit false
set_option linter.all false

namespace StrongParking.TextClaims

open MvPolynomial Module Matrix
open ComplexParking ComplexParking.Printed
open NCL NCL.CRG NCL.CRG.Rp

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}

/-- a homogeneous invariant is a weighted homogeneous polynomial in the basic invariants -/
theorem wh_rep' (hf : ∀ i, (f i).IsHomogeneous (d i)) {m : ℕ} {g q : MvPolynomial (Fin n) ℂ} (hg : g.IsHomogeneous m) (hq : g = aeval f q) :
    ∃ ψ : MvPolynomial (Fin n) ℂ, ψ.IsWeightedHomogeneous d m ∧ g = aeval f ψ := by
  classical
  have key : ∀ q : MvPolynomial (Fin n) ℂ, homogeneousComponent m (aeval f q) = aeval f (weightedHomogeneousComponent d m q) := by
    intro q
    rw [q.as_sum, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h1 : (monomial e (q.coeff e)).IsWeightedHomogeneous d (Finsupp.weight d e) := isWeightedHomogeneous_monomial _ _ _ rfl
    have h2 : (aeval f (monomial e (q.coeff e))).IsHomogeneous (Finsupp.weight d e) := by
      rw [aeval_monomial]
      have h3 : (e.prod fun i k => f i ^ k).IsHomogeneous (Finsupp.weight d e) := by
        rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.prod]
        refine IsHomogeneous.prod _ _ _ fun i _ => ?_
        rw [smul_eq_mul, mul_comm]; exact (hf i).pow _
      have h4 := (isHomogeneous_C (Fin n) (q.coeff e)).mul h3
      rwa [zero_add] at h4
    rw [homogeneousComponent_of_mem h2, weightedHomogeneousComponent_of_mem h1]
    split_ifs <;> simp
  refine ⟨weightedHomogeneousComponent d m q, weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_⟩
  rw [← key, ← hq, homogeneousComponent_of_mem hg, if_pos rfl]

theorem noLast_of_supp {p : MvPolynomial (Fin n) ℂ} (H : ∀ u ∈ p.support, u last = 0) : NoLast last p := by
  intro s t
  rw [eval_eq', eval_eq']
  refine Finset.sum_congr rfl fun u hu => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i = last
  · rw [hi, H u hu, pow_zero, pow_zero]
  · congr 1; simp [en, Pi.single_apply, hi]

/-- a weighted homogeneous polynomial of a weight at most `d_n`: the last variable occurs only in a term `λ s_n`, and only for the weight `d_n` -/
theorem wh_last (hd : ∀ i, 0 < d i) {m : ℕ} (hm : m ≤ d last) {q : MvPolynomial (Fin n) ℂ} (hq : q.IsWeightedHomogeneous d m) :
    ∃ (l : ℂ) (p : MvPolynomial (Fin n) ℂ), NoLast last p ∧ q = C l * X last + p ∧ (m < d last → l = 0) := by
  classical
  have hsupp : ∀ u ∈ q.support, u last ≠ 0 → m = d last ∧ u = Finsupp.single last 1 := by
    intro u hu h0
    have h1 : ∑ i, u i * d i = m := by
      have := hq (MvPolynomial.mem_support_iff.mp hu)
      rw [← this, Finsupp.weight_apply, Finsupp.sum_fintype]
      · rfl
      · intro i; simp
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)] at h1
    have h2 : d last ≤ u last * d last := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h0)
    have h3 : ∑ i ∈ Finset.univ.erase last, u i * d i = 0 := by omega
    have h4 : u last * d last = 1 * d last := by omega
    have h5 := Nat.eq_of_mul_eq_mul_right (hd last) h4
    refine ⟨by omega, Finsupp.ext fun i => ?_⟩
    by_cases hi : i = last
    · rw [hi, h5]; simp
    · have := Finset.sum_eq_zero_iff.mp h3 i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
      have h6 := (Nat.mul_eq_zero.mp this).resolve_right (hd i).ne'
      rw [h6]; simp [Finsupp.single_apply, Ne.symm hi]
  refine ⟨q.coeff (Finsupp.single last 1), q - C (q.coeff (Finsupp.single last 1)) * X last, noLast_of_supp fun u hu => ?_, by ring, fun hlt => ?_⟩
  · by_contra h0
    have hne : u ≠ Finsupp.single last 1 := by
      rintro rfl
      refine MvPolynomial.mem_support_iff.mp hu ?_
      rw [coeff_sub, coeff_C_mul, coeff_X]; simp
    have h1 : u ∈ q.support := by
      rw [MvPolynomial.mem_support_iff] at hu ⊢
      rw [coeff_sub, coeff_C_mul, coeff_X', if_neg (Ne.symm hne)] at hu
      simpa using hu
    exact hne (hsupp u h1 h0).2
  · by_contra h0
    have := (hsupp _ (MvPolynomial.mem_support_iff.mpr h0) (by simp)).1
    omega

theorem degrees_top (S : Setting W f d θ ds last h) {f' : Fin n → MvPolynomial (Fin n) ℂ} {d' : Fin n → ℕ} {θ' : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds' : Fin n → ℕ} {last' : Fin n} {h' : ℕ}
    (S' : Setting W f' d' θ' ds' last' h') : last' = last ∧ h' = h := by
  have hl : last' = last := le_antisymm (S.le_last _) (S'.le_last _)
  subst hl
  refine ⟨rfl, ?_⟩
  obtain ⟨σ, hσ⟩ := degrees_perm S.crg ⟨f, S.inv⟩ ⟨f', S'.inv⟩
  obtain ⟨τ, hτ⟩ := degrees_perm S.crg ⟨f', S'.inv⟩ ⟨f, S.inv⟩
  have h1 := S.mono (S.le_last (σ last'))
  have h2 := S'.mono (S.le_last (τ last'))
  rw [← hσ] at h1; rw [← hτ] at h2
  rw [S.top, S'.top]; omega

/-- the other basic invariants as polynomials in the first ones -/
theorem rep (S : Setting W f d θ ds last h) {f' : Fin n → MvPolynomial (Fin n) ℂ} {d' : Fin n → ℕ} {θ' : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds' : Fin n → ℕ}
    (S' : Setting W f' d' θ' ds' last h) :
    ∃ (q p : Fin n → MvPolynomial (Fin n) ℂ) (l : ℂ), (∀ i, f' i = aeval f (q i)) ∧ (∀ i, NoLast last (p i)) ∧ (∀ i, i ≠ last → q i = p i) ∧ q last = C l * X last + p last := by
  have hd := (inv_facts S).2.2.2
  have H : ∀ i, ∃ (q p : MvPolynomial (Fin n) ℂ) (l : ℂ), f' i = aeval f q ∧ NoLast last p ∧ q = C l * X last + p ∧ (i ≠ last → q = p) := by
    intro i
    obtain ⟨q, hq⟩ := S.inv.gen (f' i) (S'.inv.inv i)
    obtain ⟨ψ, h1, h2⟩ := wh_rep' S.inv.hom (S'.inv.hom i) hq
    have h3 : d' i ≤ d last := by rw [← S.top, S'.top]; exact S'.mono (S'.le_last i)
    obtain ⟨l, p, h4, h5, h6⟩ := wh_last hd h3 h1
    refine ⟨ψ, p, l, h2, h4, h5, fun hi => ?_⟩
    have h7 : d' i < d last := by
      rw [← S.top]; exact ((StrongParking.lemma_codeg S').1 i (lt_of_le_of_ne (S'.le_last i) hi)).1
    rw [h5, h6 h7]; simp
  choose q p l h1 h2 h3 h4 using H
  exact ⟨q, p, l last, h1, h2, h4, h3 last⟩

theorem Pm_line {q p : Fin n → MvPolynomial (Fin n) ℂ} {l : ℂ} (hp : ∀ i, NoLast last (p i)) (h1 : ∀ i, i ≠ last → q i = p i) (h2 : q last = C l * X last + p last) (s : Fin n → ℂ) (t : ℂ) :
    Pm q (s + t • en last) = Pm q s + (l * t) • en last := by
  funext i
  have h3 := hp i s t
  by_cases hi : i = last
  · subst hi
    change eval (s + t • en i) (q i) = eval s (q i) + l * t * en i i
    have h4 : (s + t • en i) i = s i + t := by simp [en]
    rw [h2, map_add, map_add, map_mul, map_mul, eval_C, eval_C, eval_X, eval_X, h3, h4]
    simp only [en, Pi.single_eq_same]; ring
  · change eval (s + t • en last) (q i) = eval s (q i) + l * t * en last i
    rw [h1 i hi, h3]; simp [en, Pi.single_apply, hi]

theorem jac_line {q : Fin n → MvPolynomial (Fin n) ℂ} {l : ℂ} (H : ∀ (s : Fin n → ℂ) (t : ℂ), Pm q (s + t • en last) = Pm q s + (l * t) • en last) (s : Fin n → ℂ) :
    (∀ t : ℂ, Jac q (s + t • en last) = Jac q s) ∧ Jac q s *ᵥ en last = l • en last := by
  refine ⟨fun t => Matrix.mulVec_injective (funext fun u => funext fun i => ?_), funext fun i => ?_⟩
  · rw [jac_de, jac_de]
    have h1 := (line_deriv (s + t • en last) u (q i))
    have h2 := (line_deriv s u (q i)).add_const (((l * t) • en last) i)
    refine h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun a => ?_))
    have := congrFun (H (s + a • u) t) i
    change eval (s + t • en last + a • u) (q i) = eval (s + a • u) (q i) + _
    rw [add_right_comm]; exact this
  · rw [jac_de]
    have h1 := line_deriv s (en last) (q i)
    have h2 : HasDerivAt (fun a : ℂ => eval s (q i) + (l * a) * en last i) (l * en last i) 0 := by
      have := (((hasDerivAt_id (0 : ℂ)).const_mul l).mul_const (en last i)).const_add (eval s (q i))
      simpa using this
    refine h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun a => ?_))
    exact congrFun (H s a) i

theorem jac_inv {q q' : Fin n → MvPolynomial (Fin n) ℂ} (H : ∀ s, Pm q' (Pm q s) = s) (s : Fin n → ℂ) : Jac q' (Pm q s) * Jac q s = 1 := by
  rw [← jac_comp]
  have : (fun i => aeval q (q' i)) = fun i => X i := funext fun i => pext fun s => by
    rw [NCL.eval_aeval, eval_X]; exact congrFun (H s) i
  rw [this]
  refine Matrix.mulVec_injective (funext fun u => funext fun i => ?_)
  rw [jac_de, de_X', one_mulVec]

/-- **Section 13.3, before Proposition 13.3.** Other basic invariants change `Θ` only by a factor `λ^k`, and each root `t` of `π(x)` by the factor `λ`. -/
theorem change_invariants (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {f' : Fin n → MvPolynomial (Fin n) ℂ} {d' : Fin n → ℕ} {θ' : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds' : Fin n → ℕ}
    {last' : Fin n} {h' : ℕ} {M0' M1' : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (S' : Setting W f' d' θ' ds' last' h') (hM' : IsPencil f' θ' last' M0' M1') :
    last' = last ∧ h' = h ∧ ∃ (p : Fin n → MvPolynomial (Fin n) ℂ) (l : ℂ), l ≠ 0 ∧ (∀ i, NoLast last (p i)) ∧ (∀ i, i ≠ last → f' i = aeval f (p i)) ∧ f' last = C l * f last + aeval f (p last) ∧
      (∀ x t, IsRt W f last (Pm f x) t ↔ IsRt W f' last' (Pm f' x) (l * t)) ∧
      ∀ k x, Theta f' θ' last' h' M0' M1' k x = l ^ k • Theta f θ last h M0 M1 k x := by
  obtain ⟨rfl, rfl⟩ := degrees_top S S'
  refine ⟨rfl, rfl, ?_⟩
  obtain ⟨q, p, l, hq, hp, hqp, hql⟩ := rep S S'
  obtain ⟨q', p', l', hq', hp', hqp', hql'⟩ := rep S' S
  have L := Pm_line hp hqp hql
  have L' := Pm_line hp' hqp' hql'
  have F1 : ∀ x, Pm f' x = Pm q (Pm f x) := fun x => funext fun i => by rw [Pm, hq i, NCL.eval_aeval]; rfl
  have F2 : ∀ x, Pm f x = Pm q' (Pm f' x) := fun x => funext fun i => by rw [Pm, hq' i, NCL.eval_aeval]; rfl
  have I1 : ∀ s, Pm q' (Pm q s) = s := fun s => by obtain ⟨x, rfl⟩ := (inv_facts S).2.1 s; rw [← F1, ← F2]
  have I2 : ∀ s, Pm q (Pm q' s) = s := fun s => by obtain ⟨x, rfl⟩ := (inv_facts S').2.1 s; rw [← F2, ← F1]
  have hll : l' * l = 1 := by
    have h1 := I1 (0 + (1 : ℂ) • en last')
    rw [L, L', I1] at h1
    have := congrFun h1 last'
    simpa [en] using this
  have hl : l ≠ 0 := right_ne_zero_of_mul_eq_one hll
  obtain ⟨-, ⟨Ep, hEp⟩, -, hJ, hU, -⟩ := StrongParking.lemma_linear S hM
  obtain ⟨-, ⟨Ep', hEp'⟩, -, hJ', -, -⟩ := StrongParking.lemma_linear S' hM'
  have J1 : ∀ x, Jac f' x = Jac q (Pm f x) * Jac f x := fun x => by rw [← jac_comp]; congr 1; exact funext hq
  let B : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ := fun s => l • (Jac q (Pm q' s) * Um last' M0 M1 (Pm q' s) * Jac q' s)
  let Q : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ) := Matrix.of fun i j => aeval f' (pderiv j (q' i))
  let G : Fin n → Fin n → MvPolynomial (Fin n) ℂ := fun j s => C l * (Ep * Q) s j
  have hG : ∀ x, Fm G x = l • (Em f θ M1 x * Jac q' (Pm f' x)) := fun x => by
    have e1 : evm Q x = Jac q' (Pm f' x) := by ext i j; exact NCL.eval_aeval f' _ x
    have e2 : evm (Ep * Q) x = evm Ep x * evm Q x := Matrix.map_mul
    ext s j
    rw [Matrix.smul_apply, hEp, ← e1, ← e2]
    simp [Fm, G, evm]
  have hB : ∀ x, Jac f' x * Fm G x = B (Pm f' x) := fun x => by
    simp only [B]
    rw [hG, J1, ← F2, Matrix.mul_smul]
    congr 1
    rw [← hJ]; simp only [Matrix.mul_assoc]
  have hUB : ∀ s, Um last' M0' M1' s = B s := fun s => by
    refine PLP8.Um_ident S' hM' G B (fun _ => 1) (fun _ => True) (fun x _ => by rw [Matrix.mul_one]; exact hB x) (fun s _ t => ⟨trivial, ?_, rfl⟩) (fun _ _ => isUnit_one) (g := 1) one_ne_zero (fun _ _ => trivial) s trivial
    have e1 := (jac_line L (Pm q' s)).1 (l' * t)
    have e2 := (jac_line L' s).1 t
    have e3 := jac_inv I2 s
    simp only [B]
    rw [L', e1, e2, hU, Matrix.mul_add, Matrix.add_mul, smul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, e3, smul_smul]
    congr 2; linear_combination t * hll
  have hE : ∀ x, Em f' θ' M1' x = Fm G x := fun x => by
    have h1 : ∀ j s, Ep' s j - G j s = 0 := fun j => PLP8.field_zero S' (g := 1) one_ne_zero (fun s => Ep' s j - G j s) fun x _ => by
      have e1 : (fun s => eval x (Ep' s j - G j s)) = (Em f' θ' M1' x - Fm G x) *ᵥ Pi.single j 1 := by
        funext s; rw [mulVec_single_one, hEp']; simp [evm, Fm]
      rw [e1, mulVec_mulVec, Matrix.mul_sub, hJ', hB, hUB, sub_self, zero_mulVec]
    ext s j
    rw [hEp']; exact congrArg (eval x) (sub_eq_zero.mp (h1 j s))
  refine ⟨p, l, hl, hp, fun i hi => by rw [hq i, hqp i hi], by rw [hq, hql, map_add, map_mul, aeval_C, aeval_X]; rfl, fun x t => ?_, fun k x => ?_⟩
  · have hset : ∀ s, s ∈ Disc W f ↔ Pm q s ∈ Disc W f' := fun s => by
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, F1 y⟩
      · rintro ⟨y, hy, e⟩; exact ⟨y, hy, by rw [F2, e, I1]⟩
    rw [IsRt, IsRt, hset, L, ← F1]
  · have e3 := jac_inv I2 (Pm f' x)
    rw [← F2] at e3
    have e4 : Jac q' (Pm f' x) * Jac q (Pm f x) = 1 := mul_eq_one_comm.mp e3
    have hpow : ∀ k, Jac q' (Pm f' x) * B (Pm f' x) ^ k = l ^ k • (Um last' M0 M1 (Pm f x) ^ k * Jac q' (Pm f' x)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← Matrix.mul_assoc, ih]
        simp only [B]
        rw [← F2, Matrix.mul_smul, Matrix.smul_mul, smul_smul, pow_succ l, pow_succ (Um last' M0 M1 (Pm f x)), mul_comm (l ^ k) l]
        congr 1
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Jac q' (Pm f' x)) (Jac q (Pm f x)), e4, Matrix.one_mul]
    have he : Jac q' (Pm f' x) *ᵥ en last' = l' • en last' := (jac_line L' _).2
    rw [Theta, Theta, hE, hUB, hG, Matrix.smul_mul, Matrix.mul_assoc, hpow, Matrix.mul_smul, smul_smul, smul_mulVec, ← Matrix.mul_assoc, ← mulVec_mulVec, he, mulVec_smul, smul_smul, smul_smul, smul_smul]
    congr 1; linear_combination (l ^ k * (-1) ^ k * (h' : ℂ)) * hll

end StrongParking.TextClaims
