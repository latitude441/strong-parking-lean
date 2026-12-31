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

=== PRINTED TEXT (Section 14.1, "Known cases of the conjecture")
"The second statement is the weak form, which compares only characters. It says that two modules over $W \times C_{kh}$ are isomorphic: the permutation module of $\mathrm{Park}_c(k)$, and the algebraic side $\mathbb C[V]/(\theta_1, \ldots, \theta_n)$, where $\theta_1, \ldots, \theta_n$ are the coordinates of a system. For real $W$ the weak form is the count of the fixed elements in Theorem 1.1(3). For real $W$ the statement does not depend on whether the generator of the cyclic group multiplies a polynomial of degree $a$ by $\omega^{a}$ or by $\omega^{-a}$; [...]"

=== HAND PROOF
Let N = kh and D = N + 1, and let theta be a system of degree D. The group W x C_N acts on C[V] by (w, u) f(x) = f(z w^(-1) x), where z = omega^(+-j) for u = the j-th power of the generator. The ideal (theta) is stable, because the theta_i transform as the coordinates and are homogeneous.
trace_qact, the algebraic side. The theta_i are a regular sequence, because 0 is their only common zero. Let mu_i be the eigenvalues of w^(-1); w^(-1) has finite order, so it is diagonalizable. The exact sequences of the multiplication by the theta_i and by the coordinates give for the traces on the homogeneous parts Q_d of Q = C[V]/(theta)
  prod_i (1 - mu_i t) . sum_d tr(w | Q_d) t^d = prod_i (1 - mu_i t^D).
Put t = z with z^N = 1, so z^D = z. For an index i with mu_i z not 1, the two factors have the same value at z, and it is not 0. For mu_i z = 1 the quotient (1 - mu_i t^D)/(1 - mu_i t) is the sum of the (mu_i t)^j, 0 <= j < D, because mu_i^D = mu_i, and its value at z is D. So the character at (w, z) is D^e, where e is the number of the i with mu_i^(-1) = z, the multiplicity of the eigenvalue z of w.
The sign. W is real, so the multiplicities of omega^j and omega^(-j) are equal (Theorem 1.1), and the character is the same for both signs.
prep_char, the permutation side. The trace of a permutation matrix is the number of the fixed elements. So the character at (w, g^j) is the number of the a in Park_c(k) with w g^j a = a.
iso_of_char. Two representations V, V' of a finite group over C with the same character are isomorphic. Let f : V -> V' commute with the group and have the largest rank. By averaging there is a map s : V' -> V that commutes with the group, with f s f = f. Let K = ker f and suppose K is not 0. The dimensions of Hom_G(K, V) and Hom_G(K, V') are equal, because the characters are equal. The map a -> f a from the first to the second is not injective, as the inclusion of K goes to 0. So it is not onto, and there is g : K -> V' that is not of the form f a. Put g' = g - f s g. Then g' is not 0 and f s g' = 0. The map e = 1 - s f goes to K and is 1 on K. Put F = f + g' e. Then F s f = f, so the image of F contains the image of f; and F = g' on K. A vector g'(k), not 0, is not in the image of f, because f s is 1 there. So F has a larger rank, a contradiction. So f is injective, and the dimensions, the values of the characters at 1, are equal. So f is bijective.
weak_form. By these steps the two modules are isomorphic if and only if, for all w and j, the number of the fixed elements is D^(mult of omega^j in w). This is the count in Theorem 1.1(3), and it holds.

=== STATEMENTS
* trace_qact : W is a finite group of linear isometries of R^n, N > 0, T a homogeneous equivariant map of degree N + 1 whose only zero is 0, w in W, z^N = 1. The quotient Q by the ideal of the coordinates of T has finite dimension, and the trace of f(x) -> f(z w^(-1) x) on Q is (N+1)^e, e the multiplicity of z as an eigenvalue of w (a root of the characteristic polynomial). `eval_subst` says what `subst w z` is: (subst w z p)(x) = p(z w^(-1) x).
* iso_of_char : two finite-dimensional complex representations of a finite group with the same character are isomorphic.
* weak_form : W is a finite irreducible real reflection group, c a Coxeter element, h its order, k = m + 1, T any system of degree kh + 1, omega = exp(2 pi i/(kh)), eps = 1 or -1. There are representations A of W x C_(kh) on C[V]/(theta) and B on the space with the basis Park_c(k) such that
  (1) (w, j) acts in A by f(x) -> f(omega^(eps j) w^(-1) x); so the generator multiplies a polynomial of degree a by omega^a or by omega^(-a);
  (2) (w, j) acts in B by the permutation a -> w g^j a of Park_c(k);
  (3) the character of A at (w, j) is (kh+1)^(multiplicity of omega^j in w), for both signs;
  (4) the character of B at (w, j) is the number of the a in Park_c(k) with w g^j a = a;
  (5) A and B are isomorphic if and only if the count of Theorem 1.1(3) holds for all w and j;
  (6) A and B are isomorphic.
  (1) and (2) determine A and B, because the classes of the polynomials and the basis vectors span.

Differences. (1) "is the count" is given as the equivalence (5), whose proof does not use the count; the count itself enters only in (6). (2) The sentence is stated for each system, not only for a reduced one. (3) The sentence on complex groups reports sources and is not stated.

No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the printed sentence.
* weak_form : STRONGER: for each system and both signs the two modules are isomorphic if and only if the count of Theorem 1.1(3) holds, as printed; it says also that they are isomorphic. The system is a hypothesis; that one exists is Theorem 1.1(1).
* trace_qact and iso_of_char : DIFFERENT: two steps of the proof. The paper does not print them, so CLAIMS.tsv does not list them.
-/

set_option autoImplicit false

namespace StrongParking.TextWeakForm

/-! ## Representations with the same character -/

section character
open Module Representation
variable {G V V' : Type} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']
  (ρ : Representation ℂ G V) (σ : Representation ℂ G V')

omit [Finite G] [FiniteDimensional ℂ V] [FiniteDimensional ℂ V'] in
theorem ht {ρ : Representation ℂ G V} {σ : Representation ℂ G V'} (f : IntertwiningMap ρ σ) (a : G) (v : V) : f (ρ a v) = σ a (f v) := IntertwiningMap.isIntertwining ρ σ f a v

omit [FiniteDimensional ℂ V'] in
/-- a commuting linear map has a commuting pseudo-inverse -/
theorem pseudo (f : IntertwiningMap ρ σ) : ∃ s : IntertwiningMap σ ρ, ∀ v, f (s (f v)) = f v := by
  classical
  have := Fintype.ofFinite G
  have hG : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  obtain ⟨r, hr⟩ := f.toLinearMap.rangeRestrict.exists_rightInverse_of_surjective f.toLinearMap.range_rangeRestrict
  obtain ⟨s0, hs0⟩ := LinearMap.exists_extend r
  have h0 : ∀ v, f (s0 (f v)) = f v := fun v => by
    have h1 : s0 (f v) = r (f.toLinearMap.rangeRestrict v) := LinearMap.congr_fun hs0 (f.toLinearMap.rangeRestrict v)
    rw [h1]
    exact congrArg Subtype.val (LinearMap.congr_fun hr (f.toLinearMap.rangeRestrict v))
  let S : V' →ₗ[ℂ] V := (Fintype.card G : ℂ)⁻¹ • ∑ g : G, (ρ g) ∘ₗ s0 ∘ₗ (σ g⁻¹)
  have hS : ∀ x, S x = (Fintype.card G : ℂ)⁻¹ • ∑ g : G, ρ g (s0 (σ g⁻¹ x)) := fun x => by
    simp [S, LinearMap.sum_apply]
  refine ⟨⟨S, fun a => LinearMap.ext fun x => ?_⟩, fun v => ?_⟩
  · change S (σ a x) = ρ a (S x)
    rw [hS, hS, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft a⁻¹) _ _ fun g => ?_
    rw [Equiv.coe_mulLeft, ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left, mul_inv_rev, inv_inv]
  · change f (S (f v)) = f v
    rw [hS, map_smul, map_sum]
    have h2 : ∀ g : G, f (ρ g (s0 (σ g⁻¹ (f v)))) = f v := fun g => by
      rw [ht f, ← ht f g⁻¹ v, h0, ht f, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
    rw [Finset.sum_congr rfl fun g _ => h2 g, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hG, one_smul]

instance hom_finite : FiniteDimensional ℂ (IntertwiningMap ρ σ) := by
  let L : IntertwiningMap ρ σ →ₗ[ℂ] (V →ₗ[ℂ] V') := { toFun := fun f => f.toLinearMap, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact FiniteDimensional.of_injective L (IntertwiningMap.toLinearMap_injective ρ σ)

/-- Two representations of a finite group over `ℂ` with the same character are isomorphic. -/
theorem iso_of_char (h : ρ.character = σ.character) : Nonempty (Representation.Equiv ρ σ) := by
  classical
  have := Fintype.ofFinite G
  have hdim : finrank ℂ V = finrank ℂ V' := by
    have := congrFun h 1
    rw [char_one, char_one] at this; exact_mod_cast this
  -- a map of the largest rank
  obtain ⟨f, hf⟩ : ∃ f : IntertwiningMap ρ σ, ∀ f' : IntertwiningMap ρ σ, finrank ℂ (LinearMap.range f'.toLinearMap) ≤ finrank ℂ (LinearMap.range f.toLinearMap) := by
    have hb : ∀ d ∈ Set.range fun f : IntertwiningMap ρ σ => finrank ℂ (LinearMap.range f.toLinearMap), d ≤ finrank ℂ V' := by
      rintro _ ⟨f, rfl⟩; exact Submodule.finrank_le _
    obtain ⟨f, hf⟩ := Nat.sSup_mem (Set.range_nonempty (ι := IntertwiningMap ρ σ) _) ⟨_, hb⟩
    exact ⟨f, fun f' => (le_csSup ⟨_, hb⟩ ⟨f', rfl⟩).trans_eq hf.symm⟩
  by_cases hK : LinearMap.ker f.toLinearMap = ⊥
  · have hinj : Function.Injective f.toLinearMap := LinearMap.ker_eq_bot.1 hK
    let L := LinearEquiv.ofInjectiveOfFinrankEq f.toLinearMap hinj hdim
    exact ⟨Representation.Equiv.mk L fun g => LinearMap.ext fun v => ht f g v⟩
  exfalso
  let κ := (IntertwiningMap.ker ρ σ f).toRepresentation
  have hc := card_inv_mul_sum_char_mul_char_eq_finrank κ ρ
  have hc' := card_inv_mul_sum_char_mul_char_eq_finrank κ σ
  rw [← h, hc] at hc'
  have hd : finrank ℂ (IntertwiningMap κ ρ) = finrank ℂ (IntertwiningMap κ σ) := by exact_mod_cast hc'
  let P : IntertwiningMap κ ρ →ₗ[ℂ] IntertwiningMap κ σ :=
    { toFun := fun a => f.comp a, map_add' := fun a b => IntertwiningMap.ext (LinearMap.ext fun x => map_add f _ _), map_smul' := fun r a => IntertwiningMap.ext (LinearMap.ext fun x => map_smul f _ _) }
  let ι : IntertwiningMap κ ρ := ⟨(LinearMap.ker f.toLinearMap).subtype, fun _ => rfl⟩
  have hι : ∀ x, f (ι x) = 0 := fun x => x.2
  have hP : ¬ Function.Injective P := fun hi => hK ((Submodule.eq_bot_iff _).2 fun x hx => by
    have h1 : ι = 0 := hi (IntertwiningMap.ext (LinearMap.ext fun x => (hι x).trans (by rw [map_zero]; rfl)))
    have h2 : ι ⟨x, hx⟩ = 0 := by rw [h1]; rfl
    exact h2)
  have hP' : ¬ Function.Surjective P := fun hs => hP ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).2 hs)
  obtain ⟨g, hg⟩ := not_forall.1 hP'
  obtain ⟨s, hs⟩ := pseudo ρ σ f
  -- the projection onto the kernel
  let eK : IntertwiningMap ρ κ := ⟨LinearMap.codRestrict (LinearMap.ker f.toLinearMap) (LinearMap.id - s.toLinearMap ∘ₗ f.toLinearMap) fun v => by
      change f (v - s (f v)) = 0
      rw [map_sub, hs, sub_self], fun a => LinearMap.ext fun v => Subtype.ext (by
      change ρ a v - s (f (ρ a v)) = ρ a (v - s (f v))
      rw [map_sub, ht f, ht s])⟩
  have he : ∀ v, ((eK v : LinearMap.ker f.toLinearMap) : V) = v - s (f v) := fun _ => rfl
  let g' : IntertwiningMap κ σ := g - f.comp (s.comp g)
  have hg' : ∀ x, g' x = g x - f (s (g x)) := fun _ => rfl
  have h1 : ∀ x, f (s (g' x)) = 0 := fun x => by rw [hg', map_sub, map_sub, hs, sub_self]
  obtain ⟨k, hk⟩ : ∃ k, g' k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hg ⟨s.comp g, IntertwiningMap.ext (LinearMap.ext fun x => (sub_eq_zero.1 ((hg' x).symm.trans (hcon x))).symm)⟩
  let F : IntertwiningMap ρ σ := f + g'.comp eK
  have hF : ∀ v, F v = f v + g' (eK v) := fun _ => rfl
  have hlt : LinearMap.range f.toLinearMap < LinearMap.range F.toLinearMap := by
    refine lt_of_le_of_ne ?_ fun heq => ?_
    · rintro _ ⟨v, rfl⟩
      refine ⟨s (f v), ?_⟩
      change F (s (f v)) = f v
      have h2 : eK (s (f v)) = 0 := Subtype.ext (by rw [he, hs, sub_self]; rfl)
      rw [hF, hs, h2, map_zero, add_zero]
    · have h2 : g' k ∈ LinearMap.range F.toLinearMap := ⟨(k : LinearMap.ker f.toLinearMap).1, by
        change F _ = _
        have h3 : f (k : LinearMap.ker f.toLinearMap).1 = 0 := k.2
        have h4 : eK (k : LinearMap.ker f.toLinearMap).1 = k := Subtype.ext (by rw [he, h3, map_zero, sub_zero])
        rw [hF, h3, h4, zero_add]⟩
      rw [← heq] at h2
      obtain ⟨v, hv⟩ := h2
      have hv : f v = g' k := hv
      have h3 := h1 k
      rw [← hv, hs, hv] at h3
      exact hk h3
  exact absurd (hf F) (not_le.2 (Submodule.finrank_lt_finrank_of_lt hlt))
end character

open MvPolynomial Module Matrix
open ComplexParking PaperP FCKOSZ
open HXP6R95Aux (e e_surj mat_e)
open P6R95 (cx)

/-! ## The value of the Molien quotient at a root of unity -/

theorem eval_root {n D : ℕ} (μ : Fin n → ℂ) (P : Polynomial ℂ)
    (hP : (∏ i, (1 - Polynomial.C (μ i) * Polynomial.X)) * P = ∏ i, (1 - Polynomial.C (μ i) * Polynomial.X ^ D)) {z : ℂ} (hz0 : z ≠ 0) (hz : z ^ D = z) :
    P.eval z = (D : ℂ) ^ (Finset.univ.filter fun i => (μ i)⁻¹ = z).card := by
  classical
  set S : Finset (Fin n) := Finset.univ.filter fun i => (μ i)⁻¹ = z with hS
  have hSi : ∀ i ∈ S, μ i = z⁻¹ := fun i hi => by rw [← (Finset.mem_filter.1 hi).2, inv_inv]
  have hSc : ∀ i ∈ Sᶜ, 1 - μ i * z ≠ 0 := fun i hi h => by
    refine (Finset.mem_compl.1 hi) (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    exact inv_eq_of_mul_eq_one_right (sub_eq_zero.1 h).symm
  let L : Polynomial ℂ := ∏ i ∈ S, (1 - Polynomial.C (μ i) * Polynomial.X)
  let A : Polynomial ℂ := ∏ i ∈ Sᶜ, (1 - Polynomial.C (μ i) * Polynomial.X)
  let B : Polynomial ℂ := ∏ i ∈ Sᶜ, (1 - Polynomial.C (μ i) * Polynomial.X ^ D)
  let R : Polynomial ℂ := ∏ i ∈ S, ∑ j ∈ Finset.range D, (Polynomial.C (μ i) * Polynomial.X) ^ j
  have hinv : (z⁻¹) ^ D = z⁻¹ := by rw [inv_pow, hz]
  have h1 : ∏ i ∈ S, (1 - Polynomial.C (μ i) * Polynomial.X ^ D) = L * R := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [mul_neg_geom_sum, mul_pow, ← Polynomial.C_pow, hSi i hi, hinv]
  have hL : L ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ h => by
    have := congrArg (Polynomial.eval 0) h
    simp at this
  have h2 : A * P = R * B := by
    refine mul_left_cancel₀ hL ?_
    rw [← mul_assoc, ← mul_assoc, ← h1]
    change (∏ i ∈ S, _) * (∏ i ∈ Sᶜ, _) * P = (∏ i ∈ S, _) * (∏ i ∈ Sᶜ, _)
    rw [Finset.prod_mul_prod_compl, Finset.prod_mul_prod_compl, hP]
  have hA : A.eval z = B.eval z := by
    simp only [A, B, Polynomial.eval_prod]
    exact Finset.prod_congr rfl fun i _ => by simp [hz]
  have hA0 : A.eval z ≠ 0 := by
    simp only [A, Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun i hi => by simpa using hSc i hi
  have hR : R.eval z = (D : ℂ) ^ S.card := by
    simp only [R, Polynomial.eval_prod]
    rw [Finset.prod_congr rfl (g := fun _ => (D : ℂ)) fun i hi => ?_, Finset.prod_const]
    rw [Polynomial.eval_finsetSum]
    simp [hSi i hi, inv_mul_cancel₀ hz0]
  have h3 := congrArg (Polynomial.eval z) h2
  rw [Polynomial.eval_mul, Polynomial.eval_mul, ← hA, hR, mul_comm] at h3
  exact mul_right_cancel₀ hA0 h3

/-! ## The algebraic side -/

section alg
variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))}

/-- The substitution `f(x) ↦ f(z w⁻¹ x)`: `w` acts on the polynomial functions, and a polynomial of degree `a` is multiplied by `z^a`. -/
noncomputable def subst (w : W) (z : ℂ) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  aeval fun i => C z * ∑ j, C (C86.cM W w⁻¹ i j) * X j

theorem eval_subst (w : W) (z : ℂ) (p : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) : eval x (subst w z p) = eval (z • (C86.cM W w⁻¹ *ᵥ x)) p := by
  have h : ((eval x).comp (subst w z).toRingHom) = eval (z • (C86.cM W w⁻¹ *ᵥ x)) := by
    refine MvPolynomial.ringHom_ext (fun r => by simp [subst]) fun i => ?_
    simp [subst, mulVec, dotProduct]
  exact RingHom.congr_fun h p

theorem cM_mul (a b : W) : C86.cM W (a * b) = C86.cM W a * C86.cM W b := by rw [C86.cM_eq, C86.cM_eq, C86.cM_eq, NCL.cmat_mul]

theorem cM_one : C86.cM W (1 : W) = 1 := by rw [C86.cM_eq]; exact NCL.cmat_one

theorem subst_mul (a b : W) (y z : ℂ) (p : MvPolynomial (Fin n) ℂ) : subst (a * b) (y * z) p = subst a y (subst b z p) := by
  refine MvPolynomial.funext fun x => ?_
  rw [eval_subst, eval_subst, eval_subst, _root_.mul_inv_rev, cM_mul, mulVec_smul, mulVec_mulVec, smul_smul, mul_comm y z]

theorem subst_one (p : MvPolynomial (Fin n) ℂ) : subst (1 : W) 1 p = p := by
  refine MvPolynomial.funext fun x => ?_
  rw [eval_subst, inv_one, cM_one, one_mulVec, one_smul]

variable {D : ℕ} {T : Fin n → MvPolynomial (Fin n) ℂ}

theorem subst_T (hT : T ∈ GSTRONG.HomW W D) (w : W) (z : ℂ) (i : Fin n) : subst w z (T i) = C (z ^ D) * ∑ j, C (C86.cM W w⁻¹ i j) * T j := by
  refine MvPolynomial.funext fun x => ?_
  rw [eval_subst, N3LAST.homog_scale (hT.1 i), hT.2]
  simp

theorem stable (hT : T ∈ GSTRONG.HomW W D) (w : W) (z : ℂ) : Ideal.span (Set.range T) ≤ (Ideal.span (Set.range T)).comap (subst w z) := by
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  change subst w z (T i) ∈ Ideal.span (Set.range T)
  rw [subst_T hT]
  exact Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩))

/-- the action on the quotient `ℂ[V]/(θ_1, .., θ_n)` -/
noncomputable def qact (hT : T ∈ GSTRONG.HomW W D) (w : W) (z : ℂ) : (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range T)) →ₗ[ℂ] (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range T)) :=
  (Ideal.quotientMapₐ (Ideal.span (Set.range T)) (subst w z) (stable hT w z)).toLinearMap

theorem subst_sub (w : W) (z : ℂ) {d : ℕ} {p : MvPolynomial (Fin n) ℂ} (hp : p.IsHomogeneous d) : subst w z p = z ^ d • subst w 1 p := by
  refine MvPolynomial.funext fun x => ?_
  rw [eval_subst, N3LAST.homog_scale hp, smul_eval, eval_subst, one_smul]

theorem mult_card (w : W) {Q : Matrix (Fin n) (Fin n) ℂ} {μ : Fin n → ℂ} (hQ : IsUnit Q.det) (hQM : Q * C86.cM W w = diagonal μ * Q) (z : ℂ) :
    (C86.cM W w).charpoly.rootMultiplicity z = (Finset.univ.filter fun i => μ i = z).card := by
  classical
  obtain ⟨U, rfl⟩ := (Matrix.isUnit_iff_isUnit_det _).2 hQ
  have h1 : C86.cM W w = (U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).val * diagonal μ * U.val := by
    rw [mul_assoc, ← hQM, ← mul_assoc, Units.inv_mul, one_mul]
  have h2 : (C86.cM W w).charpoly = ∏ i, (Polynomial.X - Polynomial.C (μ i)) := by
    rw [h1, Matrix.coe_units_inv, Matrix.charpoly_units_conj', Matrix.charpoly_diagonal]
  have h3 : (∏ i, (Polynomial.X - Polynomial.C (μ i))) = ((Finset.univ.val.map μ).map fun a => Polynomial.X - Polynomial.C a).prod := by
    rw [Multiset.map_map]; rfl
  rw [h2, ← Polynomial.count_roots, h3, Polynomial.roots_multiset_prod_X_sub_C, Multiset.count_map]
  rw [Finset.card_def, Finset.filter_val]
  exact congrArg Multiset.card (Multiset.filter_congr fun i _ => eq_comm)

/-- The character of `ℂ[V]/(θ_1, .., θ_n)`: at `w` and a number `z` with `z^(kh) = 1` it is `(kh+1)^mult`, `mult` the multiplicity of the eigenvalue `z` of `w`. -/
theorem trace_qact [Finite W] {N : ℕ} (hN : 0 < N) (hT : T ∈ GSTRONG.HomW W (N + 1)) (h0 : ∀ x : Fin n → ℂ, (∀ i, eval x (T i) = 0) → x = 0) (w : W) {z : ℂ} (hz : z ^ N = 1) :
    FiniteDimensional ℂ (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range T)) ∧
    LinearMap.trace ℂ _ (qact hT w z) = ((N + 1 : ℕ) : ℂ) ^ (C86.cM W w).charpoly.rootMultiplicity z := by
  classical
  have hz0 : z ≠ 0 := by rintro rfl; rw [zero_pow hN.ne'] at hz; exact zero_ne_one hz
  have hzD : z ^ (N + 1) = z := by rw [pow_succ, hz, one_mul]
  have hD : 1 ≤ N + 1 := by omega
  let S : Matrix (Fin n) (Fin n) ℝ := NCL.mat (w⁻¹ : W).1
  have hS : S.map (algebraMap ℝ ℂ) = C86.cM W w⁻¹ := (C86.cM_eq w⁻¹).symm
  have hSpow : S ^ Nat.card W = 1 := by
    have h1 := (NCL.matH W).map_pow w⁻¹ (Nat.card W)
    rw [pow_card_eq_one', map_one] at h1; exact h1.symm
  obtain ⟨Q, μ, hQ, hQM, hμ, -, -⟩ := eigen_data S (Nat.card W) Nat.card_pos hSpow
  rw [hS] at hQM
  have hμ0 : ∀ i, μ i ≠ 0 := fun i h => by have := hμ i; rw [h, zero_pow Nat.card_pos.ne'] at this; exact zero_ne_one this
  have hreg := N3LAST.hsop_reg hD T hT.1 h0
  have hsub : subst w 1 = FCKOSZ.sub (C86.cM W w⁻¹) := by
    unfold subst FCKOSZ.sub
    congr 1; funext i; rw [C_1, one_mul]; rfl
  have hgr : Graded (subst w 1) := by rw [hsub]; exact sub_graded _
  have hst := stable hT w 1
  have hmol := molien hD (subst w 1) hgr (C86.cM W w⁻¹) 1 Q μ (fun i => by simp [subst, comb]) hQ hQM (by rw [det_one]; exact isUnit_one) hT.1 hreg
    (fun i => by rw [comb_one, subst_T hT, one_pow, C_1, one_mul]; rfl) hst
  have hhom : Homog (Ideal.span (Set.range T)) := by rw [← Jc_range]; exact homog_Jc hT.1 n le_rfl
  have hhigh : ∀ d, n * N < d → piece (Ideal.span (Set.range T)) d = ⊥ := piece_high hD hT.1 hreg
  have hfin := N3LAST.quot_finite (Ideal.span (Set.range T)) hhom (n * N) hhigh
  refine ⟨hfin, ?_⟩
  have htr := N3LAST.trace_graded (Ideal.span (Set.range T)) hhom (n * N) hhigh (qact hT w z) hgr hst (fun d => z ^ d) (fun d p hp => by
    change Ideal.Quotient.mk _ (subst w z p) = _
    rw [subst_sub w z hp]; rfl)
  rw [htr]
  have hzero : ∀ d, n * N < d → gtr hgr _ hst d = 0 := fun d hd => by
    unfold gtr
    have h3 : ∀ x : piece (Ideal.span (Set.range T)) d, x = 0 := fun ⟨x, hx⟩ => by
      have hx' := hx
      rw [hhigh d hd, Submodule.mem_bot] at hx'
      exact Subtype.ext hx'
    rw [show (act (subst w 1) _ hst).toLinearMap.restrict (act_piece hgr _ hst d) = 0 from LinearMap.ext fun x => h3 _, map_zero]
  unfold gser at hmol
  generalize gtr hgr _ hst = t at hzero hmol ⊢
  let P : Polynomial ℂ := ∑ d ∈ Finset.range (n * N + 1), Polynomial.C (t d) * Polynomial.X ^ d
  have hP : (P : PowerSeries ℂ) = PowerSeries.mk t := by
    ext d
    rw [Polynomial.coeff_coe, PowerSeries.coeff_mk, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs with hd
    · rfl
    · exact (hzero d (by rw [Finset.mem_range] at hd; omega)).symm
  have h2 : (∏ i, (1 - Polynomial.C (μ i) * Polynomial.X)) * P = ∏ i, (1 - Polynomial.C (μ i) * Polynomial.X ^ (N + 1)) := by
    apply Polynomial.coe_injective ℂ
    have e1 : ∀ E : ℕ, ((∏ i, (1 - Polynomial.C (μ i) * Polynomial.X ^ E) : Polynomial ℂ) : PowerSeries ℂ) =
        ∏ i, (1 - PowerSeries.C (μ i) * PowerSeries.X ^ E) := by
      intro E
      rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp
    have e2 := e1 1
    simp only [pow_one] at e2
    rw [Polynomial.coe_mul, e2, e1, hP]
    exact hmol
  have h3 := eval_root μ P h2 hz0 hzD
  have h4 : P.eval z = ∑ d ∈ Finset.range (n * N + 1), z ^ d * t d := by
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  have h8 : C86.cM W w⁻¹ * C86.cM W w = 1 := by rw [← cM_mul, inv_mul_cancel, cM_one]
  rw [← h4, h3, mult_card w hQ (inv_diag hμ0 hQM h8) z]
end alg

/-! ## The two representations of `W × C_(kh)` -/

section cyc
variable {G : Type} [Group G] {N : ℕ} [NeZero N]

/-- the homomorphism from `C_N` that carries the generator to `g` -/
def cyc (g : G) (hg : g ^ N = 1) : Multiplicative (ZMod N) →* G where
  toFun j := g ^ (Multiplicative.toAdd j).val
  map_one' := by change g ^ (0 : ZMod N).val = 1; rw [ZMod.val_zero, pow_zero]
  map_mul' a b := by
    change g ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val = _
    rw [ZMod.val_add, ← pow_add]
    exact (pow_eq_pow_mod _ hg).symm

theorem cyc_int (g : G) (hg : g ^ N = 1) (j : ℤ) : cyc g hg (Multiplicative.ofAdd (j : ZMod N)) = g ^ j := by
  change g ^ ((j : ZMod N)).val = g ^ j
  rw [← zpow_natCast, ZMod.val_intCast]
  conv_rhs => rw [← Int.emod_add_mul_ediv j N, _root_.zpow_add, _root_.zpow_mul, zpow_natCast, hg, _root_.one_zpow, mul_one]
end cyc

section perm
variable {G P : Type} [Group G]

/-- the permutation representation -/
noncomputable def prep (a : G →* Equiv.Perm P) : Representation ℂ G (P →₀ ℂ) where
  toFun g := Finsupp.lmapDomain ℂ ℂ (a g)
  map_one' := by rw [map_one]; exact Finsupp.lmapDomain_id ℂ ℂ
  map_mul' g h := by rw [map_mul]; exact Finsupp.lmapDomain_comp ℂ ℂ (a h) (a g)

theorem prep_single (a : G →* Equiv.Perm P) (g : G) (x : P) : prep a g (Finsupp.single x 1) = Finsupp.single (a g x) 1 := Finsupp.mapDomain_single

theorem prep_char [Finite P] (a : G →* Equiv.Perm P) (g : G) : (prep a).character g = (Nat.card {x : P // a g x = x} : ℂ) := by
  classical
  have := Fintype.ofFinite P
  unfold Representation.character
  rw [LinearMap.trace_eq_matrix_trace ℂ (Finsupp.basisSingleOne (R := ℂ) (ι := P)), Matrix.trace, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Finsupp.coe_basisSingleOne, prep_single]
  simp [Finsupp.single_apply]
end perm

section weak
variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}

theorem lact_mul (v w : W) {k : ℕ} : (lact (v * w) : Equiv.Perm (Set W × (Fin k → W))) = lact v * lact w := by
  refine Equiv.ext fun a => Prod.ext (Set.ext fun g => ⟨?_, ?_⟩) rfl
  · rintro ⟨t, ht, rfl⟩; exact ⟨w * t, ⟨t, ht, rfl⟩, mul_assoc _ _ _⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, (mul_assoc _ _ _).symm⟩

theorem lact_one' {k : ℕ} (a : Set W × (Fin k → W)) : lact (1 : W) a = a := by
  refine Prod.ext (Set.ext fun g => ⟨?_, fun h => ⟨g, h, (one_mul g).symm⟩⟩) rfl
  rintro ⟨t, ht, rfl⟩; rwa [one_mul]

theorem omR_prim (hW : NCCount.IsFinIrrRefl W) (m : ℕ) : IsPrimitiveRoot (omR c m) ((m + 1) * orderOf c) := by
  have h := Complex.isPrimitiveRoot_exp ((m + 1) * orderOf c) (Nat.mul_pos (Nat.succ_pos m) (HXP6R95Aux.order_pos hW c)).ne'
  rw [Nat.cast_mul] at h; exact h

theorem omR_pow (hW : NCCount.IsFinIrrRefl W) {m : ℕ} : omR c m ^ ((m + 1) * orderOf c) = 1 := (omR_prim hW m).pow_eq_one

theorem park_fin [Finite W] (c : W) (m : ℕ) : Finite (C86.RPark W c (m + 1)) := inferInstance

/-- `W × C_(kh)` acts on `Park_c(k)`. -/
theorem park_action (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (m : ℕ) :
    Finite (C86.RPark W c (m + 1)) ∧ ∃ a : W × Multiplicative (ZMod ((m + 1) * orderOf c)) →* Equiv.Perm (C86.RPark W c (m + 1)),
      ∀ (w : W) (j : ℤ) (x : C86.RPark W c (m + 1)), (a (w, Multiplicative.ofAdd (j : ZMod ((m + 1) * orderOf c))) x : Set W × (Fin (m + 2) → W)) = lact w ((rot c ^ j) x.1) := by
  have := hW.fin
  have hN : 0 < (m + 1) * orderOf c := Nat.mul_pos (Nat.succ_pos m) (HXP6R95Aux.order_pos hW c)
  have : NeZero ((m + 1) * orderOf c) := ⟨hN.ne'⟩
  obtain ⟨-, ⟨T, hT, hTr⟩, h3, -, -⟩ := StrongParking.intro_main hW hc m
  obtain ⟨Φ, hΦ, hΦW, hΦg⟩ := h3 T hT hTr
  have hω : omR c m ^ ((m + 1) * orderOf c) = 1 := omR_pow hW
  have hw : ∀ (w : W), ∀ a ∈ C86.RPark W c (m + 1), lact w a ∈ C86.RPark W c (m + 1) := fun w a ha => by
    obtain ⟨x, hx, rfl⟩ := hΦ.surjOn ha
    rw [← (hΦW w x hx).2]; exact hΦ.mapsTo (hΦW w x hx).1
  have hgj : ∀ (j : ℕ), ∀ x ∈ VT T, omR c m ^ j • x ∈ VT T ∧ Φ (omR c m ^ j • x) = (rot c ^ j) (Φ x) := fun j => by
    induction j with
    | zero => intro x hx; simp [hx]
    | succ j ih =>
      intro x hx
      have h4 := hΦg _ (ih x hx).1
      rw [pow_succ', mul_smul, pow_succ', Equiv.Perm.mul_apply, ← (ih x hx).2]
      exact h4
  have hrN : ∀ a ∈ C86.RPark W c (m + 1), (rot c ^ ((m + 1) * orderOf c)) a = a := fun a ha => by
    obtain ⟨x, hx, rfl⟩ := hΦ.surjOn ha
    rw [← (hgj _ x hx).2, hω, one_smul]
  have hr : ∀ (j : ℕ), ∀ a ∈ C86.RPark W c (m + 1), (rot c ^ j) a ∈ C86.RPark W c (m + 1) := fun j a ha => by
    obtain ⟨x, hx, rfl⟩ := hΦ.surjOn ha
    rw [← (hgj j x hx).2]; exact hΦ.mapsTo (hgj j x hx).1
  have hr' : ∀ a, a ∈ C86.RPark W c (m + 1) ↔ rot c a ∈ C86.RPark W c (m + 1) := fun a => by
    refine ⟨fun ha => by simpa using hr 1 a ha, fun ha => ?_⟩
    have h4 := hr ((m + 1) * orderOf c - 1) _ ha
    have h5 : (rot c ^ ((m + 1) * orderOf c - 1)) (rot c a) = (rot c ^ ((m + 1) * orderOf c)) a := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hN]
    have h6 : (rot c) ((rot c ^ ((m + 1) * orderOf c)) a) = rot c a := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ', pow_succ, Equiv.Perm.mul_apply]; exact hrN _ ha
    rw [h5, (rot c).injective h6] at h4; exact h4
  have hw' : ∀ (w : W) a, a ∈ C86.RPark W c (m + 1) ↔ lact w a ∈ C86.RPark W c (m + 1) := fun w a => by
    refine ⟨hw w a, fun ha => ?_⟩
    have := hw w⁻¹ _ ha
    rwa [← Equiv.Perm.mul_apply, ← lact_mul, inv_mul_cancel, lact_one'] at this
  let R : Equiv.Perm (C86.RPark W c (m + 1)) := (rot c).subtypePerm fun a => (hr' a).symm
  have hRj : ∀ (j : ℕ) x, ((R ^ j) x).1 = (rot c ^ j) x.1 := fun j x => by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ih]; rfl
  have hRz : ∀ (j : ℤ) x, ((R ^ j) x).1 = (rot c ^ j) x.1 := fun j x => by
    cases j with
    | ofNat j => exact hRj j x
    | negSucc j =>
      rw [zpow_negSucc, zpow_negSucc, Equiv.Perm.eq_inv_iff_eq, ← hRj, ← Equiv.Perm.mul_apply, mul_inv_cancel]; rfl
  have hRN : R ^ ((m + 1) * orderOf c) = 1 := Equiv.ext fun x => Subtype.ext ((hRj _ x).trans (hrN _ x.2))
  let L : W →* Equiv.Perm (C86.RPark W c (m + 1)) :=
    { toFun := fun w => (lact w).subtypePerm fun a => (hw' w a).symm
      map_one' := Equiv.ext fun x => Subtype.ext (lact_one' x.1)
      map_mul' := fun v w => Equiv.ext fun x => Subtype.ext (by change lact (v * w) x.1 = _; rw [lact_mul]; rfl) }
  have hLR : ∀ w (j : ℕ), Commute (L w) (R ^ j) := fun w j => Commute.pow_right (Equiv.ext fun x => Subtype.ext (by
    have := congrArg (fun q : Equiv.Perm _ => q x.1) (lact_rot w c (m := m)).eq
    exact this)) j
  refine ⟨?_, MonoidHom.noncommCoprod L (cyc R hRN) fun w j => hLR w (Multiplicative.toAdd j).val, fun w j x => ?_⟩
  · exact park_fin c m
  · change lact w ((cyc R hRN (Multiplicative.ofAdd (j : ZMod ((m + 1) * orderOf c)))) x).1 = _
    rw [cyc_int, hRz]
/-- `W × C_(kh)` acts on `ℂ[V]/(θ_1, .., θ_n)`; the generator of `C_(kh)` acts through the number `u`. -/
noncomputable def arep {N : ℕ} [NeZero N] {D : ℕ} {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : T ∈ GSTRONG.HomW W D) (u : ℂˣ) (hu : u ^ N = 1) :
    Representation ℂ (W × Multiplicative (ZMod N)) (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range T)) where
  toFun g := qact hT g.1 (cyc u hu g.2 : ℂˣ)
  map_one' := by
    refine LinearMap.ext fun q => ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk _ (subst 1 ((cyc u hu 1 : ℂˣ) : ℂ) p) = _
    rw [map_one, Units.val_one, subst_one]; rfl
  map_mul' g h := by
    refine LinearMap.ext fun q => ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk _ (subst (g.1 * h.1) ((cyc u hu (g.2 * h.2) : ℂˣ) : ℂ) p) = Ideal.Quotient.mk _ (subst g.1 _ (subst h.1 _ p))
    rw [map_mul, Units.val_mul, subst_mul]

/-- **Section 14.1, the weak form for real `W`.** `θ = T` is any system of degree `kh + 1`, `k = m + 1`, and `ε = 1` or `-1` is the sign in `ω^(±a)`. -/
theorem weak_form (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (m : ℕ) {T : Fin n → MvPolynomial (Fin n) ℂ}
    (hT : IsSys W ((m + 1) * orderOf c + 1) T) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    ∃ (A : Representation ℂ (W × Multiplicative (ZMod ((m + 1) * orderOf c))) (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range T)))
      (B : Representation ℂ (W × Multiplicative (ZMod ((m + 1) * orderOf c))) (C86.RPark W c (m + 1) →₀ ℂ)),
      (∀ (w : W) (j : ℤ) (p : MvPolynomial (Fin n) ℂ), A (w, Multiplicative.ofAdd (j : ZMod ((m + 1) * orderOf c))) (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (subst w (omR c m ^ (ε * j)) p)) ∧
      (∀ (w : W) (j : ℤ) (a : C86.RPark W c (m + 1)), ∃ ha : lact w ((rot c ^ j) a.1) ∈ C86.RPark W c (m + 1),
        B (w, Multiplicative.ofAdd (j : ZMod ((m + 1) * orderOf c))) (Finsupp.single a 1) = Finsupp.single ⟨_, ha⟩ 1) ∧
      (∀ (w : W) (j : ℤ), A.character (w, Multiplicative.ofAdd (j : ZMod ((m + 1) * orderOf c))) =
        (((m + 1) * orderOf c + 1 : ℕ) : ℂ) ^ (C86.cM W w).charpoly.rootMultiplicity (omR c m ^ j)) ∧
      (∀ (w : W) (j : ℤ), B.character (w, Multiplicative.ofAdd (j : ZMod ((m + 1) * orderOf c))) =
        (Set.ncard {a | a ∈ C86.RPark W c (m + 1) ∧ lact w ((rot c ^ j) a) = a} : ℂ)) ∧
      (Nonempty (Representation.Equiv A B) ↔ ∀ (w : W) (j : ℤ), Set.ncard {a | a ∈ C86.RPark W c (m + 1) ∧ lact w ((rot c ^ j) a) = a} =
        ((m + 1) * orderOf c + 1) ^ (C86.cM W w).charpoly.rootMultiplicity (omR c m ^ j)) ∧
      Nonempty (Representation.Equiv A B) := by
  have := hW.fin
  have hN : 0 < (m + 1) * orderOf c := Nat.mul_pos (Nat.succ_pos m) (HXP6R95Aux.order_pos hW c)
  have : NeZero ((m + 1) * orderOf c) := ⟨hN.ne'⟩
  obtain ⟨-, -, -, hcount, hsym⟩ := StrongParking.intro_main hW hc m
  obtain ⟨hfin, a, ha⟩ := park_action hW hc m
  have hω0 : omR c m ≠ 0 := Complex.exp_ne_zero _
  let u : ℂˣ := Units.mk0 (omR c m) hω0 ^ ε
  have hu : u ^ ((m + 1) * orderOf c) = 1 := by
    change ((Units.mk0 (omR c m) hω0) ^ ε) ^ ((m + 1) * orderOf c) = 1
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast]
    have : (Units.mk0 (omR c m) hω0) ^ ((m + 1) * orderOf c) = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact omR_pow hW)
    rw [this, _root_.one_zpow]
  have huj : ∀ j : ℤ, ((cyc u hu (Multiplicative.ofAdd (j : ZMod ((m + 1) * orderOf c))) : ℂˣ) : ℂ) = omR c m ^ (ε * j) := fun j => by
    rw [cyc_int]
    change (((Units.mk0 (omR c m) hω0 ^ ε) ^ j : ℂˣ) : ℂ) = _
    rw [← _root_.zpow_mul, Units.val_zpow_eq_zpow_val]; rfl
  have hz : ∀ i : ℤ, (omR c m ^ i) ^ ((m + 1) * orderOf c) = 1 := fun i => by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, omR_pow hW, _root_.one_zpow]
  have hA : ∀ (w : W) (j : ℤ), (arep hT.1 u hu).character (w, Multiplicative.ofAdd (j : ZMod ((m + 1) * orderOf c))) =
        (((m + 1) * orderOf c + 1 : ℕ) : ℂ) ^ (C86.cM W w).charpoly.rootMultiplicity (omR c m ^ j) := fun w j => by
    change LinearMap.trace ℂ _ (qact hT.1 w _) = _
    dsimp only
    rw [huj, (trace_qact hN hT.1 hT.2 w (hz _)).2]
    rcases hε with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul, ← hsym w j]
  have hB : ∀ (w : W) (j : ℤ), (prep a).character (w, Multiplicative.ofAdd (j : ZMod ((m + 1) * orderOf c))) =
        (Set.ncard {a | a ∈ C86.RPark W c (m + 1) ∧ lact w ((rot c ^ j) a) = a} : ℂ) := fun w j => by
    rw [prep_char, ← Nat.card_coe_set_eq]
    congr 1
    refine Nat.card_congr ⟨fun x => ⟨x.1.1, x.1.2, ?_⟩, fun x => ⟨⟨x.1, x.2.1⟩, Subtype.ext ((ha w j _).trans x.2.2)⟩, fun _ => rfl, fun _ => rfl⟩
    rw [← ha w j x.1, x.2]
  have hfd : FiniteDimensional ℂ (MvPolynomial (Fin n) ℂ ⧸ Ideal.span (Set.range T)) := (trace_qact hN hT.1 hT.2 1 (hz 0)).1
  have hiff : Nonempty (Representation.Equiv (arep hT.1 u hu) (prep a)) ↔ ∀ (w : W) (j : ℤ), Set.ncard {a | a ∈ C86.RPark W c (m + 1) ∧ lact w ((rot c ^ j) a) = a} =
        ((m + 1) * orderOf c + 1) ^ (C86.cM W w).charpoly.rootMultiplicity (omR c m ^ j) := by
    constructor
    · rintro ⟨φ⟩ w j
      have h1 := congrFun (Representation.char_iso φ) (w, Multiplicative.ofAdd (j : ZMod ((m + 1) * orderOf c)))
      rw [hA, hB] at h1
      exact_mod_cast h1.symm
    · intro h
      refine iso_of_char _ _ (funext fun g => ?_)
      obtain ⟨w, j⟩ := g
      obtain ⟨i, hi⟩ := ZMod.intCast_surjective (Multiplicative.toAdd j)
      have hj : j = Multiplicative.ofAdd (i : ZMod ((m + 1) * orderOf c)) := by rw [hi]; rfl
      rw [hj, hA, hB, h, Nat.cast_pow]
  refine ⟨arep hT.1 u hu, prep a, fun w j p => ?_, fun w j x => ⟨ha w j x ▸ (a _ x).2, ?_⟩, hA, hB, hiff, hiff.2 hcount⟩
  · change Ideal.Quotient.mk _ (subst w _ p) = _
    dsimp only
    rw [huj]
  · rw [prep_single]
    exact congrArg (fun y => Finsupp.single y (1 : ℂ)) (Subtype.ext (ha w j x))
end weak

end StrongParking.TextWeakForm
