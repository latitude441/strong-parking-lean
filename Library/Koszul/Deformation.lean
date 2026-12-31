/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Koszul.Duality

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. P is the polynomial ring C[X_1, ..., X_n]. piece(I,d) is the image of the forms of degree d in P/I. A sequence f_1, ..., f_n is regular if each member is not a zero divisor modulo the ideal of the members before it (the ideal need not be proper). OnlyZero(f) says that 0 is the only common zero of the f_i. For a in C^n, lin(a) is the linear form sum a_i X_i.

high_mem. If I is homogeneous and has no common zero except 0, then I contains all forms of a sufficiently high degree. By the Nullstellensatz a power of each variable is in I.
exchange. Let I be homogeneous, f and g forms of degree D >= 1, g not a zero divisor modulo I, and let I+(f) and I+(g) contain all forms of high degree. Then f is not a zero divisor modulo I. For high degrees d the exact sequence for g shows that dim piece(I,d) = dim piece(I,d+D), and then the exact sequence for f shows that the multiplication by f from piece(I,d) to piece(I,d+D) is injective. If fx is in I for a form x of any degree, then f x g^j is in I, so x g^j is in I for large j, and x is in I.

avoid. Let the zero set Z of I be stable under scaling, f(0) = 0, and let 0 be the only point of Z with f = 0 if there is one. We look for a such that lin(a) has no zero on Z except 0. There are finitely many minimal primes p of I. For each of them U_p = {a : lin(a) in p} is a subspace of C^n. A finite union of proper subspaces is not C^n. So there is an a outside all U_p that are proper. Suppose that x not 0 is in Z with lin(a)(x) = 0. The ideal q of the line Cx is prime and contains I and lin(a). It contains a minimal prime p of I. The variables are not all in p, since x is not 0. So U_p is proper and lin(a) is not in p; hence p is strictly contained in q. The ideal m of the origin contains q strictly. The ideal m is a minimal prime over p + (f), since the zeros of p + (f) are in {0}. By the principal ideal theorem of Krull there is no chain p < q < m, a contradiction.

hsop_reg. First let all f_i be D-th powers of linear forms l_i. As 0 is the only common zero, the l_i are independent, a change of coordinates carries them to the variables, and X_1^D, ..., X_n^D is regular (reg_lin). In general use induction on the number of the f_i that are not such powers. Let f_i be one of them, and let I be the ideal of the others. By avoid there is a linear form lin(a) such that 0 is the only common zero of I and lin(a). Replace f_i by g = lin(a)^D. The new sequence is regular by induction, and by reg_change it stays regular when g is moved to the last place. So g is not a zero divisor modulo I, and the others are a regular sequence. By exchange, f_i is not a zero divisor modulo I. So the sequence with f_i at the last place is regular, and by reg_change the original one is regular.

quot_finite. If the pieces of degree d > M are 0 and I is homogeneous, then P/I is the sum of its pieces of degree at most M, and these have finite dimension.
trace_graded. P/I is the direct sum of its pieces (pieces_internal). T maps piece(I,d) to itself, and there it is c_d times the map given by phi. So its trace is the sum of the c_d gtr(d).

deform_finrank. Let f_i be homogeneous of degree t >= 1 and regular with only the zero 0, and g_i = f_i + r_i with deg r_i < t.
Step 1 (syz). Each relation sum h_i f_i = 0 has the form h_i = sum_j a_ij f_j with a_ij = -a_ji and a_ii = 0. This is an induction on the length of the regular sequence.
Step 2 (top_aux, comp_top). If p = sum h_i g_i has the degree k, then its component of degree k is in (f). If the h_i have degrees at most k - t, this component is the sum of the products of the leading parts with the f_i. If the degrees are higher, the leading parts of the h_i are a relation of the f_i. By step 1 they are sum_j a_ij f_j; subtract sum_j a_ij g_j from h_i. This does not change p, because a is antisymmetric, and it lowers the degree of the h_i.
Step 3 (finrank_Ilt). So the polynomials of degree < M in (g) have a filtration by the degree whose quotients are the parts of degree k of (f): each form in (f) of degree k is sum h_i f_i with forms h_i, and it is the leading part of sum h_i g_i. So the dimension of (g) in degrees < M is the sum over k < M of the dimension of the part of degree k of (f).
Step 4 (reduce). (f) contains all forms of high degree (high_mem). So each polynomial is modulo (g) equal to one of degree < M, if M is large.
Hence P/(g) is the quotient of the polynomials of degree < M by those in (g), and its dimension is the sum over k < M of the dimensions of piece((f),k). For large M this is dim P/(f).

=== STATEMENTS
* avoid : Let I be an ideal of C[X_1, ..., X_n] whose set of common zeros is stable under multiplication by all complex numbers, and let f be a polynomial with f(0) = 0 such that x = 0 for each common zero x of I with f(x) = 0. Then there is a vector a of C^n such that each common zero x of I with sum a_i x_i = 0 is 0. (I and f need not be homogeneous, and I can be the whole ring.)
  Reader verdict: FAITHFUL
* hsop_reg : Let D >= 1 and let f_1, ..., f_n be homogeneous polynomials of degree D in C[X_1, ..., X_n], as many as there are variables, whose only common zero is 0. Then f_1, ..., f_n is a regular sequence: for each i, f_i x in (f_1, ..., f_(i-1)) implies x in (f_1, ..., f_(i-1)).
  Reader verdict: FAITHFUL
* quot_finite : Let I be an ideal of C[X_1, ..., X_n] that contains the homogeneous components of its members, and let M be a natural number such that the part of degree d of the quotient is 0 for all d > M. Then the quotient by I has finite dimension over C.
  Reader verdict: FAITHFUL
* trace_graded : Let I be an ideal of P = C[X_1, ..., X_n] that contains the homogeneous components of its members, M a natural number such that the part of degree d of P/I is 0 for all d > M, T a linear map of P/I to itself, phi a graded algebra map of P to itself over C with phi(I) in I, and c_0, c_1, ... complex numbers, such that T maps the class of p to c_d times the class of phi(p) for all d and all homogeneous p of degree d. Then the trace of T is the sum over d from 0 to M of c_d times the trace of phi on the part of degree d of P/I.
  Reader verdict: FAITHFUL
* deform_finrank : Let t >= 1, let f_1, ..., f_n be homogeneous polynomials of degree t in C[X_1, ..., X_n] that are a regular sequence and whose only common zero is 0, and let g_i = f_i + r_i, where each r_i has a total degree less than t. Then the quotient by the ideal (g_1, ..., g_n) has finite dimension over C, and this dimension is equal to that of the quotient by (f_1, ..., f_n).
  Reader verdict: FAITHFUL
-/

/-! # The dimension of a deformed quotient

-/

set_option autoImplicit false

set_option linter.style.longLine false

set_option linter.style.haveILetI false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

section

namespace N3LAST

open MvPolynomial FCKOSZ

abbrev Po (n : ℕ) := MvPolynomial (Fin n) ℂ

/-- Only the origin is a common zero. -/
def OnlyZero {n : ℕ} (f : Fin n → Po n) : Prop := ∀ x : Fin n → ℂ, (∀ i, eval x (f i) = 0) → x = 0

theorem high_mem {n : ℕ} (I : Ideal (Po n)) (h : ∀ x : Fin n → ℂ, (∀ p ∈ I, eval x p = 0) → x = 0) :
    ∃ N, ∀ d, N ≤ d → ∀ p : Po n, p.IsHomogeneous d → p ∈ I := by
  have h1 : idealOfVars (Fin n) ℂ ≤ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_vanishingIdeal_iff]
    intro x hx
    have h0 : x = 0 := h x fun p hp => by
      have := (mem_zeroLocus_iff.1 hx) p hp
      rwa [aeval_eq_eval] at this
    subst h0; simp
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h1 (fg_idealOfVars _ _)
  refine ⟨N, fun d hd p hp => hN ((mem_pow_idealOfVars_iff N p).2 fun s hs => ?_)⟩
  have h3 : s.degree = d := by rw [Finsupp.degree_eq_weight_one]; exact hp (mem_support_iff.1 hs)
  rw [h3]; exact hd

theorem exchange {n D : ℕ} (hD : 1 ≤ D) {I : Ideal (Po n)} (hI : Homog I) {f g : Po n} (hf : f.IsHomogeneous D) (hg : g.IsHomogeneous D)
    (hreg : ∀ x, g * x ∈ I → x ∈ I) (hgN : ∃ N, ∀ d, N ≤ d → ∀ p : Po n, p.IsHomogeneous d → p ∈ I ⊔ Ideal.span {g})
    (hfN : ∃ N, ∀ d, N ≤ d → ∀ p : Po n, p.IsHomogeneous d → p ∈ I ⊔ Ideal.span {f}) : ∀ x, f * x ∈ I → x ∈ I := by
  obtain ⟨N1, h1⟩ := hgN
  obtain ⟨N2, h2⟩ := hfN
  have hz : ∀ (J : Ideal (Po n)) (d : ℕ), (∀ p : Po n, p.IsHomogeneous d → p ∈ J) → Module.finrank ℂ (piece J d) = 0 := by
    intro J d hJ
    have : piece J d = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨p, hp, rfl⟩ := mem_piece.1 hx
      rw [Submodule.mem_bot]; exact Ideal.Quotient.eq_zero_iff_mem.2 (hJ p hp)
    rw [this, finrank_bot]
  have hk : ∀ d, max N1 N2 ≤ d → Module.finrank ℂ (LinearMap.ker (mulD I hf d)) = 0 := by
    intro d hd
    have a1 := dim_step hI hg rfl d
    have a2 := dim_step hI hf rfl d
    rw [ker_of_reg hg hreg, hz _ (d + D) (h1 _ (by have := le_max_left N1 N2; omega))] at a1
    rw [hz _ (d + D) (h2 _ (by have := le_max_right N1 N2; omega))] at a2
    omega
  have hh : ∀ e, ∀ x : Po n, x.IsHomogeneous e → f * x ∈ I → x ∈ I := by
    intro e x hx hfx
    let k := max N1 N2
    have hgk : ∀ j, ∀ y : Po n, g ^ j * y ∈ I → y ∈ I := by
      intro j
      induction j with
      | zero => intro y hy; simpa using hy
      | succ j ih => intro y hy; apply ih; apply hreg; rw [← mul_assoc, ← pow_succ']; exact hy
    apply hgk k
    have hdeg : (g ^ k * x).IsHomogeneous (D * k + e) := (hg.pow k).mul hx
    have hle : max N1 N2 ≤ D * k + e := by
      have : k ≤ D * k := Nat.le_mul_of_pos_left k hD
      exact this.trans (Nat.le_add_right _ _)
    have h3 := Submodule.finrank_eq_zero.1 (hk _ hle)
    have h4 : (⟨Ideal.Quotient.mk I (g ^ k * x), mem_piece.2 ⟨_, hdeg, rfl⟩⟩ : piece I (D * k + e)) ∈ LinearMap.ker (mulD I hf (D * k + e)) := by
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      change Ideal.Quotient.mk I f * Ideal.Quotient.mk I (g ^ k * x) = 0
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, show f * (g ^ k * x) = g ^ k * (f * x) by ring]
      exact I.mul_mem_left _ hfx
    rw [h3, Submodule.mem_bot] at h4
    exact Ideal.Quotient.eq_zero_iff_mem.1 (congrArg Subtype.val h4)
  intro x hx
  rw [← sum_homogeneousComponent x]
  refine Ideal.sum_mem _ fun d _ => hh d _ (homogeneousComponent_isHomogeneous d x) ?_
  rw [← comp_mul f x hf d]; exact hI _ _ hx

/-- The linear form with coefficients `a`. -/
noncomputable def lin {n : ℕ} (a : Fin n → ℂ) : Po n := ∑ i, C (a i) * X i

theorem eval_lin {n : ℕ} (a x : Fin n → ℂ) : eval x (lin a) = ∑ i, a i * x i := by
  unfold lin; rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul, eval_C, eval_X]

theorem lin_homog {n : ℕ} (a : Fin n → ℂ) : (lin a).IsHomogeneous 1 := by
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  have := (isHomogeneous_C (Fin n) (a i)).mul (isHomogeneous_X ℂ i)
  rwa [zero_add] at this

theorem avoid {n : ℕ} (I : Ideal (Po n)) (hI : ∀ x : Fin n → ℂ, (∀ p ∈ I, eval x p = 0) → ∀ c : ℂ, ∀ p ∈ I, eval (c • x) p = 0)
    (f : Po n) (hf0 : eval 0 f = 0) (h : ∀ x : Fin n → ℂ, (∀ p ∈ I, eval x p = 0) → eval x f = 0 → x = 0) :
    ∃ a : Fin n → ℂ, ∀ x : Fin n → ℂ, (∀ p ∈ I, eval x p = 0) → ∑ i, a i * x i = 0 → x = 0 := by
  classical
  let L : (Fin n → ℂ) →ₗ[ℂ] Po n :=
    { toFun := lin
      map_add' := fun a b => by unfold lin; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, C_add, add_mul]
      map_smul' := fun c a => by
        unfold lin; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => by
          rw [Pi.smul_apply, smul_eq_mul, C_mul, mul_assoc, smul_eq_C_mul]; rfl }
  have hfin := I.finite_minimalPrimes_of_isNoetherianRing
  let U : Ideal (Po n) → Subspace ℂ (Fin n → ℂ) := fun p => (p.restrictScalars ℂ).comap L
  let s : Finset (Subspace ℂ (Fin n → ℂ)) := (hfin.toFinset.image U).filter fun u => u ≠ ⊤
  have hs : (⊤ : Subspace ℂ (Fin n → ℂ)) ∉ s := fun h => (Finset.mem_filter.1 h).2 rfl
  have h1 := Subspace.biUnion_ne_univ_of_top_notMem hs
  obtain ⟨a, ha⟩ := (Set.ne_univ_iff_exists_notMem _).1 h1
  refine ⟨a, fun x hx hax => ?_⟩
  by_contra hx0
  obtain ⟨i0, hi0⟩ : ∃ i, x i ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hx0 (funext hcon)
  let φ : Po n →+* Polynomial ℂ := eval₂Hom Polynomial.C fun i => Polynomial.C (x i) * Polynomial.X
  have hφ : ∀ (p : Po n) (c : ℂ), (φ p).eval c = eval (c • x) p := by
    intro p c
    have : (Polynomial.evalRingHom c).comp φ = eval (c • x) := by
      apply MvPolynomial.ringHom_ext
      · intro b; simp [φ]
      · intro i
        simp only [φ, RingHom.comp_apply, eval₂Hom_X', Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, eval_X, Pi.smul_apply, smul_eq_mul]
        ring
    exact RingHom.congr_fun this p
  let q : Ideal (Po n) := RingHom.ker φ
  let m : Ideal (Po n) := RingHom.ker (eval (0 : Fin n → ℂ))
  have hq : q.IsPrime := RingHom.ker_isPrime φ
  have hm : m.IsPrime := RingHom.ker_isPrime _
  have hXq : ∀ i, x i ≠ 0 → (X i : Po n) ∉ q := by
    intro i hi hX
    have h2 := hφ (X i) 1
    rw [RingHom.mem_ker.1 hX] at h2
    simp at h2; exact hi h2.symm
  have hIq : I ≤ q := by
    intro p hp
    rw [RingHom.mem_ker]
    apply Polynomial.funext
    intro c; rw [hφ, hI x hx c p hp, Polynomial.eval_zero]
  have hqm : q ≤ m := by
    intro p hp
    have h2 := hφ p 0
    rw [RingHom.mem_ker.1 hp, zero_smul] at h2
    rw [RingHom.mem_ker, ← h2, Polynomial.eval_zero]
  obtain ⟨p', hp', hp'q⟩ := Ideal.exists_minimalPrimes_le hIq
  have hp'p : p'.IsPrime := hp'.1.1
  have haq : lin a ∈ q := by
    rw [RingHom.mem_ker]
    apply Polynomial.funext
    intro c
    rw [hφ, eval_lin, Polynomial.eval_zero]
    have : ∑ i, a i * (c • x) i = c * ∑ i, a i * x i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
    rw [this, hax, mul_zero]
  have hap : lin a ∉ p' := by
    intro hcon
    apply ha
    have hne : U p' ≠ ⊤ := by
      intro ht
      apply hXq i0 hi0
      apply hp'q
      have h3 : (Pi.single i0 1 : Fin n → ℂ) ∈ U p' := by rw [ht]; trivial
      have h4 : lin (Pi.single i0 1 : Fin n → ℂ) ∈ p' := h3
      have h5 : lin (Pi.single i0 1 : Fin n → ℂ) = X i0 := by
        unfold lin
        rw [Finset.sum_eq_single i0]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro hj; exact absurd (Finset.mem_univ _) hj
      rwa [h5] at h4
    refine Set.mem_iUnion₂.2 ⟨U p', Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨p', hfin.mem_toFinset.2 hp', rfl⟩, hne⟩, hcon⟩
  have hpm : p' ≤ m := hp'q.trans hqm
  have hmin : m ∈ (p' ⊔ Ideal.span {f}).minimalPrimes := by
    refine ⟨⟨hm, sup_le hpm ?_⟩, ?_⟩
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]; exact hf0
    · rintro r ⟨hr, hr2⟩ -
      intro z hz
      have := hr
      rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) r, mem_vanishingIdeal_iff]
      intro y hy
      have hy' : ∀ w ∈ r, eval y w = 0 := fun w hw => by
        have := (mem_zeroLocus_iff.1 hy) w hw
        rwa [aeval_eq_eval] at this
      have : y = 0 := h y (fun w hw => hy' w (hr2 (Ideal.mem_sup_left (hp'.1.2 hw)))) (hy' f (hr2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self f))))
      rw [this, aeval_eq_eval]; exact hz
  have hht := Ideal.map_height_le_one_of_mem_minimalPrimes hmin
  have hcm : ∀ J : Ideal (Po n), p' ≤ J → (J.map (Ideal.Quotient.mk p')).comap (Ideal.Quotient.mk p') = J := fun J hJ => Ideal.comap_map_mk hJ
  have hq' : (q.map (Ideal.Quotient.mk p')).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hp'q)
  have l1 : (⊥ : Ideal (Po n ⧸ p')) < q.map (Ideal.Quotient.mk p') := by
    rw [bot_lt_iff_ne_bot]
    intro hb
    have := hcm q hp'q
    rw [hb, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at this
    exact hap (this ▸ haq)
  have l2 : q.map (Ideal.Quotient.mk p') < m.map (Ideal.Quotient.mk p') := by
    refine lt_of_le_of_ne (Ideal.map_mono hqm) fun hb => ?_
    have h6 := hcm q hp'q
    rw [hb, hcm m hpm] at h6
    apply hXq i0 hi0
    rw [← h6, RingHom.mem_ker]; simp
  have g1 := Ideal.height_strict_mono_of_isPrime l1
  have g2 := Ideal.height_strict_mono_of_isPrime l2
  have g3 : (1 : ℕ∞) ≤ (q.map (Ideal.Quotient.mk p')).height := Order.one_le_iff_ne_zero.2 (ne_bot_of_gt g1)
  exact absurd hht (not_le.2 (lt_of_le_of_lt g3 g2))

/-! ### Forms with only the trivial common zero are a regular sequence -/
theorem sub_comp {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (h : A * B = 1) (p : Po n) : sub B (sub A p) = p := by
  have h1 : (sub B).comp (sub A) = AlgHom.id ℂ (Po n) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, AlgHom.id_apply]
    have e1 : sub A (X i) = comb A X i := aeval_X _ i
    have e2 : (fun j => sub B (X j)) = comb B (X : Fin n → Po n) := funext fun j => aeval_X _ j
    rw [e1, map_comb, e2, comb_comb, h, comb_one]
  exact AlgHom.congr_fun h1 p

theorem reg_equiv {n : ℕ} (φ ψ : Po n →ₐ[ℂ] Po n) (h1 : ∀ p, φ (ψ p) = p) (h2 : ∀ p, ψ (φ p) = p) {f : Fin n → Po n} (hf : IsReg f) :
    IsReg fun i => φ (f i) := by
  have hJ : ∀ k x, x ∈ Jc (fun i => φ (f i)) k → ψ x ∈ Jc f k := by
    intro k x hx
    have : Jc (fun i => φ (f i)) k ≤ (Jc f k).comap ψ := by
      unfold Jc
      rw [Ideal.span_le]
      rintro _ ⟨j, hj, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, h2]
      exact Ideal.subset_span ⟨j, hj, rfl⟩
    exact this hx
  have hJ' : ∀ k x, x ∈ Jc f k → φ x ∈ Jc (fun i => φ (f i)) k := by
    intro k x hx
    have : Jc f k ≤ (Jc (fun i => φ (f i)) k).comap φ := by
      unfold Jc
      rw [Ideal.span_le]
      rintro _ ⟨j, hj, rfl⟩
      exact Ideal.subset_span ⟨j, hj, rfl⟩
    exact this hx
  intro i x hx
  have h3 := hJ _ _ hx
  rw [map_mul, h2] at h3
  have h4 := hJ' _ _ (hf i _ h3)
  rwa [h1] at h4

theorem homog_scale {n D : ℕ} {p : Po n} (hp : p.IsHomogeneous D) (c : ℂ) (x : Fin n → ℂ) : eval (c • x) p = c ^ D * eval x p := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have h1 : ∑ i, s i = D := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]; exact hp (mem_support_iff.1 hs)
  have h2 : ∏ i, (c • x) i ^ s i = c ^ D * ∏ i, x i ^ s i := by
    rw [← h1, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [h2]; ring

theorem reg_lin {n D : ℕ} (hD : 1 ≤ D) (a : Fin n → Fin n → ℂ) (h : OnlyZero fun i => lin (a i) ^ D) : IsReg fun i => lin (a i) ^ D := by
  have hdet : IsUnit (Matrix.of a).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hv
    apply h
    intro i
    have := congrFun hv0 i
    rw [map_pow, eval_lin]
    have e : ∑ j, a i j * v j = 0 := this
    rw [e, zero_pow (by omega)]
  have hinv : (Matrix.of a) * (Matrix.of a)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hinv' : (Matrix.of a)⁻¹ * (Matrix.of a) = 1 := Matrix.nonsing_inv_mul _ hdet
  have h1 := reg_equiv (sub (Matrix.of a)) (sub (Matrix.of a)⁻¹) (sub_comp _ _ hinv') (sub_comp _ _ hinv) (reg_pow (n := n) D)
  have h2 : (fun i => sub (Matrix.of a) ((X i : Po n) ^ D)) = fun i => lin (a i) ^ D := by
    funext i
    rw [map_pow]
    congr 1
    exact aeval_X _ i
  rwa [h2] at h1

theorem Jc_eq_of {n : ℕ} {f g : Fin n → Po n} {k : ℕ} (h : ∀ j : Fin n, j.val < k → f j = g j) : Jc f k = Jc g k := by
  unfold Jc
  congr 1
  ext p
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, h j hj⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, (h j hj).symm⟩

theorem mem_span_eval {n : ℕ} {ι : Type*} {f : ι → Po n} {x : Fin n → ℂ} (h : ∀ i, eval x (f i) = 0) : ∀ p ∈ Ideal.span (Set.range f), eval x p = 0 := by
  intro p hp
  have : Ideal.span (Set.range f) ≤ RingHom.ker (eval x) := by
    rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact h i
  exact this hp

theorem hsop_reg_aux {D : ℕ} (hD : 1 ≤ D) : ∀ (k n : ℕ) (f : Fin n → Po n), (∀ i, (f i).IsHomogeneous D) → OnlyZero f →
    (∃ s : Finset (Fin n), s.card ≤ k ∧ ∀ i, i ∉ s → ∃ a : Fin n → ℂ, f i = lin a ^ D) → IsReg f := by
  classical
  intro k
  induction k with
  | zero =>
    rintro n f hf h0 ⟨s, hs, hs'⟩
    have hs0 : s = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hs)
    subst hs0
    choose a ha using fun i => hs' i (Finset.notMem_empty i)
    have : f = fun i => lin (a i) ^ D := funext ha
    rw [this] at h0 ⊢
    exact reg_lin hD a h0
  | succ k ih =>
    rintro n f hf h0 ⟨s, hs, hs'⟩
    rcases s.eq_empty_or_nonempty with he | ⟨i, hi⟩
    · exact ih n f hf h0 ⟨s, by rw [he]; simp, hs'⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
    let I : Ideal (Po (m + 1)) := Ideal.span (Set.range fun j : {j // j ≠ i} => f j)
    have hIz : ∀ x : Fin (m + 1) → ℂ, (∀ p ∈ I, eval x p = 0) ↔ ∀ j, j ≠ i → eval x (f j) = 0 := by
      intro x
      constructor
      · intro h j hj; exact h _ (Ideal.subset_span ⟨⟨j, hj⟩, rfl⟩)
      · intro h; exact mem_span_eval fun j => h j.1 j.2
    obtain ⟨a, ha⟩ := avoid I (by
        intro x hx c
        rw [hIz] at hx ⊢
        intro j hj; rw [homog_scale (hf j), hx j hj, mul_zero]) (f i) (by
        have := homog_scale (hf i) 0 0
        rwa [zero_smul, zero_pow (by omega), zero_mul] at this) (by
        intro x hx hxi
        apply h0
        intro j
        by_cases hj : j = i
        · rw [hj]; exact hxi
        · exact (hIz x).1 hx j hj)
    let f' : Fin (m + 1) → Po (m + 1) := Function.update f i (lin a ^ D)
    have hlin : (lin a ^ D : Po (m + 1)).IsHomogeneous D := by have := (lin_homog a).pow D; rwa [one_mul] at this
    have hf' : ∀ j, (f' j).IsHomogeneous D := by
      intro j
      by_cases hj : j = i
      · subst hj; simp only [f', Function.update_self]; exact hlin
      · simp only [f', Function.update_of_ne hj]; exact hf j
    have h0' : OnlyZero f' := by
      intro x hx
      apply ha x
      · rw [hIz]
        intro j hj
        have := hx j
        simp only [f', Function.update_of_ne hj] at this; exact this
      · have := hx i
        simp only [f', Function.update_self, map_pow] at this
        rw [← eval_lin]; exact (pow_eq_zero_iff (by omega)).1 this
    have hreg' : IsReg f' := by
      refine ih _ f' hf' h0' ⟨s.erase i, ?_, ?_⟩
      · rw [Finset.card_erase_of_mem hi]; omega
      · intro j hj
        by_cases hji : j = i
        · subst hji; exact ⟨a, by simp only [f', Function.update_self]⟩
        · obtain ⟨b, hb⟩ := hs' j fun h => hj (Finset.mem_erase.2 ⟨hji, h⟩)
          exact ⟨b, by simp only [f', Function.update_of_ne hji]; exact hb⟩
    let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap i (Fin.last m)
    have hσ : σ (Fin.last m) = i := Equiv.swap_apply_right _ _
    have hσ' : ∀ j, j ≠ Fin.last m → σ j ≠ i := fun j hj h => hj (σ.injective (h.trans hσ.symm))
    have hrange : ∀ g : Fin (m + 1) → Po (m + 1), Jc (fun j => g (σ j)) (m + 1) = Jc g (m + 1) := by
      intro g
      rw [Jc_range, Jc_range]; congr 1; exact σ.surjective.range_comp g
    have hr1 : IsReg fun j => f' (σ j) := reg_change hD hf' (fun j => hf' _) (hrange f').symm hreg'
    have hsame : ∀ j, j ≠ Fin.last m → f' (σ j) = f (σ j) := fun j hj => by
      simp only [f', Function.update_of_ne (hσ' j hj)]
    have hJ : ∀ k, k ≤ m → Jc (fun j => f' (σ j)) k = Jc (fun j => f (σ j)) k := by
      intro k hk
      exact Jc_eq_of fun j hj => hsame j fun h => by rw [h, Fin.val_last] at hj; omega
    have hr2 : IsReg fun j => f (σ j) := by
      intro j x hx
      by_cases hj : j = Fin.last m
      · subst hj
        rw [Fin.val_last] at hx ⊢
        have hIe : ∀ g : Fin (m + 1) → Po (m + 1), Jc (fun j => g (σ j)) m ⊔ Ideal.span {g (σ (Fin.last m))} = Jc g (m + 1) := by
          intro g
          rw [← hrange g]
          exact (Jc_succ (fun j => g (σ j)) (Fin.last m)).symm
        refine exchange hD (I := Jc (fun j => f (σ j)) m) (f := f (σ (Fin.last m))) (g := lin a ^ D) (homog_Jc (fun j => hf _) m (by omega)) (hf _) hlin ?_ ?_ ?_ x hx
        · intro y hy
          have := hr1 (Fin.last m) y
          simp only [Fin.val_last] at this
          rw [hJ m le_rfl] at this
          apply this
          simp only [hσ, f', Function.update_self]; exact hy
        · have h3 := hIe f'
          rw [hJ m le_rfl, hσ, show f' i = lin a ^ D from Function.update_self _ _ _] at h3
          rw [h3, Jc_range]
          exact high_mem _ fun y hy => h0' y fun j => hy _ (Ideal.subset_span ⟨j, rfl⟩)
        · rw [hIe f, Jc_range]
          exact high_mem _ fun y hy => h0 y fun j => hy _ (Ideal.subset_span ⟨j, rfl⟩)
      · have hjm : j.val ≤ m := by have := j.isLt; omega
        have := hr1 j x
        rw [hJ j.val hjm] at this
        apply this
        simp only [hsame j hj]; exact hx
    exact reg_change hD (fun j => hf _) hf (hrange f) hr2

/-- Forms of one degree `D ≥ 1`, as many as there are variables, with only the trivial common zero, are a regular sequence. -/
theorem hsop_reg {n D : ℕ} (hD : 1 ≤ D) (f : Fin n → Po n) (hf : ∀ i, (f i).IsHomogeneous D) (h0 : OnlyZero f) : IsReg f :=
  hsop_reg_aux hD n n f hf h0 ⟨Finset.univ, by simp, fun i hi => absurd (Finset.mem_univ i) hi⟩

/-! ### First syzygies of a regular sequence -/
theorem syz_aux {n : ℕ} (f : Fin n → Po n) (hf : IsReg f) : ∀ k ≤ n, ∀ h : Fin n → Po n, (∀ i, k ≤ i.val → h i = 0) → ∑ i, h i * f i = 0 →
    ∃ a : Fin n → Fin n → Po n, (∀ i j, a i j = - a j i) ∧ (∀ i, a i i = 0) ∧ ∀ i, h i = ∑ j, a i j * f j := by
  classical
  intro k
  induction k with
  | zero =>
    intro _ h hh _
    exact ⟨fun _ _ => 0, fun _ _ => by simp, fun _ => rfl, fun i => by simp [hh i (Nat.zero_le _)]⟩
  | succ k ih =>
    intro hk h hh hs
    let κ : Fin n := ⟨k, hk⟩
    have hJ : Jc f k = Ideal.span (Set.range fun j : Fin n => if j.val < k then f j else 0) := by
      unfold Jc
      apply le_antisymm
      · rw [Ideal.span_le]; rintro _ ⟨j, hj, rfl⟩; exact Ideal.subset_span ⟨j, by simp [hj]⟩
      · rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩
        by_cases hj : j.val < k
        · simp only [hj, if_true]; exact Ideal.subset_span ⟨j, hj, rfl⟩
        · simp only [hj, if_false]; exact Ideal.zero_mem _
    have h1 : h κ ∈ Jc f k := by
      apply hf κ
      have h2 : f κ * h κ = - ∑ i ∈ Finset.univ.erase κ, h i * f i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ κ)] at hs
        linear_combination hs
      rw [h2]
      refine Submodule.neg_mem _ (Ideal.sum_mem _ fun i hi => ?_)
      have hne := Finset.ne_of_mem_erase hi
      by_cases hik : i.val < k
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, hik, rfl⟩)
      · rw [hh i (by have : i.val ≠ k := fun h => hne (Fin.ext h); omega), zero_mul]; exact Ideal.zero_mem _
    rw [hJ, Ideal.mem_span_range_iff_exists_fun] at h1
    obtain ⟨b0, hb0⟩ := h1
    let b : Fin n → Po n := fun j => if j.val < k then b0 j else 0
    have hb : ∑ j, b j * f j = h κ := by
      rw [← hb0]; refine Finset.sum_congr rfl fun j _ => ?_
      simp only [b]; split_ifs <;> simp
    have hbκ : b κ = 0 := by simp [b, κ]
    let h' : Fin n → Po n := fun i => if i = κ then 0 else h i + b i * f κ
    have hs' : ∑ i, h' i * f i = 0 := by
      have e : ∀ i, h' i * f i = h i * f i + (b i * f i) * f κ - (if i = κ then h κ * f κ else 0) := by
        intro i
        simp only [h']
        split_ifs with hi
        · rw [hi, hbκ]; ring
        · ring
      rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib, Finset.sum_add_distrib, hs, ← Finset.sum_mul, hb,
        Finset.sum_ite_eq' Finset.univ κ, if_pos (Finset.mem_univ κ)]; ring
    obtain ⟨a, a1, a2, a3⟩ := ih (by omega) h' (by
      intro i hi
      simp only [h']
      split_ifs with hik
      · rfl
      · have : k + 1 ≤ i.val := by have : i.val ≠ k := fun h => hik (Fin.ext h); omega
        rw [hh i this]; simp [b, show ¬ i.val < k by omega]) hs'
    refine ⟨fun i j => a i j + (if i = κ then b j else 0) - (if j = κ then b i else 0), fun i j => ?_, fun i => ?_, fun i => ?_⟩
    · beta_reduce; rw [a1 i j]; ring
    · beta_reduce; rw [a2 i]; ring
    · have e : ∀ j, (a i j + (if i = κ then b j else 0) - (if j = κ then b i else 0)) * f j =
          a i j * f j + (if i = κ then b j * f j else 0) - (if j = κ then b i * f κ else 0) := by
        intro j
        split_ifs with h1 h2 h2
        · rw [h2]; ring
        · ring
        · rw [h2]; ring
        · ring
      rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← a3,
        Finset.sum_ite_eq' Finset.univ κ, if_pos (Finset.mem_univ κ)]
      simp only [h']
      split_ifs with hi
      · rw [hi, hbκ, hb]; ring
      · rw [Finset.sum_const_zero]; ring

/-- The relations between the members of a regular sequence are the trivial ones. -/
theorem syz {n : ℕ} (f : Fin n → Po n) (hf : IsReg f) (h : Fin n → Po n) (hs : ∑ i, h i * f i = 0) :
    ∃ a : Fin n → Fin n → Po n, (∀ i j, a i j = - a j i) ∧ (∀ i, a i i = 0) ∧ ∀ i, h i = ∑ j, a i j * f j :=
  syz_aux f hf n le_rfl h (fun i hi => absurd i.isLt (not_lt.2 hi)) hs

end N3LAST

end

section

namespace N3LAST

open MvPolynomial FCKOSZ

/-! ### Decomposition of a graded quotient -/
/-- The projection of the quotient on the degree `d` part. -/
noncomputable def compQ {n : ℕ} (I : Ideal (Po n)) (hI : Homog I) (d : ℕ) : (Po n ⧸ I) →ₗ[ℂ] (Po n ⧸ I) :=
  Submodule.mapQ (I.restrictScalars ℂ) (I.restrictScalars ℂ) (homogeneousComponent d) (fun f hf => hI d f hf)

theorem compQ_mk {n : ℕ} (I : Ideal (Po n)) (hI : Homog I) (d : ℕ) (p : Po n) :
    compQ I hI d (Ideal.Quotient.mk I p) = Ideal.Quotient.mk I (homogeneousComponent d p) := rfl

theorem pieces_internal {n : ℕ} (I : Ideal (Po n)) (hI : Homog I) (M : ℕ) (hM : ∀ d, M < d → piece I d = ⊥) :
    DirectSum.IsInternal fun d : Fin (M + 1) => piece I d := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · rw [iSupIndep_def]
    intro d
    rw [Submodule.disjoint_def]
    intro x hx hx'
    obtain ⟨p, hp, rfl⟩ := mem_piece.1 hx
    have h1 : compQ I hI d (Ideal.Quotient.mk I p) = Ideal.Quotient.mk I p := by
      rw [compQ_mk, homogeneousComponent_of_mem hp, if_pos rfl]
    have h2 : (⨆ j, ⨆ (_ : j ≠ d), piece I (j : ℕ)) ≤ LinearMap.ker (compQ I hI d) := by
      refine iSup₂_le fun j hj => ?_
      intro y hy
      obtain ⟨q, hq, rfl⟩ := mem_piece.1 hy
      rw [LinearMap.mem_ker, compQ_mk, homogeneousComponent_of_mem hq, if_neg fun h => hj (Fin.ext h.symm), map_zero]
    rw [← h1]; exact h2 hx'
  · rw [eq_top_iff]
    rintro x -
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← sum_homogeneousComponent p, map_sum]
    refine Submodule.sum_mem _ fun d _ => ?_
    have h1 : Ideal.Quotient.mk I (homogeneousComponent d p) ∈ piece I d := mem_piece.2 ⟨_, homogeneousComponent_isHomogeneous d p, rfl⟩
    by_cases hd : M < d
    · rw [hM d hd, Submodule.mem_bot] at h1; rw [h1]; exact Submodule.zero_mem _
    · exact Submodule.mem_iSup_of_mem (⟨d, by omega⟩ : Fin (M + 1)) h1

theorem quot_finite {n : ℕ} (I : Ideal (Po n)) (hI : Homog I) (M : ℕ) (hM : ∀ d, M < d → piece I d = ⊥) : FiniteDimensional ℂ (Po n ⧸ I) := by
  have h := (pieces_internal I hI M hM).submodule_iSup_eq_top
  have : FiniteDimensional ℂ (⨆ d : Fin (M + 1), piece I d : Submodule ℂ (Po n ⧸ I)) := inferInstance
  rw [h] at this
  exact Module.finite_def.2 (Module.finite_def.1 (Module.Finite.of_surjective (⊤ : Submodule ℂ (Po n ⧸ I)).subtype (fun x => ⟨⟨x, trivial⟩, rfl⟩)))

/-- The trace of a map that is a graded algebra map up to a scalar in each degree. -/
theorem trace_graded {n : ℕ} (I : Ideal (Po n)) (hI : Homog I) (M : ℕ) (hM : ∀ d, M < d → piece I d = ⊥) (T : (Po n ⧸ I) →ₗ[ℂ] (Po n ⧸ I))
    {φ : Po n →ₐ[ℂ] Po n} (hφ : Graded φ) (h : I ≤ I.comap φ) (c : ℕ → ℂ)
    (hT : ∀ d, ∀ p : Po n, p.IsHomogeneous d → T (Ideal.Quotient.mk I p) = c d • Ideal.Quotient.mk I (φ p)) :
    LinearMap.trace ℂ _ T = ∑ d ∈ Finset.range (M + 1), c d * gtr hφ I h d := by
  haveI := quot_finite I hI M hM
  have hmaps : ∀ d : Fin (M + 1), Set.MapsTo T (piece I d) (piece I d) := by
    intro d x hx
    obtain ⟨p, hp, rfl⟩ := mem_piece.1 hx
    rw [hT d p hp]
    exact Submodule.smul_mem _ _ (mem_piece.2 ⟨φ p, hφ _ _ hp, rfl⟩)
  rw [LinearMap.trace_eq_sum_trace_restrict (pieces_internal I hI M hM) hmaps, ← Fin.sum_univ_eq_sum_range (fun d => c d * gtr hφ I h d)]
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold gtr
  rw [← smul_eq_mul, ← map_smul]
  congr 1
  apply LinearMap.ext
  rintro ⟨x, hx⟩
  obtain ⟨p, hp, rfl⟩ := mem_piece.1 hx
  apply Subtype.ext
  exact hT d p hp

end N3LAST

end

section

namespace N3LAST

open MvPolynomial FCKOSZ

theorem td_le {n M : ℕ} {p : Po n} : p.totalDegree ≤ M ↔ ∀ s ∈ p.support, s.degree ≤ M := by
  unfold totalDegree
  rw [Finset.sup_le_iff]
  refine forall₂_congr fun s _ => ?_
  rw [Finsupp.degree_eq_sum, Finsupp.sum_fintype _ _ (fun _ => rfl)]

theorem degree_le_of_comp {n e : ℕ} {p : Po n} (h1 : p.totalDegree ≤ e + 1) (h2 : homogeneousComponent (e + 1) p = 0) : p.totalDegree ≤ e := by
  rw [td_le] at h1 ⊢
  intro s hs
  have h3 := h1 s hs
  by_contra h4
  have h5 : s.degree = e + 1 := le_antisymm h3 (by omega)
  have h6 : (homogeneousComponent (e + 1) p).coeff s = (0 : Po n).coeff s := by rw [h2]
  rw [coeff_homogeneousComponent, if_pos h5] at h6
  exact (mem_support_iff.1 hs) h6

section Deform

variable {n t : ℕ} {f g : Fin n → Po n}

theorem comp_top {a : ℕ} {h f0 g0 : Po n} (hh : h.totalDegree ≤ a) (hf : f0.IsHomogeneous t) (hg : ∃ r : Po n, g0 = f0 + r ∧ r.totalDegree < t) :
    homogeneousComponent (a + t) (h * g0) = f0 * homogeneousComponent a h := by
  obtain ⟨r, rfl, hr⟩ := hg
  rw [mul_add, map_add, mul_comm h f0, comp_mul f0 h hf a, homogeneousComponent_eq_zero (a + t) (h * r), add_zero]
  exact lt_of_le_of_lt (totalDegree_mul _ _) (by omega)

variable (hf : ∀ i, (f i).IsHomogeneous t) (hreg : IsReg f) (hg : ∀ i, ∃ r : Po n, g i = f i + r ∧ r.totalDegree < t)

include hf hreg hg in
theorem top_aux : ∀ (e : ℕ) (h : Fin n → Po n) (N : ℕ), (∀ i, (h i).totalDegree ≤ e) → (∑ i, h i * g i).totalDegree ≤ N →
    homogeneousComponent N (∑ i, h i * g i) ∈ Ideal.span (Set.range f) := by
  have hsum : ∀ (a : ℕ) (h : Fin n → Po n), (∀ i, (h i).totalDegree ≤ a) →
      homogeneousComponent (a + t) (∑ i, h i * g i) = ∑ i, homogeneousComponent a (h i) * f i := by
    intro a h hh
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [comp_top (hh i) (hf i) (hg i), mul_comm]
  have hmem : ∀ (a : ℕ) (h : Fin n → Po n), (∀ i, (h i).totalDegree ≤ a) → homogeneousComponent (a + t) (∑ i, h i * g i) ∈ Ideal.span (Set.range f) := by
    intro a h hh
    rw [hsum a h hh]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  intro e
  induction e with
  | zero =>
    intro h N hh hN
    by_cases hNt : t ≤ N
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hNt
      exact hmem a h fun i => (hh i).trans (Nat.zero_le _)
    · have h1 := hsum 0 h hh
      rw [homogeneousComponent_eq_zero _ _ (by omega)] at h1
      obtain ⟨a, -, -, ha⟩ := syz f hreg _ h1.symm
      have h2 : ∀ i, h i = 0 := by
        intro i
        have h3 := congrArg (homogeneousComponent 0) (ha i)
        rw [homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous 0 (h i)), if_pos rfl, map_sum] at h3
        have h4 : ∀ j, homogeneousComponent 0 (a i j * f j) = 0 := fun j => by
          rw [mul_comm]; exact comp_mul_low _ _ (hf j) 0 (by omega)
        rw [Finset.sum_congr rfl fun j _ => h4 j, Finset.sum_const_zero] at h3
        have h5 := totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 (hh i))
        rw [homogeneousComponent_zero] at h3
        rw [h5]; exact h3
      simp [h2]
  | succ e ih =>
    intro h N hh hN
    by_cases hNt : e + 1 + t ≤ N
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' (show t ≤ N by omega)
      exact hmem a h fun i => (hh i).trans (by omega)
    · have h1 := hsum (e + 1) h hh
      rw [homogeneousComponent_eq_zero _ _ (by omega)] at h1
      obtain ⟨a, a1, a2, ha⟩ := syz f hreg _ h1.symm
      by_cases het : t ≤ e + 1
      · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' het
        let b : Fin n → Fin n → Po n := fun i j => homogeneousComponent c (a i j)
        have hb : ∀ i, homogeneousComponent (e + 1) (h i) = ∑ j, b i j * f j := by
          intro i
          have h3 := congrArg (homogeneousComponent (e + 1)) (ha i)
          rw [homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous (e + 1) (h i)), if_pos rfl, map_sum, hc] at h3
          rw [hc, h3]
          exact Finset.sum_congr rfl fun j _ => by rw [mul_comm (a i j), comp_mul _ _ (hf j) c, mul_comm]
        have hz : ∑ i, (∑ j, b i j * g j) * g i = 0 := by
          have e1 : ∑ i, (∑ j, b i j * g j) * g i = ∑ i, ∑ j, b i j * (g j * g i) :=
            Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
          have e2 : ∑ i, ∑ j, b i j * (g j * g i) = - ∑ i, ∑ j, b i j * (g j * g i) := by
            conv_lhs => rw [Finset.sum_comm]
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [b]; rw [a1 j i, map_neg]; ring
          rw [e1]; exact self_eq_neg.1 e2
        have hbd : ∀ i j, (b i j).totalDegree ≤ c := fun i j => (homogeneousComponent_isHomogeneous c (a i j)).totalDegree_le
        have hgd : ∀ j, (g j).totalDegree ≤ t := fun j => by
          obtain ⟨r, hr, hr2⟩ := hg j
          rw [hr]; exact (totalDegree_add _ _).trans (max_le (hf j).totalDegree_le hr2.le)
        have h7 := ih (fun i => h i - ∑ j, b i j * g j) N (by
          intro i
          apply degree_le_of_comp
          · refine (totalDegree_sub _ _).trans (max_le (hh i) (totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans ?_))
            have := hbd i j; have := hgd j; omega
          · rw [map_sub, hb i, map_sum, sub_eq_zero]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hc, comp_top (hbd i j) (hf j) (hg j), homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous c (a i j)), if_pos rfl, mul_comm])
        have e3 : ∑ i, (h i - ∑ j, b i j * g j) * g i = ∑ i, h i * g i := by
          simp only [sub_mul]; rw [Finset.sum_sub_distrib, hz, sub_zero]
        rw [e3] at h7
        exact h7 hN
      · refine ih h N (fun i => degree_le_of_comp (hh i) ?_) hN
        have h3 := congrArg (homogeneousComponent (e + 1)) (ha i)
        rw [homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous (e + 1) (h i)), if_pos rfl, map_sum] at h3
        rw [h3]
        exact Finset.sum_eq_zero fun j _ => by rw [mul_comm]; exact comp_mul_low _ _ (hf j) _ (by omega)

/-- Polynomials of degree less than `M`. -/
noncomputable def Vlt (n M : ℕ) : Submodule ℂ (Po n) := restrictSupport ℂ {s | s.degree < M}

theorem mem_Vlt {M : ℕ} {p : Po n} : p ∈ Vlt n M ↔ ∀ s ∈ p.support, s.degree < M := by
  unfold Vlt; rw [mem_restrictSupport_iff]; exact Iff.rfl

theorem mem_Vlt_succ {M : ℕ} {p : Po n} : p ∈ Vlt n (M + 1) ↔ p.totalDegree ≤ M := by
  rw [mem_Vlt, td_le]
  exact forall₂_congr fun s _ => Nat.lt_succ_iff

instance (M : ℕ) : FiniteDimensional ℂ (Vlt n M) := by
  have h : Vlt n M ≤ restrictTotalDegree (Fin n) ℂ M := by
    intro p hp
    rw [mem_restrictTotalDegree, ← mem_Vlt_succ]
    rw [mem_Vlt] at hp ⊢
    exact fun s hs => (hp s hs).trans (Nat.lt_succ_self _)
  exact Submodule.finiteDimensional_of_le h

/-- The part of the ideal of the `g i` in degrees less than `M`. -/
noncomputable def Ilt (g : Fin n → Po n) (M : ℕ) : Submodule ℂ (Po n) := (Ideal.span (Set.range g)).restrictScalars ℂ ⊓ Vlt n M

include hf hreg hg in
theorem finrank_Ilt (M : ℕ) : Module.finrank ℂ (Ilt g M) = ∑ k ∈ Finset.range M,
    Module.finrank ℂ ((Ideal.span (Set.range f)).restrictScalars ℂ ⊓ homogeneousSubmodule (Fin n) ℂ k : Submodule ℂ (Po n)) := by
  induction M with
  | zero =>
    have : Ilt g 0 = ⊥ := by
      rw [eq_bot_iff]
      intro p hp
      have h1 := mem_Vlt.1 hp.2
      rw [Submodule.mem_bot, ← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
      exact fun s hs => Nat.not_lt_zero _ (h1 s hs)
    rw [this, finrank_bot, Finset.sum_range_zero]
  | succ M ih =>
    haveI : FiniteDimensional ℂ (Ilt g (M + 1)) := Submodule.finiteDimensional_of_le inf_le_right
    let c : Ilt g (M + 1) →ₗ[ℂ] Po n := (homogeneousComponent M).comp (Submodule.subtype _)
    have h1 := LinearMap.finrank_range_add_finrank_ker c
    have h2 : LinearMap.range c = (Ideal.span (Set.range f)).restrictScalars ℂ ⊓ homogeneousSubmodule (Fin n) ℂ M := by
      apply le_antisymm
      · rintro _ ⟨⟨p, hp⟩, rfl⟩
        refine ⟨?_, homogeneousComponent_isHomogeneous M p⟩
        obtain ⟨h, hh⟩ := Ideal.mem_span_range_iff_exists_fun.1 hp.1
        change homogeneousComponent M p ∈ Ideal.span (Set.range f)
        have h3 : p.totalDegree ≤ M := mem_Vlt_succ.1 hp.2
        rw [← hh] at h3 ⊢
        exact top_aux hf hreg hg (Finset.univ.sup fun i => (h i).totalDegree) h M (fun i => Finset.le_sup (f := fun i => (h i).totalDegree) (Finset.mem_univ i)) h3
      · rintro p ⟨hp, hpM⟩
        obtain ⟨h, hh⟩ := Ideal.mem_span_range_iff_exists_fun.1 hp
        have h4 : homogeneousComponent M p = p := by rw [homogeneousComponent_of_mem hpM, if_pos rfl]
        by_cases hMt : t ≤ M
        · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hMt
          have hd : ∀ i, (homogeneousComponent a (h i)).totalDegree ≤ a := fun i => (homogeneousComponent_isHomogeneous a (h i)).totalDegree_le
          have hgd : ∀ j, (g j).totalDegree ≤ t := fun j => by
            obtain ⟨r, hr, hr2⟩ := hg j
            rw [hr]; exact (totalDegree_add _ _).trans (max_le (hf j).totalDegree_le hr2.le)
          refine ⟨⟨∑ i, homogeneousComponent a (h i) * g i, ?_, ?_⟩, ?_⟩
          · exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
          · change _ ∈ Vlt n _
            rw [mem_Vlt_succ]
            exact totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans (add_le_add (hd i) (hgd i))
          · change homogeneousComponent (a + t) (∑ i, homogeneousComponent a (h i) * g i) = p
            rw [map_sum, ← h4, ← hh, map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [comp_top (hd i) (hf i) (hg i), homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous a (h i)), if_pos rfl, mul_comm (h i), comp_mul _ _ (hf i) a]
        · have h5 : p = 0 := by
            rw [← h4, ← hh, map_sum]
            exact Finset.sum_eq_zero fun i _ => by rw [mul_comm]; exact comp_mul_low _ _ (hf i) M (by omega)
          rw [h5]; exact Submodule.zero_mem _
    have h3 : Module.finrank ℂ (LinearMap.ker c) = Module.finrank ℂ (Ilt g M) := by
      have : (LinearMap.ker c).map (Submodule.subtype _) = Ilt g M := by
        ext p
        constructor
        · rintro ⟨⟨q, hq⟩, hq0, rfl⟩
          refine ⟨hq.1, ?_⟩
          have h5 : homogeneousComponent M q = 0 := hq0
          change q ∈ Vlt n M
          rw [mem_Vlt]
          intro s hs
          have h6 := mem_Vlt.1 hq.2 s hs
          rcases Nat.lt_succ_iff_lt_or_eq.1 h6 with h7 | h7
          · exact h7
          · have h8 : (homogeneousComponent M q).coeff s = (0 : Po n).coeff s := by rw [h5]
            rw [coeff_homogeneousComponent, if_pos h7] at h8
            exact absurd h8 (mem_support_iff.1 hs)
        · intro hp
          have hp2 := mem_Vlt.1 hp.2
          refine ⟨⟨p, hp.1, mem_Vlt.2 fun s hs => (hp2 s hs).trans (Nat.lt_succ_self _)⟩, ?_, rfl⟩
          change homogeneousComponent M p = 0
          ext s
          rw [coeff_homogeneousComponent]
          split_ifs with h5
          · by_contra h6; have := hp2 s (mem_support_iff.2 h6); omega
          · rfl
      rw [← Submodule.finrank_map_subtype_eq, this]
    rw [h2, h3, ih] at h1
    rw [Finset.sum_range_succ, ← h1, add_comm]

include hf hg in
theorem reduce (ht : 1 ≤ t) (h0 : OnlyZero f) : ∃ M, (Ideal.span (Set.range g)).restrictScalars ℂ ⊔ Vlt n M = ⊤ := by
  obtain ⟨N, hN⟩ := high_mem (Ideal.span (Set.range f)) fun x hx => h0 x fun i => hx _ (Ideal.subset_span ⟨i, rfl⟩)
  refine ⟨N + t, ?_⟩
  rw [eq_top_iff]
  rintro p -
  have key : ∀ e, ∀ q : Po n, q.totalDegree ≤ e → q ∈ (Ideal.span (Set.range g)).restrictScalars ℂ ⊔ Vlt n (N + t) := by
    intro e
    induction e with
    | zero =>
      intro q hq
      refine Submodule.mem_sup_right ?_
      obtain ⟨M', hM'⟩ : ∃ M', N + t = M' + 1 := ⟨N + t - 1, by omega⟩
      rw [hM', mem_Vlt_succ]; omega
    | succ e ih =>
      intro q hq
      by_cases he : e + 1 < N + t
      · refine Submodule.mem_sup_right ?_
        obtain ⟨M', hM'⟩ : ∃ M', N + t = M' + 1 := ⟨N + t - 1, by omega⟩
        rw [hM', mem_Vlt_succ]; omega
      · obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' (show t ≤ e + 1 by omega)
        obtain ⟨h, hh⟩ := Ideal.mem_span_range_iff_exists_fun.1 (hN (e + 1) (by omega) _ (homogeneousComponent_isHomogeneous (e + 1) q))
        have hd : ∀ i, (homogeneousComponent a (h i)).totalDegree ≤ a := fun i => (homogeneousComponent_isHomogeneous a (h i)).totalDegree_le
        have hgd : ∀ j, (g j).totalDegree ≤ t := fun j => by
          obtain ⟨r, hr, hr2⟩ := hg j
          rw [hr]; exact (totalDegree_add _ _).trans (max_le (hf j).totalDegree_le hr2.le)
        have h1 : (∑ i, homogeneousComponent a (h i) * g i) ∈ Ideal.span (Set.range g) :=
          Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
        have h2 : (q - ∑ i, homogeneousComponent a (h i) * g i).totalDegree ≤ e := by
          apply degree_le_of_comp
          · refine (totalDegree_sub _ _).trans (max_le hq (totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans ?_))
            have := hd i; have := hgd i; omega
          · rw [map_sub, sub_eq_zero, map_sum]
            have h3 := congrArg (homogeneousComponent (e + 1)) hh
            rw [homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous (e + 1) q), if_pos rfl, map_sum] at h3
            rw [← h3, ha]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [comp_top (hd i) (hf i) (hg i), homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous a (h i)), if_pos rfl, mul_comm (h i), comp_mul _ _ (hf i) a]
        have h4 := Submodule.add_mem _ (Submodule.mem_sup_left (show (∑ i, homogeneousComponent a (h i) * g i) ∈ (Ideal.span (Set.range g)).restrictScalars ℂ from h1)) (ih _ h2)
        rwa [add_sub_cancel] at h4
  exact key _ p le_rfl

theorem finrank_of_sup {I : Ideal (Po n)} {M : ℕ} (h : I.restrictScalars ℂ ⊔ Vlt n M = ⊤) :
    FiniteDimensional ℂ (Po n ⧸ I) ∧ Module.finrank ℂ (Po n ⧸ I) + Module.finrank ℂ (I.restrictScalars ℂ ⊓ Vlt n M : Submodule ℂ (Po n)) = Module.finrank ℂ (Vlt n M) := by
  let c : Vlt n M →ₗ[ℂ] (Po n ⧸ I) := (Ideal.Quotient.mkₐ ℂ I).toLinearMap.comp (Submodule.subtype _)
  have hs : Function.Surjective c := by
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (show p ∈ I.restrictScalars ℂ ⊔ Vlt n M by rw [h]; trivial)
    refine ⟨⟨b, hb⟩, ?_⟩
    change Ideal.Quotient.mk I b = Ideal.Quotient.mk I p
    rw [← hab, map_add, Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_add]
  refine ⟨Module.Finite.of_surjective c hs, ?_⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker c
  rw [LinearMap.range_eq_top.2 hs, finrank_top] at h1
  rw [← h1]
  congr 1
  rw [← Submodule.finrank_map_subtype_eq]
  have : (LinearMap.ker c).map (Submodule.subtype _) = I.restrictScalars ℂ ⊓ Vlt n M := by
    ext p
    constructor
    · rintro ⟨⟨q, hq⟩, hq0, rfl⟩; exact ⟨Ideal.Quotient.eq_zero_iff_mem.1 hq0, hq⟩
    · intro hp; exact ⟨⟨p, hp.2⟩, Ideal.Quotient.eq_zero_iff_mem.2 hp.1, rfl⟩
  rw [this]

include hf hreg hg in
/-- The quotient by the deformed sequence is finite-dimensional, of the same dimension. -/
theorem deform_finrank (ht : 1 ≤ t) (h0 : OnlyZero f) : FiniteDimensional ℂ (Po n ⧸ Ideal.span (Set.range g)) ∧
    Module.finrank ℂ (Po n ⧸ Ideal.span (Set.range g)) = Module.finrank ℂ (Po n ⧸ Ideal.span (Set.range f)) := by
  have hff : ∀ i, ∃ r : Po n, f i = f i + r ∧ r.totalDegree < t := fun i => ⟨0, by rw [add_zero], by rw [totalDegree_zero]; omega⟩
  obtain ⟨M, hM⟩ := reduce hf hg ht h0
  obtain ⟨M', hM'⟩ := reduce hf hff ht h0
  have mono : ∀ a b, a ≤ b → Vlt n a ≤ Vlt n b := fun a b hab p hp => mem_Vlt.2 fun s hs => (mem_Vlt.1 hp s hs).trans_le hab
  have hM1 : (Ideal.span (Set.range g)).restrictScalars ℂ ⊔ Vlt n (max M M') = ⊤ := by
    rw [eq_top_iff, ← hM]; exact sup_le_sup_left (mono _ _ (le_max_left _ _)) _
  have hM2 : (Ideal.span (Set.range f)).restrictScalars ℂ ⊔ Vlt n (max M M') = ⊤ := by
    rw [eq_top_iff, ← hM']; exact sup_le_sup_left (mono _ _ (le_max_right _ _)) _
  obtain ⟨f1, e1⟩ := finrank_of_sup hM1
  obtain ⟨-, e2⟩ := finrank_of_sup hM2
  refine ⟨f1, ?_⟩
  have e3 : Module.finrank ℂ ((Ideal.span (Set.range g)).restrictScalars ℂ ⊓ Vlt n (max M M') : Submodule ℂ (Po n)) = _ := finrank_Ilt hf hreg hg (max M M')
  have e4 : Module.finrank ℂ ((Ideal.span (Set.range f)).restrictScalars ℂ ⊓ Vlt n (max M M') : Submodule ℂ (Po n)) = _ := finrank_Ilt hf hreg hff (max M M')
  rw [e3] at e1; rw [e4] at e2
  omega

end Deform

end N3LAST

end
