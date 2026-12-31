/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.FilteredDeformationsNumber

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Place: Section 11.4, the first proof of Theorem 11.1(3) and (4).

=== PRINTED TEXT
"(3) and (4). Take $\lambda = \omega^j$ in (3) and $\lambda = \eta^j$ in (4). It generates the same group as $\omega_0^j$ or $\eta_0^j$, respectively. So by Proposition 11.2 the tuples in question correspond to the zeros $s$ of $A[t^{k+1}-t]$ or of $A[t^{k+1}-1]$ with $\lambda * s = s$. We apply Proposition 11.7, which we prove below from Lemma 5.5 alone, with these fields as $(Q_1, \ldots, Q_n)$. They have the $N_k$ simple zeros of Section 11.2. The weights of the monomials of $Q_i$ are $kh+d_i$ and, respectively, $d_i$ or $d_i-h$, and $\lambda$ has the same power for both weights, because $\lambda^{kh} = 1$ or $\lambda^{(k+1)h} = 1$. So by that proposition the number of these zeros is $\sum_j\lambda^{e_j}$, where the exponents are the weights of certain monomials. By the proof of (2) the sum $\sum_jq^{e_j}$ is the Hilbert series $\mathrm{Cat}^{(k)}(q)$. In (3) the factors of (11.1) with $\lambda^{d_i} \ne 1$ have the value $1$ at $q = \lambda$, because $\lambda^{kh} = 1$, and the others have the value $(kh+d_i)/d_i$. This gives the product."

=== HAND PROOF
The coordinate F_i of A_{k+1} is homogeneous of weight kh+d_i for the weights d_1, ..., d_n, and 0 is the only common zero. Let u_1, ..., u_N be monomials whose classes are a basis of C[s]/(F).
(Hilbert series) Substitute the basic invariants for the variables s. This is an isomorphism of C[s] with the ring A of the invariants, and a monomial of weight e goes to a form of degree e. In the degree e let A_e be the space of the invariant forms and J_e the part of the ideal of A that the images of the F_i generate. The images of the u_j with e_j = e are a basis of A_e modulo J_e: modulo the ideal each element of A_e is a combination of the images of the u_j, and the parts of the other degrees may be left out; they are independent since the substitution is injective. So the number of the j with e_j = e is dim A_e - dim J_e, the coefficient of the Hilbert series of A/(F). As the images of the F_i are a homogeneous system of parameters in A, which is Cohen-Macaulay, this series is prod(1 - q^{kh+d_i}) times the Hilbert series of A, and the latter is prod (1 - q^{d_i})^{-1}. So sum_j q^{e_j} = Cat^(k)(q).
(Counts) The coordinates of A[t^{k+1} - t] = A_{k+1} - A_1 differ from F_i by a term of weight d_i, and those of A[t^{k+1} - 1] = A_{k+1} - A_0 by a constant, which is 0 for i < n. For lambda^{kh} = 1 and for lambda^{(k+1)h} = 1 the condition of Proposition 11.7 is satisfied, since d_n = h. Both fields have N zeros. So the scaling by lambda fixes sum_j lambda^{e_j} zeros. The bijections of Proposition 11.2 carry the scaling by e^(2 pi i/(kh)) to the rotation of the tuples (v_0; v_1, ..., v_k), and the scaling by e^(2 pi i/((k+1)h)) to the other rotation. So the number of the tuples that the j-th power of the rotation fixes is Cat^(k) at the j-th power of the root of unity.

=== STATEMENTS
* hilbert : for weighted homogeneous polynomials F_i of weights D_i with the only common zero 0 and monomials u_x whose classes are a basis of the quotient: (sum_x q^{wt(u_x)}) prod (1 - q^{d_i}) = prod (1 - q^{D_i}).
* counts_again : in a Setting with a pencil, for k >= 0 and the coordinates F of A_{k+1}: there are monomials u_1, ..., u_N whose classes are a basis of C[s]/(F), such that sum_x q^{wt(u_x)} is Cat^(k)(q) (IsCat), such that for all j the number of the elements of NC c k that rotH^j fixes is sum_x eta^{j wt(u_x)} with eta = e^(2 pi i/((k+1)h)), and such that, for k = m+1, the number of the elements of NC c k that rotG^j fixes is sum_x omega^{j wt(u_x)} with omega = e^(2 pi i/(kh)). The proof uses Propositions 11.2 and 11.7 and does not use Theorem 11.1.

Differences. The exponent j is a natural number; the rotations have finite order, so this is all integers. The root of unity is the one of Proposition 11.2.

No published theorem is a hypothesis. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed text.
* hilbert : STRONGER.
* counts_again : WEAKER: it has one root of unity and the elements c that belong to it; the other primitive roots, the other elements c and the product formula are not in it.
-/

set_option autoImplicit false

open MvPolynomial Module Matrix
open ComplexParking ComplexParking.Printed ComplexParking.WBez
open ComplexParking.Sieve (NC rotH IsCat)
open HS (Bn H Rey Hsop J)
open StrongParking.NewFiltered (sc eval_mon eval_sc)
open NCL NCL.CRG NCL.CRG.Rp

namespace StrongParking.GapHilbert

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}

theorem aeval_hom (S : Setting W f d θ ds last h) {e : ℕ} {q : MvPolynomial (Fin n) ℂ} (hq : ∀ m ∈ q.support, wt d m = e) : aeval f q ∈ H n e := by
  refine hom_of_eval fun x => ?_
  rw [eval_aeval, eval_aeval]
  have h1 : (fun i => eval ((2 : ℂ) • x) (f i)) = sc d 2 (fun i => eval x (f i)) := funext fun i => by rw [NCL.Dat.hom_eval (S.inv.hom i)]; rfl
  rw [h1, eval_sc fun m hm => by rw [hq m hm]]

theorem pm_zero (S : Setting W f d θ ds last h) (z : Fin n → ℂ) (hz : Pm f z = 0) : z = 0 := by
  have := S.fin.finite
  have := Fintype.ofFinite W
  obtain ⟨D, μ, hμ, rfl, rfl, rfl, rfl, hR, h6, h7, h8⟩ := S.dat
  exact D.P_eq_zero hz

theorem hsop (S : Setting W f d θ ds last h) {F : Fin n → MvPolynomial (Fin n) ℂ} {D : Fin n → ℕ} (hF : ∀ l, ∀ m ∈ (F l).support, wt d m = D l) (hD : ∀ l, 1 ≤ D l)
    (h0 : ∀ z : Fin n → ℂ, (∀ l, eval z (F l) = 0) → z = 0) {A : Submodule ℂ (Bn n)} (hA : ∀ q : MvPolynomial (Fin n) ℂ, aeval f q ∈ A) : Hsop A (fun i => aeval f (F i)) D where
  hom i := aeval_hom S (hF i)
  pos i := hD i
  mem i := hA _
  zero z hz := by
    have h1 : (fun i => eval z (f i)) = 0 := h0 _ fun l => by have := hz l; rwa [eval_aeval] at this
    exact pm_zero S z h1

/-- **the Hilbert series of a graded complete intersection from a basis of monomials**. -/
theorem hilbert (S : Setting W f d θ ds last h) {F : Fin n → MvPolynomial (Fin n) ℂ} {D : Fin n → ℕ} (hF : ∀ l, ∀ m ∈ (F l).support, wt d m = D l) (hD : ∀ l, 1 ≤ D l)
    (h0 : ∀ z : Fin n → ℂ, (∀ l, eval z (F l) = 0) → z = 0) {N : ℕ} (u : Fin N → Fin n →₀ ℕ)
    (hu : LinearIndependent ℂ (fun x => qm (Ideal.span (Set.range F)) (monomial (u x) (1 : ℂ))))
    (hs : Submodule.span ℂ (Set.range fun x => qm (Ideal.span (Set.range F)) (monomial (u x) (1 : ℂ))) = ⊤) :
    (∑ x, Polynomial.X ^ wt d (u x) : Polynomial ℕ).map (Nat.castRingHom ℤ) * ∏ i, (1 - Polynomial.X ^ d i) = ∏ i, (1 - Polynomial.X ^ D i) := by
  classical
  have := S.crg.finite
  have := Fintype.ofFinite W
  have hdp := (inv_facts S).2.2.2
  let A : Submodule ℂ (Bn n) :=
    { carrier := {p | IsInv W p}
      add_mem' := fun ha hb => IsInv.add ha hb
      zero_mem' := IsInv.zero
      smul_mem' := fun c p hp => by rw [Set.mem_ofPred_eq, smul_eq_C_mul]; exact IsInv.mul (IsInv.C c) hp }
  have hA : Rey A (avg (W := W)) := {
    one := by have := IsInv.C (W := W) (n := n) 1; rwa [C_1] at this
    mul := fun ha hb => IsInv.mul ha hb
    comp := fun hf d => IsInv.comp hf d
    rA := fun f => avg_isInv f
    rid := fun hf => avg_of hf
    rmul := fun ha b => avg_mul ha b }
  have hinv : ∀ g : MvPolynomial (Fin n) ℂ, aeval f g ∈ A := fun g w x => by
    rw [eval_aeval, eval_aeval]
    have h1 : (fun i => eval (mat w *ᵥ x) (f i)) = fun i => eval x (f i) := funext fun i => S.inv.inv i w x
    rw [h1]
  have hgen : ∀ a ∈ A, ∃ q, a = aeval f q := fun a ha => S.inv.gen a ha
  have hinj : ∀ p q : MvPolynomial (Fin n) ℂ, aeval f p = aeval f q → p = q := fun p q hpq => pext fun s => by
    obtain ⟨x, hx⟩ := (inv_facts S).2.1 s
    have h1 := congrArg (eval x) hpq
    rw [eval_aeval, eval_aeval] at h1
    have h2 : (fun i => eval x (f i)) = s := hx
    rwa [h2] at h1
  have hε : Hsop A f d := by
    have h1 := hsop S (F := fun i => X i) (D := d) (fun l m hm => by
      rw [support_X, Finset.mem_singleton] at hm; subst hm
      rw [← wt_eq, Finsupp.weight_single]; simp) (fun l => hdp l) (fun z hz => funext fun l => by have := hz l; rwa [eval_X] at this) hinv
    simpa only [aeval_X] using h1
  have hθ := hsop S hF hD h0 hinv
  set ϑ : Fin n → Bn n := fun i => aeval f (F i) with hϑ
  -- the ideal of the `F_i` goes to `J`
  have j1 : ∀ g ∈ Ideal.span (Set.range F), aeval f g ∈ J A ϑ n := fun g hg => by
    obtain ⟨a, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hg
    rw [map_sum]
    refine Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i, i.2, aeval f (a i), hinv _, ?_⟩
    rw [map_mul, mul_comm]
  have j2 : ∀ y ∈ J A ϑ n, ∃ g ∈ Ideal.span (Set.range F), y = aeval f g := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, -, a, ha, rfl⟩ := hy
      obtain ⟨q, rfl⟩ := hgen a ha
      exact ⟨F i * q, Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩), by rw [map_mul]⟩
    | zero => exact ⟨0, Ideal.zero_mem _, by rw [map_zero]⟩
    | add y z _ _ hy hz =>
      obtain ⟨g, hg, rfl⟩ := hy; obtain ⟨g', hg', rfl⟩ := hz
      exact ⟨g + g', Ideal.add_mem _ hg hg', by rw [map_add]⟩
    | smul c y _ hy =>
      obtain ⟨g, hg, rfl⟩ := hy
      exact ⟨c • g, by rw [smul_eq_C_mul]; exact Ideal.mul_mem_left _ _ hg, by rw [map_smul]⟩
  let y : Fin N → Bn n := fun x => aeval f (monomial (u x) (1 : ℂ))
  have hyH : ∀ x, y x ∈ H n (wt d (u x)) := fun x => aeval_hom S fun m hm => by
    rw [support_monomial] at hm
    split_ifs at hm with h1
    · simp at hm
    · rw [Finset.mem_singleton.mp hm]
  have hli : LinearIndependent ℂ (fun x => (J A ϑ n).mkQ (y x)) := by
    rw [Fintype.linearIndependent_iff] at hu ⊢
    intro c hc
    refine hu c ?_
    have e1 : ∑ x, c x • qm (Ideal.span (Set.range F)) (monomial (u x) (1 : ℂ)) = qm (Ideal.span (Set.range F)) (∑ x, c x • (monomial (u x) (1 : ℂ) : MvPolynomial (Fin n) ℂ)) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun x _ => (map_smul _ _ _).symm
    have e2 : (J A ϑ n).mkQ (∑ x, c x • y x) = ∑ x, c x • (J A ϑ n).mkQ (y x) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun x _ => map_smul _ _ _
    refine e1.trans ?_
    have h1 : ∑ x, c x • y x ∈ J A ϑ n := (Submodule.Quotient.mk_eq_zero _).mp (e2.trans hc)
    obtain ⟨g, hg, h2⟩ := j2 _ h1
    have h3 : ∑ x, c x • (monomial (u x) (1 : ℂ) : MvPolynomial (Fin n) ℂ) = g := hinj _ _ (by rw [← h2, map_sum]; simp only [map_smul]; rfl)
    rw [h3]; exact qm_zero.mpr hg
  -- the number of the monomials of the weight `e`
  have hcount : ∀ e : ℕ, Module.finrank ℂ ↥(A ⊓ H n e) = Module.finrank ℂ ↥(J A ϑ n ⊓ H n e) + Fintype.card {x : Fin N // wt d (u x) = e} := fun e => by
    let L : ↥(A ⊓ H n e) →ₗ[ℂ] (Bn n ⧸ J A ϑ n) := (J A ϑ n).mkQ.comp (A ⊓ H n e).subtype
    have r1 : LinearMap.range L = Submodule.span ℂ (Set.range fun x : {x : Fin N // wt d (u x) = e} => (J A ϑ n).mkQ (y x.1)) := by
      apply le_antisymm
      · rintro _ ⟨⟨a, ha, haH⟩, rfl⟩
        obtain ⟨p, hp⟩ := hgen a ha
        have h1 : qm (Ideal.span (Set.range F)) p ∈ Submodule.span ℂ (Set.range fun x => qm (Ideal.span (Set.range F)) (monomial (u x) (1 : ℂ))) := by rw [hs]; trivial
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h1
        have h2 : p - ∑ x, c x • (monomial (u x) (1 : ℂ) : MvPolynomial (Fin n) ℂ) ∈ Ideal.span (Set.range F) := by
          rw [← qm_zero, map_sub, ← hc, map_sum]; simp only [map_smul, sub_self]
        have h3 := HS.J_comp hA hθ n (j1 _ h2) e
        have h4 : homogeneousComponent e (aeval f (p - ∑ x, c x • (monomial (u x) (1 : ℂ) : MvPolynomial (Fin n) ℂ))) = a - ∑ x, c x • (if e = wt d (u x) then y x else 0) := by
          rw [map_sub, map_sum, ← hp, map_sub, map_sum, HS.comp_H haH, ite_eq_left rfl]
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [map_smul, map_smul]; congr 1; exact HS.comp_H (hyH x)
        rw [h4] at h3
        have h5 : L ⟨a, ha, haH⟩ = ∑ x, c x • (if e = wt d (u x) then (J A ϑ n).mkQ (y x) else 0) := by
          have h6 : (J A ϑ n).mkQ (a - ∑ x, c x • (if e = wt d (u x) then y x else 0)) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr h3
          rw [map_sub, sub_eq_zero, map_sum] at h6
          refine Eq.trans h6 (Finset.sum_congr rfl fun x _ => ?_)
          rw [map_smul]; congr 1; split_ifs <;> simp
        rw [h5]
        refine Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ ?_
        split_ifs with h6
        · exact Submodule.subset_span ⟨⟨x, h6.symm⟩, rfl⟩
        · exact Submodule.zero_mem _
      · rw [Submodule.span_le]
        rintro _ ⟨⟨x, hx⟩, rfl⟩
        exact ⟨⟨y x, hinv _, hx ▸ hyH x⟩, rfl⟩
    have r2 : Module.finrank ℂ (LinearMap.range L) = Fintype.card {x : Fin N // wt d (u x) = e} := by
      rw [r1]; exact finrank_span_eq_card (hli.comp _ Subtype.val_injective)
    have r3 : Module.finrank ℂ (LinearMap.ker L) = Module.finrank ℂ ↥(J A ϑ n ⊓ H n e) := by
      have h1 : LinearMap.ker L = (J A ϑ n ⊓ H n e).comap (A ⊓ H n e).subtype := by
        ext a
        rw [LinearMap.mem_ker, Submodule.mem_comap]
        change (J A ϑ n).mkQ a.1 = 0 ↔ _
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨fun h => ⟨h, a.2.2⟩, fun h => h.1⟩
      rw [h1]
      exact (Submodule.comapSubtypeEquivOfLe (inf_le_inf_right _ (HS.J_le_A hA hθ n))).finrank_eq
    have r4 := LinearMap.finrank_range_add_finrank_ker L
    omega
  have hgen0 : ∀ e, 0 < e → A ⊓ H n e ≤ J A f n := fun e he => by
    rintro p ⟨hp, hpd⟩
    obtain ⟨g, hg⟩ := hgen p hp
    refine HS.I_to_J hA hε n ?_ hp
    have h2 : constantCoeff g = 0 := by
      have h3 : eval 0 p = 0 := by
        have h4 := NCL.Dat.hom_eval hpd 0 (0 : Fin n → ℂ)
        rwa [zero_smul, zero_pow he.ne', zero_mul] at h4
      rw [hg, eval_aeval] at h3
      have h5 : (fun i => eval (0 : Fin n → ℂ) (f i)) = 0 := (inv_facts S).2.2.1
      rw [h5] at h3
      rw [← h3, constantCoeff_eq]; simp [constantCoeff_eq]
    rw [hg]
    have h6 : g ∈ HS.m0 n := HS.mem_m0.mpr h2
    have h7 : HS.m0 n ≤ (HS.I f n).comap (aeval f : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom := by
      have hprime : HS.m0 n ≤ Ideal.span (Set.range fun j : Fin n => (X j : Bn n)) := by
        intro f hf
        have h8 : f ∈ Ideal.span (X '' (Set.univ : Set (Fin n)) : Set (Bn n)) := by
          rw [mem_ideal_span_X_image]
          intro v hv
          by_contra h2
          push Not at h2
          have h3 : v = 0 := Finsupp.ext fun i => h2 i trivial
          rw [MvPolynomial.mem_support_iff, h3] at hv
          exact hv (by rw [← constantCoeff_eq]; exact HS.mem_m0.mp hf)
        rwa [Set.image_univ] at h8
      refine hprime.trans (Ideal.span_le.mpr ?_)
      rintro _ ⟨j, rfl⟩
      change aeval f (X j) ∈ HS.I f n
      rw [aeval_X]; exact Ideal.subset_span ⟨j, j.2, rfl⟩
    exact h7 h6
  -- the series of the quotient by all invariants of positive degree is `1`
  have k1 : HS.HH A f n = 1 := by
    ext e
    rw [HS.HH, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    split_ifs with he
    · subst he
      have h2 : J A f n ⊓ H n 0 = ⊥ := by
        rw [eq_bot_iff]
        rintro g ⟨hf1, hf2⟩
        have h3 := HS.cc0 hA hε n (HS.J_le_I hA hε n hf1)
        have h4 := HS.comp_H (d := 0) hf2
        rw [ite_eq_left rfl, homogeneousComponent_zero, ← constantCoeff_eq, h3, C_0] at h4
        rw [← h4]; exact Submodule.zero_mem _
      have h3 : A ⊓ H n 0 = Submodule.span ℂ {(1 : Bn n)} := by
        apply le_antisymm
        · rintro g ⟨_, hf2⟩
          have h4 := HS.comp_H (d := 0) hf2
          rw [ite_eq_left rfl, homogeneousComponent_zero] at h4
          rw [Submodule.mem_span_singleton]
          exact ⟨g.coeff 0, by rw [← C_mul', mul_one, h4]⟩
        · rw [Submodule.span_singleton_le_iff_mem]; exact ⟨hA.one, isHomogeneous_one _ _⟩
      rw [h2, h3, finrank_bot, finrank_span_singleton one_ne_zero]; simp
    · have h2 : J A f n ⊓ H n e = A ⊓ H n e := le_antisymm (inf_le_inf_right _ (HS.J_le_A hA hε n)) (le_inf (hgen0 e (Nat.pos_of_ne_zero he)) inf_le_right)
      rw [h2, sub_self]
  have k2 := HS.HH_all hA hε
  have k3 := HS.HH_all hA hθ
  rw [k1] at k2
  have k4 : HS.HH A ϑ n * ∏ i, (1 - PowerSeries.X ^ d i) = ∏ i, (1 - PowerSeries.X ^ D i) := by
    rw [k3, mul_assoc, mul_comm (PowerSeries.mk _), ← k2, mul_one]
  have hP : (((∑ x, Polynomial.X ^ wt d (u x) : Polynomial ℕ).map (Nat.castRingHom ℤ) : Polynomial ℤ) : PowerSeries ℤ) = HS.HH A ϑ n := by
    ext e
    rw [Polynomial.coeff_coe, HS.HH, PowerSeries.coeff_mk, hcount e, Polynomial.coeff_map, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_X_pow]
    rw [Finset.sum_boole, Fintype.card_subtype]
    have : (Finset.univ.filter fun x => e = wt d (u x)) = Finset.univ.filter fun x => wt d (u x) = e := Finset.filter_congr fun x _ => eq_comm
    rw [this]; push_cast; simp
  refine Polynomial.coe_injective ℤ ?_
  have hc : ∀ u : Fin n → ℕ, ((∏ i, (1 - Polynomial.X ^ u i) : Polynomial ℤ) : PowerSeries ℤ) = ∏ i, (1 - PowerSeries.X ^ u i) := fun u => by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_sub, map_one, map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  rw [Polynomial.coe_mul, hP, hc, hc, k4]

theorem root_card (m : ℕ) : (Polynomial.X ^ (m + 1) - 1 : Polynomial ℂ).natDegree = m + 1 ∧ (Polynomial.X ^ (m + 1) - 1 : Polynomial ℂ).roots.toFinset.card = m + 1 := by
  have hpr := Complex.isPrimitiveRoot_exp (m + 1) (Nat.succ_ne_zero m)
  have h1 : (Polynomial.X ^ (m + 1) - 1 : Polynomial ℂ) = Polynomial.X ^ (m + 1) - Polynomial.C 1 := by rw [Polynomial.C_1]
  have h2 : (Polynomial.X ^ (m + 1) - 1 : Polynomial ℂ).roots = Polynomial.nthRoots (m + 1) (1 : ℂ) := by rw [Polynomial.nthRoots, h1]
  exact ⟨by rw [h1, Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow], by rw [h2, Multiset.toFinset_card_of_nodup hpr.nthRoots_one_nodup, hpr.card_nthRoots_one]⟩

/-- a bijection that carries the scaling by `ω` to a permutation carries the zeros that the scaling by `ω ^ j` fixes to the elements that the `j`-th power fixes -/
theorem transfer {X : Type*} {Z : Set (Fin n → ℂ)} {V : Set X} {lab : (Fin n → ℂ) → X} (hl : Set.BijOn lab Z V) (g : Equiv.Perm X) (ω : ℂ)
    (hZ : ∀ s ∈ Z, wsc d ω s ∈ Z) (hg : ∀ s ∈ Z, lab (wsc d ω s) = g (lab s)) (j : ℕ) :
    {v | v ∈ V ∧ (g ^ j) v = v}.ncard = {s | s ∈ Z ∧ wsc d (ω ^ j) s = s}.ncard := by
  have h1 : ∀ s ∈ Z, wsc d (ω ^ j) s ∈ Z ∧ lab (wsc d (ω ^ j) s) = (g ^ j) (lab s) := by
    induction j with
    | zero => intro s hs; have : wsc d (ω ^ 0) s = s := funext fun i => by simp [wsc]
              rw [this]; exact ⟨hs, rfl⟩
    | succ j ih =>
      intro s hs
      obtain ⟨h2, h3⟩ := ih s hs
      have h4 : wsc d (ω ^ (j + 1)) s = wsc d ω (wsc d (ω ^ j) s) := funext fun i => by simp only [wsc]; ring
      rw [h4]
      exact ⟨hZ _ h2, by rw [hg _ h2, h3, pow_succ', Equiv.Perm.mul_apply]⟩
  have h2 : lab '' {s | s ∈ Z ∧ wsc d (ω ^ j) s = s} = {v | v ∈ V ∧ (g ^ j) v = v} := by
    ext v
    constructor
    · rintro ⟨s, ⟨hs, h3⟩, rfl⟩
      exact ⟨hl.1 hs, by rw [← (h1 s hs).2, h3]⟩
    · rintro ⟨hv, h3⟩
      obtain ⟨s, hs, rfl⟩ := hl.2.2 hv
      exact ⟨s, ⟨hs, hl.2.1 (h1 s hs).1 hs (by rw [(h1 s hs).2, h3])⟩, rfl⟩
  rw [← h2, Set.InjOn.ncard_image (hl.2.1.mono (fun s (hs : s ∈ {s | s ∈ Z ∧ wsc d (ω ^ j) s = s}) => hs.1))]

/-- **The sieving counts of Theorem 11.1 (3) and (4) from Proposition 11.7**, a step of the first printed proof. -/
theorem counts_again (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {c : W} {v : Fin n → ℂ}
    (hcv : mat c *ᵥ v = (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ • v) (hv : Pm f v = en last) (k : ℕ)
    {F : Fin n → MvPolynomial (Fin n) ℂ} (hF : IsPoly F (Am last M0 M1 (k + 1))) :
    ∃ (N : ℕ) (u : Fin N → Fin n →₀ ℕ),
      LinearIndependent ℂ (fun x => qm (Ideal.span (Set.range F)) (monomial (u x) (1 : ℂ))) ∧
      Submodule.span ℂ (Set.range fun x => qm (Ideal.span (Set.range F)) (monomial (u x) (1 : ℂ))) = ⊤ ∧
      IsCat d h k (∑ x, Polynomial.X ^ wt d (u x)) ∧
      (∀ j : ℕ, ({t | t ∈ NC c k ∧ (rotH c ^ j) t = t}.ncard : ℂ) = ∑ x, (Complex.exp (2 * Real.pi * Complex.I / ((k + 1 : ℕ) * h)) ^ j) ^ wt d (u x)) ∧
      ∀ m : ℕ, k = m + 1 → ∀ j : ℕ, ({t | t ∈ NC c (m + 1) ∧ (Sieve.rotG c ^ j) t = t}.ncard : ℂ) = ∑ x, (Complex.exp (2 * Real.pi * Complex.I / ((m + 1 : ℕ) * h)) ^ j) ^ wt d (u x) := by
  classical
  have hdp := (inv_facts S).2.2.2
  have hh := S.h_pos
  have hc : IsRegFor W c (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ := ⟨v, (free_iff S v).mpr (lemma_regular S v hv), hcv⟩
  -- the weights of the coordinates of `A_m`
  have hw : ∀ (m : ℕ) {P : Fin n → MvPolynomial (Fin n) ℂ}, IsPoly P (Am last M0 M1 (m + 1)) → ∀ i, ∀ b ∈ (P i).support, wt d b = m * h + d i := fun m P hP i b hb => by
    have h1 : (P i).IsWeightedHomogeneous d (m * h + d i) := by
      refine wh_of_scale fun l hl s => ?_
      have h2 : ∀ s, eval s (P i) = Am last M0 M1 (m + 1) s i := fun s => congrFun (hP s) i
      rw [h2, h2]
      refine mul_left_cancel₀ (pow_ne_zero h hl) ?_
      rw [Am_scale S hM (m + 1) hl]; ring
    rw [← wt_eq]; exact h1 (MvPolynomial.mem_support_iff.mp hb)
  have h0 : ∀ z : Fin n → ℂ, (∀ l, eval z (F l) = 0) → z = 0 := fun z hz =>
    ((proposition_zeros_one S hM).2 (k + 1) (by omega) z).mp (by rw [← hF z]; exact funext hz)
  have hD1 : ∀ l, 1 ≤ k * h + d l := fun l => by have := hdp l; omega
  obtain ⟨N, u, hN, hu, hs, hQ⟩ := GapFiltered.deformations_all (fun i => hdp i) hD1 F (hw k hF) h0
  -- the number of the zeros
  have hnum : ∀ {ψ : Polynomial ℂ}, ψ.natDegree = k + 1 → ψ.roots.toFinset.card = k + 1 → ∀ {Q : Fin n → MvPolynomial (Fin n) ℂ}, IsPoly Q (Apsi last M0 M1 ψ) →
      {z | ∀ l, eval z (Q l) = 0}.ncard = N := fun {ψ} h1 h2 {Q} hQ' => by
    obtain ⟨-, h3, -⟩ := proposition_zeros_two S hM h1 h2 hQ'
    have h4 : {z | ∀ l, eval z (Q l) = 0} = {s | Apsi last M0 M1 ψ s = 0} := Set.ext fun z => by
      change (∀ l, eval z (Q l) = 0) ↔ _ = 0
      rw [← hQ' z]; exact ⟨fun h => funext h, fun h l => congrFun h l⟩
    rw [h4]
    have h5 : (∏ i, (d i : ℚ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by have := hdp i; positivity
    have h6 : ((N : ℚ)) * ∏ i, (d i : ℚ) = ∏ i, ((k : ℚ) * h + d i) := by exact_mod_cast hN
    rw [Finset.prod_div_distrib, ← h6, mul_div_cancel_right₀ _ h5] at h3
    exact_mod_cast h3
  -- the count for one deformation
  have hdef : ∀ {ψ : Polynomial ℂ}, ψ.natDegree = k + 1 → ψ.roots.toFinset.card = k + 1 → ∀ {Q : Fin n → MvPolynomial (Fin n) ℂ}, IsPoly Q (Apsi last M0 M1 ψ) →
      (∀ l, ∀ b ∈ (F l - Q l).support, wt d b < k * h + d l) → ∀ ω : ℂ, (∀ l, ∀ b ∈ (F l - Q l).support, ω ^ wt d b = ω ^ (k * h + d l)) →
      (∀ s ∈ {s | Apsi last M0 M1 ψ s = 0}, wsc d ω s ∈ {s | Apsi last M0 M1 ψ s = 0}) ∧
      ({s | s ∈ {s | Apsi last M0 M1 ψ s = 0} ∧ wsc d ω s = s}.ncard : ℂ) = ∑ x, ω ^ wt d (u x) := fun {ψ} h1 h2 {Q} hQ' hlow ω hω => by
    have h4 : ∀ z, (∀ l, eval z (Q l) = 0) ↔ Apsi last M0 M1 ψ z = 0 := fun z => by
      rw [← hQ' z]; exact ⟨fun h => funext h, fun h l => congrFun h l⟩
    have h5 : ∀ l, ∀ b ∈ (Q l).support, ω ^ wt d b = ω ^ (k * h + d l) := fun l b hb => by
      have h6 : Q l = F l - (F l - Q l) := by ring
      rw [h6] at hb
      rcases Finset.mem_union.mp (support_sub _ _ _ hb) with h7 | h7
      · rw [hw k hF l b h7]
      · exact hω l b h7
    obtain ⟨h6, h7⟩ := hQ Q hlow (hnum h1 h2 hQ') ω h5
    refine ⟨fun s hs => (h4 _).mp (h6 s ((h4 s).mpr hs)), ?_⟩
    rw [← h7]
    congr 2; ext z
    exact and_congr (h4 z).symm (by rw [_root_.funext_iff]; rfl)
  have hpolyA : ∀ (m : ℕ) (P : Fin n → MvPolynomial (Fin n) ℂ), IsPoly P (Apsi last M0 M1 (Polynomial.X ^ m)) → IsPoly P (Am last M0 M1 m) := fun m P hP s => by rw [hP s, Apsi_X]
  refine ⟨N, u, hu, hs, ?_, ?_, ?_⟩
  · exact hilbert S (hw k hF) hD1 h0 u hu hs
  · -- `t^(k+1) - 1`
    intro j
    obtain ⟨lab, l1, l2⟩ := proposition_tuples_two S hM k hc
    obtain ⟨q1, q2⟩ := root_card k
    obtain ⟨Q, hQ', -⟩ := apsi_ex S hM (Polynomial.X ^ (k + 1) - 1)
    have q3 : ∀ l, F l - Q l = C (-(en last l)) := fun l => pext fun s => by
      rw [map_sub, eval_C]
      have e1 : eval s (F l) = Am last M0 M1 (k + 1) s l := congrFun (hF s) l
      have e2 : eval s (Q l) = Apsi last M0 M1 (Polynomial.X ^ (k + 1) - 1) s l := congrFun (hQ' s) l
      rw [e1, e2, ← Apsi_X, Apsi, Apsi, map_sub, sub_mulVec, map_one, one_mulVec]
      simp; ring
    have q4 : ∀ l, ∀ b ∈ (F l - Q l).support, wt d b = 0 ∧ l = last := fun l b hb => by
      rw [q3, MvPolynomial.mem_support_iff, coeff_C] at hb
      split_ifs at hb with h1
      · refine ⟨by rw [← h1, wt_zero], ?_⟩
        by_contra h2
        exact hb (by simp [en, h2])
      · exact absurd rfl hb
    have hω : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / ((k + 1 : ℕ) * h))) ((k + 1) * h) := by
      have := Complex.isPrimitiveRoot_exp ((k + 1) * h) (by positivity)
      rwa [Nat.cast_mul] at this
    have key : ∀ i : ℕ, ∀ l, ∀ b ∈ (F l - Q l).support, (Complex.exp (2 * Real.pi * Complex.I / ((k + 1 : ℕ) * h)) ^ i) ^ wt d b =
        (Complex.exp (2 * Real.pi * Complex.I / ((k + 1 : ℕ) * h)) ^ i) ^ (k * h + d l) := fun i l b hb => by
      obtain ⟨h1, rfl⟩ := q4 l b hb
      rw [h1, pow_zero, ← S.top, ← pow_mul, show i * (k * h + h) = ((k + 1) * h) * i by ring, pow_mul, hω.pow_eq_one, one_pow]
    have low : ∀ l, ∀ b ∈ (F l - Q l).support, wt d b < k * h + d l := fun l b hb => by rw [(q4 l b hb).1]; exact hD1 l
    have h1 := hdef q1 q2 hQ' low _ (key 1)
    rw [transfer l1 (rotH c) _ (by simpa using h1.1) (fun s hs => l2 s hs) j]
    exact (hdef q1 q2 hQ' low _ (key j)).2
  · -- `t^(k+1) - t`
    rintro m rfl j
    obtain ⟨lab, -, l1, l2⟩ := proposition_tuples_label S hM hcv hv m
    have hX : (Polynomial.X ^ (m + 2) - Polynomial.X : Polynomial ℂ) = Polynomial.X * (Polynomial.X ^ (m + 1) - 1) := by ring
    have hne : (Polynomial.X ^ (m + 1) - 1 : Polynomial ℂ) ≠ 0 := by rw [← Polynomial.C_1]; exact Polynomial.X_pow_sub_C_ne_zero (Nat.succ_pos m) _
    obtain ⟨q0, e1⟩ := root_card m
    have q1 : (Polynomial.X ^ (m + 2) - Polynomial.X : Polynomial ℂ).natDegree = m + 1 + 1 := by
      rw [hX, Polynomial.natDegree_mul Polynomial.X_ne_zero hne, Polynomial.natDegree_X, q0]; ring
    have q2 : (Polynomial.X ^ (m + 2) - Polynomial.X : Polynomial ℂ).roots.toFinset.card = m + 1 + 1 := by
      rw [hX, Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero hne), Polynomial.roots_X, Multiset.toFinset_add, Multiset.toFinset_singleton, ← Finset.insert_eq,
        Finset.card_insert_of_notMem, e1]
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      simp
    obtain ⟨Q, hQ', -⟩ := apsi_ex S hM (Polynomial.X ^ (m + 2) - Polynomial.X)
    obtain ⟨R, hR, -⟩ := apsi_ex S hM (Polynomial.X ^ 1)
    have q3 : ∀ l, F l - Q l = R l := fun l => pext fun s => by
      rw [map_sub]
      have e1 : eval s (F l) = Am last M0 M1 (m + 1 + 1) s l := congrFun (hF s) l
      have e2 : eval s (Q l) = Apsi last M0 M1 (Polynomial.X ^ (m + 2) - Polynomial.X) s l := congrFun (hQ' s) l
      have e3 : eval s (R l) = Apsi last M0 M1 (Polynomial.X ^ 1) s l := congrFun (hR s) l
      rw [e1, e2, e3, ← Apsi_X, Apsi, Apsi, Apsi, map_sub, sub_mulVec, pow_one]
      simp; ring
    have q4 : ∀ l, ∀ b ∈ (F l - Q l).support, wt d b = d l := fun l b hb => by
      rw [q3] at hb
      have := hw 0 (hpolyA 1 R hR) l b hb
      simpa using this
    have hω : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / ((m + 1 : ℕ) * h))) ((m + 1) * h) := by
      have := Complex.isPrimitiveRoot_exp ((m + 1) * h) (by positivity)
      rwa [Nat.cast_mul] at this
    have key : ∀ i : ℕ, ∀ l, ∀ b ∈ (F l - Q l).support, (Complex.exp (2 * Real.pi * Complex.I / ((m + 1 : ℕ) * h)) ^ i) ^ wt d b =
        (Complex.exp (2 * Real.pi * Complex.I / ((m + 1 : ℕ) * h)) ^ i) ^ ((m + 1) * h + d l) := fun i l b hb => by
      rw [q4 l b hb, pow_add, ← pow_mul _ i ((m + 1) * h), mul_comm i, pow_mul _ _ i, hω.pow_eq_one, one_pow, one_mul]
    have low : ∀ l, ∀ b ∈ (F l - Q l).support, wt d b < (m + 1) * h + d l := fun l b hb => by
      rw [q4 l b hb]; have : 0 < (m + 1) * h := by positivity
      omega
    have h1 := hdef q1 q2 hQ' low _ (key 1)
    rw [transfer l1 (Sieve.rotG c) _ (by simpa using h1.1) (fun s hs => l2 s hs) j]
    exact (hdef q1 q2 hQ' low _ (key j)).2

end StrongParking.GapHilbert
