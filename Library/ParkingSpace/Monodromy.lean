/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.ParkingSpace.ZerosOfSystem

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Lemma 4.8, parts (3) and (4), of "The Strong Parking Conjecture for reflection groups".

Objects. The setting is that of the paper: W, f, d, h, and the matrix U(s) of polynomials in s with U(s + a e_n) = U(s) + a (lemma_linear). The roots of s with multiplicity are the zeros of the polynomial det(U(s) + X), that is, the eigenvalues of -U(s). U_reg is the set of the points s with n different roots.

line_poly. For a polynomial g and vectors x, v, the function l -> g(x + l v) is a polynomial in l: substitute the linear polynomials x_i + l v_i for the variables.

lemma_monodromy_three. The elementary symmetric functions of the roots are polynomials Lambda_1(s), ..., Lambda_n(s) (ll_exists). The discriminant prod over i not j of (X_i - X_j) is a symmetric polynomial, so it is q(e_1, ..., e_n) for a polynomial q. Put g(s) = q(Lambda_1(s), ..., Lambda_n(s)). Then g(s) = prod over i not j of (t_i - t_j) for the roots t_i of s, and so g(s) is not 0 if and only if s is in U_reg. There is a point s with n different roots (this is the theorem CDat.good_ex, which uses the theorem of Birkhoff and Grothendieck on vector bundles on the projective line). So g is not the zero polynomial. The set where g is not 0 is open by continuity.
It is dense: let s be a point and z a point with g(z) not 0. By line_poly l -> g(s + l(z - s)) is a polynomial in l that is not 0 at l = 1, so it has finitely many zeros, and there are points with g not 0 arbitrarily near to s.
It is connected: for two points z, z' of U_reg the complex line through them meets U_reg in the complement of a finite set in C, which is connected. So any two points of U_reg are in a connected subset of U_reg.
The shift: the roots of s + a e_n are t_i - a, because U(s + a e_n) = U(s) + a. So they are different if the t_i are.

lemma_monodromy_four. By `lemma_springer`, 1 - c has the rank n for a regular element c with the eigenvalue exp(-2 pi i/h). The reflection length is at least the rank of 1 - c, since a product of l reflections fixes a space of codimension at most l. Conversely c is a product of n reflections: this is the theorem on the regular elements of order h under the duality of degrees and codegrees (coxC_of_duality). So the length is n.

=== STATEMENTS
* line_poly : Let g be a polynomial on C^n and x, v in C^n. Then there is a polynomial p in one variable with p(l) = g(x + l v) for all complex l.
  Reader verdict: FAITHFUL
* lemma_monodromy_three : Let (W, f, d, theta, ds, last, h) be the setting of the paper and M_0, M_1 the matrices of its pencil. Let U_reg be the set of the points s in C^n for which the polynomial det(U(s) + X) in X has no multiple root. Then there is a polynomial g, not 0, with U_reg = {s : g(s) not 0}; U_reg is open, dense and connected (in the usual topology, and not empty); and for all s in U_reg and all complex a the point s + a e_n is in U_reg.
  Reader verdict: FAITHFUL
* lemma_monodromy_four : Let (W, f, d, theta, ds, last, h) be the setting of the paper and c in W an element with an eigenvector for the eigenvalue exp(2 pi i/h)^-1 that no reflection of W fixes. Then the reflection length of c is n and the rank of 1 - c is n.
  Reader verdict: FAITHFUL
-/

/-! # Monodromy on a line in general position

-/

set_option linter.unusedSectionVars false

set_option linter.style.haveILetI false

set_option linter.deprecated false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder

namespace ComplexParking

namespace Printed

open NCL NCL.CRG NCL.CRG.Rp ComplexParking.WellGen

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}

variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}

/-! ## Lemma 4.8 (3) -/
/-- the set `𝒰` of the points with `n` different roots -/
def Ug (last : Fin n) (M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) := {s | (Rm last M0 M1 s).Nodup}

/-- the values of a polynomial on a line -/
theorem line_poly (g : MvPolynomial (Fin n) ℂ) (x v : Fin n → ℂ) : ∃ p : Polynomial ℂ, ∀ l, p.eval l = eval (x + l • v) g := by
  refine ⟨aeval (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (v i)) g, fun l => ?_⟩
  have h1 := MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom l) (algebraMap ℂ (Polynomial ℂ)) (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (v i)) g
  change Polynomial.evalRingHom l _ = _
  rw [aeval_def, h1, eval, coe_eval₂Hom]
  congr 1
  · ext c; simp
  · funext i; simp; ring

theorem line_finite {g : MvPolynomial (Fin n) ℂ} {x v : Fin n → ℂ} {a : ℂ} (h : eval (x + a • v) g ≠ 0) : {l : ℂ | eval (x + l • v) g = 0}.Finite := by
  obtain ⟨p, hp⟩ := line_poly g x v
  have hp0 : p ≠ 0 := by rintro rfl; rw [← hp] at h; simp at h
  refine (p.roots.toFinset.finite_toSet).subset fun l hl => ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp0]
  change p.eval l = 0
  rw [hp]; exact hl

/-- the complement of an algebraic hypersurface of `ℂ^n` is open, dense and connected -/
theorem compl_hyp {g : MvPolynomial (Fin n) ℂ} (hg : g ≠ 0) : IsOpen {s | eval s g ≠ 0} ∧ Dense {s | eval s g ≠ 0} ∧ IsConnected {s | eval s g ≠ 0} := by
  obtain ⟨y, hy⟩ : ∃ y, eval y g ≠ 0 := by
    by_contra hc; push Not at hc
    exact hg (pext fun s => by rw [hc s, map_zero])
  have e1 : ∀ x z : Fin n → ℂ, x + (1 : ℂ) • (z - x) = z := fun x z => by rw [one_smul]; abel
  refine ⟨isOpen_ne_fun (MvPolynomial.continuous_eval g) continuous_const, fun x => ?_, ⟨⟨y, hy⟩, ?_⟩⟩
  · have hfin := line_finite (g := g) (x := x) (v := y - x) (a := 1) (by rwa [e1])
    have hc : Continuous fun l : ℂ => x + l • (y - x) := by fun_prop
    have h1 : Tendsto (fun l : ℂ => x + l • (y - x)) (𝓝[≠] 0) (𝓝 x) := by
      have := hc.tendsto 0
      simp only [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h1 ?_
    have h2 : ∀ᶠ l in 𝓝[≠] (0 : ℂ), l ∉ {l : ℂ | eval (x + l • (y - x)) g = 0} := by
      have h3 := (hfin.sdiff (t := {0})).isClosed.isOpen_compl.mem_nhds (show (0 : ℂ) ∈ ({l : ℂ | eval (x + l • (y - x)) g = 0} \ {0})ᶜ by simp)
      filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with l hl hl0 hl1
      exact hl ⟨hl1, hl0⟩
    exact h2
  · refine isPreconnected_of_forall_pair fun a ha b hb => ?_
    have hfin := line_finite (g := g) (x := a) (v := b - a) (a := 1) (by rwa [e1])
    have hc : Continuous fun l : ℂ => a + l • (b - a) := by fun_prop
    refine ⟨(fun l : ℂ => a + l • (b - a)) '' {l : ℂ | eval (a + l • (b - a)) g = 0}ᶜ, ?_, ⟨0, ?_, by simp⟩, ⟨1, ?_, e1 a b⟩, ?_⟩
    · rintro _ ⟨l, hl, rfl⟩; exact hl
    · change ¬ eval _ g = 0; rw [zero_smul, add_zero]; exact ha
    · change ¬ eval _ g = 0; rw [e1]; exact hb
    · exact ((hfin.countable.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected).image _ hc.continuousOn

/-- **Lemma 4.8 (3).** The set `𝒰` of the points with `n` different roots is the complement of the zero set of a polynomial `g ≠ 0`. It is open, dense and connected, and `𝒰 + ℂ e_n = 𝒰`. -/
theorem lemma_monodromy_three (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) :
    (∃ g : MvPolynomial (Fin n) ℂ, g ≠ 0 ∧ Ug last M0 M1 = {s | eval s g ≠ 0}) ∧ IsOpen (Ug last M0 M1) ∧ Dense (Ug last M0 M1) ∧ IsConnected (Ug last M0 M1) ∧
    ∀ (s : Fin n → ℂ) (a : ℂ), s ∈ Ug last M0 M1 → s + a • en last ∈ Ug last M0 M1 := by
  classical
  obtain ⟨Λ, hΛ, -⟩ := ll_exists S hM
  have hU : ∀ {s t : Fin n → ℂ}, HasT last M0 M1 s t → (s ∈ Ug last M0 M1 ↔ Function.Injective t) := by
    intro s t H
    rw [Ug, Set.mem_setOf_eq, ← show (Finset.univ.val.map t : Multiset ℂ) = Rm last M0 M1 s from H.isRts]
    constructor
    · intro h1 i j hij; exact Multiset.inj_on_of_nodup_map h1 i (Finset.mem_univ_val i) j (Finset.mem_univ_val j) hij
    · intro h1; exact Finset.univ.nodup.map h1
  obtain ⟨q, hq⟩ := sym_ex (n := n) (p := ∏ i, ∏ j ∈ Finset.univ.erase i, (X i - X j)) (fun e => by
    rw [map_prod]
    refine Fintype.prod_equiv e _ _ fun i => ?_
    rw [map_prod]
    refine Finset.prod_bij (fun j _ => e j) (fun j hj => ?_) (fun a _ b _ hab => e.injective hab) (fun b hb => ⟨e.symm b, ?_, by simp⟩) fun j _ => by simp
    · rw [Finset.mem_erase] at hj ⊢; exact ⟨fun h => hj.1 (e.injective h), Finset.mem_univ _⟩
    · rw [Finset.mem_erase] at hb ⊢; exact ⟨fun h => hb.1 (by rw [← h]; simp), Finset.mem_univ _⟩)
  have hgU : Ug last M0 M1 = {s | eval s (aeval Λ q) ≠ 0} := by
    ext s
    obtain ⟨t, H⟩ := hasT_ex S hM s
    have h1 : eval s (aeval Λ q) = ∏ i, ∏ j ∈ Finset.univ.erase i, (t i - t j) := by
      rw [NCL.eval_aeval]; change eval (Pm Λ s) q = _
      rw [← HasT.esv_eq hΛ H.isRts, ← eval_sym, hq]; simp
    rw [hU H, Set.mem_setOf_eq, h1, Finset.prod_ne_zero_iff]
    constructor
    · intro h2 i _; rw [Finset.prod_ne_zero_iff]; intro j hj h3
      exact (Finset.mem_erase.mp hj).1 (h2 (sub_eq_zero.mp h3)).symm
    · intro h2 i j hij; by_contra h3
      exact Finset.prod_ne_zero_iff.mp (h2 i (Finset.mem_univ i)) j (Finset.mem_erase.mpr ⟨Ne.symm h3, Finset.mem_univ _⟩) (sub_eq_zero.mpr hij)
  have hne : ∃ s, s ∈ Ug last M0 M1 := by
    haveI := S.fin.finite
    haveI := Fintype.ofFinite W
    obtain ⟨D, μ, hμ, rfl, rfl, rfl, rfl, hR, h6, h7, h8⟩ := S.dat
    obtain ⟨z, T, hT, hz⟩ := CDat.good_ex (D := D) NCL.bgSplit
    refine ⟨z, ?_⟩
    obtain ⟨t, H⟩ := hasT_ex S hM z
    rw [hU H]
    have h1 : ∀ s ∈ T, ∃ i, t i = -s := by
      intro s hs
      have h2 : IsRt W D.p D.last z (-s) := by
        rw [isRt_iff hR, neg_neg, ne_eq, ← D.mem_Q_iff_K]; exact hz s hs
      rw [isRt_iff_mem S hM, ← show (Finset.univ.val.map t : Multiset ℂ) = Rm D.last M0 M1 z from H.isRts] at h2
      simpa using h2
    have h3 : T.image (fun s => -s) ⊆ Finset.univ.image t := by
      intro a ha
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨i, hi⟩ := h1 s hs
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
    have h4 := Finset.card_le_card h3
    rw [Finset.card_image_of_injective _ neg_injective, hT] at h4
    have h5 : (Finset.univ.image t).card = (Finset.univ : Finset (Fin n)).card := le_antisymm Finset.card_image_le (by rw [Finset.card_univ]; exact h4)
    exact fun i j hij => Finset.card_image_iff.mp h5 (Finset.mem_coe.mpr (Finset.mem_univ i)) (Finset.mem_coe.mpr (Finset.mem_univ j)) hij
  have hg0 : aeval Λ q ≠ 0 := by
    intro h0
    obtain ⟨s, hs⟩ := hne
    rw [hgU, Set.mem_setOf_eq, h0, map_zero] at hs; exact hs rfl
  obtain ⟨h1, h2, h3⟩ := compl_hyp hg0
  refine ⟨⟨_, hg0, hgU⟩, by rw [hgU]; exact h1, by rw [hgU]; exact h2, by rw [hgU]; exact h3, fun s a hs => ?_⟩
  obtain ⟨t, H⟩ := hasT_ex S hM s
  rw [hU (H.shift S hM a)]
  intro i j hij
  exact (hU H).mp hs (by simpa using hij)

/-! ## Lemma 4.8 (4) -/
/-- **Lemma 4.8 (4).** If `c` has a regular eigenvector for the eigenvalue `ζ⁻¹`, `ζ = e^(2πi/h)`, then the reflection length of `c` and the rank of `1 - c` are `n`. -/
theorem lemma_monodromy_four (S : Setting W f d θ ds last h) {c : W} (hc : HasReg W (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ c) : rlen c = n ∧ (1 - mat c).rank = n := by
  have hz := (Complex.isPrimitiveRoot_exp h S.h_pos.ne').inv
  obtain ⟨v, hv, hcv⟩ := hc
  refine ⟨?_, ((lemma_springer S hz).2 c v hv hcv).2.2.2⟩
  exact (coxC_of_duality S.fin S.isDual hz ((hasReg_iff S _ c).mp ⟨v, hv, hcv⟩)).rlen_c S.fin S.h_pos

end Printed

end ComplexParking
