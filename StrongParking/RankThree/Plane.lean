/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.RankThree.Mirror
public import Library.ParkingSpace.WeightedBezout

/-! # Planes, generic points, weights, the regular sequence of the invariants -/

@[expose] public section

namespace StrongParking.RankThree

open MvPolynomial Matrix Module NCL NCL.CRG

theorem sum3 {M : Type} [AddCommMonoid M] {i j l : Fin 3} (hij : i ≠ j) (hi : i ≠ l) (hj : j ≠ l) (F : Fin 3 → M) : ∑ k, F k = F i + F j + F l := by
  have : (Finset.univ : Finset (Fin 3)) = {i, j, l} := by
    refine (Finset.eq_univ_of_card _ ?_).symm
    rw [Finset.card_insert_of_notMem (by simp [hij, hi]), Finset.card_insert_of_notMem (by simp [hj]), Finset.card_singleton]; rfl
  rw [this, Finset.sum_insert (by simp [hij, hi]), Finset.sum_insert (by simp [hj]), Finset.sum_singleton, add_assoc]

theorem dual2 {p u : V3} (h : LinearIndependent ℂ ![p, u]) : ∃ l1 l2 : V3, l1 ⬝ᵥ p = 1 ∧ l1 ⬝ᵥ u = 0 ∧ l2 ⬝ᵥ p = 0 ∧ l2 ⬝ᵥ u = 1 := by
  let f : (Fin 2 → ℂ) →ₗ[ℂ] V3 := Fintype.linearCombination ℂ ![p, u]
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc; funext k
    exact Fintype.linearIndependent_iff.mp h c (by simpa [f, Fintype.linearCombination_apply] using hc) k
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective hf
  have hgx : ∀ (k : Fin 2) (x : V3), (fun m => g (Pi.single m 1) k) ⬝ᵥ x = g x k := fun k x => by
    conv_rhs => rw [← Finset.univ_sum_single x]
    rw [map_sum, Finset.sum_apply, dotProduct]
    refine Finset.sum_congr rfl fun m _ => ?_
    have : (Pi.single m (x m) : V3) = x m • Pi.single m 1 := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hp : g p = Pi.single 0 1 := by
    have := LinearMap.congr_fun hg (Pi.single 0 1)
    simpa [f, Fintype.linearCombination_apply] using this
  have hu : g u = Pi.single 1 1 := by
    have := LinearMap.congr_fun hg (Pi.single 1 1)
    simpa [f, Fintype.linearCombination_apply] using this
  exact ⟨_, _, (hgx 0 p).trans (by rw [hp]; simp), (hgx 0 u).trans (by rw [hu]; simp), (hgx 1 p).trans (by rw [hp]; simp), (hgx 1 u).trans (by rw [hu]; simp)⟩

theorem plane_basis {H : Submodule ℂ V3} (hH : finrank ℂ H = 2) : ∃ p ∈ H, ∃ u ∈ H, LinearIndependent ℂ ![p, u] := by
  let b := finBasisOfFinrankEq ℂ H hH
  refine ⟨b 0, (b 0).2, b 1, (b 1).2, ?_⟩
  have h := b.linearIndependent.map' H.subtype (Submodule.ker_subtype H)
  convert h using 1
  funext i; fin_cases i <;> rfl

theorem mem_plane {H : Submodule ℂ V3} (hH : finrank ℂ H = 2) {p u : V3} (hp : p ∈ H) (hu : u ∈ H) (h : LinearIndependent ℂ ![p, u]) {x : V3} (hx : x ∈ H) :
    ∃ α β : ℂ, x = α • p + β • u := by
  have h1 : finrank ℂ (Submodule.span ℂ (Set.range ![p, u])) = 2 := by rw [finrank_span_eq_card h]; simp
  have h2 : Submodule.span ℂ (Set.range ![p, u]) ≤ H := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption)
  rw [← Submodule.eq_of_le_of_finrank_eq h2 (by omega)] at hx
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
  exact ⟨c 0, c 1, by rw [← hc]; simp⟩

theorem li_ne {p u : V3} (h : LinearIndependent ℂ ![p, u]) : p ≠ 0 ∧ u ≠ 0 ∧ ∀ t : ℂ, p + t • u ≠ 0 := by
  refine ⟨h.ne_zero 0, h.ne_zero 1, fun t ht => ?_⟩
  have := (LinearIndependent.pair_iff.mp h 1 t (by rw [one_smul]; exact ht)).1
  exact one_ne_zero this

/-- a form of positive degree has a nonzero zero on each plane -/
theorem plane_zero' {H : Submodule ℂ V3} (hH : finrank ℂ H = 2) {Q : S3} {N : ℕ} (hN : 0 < N) (hQ : Q.IsHomogeneous N) : ∃ x ∈ H, x ≠ 0 ∧ eval x Q = 0 := by
  obtain ⟨p, hp, u, hu, h⟩ := plane_basis hH
  rcases plane_zero hN hQ p u with h1 | ⟨t, ht⟩
  · exact ⟨u, hu, (li_ne h).2.1, h1⟩
  · exact ⟨_, H.add_mem hp (H.smul_mem t hu), (li_ne h).2.2 t, ht⟩

/-- a plane is the zero set of a linear form -/
theorem plane_form {H : Submodule ℂ V3} (hH : finrank ℂ H = 2) : ∃ ν : V3, ν ≠ 0 ∧ ∀ x, x ∈ H ↔ ν ⬝ᵥ x = 0 := by
  obtain ⟨f, hf0, hf⟩ : ∃ f : V3 →ₗ[ℂ] ℂ, f ≠ 0 ∧ H ≤ LinearMap.ker f := by
    have : H ≠ ⊤ := fun h => by rw [h, finrank_top, fin3] at hH; omega
    exact Submodule.exists_le_ker_of_lt_top H (lt_top_iff_ne_top.mpr this)
  have hx : ∀ x, f x = (fun m => f (Pi.single m 1)) ⬝ᵥ x := fun x => by
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum, dotProduct]
    refine Finset.sum_congr rfl fun m _ => ?_
    have : (Pi.single m (x m) : V3) = x m • Pi.single m 1 := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  have hk : H = LinearMap.ker f := by
    refine Submodule.eq_of_le_of_finrank_le hf ?_
    have h1 : LinearMap.ker f < ⊤ := lt_top_iff_ne_top.mpr fun h => hf0 (LinearMap.ker_eq_top.mp h)
    have := Submodule.finrank_lt h1.ne; rw [fin3] at this; omega
  refine ⟨fun m => f (Pi.single m 1), fun h => hf0 (LinearMap.ext fun x => by rw [hx, h, zero_dotProduct]; rfl), fun x => ?_⟩
  rw [← hx]; conv_lhs => rw [hk]
  exact LinearMap.mem_ker

/-- a map that is radial on a plane has a nonzero zero there -/
theorem zero_rad {T : Fin 3 → S3} {N : ℕ} (hN : 2 ≤ N) (hT : ∀ k, (T k).IsHomogeneous N) {H : Submodule ℂ V3} (hH : finrank ℂ H = 2)
    (hr : ∀ x ∈ H, ∃ s : ℂ, (fun k => eval x (T k)) = s • x) : ∃ x ∈ H, x ≠ 0 ∧ (fun k => eval x (T k)) = 0 := by
  obtain ⟨p, hp, u, hu, h⟩ := plane_basis hH
  obtain ⟨l1, l2, h1p, h1u, h2p, h2u⟩ := dual2 h
  let Q : V3 → S3 := fun l => ∑ k, C (l k) * T k
  have hQ : ∀ l x, eval x (Q l) = l ⬝ᵥ fun k => eval x (T k) := fun l x => by simp [Q, dotProduct]
  have hQh : ∀ l, (Q l).IsHomogeneous N := fun l => IsHomogeneous.sum _ _ _ fun k _ => by
    rw [← zero_add N]; exact (isHomogeneous_C _ _).mul (hT k)
  have hm : ∀ t : ℂ, p + t • u ∈ H := fun t => H.add_mem hp (H.smul_mem t hu)
  by_cases hd : (line p u (Q l1)).degree = 0
  · have h3 := Polynomial.eq_C_of_degree_le_zero hd.le
    set c := (line p u (Q l1)).coeff 0
    have h4 : line p u (Q l2) = Polynomial.C c * Polynomial.X := Polynomial.funext fun t => by
      obtain ⟨s, hs⟩ := hr _ (hm t)
      have e1 : (line p u (Q l1)).eval t = s := by
        rw [eval_line, hQ, hs, dotProduct_smul, dotProduct_add, dotProduct_smul, h1p, h1u]; simp
      rw [h3, Polynomial.eval_C] at e1
      rw [eval_line, hQ, hs, dotProduct_smul, dotProduct_add, dotProduct_smul, h2p, h2u, ← e1]; simp
    have h5 := (line_coeff (hQh l2) p u).2
    rw [h4, Polynomial.coeff_C_mul, Polynomial.coeff_X, ite_eq_right (by omega), mul_zero, hQ] at h5
    obtain ⟨s, hs⟩ := hr u hu
    rw [hs, dotProduct_smul, h2u, smul_eq_mul, mul_one] at h5
    exact ⟨u, hu, (li_ne h).2.1, by rw [hs, ← h5, zero_smul]⟩
  · obtain ⟨t, ht⟩ := IsAlgClosed.exists_root _ hd
    obtain ⟨s, hs⟩ := hr _ (hm t)
    rw [Polynomial.IsRoot, eval_line, hQ, hs, dotProduct_smul, dotProduct_add, dotProduct_smul, h1p, h1u] at ht
    have hs0 : s = 0 := by simpa using ht
    exact ⟨_, hm t, (li_ne h).2.2 t, by rw [hs, hs0, zero_smul]⟩

theorem lim0 {f : ℂ → ℂ} (hf : Continuous f) {c : ℂ} (h : ∀ t, t ≠ 0 → f t = c) : f 0 = c :=
  congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℂ)) hf continuous_const fun t ht => h t ht) 0

variable {W : Type} [Group W] [Fintype W] (D : CDat (Fin 3) W)

/-- generic points of a mirror -/
theorem generic {y0 : V3} {Q : S3} {x0 : V3} (hx0 : x0 ∈ D.Fx y0) (hQ : eval x0 Q ≠ 0) : ∃ y, D.Fx y = D.Fx y0 ∧ eval y Q ≠ 0 := by
  classical
  have h1 : ∀ w : W, D.act w y0 ≠ y0 → ({t : ℂ | D.act w (x0 + t • y0) = x0 + t • y0}).Finite := by
    intro w hw
    refine Set.Subsingleton.finite fun t ht t' ht' => ?_
    have e1 : D.act w (x0 + t • y0) = x0 + t • y0 := ht
    have e2 : D.act w (x0 + t' • y0) = x0 + t' • y0 := ht'
    rw [map_add, map_smul] at e1 e2
    by_contra hne
    apply hw
    have e3 : (t - t') • D.act w y0 = (t - t') • y0 := by
      rw [sub_smul, sub_smul]; rw [← sub_eq_zero] at e1 e2 ⊢; rw [← e1]
      have := e2; calc _ = (D.act w x0 + t • (D.act w) y0 - (x0 + t • y0)) - (D.act w x0 + t' • (D.act w) y0 - (x0 + t' • y0)) := by abel
        _ = _ := by rw [e2, sub_zero]
    exact smul_right_injective _ (sub_ne_zero.mpr hne) e3
  have h2 : ({t : ℂ | (line x0 y0 Q).IsRoot t}).Finite := Polynomial.finite_setOfPred_isRoot fun h => hQ (by
    have := eval_line x0 y0 Q 0; rw [h, Polynomial.eval_zero, zero_smul, add_zero] at this; exact this.symm)
  have h3 : (⋃ w ∈ {w : W | D.act w y0 ≠ y0}, {t : ℂ | D.act w (x0 + t • y0) = x0 + t • y0}).Finite := Set.Finite.biUnion (Set.toFinite _) fun w hw => h1 w hw
  obtain ⟨t, ht⟩ := (h2.union h3).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, not_or, Set.mem_iUnion, not_exists] at ht
  refine ⟨x0 + t • y0, ?_, fun h => ht.1 (by change Polynomial.eval t _ = 0; rw [eval_line]; exact h)⟩
  have hm : x0 + t • y0 ∈ D.Fx y0 := (D.Fx y0).add_mem hx0 ((D.Fx y0).smul_mem t (self_Fx D y0))
  refine le_antisymm (Fx_le D hm) fun u hu w hw => hu w ?_
  by_contra h; exact ht.2 w h hw

/-- on the axis of the last invariant the matrix `U` is scalar -/
theorem U_axis {i j : Fin 3} (hij : i ≠ j) (hi : i ≠ D.last) (hj : j ≠ D.last) {x : V3} (h1 : eval x (D.p i) = 0) (h2 : eval x (D.p j) = 0) :
    D.U (D.P x) = D.P x D.last • 1 ∧ D.P x = D.P x D.last • D.e := by
  have hU0 : D.U 0 = 0 := by
    have h3 := D.U_sc 0 (two_ne_zero (α := ℂ))
    have h4 : D.sc 2 0 = 0 := by funext k; simp [CDat.sc]
    rw [h4] at h3
    ext k l
    have h5 := congrFun (congrFun h3 k) l
    rw [diagonal_mul, Matrix.smul_apply, mul_diagonal, smul_eq_mul] at h5
    have h6 : (2 : ℂ) ^ (D.h - D.d k) * D.U 0 k l = 2 ^ (D.h + (D.h - D.d l)) * D.U 0 k l := by rw [h5, pow_add]; ring
    by_contra h7
    have h8 := mul_right_cancel₀ h7 h6
    have h9 : D.h - D.d k = D.h + (D.h - D.d l) := Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h8)
    have := D.d_ge k; have := D.h_pos; omega
  have hP : D.P x = D.P x D.last • D.e := by
    funext k
    rcases (by omega : k = i ∨ k = j ∨ k = D.last) with rfl | rfl | rfl
    · simp [CDat.e, hi]; exact h1
    · simp [CDat.e, hj]; exact h2
    · simp [CDat.e]
  refine ⟨?_, hP⟩
  have := D.U_line 0 (D.P x D.last)
  rwa [zero_add, hU0, zero_add, ← hP] at this

/-- a point `≠ 0` at which the two lower invariants vanish lies on no mirror -/
theorem cz {i j : Fin 3} (hij : i ≠ j) (hi : i ≠ D.last) (hj : j ≠ D.last) {x : V3} (hx : x ≠ 0) (h1 : eval x (D.p i) = 0) (h2 : eval x (D.p j) = 0) : D.Fx x = ⊤ := by
  obtain ⟨hU, hP⟩ := U_axis D hij hi hj h1 h2
  have hz : D.P x D.last ≠ 0 := fun h => hx (D.P_eq_zero (by rw [hP, h]; simp))
  have hK : D.K (D.P x) 0 = ⊥ := by
    rw [eq_bot_iff]; intro a ha
    rw [D.mem_K, hU, zero_smul, smul_mulVec, one_mulVec] at ha
    exact (smul_eq_zero.mp ha).resolve_left hz
  have h3 := D.K_finrank (z := D.P x) (y := x) (s := 0) (by simp)
  rw [hK, finrank_bot] at h3
  refine Submodule.eq_top_of_finrank_eq ?_
  have := Submodule.finrank_le (D.Fx x); rw [fin3] at this ⊢; simp at h3; omega

theorem wt_supp {Q : S3} {w : ℕ} (h : ∀ z, eval (D.sc 2 z) Q = 2 ^ w * eval z Q) : ∀ m ∈ Q.support, ∑ k, D.d k * m k = w := by
  classical
  intro m hm
  let wt : (Fin 3 →₀ ℕ) → ℕ := fun m => ∑ k, D.d k * m k
  let g : S3 := ∑ m ∈ Q.support, monomial m (Q.coeff m * ((2 : ℂ) ^ wt m - 2 ^ w))
  have hg : g = 0 := by
    refine MvPolynomial.funext fun z => ?_
    have h1 := h z
    rw [eval_eq', eval_eq', Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
    rw [map_zero, ← h1]
    simp only [g, map_sum, eval_monomial]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have : ∏ k, D.sc 2 z k ^ m k = 2 ^ wt m * ∏ k, z k ^ m k := by
      simp only [CDat.sc, mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum, wt]
    rw [this]; ring
  have h2 := congrArg (fun q : S3 => q.coeff m) hg
  simp [g, AddMonoidAlgebra.coeff_sum, coeff_monomial] at h2
  have h3 : (2 : ℂ) ^ wt m = 2 ^ w := by
    have h0 := mem_support_iff.mp hm
    exact sub_eq_zero.mp ((h2 h0).resolve_left h0)
  exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h3)

/-- the invariants are a regular sequence in each order -/
theorem reg : ComplexParking.Printed.PRd D.p := by
  let P0 := ∏ k, D.d k
  have hd : ∀ k, 0 < D.d k := fun k => by have := D.d_ge k; omega
  have hP : 0 < P0 := Finset.prod_pos fun k _ => hd k
  let a : Fin 3 → ℕ := fun k => P0 / D.d k
  have hda : ∀ k, D.d k * a k = P0 := fun k => Nat.mul_div_cancel' (Finset.dvd_prod_of_mem D.d (Finset.mem_univ k))
  have ha : ∀ k, 1 ≤ a k := fun k => Nat.pos_of_ne_zero fun h => by have := hda k; rw [h] at this; omega
  have h0 : ComplexParking.Printed.PRd (fun k => D.p k ^ a k) := by
    refine ComplexParking.Printed.prd_of_reg fun σ => N3LAST.hsop_reg (D := P0) hP _ (fun k => ?_) fun x hx => ?_
    · have := (D.hom (σ k)).pow (a (σ k)); rwa [hda] at this
    · refine D.P_eq_zero (funext fun k => ?_)
      have := hx (σ.symm k)
      simp only [Function.comp_apply, Equiv.apply_symm_apply, map_pow] at this
      exact eq_zero_of_pow_eq_zero this
  have h1 := ComplexParking.Printed.prd_root (p := 0) (x := D.p 0) (ha 0) rfl h0
  have h2 := ComplexParking.Printed.prd_root (p := 1) (x := D.p 1) (ha 1) (by simp) h1
  have h3 := ComplexParking.Printed.prd_root (p := 2) (x := D.p 2) (ha 2) (by simp) h2
  convert h3 using 1
  funext k; fin_cases k <;> simp [Function.update]

end StrongParking.RankThree
