/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.RankThree.Poly

/-! # Pointwise facts on the matrix `U` of a datum of rank three -/

@[expose] public section

namespace StrongParking.RankThree

open MvPolynomial Matrix Module NCL NCL.CRG

variable {W : Type} [Group W] [Fintype W] (D : CDat (Fin 3) W)

/-- if `e` is in the image of `U z - s`, then `s` is not an eigenvalue -/
theorem K_bot {z b : V3} {s : ℂ} (h : D.U z *ᵥ b - s • b = D.e) : D.K z s = ⊥ := by
  obtain ⟨y, hy⟩ := D.P_surj (z - s • D.e)
  rw [← D.mem_Q_iff_K, ← hy]
  have h5 : D.J y *ᵥ (D.Tm y *ᵥ b) = (D.h : ℂ) • D.e := by
    rw [mulVec_mulVec, ← D.B_P, hy, ← D.eta_U_sub, ← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec, h, D.eta_e]
  have hh : (D.h : ℂ) ≠ 0 := by exact_mod_cast D.h_pos.ne'
  exact D.e_im (y := y) (u := (D.h : ℂ)⁻¹ • (D.Tm y *ᵥ b)) (by rw [mulVec_smul, h5, smul_smul, inv_mul_cancel₀ hh, one_smul])

/-- a basis of eigenvectors -/
theorem eigenbasis (z : V3) : ∃ (b : Basis (Fin 3) ℂ V3) (s : Fin 3 → ℂ), ∀ i, D.U z *ᵥ b i = s i • b i := by
  classical
  let E : Set V3 := {v | ∃ s, v ∈ D.K z s}
  have hE : ⊤ ≤ Submodule.span ℂ E := by
    rw [← D.diagonalizable z]
    exact iSup_le fun s v hv => Submodule.subset_span ⟨s, hv⟩
  obtain ⟨ι, b0, hb0⟩ : ∃ (ι : Type) (b0 : Basis ι ℂ V3), ∀ i, b0 i ∈ E :=
    ⟨_, Basis.ofSpan hE, fun i => Basis.ofSpan_subset hE ⟨i, rfl⟩⟩
  have hfin : Finite ι := Module.Finite.finite_basis b0
  have := Fintype.ofFinite ι
  have hc : Fintype.card ι = Fintype.card (Fin 3) := by rw [← Module.finrank_eq_card_basis b0]; simp
  let eq := Fintype.equivOfCardEq hc
  choose s hs using hb0
  exact ⟨b0.reindex eq, fun i => s (eq.symm i), fun i => by rw [Basis.reindex_apply]; exact (D.mem_K).mp (hs (eq.symm i))⟩

theorem trace_eig {A M : Matrix (Fin 3) (Fin 3) ℂ} (b : Basis (Fin 3) ℂ V3) (s c : Fin 3 → ℂ) (hA : ∀ i, A *ᵥ b i = s i • b i)
    (hM : ∀ i, ∃ a, M *ᵥ b i = c i • b i + (A *ᵥ a - s i • a)) : M.trace = ∑ i, c i := by
  have h1 : M.trace = LinearMap.trace ℂ V3 (Matrix.toLin' M) := by rw [Matrix.trace_toLin'_eq]
  rw [h1, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Matrix.toLin'_apply]
  obtain ⟨a, ha⟩ := hM i
  have h2 : b.repr (A *ᵥ a) i = s i * b.repr a i := by
    conv_lhs => rw [← b.sum_repr a]
    rw [mulVec_sum, map_sum, Finset.sum_apply']
    rw [Finset.sum_eq_single i]
    · rw [mulVec_smul, hA, smul_smul]; simp; ring
    · intro j _ hj; rw [mulVec_smul, hA, smul_smul]; simp [hj]
    · simp
  rw [ha, map_add, map_sub, map_smul, map_smul]
  simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one, h2]
  ring

/-- **The system criterion at trace zero**: a kernel vector `w` of `U z` along which the trace is stationary is `0`. -/
theorem trace_kill {z w : V3} (hz : z ≠ 0) (ht : (D.U z).trace = 0) (hw : D.U z *ᵥ w = 0) (hd : (D.Ud z (D.eta z *ᵥ w)).trace = 0) : w = 0 := by
  obtain ⟨b, s, hb⟩ := eigenbasis D z
  have hh : (D.h : ℂ) ≠ 0 := by exact_mod_cast D.h_pos.ne'
  by_contra hw0
  have h1 : (D.U z).trace = ∑ i, s i := trace_eig b s s hb fun i => ⟨0, by rw [hb]; simp⟩
  -- coordinates of `w`
  have hco : ∀ i, s i * b.repr w i = 0 := by
    intro i
    have h2 : D.U z *ᵥ w = ∑ j, (s j * b.repr w j) • b j := by
      conv_lhs => rw [← b.sum_repr w]
      rw [mulVec_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [mulVec_smul, hb, smul_smul, mul_comm]
    rw [hw] at h2
    exact Fintype.linearIndependent_iff.mp b.linearIndependent (fun j => s j * b.repr w j) h2.symm i
  obtain ⟨i, hi⟩ : ∃ i, b.repr w i ≠ 0 := by
    by_contra h; push Not at h
    exact hw0 (b.repr.map_eq_zero_iff.mp (Finsupp.ext h))
  have hsi : s i = 0 := (mul_eq_zero.mp (hco i)).resolve_right hi
  -- not all eigenvalues are zero
  have hne : ∃ j, s j ≠ 0 := by
    by_contra h; push Not at h
    have h3 : D.U z *ᵥ D.e = 0 := by
      conv_lhs => rw [← b.sum_repr D.e]
      rw [mulVec_sum]
      exact Finset.sum_eq_zero fun j _ => by rw [mulVec_smul, hb, h, zero_smul, smul_zero]
    have h4 : D.B z *ᵥ D.e = 0 := by rw [← D.eta_U, ← mulVec_mulVec, h3, mulVec_zero]
    rw [D.B_e] at h4
    refine hz (funext fun k => ?_)
    have h5 := congrFun h4 k
    have h6 : (D.d k : ℂ) ≠ 0 := by have := D.d_ge k; exact_mod_cast (by omega : D.d k ≠ 0)
    exact (mul_eq_zero.mp h5).resolve_left h6
  have hothers : ∀ k, k ≠ i → s k ≠ 0 := by
    intro k hk hsk
    obtain ⟨j, hj⟩ := hne
    rw [ht] at h1
    have h2 : ∑ i, s i = s j := Finset.sum_eq_single j (fun l _ hl => by
      have hji : j ≠ i := fun h => hj (h ▸ hsi)
      have hjk : j ≠ k := fun h => hj (h ▸ hsk)
      have : l = i ∨ l = k := by omega
      rcases this with rfl | rfl <;> assumption) (by simp)
    exact hj (h2 ▸ h1.symm)
  -- `w = (U - s k) a` for the other eigenvalues
  have hBe : ∀ (t : ℂ) (a : V3), D.B (z - t • D.e) *ᵥ a = D.eta z *ᵥ (D.U z *ᵥ a - t • a) := fun t a => by
    rw [← D.eta_U_sub, ← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec]
  -- the vector `w` and `e`
  have hei : b.repr D.e i ≠ 0 := by
    intro h0
    have h2 : D.K z 0 = ⊥ := by
      refine K_bot D (b := ∑ j, ((s j)⁻¹ * b.repr D.e j) • b j) ?_
      rw [zero_smul, sub_zero, mulVec_sum]
      conv_rhs => rw [← b.sum_repr D.e]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mulVec_smul, hb, smul_smul]
      by_cases hj : j = i
      · subst hj; rw [h0]; simp
      · congr 1; have := hothers j hj; field_simp
    have h3 : w ∈ D.K z 0 := by rw [D.mem_K, zero_smul, hw]
    rw [h2, Submodule.mem_bot] at h3; exact hw0 h3
  set c := b.repr w i / b.repr D.e i
  have hc : c ≠ 0 := div_ne_zero hi hei
  obtain ⟨a, ha⟩ : ∃ a, w = c • D.e + D.U z *ᵥ a := by
    refine ⟨∑ j, ((s j)⁻¹ * (b.repr w j - c * b.repr D.e j)) • b j, ?_⟩
    have hce : c • D.e = ∑ j, (c * b.repr D.e j) • b j := by
      have h9 := congrArg (c • ·) (b.sum_repr D.e)
      simp only [Finset.smul_sum, smul_smul] at h9
      exact h9.symm
    have hwe := b.sum_repr w
    rw [mulVec_sum, hce, ← Finset.sum_add_distrib]
    refine hwe.symm.trans ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mulVec_smul, hb, smul_smul, ← add_smul]
    congr 1
    by_cases hj : j = i
    · subst hj; rw [hsi]; simp only [c]; field_simp; ring
    · have := hothers j hj; field_simp; ring
  have h7 := trace_eig (A := D.U z) (M := D.Ud z (D.eta z *ᵥ w)) b s (fun k => if k = i then c * D.h else 0) hb fun k => by
    by_cases hk : k = i
    · subst hk
      obtain ⟨a', ha'⟩ := D.Ud_tangent z a (b k) (s k) ((D.mem_K).mpr (hb k))
      refine ⟨a', ?_⟩
      have h8 : D.eta z *ᵥ w = (c * D.h) • D.e + D.B (z - s k • D.e) *ᵥ a := by
        rw [hBe, hsi, zero_smul, sub_zero]
        conv_lhs => rw [ha]
        rw [mulVec_add, mulVec_smul, D.eta_e, smul_smul]
      rw [h8, D.Ud_add, D.Ud_smul, D.Ud_e, add_mulVec, ha', smul_mulVec, one_mulVec, ite_eq_left rfl]
    · obtain ⟨a', ha'⟩ := D.Ud_tangent z (-(s k)⁻¹ • w) (b k) (s k) ((D.mem_K).mpr (hb k))
      refine ⟨a', ?_⟩
      have h8 : D.eta z *ᵥ w = D.B (z - s k • D.e) *ᵥ (-(s k)⁻¹ • w) := by
        rw [hBe, mulVec_smul, hw, smul_zero, zero_sub, smul_smul]
        have := hothers k hk
        congr 1; rw [mul_neg, mul_inv_cancel₀ this, neg_smul, one_smul, neg_neg]
      rw [h8, ha', ite_eq_right hk, zero_smul, zero_add]
  rw [hd] at h7
  simp at h7
  exact h7.elim hc D.h_pos.ne'

/-- at a point with three different eigenvalues only one of them has an eigenvector in `a + ℂ e` -/
theorem one_type {z a : V3} {s1 s2 s3 c1 c2 : ℂ} (h12 : s1 ≠ s2) (h13 : s1 ≠ s3) (h23 : s2 ≠ s3) (h3 : D.K z s3 ≠ ⊥)
    (h1 : a - c1 • D.e ∈ D.K z s1) (h2 : a - c2 • D.e ∈ D.K z s2) (h1' : a - c1 • D.e ≠ 0) : False := by
  have hc : c2 - c1 ≠ 0 := by
    intro h
    obtain rfl : c2 = c1 := sub_eq_zero.mp h
    have h4 := (D.mem_K).mp h1
    rw [(D.mem_K).mp h2] at h4
    have h5 : (s2 - s1) • (a - c2 • D.e) = 0 := by rw [sub_smul, h4, sub_self]
    exact (smul_eq_zero.mp h5).elim (sub_ne_zero.mpr h12.symm) h1'
  apply h3
  rw [D.mem_K] at h1 h2
  refine K_bot D (b := ((c2 - c1)⁻¹ * (s1 - s3)⁻¹) • (a - c1 • D.e) - ((c2 - c1)⁻¹ * (s2 - s3)⁻¹) • (a - c2 • D.e)) ?_
  have e1 := sub_ne_zero.mpr h13
  have e2 := sub_ne_zero.mpr h23
  rw [mulVec_sub, mulVec_smul, mulVec_smul, h1, h2]
  funext k
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

end StrongParking.RankThree
