/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Third-party parts of this file (Section 4 (b) of the licence: they are changed copies, and only the declarations that are used are kept).

1. The declarations in the namespaces `ContinuousLinearMap`, `TauCeti` and the other parts from the Tau Ceti project (Cauchy kernel, integrals of powers of the norm, matrix
exponential, smooth transition, and others):
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE. Authors: The Tau Ceti contributors.
Source: github.com/TauCetiProject/TauCeti, commit cebc9b6046b14d2bd8d1c1088707109cdbac3a77.

2. The declarations on the Cartan splitting, the approximation on discs and the Birkhoff factorization:
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE. Authors: The PaperLib contributors.
Source: github.com/google-deepmind/formal-papers, folder PaperLib/Analysis/MeromorphicDifference, commit 91adefe6461210c45db016e24d90cbff62062886.
Changed: import lines, private lemmas made public, heartbeat limits, some calls and lemma names, and the call of the theorem of Runge.
-/
module

public import Library.Noncrossing.InvariantTheory.Part1
public import Mathlib
public import Library.RootSystem.Fixer
public import Library.RootSystem.Main
public import Library.Noncrossing.ReflectionLength

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

open scoped ComplexOrder

namespace NCL

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace Dat

variable {W : Type} [Group W] [Fintype W] (D : Dat σ W)

/-- decomposition of `dp_1` along the eigenspaces -/
theorem exists_kap (z : σ → ℂ) : ∃ (T : Finset ℂ) (κ : ℂ → σ → ℂ), (∀ s ∈ T, κ s ∈ D.K z s) ∧ (∀ s, D.K z s ≠ ⊥ → s ∈ T) ∧ ∑ s ∈ T, κ s = D.e1 := by
  classical
  have h1 : D.e1 ∈ ⨆ s, D.K z s := by rw [D.diagonalizable z]; trivial
  obtain ⟨f, hf, hs⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp h1
  have hfin : {s | D.K z s ≠ ⊥}.Finite := End.finite_hasEigenvalue ((D.U z).mulVecLin : End ℂ (σ → ℂ))
  refine ⟨hfin.toFinset ∪ f.support, f, fun s _ => hf s, fun s hs => Finset.mem_union_left _ (hfin.mem_toFinset.mpr hs), ?_⟩
  rw [← hs, Finsupp.sum]
  exact (Finset.sum_subset Finset.subset_union_right fun s _ h => by simpa using h).symm

theorem eta_sym (z a b : σ → ℂ) : a ⬝ᵥ (D.eta z *ᵥ b) = b ⬝ᵥ (D.eta z *ᵥ a) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, D.eta_symm, dotProduct_comm]

/-- `U` is self-adjoint for `eta` -/
theorem U_self (z a : σ → ℂ) : (D.eta z *ᵥ a) ᵥ* D.U z = D.eta z *ᵥ (D.U z *ᵥ a) := by
  have h1 : (D.U z)ᵀ * D.eta z = D.eta z * D.U z := by
    have := congrArg transpose (D.eta_U z)
    rwa [transpose_mul, D.eta_symm, D.B_symm, ← D.eta_U z] at this
  rw [← mulVec_transpose, mulVec_mulVec, h1, mulVec_mulVec]

theorem K_orth {z : σ → ℂ} {s t : ℂ} (h : s ≠ t) {a b : σ → ℂ} (ha : a ∈ D.K z s) (hb : b ∈ D.K z t) : a ⬝ᵥ (D.eta z *ᵥ b) = 0 := by
  rw [mem_K] at ha hb
  have h1 : (D.eta z *ᵥ a) ⬝ᵥ (D.U z *ᵥ b) = s * (a ⬝ᵥ (D.eta z *ᵥ b)) := by
    rw [dotProduct_mulVec, U_self, ha, mulVec_smul, smul_dotProduct, dotProduct_comm, D.eta_sym z b a]; rfl
  rw [hb, dotProduct_smul, dotProduct_comm, D.eta_sym z b a, smul_eq_mul] at h1
  have h2 : (s - t) * (a ⬝ᵥ (D.eta z *ᵥ b)) = 0 := by linear_combination -h1
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr h)

theorem kap_pair {z : σ → ℂ} {T : Finset ℂ} {κ : ℂ → σ → ℂ} (h1 : ∀ s ∈ T, κ s ∈ D.K z s) (h3 : ∑ s ∈ T, κ s = D.e1)
    {s : ℂ} (hs : s ∈ T) {b : σ → ℂ} (hb : b ∈ D.K z s) : κ s ⬝ᵥ (D.eta z *ᵥ b) = D.h * b D.last := by
  rw [← D.eta_one z b, ← h3, sum_dotProduct, Finset.sum_eq_single s]
  · intro t ht hts; exact D.K_orth hts (h1 t ht) hb
  · exact fun h => absurd hs h

theorem K_nondeg {z : σ → ℂ} {s : ℂ} {a : σ → ℂ} (ha : a ∈ D.K z s) (h : ∀ b ∈ D.K z s, b ⬝ᵥ (D.eta z *ᵥ a) = 0) : a = 0 := by
  have h1 : ∀ b : σ → ℂ, b ⬝ᵥ (D.eta z *ᵥ a) = 0 := by
    intro b
    have hb : b ∈ ⨆ s, D.K z s := by rw [D.diagonalizable z]; trivial
    refine Submodule.iSup_induction _ (motive := fun b => b ⬝ᵥ (D.eta z *ᵥ a) = 0) hb (fun t x hx => ?_) (zero_dotProduct _) fun x y hx hy => by rw [add_dotProduct, hx, hy, add_zero]
    by_cases hts : t = s
    · subst hts; exact h x hx
    · exact D.K_orth hts hx ha
  refine D.eta_inj z (funext fun i => ?_)
  have := h1 (Pi.single i 1)
  simpa using this

theorem eta_line' (z : σ → ℂ) (s : ℂ) : D.eta (z - s • D.e) = D.eta z := by
  rw [sub_eq_add_neg, ← neg_smul, eta_line]

/-- the derivative of `B` in the last direction -/
theorem grad_last (z : σ → ℂ) (i j : σ) : Dat.grad (D.Bp i j) z D.last = D.eta z i j := by
  have h1 : HasDerivAt (fun s : ℂ => eval (z + s • D.e) (D.Bp i j)) (D.eta z i j) 0 := by
    have : (fun s : ℂ => eval (z + s • D.e) (D.Bp i j)) = fun s => D.B z i j + s * D.eta z i j := by
      funext s; exact congrFun (congrFun (D.B_line z s) i) j
    rw [this]
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (D.eta z i j)).const_add (D.B z i j)
  have h2 : HasDerivAt (fun s : ℂ => eval (z + s • D.e) (D.Bp i j)) (Dat.grad (D.Bp i j) z D.last) 0 := by
    have hf := (hasStrictFDerivAt_eval (D.Bp i j) (z + (0 : ℂ) • D.e)).hasFDerivAt
    have hg : HasDerivAt (fun s : ℂ => z + s • D.e) D.e 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const D.e).const_add z
    have := hf.comp_hasDerivAt (0 : ℂ) hg
    refine this.congr_deriv ?_
    rw [zero_smul, add_zero]
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [Finset.sum_eq_single D.last]
    · simp [e]
    · intro k _ hk; simp [e, Pi.single_eq_of_ne hk]
    · simp
  exact h2.unique h1

theorem BB_last (y a b : σ → ℂ) : D.BB y a b D.last = a ⬝ᵥ (D.eta (D.P y) *ᵥ b) := by
  simp only [BB, grad_last, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem K_ker {z y : σ → ℂ} {s : ℂ} (hy : D.P y = z - s • D.e) (a : σ → ℂ) : a ∈ D.K z s ↔ (D.J y)ᵀ *ᵥ a = 0 := by
  rw [K_eq, ← hy, LinearMap.mem_ker, mulVecLin_apply, ker_B]

/-- the package of Lemma 4 at one root -/
theorem root_pack {z y : σ → ℂ} {s : ℂ} (hy : D.P y = z - s • D.e) {T : Finset ℂ} {κ : ℂ → σ → ℂ} (h1 : ∀ s ∈ T, κ s ∈ D.K z s) (h3 : ∑ s ∈ T, κ s = D.e1)
    (hs : s ∈ T) : ∃ F, D.Inv y F ∧ F ∈ O σ 2 ∧ D.lin y F = κ s ∧
      NCL.hs F = Matrix.of (fun t t' => ∑ i, κ s i * eval y (pderiv t' (pderiv t (D.p i)))) ∧ ∀ g α, D.Rt y g α → NCL.hs F *ᵥ α ≠ 0 := by
  have hη : D.eta (D.P y) = D.eta z := by rw [hy, eta_line']
  obtain ⟨F, f1, f2, f3, f4⟩ := lin_of_ker (D := D) (κ s) ((D.K_ker hy _).mp (h1 s hs))
  refine ⟨F, f1, f2, f3, f4, fun g α hα => ?_⟩
  refine C1 f1 f2 D.h (by exact_mod_cast D.h_pos.ne') (fun b hb => ?_) (fun a ha h => ?_) hα
  · rw [BB_last, hη, f3]; exact D.kap_pair h1 h3 hs ((D.K_ker hy b).mpr hb)
  · refine D.K_nondeg ((D.K_ker hy a).mpr ha) fun b hb => ?_
    have := h b ((D.K_ker hy b).mp hb)
    rwa [BB_last, hη] at this

/-- Lemma 4: `kappa` is not zero at a root -/
theorem kap_ne {z : σ → ℂ} {s : ℂ} {T : Finset ℂ} {κ : ℂ → σ → ℂ} (h1 : ∀ s ∈ T, κ s ∈ D.K z s) (h3 : ∑ s ∈ T, κ s = D.e1)
    (hs : s ∈ T) (hK : D.K z s ≠ ⊥) : κ s ≠ 0 := by
  intro h0
  obtain ⟨y, hy⟩ := D.P_surj (z - s • D.e)
  obtain ⟨F, -, -, -, f4, f5⟩ := D.root_pack hy h1 h3 hs
  have hz : NCL.hs F = 0 := by rw [f4, h0]; ext; simp
  apply hK
  rw [eq_bot_iff]; intro a ha
  exact J_inj_of_no_root (D := D) (y := y) (fun g α hα => f5 g α hα (by rw [hz, zero_mulVec])) ((D.K_ker hy a).mp ha)

theorem K_pow {z : σ → ℂ} {s : ℂ} {a : σ → ℂ} (ha : a ∈ D.K z s) (k : ℕ) : D.U z ^ k *ᵥ a = s ^ k • a := by
  rw [mem_K] at ha
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, ha, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

theorem K_sum_zero {z : σ → ℂ} {T : Finset ℂ} {v : ℂ → σ → ℂ} (h1 : ∀ s ∈ T, v s ∈ D.K z s) (h : ∑ s ∈ T, v s = 0) : ∀ s ∈ T, v s = 0 := by
  have := (iSupIndep_iff_forall_dfinsupp _).mp (D.K_indep z)
  classical
  intro s hs
  have hd := (D.K_indep z) s
  rw [Submodule.disjoint_def] at hd
  refine hd _ (h1 s hs) ?_
  have h2 : v s = -∑ t ∈ T.erase s, v t := by rw [← Finset.add_sum_erase T v hs] at h; exact eq_neg_of_add_eq_zero_left h
  rw [h2]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun t ht => ?_)
  obtain ⟨hts, htT⟩ := Finset.mem_erase.mp ht
  exact Submodule.mem_iSup_of_mem t (Submodule.mem_iSup_of_mem hts (h1 t htT))

theorem Bx (x a : σ → ℂ) (h : (D.J x)ᵀ *ᵥ a = 0) : D.U (D.P x) *ᵥ a = 0 := by
  have h1 := (D.ker_B x a).mpr h
  rw [← eta_U, ← mulVec_mulVec] at h1
  exact D.eta_inj _ h1

/-- Lemma 6, fixed points: the eigenvalues are 0 or `M`-th roots of unity -/
theorem Th_fix (M : ℕ) (x : σ → ℂ) : D.Th M x = x ↔ ∀ s, D.K (D.P x) s ≠ ⊥ → s * (s ^ M - 1) = 0 := by
  obtain ⟨T, κ, h1, h2, h3⟩ := D.exists_kap (D.P x)
  have e0 : D.Th M x = x ↔ (D.J x)ᵀ *ᵥ (D.U (D.P x) ^ M *ᵥ D.e1 - D.e1) = 0 := by
    rw [Th_eq, mulVec_sub, Jt_e1, sub_eq_zero]
  have e2 : D.U (D.P x) ^ M *ᵥ D.e1 - D.e1 = ∑ s ∈ T, (s ^ M - 1) • κ s := by
    rw [← h3, mulVec_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s hs => by rw [D.K_pow (h1 s hs), sub_smul, one_smul]
  rw [e0, e2]
  constructor
  · intro h s hs
    have h4 := D.Bx x _ h
    rw [mulVec_sum] at h4
    have h5 := D.K_sum_zero (v := fun s => D.U (D.P x) *ᵥ ((s ^ M - 1) • κ s)) (fun s hs => by
      rw [mulVec_smul, (D.mem_K).mp (h1 s hs)]; exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (h1 s hs))) h4 s (h2 s hs)
    simp only [mulVec_smul, (D.mem_K).mp (h1 s (h2 s hs)), smul_smul] at h5
    rw [mul_comm]; exact (smul_eq_zero.mp h5).resolve_right (D.kap_ne h1 h3 (h2 s hs) hs)
  · intro h
    refine (D.ker_B x _).mp ?_
    rw [← eta_U, ← mulVec_mulVec, mulVec_sum]
    rw [Finset.sum_eq_zero, mulVec_zero]
    intro s hs
    by_cases hK : D.K (D.P x) s = ⊥
    · have := h1 s hs; rw [hK, Submodule.mem_bot] at this; rw [this, smul_zero, mulVec_zero]
    · rw [mulVec_smul, (D.mem_K).mp (h1 s hs), smul_smul, mul_comm, h s hK, zero_smul]

/-- Lemma 6, zeros -/
theorem Th_zero (M : ℕ) (x : σ → ℂ) (h : D.Th M x = 0) : x = 0 := by
  obtain ⟨T, κ, h1, h2, h3⟩ := D.exists_kap (D.P x)
  rw [Th_eq] at h
  have h4 := D.Bx x _ h
  rw [← h3, mulVec_sum, mulVec_sum] at h4
  have h5 := D.K_sum_zero (v := fun s => D.U (D.P x) *ᵥ (D.U (D.P x) ^ M *ᵥ κ s)) (fun s hs => by
      rw [D.K_pow (h1 s hs), mulVec_smul, (D.mem_K).mp (h1 s hs)]; exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (h1 s hs))) h4
  have h6 : ∀ s, D.K (D.P x) s ≠ ⊥ → s = 0 := by
    intro s hs
    have h7 := h5 s (h2 s hs)
    rw [D.K_pow (h1 s (h2 s hs)), mulVec_smul, (D.mem_K).mp (h1 s (h2 s hs)), smul_smul] at h7
    have h8 := (smul_eq_zero.mp h7).resolve_right (D.kap_ne h1 h3 (h2 s hs) hs)
    rw [← pow_succ] at h8; exact pow_eq_zero_iff (Nat.succ_ne_zero M) |>.mp h8
  have h7 : D.K (D.P x) 0 = ⊤ := by
    rw [eq_top_iff, ← D.diagonalizable (D.P x)]
    refine iSup_le fun s => ?_
    by_cases hs : D.K (D.P x) s = ⊥
    · rw [hs]; exact bot_le
    · rw [h6 s hs]
  have h8 : D.e1 ∈ D.K (D.P x) 0 := by rw [h7]; trivial
  rw [← D.Jt_e1 x]; exact (D.K_ker (by rw [zero_smul, sub_zero]) _).mp h8

theorem de_cp (x x' : σ → ℂ) (f : MvPolynomial σ ℂ) : de x x' (aeval D.p f) = Dat.grad f (D.P x) ⬝ᵥ (D.J x *ᵥ x') := by
  have h1 : de x x' (aeval D.p f) = Dat.grad (aeval D.p f) x ⬝ᵥ x' := rfl
  rw [h1, D.grad_comp, mulVec_transpose, ← dotProduct_mulVec]

theorem Bp_symm (i j : σ) : D.Bp i j = D.Bp j i := pext fun z => congrFun (congrFun (D.B_symm z) j) i

theorem swap3 (a b q : σ → ℂ) (g : σ → σ → σ → ℂ) (hg : ∀ i j, g i j = g j i) :
    ∑ k, (∑ i, ∑ j, a i * b j * g i j k) * q k = b ⬝ᵥ ((Matrix.of fun i j => ∑ k, g i j k * q k) *ᵥ a) := by
  simp only [dotProduct, mulVec, of_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun k _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hg i j]; ring

theorem dpow_zero (U : Matrix σ σ ℂ) (k : ℕ) : dpow U 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [dpow, ih, zero_mul, mul_zero, add_zero]

/-- Lemma 7: the fixed points of Theta are simple -/
theorem Th_simple (M : ℕ) (hM : 1 ≤ M) (x : σ → ℂ) (hx : D.Th M x = x) (x' : σ → ℂ)
    (hd : ∀ t, ∑ j, eval x (pderiv j (D.Tp M t)) * x' j = x' t) : x' = 0 := by
  obtain ⟨T, κ, h1, h2, h3⟩ := D.exists_kap (D.P x)
  have hroot := (D.Th_fix M x).mp hx
  set z := D.P x with hz
  set Ux := D.cp D.Up with hUx
  have evU : ev x Ux = D.U z := by rw [hUx, ev_cp, ev_Up]
  set A := dv x x' Ux with hA
  let η' := D.cp D.etap
  have evη : ev x η' = D.eta z := by rw [ev_cp, ev_etap]
  -- the polynomial matrix R = J^t (U^M - 1)
  let R : Matrix σ σ (MvPolynomial σ ℂ) := D.Jpᵀ * (Ux ^ M - 1)
  have hR0 : ev x R *ᵥ D.e1 = 0 := by
    have : ev x R = (D.J x)ᵀ * (D.U z ^ M - 1) := by
      rw [ev_mul, show ev x (Ux ^ M - 1) = ev x (Ux ^ M) - ev x 1 from map_sub _ _ _, ev_pow, evU, show ev x (1 : Matrix σ σ (MvPolynomial σ ℂ)) = 1 from map_one _]; rfl
    rw [this, ← mulVec_mulVec, sub_mulVec, one_mulVec, mulVec_sub, Jt_e1, ← Th_eq, hx, sub_self]
  have hRd : dv x x' R *ᵥ D.e1 = 0 := by
    funext t
    rw [e1, mulVec_single_one]
    have e2 : R t D.one = D.Tp M t - X t := by
      have h5 : (D.Jpᵀ) t D.one = X t := pext fun u => by
        rw [eval_X]; exact congrFun (D.grad_one u) t
      simp only [R]; rw [Matrix.mul_sub, mul_one, Matrix.sub_apply, h5]; rfl
    change de x x' (R t D.one) = 0
    rw [e2]
    have := de_add x x' (D.Tp M t - X t) (X t)
    rw [sub_add_cancel, de_X, show de x x' (D.Tp M t) = x' t from hd t] at this
    linear_combination -this
  -- multiply by J
  have hJR : D.Jp * R = η' * (Ux * (Ux ^ M - 1)) := by
    have h5 : D.Jp * D.Jpᵀ = η' * Ux := by
      refine Matrix.ext fun i j => ?_
      refine pext fun u => ?_
      have e3 : ev u (D.Jp * D.Jpᵀ) = ev u (η' * Ux) := by
        rw [ev_mul, ev_mul, ev_cp, ev_etap, hUx, ev_cp, ev_Up, eta_U, B_P]; rfl
      exact congrFun (congrFun e3 i) j
    simp only [R]; rw [← mul_assoc, h5, mul_assoc]
  have hG : dv x x' (Ux * (Ux ^ M - 1)) *ᵥ D.e1 = 0 := by
    have e3 : ev x (Ux * (Ux ^ M - 1)) *ᵥ D.e1 = 0 := by
      refine D.eta_inj z ?_
      rw [mulVec_mulVec, ← evη, ← ev_mul, ← hJR, ev_mul, ← mulVec_mulVec, hR0, mulVec_zero]
    have e4 := congrArg (fun A => dv x x' A *ᵥ D.e1) hJR
    simp only [dv_mul x x' D.Jp R, dv_mul x x' η' (Ux * (Ux ^ M - 1)), add_mulVec, ← mulVec_mulVec, hR0, hRd, e3, mulVec_zero, add_zero, zero_add] at e4
    rw [evη] at e4
    exact D.eta_inj z e4.symm
  have hG' : (dpow (D.U z) A (M + 1) - A) *ᵥ D.e1 = 0 := by
    have : Ux * (Ux ^ M - 1) = Ux ^ (M + 1) - Ux := by rw [mul_sub, mul_one, pow_succ']
    rw [this, dv_sub, dv_pow, evU] at hG; exact hG
  -- block equation
  have hblock : ∀ s ∈ T, D.K z s ≠ ⊥ → ∀ b ∈ D.K z s, b ⬝ᵥ (D.eta z *ᵥ (A *ᵥ κ s)) = 0 := by
    intro s hs hK b hb
    have hl : (D.eta z *ᵥ b) ᵥ* D.U z = s • (D.eta z *ᵥ b) := by rw [U_self, (D.mem_K).mp hb, mulVec_smul]
    have h5 : (D.eta z *ᵥ b) ⬝ᵥ ((dpow (D.U z) A (M + 1) - A) *ᵥ D.e1) = 0 := by rw [hG', dotProduct_zero]
    rw [← h3, mulVec_sum, dotProduct_sum] at h5
    have h6 : ∀ t ∈ T, (D.eta z *ᵥ b) ⬝ᵥ ((dpow (D.U z) A (M + 1) - A) *ᵥ κ t) = (geo s t (M + 1) - 1) * ((D.eta z *ᵥ b) ⬝ᵥ (A *ᵥ κ t)) := by
      intro t ht
      rw [sub_mulVec, dotProduct_sub, dpow_pair hl ((D.mem_K).mp (h1 t ht))]; ring
    have hs0 := hroot s hK
    rw [Finset.sum_eq_single s] at h5
    · rw [h6 s hs, geo_eq] at h5
      have h7 : ((M : ℂ) + 1) * s ^ M - 1 ≠ 0 := by
        have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
        rcases mul_eq_zero.mp hs0 with h | h
        · rw [h, zero_pow (by omega)]; simp
        · rw [sub_eq_zero.mp h]; simpa using hMc
      have h8 := (mul_eq_zero.mp h5).resolve_left h7
      rw [D.eta_sym z b, dotProduct_comm]; rw [dotProduct_comm] at h8; rwa [dotProduct_comm]
    · intro t ht hts
      rw [h6 t ht]
      by_cases hKt : D.K z t = ⊥
      · have := h1 t ht; rw [hKt, Submodule.mem_bot] at this; rw [this, mulVec_zero, dotProduct_zero, mul_zero]
      · have ht0 := hroot t hKt
        have h7 := geo_ne s t (M + 1)
        have h8 : (s - t) * (geo s t (M + 1) - 1) = 0 := by rw [mul_sub, h7]; rw [pow_succ, pow_succ]; linear_combination hs0 - ht0
        rw [(mul_eq_zero.mp h8).resolve_left (sub_ne_zero.mpr (Ne.symm hts)), zero_mul]
    · exact fun h => absurd hs h
  -- part (a)
  have hJx' : D.J x *ᵥ x' = 0 := by
    have hall : ∀ b : σ → ℂ, b ⬝ᵥ (D.J x *ᵥ x') = 0 := by
      intro b
      have hb : b ∈ ⨆ s, D.K z s := by rw [D.diagonalizable z]; trivial
      refine Submodule.iSup_induction _ (motive := fun b => b ⬝ᵥ (D.J x *ᵥ x') = 0) hb (fun s b hb => ?_) (zero_dotProduct _) fun x y hx hy => by rw [add_dotProduct, hx, hy, add_zero]
      by_cases hK : D.K z s = ⊥
      · rw [hK, Submodule.mem_bot] at hb; rw [hb, zero_dotProduct]
      have hs := h2 s hK
      obtain ⟨y, hy⟩ := D.P_surj (z - s • D.e)
      obtain ⟨F, f1, f2, f3, -, f5⟩ := D.root_pack hy h1 h3 hs
      refine C2 f1 f2 f5 _ (fun b' hb' => ?_) b ((D.K_ker hy b).mp hb)
      have hb'K := (D.K_ker hy b').mpr hb'
      rw [f3]
      -- B(z - s e) = eta (U - s)
      let Bs : Matrix σ σ (MvPolynomial σ ℂ) := Matrix.of fun i j => tr (-(s • D.e)) (D.Bp i j)
      have e5 : D.cp Bs = η' * (Ux - Matrix.diagonal fun _ => C s) := by
        refine Matrix.ext fun i j => ?_
        refine pext fun u => ?_
        have e3 : ev u (D.cp Bs) = ev u (η' * (Ux - Matrix.diagonal fun _ => C s)) := by
          rw [ev_mul, ev_cp, show ev u η' = D.eta (D.P u) from by rw [ev_cp, ev_etap], show ev u (Ux - Matrix.diagonal fun _ => C s) = ev u Ux - ev u (Matrix.diagonal fun _ => C s) from map_sub _ _ _, show ev u Ux = D.U (D.P u) from by rw [hUx, ev_cp, ev_Up]]
          have e6 : ev u (Matrix.diagonal fun _ : σ => (C s : MvPolynomial σ ℂ)) = s • (1 : Matrix σ σ ℂ) := by
            ext i j; change eval u (Matrix.diagonal (fun _ : σ => (C s : MvPolynomial σ ℂ)) i j) = _
            rw [Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply]; split_ifs <;> simp
          rw [e6, eta_U_sub]
          ext i j; change eval (D.P u) (tr (-(s • D.e)) (D.Bp i j)) = eval _ (D.Bp i j)
          rw [eval_tr, ← sub_eq_add_neg]
        exact congrFun (congrFun e3 i) j
      have e7 : dv x x' (Matrix.diagonal fun _ : σ => (C s : MvPolynomial σ ℂ)) = 0 := by
        ext i j; simp only [dv, map_apply, Matrix.diagonal_apply]; split_ifs
        · exact de_C _ _ _
        · simpa using de_C x x' 0
      have e8 : dv x x' (D.cp Bs) *ᵥ κ s = D.eta z *ᵥ (A *ᵥ κ s) := by
        rw [e5, dv_mul, dv_sub, e7, sub_zero, evη, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
        have : ev x (Ux - Matrix.diagonal fun _ => C s) *ᵥ κ s = 0 := by
          have e6 : ev x (Matrix.diagonal fun _ : σ => (C s : MvPolynomial σ ℂ)) = s • (1 : Matrix σ σ ℂ) := by
            ext i j; change eval x (Matrix.diagonal (fun _ : σ => (C s : MvPolynomial σ ℂ)) i j) = _
            rw [Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply]; split_ifs <;> simp
          rw [show ev x (Ux - Matrix.diagonal fun _ => C s) = ev x Ux - ev x (Matrix.diagonal fun _ => C s) from map_sub _ _ _, evU, e6, sub_mulVec, (D.mem_K).mp (h1 s hs), smul_mulVec, one_mulVec, sub_self]
        rw [this, mulVec_zero, zero_add]
      have e9 := hblock s hs hK b' hb'K
      rw [← e8] at e9
      rw [← e9]
      have e10 : ∀ i j, dv x x' (D.cp Bs) i j = ∑ k, Dat.grad (D.Bp i j) (D.P y) k * (D.J x *ᵥ x') k := by
        intro i j
        change de x x' (aeval D.p (tr (-(s • D.e)) (D.Bp i j))) = _
        rw [de_cp, Dat.grad_tr, ← sub_eq_add_neg, ← hz, hy]; rfl
      have e11 : dv x x' (D.cp Bs) = Matrix.of fun i j => ∑ k, Dat.grad (D.Bp i j) (D.P y) k * (D.J x *ᵥ x') k := by
        ext i j; exact e10 i j
      rw [e11]
      exact swap3 _ _ _ _ fun i j => by rw [D.Bp_symm i j]
    funext i
    simpa using hall (Pi.single i 1)
  -- part (b)
  have hA0 : A = 0 := by
    ext i j
    change de x x' (aeval D.p (D.Up i j)) = 0
    rw [de_cp, hJx', dotProduct_zero]
  have hb0 : dv x x' D.Jpᵀ *ᵥ (∑ s ∈ T, (s ^ M - 1) • κ s) = 0 := by
    have e2 : ∑ s ∈ T, (s ^ M - 1) • κ s = ev x (Ux ^ M - 1) *ᵥ D.e1 := by
      rw [show ev x (Ux ^ M - 1) = ev x (Ux ^ M) - ev x 1 from map_sub _ _ _, ev_pow, evU, show ev x (1 : Matrix σ σ (MvPolynomial σ ℂ)) = 1 from map_one _,
        sub_mulVec, one_mulVec, ← h3, mulVec_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s hs => by rw [D.K_pow (h1 s hs), sub_smul, one_smul]
    have e3 : dv x x' (Ux ^ M - 1) = 0 := by rw [dv_sub, dv_pow, dv_one, ← hA, hA0, dpow_zero, sub_zero]
    simp only [R] at hRd
    rw [dv_mul, e3, mul_zero, add_zero, ← mulVec_mulVec, ← e2] at hRd
    exact hRd
  by_cases hK : D.K z 0 = ⊥
  · have h5 : ∀ a, (D.J x)ᵀ *ᵥ a = 0 → a = 0 := fun a ha => by
      have := (D.K_ker (z := z) (y := x) (s := 0) (by rw [zero_smul, sub_zero]) a).mpr ha
      rwa [hK, Submodule.mem_bot] at this
    by_contra hne
    have h6 : (D.J x).det = 0 := exists_mulVec_eq_zero_iff.mp ⟨x', hne, hJx'⟩
    rw [← det_transpose] at h6
    obtain ⟨a, ha, ha'⟩ := exists_mulVec_eq_zero_iff.mpr h6
    exact ha (h5 a ha')
  · have h0T := h2 0 hK
    have e2 : ∑ s ∈ T, (s ^ M - 1) • κ s = -κ 0 := by
      rw [Finset.sum_eq_single 0]
      · rw [zero_pow (by omega)]; simp
      · intro s hs hs0
        by_cases hKs : D.K z s = ⊥
        · have := h1 s hs; rw [hKs, Submodule.mem_bot] at this; rw [this, smul_zero]
        · rw [(mul_eq_zero.mp (hroot s hKs)).resolve_left hs0, zero_smul]
      · exact fun h => absurd h0T h
    obtain ⟨F, f1, f2, f3, f4, f5⟩ := D.root_pack (z := z) (y := x) (s := 0) (by rw [zero_smul, sub_zero]) h1 h3 h0T
    refine C3 f1 f5 hJx' ?_
    rw [e2, mulVec_neg, neg_eq_zero] at hb0
    rw [← hb0, f4]
    funext t
    simp only [mulVec, dotProduct, of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = de x x' (pderiv t (D.p i)) * κ 0 i
    rw [de, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring

/-- Corollary 8: the number of fixed points of Theta in each stable subspace -/
theorem Th_count (M : ℕ) (hM : 1 ≤ M) (E : Submodule ℂ (σ → ℂ)) (hE : ∀ x ∈ E, D.Th M x ∈ E) :
    Set.ncard {x : σ → ℂ | x ∈ E ∧ D.Th M x = x} = (M * D.h + 1) ^ finrank ℂ E := by
  have h1 := NCBez.bez_sub (D.Tp M) (M * D.h + 1) (by have := Nat.mul_le_mul hM D.h_ge; omega) (D.Tp_hom M)
    (fun x hx => D.Th_zero M x (funext hx)) (fun x hx x' hx' => D.Th_simple M hM x (funext hx) x' hx') E hE
  rw [← h1]; congr 1; ext x
  exact and_congr_right fun _ => ⟨fun h t => congrFun h t, fun h => funext h⟩

end Dat

end NCL

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder

namespace NCL

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace Dat

variable {W : Type} [Group W] [Fintype W] (D : Dat σ W)

noncomputable def v1 : σ → ℂ := D.exists_v1.choose

theorem P_v1 : D.P D.v1 = -D.e := D.exists_v1.choose_spec.1

theorem c_v1 : D.act D.c D.v1 = D.ze • D.v1 := D.exists_v1.choose_spec.2.1

theorem v1_reg : ∀ w, D.act w D.v1 = D.v1 → w = 1 := D.exists_v1.choose_spec.2.2.1

theorem v1_ne : D.v1 ≠ 0 := D.exists_v1.choose_spec.2.2.2.1

theorem v1_mult : ∀ x, D.act D.c x = D.ze • x → ∃ a : ℂ, x = a • D.v1 := D.exists_v1.choose_spec.2.2.2.2

/-- the chart at infinity with the sharp asymptotic form -/
theorem infty' (z : σ → ℂ) : ∃ (R : ℝ) (F : ℂ → σ → ℂ), 0 < R ∧
    ContinuousOn F {t | R < ‖t‖} ∧
    (∀ t, R < ‖t‖ → D.P (F t) = z + (-t ^ D.h) • D.e ∧ F (D.ze * t) = D.act D.c (F t)) ∧
    Tendsto (fun t => F t - t • D.v1) (Bornology.cobounded ℂ) (𝓝 0) := by
  have hP := D.P_v1
  have hc := D.c_v1
  have hreg := D.v1_reg
  set v1 := D.v1
  have hQ : D.P v1 ∈ D.Q := (D.mem_Q v1).mpr hreg
  have hs := D.hasStrict' v1 hQ
  let ψ := hs.toOpenPartialHomeomorph D.P
  have hψs : v1 ∈ ψ.source := hs.mem_toOpenPartialHomeomorph_source
  have hψ : ∀ x, ψ x = D.P x := fun _ => rfl
  let N : Set (σ → ℂ) := {x | x ∈ ψ.source ∧ D.ze • D.act D.c⁻¹ x ∈ ψ.source}
  have hcont : Continuous (fun x => D.ze • D.act D.c⁻¹ x) := ((D.act D.c⁻¹).continuous_of_finiteDimensional).const_smul D.ze
  have hNo : IsOpen N := ψ.open_source.inter (ψ.open_source.preimage hcont)
  have hvN : v1 ∈ N := by
    refine ⟨hψs, ?_⟩
    have : D.ze • D.act D.c⁻¹ v1 = v1 := by
      rw [← map_smul, show D.ze • v1 = D.act D.c v1 from hc.symm, act_inv_act]
    simpa only [this] using hψs
  let T : Set (σ → ℂ) := ψ.target ∩ ψ.symm ⁻¹' N
  have hTo : IsOpen T := ψ.isOpen_inter_preimage_symm hNo
  have hψe : ψ.symm (-D.e) = v1 := by rw [← hP, ← hψ, ψ.left_inv hψs]
  have hvT : -D.e ∈ T := by
    rw [← hP]
    refine ⟨ψ.map_source hψs, ?_⟩
    rw [Set.mem_preimage, ← hψ, ψ.left_inv hψs]; exact hvN
  let k : ℂ → σ → ℂ := fun t => -D.e + D.sc t⁻¹ z
  let k0 : ℂ → σ → ℂ := fun s => -D.e + D.sc s z
  have hk0 : k0 0 = -D.e := by
    simp only [k0]
    rw [show D.sc 0 z = 0 from funext fun k => by have := D.d_ge k; simp [sc]; omega, add_zero]
  have hk0c : Continuous k0 := by simp only [k0]; unfold sc; fun_prop
  have hk : Tendsto k (Bornology.cobounded ℂ) (𝓝 (-D.e)) := by
    have h2 := hk0c.tendsto 0
    rw [hk0] at h2
    exact h2.comp tendsto_inv₀_cobounded
  have hev : ∀ᶠ t in Bornology.cobounded ℂ, k t ∈ T := hk (hTo.mem_nhds hvT)
  rw [← comap_norm_atTop, eventually_comap] at hev
  obtain ⟨R0, hR0⟩ := (hev.and (eventually_ge_atTop 0)).exists_forall_of_atTop
  have hkT : ∀ t : ℂ, R0 + 1 < ‖t‖ → k t ∈ T := fun t ht => (hR0 ‖t‖ (by linarith)).1 t rfl
  have hR00 := (hR0 R0 le_rfl).2
  have hnz : ∀ t : ℂ, R0 + 1 < ‖t‖ → t ≠ 0 := fun t ht h => by rw [h, norm_zero] at ht; linarith
  have hF : ∀ t : ℂ, R0 + 1 < ‖t‖ → D.P (t • ψ.symm (k t)) = z + (-t ^ D.h) • D.e ∧
      (D.ze * t) • ψ.symm (k (D.ze * t)) = D.act D.c (t • ψ.symm (k t)) := by
    intro t ht
    have ht0 := hnz t ht
    have h1 : D.P (ψ.symm (k t)) = k t := ψ.right_inv (hkT t ht).1
    constructor
    · rw [P_smul, h1, sc_add, ← sc_mul, mul_inv_cancel₀ ht0, sc_e, add_comm]
      congr 1; funext j; simp [sc]
    · have hzt : R0 + 1 < ‖D.ze * t‖ := by rw [norm_mul, D.ze_norm, one_mul]; exact ht
      have h2 : D.P (ψ.symm (k (D.ze * t))) = k (D.ze * t) := ψ.right_inv (hkT _ hzt).1
      have h3 : D.ze • D.act D.c⁻¹ (ψ.symm (k (D.ze * t))) ∈ ψ.source := (hkT _ hzt).2.2
      have h4 : D.P (D.ze • D.act D.c⁻¹ (ψ.symm (k (D.ze * t)))) = k t := by
        rw [P_smul, P_act, h2, sc_add, ← sc_mul, sc_e, D.ze_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ D.ze_ne, one_mul, neg_one_smul]
      have h5 : ψ.symm (k t) = D.ze • D.act D.c⁻¹ (ψ.symm (k (D.ze * t))) := by rw [← h4, ← hψ, ψ.left_inv h3]
      rw [h5, map_smul, map_smul, D.act_act_inv, smul_smul, mul_comm t]
  refine ⟨R0 + 1, fun t => t • ψ.symm (k t), by linarith, ?_, hF, ?_⟩
  · refine continuousOn_id.smul (ψ.continuousOn_symm.comp ?_ fun t ht => (hkT t ht).1)
    have : ContinuousOn (fun t : ℂ => t⁻¹) {t | R0 + 1 < ‖t‖} := continuousOn_inv₀.mono fun t ht => hnz t ht
    exact hk0c.comp_continuousOn this
  · -- the limit exists and is fixed by `c`
    have hd : ∃ δ : σ → ℂ, Tendsto (fun t => t • ψ.symm (k t) - t • v1) (Bornology.cobounded ℂ) (𝓝 δ) := by
      have h1 : DifferentiableAt ℂ ψ.symm (k0 0) := by
        rw [hk0, ← hP]; exact hs.to_localInverse.hasFDerivAt.differentiableAt
      have h2 : DifferentiableAt ℂ k0 0 := by
        rw [differentiableAt_pi]; intro i; simp only [k0, sc]
        change DifferentiableAt ℂ (fun s : ℂ => (-D.e) i + s ^ D.d i * z i) 0
        fun_prop
      have h3 := (h1.comp (0 : ℂ) h2).hasDerivAt
      have h4 := h3.tendsto_slope
      refine ⟨_, (h4.comp (tendsto_inv₀_cobounded'  (α := ℂ))).congr' ?_⟩
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with t ht
      have ht : t ≠ 0 := fun h => by rw [h, norm_zero] at ht; linarith
      simp only [Function.comp, slope, sub_zero, inv_inv, vsub_eq_sub, hk0, hψe]
      rw [smul_sub]
    obtain ⟨δ, hδ⟩ := hd
    have h1 : Tendsto (fun t : ℂ => D.ze * t) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      simpa [norm_mul, D.ze_norm] using tendsto_norm_cobounded_atTop (E := ℂ)
    have h2 := hδ.comp h1
    have h3 : Tendsto (fun t => D.act D.c (t • ψ.symm (k t) - t • v1)) (Bornology.cobounded ℂ) (𝓝 (D.act D.c δ)) :=
      ((D.act D.c).continuous_of_finiteDimensional.tendsto δ).comp hδ
    have h4 : D.act D.c δ = δ := by
      refine tendsto_nhds_unique (h3.congr' ?_) h2
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (R0 + 1)] with t ht
      simp only [Function.comp]
      rw [(hF t ht).2, map_sub, map_smul _ t v1, hc, smul_smul, mul_comm t]
    rw [D.c_fix δ h4] at hδ; exact hδ

variable {D}

theorem lift_eq {Ω : Set ℂ} (hc : IsPreconnected Ω) {q f g : ℂ → σ → ℂ} (hQ : ∀ u ∈ Ω, q u ∈ D.Q)
    (hf : D.IsLift Ω q f) (hg : D.IsLift Ω q g) {u0 : ℂ} (h0 : u0 ∈ Ω) (h : f u0 = g u0) : ∀ u ∈ Ω, f u = g u := by
  obtain ⟨w, hw⟩ := D.lift_unique hc ⟨u0, h0⟩ hQ hf hg
  have : w = 1 := D.act_unique (hQ u0 h0) (hf.2 u0 h0) (by rw [← hw u0 h0, act_one, h])
  intro u hu; rw [hw u hu, this, act_one]

theorem lift_extend {Ω Ω0 : Set ℂ} (hc : Convex ℝ Ω) (ho : IsOpen Ω) (hc0 : Convex ℝ Ω0) {q f0 : ℂ → σ → ℂ} (hq : Continuous q)
    (hQ : ∀ u ∈ Ω, q u ∈ D.Q) (hf0 : D.IsLift Ω0 q f0) (hne : (Ω ∩ Ω0).Nonempty) :
    ∃ f, D.IsLift Ω q f ∧ ∀ u ∈ Ω ∩ Ω0, f u = f0 u := by
  obtain ⟨u0, h1, h2⟩ := hne
  obtain ⟨f, hf, hf1⟩ := D.exists_lift hc ho hq.continuousOn hQ h1 (hf0.2 u0 h2)
  exact ⟨f, hf, lift_eq (hc.inter hc0).isPreconnected (fun u hu => hQ u hu.1) (hf.mono Set.inter_subset_left) (hf0.mono Set.inter_subset_right) ⟨h1, h2⟩ hf1⟩

theorem lift_analytic {Ω : Set ℂ} (ho : IsOpen Ω) {q f : ℂ → σ → ℂ} (hq : Differentiable ℂ q) (hQ : ∀ u ∈ Ω, q u ∈ D.Q)
    (hf : D.IsLift Ω q f) {u : ℂ} (hu : u ∈ Ω) : AnalyticAt ℂ f u :=
  (D.lift_differentiable ho hQ hq.differentiableOn hf).analyticAt (ho.mem_nhds hu)

noncomputable def st (M : ℕ) (j : ℤ) : ℝ := 2 * Real.pi * j / M

theorem st_lt {M : ℕ} (hM : 1 ≤ M) {i j : ℤ} (h : i < j) : st M i < st M j := by
  have : (0 : ℝ) < M := by exact_mod_cast hM
  have h2 : (i : ℝ) < j := by exact_mod_cast h
  unfold st; have := Real.pi_pos; gcongr

theorem st_add {M : ℕ} (hM : 1 ≤ M) (j : ℤ) : st M (j + M) = st M j + 2 * Real.pi := by
  have : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  unfold st; push_cast; field_simp

noncomputable def fl (M : ℕ) (x : ℝ) : ℤ := ⌊M * x / (2 * Real.pi)⌋

theorem fl_iff {M : ℕ} (hM : 1 ≤ M) (x : ℝ) (j : ℤ) : fl M x = j ↔ st M j ≤ x ∧ x < st M (j + 1) := by
  have h1 : (0 : ℝ) < M := by exact_mod_cast hM
  have h2 := Real.pi_pos
  rw [fl, Int.floor_eq_iff, st, st, le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity), div_le_iff₀ h1, lt_div_iff₀ h1]
  push_cast
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> nlinarith

variable (D)

/-- flat sections on the plane of `log z` with jumps `a j` -/
structure Web (M : ℕ) (a : ℤ → W) (f : ℂ → σ → ℂ) : Prop where
  an1 : ∀ w : ℂ, (∀ j, w.im ≠ st M j) → AnalyticAt ℂ f w
  an2 : ∀ w : ℂ, 0 < w.re → AnalyticAt ℂ f w
  an3 : ∀ j, ∀ w : ℂ, w.im = st M j → w.re < 0 → AnalyticAt ℂ (fun u => if u.im < st M j then f u else D.act (a j) (f u)) w
  per : ∀ w, f (w + 2 * Real.pi * Complex.I) = D.act D.c (f w)

noncomputable def qe (p : σ → ℂ) (w : ℂ) : σ → ℂ := p - Complex.exp w • D.e

structure WL (M : ℕ) (a : ℤ → W) (p : σ → ℂ) (f : ℂ → σ → ℂ) : Prop extends D.Web M a f where
  lift : ∀ w : ℂ, (w.re ≠ 0 ∨ ∀ j, w.im ≠ st M j) → D.P (f w) = D.qe p w
  asym : Tendsto (fun w => f w - Complex.exp (w / D.h) • D.v1) (comap Complex.re atTop) (𝓝 0)

/-- all roots of the pencil are 0 or `M`-th roots of unity -/
def Rts (M : ℕ) (p : σ → ℂ) : Prop := ∀ u : ℂ, p - u • D.e ∉ D.Q → u * (u ^ M - 1) = 0

variable {D}

theorem qe_Q {M : ℕ} (hM : 1 ≤ M) {p : σ → ℂ} (hp : D.Rts M p) {w : ℂ} (hw : w.re ≠ 0 ∨ ∀ j, w.im ≠ st M j) : D.qe p w ∈ D.Q := by
  by_contra h
  have h1 := (mul_eq_zero.mp (hp _ h)).resolve_left (Complex.exp_ne_zero _)
  rw [sub_eq_zero, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have e1 := congrArg Complex.re hn
  have e2 := congrArg Complex.im hn
  simp at e1 e2
  rcases hw with h | h
  · exact h (e1.resolve_left (by omega))
  · refine h n ?_
    unfold st; rw [eq_div_iff hM0]; linear_combination e2

theorem qe_diff (p : σ → ℂ) : Differentiable ℂ (D.qe p) := by
  unfold qe; fun_prop

theorem qe_per (p : σ → ℂ) (w : ℂ) : D.qe p (w + 2 * Real.pi * Complex.I) = D.qe p w := by
  unfold qe; rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem IsLift.shift {Ω Ω' : Set ℂ} {p : σ → ℂ} {f : ℂ → σ → ℂ} (hf : D.IsLift Ω' (D.qe p) f)
    (h : ∀ w ∈ Ω, w + 2 * Real.pi * Complex.I ∈ Ω') : D.IsLift Ω (D.qe p) (fun w => f (w + 2 * Real.pi * Complex.I)) :=
  ⟨hf.1.comp (by fun_prop) h, fun w hw => by rw [hf.2 _ (h w hw), qe_per]⟩

theorem im_shift (w : ℂ) : (w + 2 * Real.pi * Complex.I).im = w.im + 2 * Real.pi ∧ (w + 2 * Real.pi * Complex.I).re = w.re := by
  constructor <;> simp

theorem sh_pos {w : ℂ} (h : 0 < w.re) : w + 2 * Real.pi * Complex.I ∈ {u : ℂ | 0 < u.re} := by
  have := (im_shift w).2; rw [Set.mem_ofPred_eq, this]; exact h

theorem sh_neg {w : ℂ} (h : w.re < 0) : w + 2 * Real.pi * Complex.I ∈ {u : ℂ | u.re < 0} := by
  have := (im_shift w).2; rw [Set.mem_ofPred_eq, this]; exact h

/-- every point with admissible roots has a labelled flat section -/
theorem exists_WL {M : ℕ} (hM : 1 ≤ M) {p : σ → ℂ} (hp : D.Rts M p) :
    ∃ (a : ℤ → W) (f : ℂ → σ → ℂ), D.WL M a p f ∧ ∀ j, a (j + M) = D.c * a j * D.c⁻¹ := by
  classical
  have hq := (qe_diff (D := D) p).continuous
  have hh := D.h_pos
  have hhC : (D.h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  let H : Set ℂ := {u : ℂ | 0 < u.re}
  have hHQ : ∀ u ∈ H, D.qe p u ∈ D.Q := fun u hu => qe_Q hM hp (Or.inl (ne_of_gt hu))
  obtain ⟨R0, F, hR0, hFc, hF, hFa⟩ := D.infty' p
  -- large real part
  let R1 : ℝ := max 1 (D.h * Real.log R0 + 1)
  have hbig : ∀ w : ℂ, R1 < w.re → R0 < ‖Complex.exp (w / D.h)‖ := by
    intro w hw
    rw [Complex.norm_exp, ← Real.log_lt_iff_lt_exp hR0]
    have : (w / D.h).re = w.re / D.h := by
      rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]
    have h2 : (0 : ℝ) < D.h := by exact_mod_cast hh
    rw [this, lt_div_iff₀ h2]
    have := (le_max_right 1 (D.h * Real.log R0 + 1)).trans_lt hw
    linarith
  have hexp : ∀ w : ℂ, Complex.exp (w / D.h) ^ D.h = Complex.exp w := fun w => by
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hhC]
  have hFl : D.IsLift {u : ℂ | R1 < u.re} (D.qe p) (fun w => F (Complex.exp (w / D.h))) := by
    refine ⟨hFc.comp (by fun_prop) fun w hw => hbig w hw, fun w hw => ?_⟩
    change D.P (F _) = _
    rw [(hF _ (hbig w hw)).1, hexp, neg_smul, ← sub_eq_add_neg]; rfl
  have hR1 : 0 < R1 := lt_of_lt_of_le one_pos (le_max_left _ _)
  obtain ⟨FH, hFH, hFHF⟩ := lift_extend (right_convex 0) (right_open 0) (right_convex R1) hq hHQ hFl
    ⟨((R1 + 1 : ℝ) : ℂ), by change 0 < ((R1 + 1 : ℝ) : ℂ).re; rw [Complex.ofReal_re]; linarith, by change R1 < ((R1 + 1 : ℝ) : ℂ).re; rw [Complex.ofReal_re]; linarith⟩
  have hFHF' : ∀ w : ℂ, R1 < w.re → FH w = F (Complex.exp (w / D.h)) := fun w hw => hFHF w ⟨hR1.trans hw, hw⟩
  have hFHp : ∀ w ∈ H, FH (w + 2 * Real.pi * Complex.I) = D.act D.c (FH w) := by
    refine lift_eq (right_convex 0).isPreconnected hHQ (hFH.shift fun w hw => sh_pos hw) (hFH.act D.c)
      (u0 := ((R1 + 1 : ℝ) : ℂ)) (by change 0 < ((R1 + 1 : ℝ) : ℂ).re; rw [Complex.ofReal_re]; linarith) ?_
    have h1 : R1 < (((R1 + 1 : ℝ) : ℂ)).re := by rw [Complex.ofReal_re]; linarith
    rw [hFHF' _ (by rw [(im_shift _).2]; exact h1), hFHF' _ h1, ← (hF _ (hbig _ h1)).2, ze, ← Complex.exp_add]
    congr 2; field_simp; ring
  -- strips
  let A : ℤ → Set ℂ := fun j => strip (st M j) (st M (j + 1))
  have hAQ : ∀ j, ∀ u ∈ A j, D.qe p u ∈ D.Q := fun j u hu => qe_Q hM hp (Or.inr fun i hi => by
    have h1 := hu.1; have h2 := hu.2; rw [hi] at h1 h2
    rcases lt_trichotomy i j with h | h | h
    · exact absurd (st_lt hM h) (not_lt.mpr h1.le)
    · subst h; exact lt_irrefl _ h1
    · rcases eq_or_lt_of_le (Int.add_one_le_iff.mpr h) with h' | h'
      · rw [h'] at h2; exact lt_irrefl _ h2
      · exact absurd (st_lt hM h') (not_lt.mpr h2.le))
  have hmid : ∀ j, st M j < (st M j + st M (j + 1)) / 2 ∧ (st M j + st M (j + 1)) / 2 < st M (j + 1) := fun j => by
    have := st_lt hM (lt_add_one j); constructor <;> linarith
  have hf : ∀ j, ∃ f, D.IsLift (A j) (D.qe p) f ∧ ∀ u ∈ A j ∩ H, f u = FH u := fun j =>
    lift_extend (strip_convex _ _) (strip_open _ _) (right_convex 0) hq (hAQ j) hFH ⟨⟨1, (st M j + st M (j + 1)) / 2⟩, hmid j, by change (0 : ℝ) < 1; norm_num⟩
  choose fs hfs hfsH using hf
  let B : ℤ → Set ℂ := fun j => strip (st M (j - 1)) (st M (j + 1)) ∩ {u | u.re < 0}
  have hBc : ∀ j, Convex ℝ (B j) := fun j => (strip_convex _ _).inter (left_convex 0)
  have hBo : ∀ j, IsOpen (B j) := fun j => (strip_open _ _).inter (left_open 0)
  have hBQ : ∀ j, ∀ u ∈ B j, D.qe p u ∈ D.Q := fun j u hu => qe_Q hM hp (Or.inl (ne_of_lt hu.2))
  let lo : ℤ → ℂ := fun j => ⟨-1, (st M (j - 1) + st M (j - 1 + 1)) / 2⟩
  let up : ℤ → ℂ := fun j => ⟨-1, (st M j + st M (j + 1)) / 2⟩
  have hloA : ∀ j, lo j ∈ A (j - 1) := fun j => hmid (j - 1)
  have hupA : ∀ j, up j ∈ A j := fun j => hmid j
  have hneg : (-1 : ℝ) < 0 := by norm_num
  have hlB : ∀ j, ∀ u ∈ A (j - 1), u.re < 0 → u ∈ B j := fun j u hu h => ⟨⟨hu.1, by
    have := hu.2; rw [sub_add_cancel] at this; exact this.trans (st_lt hM (lt_add_one j))⟩, h⟩
  have huB : ∀ j, ∀ u ∈ A j, u.re < 0 → u ∈ B j := fun j u hu h => ⟨⟨(st_lt hM (sub_one_lt j)).trans hu.1, hu.2⟩, h⟩
  have hg : ∀ j, ∃ g, D.IsLift (B j) (D.qe p) g ∧ ∀ u ∈ B j ∩ A (j - 1), g u = fs (j - 1) u := fun j =>
    lift_extend (hBc j) (hBo j) (strip_convex _ _) hq (hBQ j) (hfs (j - 1)) ⟨lo j, hlB j _ (hloA j) hneg, hloA j⟩
  choose gs hgs hgsl using hg
  have ha : ∀ j, ∃ w, ∀ u ∈ B j ∩ A j, gs j u = D.act w (fs j u) := fun j =>
    D.lift_unique ((hBc j).inter (strip_convex _ _)).isPreconnected ⟨up j, huB j _ (hupA j) hneg, hupA j⟩ (fun u hu => hBQ j u hu.1)
      ((hfs j).mono Set.inter_subset_right) ((hgs j).mono Set.inter_subset_left)
  choose a hau using ha
  -- periodicity
  have shA : ∀ j, ∀ w ∈ A j, w + 2 * Real.pi * Complex.I ∈ A (j + M) := fun j w hw => by
    constructor
    · rw [(im_shift w).1, st_add hM]; linarith [hw.1]
    · rw [(im_shift w).1, show j + (M : ℤ) + 1 = j + 1 + M by ring, st_add hM]; linarith [hw.2]
  have shB : ∀ j, ∀ w ∈ B j, w + 2 * Real.pi * Complex.I ∈ B (j + M) := fun j w hw => by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [(im_shift w).1, show j + (M : ℤ) - 1 = j - 1 + M by ring, st_add hM]; linarith [hw.1.1]
    · rw [(im_shift w).1, show j + (M : ℤ) + 1 = j + 1 + M by ring, st_add hM]; linarith [hw.1.2]
    · exact sh_neg hw.2
  have pf : ∀ j, ∀ w ∈ A j, fs (j + M) (w + 2 * Real.pi * Complex.I) = D.act D.c (fs j w) := fun j => by
    have hu0 : (⟨1, (st M j + st M (j + 1)) / 2⟩ : ℂ) ∈ A j := hmid j
    have hu1 : (⟨1, (st M j + st M (j + 1)) / 2⟩ : ℂ) ∈ H := by change (0 : ℝ) < 1; norm_num
    refine lift_eq (strip_convex _ _).isPreconnected (hAQ j) ((hfs (j + M)).shift (shA j)) ((hfs j).act D.c) hu0 ?_
    rw [hfsH _ _ ⟨shA j _ hu0, sh_pos hu1⟩, hfsH _ _ ⟨hu0, hu1⟩, hFHp _ hu1]
  have pg : ∀ j, ∀ w ∈ B j, gs (j + M) (w + 2 * Real.pi * Complex.I) = D.act D.c (gs j w) := fun j => by
    have h1 := hlB j _ (hloA j) hneg
    refine lift_eq (hBc j).isPreconnected (hBQ j) ((hgs (j + M)).shift (shB j)) ((hgs j).act D.c) h1 ?_
    have h2 := shA (j - 1) _ (hloA j)
    rw [show j - 1 + (M : ℤ) = j + M - 1 by ring] at h2
    rw [hgsl _ _ ⟨shB j _ h1, h2⟩, hgsl _ _ ⟨h1, hloA j⟩, ← pf (j - 1) _ (hloA j)]
    rw [show j - 1 + (M : ℤ) = j + M - 1 by ring]
  have pa : ∀ j, a (j + M) = D.c * a j * D.c⁻¹ := fun j => by
    have h1 := huB j _ (hupA j) hneg
    have h2 := hau (j + M) _ ⟨shB j _ h1, shA j _ (hupA j)⟩
    rw [pg j _ h1, pf j _ (hupA j), hau j _ ⟨h1, hupA j⟩, ← act_mul, ← act_mul] at h2
    have := D.act_unique (hAQ j _ (hupA j)) ((hfs j).2 _ (hupA j)) h2
    rw [this]; group
  -- the global function
  let f : ℂ → σ → ℂ := fun w => if 0 < w.re then FH w else
    if w.im = st M (fl M w.im) then (if w.re = 0 then 0 else D.act (a (fl M w.im))⁻¹ (gs (fl M w.im) w)) else fs (fl M w.im) w
  have flA : ∀ j, ∀ w ∈ A j, fl M w.im = j := fun j w hw => (fl_iff hM _ _).mpr ⟨hw.1.le, hw.2⟩
  have fA : ∀ j, ∀ w ∈ A j, f w = fs j w := fun j w hw => by
    simp only [f]
    split_ifs with h1 h2 h3
    · exact (hfsH j w ⟨hw, h1⟩).symm
    · rw [flA j w hw] at h2; exact absurd hw.1 (by rw [h2]; exact lt_irrefl _)
    · rw [flA j w hw] at h2; exact absurd hw.1 (by rw [h2]; exact lt_irrefl _)
    · rw [flA j w hw]
  have fH : ∀ w ∈ H, f w = FH w := fun w hw => if_pos hw
  have fB : ∀ j, ∀ u ∈ B j, (if u.im < st M j then f u else D.act (a j) (f u)) = gs j u := fun j u hu => by
    have hnp : ¬ 0 < u.re := not_lt.mpr (le_of_lt hu.2)
    split_ifs with h
    · have h1 : u ∈ A (j - 1) := ⟨hu.1.1, by rw [sub_add_cancel]; exact h⟩
      rw [fA _ u h1, hgsl j u ⟨hu, h1⟩]
    · rcases eq_or_lt_of_le (not_lt.mp h) with h' | h'
      · have h2 : fl M u.im = j := (fl_iff hM _ _).mpr ⟨h'.le, hu.1.2⟩
        simp only [f]
        rw [if_neg hnp, h2, if_pos h'.symm, if_neg (ne_of_lt hu.2), act_act_inv]
      · have h1 : u ∈ A j := ⟨h', hu.1.2⟩
        rw [fA j u h1, hau j u ⟨hu, h1⟩]
  have hflst : ∀ w : ℂ, w.im ≠ st M (fl M w.im) → w ∈ A (fl M w.im) := fun w hw => by
    have := (fl_iff hM w.im _).mp rfl
    exact ⟨lt_of_le_of_ne this.1 (Ne.symm hw), this.2⟩
  have hline : ∀ j, ∀ w : ℂ, w.im = st M j → w.re < 0 → w ∈ B j := fun j w h h' =>
    ⟨⟨by rw [h]; exact st_lt hM (sub_one_lt j), by rw [h]; exact st_lt hM (lt_add_one j)⟩, h'⟩
  refine ⟨a, f, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, pa⟩
  · intro w hw
    have h1 := hflst w (hw _)
    refine (lift_analytic (strip_open _ _) (qe_diff p) (hAQ _) (hfs _) h1).congr ?_
    filter_upwards [(strip_open _ _).mem_nhds h1] with u hu using (fA _ u hu).symm
  · intro w hw
    refine (lift_analytic (right_open 0) (qe_diff p) hHQ hFH hw).congr ?_
    filter_upwards [(right_open 0).mem_nhds hw] with u hu using (fH u hu).symm
  · intro j w h1 h2
    have h3 := hline j w h1 h2
    refine (lift_analytic (hBo j) (qe_diff p) (hBQ j) (hgs j) h3).congr ?_
    filter_upwards [(hBo j).mem_nhds h3] with u hu using (fB j u hu).symm
  · intro w
    have hflp : fl M (w + 2 * Real.pi * Complex.I).im = fl M w.im + M := by
      have h1 := (fl_iff hM w.im _).mp rfl
      rw [fl_iff hM, (im_shift w).1, show fl M w.im + (M : ℤ) + 1 = fl M w.im + 1 + M by ring, st_add hM, st_add hM]
      constructor <;> linarith [h1.1, h1.2]
    by_cases h1 : 0 < w.re
    · rw [fH w h1, fH _ (sh_pos h1), hFHp w h1]
    · by_cases h2 : w.im = st M (fl M w.im)
      · have h2' : (w + 2 * Real.pi * Complex.I).im = st M (fl M (w + 2 * Real.pi * Complex.I).im) := by rw [hflp, st_add hM, (im_shift w).1, ← h2]
        simp only [f]
        rw [if_neg (by rw [(im_shift w).2]; exact h1), if_pos h2', if_neg h1, if_pos h2, (im_shift w).2]
        by_cases h3 : w.re = 0
        · rw [if_pos h3, if_pos h3, map_zero]
        · rw [if_neg h3, if_neg h3, hflp, pg _ w (hline _ w h2 (lt_of_le_of_ne (not_lt.mp h1) h3)), pa, ← act_mul, ← act_mul]
          congr 2; group
      · have h3 := hflst w h2
        rw [fA _ w h3, fA _ _ (shA _ w h3), pf _ w h3]
  · intro w hw
    by_cases h1 : 0 < w.re
    · rw [fH w h1]; exact hFH.2 w h1
    · by_cases h2 : w.im = st M (fl M w.im)
      · have h3 : w.re ≠ 0 := hw.resolve_right fun h => h _ h2
        have h4 := lt_of_le_of_ne (not_lt.mp h1) h3
        simp only [f]
        rw [if_neg h1, if_pos h2, if_neg h3, P_act]
        exact (hgs _).2 w (hline _ w h2 h4)
      · have h3 := hflst w h2
        rw [fA _ w h3]; exact (hfs _).2 w h3
  · have h1 : Tendsto (fun w : ℂ => Complex.exp (w / D.h)) (comap Complex.re atTop) (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      have h2 : (0 : ℝ) < D.h := by exact_mod_cast hh
      have : (fun w : ℂ => ‖Complex.exp (w / D.h)‖) = fun w => Real.exp (w.re / D.h) := by
        funext w; rw [Complex.norm_exp, ← Complex.ofReal_natCast, Complex.div_ofReal_re]
      rw [this]
      exact Real.tendsto_exp_atTop.comp ((tendsto_comap (f := Complex.re) (x := atTop)).atTop_div_const h2)
    refine (hFa.comp h1).congr' ?_
    filter_upwards [(tendsto_comap (f := Complex.re) (x := atTop)).eventually_gt_atTop R1] with w hw
    simp only [Function.comp]
    rw [fH w (hR1.trans hw), hFHF' w hw]

end Dat

end NCL

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder

namespace NCL

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace Dat

variable {W : Type} [Group W] [Fintype W] {D : Dat σ W}

theorem lift_limit' {l : Filter ℂ} {B : ℝ → Set ℂ} (hb : l.HasBasis (fun r => r < 0) B) (hc : ∀ r, IsPreconnected (B r)) (hne : ∀ r, (B r).Nonempty)
    {q f : ℂ → σ → ℂ} {q0 : σ → ℂ} (hq : Tendsto q l (𝓝 q0)) (hf : ∀ r < 0, D.IsLift (B r) q f) :
    ∃ y, D.P y = q0 ∧ Tendsto f l (𝓝 y) := by
  classical
  obtain ⟨U, hU, hdis⟩ := (D.fiber_finite q0).t2_separation
  have key : ∀ V : Set (σ → ℂ), IsOpen V → D.P ⁻¹' {q0} ⊆ V → ∃ r < 0, ∀ t ∈ B r, f t ∈ V := by
    intro V hV h
    obtain ⟨N, hN, hNV⟩ := D.tube hV h
    obtain ⟨r, hr, hb⟩ := hb.mem_iff.mp (hq hN)
    exact ⟨r, hr, fun t ht => hNV (by rw [Set.mem_preimage, (hf r hr).2 t ht]; exact hb ht)⟩
  obtain ⟨r, hr, h1⟩ := key (⋃ y ∈ D.P ⁻¹' {q0}, U y) (isOpen_biUnion fun y _ => (hU y).2)
    (fun y hy => Set.mem_biUnion hy (hU y).1)
  obtain ⟨t0, ht0'⟩ := hne r
  obtain ⟨y, hy, hty⟩ := Set.mem_iUnion₂.mp (h1 t0 ht0')
  let V' := ⋃ y' ∈ (D.P ⁻¹' {q0}) \ {y}, U y'
  have hV' : IsOpen V' := isOpen_biUnion fun y _ => (hU y).2
  have hd : Disjoint (U y) V' := by
    rw [Set.disjoint_iUnion₂_right]
    intro y' hy'
    exact hdis hy hy'.1 (Ne.symm hy'.2)
  have hsub : ∀ t ∈ B r, f t ∈ U y := by
    have hpre : IsPreconnected (f '' (B r)) := (hc r).image f (hf r hr).1
    have := hpre.subset_left_of_subset_union (hU y).2 hV' hd (by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨y', hy', hty'⟩ := Set.mem_iUnion₂.mp (h1 t ht)
      by_cases h : y' = y
      · left; rwa [← h]
      · right; exact Set.mem_biUnion (show y' ∈ (D.P ⁻¹' {q0}) \ {y} from ⟨hy', h⟩) hty') ⟨f t0, Set.mem_inter (Set.mem_image_of_mem f ht0') hty⟩
    exact fun t ht => this ⟨t, ht, rfl⟩
  refine ⟨y, hy, fun N hN => ?_⟩
  obtain ⟨N', hN'N, hN'o, hyN'⟩ := mem_nhds_iff.mp hN
  obtain ⟨r', hr', h2⟩ := key (N' ∪ V') (hN'o.union hV') (fun y' hy' => by
    by_cases h : y' = y
    · left; rwa [h]
    · right; exact Set.mem_biUnion (show y' ∈ (D.P ⁻¹' {q0}) \ {y} from ⟨hy', h⟩) (hU y').1)
  rw [mem_map]
  filter_upwards [hb.mem_of_mem hr, hb.mem_of_mem hr'] with t ht1 ht2
  exact hN'N ((h2 t ht2).resolve_right fun h => Set.disjoint_left.mp hd (hsub t ht1) h)

/-- the left end of a strip -/
noncomputable def le (a b : ℝ) : Filter ℂ := comap Complex.re atBot ⊓ 𝓟 (strip a b)

theorem le_basis (a b : ℝ) : (le a b).HasBasis (fun r => r < 0) (fun r => strip a b ∩ {u | u.re < r}) := by
  rw [le]
  have h1 : (atBot : Filter ℝ).HasBasis (fun r => r < 0) Set.Iio := by
    refine atBot_basis_Iio.to_hasBasis (fun r _ => ⟨min r (-1), (min_le_right _ _).trans_lt (by norm_num), Set.Iio_subset_Iio (min_le_left _ _)⟩) fun r _ => ⟨r, trivial, subset_rfl⟩
  have h2 := (h1.comap Complex.re).inf_principal (strip a b)
  refine h2.to_hasBasis (fun r hr => ⟨r, hr, fun u hu => ⟨hu.2, hu.1⟩⟩) fun r hr => ⟨r, hr, fun u hu => ⟨hu.2, hu.1⟩⟩

theorem le_ne {a b : ℝ} (h : a < b) (r : ℝ) : (strip a b ∩ {u | u.re < r}).Nonempty :=
  ⟨⟨r - 1, (a + b) / 2⟩, ⟨by change a < (a + b) / 2; linarith, by change (a + b) / 2 < b; linarith⟩, by change r - 1 < r; linarith⟩

theorem le_neBot {a b : ℝ} (h : a < b) : (le a b).NeBot := (le_basis a b).neBot_iff.mpr fun {r} _ => le_ne h r

theorem le_mono {a b a' b' : ℝ} (h1 : a' ≤ a) (h2 : b ≤ b') : le a b ≤ le a' b' :=
  inf_le_inf_left _ (principal_mono.mpr fun u hu => ⟨h1.trans_lt hu.1, hu.2.trans_le h2⟩)

theorem qe_lim (p : σ → ℂ) (a b : ℝ) : Tendsto (D.qe p) (le a b) (𝓝 p) := by
  have h1 : Tendsto Complex.exp (le a b) (𝓝 0) := (Complex.tendsto_exp_comap_re_atBot).mono_left inf_le_left
  have h2 : Tendsto (fun w => p - Complex.exp w • D.e) (le a b) (𝓝 (p - (0 : ℂ) • D.e)) := tendsto_const_nhds.sub (h1.smul_const _)
  rwa [zero_smul, sub_zero] at h2

noncomputable def Bs (M : ℕ) (j : ℤ) : Set ℂ := strip (st M (j - 1)) (st M (j + 1)) ∩ {u | u.re < 0}

noncomputable def glu (M : ℕ) (a : ℤ → W) (f : ℂ → σ → ℂ) (j : ℤ) : ℂ → σ → ℂ := fun u => if u.im < st M j then f u else D.act (a j) (f u)

theorem strip_ne {M : ℕ} (hM : 1 ≤ M) {j : ℤ} {w : ℂ} (hw : w ∈ strip (st M j) (st M (j + 1))) : ∀ i, w.im ≠ st M i := fun i hi => by
  have h1 := hw.1; have h2 := hw.2; rw [hi] at h1 h2
  rcases lt_trichotomy i j with h | h | h
  · exact absurd (st_lt hM h) (not_lt.mpr h1.le)
  · subst h; exact lt_irrefl _ h1
  · rcases eq_or_lt_of_le (Int.add_one_le_iff.mpr h) with h' | h'
    · rw [h'] at h2; exact lt_irrefl _ h2
    · exact absurd (st_lt hM h') (not_lt.mpr h2.le)

variable {M : ℕ} {a : ℤ → W} {p : σ → ℂ} {f : ℂ → σ → ℂ}

theorem WL.onA (h : D.WL M a p f) (hM : 1 ≤ M) (j : ℤ) : D.IsLift (strip (st M j) (st M (j + 1))) (D.qe p) f :=
  ⟨fun w hw => (h.an1 w (strip_ne hM hw)).continuousAt.continuousWithinAt, fun w hw => h.lift w (Or.inr (strip_ne hM hw))⟩

theorem WL.onH (h : D.WL M a p f) : D.IsLift {u | 0 < u.re} (D.qe p) f :=
  ⟨fun w hw => (h.an2 w hw).continuousAt.continuousWithinAt, fun w hw => h.lift w (Or.inl (ne_of_gt hw))⟩

theorem Web.glu_an (h : D.Web M a f) (hM : 1 ≤ M) (j : ℤ) {w : ℂ} (hw : w ∈ Bs M j) : AnalyticAt ℂ (glu (D := D) M a f j) w := by
  rcases lt_trichotomy w.im (st M j) with h1 | h1 | h1
  · have h2 : w ∈ strip (st M (j - 1)) (st M (j - 1 + 1)) := ⟨hw.1.1, by rw [sub_add_cancel]; exact h1⟩
    refine (h.an1 w (strip_ne hM h2)).congr ?_
    filter_upwards [(strip_open _ _).mem_nhds h2] with u hu
    have : u.im < st M j := by have := hu.2; rwa [sub_add_cancel] at this
    exact (if_pos this).symm
  · exact h.an3 j w h1 hw.2
  · have h2 : w ∈ strip (st M j) (st M (j + 1)) := ⟨h1, hw.1.2⟩
    have h3 : AnalyticAt ℂ (fun u => D.act (a j) (f u)) w :=
      ((LinearMap.toContinuousLinearMap (D.act (a j))).analyticAt _).comp (h.an1 w (strip_ne hM h2))
    refine h3.congr ?_
    filter_upwards [(strip_open _ _).mem_nhds h2] with u hu
    exact (if_neg (not_lt.mpr hu.1.le)).symm

theorem WL.onB (h : D.WL M a p f) (hM : 1 ≤ M) (j : ℤ) : D.IsLift (Bs M j) (D.qe p) (glu (D := D) M a f j) :=
  ⟨fun w hw => (h.toWeb.glu_an hM j hw).continuousAt.continuousWithinAt, fun w hw => by
    have := h.lift w (Or.inl (ne_of_lt hw.2))
    simp only [glu]; split_ifs
    · exact this
    · rw [P_act]; exact this⟩

/-- the limits at the centre -/
theorem WL.left (h : D.WL M a p f) (hM : 1 ≤ M) : ∃ Y : ℤ → σ → ℂ, (∀ j, D.P (Y j) = p) ∧
    (∀ j, Tendsto f (le (st M j) (st M (j + 1))) (𝓝 (Y j))) ∧ (∀ j, Y (j - 1) = D.act (a j) (Y j)) ∧ (∀ j, Y (j + M) = D.act D.c (Y j)) := by
  have h1 : ∀ j, ∃ y, D.P y = p ∧ Tendsto f (le (st M j) (st M (j + 1))) (𝓝 y) := fun j =>
    lift_limit' (le_basis _ _) (fun r => ((strip_convex _ _).inter (left_convex r)).isPreconnected) (fun r => le_ne (st_lt hM (lt_add_one j)) r)
      (qe_lim p _ _) fun r _ => (h.onA hM j).mono Set.inter_subset_left
  choose Y hY1 hY2 using h1
  refine ⟨Y, hY1, hY2, fun j => ?_, fun j => ?_⟩
  · have hlt : st M (j - 1) < st M (j + 1) := st_lt hM (by omega)
    obtain ⟨y, -, hy⟩ := lift_limit' (le_basis (st M (j - 1)) (st M (j + 1))) (fun r => ((strip_convex _ _).inter (left_convex r)).isPreconnected) (fun r => le_ne hlt r)
      (qe_lim (D := D) p _ _) fun r hr => (h.onB hM j).mono fun u hu => ⟨hu.1, lt_trans (show u.re < r from hu.2) hr⟩
    have e1 : Y (j - 1) = y := by
      haveI := le_neBot (st_lt hM (lt_add_one (j - 1)))
      refine tendsto_nhds_unique (hY2 (j - 1)) ((hy.mono_left (le_mono le_rfl (st_lt hM (by omega)).le)).congr' ?_)
      filter_upwards [(le_basis _ _).mem_of_mem (show (-1 : ℝ) < 0 by norm_num)] with u hu
      have : u.im < st M j := by have := hu.1.2; rwa [sub_add_cancel] at this
      exact if_pos this
    have e2 : D.act (a j) (Y j) = y := by
      haveI := le_neBot (st_lt hM (lt_add_one j))
      refine tendsto_nhds_unique (((D.act (a j)).continuous_of_finiteDimensional.tendsto _).comp (hY2 j)) ((hy.mono_left (le_mono (st_lt hM (by omega)).le le_rfl)).congr' ?_)
      filter_upwards [(le_basis _ _).mem_of_mem (show (-1 : ℝ) < 0 by norm_num)] with u hu
      exact if_neg (not_lt.mpr hu.1.1.le)
    rw [e1, e2]
  · haveI := le_neBot (st_lt hM (lt_add_one j))
    have h2 : Tendsto (fun w : ℂ => w + 2 * Real.pi * Complex.I) (le (st M j) (st M (j + 1))) (le (st M (j + M)) (st M (j + M + 1))) := by
      rw [(le_basis _ _).tendsto_iff (le_basis _ _)]
      intro r hr
      refine ⟨r, hr, fun w hw => ⟨⟨?_, ?_⟩, ?_⟩⟩
      · rw [(im_shift w).1, st_add hM]; linarith [hw.1.1]
      · rw [(im_shift w).1, show j + (M : ℤ) + 1 = j + 1 + M by ring, st_add hM]; linarith [hw.1.2]
      · rw [Set.mem_ofPred_eq, (im_shift w).2]; exact hw.2
    refine tendsto_nhds_unique ((hY2 (j + M)).comp h2) ((((D.act D.c).continuous_of_finiteDimensional.tendsto _).comp (hY2 j)).congr fun w => ?_)
    exact (h.per w).symm

/-- at a root of unity the jump fixes a point over the root -/
theorem WL.sing (h : D.WL M a p f) (hM : 1 ≤ M) (j : ℤ) : ∃ y, D.P y = D.qe p ⟨0, st M j⟩ ∧ D.act (a j) y = y := by
  set w0 : ℂ := ⟨0, st M j⟩
  have hqc : ContinuousAt (D.qe p) w0 := (qe_diff p).continuous.continuousAt
  have hl : st M (j - 1) < st M j := st_lt hM (by omega)
  have hu : st M j < st M (j + 1) := st_lt hM (by omega)
  have tw : ∀ (s1 s2 : ℝ) (A : Set ℂ), (∀ᶠ e : ℝ in 𝓝[>] 0, (⟨e * s1, st M j + e * s2⟩ : ℂ) ∈ A) →
      Tendsto (fun e : ℝ => (⟨e * s1, st M j + e * s2⟩ : ℂ)) (𝓝[>] 0) (𝓝[A] w0) := by
    intro s1 s2 A hA
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hA⟩
    have h2 : (fun e : ℝ => (⟨e * s1, st M j + e * s2⟩ : ℂ)) = fun e : ℝ => ((e * s1 : ℝ) : ℂ) + ((st M j + e * s2 : ℝ) : ℂ) * Complex.I := by
      funext e; exact (Complex.mk_eq_add_mul_I _ _)
    have h3 : Continuous (fun e : ℝ => (⟨e * s1, st M j + e * s2⟩ : ℂ)) := by rw [h2]; fun_prop
    have h4 := (h3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [w0] using h4
  have small : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ e < st M j - st M (j - 1) ∧ e < st M (j + 1) - st M j := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hl)), mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hu))] with e h1 h2 h3
    exact ⟨h1, h2, h3⟩
  let Am := strip (st M (j - 1)) (st M (j - 1 + 1))
  let Ap := strip (st M j) (st M (j + 1))
  have hjj : st M (j - 1 + 1) = st M j := by rw [sub_add_cancel]
  have mk : ∀ (s1 s2 : ℝ) (A : Set ℂ), (∀ e : ℝ, 0 < e → e < st M j - st M (j - 1) → e < st M (j + 1) - st M j → (⟨e * s1, st M j + e * s2⟩ : ℂ) ∈ A) →
      Tendsto (fun e : ℝ => (⟨e * s1, st M j + e * s2⟩ : ℂ)) (𝓝[>] 0) (𝓝[A] w0) := fun s1 s2 A hA =>
    tw s1 s2 A (by filter_upwards [small] with e he using hA e he.1 he.2.1 he.2.2)
  have t1 := mk 1 (-1) (Am ∩ {u | 0 < u.re}) (fun e h1 h2 h3 => ⟨⟨by change _ < st M j + e * (-1); linarith, by rw [hjj]; change st M j + e * (-1) < _; linarith⟩, by change 0 < e * 1; linarith⟩)
  have t2 := mk 1 1 (Ap ∩ {u | 0 < u.re}) (fun e h1 h2 h3 => ⟨⟨by change _ < st M j + e * 1; linarith, by change st M j + e * 1 < _; linarith⟩, by change 0 < e * 1; linarith⟩)
  have t3 := mk (-1) (-1) (Am ∩ Bs M j) (fun e h1 h2 h3 => ⟨⟨by change _ < st M j + e * (-1); linarith, by rw [hjj]; change st M j + e * (-1) < _; linarith⟩,
    ⟨by change _ < st M j + e * (-1); linarith, by change st M j + e * (-1) < _; linarith⟩, by change e * (-1) < 0; linarith⟩)
  have t4 := mk (-1) 1 (Ap ∩ Bs M j) (fun e h1 h2 h3 => ⟨⟨by change _ < st M j + e * 1; linarith, by change st M j + e * 1 < _; linarith⟩,
    ⟨by change _ < st M j + e * 1; linarith, by change st M j + e * 1 < _; linarith⟩, by change e * (-1) < 0; linarith⟩)
  have cl : ∀ {A : Set ℂ} {g : ℝ → ℂ}, Tendsto g (𝓝[>] 0) (𝓝[A] w0) → w0 ∈ closure A := fun h => mem_closure_iff_nhdsWithin_neBot.mpr h.neBot
  have mo : ∀ {A B : Set ℂ} {g : ℝ → ℂ}, Tendsto g (𝓝[>] 0) (𝓝[A] w0) → A ⊆ B → Tendsto g (𝓝[>] 0) (𝓝[B] w0) := fun h hs => h.mono_right (nhdsWithin_mono _ hs)
  have ev : ∀ {A : Set ℂ} {g : ℝ → ℂ}, Tendsto g (𝓝[>] 0) (𝓝[A] w0) → ∀ᶠ e in 𝓝[>] 0, g e ∈ A := fun h => (tendsto_nhdsWithin_iff.mp h).2
  obtain ⟨yh, hyh, th⟩ := D.lift_limit (right_convex 0) hqc (cl (mo t1 Set.inter_subset_right)) h.onH
  obtain ⟨ym, -, tm⟩ := D.lift_limit (strip_convex _ _) hqc (cl (mo t1 Set.inter_subset_left)) (h.onA hM (j - 1))
  obtain ⟨yp, -, tp⟩ := D.lift_limit (strip_convex _ _) hqc (cl (mo t2 Set.inter_subset_left)) (h.onA hM j)
  obtain ⟨yb, -, tb⟩ := D.lift_limit ((strip_convex _ _).inter (left_convex 0)) hqc (cl (mo t3 Set.inter_subset_right)) (h.onB hM j)
  have e1 : ym = yh := tendsto_nhds_unique (tm.comp (mo t1 Set.inter_subset_left)) (th.comp (mo t1 Set.inter_subset_right))
  have e2 : yp = yh := tendsto_nhds_unique (tp.comp (mo t2 Set.inter_subset_left)) (th.comp (mo t2 Set.inter_subset_right))
  have e3 : ym = yb := tendsto_nhds_unique (tm.comp (mo t3 Set.inter_subset_left)) ((tb.comp (mo t3 Set.inter_subset_right)).congr' (by
    filter_upwards [ev t3] with e he
    have : ((⟨e * (-1), st M j + e * (-1)⟩ : ℂ)).im < st M j := by have := he.1.2; rwa [hjj] at this
    exact if_pos this))
  have e4 : D.act (a j) yp = yb := tendsto_nhds_unique (((D.act (a j)).continuous_of_finiteDimensional.tendsto _).comp (tp.comp (mo t4 Set.inter_subset_left)))
    ((tb.comp (mo t4 Set.inter_subset_right)).congr' (by
    filter_upwards [ev t4] with e he
    exact if_neg (not_lt.mpr he.1.1.le)))
  exact ⟨yh, hyh, by rw [← e2, e4, ← e3, e1, e2]⟩

/-- the label of a point is unique -/
theorem WL.uniq {a' : ℤ → W} {f' : ℂ → σ → ℂ} (h : D.WL M a p f) (h' : D.WL M a' p f') (hM : 1 ≤ M) (hp : D.Rts M p) :
    a = a' ∧ (∀ j, ∀ w ∈ strip (st M j) (st M (j + 1)), f w = f' w) := by
  have hHQ : ∀ u ∈ {u : ℂ | 0 < u.re}, D.qe p u ∈ D.Q := fun u hu => qe_Q hM hp (Or.inl (ne_of_gt hu))
  obtain ⟨g, hg⟩ := D.lift_unique (right_convex 0).isPreconnected ⟨1, by change (0 : ℝ) < (1 : ℂ).re; simp⟩ hHQ h.onH h'.onH
  have hg1 : g = 1 := by
    refine D.v1_reg g ?_
    have h1 : Tendsto (fun w : ℂ => (f' w - Complex.exp (w / D.h) • D.v1) - D.act g (f w - Complex.exp (w / D.h) • D.v1)) (comap Complex.re atTop) (𝓝 (0 - D.act g 0)) :=
      h'.asym.sub (((D.act g).continuous_of_finiteDimensional.tendsto _).comp h.asym)
    rw [map_zero, sub_zero] at h1
    have h2 : Tendsto (fun x : ℝ => ((x : ℝ) : ℂ)) atTop (comap Complex.re atTop) := by
      rw [tendsto_comap_iff]; exact tendsto_id.congr fun x => (Complex.ofReal_re x).symm
    have h3 := h1.comp h2
    have h4 : Tendsto (fun x : ℝ => D.act g D.v1 - D.v1) atTop (𝓝 ((0 : ℂ) • 0)) := by
      have h5 : Tendsto (fun x : ℝ => Complex.exp (-((x : ℂ) / D.h))) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hh : (0 : ℝ) < D.h := by exact_mod_cast D.h_pos
        have : (fun x : ℝ => ‖Complex.exp (-((x : ℂ) / D.h))‖) = fun x : ℝ => Real.exp (-(x / D.h)) := by
          funext x; rw [Complex.norm_exp]; congr 1
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_div, ← Complex.ofReal_neg, Complex.ofReal_re]
        rw [this]
        exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const hh)
      refine (h5.smul h3).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      simp only [Function.comp]
      rw [hg x (by change 0 < ((x : ℝ) : ℂ).re; rwa [Complex.ofReal_re]), map_sub, sub_sub_sub_cancel_left, map_smul, ← smul_sub, smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul]
    rw [smul_zero] at h4
    exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h4)
  have hH : ∀ u : ℂ, 0 < u.re → f u = f' u := fun u hu => by rw [hg u hu, hg1, act_one]
  have hmid : ∀ j, st M j < (st M j + st M (j + 1)) / 2 ∧ (st M j + st M (j + 1)) / 2 < st M (j + 1) := fun j => by
    have := st_lt hM (lt_add_one j); constructor <;> linarith
  have hA : ∀ j, ∀ w ∈ strip (st M j) (st M (j + 1)), f w = f' w := fun j =>
    lift_eq (strip_convex _ _).isPreconnected (fun u hu => qe_Q hM hp (Or.inr (strip_ne hM hu))) (h.onA hM j) (h'.onA hM j)
      (u0 := ⟨1, (st M j + st M (j + 1)) / 2⟩) (hmid j) (hH _ (by change (0 : ℝ) < 1; norm_num))
  refine ⟨funext fun j => ?_, hA⟩
  let lo : ℂ := ⟨-1, (st M (j - 1) + st M (j - 1 + 1)) / 2⟩
  let up : ℂ := ⟨-1, (st M j + st M (j + 1)) / 2⟩
  have hlo : lo ∈ strip (st M (j - 1)) (st M (j - 1 + 1)) := hmid (j - 1)
  have hup : up ∈ strip (st M j) (st M (j + 1)) := hmid j
  have hneg : (-1 : ℝ) < 0 := by norm_num
  have hlo' : lo.im < st M j := by have := hlo.2; rwa [sub_add_cancel] at this
  have hup' : ¬ up.im < st M j := not_lt.mpr hup.1.le
  have hloB : lo ∈ Bs M j := ⟨⟨hlo.1, hlo'.trans (st_lt hM (by omega))⟩, hneg⟩
  have hupB : up ∈ Bs M j := ⟨⟨(st_lt hM (by omega)).trans hup.1, hup.2⟩, hneg⟩
  have hBQ : ∀ u ∈ Bs M j, D.qe p u ∈ D.Q := fun u hu => qe_Q hM hp (Or.inl (ne_of_lt hu.2))
  have h1 := lift_eq ((strip_convex _ _).inter (left_convex 0)).isPreconnected hBQ (h.onB hM j) (h'.onB hM j) hloB (by
    simp only [glu]; rw [if_pos hlo', if_pos hlo', hA _ lo hlo]) up hupB
  simp only [glu] at h1
  rw [if_neg hup', if_neg hup', hA _ up hup] at h1
  exact D.act_unique (hBQ up hupB) ((h'.onA hM j).2 up hup) h1

variable (D)

noncomputable def cod (w : W) : ℕ := Fintype.card σ - finrank ℂ (D.fixS w)

theorem fix_le (w : W) : finrank ℂ (D.fixS w) ≤ Fintype.card σ := by
  have := Submodule.finrank_le (D.fixS w); rwa [finrank_fintype_fun_eq_card] at this

theorem cod_mul (g h : W) : D.cod (g * h) ≤ D.cod g + D.cod h := by
  have h1 : D.fixS g ⊓ D.fixS h ≤ D.fixS (g * h) := by
    rintro x ⟨hx1, hx2⟩
    rw [mem_fixS, act_mul, D.mem_fixS.mp hx2, D.mem_fixS.mp hx1]
  have h2 := Submodule.finrank_mono h1
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (D.fixS g) (D.fixS h)
  have h4 := Submodule.finrank_le (D.fixS g ⊔ D.fixS h)
  rw [finrank_fintype_fun_eq_card] at h4
  have := D.fix_le g; have := D.fix_le h
  unfold cod; omega

theorem fixS_inv (g : W) : D.fixS g⁻¹ = D.fixS g := by
  ext x; rw [mem_fixS, mem_fixS]
  constructor <;> intro h
  · conv_lhs => rw [← h]
    exact D.act_act_inv g x
  · conv_lhs => rw [← h]
    exact D.act_inv_act g x

theorem cod_inv (g : W) : D.cod g⁻¹ = D.cod g := by rw [cod, fixS_inv]; rfl

theorem cod_one : D.cod 1 = 0 := by
  have : D.fixS 1 = ⊤ := by rw [eq_top_iff]; intro x _; rw [mem_fixS, act_one]
  rw [cod, this, finrank_top, finrank_fintype_fun_eq_card, Nat.sub_self]

theorem cod_c : D.cod D.c = Fintype.card σ := by
  have : D.fixS D.c = ⊥ := by rw [eq_bot_iff]; intro x hx; exact D.c_fix x (D.mem_fixS.mp hx)
  rw [cod, this, finrank_bot, Nat.sub_zero]

def pr (a : ℤ → W) : ℕ → W
  | 0 => 1
  | k + 1 => pr a k * a (k + 1)

theorem cod_pr (a : ℤ → W) (k : ℕ) : D.cod (pr a k) ≤ ∑ i ∈ Finset.range k, D.cod (a (i + 1)) := by
  induction k with
  | zero => simp [pr, cod_one]
  | succ k ih => rw [Finset.sum_range_succ]; exact (D.cod_mul _ _).trans (Nat.add_le_add_right ih _)

theorem K_sum_le (z : σ → ℂ) (T : Finset ℂ) : ∑ s ∈ T, finrank ℂ (D.K z s) ≤ Fintype.card σ := by
  classical
  have hind : iSupIndep (fun s : T => D.K z s) := (D.K_indep z).comp Subtype.coe_injective
  have h1 := hind.dfinsupp_lsum_injective
  have h2 := LinearMap.finrank_range_of_inj h1
  have h3 : finrank ℂ (Π₀ s : T, D.K z s) = ∑ s : T, finrank ℂ (D.K z s) := finrank_directSum (R := ℂ) (fun s : T => D.K z s)
  rw [h3, Finset.sum_coe_sort T fun s => finrank ℂ (D.K z s)] at h2
  rw [← h2]
  exact (Submodule.finrank_le _).trans (by rw [finrank_fintype_fun_eq_card])

theorem K_finrank {z y : σ → ℂ} {s : ℂ} (hy : D.P y = z - s • D.e) : finrank ℂ (D.K z s) = Fintype.card σ - finrank ℂ (D.Fx y) := by
  rw [K_eq, ← hy, finrank_ker, r]

variable {D}

/-- the label is a reduced factorization, and the fixed space of `x` is the fixed space of the stabilizer of the centre -/
theorem WL.len (h : D.WL M a p f) (hM : 1 ≤ M) {Y : ℤ → σ → ℂ} (hP : ∀ j, D.P (Y j) = p) (hY : ∀ j, Y (j - 1) = D.act (a j) (Y j))
    (hYM : ∀ j, Y (j + M) = D.act D.c (Y j)) :
    D.act (pr a M * D.c) (Y 0) = Y 0 ∧ D.fixS (pr a M * D.c) = D.Fx (Y 0) ∧
    D.cod (pr a M * D.c) + ∑ i ∈ Finset.range M, D.cod (a (i + 1)) = Fintype.card σ := by
  classical
  have h0 : ∀ k : ℕ, D.act (pr a k) (Y k) = Y 0 := by
    intro k
    induction k with
    | zero => rw [pr, act_one]; rfl
    | succ k ih =>
      have := hY (k + 1)
      rw [add_sub_cancel_right] at this
      rw [pr, act_mul]; push_cast; rw [← this, ih]
  have hx : D.act (pr a M * D.c) (Y 0) = Y 0 := by
    have := hYM 0
    rw [zero_add] at this
    rw [act_mul, ← this, h0]
  have hle : D.Fx (Y 0) ≤ D.fixS (pr a M * D.c) := fun u hu => D.mem_fixS.mpr (hu _ hx)
  have hFle : ∀ y, finrank ℂ (D.Fx y) ≤ Fintype.card σ := fun y => by
    have := Submodule.finrank_le (D.Fx y); rwa [finrank_fintype_fun_eq_card] at this
  have hK0 : D.cod (pr a M * D.c) ≤ finrank ℂ (D.K p 0) := by
    rw [D.K_finrank (y := Y 0) (by rw [hP, zero_smul, sub_zero]), cod]
    have := Submodule.finrank_mono hle; omega
  let ω : ℕ → ℂ := fun i => Complex.exp (⟨0, st M ((i : ℤ) + 1)⟩ : ℂ)
  have hKj : ∀ i : ℕ, D.cod (a ((i : ℤ) + 1)) ≤ finrank ℂ (D.K p (ω i)) := by
    intro i
    obtain ⟨y, hy1, hy2⟩ := h.sing hM ((i : ℤ) + 1)
    rw [D.K_finrank (y := y) hy1, cod]
    have : D.Fx y ≤ D.fixS (a ((i : ℤ) + 1)) := fun u hu => D.mem_fixS.mpr (hu _ hy2)
    have := Submodule.finrank_mono this; omega
  have hinj : Set.InjOn ω (Finset.range M : Set ℕ) := by
    intro i hi i' hi' he
    rw [Finset.coe_range, Set.mem_Iio] at hi hi'
    simp only [ω] at he
    rw [Complex.exp_eq_exp_iff_exists_int] at he
    obtain ⟨n, hn⟩ := he
    have e2 := congrArg Complex.im hn
    simp at e2
    have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    have hpi := Real.pi_pos
    unfold st at e2
    push_cast at e2
    have e3 : (i : ℝ) = i' + n * M := by
      field_simp at e2
      linarith
    have e4 : (i : ℤ) = i' + n * M := by exact_mod_cast e3
    have : n = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hh | hh
      · have : n * M ≤ -1 * M := Int.mul_le_mul_of_nonneg_right (by omega) (by omega); omega
      · have : 1 * (M : ℤ) ≤ n * M := Int.mul_le_mul_of_nonneg_right (by omega) (by omega); omega
    rw [this] at e4; omega
  have h0n : (0 : ℂ) ∉ (Finset.range M).image ω := by
    intro h; obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h; exact Complex.exp_ne_zero _ hi
  have hsum := D.K_sum_le p (insert 0 ((Finset.range M).image ω))
  rw [Finset.sum_insert h0n, Finset.sum_image hinj] at hsum
  have h1 : Fintype.card σ ≤ D.cod (pr a M * D.c) + ∑ i ∈ Finset.range M, D.cod (a (i + 1)) := by
    have e : D.c = (pr a M)⁻¹ * (pr a M * D.c) := by group
    have := D.cod_mul (pr a M)⁻¹ (pr a M * D.c)
    rw [← e, cod_c, cod_inv] at this
    have := D.cod_pr a M; omega
  have h2 : ∑ i ∈ Finset.range M, D.cod (a (i + 1)) ≤ ∑ i ∈ Finset.range M, finrank ℂ (D.K p (ω i)) := Finset.sum_le_sum fun i _ => hKj i
  refine ⟨hx, ?_, by omega⟩
  have h3 : D.cod (pr a M * D.c) = finrank ℂ (D.K p 0) := by omega
  rw [D.K_finrank (y := Y 0) (by rw [hP, zero_smul, sub_zero]), cod] at h3
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have := hFle (Y 0); have := D.fix_le (pr a M * D.c); omega

end Dat

end NCL

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder

namespace NCL

theorem st_exp {M : ℕ} (hM : 1 ≤ M) (j : ℤ) : Complex.exp (⟨0, Dat.st M j⟩ : ℂ) ^ M = 1 := by
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨j, ?_⟩
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  apply Complex.ext
  · simp
  · simp [Dat.st]; field_simp

theorem ns_iff {M : ℕ} (hM : 1 ≤ M) (w : ℂ) : (w.re ≠ 0 ∨ ∀ j, w.im ≠ Dat.st M j) ↔ Complex.exp w ^ M ≠ 1 := by
  constructor
  · intro hw h1
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    have e1 := congrArg Complex.re hn
    have e2 := congrArg Complex.im hn
    simp at e1 e2
    rcases hw with h | h
    · exact h (e1.resolve_left (by omega))
    · refine h n ?_
      unfold Dat.st; rw [eq_div_iff hM0]; linear_combination e2
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨h1, j, h2⟩ := hc
    exact h (by rw [show w = ⟨0, Dat.st M j⟩ from Complex.ext h1 h2]; exact st_exp hM j)

theorem per_int {E : Type} {G : ℂ → E} (hp : ∀ w, G (w + 2 * Real.pi * Complex.I) = G w) (k : ℤ) (w : ℂ) : G (w + k * (2 * Real.pi * Complex.I)) = G w := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [← ih, ← hp (w + (k : ℤ) * _)]; congr 1; push_cast; ring
  | pred k ih => rw [← ih, ← hp (w + ((-k - 1 : ℤ) : ℂ) * _)]; congr 1; push_cast; ring

theorem per_exp {E : Type} {G : ℂ → E} (hp : ∀ w, G (w + 2 * Real.pi * Complex.I) = G w) {w w' : ℂ} (h : Complex.exp w = Complex.exp w') : G w = G w' := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  rw [hn, per_int hp]

/-- local logarithm -/
noncomputable def ll (z0 z : ℂ) : ℂ := Complex.log (z / z0) + Complex.log z0

theorem ll_self {z0 : ℂ} (h : z0 ≠ 0) : ll z0 z0 = Complex.log z0 := by simp [ll, div_self h]

theorem ll_exp {z0 z : ℂ} (h : z0 ≠ 0) (hz : z ≠ 0) : Complex.exp (ll z0 z) = z := by
  rw [ll, Complex.exp_add, Complex.exp_log (div_ne_zero hz h), Complex.exp_log h, div_mul_cancel₀ _ h]

theorem ll_an {z0 : ℂ} (h : z0 ≠ 0) : AnalyticAt ℂ (ll z0) z0 := by
  unfold ll
  refine AnalyticAt.add (AnalyticAt.clog (by fun_prop) ?_) analyticAt_const
  rw [div_self h]; exact Complex.one_mem_slitPlane

theorem desc {M : ℕ} (hM : 1 ≤ M) {G : ℂ → ℂ} (hd : ∀ w : ℂ, Complex.exp w ^ M ≠ 1 → DifferentiableAt ℂ G w)
    (hp : ∀ w, G (w + 2 * Real.pi * Complex.I) = G w)
    (hb : ∀ z0 : ℂ, (z0 = 0 ∨ z0 ^ M = 1) → ∃ C, ∀ᶠ z in 𝓝[≠] z0, ∀ w, Complex.exp w = z → ‖G w‖ ≤ C) :
    ∃ Φ : ℂ → ℂ, Differentiable ℂ Φ ∧ ∀ w : ℂ, Complex.exp w ^ M ≠ 1 → Φ (Complex.exp w) = G w := by
  classical
  let φ : ℂ → ℂ := fun z => G (Complex.log z)
  have hφ : ∀ w, φ (Complex.exp w) = G w := fun w => per_exp hp (Complex.exp_log (Complex.exp_ne_zero w))
  have hφd : ∀ z0 : ℂ, z0 ≠ 0 → z0 ^ M ≠ 1 → DifferentiableAt ℂ φ z0 := by
    intro z0 h0 h1
    have h2 : DifferentiableAt ℂ (fun z => G (ll z0 z)) z0 := by
      refine DifferentiableAt.comp z0 ?_ (ll_an h0).differentiableAt
      rw [ll_self h0]; exact hd _ (by rwa [Complex.exp_log h0])
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds h0] with z hz
    change G _ = G _
    exact per_exp hp (by rw [Complex.exp_log hz, ll_exp h0 hz])
  let S : Set ℂ := {z | z = 0 ∨ z ^ M = 1}
  have hS : S.Finite := by
    rw [show S = {0} ∪ {z : ℂ | z ^ M = 1} from by ext z; simp [S]]
    refine (Set.finite_singleton (0 : ℂ)).union ?_
    have : {z : ℂ | z ^ M = 1} ⊆ ((Polynomial.nthRoots M (1 : ℂ)).toFinset : Set ℂ) := fun z hz => by
      simp [Polynomial.mem_nthRoots (by omega : 0 < M)]; exact hz
    exact (Finset.finite_toSet _).subset this
  let Φ : ℂ → ℂ := fun z => limUnder (𝓝[≠] z) φ
  have hΦ : ∀ z ∉ S, Φ z = φ z := by
    intro z hz
    have hz' : z ≠ 0 ∧ z ^ M ≠ 1 := not_or.mp hz
    exact ((hφd z hz'.1 hz'.2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  refine ⟨Φ, fun z0 => ?_, fun w hw => by rw [hΦ _ (not_or.mpr ⟨Complex.exp_ne_zero w, hw⟩), hφ]⟩
  have hfin : (S \ {z0}).Finite := hS.subset Set.diff_subset
  have hnb : (S \ {z0})ᶜ ∈ 𝓝 z0 := hfin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  by_cases hz : z0 ∈ S
  · obtain ⟨C, hC⟩ := hb z0 hz
    obtain ⟨N, hN, hN'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hC
    have hT : N ∩ (S \ {z0})ᶜ ∈ 𝓝 z0 := inter_mem hN hnb
    have hoff : ∀ z ∈ (N ∩ (S \ {z0})ᶜ) \ {z0}, z ∉ S := fun z hz h => hz.1.2 ⟨h, hz.2⟩
    have h1 := Complex.differentiableOn_update_limUnder_of_bddAbove (f := φ) hT (fun z hz => by
      have := not_or.mp (hoff z hz); exact (hφd z this.1 this.2).differentiableWithinAt) ⟨C, by
        rintro _ ⟨z, hz, rfl⟩
        have := not_or.mp (hoff z hz)
        exact hN' ⟨hz.1.1, hz.2⟩ (Complex.log z) (Complex.exp_log this.1)⟩
    refine (h1.differentiableAt hT).congr_of_eventuallyEq ?_
    filter_upwards [hT] with z hz
    by_cases h : z = z0
    · subst h; rw [Function.update_self]
    · rw [Function.update_of_ne h]; exact hΦ z (hoff z ⟨hz, h⟩)
  · have := not_or.mp hz
    refine (hφd z0 this.1 this.2).congr_of_eventuallyEq ?_
    filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hz] with z hz using hΦ z hz

theorem log_tendsto : Tendsto Complex.log (Bornology.cobounded ℂ) (comap Complex.re atTop) := by
  rw [tendsto_comap_iff]
  have : (Complex.re ∘ Complex.log) = fun z => Real.log ‖z‖ := by funext z; exact Complex.log_re z
  rw [this]
  exact Real.tendsto_log_atTop.comp tendsto_norm_cobounded_atTop

/-- limit at infinity of a descended function -/
theorem desc_lim {M : ℕ} (hM : 1 ≤ M) {G Φ : ℂ → ℂ} (h : ∀ w : ℂ, Complex.exp w ^ M ≠ 1 → Φ (Complex.exp w) = G w) {l : Filter ℂ}
    (hG : Tendsto G (comap Complex.re atTop) l) : Tendsto Φ (Bornology.cobounded ℂ) l := by
  refine (hG.comp log_tendsto).congr' ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 1] with z hz
  have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; linarith
  have h2 := h (Complex.log z) (by
    rw [Complex.exp_log hz0]; intro h1
    have := congrArg norm h1
    rw [norm_pow, norm_one] at this
    exact absurd this (one_lt_pow₀ hz (by omega)).ne')
  rw [Complex.exp_log hz0] at h2; exact h2.symm

theorem entire_zero {Φ : ℂ → ℂ} (h : Differentiable ℂ Φ) (h0 : Tendsto Φ (Bornology.cobounded ℂ) (𝓝 0)) (z : ℂ) : Φ z = 0 := by
  rw [Metric.cobounded_eq_cocompact] at h0
  exact h.apply_eq_of_tendsto_cocompact z h0

theorem entire_affine {Φ : ℂ → ℂ} {γ : ℂ} (h : Differentiable ℂ Φ) (h0 : Tendsto (fun z => z⁻¹ * Φ z) (Bornology.cobounded ℂ) (𝓝 γ)) (z : ℂ) :
    Φ z = Φ 0 + γ * z := by
  have h1 : Differentiable ℂ (dslope Φ 0) := by
    rw [← differentiableOn_univ, Complex.differentiableOn_dslope univ_mem, differentiableOn_univ]; exact h
  have h2 : Tendsto (dslope Φ 0) (Bornology.cobounded ℂ) (𝓝 γ) := by
    have h3 : Tendsto (fun z : ℂ => z⁻¹ * Φ z - z⁻¹ * Φ 0) (Bornology.cobounded ℂ) (𝓝 (γ - 0 * Φ 0)) := h0.sub (tendsto_inv₀_cobounded.mul_const _)
    rw [zero_mul, sub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 1] with z hz
    have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; linarith
    rw [dslope_of_ne _ hz0, slope_def_field, sub_zero]; field_simp
  rw [Metric.cobounded_eq_cocompact] at h2
  have h3 := h1.apply_eq_of_tendsto_cocompact z h2
  by_cases hz : z = 0
  · subst hz; simp
  · rw [dslope_of_ne _ hz, slope_def_field, sub_zero, div_eq_iff hz] at h3
    linear_combination h3

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace Dat

variable {W : Type} [Group W] [Fintype W] {D : Dat σ W}

/-- an invariant of a flat section is differentiable away from the roots of unity -/
theorem Web.inv_diff {M : ℕ} (hM : 1 ≤ M) {a : ℤ → W} {f : ℂ → σ → ℂ} (h : D.Web M a f) (q : MvPolynomial σ ℂ)
    (hq : ∀ w x, eval (D.act w x) q = eval x q) (w : ℂ) (hw : Complex.exp w ^ M ≠ 1) : DifferentiableAt ℂ (fun w => eval (f w) q) w := by
  have he : ∀ x, DifferentiableAt ℂ (fun x : σ → ℂ => eval x q) x := fun x => (hasStrictFDerivAt_eval q x).hasFDerivAt.differentiableAt
  by_cases h1 : ∀ j, w.im ≠ st M j
  · exact (he _).comp w (h.an1 w h1).differentiableAt
  · push Not at h1
    obtain ⟨j, hj⟩ := h1
    have h2 : w.re ≠ 0 := ((ns_iff hM w).mpr hw).resolve_right fun h => h j hj
    rcases lt_or_gt_of_ne h2 with h3 | h3
    · refine ((he _).comp w (h.an3 j w hj h3).differentiableAt).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
      simp only [Function.comp]
      split_ifs
      · rfl
      · exact (hq _ _).symm
    · exact (he _).comp w (h.an2 w h3).differentiableAt

theorem inv_p (j : σ) : ∀ w x, eval (D.act w x) (D.p j) = eval x (D.p j) := fun w x => congrFun (D.P_act w x) j

theorem WL.bdd {M : ℕ} (hM : 1 ≤ M) {a : ℤ → W} {p : σ → ℂ} {f : ℂ → σ → ℂ} (h : D.WL M a p f) (R : ℝ) :
    ∃ C, ∀ w : ℂ, Complex.exp w ^ M ≠ 1 → ‖Complex.exp w‖ ≤ R → ‖f w‖ ≤ C := by
  have h1 := D.isProperMap_P.isCompact_preimage (isCompact_closedBall (0 : σ → ℂ) (‖p‖ + R * ‖D.e‖))
  obtain ⟨C, hC⟩ := h1.isBounded.exists_norm_le
  refine ⟨C, fun w hw hR => hC _ ?_⟩
  rw [Set.mem_preimage, h.lift w ((ns_iff hM w).mpr hw), mem_closedBall_zero_iff]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul]; gcongr

/-- Lemma 9: the label determines the point -/
theorem WL.inj {M : ℕ} (hM : 1 ≤ M) {a : ℤ → W} {p p' : σ → ℂ} {f f' : ℂ → σ → ℂ} (h : D.WL M a p f) (h' : D.WL M a p' f') : p = p' := by
  let g : ℂ → σ → ℂ := fun w => f w - f' w
  have hg : D.Web M a g := by
    refine ⟨fun w hw => (h.an1 w hw).sub (h'.an1 w hw), fun w hw => (h.an2 w hw).sub (h'.an2 w hw), fun j w h1 h2 => ?_, fun w => ?_⟩
    · refine ((h.an3 j w h1 h2).sub (h'.an3 j w h1 h2)).congr (Eventually.of_forall fun u => ?_)
      simp only [g, Pi.sub_apply]; split_ifs
      · rfl
      · rw [map_sub]
    · simp only [g]; rw [h.per, h'.per, map_sub]
  have hg0 : Tendsto g (comap Complex.re atTop) (𝓝 0) := by
    have := h.asym.sub h'.asym
    rw [sub_zero] at this
    exact this.congr fun w => by simp only [g]; abel
  have key : ∀ j, ∀ w, Complex.exp w ^ M ≠ 1 → eval (g w) (D.p j) = 0 := by
    intro j
    obtain ⟨Φ, h1, h2⟩ := desc hM (G := fun w => eval (g w) (D.p j)) (hg.inv_diff hM (D.p j) (inv_p j))
      (fun w => by beta_reduce; rw [hg.per]; exact inv_p j _ _) (by
      intro z0 _
      obtain ⟨C, hC⟩ := h.bdd hM (‖z0‖ + 1)
      obtain ⟨C', hC'⟩ := h'.bdd hM (‖z0‖ + 1)
      have hcomp := (isCompact_closedBall (0 : σ → ℂ) (C + C')).image (MvPolynomial.continuous_eval (D.p j))
      obtain ⟨C2, hC2⟩ := hcomp.isBounded.exists_norm_le
      have hS : ({z : ℂ | z ^ M = 1} \ {z0}).Finite := by
        have : {z : ℂ | z ^ M = 1} ⊆ ((Polynomial.nthRoots M (1 : ℂ)).toFinset : Set ℂ) := fun z hz => by
          simp [Polynomial.mem_nthRoots (by omega : 0 < M)]; exact hz
        exact ((Finset.finite_toSet _).subset this).subset Set.diff_subset
      refine ⟨C2, ?_⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z0 one_pos),
        mem_nhdsWithin_of_mem_nhds (hS.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)] with z hz1 hz2 hz3 w hw
      have hw1 : Complex.exp w ^ M ≠ 1 := fun h => hz3 ⟨by rw [← hw]; exact h, hz1⟩
      have hw2 : ‖Complex.exp w‖ ≤ ‖z0‖ + 1 := by
        rw [hw]; rw [Metric.mem_ball, dist_eq_norm] at hz2
        have := norm_add_le (z - z0) z0; rw [sub_add_cancel] at this; linarith
      refine hC2 _ ⟨g w, ?_, rfl⟩
      rw [mem_closedBall_zero_iff]
      exact (norm_sub_le _ _).trans (add_le_add (hC w hw1 hw2) (hC' w hw1 hw2)))
    have h3 : Tendsto Φ (Bornology.cobounded ℂ) (𝓝 0) := by
      refine desc_lim hM h2 ?_
      have h4 := ((MvPolynomial.continuous_eval (D.p j)).tendsto 0).comp hg0
      rwa [show eval 0 (D.p j) = 0 from congrFun D.P_zero j] at h4
    intro w hw
    have h5 := h2 w hw
    rw [entire_zero h1 h3] at h5; exact h5.symm
  have h1 : Complex.exp (1 : ℂ) ^ M ≠ 1 := (ns_iff hM 1).mp (Or.inl (by simp))
  have h2 : g 1 = 0 := D.P_eq_zero (funext fun j => key j 1 h1)
  have h3 := h.lift 1 (Or.inl (by simp))
  rw [sub_eq_zero.mp h2, h'.lift 1 (Or.inl (by simp))] at h3
  exact (sub_left_injective h3).symm

/-- `exp (2 pi i / (M h))` -/
noncomputable def th (D : Dat σ W) (M : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((M : ℂ) * D.h))

/-- Lemma 12: rotation of the labels -/
theorem WL.rot {M : ℕ} (hM : 1 ≤ M) {a : ℤ → W} {p : σ → ℂ} {f : ℂ → σ → ℂ} (h : D.WL M a p f) :
    D.WL M (fun j => a (j + 1)) (D.sc (D.th M)⁻¹ p) (fun w => (D.th M)⁻¹ • f (w + (st M 1 : ℝ) * Complex.I)) := by
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hh0 : (D.h : ℂ) ≠ 0 := by exact_mod_cast D.h_pos.ne'
  have hth : D.th M ≠ 0 := Complex.exp_ne_zero _
  have hst1 : ((st M 1 : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I / M := by unfold st; push_cast; ring
  have im1 : ∀ w : ℂ, (w + (st M 1 : ℝ) * Complex.I).im = w.im + st M 1 := fun w => by simp
  have re1 : ∀ w : ℂ, (w + (st M 1 : ℝ) * Complex.I).re = w.re := fun w => by simp
  have stp : ∀ j, st M (j + 1) = st M j + st M 1 := fun j => by unfold st; push_cast; ring
  have hsh : ∀ w : ℂ, AnalyticAt ℂ (fun w : ℂ => w + (st M 1 : ℝ) * Complex.I) w := fun w => by fun_prop
  have hthh : D.th M ^ D.h = Complex.exp ((st M 1 : ℝ) * Complex.I) := by
    rw [th, ← Complex.exp_nat_mul, hst1]; congr 1; field_simp
  refine ⟨⟨fun w hw => ?_, fun w hw => ?_, fun j w h1 h2 => ?_, fun w => ?_⟩, fun w hw => ?_, ?_⟩
  · have h1 := (h.an1 (w + (st M 1 : ℝ) * Complex.I) (fun j hj => hw (j - 1) (by
      have := stp (j - 1); rw [sub_add_cancel] at this; rw [im1] at hj; linarith)))
    exact AnalyticAt.const_smul (c := (D.th M)⁻¹) (AnalyticAt.comp (x := w) (f := fun w : ℂ => w + (st M 1 : ℝ) * Complex.I) h1 (hsh w))
  · have h1 := h.an2 (w + (st M 1 : ℝ) * Complex.I) (by rw [re1]; exact hw)
    exact AnalyticAt.const_smul (c := (D.th M)⁻¹) (AnalyticAt.comp (x := w) (f := fun w : ℂ => w + (st M 1 : ℝ) * Complex.I) h1 (hsh w))
  · have h3 := h.an3 (j + 1) (w + (st M 1 : ℝ) * Complex.I) (by rw [im1, stp, h1]) (by rw [re1]; exact h2)
    have h4 := (AnalyticAt.comp (x := w) (f := fun w : ℂ => w + (st M 1 : ℝ) * Complex.I) h3 (hsh w)).const_smul (c := (D.th M)⁻¹)
    refine h4.congr (Eventually.of_forall fun u => ?_)
    simp only [Pi.smul_apply, Function.comp, im1, stp, add_lt_add_iff_right]
    split_ifs
    · rfl
    · rw [map_smul]
  · beta_reduce
    rw [show w + 2 * Real.pi * Complex.I + (st M 1 : ℝ) * Complex.I = w + (st M 1 : ℝ) * Complex.I + 2 * Real.pi * Complex.I by ring, h.per, map_smul]
  · beta_reduce
    rw [P_smul, h.lift _ (by
      rw [im1, re1]
      exact hw.imp id fun h j hj => h (j - 1) (by have := stp (j - 1); rw [sub_add_cancel] at this; linarith))]
    unfold qe
    rw [sub_eq_add_neg, ← neg_smul, sc_line, sub_eq_add_neg, ← neg_smul]
    congr 2
    rw [Complex.exp_add, ← hthh, inv_pow]; field_simp
  · have h1 : Tendsto (fun w : ℂ => w + (st M 1 : ℝ) * Complex.I) (comap Complex.re atTop) (comap Complex.re atTop) := by
      rw [tendsto_comap_iff]
      exact tendsto_comap.congr fun w => (re1 w).symm
    have h2 := (h.asym.comp h1).const_smul (D.th M)⁻¹
    rw [smul_zero] at h2
    refine h2.congr fun w => ?_
    simp only [Function.comp]
    rw [smul_sub, smul_smul]; congr 2
    rw [add_div, Complex.exp_add, th, ← Complex.exp_neg, mul_comm, mul_assoc, ← Complex.exp_add]
    have : ((st M 1 : ℝ) : ℂ) * Complex.I / D.h + -(2 * Real.pi * Complex.I / (M * D.h)) = 0 := by rw [hst1]; field_simp; ring
    rw [this, Complex.exp_zero, mul_one]

end Dat

end NCL

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder

namespace NCL

variable {σ : Type} [Fintype σ] [DecidableEq σ]

noncomputable def tau (z : ℂ) : ℝ := Int.fract (Complex.arg z / (2 * Real.pi))

theorem tau_exp (s : ℝ) : tau (Complex.exp (2 * Real.pi * Complex.I * s)) = Int.fract s := by
  have hpi := Real.pi_pos
  have h1 := Complex.exp_log (Complex.exp_ne_zero (2 * Real.pi * Complex.I * s))
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h1
  have h2 := congrArg Complex.im hn
  rw [Complex.log_im] at h2
  simp at h2
  rw [tau, h2, Int.fract_eq_fract]
  refine ⟨n, ?_⟩
  field_simp; ring

theorem exp_tau {z : ℂ} (hz : ‖z‖ = 1) : Complex.exp (2 * Real.pi * Complex.I * tau z) = z := by
  have hpi := Real.pi_pos
  have h1 : z = Complex.exp (Complex.arg z * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z, hz]
    simp
  conv_rhs => rw [h1]
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-⌊Complex.arg z / (2 * Real.pi)⌋, ?_⟩
  have h2 : (tau z : ℝ) = Complex.arg z / (2 * Real.pi) - ⌊Complex.arg z / (2 * Real.pi)⌋ := rfl
  rw [h2]
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  push_cast; field_simp; ring

theorem tau_conj {z : ℂ} (hz : ‖z‖ = 1) : tau z + tau (star z) = if z = 1 then 0 else 1 := by
  have h1 : star z = Complex.exp (2 * Real.pi * Complex.I * ((-tau z : ℝ) : ℂ)) := by
    conv_lhs => rw [← exp_tau hz]
    change (starRingEnd ℂ) _ = _
    rw [← Complex.exp_conj]; congr 1; simp
    exact Or.inl (map_ofNat _ 2)
  rw [h1, tau_exp]
  have h0 : Int.fract (tau z) = tau z := Int.fract_fract _
  split_ifs with h
  · have : tau z = 0 := by rw [h]; simp [tau]
    rw [this]; simp
  · have hne : Int.fract (tau z) ≠ 0 := fun h' => h (by rw [← exp_tau hz, ← h0, h']; simp)
    rw [Int.fract_neg hne, h0]; ring

namespace Dat

variable {W : Type} [Group W] [Fintype W] (D : Dat σ W)

theorem spec (g : W) : ∃ (C : Matrix σ σ ℂ) (t : σ → ℝ), IsUnit C.det ∧ (∀ k, 0 ≤ t k ∧ t k < 1) ∧
    D.R g * C = C * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * t k)) ∧ 2 * ∑ k, t k = D.cod g := by
  classical
  set f : End ℂ (σ → ℂ) := D.act g with hf
  have hm : 0 < orderOf g := orderOf_pos g
  have hpow : ∀ k : ℕ, f ^ k = D.act (g ^ k) := by
    intro k
    induction k with
    | zero => exact LinearMap.ext fun x => by rw [pow_zero, pow_zero]; exact (D.act_one x).symm
    | succ k ih => refine LinearMap.ext fun x => ?_; rw [pow_succ, pow_succ, act_mul, ih]; rfl
  have h1 : f ^ orderOf g = 1 := by rw [hpow, pow_orderOf_eq_one]; exact LinearMap.ext fun x => D.act_one x
  have hss : f.IsSemisimple := by
    refine End.isSemisimple_of_squarefree_aeval_eq_zero (p := Polynomial.X ^ orderOf g - 1) ?_ ?_
    · exact (Polynomial.X_pow_sub_one_separable_iff.mpr (by exact_mod_cast hm.ne')).squarefree
    · simp [h1]
  have hint : DirectSum.IsInternal f.eigenspace :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top f.eigenspaces_iSupIndep hss.iSup_eigenspace_eq_top
  let b0 := hint.collectedBasis fun μ => Module.finBasis ℂ (f.eigenspace μ)
  let b : Basis σ ℂ (σ → ℂ) := b0.reindex (b0.indexEquiv (Pi.basisFun ℂ σ))
  let μ : σ → ℂ := fun k => ((b0.indexEquiv (Pi.basisFun ℂ σ)).symm k).1
  have hb : ∀ k, f (b k) = μ k • b k := fun k => by
    have : b k ∈ f.eigenspace (μ k) := by
      rw [Basis.reindex_apply]; exact hint.collectedBasis_mem _ _
    exact End.mem_eigenspace_iff.mp this
  let C : Matrix σ σ ℂ := Matrix.of fun i k => b k i
  have hC : IsUnit C.det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_cols_iff_isUnit]
    exact b.linearIndependent
  have hRC : D.R g * C = C * diagonal μ := by
    ext i k
    rw [mul_diagonal]
    have := congrFun (hb k) i
    rw [Pi.smul_apply, smul_eq_mul, mul_comm] at this
    exact this
  have hμ1 : ∀ k, ‖μ k‖ = 1 := by
    intro k
    have h2 : ∀ n : ℕ, (f ^ n) (b k) = μ k ^ n • b k := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', End.mul_apply, ih, map_smul, hb, smul_smul, pow_succ]
    have h3 := h2 (orderOf g)
    rw [h1, End.one_apply] at h3
    have h4 : (μ k ^ orderOf g - 1) • b k = 0 := by rw [sub_smul, one_smul, ← h3, sub_self]
    have h5 := (smul_eq_zero.mp h4).resolve_right (b.ne_zero k)
    exact (isOfFinOrder_iff_pow_eq_one.mpr ⟨orderOf g, hm, sub_eq_zero.mp h5⟩).norm_eq_one
  refine ⟨C, fun k => tau (μ k), hC, fun k => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_, ?_⟩
  · rw [hRC]; congr 2; funext k; exact (exp_tau (hμ1 k)).symm
  · -- conjugation symmetry
    have hcp : ∀ (C' : Matrix σ σ ℂ) (ν : σ → ℂ), IsUnit C'.det → D.R g * C' = C' * diagonal ν → (D.R g).charpoly = ∏ k, (Polynomial.X - Polynomial.C (ν k)) := by
      intro C' ν hC' h
      have : D.R g = C' * (diagonal ν * C'⁻¹) := by rw [← mul_assoc, ← h, mul_assoc, mul_nonsing_inv _ hC', mul_one]
      rw [this, Matrix.charpoly_mul_comm, mul_assoc, nonsing_inv_mul _ hC', mul_one, charpoly_diagonal]
    let C' : Matrix σ σ ℂ := (starRingEnd ℂ).mapMatrix C
    have hC' : IsUnit C'.det := by
      simp only [C']; rw [← RingHom.map_det]; exact hC.map _
    have hR' : (starRingEnd ℂ).mapMatrix (D.R g) = D.R g := by
      ext i j; simp [R]
    have h2 : D.R g * C' = C' * diagonal (fun k => star (μ k)) := by
      have := congrArg (starRingEnd ℂ).mapMatrix hRC
      rw [map_mul, map_mul, hR'] at this
      rw [this]; congr 1
      ext i j; simp [diagonal_apply]; split_ifs <;> simp
    have h3 := (hcp C μ hC hRC).symm.trans (hcp C' _ hC' h2)
    have h4 : (Finset.univ.val.map μ) = Finset.univ.val.map (fun k => star (μ k)) := by
      have hr : ∀ ν : σ → ℂ, (∏ k, (Polynomial.X - Polynomial.C (ν k))).roots = Finset.univ.val.map ν := fun ν => by
        rw [← Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map ν), Multiset.map_map]; rfl
      have := congrArg Polynomial.roots h3
      rwa [hr, hr] at this
    have h5 : ∑ k, tau (μ k) = ∑ k, tau (star (μ k)) := by
      have := congrArg (fun m : Multiset ℂ => (m.map tau).sum) h4
      simp only [Multiset.map_map] at this
      exact this
    have h6 : 2 * ∑ k, tau (μ k) = ∑ k, (if μ k = 1 then (0 : ℝ) else 1) := by
      rw [two_mul]; nth_rewrite 2 [h5]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => tau_conj (hμ1 k)
    rw [h6]
    have h7 : D.cod g = Fintype.card {k // μ k - 1 ≠ 0} := by
      have e1 : (D.R g - 1) * C = C * diagonal (fun k => μ k - 1) := by
        rw [sub_mul, one_mul, hRC]
        rw [show (diagonal fun k => μ k - 1) = diagonal μ - 1 by rw [← diagonal_one, diagonal_sub], mul_sub, mul_one]
      have e2 : (D.R g - 1).rank = Fintype.card {k // μ k - 1 ≠ 0} := by
        rw [← rank_diagonal, ← rank_mul_eq_left_of_isUnit_det C (D.R g - 1) hC, e1, rank_mul_eq_right_of_isUnit_det C _ hC]
      have e3 := LinearMap.finrank_range_add_finrank_ker (D.R g - 1).mulVecLin
      rw [finrank_fintype_fun_eq_card] at e3
      have e4 : LinearMap.ker (D.R g - 1).mulVecLin = D.fixS g := by
        ext x; rw [mem_fixS, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero]; rfl
      rw [e4] at e3
      rw [← e2, Matrix.rank, cod]; omega
    rw [h7, Fintype.card_subtype, Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : μ k = 1
    · simp [h]
    · simp [h, sub_eq_zero]

end Dat

end NCL

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder

namespace NCL

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- entrywise analytic -/
def AnM (F : ℂ → Matrix σ σ ℂ) (w : ℂ) : Prop := ∀ i k, AnalyticAt ℂ (fun u => F u i k) w

theorem AnM.mul {F G : ℂ → Matrix σ σ ℂ} {w : ℂ} (hF : AnM F w) (hG : AnM G w) : AnM (fun u => F u * G u) w := fun i k => by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun j _ => (hF i j).mul (hG j k)

theorem AnM.const (A : Matrix σ σ ℂ) (w : ℂ) : AnM (fun _ => A) w := fun _ _ => analyticAt_const

theorem AnM.congr {F G : ℂ → Matrix σ σ ℂ} {w : ℂ} (hF : AnM F w) (h : F =ᶠ[𝓝 w] G) : AnM G w := fun i k =>
  (hF i k).congr (h.mono fun u hu => congrArg (fun A : Matrix σ σ ℂ => A i k) hu)

theorem AnM.comp {F : ℂ → Matrix σ σ ℂ} {g : ℂ → ℂ} {w : ℂ} (hF : AnM F (g w)) (hg : AnalyticAt ℂ g w) : AnM (fun u => F (g u)) w := fun i k =>
  AnalyticAt.comp (g := fun u => F u i k) (hF i k) hg

theorem AnM.det {F : ℂ → Matrix σ σ ℂ} {w : ℂ} (hF : AnM F w) : AnalyticAt ℂ (fun u => (F u).det) w := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun p _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => hF _ _)

theorem AnM.adjugate {F : ℂ → Matrix σ σ ℂ} {w : ℂ} (hF : AnM F w) : AnM (fun u => (F u).adjugate) w := fun i k => by
  simp only [Matrix.adjugate_apply]
  refine AnM.det (F := fun u => (F u).updateRow k (Pi.single i 1)) fun a b => ?_
  by_cases h : a = k
  · subst h; simp only [Matrix.updateRow_self]; exact analyticAt_const
  · simp only [Matrix.updateRow_ne h]; exact hF a b

theorem AnM.inv {F : ℂ → Matrix σ σ ℂ} {w : ℂ} (hF : AnM F w) (h : IsUnit (F w).det) : AnM (fun u => (F u)⁻¹) w := fun i k => by
  simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  exact (hF.det.inv h.ne_zero).mul (hF.adjugate i k)

theorem AnM.diag {g : σ → ℂ → ℂ} {w : ℂ} (h : ∀ k, AnalyticAt ℂ (g k) w) : AnM (fun u => diagonal fun k => g k u) w := fun i k => by
  simp only [Matrix.diagonal_apply]
  split_ifs
  · exact h i
  · exact analyticAt_const

theorem an_el (t s : ℂ) {w1 w0 : ℂ} (h : w0 - w1 ∈ Complex.slitPlane) : AnalyticAt ℂ (fun u => Complex.exp (t * (Complex.log (u - w1) - s))) w0 := by
  have h1 : AnalyticAt ℂ (fun u : ℂ => Complex.log (u - w1)) w0 := AnalyticAt.clog (f := fun u : ℂ => u - w1) (by fun_prop) h
  exact AnalyticAt.cexp (f := fun u : ℂ => t * (Complex.log (u - w1) - s)) (analyticAt_const.mul (h1.sub analyticAt_const))

theorem an_eln (t s : ℂ) {w1 w0 : ℂ} (h : -(w0 - w1) ∈ Complex.slitPlane) : AnalyticAt ℂ (fun u => Complex.exp (t * (Complex.log (-(u - w1)) - s))) w0 := by
  have h1 : AnalyticAt ℂ (fun u : ℂ => Complex.log (-(u - w1))) w0 := AnalyticAt.clog (f := fun u : ℂ => -(u - w1)) (by fun_prop) h
  exact AnalyticAt.cexp (f := fun u : ℂ => t * (Complex.log (-(u - w1)) - s)) (analyticAt_const.mul (h1.sub analyticAt_const))

namespace Dat

variable {W : Type} [Group W] [Fintype W] (D : Dat σ W)

theorem R_det (g : W) : IsUnit (D.R g).det := by
  have := congrArg Matrix.det (D.R_orth g)
  rw [det_mul, det_one] at this
  exact IsUnit.of_mul_eq_one_right _ this

theorem R_det_sq (g : W) : (D.R g).det ^ 2 = 1 := by
  have := congrArg Matrix.det (D.R_orth g)
  rwa [det_mul, det_one, det_transpose, ← pow_two] at this

theorem R_R (x y : W) (A : Matrix σ σ ℂ) : D.R x * (D.R y * A) = D.R (x * y) * A := by
  rw [R_mul, Matrix.mul_assoc]

/-- the correction of the jump near `w0` -/
noncomputable def lf (M : ℕ) (a : ℤ → W) (w0 u : ℂ) : W :=
  if w0.im = st M (fl M w0.im) ∧ w0.re < 0 ∧ ¬ u.im < st M (fl M w0.im) then a (fl M w0.im) else 1

/-- a frame over the open set `U` -/
structure FrOK (M : ℕ) (a : ℤ → W) (U : Set ℂ) (F : ℂ → Matrix σ σ ℂ) : Prop where
  per : ∀ w, F (w + 2 * Real.pi * Complex.I) = D.R D.c * F w
  an : ∀ w0, Complex.exp w0 ∈ U → Complex.exp w0 ^ M ≠ 1 → AnM (fun u => D.R (lf M a w0 u) * F u) w0
  det : ∀ w, IsUnit (F w).det

variable {D} {M : ℕ} {a : ℤ → W}

theorem lf_one {w0 : ℂ} (h : w0.im ≠ st M (fl M w0.im) ∨ 0 ≤ w0.re) (u : ℂ) : lf M a w0 u = 1 := by
  refine if_neg fun h' => ?_
  rcases h with h | h
  · exact h h'.1
  · exact absurd h'.2.1 (not_lt.mpr h)

theorem fl_addM (hM : 1 ≤ M) (x : ℝ) (n : ℤ) : fl M (x + 2 * Real.pi * n) = fl M x + n * M := by
  have hpi := Real.pi_pos
  have : (M : ℝ) * (x + 2 * Real.pi * n) / (2 * Real.pi) = M * x / (2 * Real.pi) + ((n * M : ℤ) : ℝ) := by push_cast; field_simp
  rw [fl, this, Int.floor_add_intCast]; rfl

theorem st_addM (hM : 1 ≤ M) (j n : ℤ) : st M (j + n * M) = st M j + 2 * Real.pi * n := by
  have : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  unfold st; push_cast; field_simp

theorem a_addM (ha : ∀ j, a (j + M) = D.c * a j * D.c⁻¹) (j n : ℤ) : a (j + n * M) = D.c ^ n * a j * (D.c ^ n)⁻¹ := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => rw [show j + ((k : ℤ) + 1) * M = j + k * M + M by ring, ha, ih, _root_.zpow_add_one]; group
  | pred k ih =>
    have := ha (j + (-(k : ℤ) - 1) * M)
    rw [show j + (-(k : ℤ) - 1) * M + M = j + -(k : ℤ) * M by ring, ih] at this
    have h2 : a (j + (-(k : ℤ) - 1) * M) = D.c⁻¹ * (D.c ^ (-(k : ℤ)) * a j * (D.c ^ (-(k : ℤ)))⁻¹) * D.c := by rw [this]; group
    rw [h2]; group

theorem lf_shift (hM : 1 ≤ M) (ha : ∀ j, a (j + M) = D.c * a j * D.c⁻¹) (w u : ℂ) (n : ℤ) :
    lf M a (w + n * (2 * Real.pi * Complex.I)) (u + n * (2 * Real.pi * Complex.I)) = D.c ^ n * lf M a w u * (D.c ^ n)⁻¹ := by
  have e1 : ∀ w : ℂ, (w + n * (2 * Real.pi * Complex.I)).im = w.im + 2 * Real.pi * n := fun w => by simp; ring
  have e2 : (w + n * (2 * Real.pi * Complex.I)).re = w.re := by simp
  simp only [lf, e1, e2, fl_addM hM, st_addM hM, add_left_inj, add_lt_add_iff_right, a_addM ha]
  split_ifs
  · rfl
  · group

/-- extension of a frame on a strip to all translates -/
noncomputable def ex (D : Dat σ W) (α : ℝ) (Φ : ℂ → Matrix σ σ ℂ) (w : ℂ) : Matrix σ σ ℂ :=
  D.R (D.c ^ ⌊(w.im - α) / (2 * Real.pi)⌋) * Φ (w - ⌊(w.im - α) / (2 * Real.pi)⌋ * (2 * Real.pi * Complex.I))

theorem ex_fl {α β : ℝ} (hβ : β ≤ α + 2 * Real.pi) {w : ℂ} (hw : w ∈ strip α β) (n : ℤ) : ⌊((w + n * (2 * Real.pi * Complex.I)).im - α) / (2 * Real.pi)⌋ = n := by
  have hpi := Real.pi_pos
  have e1 : (w + n * (2 * Real.pi * Complex.I)).im = w.im + 2 * Real.pi * n := by simp; ring
  rw [e1, Int.floor_eq_iff, le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  have := hw.1; have := hw.2
  constructor <;> nlinarith

theorem ex_eq {α β : ℝ} (hβ : β ≤ α + 2 * Real.pi) (Φ : ℂ → Matrix σ σ ℂ) {w : ℂ} (hw : w ∈ strip α β) (n : ℤ) :
    ex D α Φ (w + n * (2 * Real.pi * Complex.I)) = D.R (D.c ^ n) * Φ w := by
  rw [ex, ex_fl hβ hw, add_sub_cancel_right]

theorem ex_eq0 {α β : ℝ} (hβ : β ≤ α + 2 * Real.pi) (Φ : ℂ → Matrix σ σ ℂ) {w : ℂ} (hw : w ∈ strip α β) : ex D α Φ w = Φ w := by
  have := ex_eq (D := D) hβ Φ hw 0
  simpa [R_one] using this

theorem ex_ok (hM : 1 ≤ M) (ha : ∀ j, a (j + M) = D.c * a j * D.c⁻¹) {α β : ℝ} (hβ : β ≤ α + 2 * Real.pi) {Φ : ℂ → Matrix σ σ ℂ}
    (h1 : ∀ w0 ∈ strip α β, Complex.exp w0 ^ M ≠ 1 → AnM (fun u => D.R (lf M a w0 u) * Φ u) w0) (h2 : ∀ w, IsUnit (Φ w).det) :
    D.FrOK M a (Complex.exp '' strip α β) (ex D α Φ) := by
  have hpi := Real.pi_pos
  refine ⟨fun w => ?_, fun w0 hw hns => ?_, fun w => ?_⟩
  · have e1 : ((w + 2 * Real.pi * Complex.I).im - α) / (2 * Real.pi) = (w.im - α) / (2 * Real.pi) + 1 := by
      rw [(im_shift w).1]; field_simp; ring
    simp only [ex]
    rw [e1, Int.floor_add_one, R_R, ← _root_.zpow_one_add, add_comm (1 : ℤ)]
    congr 2; push_cast; ring
  · obtain ⟨w', hw', he⟩ := hw
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he.symm
    subst hn
    have h3 : AnM (fun u => D.R (D.c ^ n) * (D.R (lf M a w' (u - n * (2 * Real.pi * Complex.I))) * Φ (u - n * (2 * Real.pi * Complex.I)))) (w' + n * (2 * Real.pi * Complex.I)) := by
      refine (AnM.const _ _).mul ?_
      have := h1 w' hw' (by rwa [he])
      refine AnM.comp (F := fun u => D.R (lf M a w' u) * Φ u) (g := fun u => u - n * (2 * Real.pi * Complex.I)) ?_ (by fun_prop)
      rw [add_sub_cancel_right]; exact this
    refine h3.congr ?_
    have h4 : ∀ᶠ u in 𝓝 (w' + n * (2 * Real.pi * Complex.I)), u - n * (2 * Real.pi * Complex.I) ∈ strip α β := by
      have hc : Continuous fun u : ℂ => u - n * (2 * Real.pi * Complex.I) := by fun_prop
      refine hc.continuousAt.eventually_mem ((strip_open α β).mem_nhds ?_)
      rw [add_sub_cancel_right]; exact hw'
    filter_upwards [h4] with u hu
    have h5 := ex_eq (D := D) hβ Φ hu n
    have h6 := lf_shift hM ha w' (u - n * (2 * Real.pi * Complex.I)) n
    rw [sub_add_cancel] at h5 h6
    rw [h5, h6, R_R, R_R]
    congr 2; group
  · rw [ex, det_mul]; exact (D.R_det _).mul (h2 _)

/-- the frame at a root of unity -/
noncomputable def PhE (C : Matrix σ σ ℂ) (t : σ → ℝ) (w1 : ℂ) (u : ℂ) : Matrix σ σ ℂ := C * diagonal (fun k => Complex.exp (t k * Complex.log (u - w1)))

theorem expdiag_det (C : Matrix σ σ ℂ) (hC : IsUnit C.det) (g : σ → ℂ) : IsUnit (C * diagonal (fun k => Complex.exp (g k))).det := by
  rw [det_mul, det_diagonal]
  exact hC.mul (isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun k _ => Complex.exp_ne_zero _))

theorem PhE_an (hM : 1 ≤ M) (j : ℤ) {C : Matrix σ σ ℂ} {t : σ → ℝ}
    (hs : D.R (a j)⁻¹ * C = C * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * t k))) :
    ∀ w0 ∈ strip (st M j - Real.pi / M) (st M j + Real.pi / M), Complex.exp w0 ^ M ≠ 1 →
      AnM (fun u => D.R (lf M a w0 u) * PhE C t ⟨0, st M j⟩ u) w0 := by
  intro w0 hw hns
  have hns := (ns_iff hM w0).mpr hns
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hpi := Real.pi_pos
  have stp : ∀ j, st M (j + 1) = st M j + 2 * Real.pi / M := fun j => by unfold st; push_cast; field_simp
  have hhalf : 2 * Real.pi / M = Real.pi / M + Real.pi / M := by ring
  have hpM : 0 < Real.pi / M := by positivity
  have hfl : w0.im = st M (fl M w0.im) → fl M w0.im = j := by
    intro h
    rcases lt_trichotomy (fl M w0.im) j with h' | h' | h'
    · have : st M (fl M w0.im + 1) ≤ st M j := by
        rcases eq_or_lt_of_le (Int.add_one_le_iff.mpr h') with e | e
        · rw [e]
        · exact (st_lt hM e).le
      rw [stp, ← h] at this; linarith [hw.1]
    · exact h'
    · have : st M (j + 1) ≤ st M (fl M w0.im) := by
        rcases eq_or_lt_of_le (Int.add_one_le_iff.mpr h') with e | e
        · rw [e]
        · exact (st_lt hM e).le
      rw [stp, ← h] at this; linarith [hw.2]
  have him : ∀ u : ℂ, (u - (⟨0, st M j⟩ : ℂ)).im = u.im - st M j := fun u => by simp
  have hre : ∀ u : ℂ, (u - (⟨0, st M j⟩ : ℂ)).re = u.re := fun u => by simp
  have main : (w0 - (⟨0, st M j⟩ : ℂ)) ∈ Complex.slitPlane → AnM (fun u => PhE C t ⟨0, st M j⟩ u) w0 := fun h =>
    (AnM.const _ _).mul (AnM.diag fun k => by simpa using an_el (t k) 0 h)
  by_cases h1 : w0.im = st M j
  · have h2 : w0.re ≠ 0 := hns.resolve_right fun h => h j h1
    rcases lt_or_gt_of_ne h2 with h3 | h3
    · have hj : fl M w0.im = j := (fl_iff hM _ _).mpr ⟨h1.ge, by rw [h1]; exact st_lt hM (lt_add_one j)⟩
      have h4 : AnM (fun u => C * diagonal (fun k => Complex.exp (t k * (Complex.log (-(u - (⟨0, st M j⟩ : ℂ))) - Real.pi * Complex.I)))) w0 := by
        refine (AnM.const _ _).mul (AnM.diag fun k => an_eln (t k) (Real.pi * Complex.I) ?_)
        left; rw [Complex.neg_re, hre]; linarith
      refine h4.congr ?_
      have h5 : ∀ᶠ u : ℂ in 𝓝 w0, u.re < 0 := (left_open 0).mem_nhds h3
      filter_upwards [h5] with u hu
      have hlf : lf M a w0 u = if u.im < st M j then 1 else a j := by
        rw [lf, hj]; split_ifs with a1 a2 a2
        · exact absurd a2 a1.2.2
        · rfl
        · rfl
        · exact absurd ⟨h1, h3, a2⟩ a1
      rw [hlf, PhE]
      split_ifs with h6
      · rw [R_one, one_mul]; congr 2; funext k; congr 2
        apply Complex.ext
        · simp only [Complex.log_re, Complex.sub_re, norm_neg]; simp
        · have h7 : (u - (⟨0, st M j⟩ : ℂ)).im < 0 := by rw [him]; linarith
          rw [Complex.sub_im, Complex.log_im, Complex.log_im, Complex.arg_neg_eq_arg_add_pi_of_im_neg h7]; simp
      · have h8 : D.R (a j) * C = C * diagonal (fun k => Complex.exp (-(2 * Real.pi * Complex.I * t k))) := by
          have e1 : D.R (a j) * (D.R (a j)⁻¹ * C) = C := by rw [← mul_assoc, ← R_mul, mul_inv_cancel, R_one, one_mul]
          rw [hs, ← mul_assoc] at e1
          conv_rhs => rw [← e1]
          rw [mul_assoc, diagonal_mul_diagonal]
          have : (fun k => Complex.exp (2 * Real.pi * Complex.I * t k) * Complex.exp (-(2 * Real.pi * Complex.I * t k))) = fun _ : σ => (1 : ℂ) := by
            funext k; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
          rw [this, diagonal_one, mul_one]
        rw [← mul_assoc, h8, mul_assoc, diagonal_mul_diagonal]; congr 2; funext k
        rw [← Complex.exp_add]; congr 1
        have h9 : Complex.log (u - (⟨0, st M j⟩ : ℂ)) = Complex.log (-(u - (⟨0, st M j⟩ : ℂ))) + Real.pi * Complex.I := by
          have hv : (u - (⟨0, st M j⟩ : ℂ)).re < 0 := by rw [hre]; exact hu
          have hv2 : 0 ≤ (u - (⟨0, st M j⟩ : ℂ)).im := by rw [him]; linarith
          apply Complex.ext
          · simp only [Complex.log_re, Complex.add_re, norm_neg]; simp
          · rw [Complex.add_im, Complex.log_im, Complex.log_im]
            rcases eq_or_lt_of_le hv2 with e | e
            · have hvr : (u - (⟨0, st M j⟩ : ℂ)) = (((u - (⟨0, st M j⟩ : ℂ)).re : ℝ) : ℂ) := Complex.ext (by simp) (by rw [← e]; simp)
              rw [hvr, ← Complex.ofReal_neg, Complex.arg_ofReal_of_neg hv, Complex.arg_ofReal_of_nonneg (by linarith)]; simp
            · rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos e]; simp
        rw [h9]; ring
    · have h4 := main (Or.inl (by rw [hre]; exact h3))
      refine h4.congr (Eventually.of_forall fun u => ?_)
      beta_reduce
      rw [lf_one (Or.inr h3.le), R_one, one_mul]
  · have h4 := main (Or.inr (by rw [him]; exact sub_ne_zero.mpr h1))
    refine h4.congr (Eventually.of_forall fun u => ?_)
    beta_reduce
    rw [lf_one (Or.inl fun h => h1 (by rw [hfl h] at h; exact h)), R_one, one_mul]

/-- frame at infinity -/
noncomputable def PhI (C : Matrix σ σ ℂ) (b : σ → ℝ) (u : ℂ) : Matrix σ σ ℂ := C * diagonal (fun k => Complex.exp (b k * u))

theorem PhI_ok {C : Matrix σ σ ℂ} (hC : IsUnit C.det) {b : σ → ℝ}
    (hs : D.R D.c * C = C * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * b k))) : D.FrOK M a {z | 1 < ‖z‖} (PhI C b) := by
  refine ⟨fun w => ?_, fun w0 hw _ => ?_, fun w => expdiag_det C hC _⟩
  · rw [PhI, PhI, ← Matrix.mul_assoc, hs, Matrix.mul_assoc, diagonal_mul_diagonal]; congr 2; funext k
    rw [← Complex.exp_add]; congr 1; ring
  · have h1 : 0 < w0.re := by
      have : 1 < ‖Complex.exp w0‖ := hw
      rw [Complex.norm_exp] at this; exact Real.one_lt_exp_iff.mp this
    have : AnM (fun u => PhI C b u) w0 := (AnM.const _ _).mul (AnM.diag fun k => (by fun_prop))
    refine this.congr (Eventually.of_forall fun u => ?_)
    beta_reduce
    rw [lf_one (Or.inr h1.le), R_one, one_mul]

/-- cumulated labels -/
def rn (a : ℤ → W) : ℕ → W
  | 0 => 1
  | k + 1 => rn a k * (a (-k))⁻¹

def lam (a : ℤ → W) : ℤ → W
  | Int.ofNat k => pr a k
  | Int.negSucc k => rn a (k + 1)

theorem lam_succ (a : ℤ → W) (j : ℤ) : lam a (j + 1) = lam a j * a (j + 1) := by
  cases j with
  | ofNat k => rfl
  | negSucc k =>
    have h1 : lam a (Int.negSucc k + 1) = rn a k := by
      cases k with
      | zero => rfl
      | succ k => rfl
    have h2 : Int.negSucc k + 1 = -(k : ℤ) := by rw [Int.negSucc_eq]; ring
    rw [h1, h2]; change _ = rn a k * (a (-k))⁻¹ * _; group

theorem lam_addM (ha : ∀ j, a (j + M) = D.c * a j * D.c⁻¹) (j : ℤ) : lam a (j + M) = pr a M * D.c * lam a j * D.c⁻¹ := by
  induction j using Int.induction_on with
  | zero => rw [zero_add]; change pr a M = _ * 1 * _; group
  | succ k ih => rw [show (k : ℤ) + 1 + M = k + M + 1 by ring, lam_succ, ih, lam_succ, show (k : ℤ) + M + 1 = k + 1 + M by ring, ha]; group
  | pred k ih =>
    have h1 := lam_succ a (-(k : ℤ) - 1 + M)
    have h2 := lam_succ a (-(k : ℤ) - 1)
    rw [show -(k : ℤ) - 1 + M + 1 = -k + M by ring, ih, show -(k : ℤ) + M = (-k) + M from rfl, ha] at h1
    rw [sub_add_cancel] at h2
    have h3 : lam a (-(k : ℤ) - 1 + M) = pr a M * D.c * lam a (-k) * D.c⁻¹ * (D.c * a (-k) * D.c⁻¹)⁻¹ := by rw [h1]; group
    rw [h3, h2]; group

/-- frame at the centre -/
noncomputable def Ph0 (D : Dat σ W) (M : ℕ) (a : ℤ → W) (C : Matrix σ σ ℂ) (t : σ → ℝ) (u : ℂ) : Matrix σ σ ℂ :=
  D.R (lam a (fl M u.im))⁻¹ * PhI C t u

theorem Ph0_ok (hM : 1 ≤ M) (ha : ∀ j, a (j + M) = D.c * a j * D.c⁻¹) {C : Matrix σ σ ℂ} (hC : IsUnit C.det) {t : σ → ℝ}
    (hs : D.R (pr a M * D.c) * C = C * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * t k))) :
    D.FrOK M a (Metric.ball 0 1) (Ph0 D M a C t) := by
  have hI : ∀ w : ℂ, PhI C t (w + 2 * Real.pi * Complex.I) = D.R (pr a M * D.c) * PhI C t w := fun w => by
    rw [PhI, PhI, ← Matrix.mul_assoc, hs, Matrix.mul_assoc, diagonal_mul_diagonal]; congr 2; funext k
    rw [← Complex.exp_add]; congr 1; ring
  have hIa : ∀ w0, AnM (fun u => PhI C t u) w0 := fun w0 => (AnM.const _ _).mul (AnM.diag fun k => (by fun_prop))
  refine ⟨fun w => ?_, fun w0 hw hns => ?_, fun w => ?_⟩
  · have h1 := fl_addM hM w.im 1
    rw [Int.cast_one, mul_one, one_mul] at h1
    rw [Ph0, Ph0, (im_shift w).1, h1, lam_addM ha, hI, ← mul_assoc, ← mul_assoc, ← R_mul, ← R_mul]
    congr 2; group
  · have hre : w0.re < 0 := by
      have : ‖Complex.exp w0‖ < 1 := by simpa using hw
      rw [Complex.norm_exp] at this; exact Real.exp_lt_one_iff.mp this
    have hf := (fl_iff hM w0.im _).mp rfl
    set j := fl M w0.im with hj
    by_cases h1 : w0.im = st M j
    · have h2 : ∀ᶠ u : ℂ in 𝓝 w0, u ∈ strip (st M (j - 1)) (st M (j + 1)) :=
        (strip_open _ _).mem_nhds ⟨by rw [h1]; exact st_lt hM (sub_one_lt j), hf.2⟩
      refine ((AnM.const (D.R (lam a (j - 1))⁻¹) w0).mul (hIa w0)).congr ?_
      filter_upwards [h2] with u hu
      rw [Ph0, ← mul_assoc, ← R_mul, lf, ← hj]
      congr 2
      split_ifs with h3
      · have h4 : fl M u.im = j := (fl_iff hM _ _).mpr ⟨not_lt.mp h3.2.2, hu.2⟩
        have h5 := lam_succ a (j - 1)
        rw [sub_add_cancel] at h5
        rw [h4, h5]; group
      · have h4 : u.im < st M j := by by_contra h; exact h3 ⟨h1, hre, h⟩
        rw [(fl_iff hM u.im (j - 1)).mpr ⟨hu.1.le, by rw [sub_add_cancel]; exact h4⟩, one_mul]
    · have h2 : ∀ᶠ u : ℂ in 𝓝 w0, u ∈ strip (st M j) (st M (j + 1)) :=
        (strip_open _ _).mem_nhds ⟨lt_of_le_of_ne hf.1 (Ne.symm h1), hf.2⟩
      refine ((AnM.const (D.R (lam a j)⁻¹) w0).mul (hIa w0)).congr ?_
      filter_upwards [h2] with u hu
      rw [lf_one (Or.inl h1), R_one, one_mul, Ph0, (fl_iff hM u.im j).mpr ⟨hu.1.le, hu.2⟩]
  · rw [Ph0, det_mul]; exact (D.R_det _).mul (expdiag_det C hC _)

end Dat

end NCL

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder

namespace NCL

/-- the splitting theorem for holomorphic vector bundles
on the projective line (Birkhoff 1909, 1913; Grothendieck, Amer. J. Math. 79 (1957), Theorem 2.1),
in cocycle form.  The charts are `U i` for `i ≠ i0` and `U i0 ∪ {∞}` with `U i0 = {R < |z|}`. -/
def BGSplit : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (ι : Type) (U : ι → Set ℂ) (i0 : ι) (R : ℝ) (g : ι → ι → ℂ → Matrix σ σ ℂ),
  0 < R → (∀ i, IsOpen (U i)) → (∀ z, ∃ i, z ∈ U i) → U i0 = {z | R < ‖z‖} →
  (∀ i j z, z ∈ U i → z ∈ U j → AnM (g i j) z) → (∀ i z, z ∈ U i → g i i z = 1) →
  (∀ i j k z, z ∈ U i → z ∈ U j → z ∈ U k → g i j z * g j k z = g i k z) →
  ∃ (e : σ → ℤ) (φ : ι → ℂ → Matrix σ σ ℂ) (H : ℂ → Matrix σ σ ℂ),
    (∀ i z, z ∈ U i → AnM (φ i) z ∧ IsUnit (φ i z).det) ∧ (∀ i j z, z ∈ U i → z ∈ U j → g i j z * φ j z = φ i z) ∧
    AnM H 0 ∧ IsUnit (H 0).det ∧ ∀ z ∈ U i0, φ i0 z = H z⁻¹ * diagonal (fun k => z ^ e k)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

inductive Ch (M : ℕ) | inf | zer | E (j : Fin M) | G (j : ℤ)

namespace Dat

variable {W : Type} [Group W] [Fintype W] {D : Dat σ W} {M : ℕ} {a : ℤ → W}

noncomputable def hs' (M : ℕ) (j : ℤ) : Set ℂ := strip (st M j - Real.pi / M) (st M j + Real.pi / M)

noncomputable def UU (M : ℕ) : Ch M → Set ℂ
  | .inf => {z | 1 < ‖z‖}
  | .zer => Metric.ball 0 1
  | .E j => Complex.exp '' hs' M ((j : ℕ) : ℤ)
  | .G j => Complex.exp '' strip (st M j) (st M (j + 1))

noncomputable def Frr (D : Dat σ W) (M : ℕ) (a : ℤ → W) (C0 : Matrix σ σ ℂ) (t0 : σ → ℝ) (Ce : ℕ → Matrix σ σ ℂ) (te : ℕ → σ → ℝ) (Cc : Matrix σ σ ℂ) (b : σ → ℝ) :
    Ch M → ℂ → Matrix σ σ ℂ
  | .inf => PhI Cc b
  | .zer => Ph0 D M a C0 t0
  | .E j => ex D (st M ((j : ℕ) : ℤ) - Real.pi / M) (PhE (Ce j) (te j) ⟨0, st M ((j : ℕ) : ℤ)⟩)
  | .G j => ex D (st M j) (fun _ => 1)

theorem st1 (hM : 1 ≤ M) (j : ℤ) : st M (j + 1) = st M j + 2 * Real.pi / M := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  unfold st; push_cast; field_simp

theorem piM (hM : 1 ≤ M) : 0 < Real.pi / M ∧ Real.pi / M ≤ Real.pi := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  exact ⟨div_pos Real.pi_pos (by linarith), div_le_self Real.pi_pos.le hMr⟩

theorem Frr_ok (hM : 1 ≤ M) (ha : ∀ j, a (j + M) = D.c * a j * D.c⁻¹) {C0 : Matrix σ σ ℂ} {t0 : σ → ℝ} {Ce : ℕ → Matrix σ σ ℂ} {te : ℕ → σ → ℝ} {Cc : Matrix σ σ ℂ} {b : σ → ℝ}
    (hC0 : IsUnit C0.det) (hs0 : D.R (pr a M * D.c) * C0 = C0 * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * t0 k)))
    (hCe : ∀ j, IsUnit (Ce j).det) (hse : ∀ j : ℕ, D.R (a j)⁻¹ * Ce j = Ce j * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * te j k)))
    (hCc : IsUnit Cc.det) (hsc : D.R D.c * Cc = Cc * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * b k))) (i : Ch M) :
    D.FrOK M a (UU M i) (Frr D M a C0 t0 Ce te Cc b i) := by
  obtain ⟨h1, h2⟩ := piM hM
  cases i with
  | inf => exact PhI_ok hCc hsc
  | zer => exact Ph0_ok hM ha hC0 hs0
  | E j => exact ex_ok hM ha (by linarith) (PhE_an hM _ (hse j)) (fun w => expdiag_det _ (hCe j) _)
  | G j =>
    refine ex_ok hM ha (β := st M (j + 1)) (Φ := fun _ => 1) (by rw [st1 hM, mul_div_assoc]; linarith) (fun w0 hw _ => ?_) (fun w => by simp)
    refine (AnM.const 1 w0).congr (Eventually.of_forall fun u => ?_)
    beta_reduce
    rw [lf_one (Or.inl fun h => strip_ne hM hw _ h), R_one, one_mul]

theorem UU_open (i : Ch M) : IsOpen (UU M i) := by
  cases i with
  | inf => exact isOpen_lt continuous_const continuous_norm
  | zer => exact Metric.isOpen_ball
  | E j => exact Complex.isOpenMap_exp _ (strip_open _ _)
  | G j => exact Complex.isOpenMap_exp _ (strip_open _ _)

theorem UU_cover (hM : 1 ≤ M) (z : ℂ) : ∃ i, z ∈ UU M i := by
  by_cases hz : z = 0
  · exact ⟨.zer, by subst hz; exact Metric.mem_ball_self one_pos⟩
  have hf := (fl_iff hM (Complex.log z).im _).mp rfl
  set j := fl M (Complex.log z).im
  by_cases h : (Complex.log z).im = st M j
  · have hM' : (0 : ℤ) < M := by exact_mod_cast hM
    have h0 := Int.emod_nonneg j hM'.ne'
    have h1 := Int.emod_lt_of_pos j hM'
    refine ⟨.E ⟨(j % M).toNat, by omega⟩, Complex.log z + (-(j / M) : ℤ) * (2 * Real.pi * Complex.I), ?_, ?_⟩
    · have h2 : (Complex.log z + (-(j / M) : ℤ) * (2 * Real.pi * Complex.I)).im = st M (j % M) := by
        have h3 := st_addM hM j (-(j / M))
        rw [show j + -(j / M) * M = j % M by have := Int.emod_add_mul_ediv j M; linarith] at h3
        rw [h3, ← h]; simp; ring
      have h4 := piM hM
      change _ < _ ∧ _ < _
      rw [h2]
      simp only [Int.toNat_of_nonneg h0]
      constructor <;> linarith
    · rw [Complex.exp_eq_exp_iff_exists_int.mpr ⟨_, rfl⟩, Complex.exp_log hz]
  · exact ⟨.G j, Complex.log z, ⟨lt_of_le_of_ne hf.1 (Ne.symm h), hf.2⟩, Complex.exp_log hz⟩

theorem root_ov (hM : 1 ≤ M) {z : ℂ} (hz : z ^ M = 1) {i : Ch M} (hi : z ∈ UU M i) : ∃ j : Fin M, i = .E j ∧ z = Complex.exp ⟨0, st M ((j : ℕ) : ℤ)⟩ := by
  have hn : ‖z‖ = 1 := (isOfFinOrder_iff_pow_eq_one.mpr ⟨M, hM, hz⟩).norm_eq_one
  have hpM := piM hM
  have key : ∀ w : ℂ, Complex.exp w = z → ∃ k : ℤ, w = ⟨0, st M k⟩ := by
    intro w hw
    have := (ns_iff hM w).not.mpr (by rw [hw]; exact not_not.mpr hz)
    push Not at this
    obtain ⟨h1, k, h2⟩ := this
    exact ⟨k, Complex.ext h1 h2⟩
  cases i with
  | inf => exact absurd hn (ne_of_gt hi)
  | zer => have : ‖z‖ < 1 := by simpa [UU] using hi
           exact absurd hn this.ne
  | G j =>
    obtain ⟨w, hw, he⟩ := hi
    obtain ⟨k, rfl⟩ := key w he
    exact absurd rfl (strip_ne hM hw k)
  | E j =>
    obtain ⟨w, hw, he⟩ := hi
    obtain ⟨k, rfl⟩ := key w he
    refine ⟨j, rfl, ?_⟩
    have h1 : st M ((j : ℕ) : ℤ) - Real.pi / M < st M k := hw.1
    have h2 : st M k < st M ((j : ℕ) : ℤ) + Real.pi / M := hw.2
    have hh : 2 * Real.pi / M = Real.pi / M + Real.pi / M := by ring
    have : k = ((j : ℕ) : ℤ) := by
      rcases lt_trichotomy k ((j : ℕ) : ℤ) with h | h | h
      · have h3 : st M (k + 1) ≤ st M ((j : ℕ) : ℤ) := by
          rcases eq_or_lt_of_le (Int.add_one_le_iff.mpr h) with e | e
          · rw [e]
          · exact (st_lt hM e).le
        rw [st1 hM] at h3; linarith
      · exact h
      · have h3 : st M (((j : ℕ) : ℤ) + 1) ≤ st M k := by
          rcases eq_or_lt_of_le (Int.add_one_le_iff.mpr h) with e | e
          · rw [e]
          · exact (st_lt hM e).le
        rw [st1 hM] at h3; linarith
    rw [← he, this]

theorem glue (hBG : BGSplit) (hM : 1 ≤ M) (ha : ∀ j, a (j + M) = D.c * a j * D.c⁻¹) {C0 : Matrix σ σ ℂ} {t0 : σ → ℝ} {Ce : ℕ → Matrix σ σ ℂ} {te : ℕ → σ → ℝ} {Cc : Matrix σ σ ℂ} {b : σ → ℝ}
    (hC0 : IsUnit C0.det) (hs0 : D.R (pr a M * D.c) * C0 = C0 * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * t0 k)))
    (hCe : ∀ j, IsUnit (Ce j).det) (hse : ∀ j : ℕ, D.R (a j)⁻¹ * Ce j = Ce j * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * te j k)))
    (hCc : IsUnit Cc.det) (hsc : D.R D.c * Cc = Cc * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * b k))) :
    ∃ (e : σ → ℤ) (φ0 : ℂ → Matrix σ σ ℂ) (φe : ℕ → ℂ → Matrix σ σ ℂ) (H Y : ℂ → Matrix σ σ ℂ),
      (∀ w, Y (w + 2 * Real.pi * Complex.I) = D.R D.c * Y w) ∧ (∀ w, IsUnit (Y w).det) ∧
      (∀ w0, Complex.exp w0 ^ M ≠ 1 → AnM (fun u => D.R (lf M a w0 u) * Y u) w0) ∧
      (AnM φ0 0 ∧ IsUnit (φ0 0).det ∧ ∀ w, ‖Complex.exp w‖ < 1 → Y w = Ph0 D M a C0 t0 w * φ0 (Complex.exp w)) ∧
      (∀ j < M, AnM (φe j) (Complex.exp ⟨0, st M j⟩) ∧ IsUnit (φe j (Complex.exp ⟨0, st M j⟩)).det ∧
        ∀ w ∈ hs' M j, Y w = PhE (Ce j) (te j) ⟨0, st M j⟩ w * φe j (Complex.exp w)) ∧
      AnM H 0 ∧ IsUnit (H 0).det ∧ ∀ w, 0 < w.re → Y w = PhI Cc b w * H (Complex.exp (-w)) * diagonal (fun k => Complex.exp (e k * w)) := by
  classical
  have hF := Frr_ok hM ha hC0 hs0 hCe hse hCc hsc
  set F := Frr D M a C0 t0 Ce te Cc b with hFdef
  let g : Ch M → Ch M → ℂ → Matrix σ σ ℂ := fun i j z => (F i (Complex.log z))⁻¹ * F j (Complex.log z)
  have hper : ∀ i j w, (F i (w + 2 * Real.pi * Complex.I))⁻¹ * F j (w + 2 * Real.pi * Complex.I) = (F i w)⁻¹ * F j w := by
    intro i j w
    rw [(hF i).per, (hF j).per, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (D.R D.c)⁻¹, nonsing_inv_mul _ (D.R_det _), Matrix.one_mul]
  have hg : ∀ i j w, g i j (Complex.exp w) = (F i w)⁻¹ * F j w := fun i j w =>
    per_exp (G := fun w => (F i w)⁻¹ * F j w) (hper i j) (Complex.exp_log (Complex.exp_ne_zero w))
  obtain ⟨e, φ, H, h1, h2, h3, h4, h5⟩ := hBG σ (Ch M) (UU M) .inf 1 g one_pos UU_open (UU_cover hM) rfl (by
    intro i j z hi hj
    by_cases hij : i = j
    · subst hij
      refine (AnM.const 1 z).congr (Eventually.of_forall fun u => ?_)
      exact (nonsing_inv_mul _ ((hF i).det _)).symm
    have hzM : z ^ M ≠ 1 := fun h => by
      obtain ⟨k, rfl, h'⟩ := root_ov hM h hi
      obtain ⟨k', rfl, h''⟩ := root_ov hM h hj
      apply hij
      congr 1
      have h6 := h'.symm.trans h''
      rw [Complex.exp_eq_exp_iff_exists_int] at h6
      obtain ⟨n, hn⟩ := h6
      have h7 := congrArg Complex.im hn
      have h8 := st_addM hM ((k' : ℕ) : ℤ) n
      have h9 : st M ((k : ℕ) : ℤ) = st M (((k' : ℕ) : ℤ) + n * M) := by
        rw [h8]; simp at h7; linarith
      have h10 : ((k : ℕ) : ℤ) = ((k' : ℕ) : ℤ) + n * M := by
        rcases lt_trichotomy ((k : ℕ) : ℤ) (((k' : ℕ) : ℤ) + n * M) with h | h | h
        · exact absurd h9 (st_lt hM h).ne
        · exact h
        · exact absurd h9 (st_lt hM h).ne'
      have a1 := k.2; have a2 := k'.2
      have hM' : (0 : ℤ) < M := by exact_mod_cast hM
      have h11 := congrArg (· % (M : ℤ)) h10
      simp only [Int.add_mul_emod_self_right] at h11
      rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h11
      exact Fin.ext (by omega)
    have hz0 : z ≠ 0 := by
      rintro rfl
      have nz : ∀ i : Ch M, (0 : ℂ) ∈ UU M i → i = .zer := by
        intro i hi
        cases i with
        | inf => have : (1 : ℝ) < ‖(0 : ℂ)‖ := hi
                 rw [norm_zero] at this; linarith
        | zer => rfl
        | E j => obtain ⟨w, _, hw⟩ := hi; exact absurd hw (Complex.exp_ne_zero w)
        | G j => obtain ⟨w, _, hw⟩ := hi; exact absurd hw (Complex.exp_ne_zero w)
      exact hij ((nz i hi).trans (nz j hj).symm)
    set w0 := Complex.log z with hw0
    have he : Complex.exp w0 = z := Complex.exp_log hz0
    have a1 := (hF i).an w0 (by rwa [he]) (by rwa [he])
    have a2 := (hF j).an w0 (by rwa [he]) (by rwa [he])
    have a3 : AnM (fun u => (F i u)⁻¹ * F j u) w0 := by
      refine ((a1.inv (by rw [det_mul]; exact (D.R_det _).mul ((hF i).det _))).mul a2).congr (Eventually.of_forall fun u => ?_)
      beta_reduce
      rw [Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (D.R _)⁻¹, nonsing_inv_mul _ (D.R_det _), Matrix.one_mul]
    have a4 := AnM.comp (F := fun u => (F i u)⁻¹ * F j u) (g := ll z) (w := z) (by rw [ll_self hz0]; exact a3) (ll_an hz0)
    refine a4.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hz0] with u hu
    rw [← hg, ll_exp hz0 hu]) (fun i z _ => nonsing_inv_mul _ ((hF i).det _)) (by
    intro i j k z _ _ _
    simp only [g]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (F j _), mul_nonsing_inv _ ((hF j).det _), Matrix.one_mul])
  let ch : ℂ → Ch M := fun z => (UU_cover hM z).choose
  have hch : ∀ z, z ∈ UU M (ch z) := fun z => (UU_cover hM z).choose_spec
  let Y : ℂ → Matrix σ σ ℂ := fun w => F (ch (Complex.exp w)) w * φ (ch (Complex.exp w)) (Complex.exp w)
  have hY : ∀ i w, Complex.exp w ∈ UU M i → Y w = F i w * φ i (Complex.exp w) := by
    intro i w hi
    have := h2 (ch (Complex.exp w)) i _ (hch _) hi
    simp only [Y]
    rw [← this, hg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ ((hF _).det _), Matrix.one_mul]
  have hep : ∀ w : ℂ, Complex.exp (w + 2 * Real.pi * Complex.I) = Complex.exp w := fun w => by rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  refine ⟨e, φ .zer, fun j => if h : j < M then φ (.E ⟨j, h⟩) else fun _ => 1, H, Y, fun w => ?_, fun w => ?_, fun w0 hns => ?_, ⟨?_, ?_, fun w hw => ?_⟩, fun j hj => ⟨?_, ?_, fun w hw => ?_⟩, h3, h4, fun w hw => ?_⟩
  · simp only [Y, hep]; rw [(hF _).per, Matrix.mul_assoc]
  · simp only [Y]; rw [det_mul]; exact ((hF _).det _).mul (h1 _ _ (hch _)).2
  · set i := ch (Complex.exp w0) with hi
    have hi' : Complex.exp w0 ∈ UU M i := hch _
    have a1 := ((hF i).an w0 hi' hns).mul (AnM.comp (h1 i _ hi').1 (Complex.differentiable_exp.analyticAt w0))
    refine a1.congr ?_
    filter_upwards [Complex.continuous_exp.continuousAt.eventually_mem ((UU_open i).mem_nhds hi')] with u hu
    rw [hY i u hu, Matrix.mul_assoc]
  · exact (h1 .zer 0 (Metric.mem_ball_self one_pos)).1
  · exact (h1 .zer 0 (Metric.mem_ball_self one_pos)).2
  · exact hY .zer w (by simpa [UU] using hw)
  · beta_reduce; rw [dif_pos hj]
    exact (h1 (.E ⟨j, hj⟩) _ ⟨_, ⟨by change _ < st M j; linarith [(piM hM).1], by change st M j < _; linarith [(piM hM).1]⟩, rfl⟩).1
  · beta_reduce; rw [dif_pos hj]
    exact (h1 (.E ⟨j, hj⟩) _ ⟨_, ⟨by change _ < st M j; linarith [(piM hM).1], by change st M j < _; linarith [(piM hM).1]⟩, rfl⟩).2
  · beta_reduce
    rw [dif_pos hj, hY (.E ⟨j, hj⟩) w ⟨w, hw, rfl⟩]
    congr 1
    exact ex_eq0 (by linarith [piM hM]) _ hw
  · have hw' : Complex.exp w ∈ UU M (.inf : Ch M) := by
      change 1 < ‖_‖
      rw [Complex.norm_exp]; exact Real.one_lt_exp_iff.mpr hw
    rw [hY .inf w hw', h5 _ hw', Matrix.mul_assoc, Complex.exp_neg]
    congr 3; funext k
    rw [← Complex.exp_int_mul]

end Dat

end NCL

end

section

set_option linter.unusedSectionVars false

open Metric Set Filter Topology Bornology MeasureTheory Function

open scoped ENNReal Matrix Matrix.Norms.Operator

noncomputable section

namespace NCL.Rg

open TauCeti.RiemannSurface.MeromorphicFunction

variable {m : ℕ} {ι : Type}

/-- a holomorphic frame, on the open set `O`, of the bundle with the transition matrices `g` -/
def Fra (U : ι → Set ℂ) (g : ι → ι → ℂ → Matrix (Fin m) (Fin m) ℂ) (O : Set ℂ) : Prop :=
  ∃ ψ : ι → ℂ → Matrix (Fin m) (Fin m) ℂ, (∀ i z, z ∈ U i → z ∈ O → DifferentiableAt ℂ (ψ i) z ∧ IsUnit (ψ i z)) ∧
    ∀ i j z, z ∈ U i → z ∈ U j → z ∈ O → g i j z * ψ j z = ψ i z

theorem inv_mul_u {A : Matrix (Fin m) (Fin m) ℂ} (h : IsUnit A) : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h)

theorem mul_inv_u {A : Matrix (Fin m) (Fin m) ℂ} (h : IsUnit A) : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h)

theorem inv_u {A : Matrix (Fin m) (Fin m) ℂ} (h : IsUnit A) : IsUnit A⁻¹ := Units.isUnit ⟨A⁻¹, A, inv_mul_u h, mul_inv_u h⟩

theorem inv_d {f : ℂ → Matrix (Fin m) (Fin m) ℂ} {O : Set ℂ} (hO : IsOpen O) {z : ℂ} (hz : z ∈ O) (h : ∀ w ∈ O, DifferentiableAt ℂ f w ∧ IsUnit (f w)) :
    DifferentiableAt ℂ (fun w => (f w)⁻¹) z :=
  (differentiableOn_matrix_inv (fun w hw => (h w hw).1.differentiableWithinAt) fun w hw => (h w hw).2).differentiableAt (hO.mem_nhds hz)

variable {U : ι → Set ℂ} {g : ι → ι → ℂ → Matrix (Fin m) (Fin m) ℂ}

theorem Fra.mono {O O' : Set ℂ} (h : Fra U g O) (hO : O' ⊆ O) : Fra U g O' := by
  obtain ⟨ψ, h1, h2⟩ := h
  exact ⟨ψ, fun i z hi hz => h1 i z hi (hO hz), fun i j z hi hj hz => h2 i j z hi hj (hO hz)⟩

theorem merge (hU : ∀ i, IsOpen (U i)) (hc : ∀ z, ∃ i, z ∈ U i)
    (hgu : ∀ i j z, z ∈ U i → z ∈ U j → IsUnit (g i j z)) {O O' : Set ℂ} (hO : IsOpen O) (hO' : IsOpen O') (h : Fra U g O) (h' : Fra U g O')
    {U₁ U₂ : Set ℂ} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hs1 : U₁ ⊆ O) (hs2 : U₂ ⊆ O')
    {χ : ℂ → ℝ} (hχ_diff : ContDiff ℝ 2 χ) (hχ_bound : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    (hχ_one : ∀ z ∈ U₁ \ U₂, χ =ᶠ[𝓝 z] 1) (hχ_zero : ∀ z ∈ U₂ \ U₁, χ =ᶠ[𝓝 z] 0)
    {Md R : ℝ} (hMd : 0 ≤ Md) (hR : 0 < R) (hχ_deriv : ∀ z, ‖fderiv ℝ χ z‖ ≤ Md)
    (hχ_supp : ∀ z ∈ U₁ ∩ U₂, fderiv ℝ χ z ≠ 0 → z ∈ closedBall (0 : ℂ) R)
    {a b c d η : ℝ} (hη : 0 < η) (hab : a ≤ b) (hcd : c ≤ d) (hsub : U₁ ∩ U₂ ⊆ cR a b c d)
    (hfat : cR (a - 4 * η) (b + 4 * η) (c - 4 * η) (d + 4 * η) ⊆ O ∩ O') : Fra U g (U₁ ∪ U₂) := by
  classical
  obtain ⟨ψ, p1, p2⟩ := h
  obtain ⟨ψ', q1, q2⟩ := h'
  choose ix hix using hc
  let F : ℂ → Matrix (Fin m) (Fin m) ℂ := fun z => (ψ (ix z) z)⁻¹ * ψ' (ix z) z
  have hF : ∀ i z, z ∈ U i → z ∈ O ∩ O' → F z = (ψ i z)⁻¹ * ψ' i z := by
    intro i z hi hz
    have e1 := p2 i (ix z) z hi (hix z) hz.1
    have e2 := q2 i (ix z) z hi (hix z) hz.2
    have u1 := (p1 (ix z) z (hix z) hz.1).2
    have u2 := hgu i (ix z) z hi (hix z)
    have h3 : (ψ i z)⁻¹ = (ψ (ix z) z)⁻¹ * (g i (ix z) z)⁻¹ := by rw [← e1, Matrix.mul_inv_rev]
    rw [h3, ← e2, Matrix.mul_assoc, ← Matrix.mul_assoc _ (g i (ix z) z), inv_mul_u u2, Matrix.one_mul]
  have hOO : IsOpen (O ∩ O') := hO.inter hO'
  have hFd : ∀ z ∈ O ∩ O', DifferentiableAt ℂ F z ∧ IsUnit (F z) := by
    intro z hz
    refine ⟨?_, ?_⟩
    · have ho : IsOpen (U (ix z) ∩ (O ∩ O')) := (hU _).inter hOO
      have h1 : DifferentiableAt ℂ (fun w => (ψ (ix z) w)⁻¹ * ψ' (ix z) w) z :=
        (inv_d ho ⟨hix z, hz⟩ fun w hw => p1 _ w hw.1 hw.2.1).mul (q1 _ z (hix z) hz.2).1
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [ho.mem_nhds ⟨hix z, hz⟩] with w hw
      exact hF _ w hw.1 hw.2
    · exact (inv_u (p1 _ z (hix z) hz.1).2).mul (q1 _ z (hix z) hz.2).2
  have hK : cR a b c d ⊆ O ∩ O' := fun z hz => hfat ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩
  obtain ⟨M, hM⟩ := (cR_compact a b c d).exists_bound_of_continuousOn (f := F) (fun z hz => (hFd z (hK hz)).1.continuousAt.continuousWithinAt)
  have hC : 1 ≤ additiveSplitConst R Md := one_le_additiveSplitConst hR hMd
  have hδ : 0 < (8 * additiveSplitConst R Md)⁻¹ := inv_pos.mpr (by linarith)
  have hMp : 0 < max M 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨P, hPd, hPu, hP⟩ := glRect hη hab hcd hfat (G := fun z => (F z)⁻¹) (fun z hz => (inv_d hOO hz hFd).differentiableWithinAt)
    (fun z hz => inv_u (hFd z hz).2) (div_pos hδ hMp)
  have hclose : ∀ z ∈ U₁ ∩ U₂, ‖F z * P z - 1‖ ≤ (8 * additiveSplitConst R Md)⁻¹ := by
    intro z hz
    have hz1 := hsub hz
    have e1 : F z * P z - 1 = F z * (P z - (F z)⁻¹) := by rw [Matrix.mul_sub, mul_inv_u (hFd z (hK hz1)).2]
    rw [e1]
    calc ‖F z * (P z - (F z)⁻¹)‖ ≤ ‖F z‖ * ‖P z - (F z)⁻¹‖ := norm_mul_le _ _
      _ ≤ max M 1 * ((8 * additiveSplitConst R Md)⁻¹ / max M 1) := mul_le_mul ((hM z hz1).trans (le_max_left _ _)) (hP z hz1).le (norm_nonneg _) hMp.le
      _ = _ := by field_simp
  obtain ⟨H₁, H₂, hH₁, hH₂, u1, u2, hs, -⟩ := exists_cartan_splitting_of_cutoff hU₁ hU₂ hχ_diff hχ_bound hχ_one hχ_zero hMd hR hχ_deriv hχ_supp (F := fun z => F z * P z)
    (fun z hz => ((hFd z (hK (hsub hz))).1.mul (hPd z)).differentiableWithinAt) hclose
  have key : ∀ i z, z ∈ U i → z ∈ U₁ ∩ U₂ → ψ i z * H₁ z = ψ' i z * P z * H₂ z := by
    intro i z hi hz
    have hz1 := hK (hsub hz)
    have e1 := hs z hz
    have e2 : F z * P z * H₂ z = H₁ z := by
      change (F z * P z) = _ at e1
      rw [e1, Matrix.mul_assoc, inv_mul_u (u2 z hz.2), Matrix.mul_one]
    rw [← e2, hF i z hi hz1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_inv_u (p1 i z hi hz1.1).2, Matrix.one_mul]
  let Ψ : ι → ℂ → Matrix (Fin m) (Fin m) ℂ := fun i z => if z ∈ U₁ then ψ i z * H₁ z else ψ' i z * P z * H₂ z
  have e1 : ∀ i z, z ∈ U₁ → Ψ i z = ψ i z * H₁ z := fun i z hz => if_pos hz
  have e2 : ∀ i z, z ∈ U i → z ∈ U₂ → Ψ i z = ψ' i z * P z * H₂ z := fun i z hi hz => by
    by_cases h1 : z ∈ U₁
    · rw [e1 i z h1, key i z hi ⟨h1, hz⟩]
    · exact if_neg h1
  refine ⟨Ψ, fun i z hi hz => ?_, fun i j z hi hj hz => ?_⟩
  · rcases hz with hz | hz
    · refine ⟨?_, ?_⟩
      · refine ((p1 i z hi (hs1 hz)).1.mul (hH₁.differentiableAt (hU₁.mem_nhds hz))).congr_of_eventuallyEq ?_
        filter_upwards [hU₁.mem_nhds hz] with w hw
        exact e1 i w hw
      · rw [e1 i z hz]; exact (p1 i z hi (hs1 hz)).2.mul (u1 z hz)
    · refine ⟨?_, ?_⟩
      · refine (((q1 i z hi (hs2 hz)).1.mul (hPd z)).mul (hH₂.differentiableAt (hU₂.mem_nhds hz))).congr_of_eventuallyEq ?_
        filter_upwards [hU₂.mem_nhds hz, (hU i).mem_nhds hi] with w hw hwi
        exact e2 i w hwi hw
      · rw [e2 i z hi hz]; exact ((q1 i z hi (hs2 hz)).2.mul (hPu z)).mul (u2 z hz)
  · rcases hz with hz | hz
    · rw [e1 i z hz, e1 j z hz, ← Matrix.mul_assoc, p2 i j z hi hj (hs1 hz)]
    · rw [e2 i z hi hz, e2 j z hj hz, ← Matrix.mul_assoc, ← Matrix.mul_assoc, q2 i j z hi hj (hs2 hz)]

/-- frame near a closed rectangle -/
def Fr (U : ι → Set ℂ) (g : ι → ι → ℂ → Matrix (Fin m) (Fin m) ℂ) (a b c d : ℝ) : Prop :=
  ∃ η > 0, Fra U g (oR (a - η) (b + η) (c - η) (d + η))

theorem Fr.mono {a b c d a' b' c' d' : ℝ} (h : Fr U g a b c d) (h1 : a ≤ a') (h2 : b' ≤ b) (h3 : c ≤ c') (h4 : d' ≤ d) : Fr U g a' b' c' d' := by
  obtain ⟨η, h5, h6⟩ := h
  exact ⟨η, h5, h6.mono fun z hz => ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩⟩

theorem Fr.re (hU : ∀ i, IsOpen (U i)) (hc : ∀ z, ∃ i, z ∈ U i) (hgu : ∀ i j z, z ∈ U i → z ∈ U j → IsUnit (g i j z))
    {a b c d e : ℝ} (hae : a ≤ e) (heb : e ≤ b) (hcd : c ≤ d) (h : Fr U g a e c d) (h' : Fr U g e b c d) : Fr U g a b c d := by
  obtain ⟨η1, p1, p2⟩ := h
  obtain ⟨η2, q1, q2⟩ := h'
  obtain ⟨η, h0, h1, h2⟩ : ∃ η > 0, 6 * η ≤ η1 ∧ 6 * η ≤ η2 := ⟨min η1 η2 / 6, by positivity, by linarith [min_le_left η1 η2], by linarith [min_le_right η1 η2]⟩
  obtain ⟨χ, Md, c1, c2, c3, c4, c5, c6⟩ := cut Complex.reCLM (show e - η / 2 < e + η / 2 by linarith)
  have hsupp : cR (e - η) (e + η) (c - η) (d + η) ⊆ closedBall 0 (|e - η| + |e + η| + |c - η| + |d + η| + 1) := (cR_bdd _ _ _ _).trans (closedBall_subset_closedBall (by linarith))
  have hI : oR (a - η) (e + η) (c - η) (d + η) ∩ oR (e - η) (b + η) (c - η) (d + η) ⊆ cR (e - η) (e + η) (c - η) (d + η) :=
    fun z hz => ⟨hz.2.1.le, hz.1.2.1.le, hz.1.2.2.1.le, hz.1.2.2.2.le⟩
  have := merge hU hc hgu (oR_open _ _ _ _) (oR_open _ _ _ _) p2 q2 (oR_open (a - η) (e + η) (c - η) (d + η)) (oR_open (e - η) (b + η) (c - η) (d + η))
    (fun z hz => ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩)
    (fun z hz => ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩) c1 c2 ?_ ?_ c3
    (show 0 < |e - η| + |e + η| + |c - η| + |d + η| + 1 by positivity) c4 (fun z hz _ => hsupp (hI hz)) h0 (by linarith) (by linarith) hI
    (fun z hz => ⟨⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩, ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩⟩)
  · refine ⟨η, h0, this.mono fun z hz => ?_⟩
    by_cases h3 : z.re < e + η
    · exact Or.inl ⟨hz.1, h3, hz.2.2⟩
    · exact Or.inr ⟨by linarith, hz.2⟩
  · rintro z ⟨h3, h4⟩
    have h5 : z.re ≤ e - η := by by_contra h6; exact h4 ⟨by linarith, by linarith [h3.2.1], h3.2.2⟩
    filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds (show z.re < e - η / 2 by linarith)] with w hw
    exact c5 w (le_of_lt hw)
  · rintro z ⟨h3, h4⟩
    have h5 : e + η ≤ z.re := by by_contra h6; exact h4 ⟨by linarith [h3.1], by linarith, h3.2.2⟩
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show e + η / 2 < z.re by linarith)] with w hw
    exact c6 w (le_of_lt hw)

theorem Fr.im (hU : ∀ i, IsOpen (U i)) (hc : ∀ z, ∃ i, z ∈ U i) (hgu : ∀ i j z, z ∈ U i → z ∈ U j → IsUnit (g i j z))
    {a b c d e : ℝ} (hae : c ≤ e) (heb : e ≤ d) (hcd : a ≤ b) (h : Fr U g a b c e) (h' : Fr U g a b e d) : Fr U g a b c d := by
  obtain ⟨η1, p1, p2⟩ := h
  obtain ⟨η2, q1, q2⟩ := h'
  obtain ⟨η, h0, h1, h2⟩ : ∃ η > 0, 6 * η ≤ η1 ∧ 6 * η ≤ η2 := ⟨min η1 η2 / 6, by positivity, by linarith [min_le_left η1 η2], by linarith [min_le_right η1 η2]⟩
  obtain ⟨χ, Md, c1, c2, c3, c4, c5, c6⟩ := cut Complex.imCLM (show e - η / 2 < e + η / 2 by linarith)
  have hsupp : cR (a - η) (b + η) (e - η) (e + η) ⊆ closedBall 0 (|a - η| + |b + η| + |e - η| + |e + η| + 1) := (cR_bdd _ _ _ _).trans (closedBall_subset_closedBall (by linarith))
  have hI : oR (a - η) (b + η) (c - η) (e + η) ∩ oR (a - η) (b + η) (e - η) (d + η) ⊆ cR (a - η) (b + η) (e - η) (e + η) :=
    fun z hz => ⟨hz.1.1.le, hz.1.2.1.le, hz.2.2.2.1.le, hz.1.2.2.2.le⟩
  have := merge hU hc hgu (oR_open _ _ _ _) (oR_open _ _ _ _) p2 q2 (oR_open (a - η) (b + η) (c - η) (e + η)) (oR_open (a - η) (b + η) (e - η) (d + η))
    (fun z hz => ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩)
    (fun z hz => ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩) c1 c2 ?_ ?_ c3
    (show 0 < |a - η| + |b + η| + |e - η| + |e + η| + 1 by positivity) c4 (fun z hz _ => hsupp (hI hz)) h0 (by linarith) (by linarith) hI
    (fun z hz => ⟨⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩, ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩⟩)
  · refine ⟨η, h0, this.mono fun z hz => ?_⟩
    by_cases h3 : z.im < e + η
    · exact Or.inl ⟨hz.1, hz.2.1, hz.2.2.1, h3⟩
    · exact Or.inr ⟨hz.1, hz.2.1, by linarith, hz.2.2.2⟩
  · rintro z ⟨h3, h4⟩
    have h5 : z.im ≤ e - η := by by_contra h6; exact h4 ⟨h3.1, h3.2.1, by linarith, by linarith [h3.2.2.2]⟩
    filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds (show z.im < e - η / 2 by linarith)] with w hw
    exact c5 w (le_of_lt hw)
  · rintro z ⟨h3, h4⟩
    have h5 : e + η ≤ z.im := by by_contra h6; exact h4 ⟨h3.1, h3.2.1, by linarith [h3.2.2.1], by linarith⟩
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds (show e + η / 2 < z.im by linarith)] with w hw
    exact c6 w (le_of_lt hw)

/-- a frame near every closed square: subdivision and merging -/
theorem Fr.square (hU : ∀ i, IsOpen (U i)) (hc : ∀ z, ∃ i, z ∈ U i) (hgu : ∀ i j z, z ∈ U i → z ∈ U j → IsUnit (g i j z))
    (hgd : ∀ i j z, z ∈ U i → z ∈ U j → DifferentiableAt ℂ (g i j) z)
    (hgc : ∀ i j k z, z ∈ U i → z ∈ U j → z ∈ U k → g i j z * g j k z = g i k z) {S : ℝ} (hS : 0 < S) : Fr U g (-S) S (-S) S := by
  let p : ℝ → ℝ := fun s => -S + 2 * S * s
  have hpm : ∀ {s t}, s ≤ t → p s ≤ p t := fun h => by simp only [p]; nlinarith
  let q : unitInterval × unitInterval → ℂ := fun x => ⟨p x.1, p x.2⟩
  have hq : Continuous q := by
    have : q = fun x => ((p x.1 : ℝ) : ℂ) + ((p x.2 : ℝ) : ℂ) * Complex.I := by funext x; apply Complex.ext <;> simp [q]
    rw [this]; simp only [p]; fun_prop
  -- the cover by the points with a closed rectangle inside
  obtain ⟨t, ht0, htm, ⟨N, hN⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval_prod_self (c := fun i => q ⁻¹' (U i)) (fun i => (hU i).preimage hq)
    (fun x _ => mem_iUnion.mpr (hc (q x)))
  let x : ℕ → ℝ := fun n => p (t n)
  have hx0 : x 0 = -S := by simp [x, p, ht0]
  have hxN : x N = S := by simp only [x, hN N le_rfl, p]; simp; ring
  have hxm : ∀ {k l}, k ≤ l → x k ≤ x l := fun h => hpm (htm h)
  have cell : ∀ n k, Fr U g (x n) (x (n + 1)) (x k) (x (k + 1)) := by
    intro n k
    obtain ⟨i, hi⟩ := ht n k
    have h1 : cR (x n) (x (n + 1)) (x k) (x (k + 1)) ⊆ U i := by
      rintro z ⟨h1, h2, h3, h4⟩
      have h5 : ∀ w : ℝ, ∀ l, x l ≤ w → w ≤ x (l + 1) → ∃ s : unitInterval, s ∈ Icc (t l) (t (l + 1)) ∧ p s = w := by
        intro w l h6 h7
        have h8 : p ((w + S) / (2 * S)) = w := by simp only [p]; field_simp; ring
        have h9 : ∀ {s t : ℝ}, p s ≤ p t → s ≤ t := fun {s t} h => by simp only [p] at h; nlinarith
        have k1 : (t l : ℝ) ≤ (w + S) / (2 * S) := h9 (by rw [h8]; exact h6)
        have k2 : (w + S) / (2 * S) ≤ t (l + 1) := h9 (by rw [h8]; exact h7)
        exact ⟨⟨(w + S) / (2 * S), (t l).2.1.trans k1, k2.trans (t (l + 1)).2.2⟩, ⟨k1, k2⟩, h8⟩
      obtain ⟨s1, m1, e1⟩ := h5 z.re n h1 h2
      obtain ⟨s2, m2, e2⟩ := h5 z.im k h3 h4
      have := hi (show (s1, s2) ∈ _ from ⟨m1, m2⟩)
      have h10 : q (s1, s2) = z := Complex.ext e1 e2
      change q (s1, s2) ∈ U i at this
      rwa [h10] at this
    obtain ⟨δ, hδ, h2⟩ := (cR_compact (x n) (x (n + 1)) (x k) (x (k + 1))).exists_thickening_subset_open (hU i) h1
    refine ⟨δ / 2, by positivity, fun j z => g j i z, fun j z hj hz => ?_, fun j l z hj hl hz => ?_⟩
    all_goals
      have hzi : z ∈ U i := by
        refine h2 (mem_thickening_iff.mpr ⟨⟨max (x n) (min z.re (x (n + 1))), max (x k) (min z.im (x (k + 1)))⟩, ⟨le_max_left _ _, max_le (hxm (Nat.le_succ n)) (min_le_right _ _), le_max_left _ _, max_le (hxm (Nat.le_succ k)) (min_le_right _ _)⟩, ?_⟩)
        obtain ⟨h3, h4, h5, h6⟩ := hz
        have h7 := hxm (Nat.le_succ n); have h8 := hxm (Nat.le_succ k)
        rw [dist_eq_norm]
        refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
        have e1 : |z.re - max (x n) (min z.re (x (n + 1)))| < δ / 2 := by
          rcases max_cases (x n) (min z.re (x (n + 1))) with h | h <;> rcases min_cases z.re (x (n + 1)) with h' | h' <;> rw [abs_lt] <;> constructor <;> linarith [h.1, h.2, h'.1, h'.2]
        have e2 : |z.im - max (x k) (min z.im (x (k + 1)))| < δ / 2 := by
          rcases max_cases (x k) (min z.im (x (k + 1))) with h | h <;> rcases min_cases z.im (x (k + 1)) with h' | h' <;> rw [abs_lt] <;> constructor <;> linarith [h.1, h.2, h'.1, h'.2]
        simp only [Complex.sub_re, Complex.sub_im]; linarith
    · exact ⟨hgd j i z hj hzi, hgu j i z hj hzi⟩
    · exact hgc j l i z hj hl hzi
  have row : ∀ k n, Fr U g (x 0) (x n) (x k) (x (k + 1)) := by
    intro k n
    induction n with
    | zero => exact (cell 0 k).mono le_rfl (hxm (Nat.zero_le _)) le_rfl le_rfl
    | succ n ih => exact Fr.re hU hc hgu (hxm (Nat.zero_le _)) (hxm (Nat.le_succ n)) (hxm (Nat.le_succ k)) ih (cell n k)
  have col : ∀ k, Fr U g (x 0) (x N) (x 0) (x k) := by
    intro k
    induction k with
    | zero => exact (row 0 N).mono le_rfl le_rfl le_rfl (hxm (Nat.zero_le _))
    | succ k ih => exact Fr.im hU hc hgu (hxm (Nat.zero_le _)) (hxm (Nat.le_succ k)) (hxm (Nat.zero_le _)) ih (row k N)
  have := col N
  rwa [hx0, hxN] at this

end NCL.Rg

end

end

section

section

open scoped Matrix Matrix.Norms.Operator Topology Polynomial

open Complex Filter Metric Set

namespace TauCeti.RiemannSurface.MeromorphicFunction

attribute [local instance] Matrix.linftyOpTopologicalSpace

lemma det_one_updateCol {m : ℕ} (j₀ : Fin m) (v : Fin m → ℂ) :
    ((1 : Matrix (Fin m) (Fin m) ℂ).updateCol j₀ v).det = v j₀ := by
  classical
  rw [Matrix.det_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin m), σ ≠ 1 →
      Equiv.Perm.sign σ •
        ∏ i : Fin m, ((1 : Matrix (Fin m) (Fin m) ℂ).updateCol j₀ v) (σ i) i = 0 := by
    intro σ hσ
    have hex : ∃ i : Fin m, i ≠ j₀ ∧ σ i ≠ i := by
      by_contra h
      push Not at h
      apply hσ
      refine Equiv.ext fun k ↦ ?_
      change σ k = k
      by_cases hk : k = j₀
      · subst hk
        by_contra hne
        have hfix := h (σ k) hne
        exact hne (σ.injective hfix)
      · exact h k hk
    obtain ⟨i, hij, hσi⟩ := hex
    have hzero : ((1 : Matrix (Fin m) (Fin m) ℂ).updateCol j₀ v) (σ i) i = 0 := by
      rw [Matrix.updateCol_ne hij, Matrix.one_apply_ne hσi]
    have hprod :
        ∏ k : Fin m, ((1 : Matrix (Fin m) (Fin m) ℂ).updateCol j₀ v) (σ k) k = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hzero
    rw [hprod, smul_zero]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin m)) (fun σ _ hσ ↦ hterm σ hσ)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [map_one, one_smul, Equiv.Perm.coe_one, id_eq]
  rw [Finset.prod_eq_single j₀]
  · simp [Matrix.updateCol_self]
  · intro i _ hi
    simp [Matrix.updateCol_ne hi]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma differentiableOn_finset_sum_aux {ι : Type*} {s : Set ℂ} {t : Finset ι}
    {f : ι → ℂ → ℂ} (hf : ∀ i ∈ t, DifferentiableOn ℂ (f i) s) :
    DifferentiableOn ℂ (fun w ↦ ∑ i ∈ t, f i w) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have heq : (fun w ↦ ∑ i ∈ insert a t, f i w) = fun w ↦ f a w + ∑ i ∈ t, f i w :=
      funext fun w ↦ Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma differentiableOn_finset_prod_aux {ι : Type*} {s : Set ℂ} {t : Finset ι}
    {f : ι → ℂ → ℂ} (hf : ∀ i ∈ t, DifferentiableOn ℂ (f i) s) :
    DifferentiableOn ℂ (fun w ↦ ∏ i ∈ t, f i w) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have heq : (fun w ↦ ∏ i ∈ insert a t, f i w) = fun w ↦ f a w * ∏ i ∈ t, f i w :=
      funext fun w ↦ Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The determinant of a holomorphic matrix function is holomorphic. -/
theorem differentiableOn_matrix_det {m : ℕ} {s : Set ℂ}
    {F : ℂ → Matrix (Fin m) (Fin m) ℂ} (hF : DifferentiableOn ℂ F s) :
    DifferentiableOn ℂ (fun w ↦ (F w).det) s := by
  have hentry := differentiableOn_matrix_iff.mp hF
  have heq : (fun w ↦ (F w).det) = fun w ↦ ∑ σ : Equiv.Perm (Fin m),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin m, F w (σ i) i :=
    funext fun w ↦ by simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact differentiableOn_finset_sum_aux fun σ _ ↦
    (differentiableOn_const _).mul (differentiableOn_finset_prod_aux fun i _ ↦ hentry (σ i) i)

/-- Precomposition of a holomorphic matrix function with `ζ ↦ ζ⁻¹` is holomorphic
away from `0`. -/
theorem differentiableOn_matrix_comp_inv {m : ℕ} {s t : Set ℂ}
    {F : ℂ → Matrix (Fin m) (Fin m) ℂ} (hF : DifferentiableOn ℂ F t)
    (hs0 : ∀ ζ ∈ s, ζ ≠ 0) (hmaps : MapsTo Inv.inv s t) :
    DifferentiableOn ℂ (fun ζ ↦ F ζ⁻¹) s := by
  refine differentiableOn_matrix_iff.mpr fun i j ↦ ?_
  exact (differentiableOn_matrix_iff.mp hF i j).comp
    (differentiableOn_inv.mono fun ζ hζ ↦ hs0 ζ hζ) hmaps

/-- The diagonal integer-power matrix `w ↦ diagonal (fun j ↦ w ^ k j)` is holomorphic away from
`0`. -/
theorem differentiableOn_diagonal_zpow {m : ℕ} (k : Fin m → ℤ) {s : Set ℂ}
    (hs0 : ∀ w ∈ s, w ≠ 0) :
    DifferentiableOn ℂ (fun w : ℂ ↦ Matrix.diagonal (fun j : Fin m ↦ w ^ (k j))) s := by
  refine differentiableOn_matrix_iff.mpr fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    have heq : (fun w : ℂ ↦ Matrix.diagonal (fun r : Fin m ↦ w ^ (k r)) i i) =
        fun w : ℂ ↦ w ^ (k i) := funext fun w ↦ by simp
    rw [heq]
    intro w hw
    exact (differentiableAt_id.zpow (Or.inl (hs0 w hw))).differentiableWithinAt
  · have heq : (fun w : ℂ ↦ Matrix.diagonal (fun r : Fin m ↦ w ^ (k r)) i j) = fun _ ↦ 0 :=
      funext fun w ↦ by simp [hij]
    rw [heq]
    exact differentiableOn_const 0

/-- The diagonal integer-power matrix is invertible away from `0`. -/
theorem isUnit_diagonal_zpow {m : ℕ} (k : Fin m → ℤ) {w : ℂ} (hw : w ≠ 0) :
    IsUnit (Matrix.diagonal (fun j : Fin m ↦ w ^ (k j))) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ zpow_ne_zero (k j) hw

theorem diagonal_zpow_mul_neg {m : ℕ} (k : Fin m → ℤ) {w : ℂ} (hw : w ≠ 0) :
    Matrix.diagonal (fun j : Fin m ↦ w ^ (k j)) *
      Matrix.diagonal (fun j : Fin m ↦ w ^ (-k j)) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    rw [← zpow_add₀ hw, add_neg_cancel, zpow_zero]
  · simp [hij]

theorem diagonal_zpow_neg_mul {m : ℕ} (k : Fin m → ℤ) {w : ℂ} (hw : w ≠ 0) :
    Matrix.diagonal (fun j : Fin m ↦ w ^ (-k j)) *
      Matrix.diagonal (fun j : Fin m ↦ w ^ (k j)) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    rw [← zpow_add₀ hw, neg_add_cancel, zpow_zero]
  · simp [hij]

lemma eq_of_continuousAt_of_eventuallyEq_nhdsNE {E : Type*} [TopologicalSpace E] [T2Space E]
    {f g : ℂ → E} {a : ℂ} (hf : ContinuousAt f a) (hg : ContinuousAt g a)
    (hev : f =ᶠ[𝓝[≠] a] g) : f a = g a :=
  tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)

/-! ### Step B: Zero-clearing induction on `q.natDegree` -/
/-- Clears all zeros of `(M w).det` in `{w | t₁ < ‖w‖}` by induction on `q.natDegree`, preserving
the analytic extension `M_inf` at infinity. -/
theorem exists_zero_free_factorization_on_annulus {m : ℕ} {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (_ht : t₁ < t₂)
    {G : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hG_unit : ∀ w ∈ ball (0 : ℂ) t₂ ∩ {w : ℂ | t₁ < ‖w‖}, IsUnit (G w))
    (d : ℕ) :
    ∀ n : ℕ, ∀ (q : ℂ[X]) (_hq : q ≠ 0) (_hdeg : q.natDegree ≤ n)
      (M N M_inf : ℂ → Matrix (Fin m) (Fin m) ℂ) (u : ℂ → ℂ),
      DifferentiableOn ℂ M {w : ℂ | t₁ < ‖w‖} →
      DifferentiableOn ℂ N (ball (0 : ℂ) t₂) →
      (∀ w ∈ ball (0 : ℂ) t₂, IsUnit (N w)) →
      (∀ w ∈ ball (0 : ℂ) t₂ ∩ {w : ℂ | t₁ < ‖w‖}, G w = M w * N w) →
      ContinuousOn u {w : ℂ | t₁ < ‖w‖} →
      (∀ w ∈ {w : ℂ | t₁ < ‖w‖}, u w ≠ 0) →
      (∀ w ∈ {w : ℂ | t₁ < ‖w‖}, (M w).det = u w * q.eval w) →
      DifferentiableOn ℂ M_inf (ball (0 : ℂ) t₁⁻¹) →
      (∀ ζ ∈ ball (0 : ℂ) t₁⁻¹ \ {0}, M_inf ζ = ζ ^ d • M ζ⁻¹) →
      ∃ (M' N' M_inf' : ℂ → Matrix (Fin m) (Fin m) ℂ),
        DifferentiableOn ℂ M' {w : ℂ | t₁ < ‖w‖} ∧
        (∀ w ∈ {w : ℂ | t₁ < ‖w‖}, IsUnit (M' w)) ∧
        DifferentiableOn ℂ N' (ball (0 : ℂ) t₂) ∧
        (∀ w ∈ ball (0 : ℂ) t₂, IsUnit (N' w)) ∧
        (∀ w ∈ ball (0 : ℂ) t₂ ∩ {w : ℂ | t₁ < ‖w‖}, G w = M' w * N' w) ∧
        DifferentiableOn ℂ M_inf' (ball (0 : ℂ) t₁⁻¹) ∧
        (∀ ζ ∈ ball (0 : ℂ) t₁⁻¹ \ {0}, M_inf' ζ = ζ ^ d • M' ζ⁻¹) := by
  let U₁ : Set ℂ := ball (0 : ℂ) t₂
  let U₂ : Set ℂ := {w : ℂ | t₁ < ‖w‖}
  have hU₂ : IsOpen U₂ := isOpen_lt continuous_const continuous_norm
  intro n
  induction n with
  | zero =>
    intro q hq hdeg M N M_inf u hM_d hN_d hN_u hfac hu_c hu_ne hdet hMinf_d hMinf_eq
    have hq_const : ∀ w : ℂ, q.eval w ≠ 0 := fun w ↦ by
      rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hdeg), Polynomial.eval_C]
      intro h0
      apply hq
      rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hdeg), h0, map_zero]
    refine ⟨M, N, M_inf, hM_d, fun w hw ↦ ?_, hN_d, hN_u, hfac, hMinf_d, hMinf_eq⟩
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hdet w hw]
    exact mul_ne_zero (hu_ne w hw) (hq_const w)
  | succ n ih =>
    intro q hq hdeg M N M_inf u hM_d hN_d hN_u hfac hu_c hu_ne hdet hMinf_d hMinf_eq
    by_cases hall : ∀ w ∈ U₂, IsUnit (M w)
    · exact ⟨M, N, M_inf, hM_d, hall, hN_d, hN_u, hfac, hMinf_d, hMinf_eq⟩
    · push Not at hall
      obtain ⟨a, haU₂, ha_nu⟩ := hall
      have ha_ne0 : a ≠ 0 := norm_pos_iff.mp (ht₁.trans haU₂)
      have ha_notU₁ : a ∉ U₁ := fun haU₁ ↦ by
        have hGu : IsUnit (G a) := hG_unit a ⟨haU₁, haU₂⟩
        rw [hfac a ⟨haU₁, haU₂⟩] at hGu
        have hdetG : (M a * N a).det ≠ 0 :=
          ((Matrix.isUnit_iff_isUnit_det _).mp hGu).ne_zero
        rw [Matrix.det_mul] at hdetG
        exact ha_nu ((Matrix.isUnit_iff_isUnit_det _).mpr
          (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hdetG)))
      have hdet_a : (M a).det = 0 := by
        by_contra hne
        exact ha_nu ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
      have hqa : q.eval a = 0 := by
        have h0 := hdet a haU₂
        rw [hdet_a] at h0
        exact (mul_eq_zero.mp h0.symm).resolve_left (hu_ne a haU₂)
      obtain ⟨q', hq_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hqa
      have hq'_ne : q' ≠ 0 := fun h0 ↦ hq (by rw [hq_eq, h0, mul_zero])
      have hq'_deg : q'.natDegree ≤ n := by
        have h1 : q.natDegree = (Polynomial.X - Polynomial.C a).natDegree + q'.natDegree := by
          rw [hq_eq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hq'_ne]
        rw [Polynomial.natDegree_X_sub_C] at h1
        omega
      obtain ⟨v, hv_ne, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_a
      have hexj : ∃ j₀ : Fin m, v j₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hv_ne (funext h)
      obtain ⟨j₀, hvj₀⟩ := hexj
      let C : Matrix (Fin m) (Fin m) ℂ := (1 : Matrix (Fin m) (Fin m) ℂ).updateCol j₀ v
      have hC_det : C.det = v j₀ := det_one_updateCol j₀ v
      have hC_u : IsUnit C :=
        (Matrix.isUnit_iff_isUnit_det C).mpr (isUnit_iff_ne_zero.mpr (hC_det ▸ hvj₀))
      have hC_det_u : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC_u
      let M₁ : ℂ → Matrix (Fin m) (Fin m) ℂ := fun w ↦ M w * C
      have hM₁_d : DifferentiableOn ℂ M₁ U₂ := hM_d.mul (differentiableOn_const C)
      have hM₁_a : ∀ i : Fin m, M₁ a i j₀ = 0 := fun i ↦ by
        change (M a * C) i j₀ = 0
        rw [Matrix.mul_apply]
        have heq : ∑ k : Fin m, M a i k * C k j₀ = (M a *ᵥ v) i := by
          simp [C, Matrix.mulVec, dotProduct]
        rw [heq, hMv]; rfl
      let M' : ℂ → Matrix (Fin m) (Fin m) ℂ := fun w ↦ Matrix.of fun i j ↦
        if j = j₀ then dslope (fun z ↦ M₁ z i j₀) a w else M₁ w i j
      have hM'_d : DifferentiableOn ℂ M' U₂ := by
        refine differentiableOn_matrix_iff.mpr fun i j ↦ ?_
        by_cases hj : j = j₀
        · subst hj
          have heq : (fun w ↦ M' w i j) = dslope (fun z ↦ M₁ z i j) a :=
            funext fun w ↦ by simp [M']
          rw [heq]
          exact (Complex.differentiableOn_dslope (hU₂.mem_nhds haU₂)).mpr
            (differentiableOn_matrix_iff.mp hM₁_d i j)
        · have heq : (fun w ↦ M' w i j) = fun w ↦ M₁ w i j :=
            funext fun w ↦ by simp [M', hj]
          rw [heq]
          exact differentiableOn_matrix_iff.mp hM₁_d i j
      let Da : ℂ → Matrix (Fin m) (Fin m) ℂ := fun w ↦
        Matrix.diagonal (Function.update (fun _ : Fin m ↦ (1 : ℂ)) j₀ (w - a))
      have hM'_mul : ∀ w : ℂ, M' w * Da w = M w * C := fun w ↦ by
        ext i j
        rw [Matrix.mul_diagonal]
        by_cases hj : j = j₀
        · subst hj
          simp only [M', Matrix.of_apply, ↓reduceIte, Function.update_self]
          have hds := sub_smul_dslope (fun z ↦ M₁ z i j) a w
          rw [smul_eq_mul, hM₁_a i, sub_zero, mul_comm] at hds
          exact hds
        · simp [M', M₁, hj]
      have hDa_det : ∀ w : ℂ, (Da w).det = w - a := fun w ↦ by
        rw [Matrix.det_diagonal, Finset.prod_eq_single j₀]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hDa_d : DifferentiableOn ℂ Da U₁ := by
        refine differentiableOn_matrix_iff.mpr fun i j ↦ ?_
        by_cases hij : i = j
        · subst hij
          by_cases hj : i = j₀
          · subst hj
            have heq : (fun w ↦ Da w i i) = fun w ↦ w - a := funext fun w ↦ by simp [Da]
            rw [heq]; exact differentiableOn_id.sub (differentiableOn_const a)
          · have heq : (fun w ↦ Da w i i) = fun _ ↦ 1 := funext fun w ↦ by simp [Da, hj]
            rw [heq]; exact differentiableOn_const 1
        · have heq : (fun w ↦ Da w i j) = fun _ ↦ 0 := funext fun w ↦ by simp [Da, hij]
          rw [heq]; exact differentiableOn_const 0
      let N' : ℂ → Matrix (Fin m) (Fin m) ℂ := fun w ↦ Da w * C⁻¹ * N w
      have hN'_d : DifferentiableOn ℂ N' U₁ :=
        (hDa_d.mul (differentiableOn_const C⁻¹)).mul hN_d
      have hN'_u : ∀ w ∈ U₁, IsUnit (N' w) := fun w hw ↦ by
        have hwa : w - a ≠ 0 := sub_ne_zero.mpr fun h ↦ ha_notU₁ (h ▸ hw)
        have hDau : IsUnit (Da w) :=
          (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hDa_det w ▸ hwa))
        have hCiu : IsUnit C⁻¹ := Units.isUnit
          ⟨C⁻¹, C, Matrix.nonsing_inv_mul C hC_det_u, Matrix.mul_nonsing_inv C hC_det_u⟩
        exact (hDau.mul hCiu).mul (hN_u w hw)
      have hfac' : ∀ w ∈ U₁ ∩ U₂, G w = M' w * N' w := fun w hw ↦ by
        dsimp only [N']
        calc G w = M w * N w := hfac w hw
          _ = M w * (C * C⁻¹) * N w := by
              rw [Matrix.mul_nonsing_inv C hC_det_u, Matrix.mul_one]
          _ = (M w * C) * C⁻¹ * N w := by simp only [Matrix.mul_assoc]
          _ = (M' w * Da w) * C⁻¹ * N w := by rw [hM'_mul w]
          _ = M' w * (Da w * C⁻¹ * N w) := by simp only [Matrix.mul_assoc]
      let u' : ℂ → ℂ := fun w ↦ C.det * u w
      have hu'_c : ContinuousOn u' U₂ := continuousOn_const.mul hu_c
      have hu'_ne : ∀ w ∈ U₂, u' w ≠ 0 :=
        fun w hw ↦ mul_ne_zero (hC_det ▸ hvj₀) (hu_ne w hw)
      have hdet' : ∀ w ∈ U₂, (M' w).det = u' w * q'.eval w := fun w hw ↦ by
        have hne_eq : ∀ z ∈ U₂, z ≠ a → (M' z).det = u' z * q'.eval z :=
          fun z hz hza ↦ by
          have hmul : (M' z).det * (z - a) = (u' z * q'.eval z) * (z - a) := by
            calc (M' z).det * (z - a) = (M' z).det * (Da z).det := by rw [hDa_det]
              _ = (M' z * Da z).det := (Matrix.det_mul _ _).symm
              _ = (M z * C).det := by rw [hM'_mul]
              _ = (M z).det * C.det := Matrix.det_mul _ _
              _ = (u z * q.eval z) * C.det := by rw [hdet z hz]
              _ = (u z * ((z - a) * q'.eval z)) * C.det := by
                  rw [hq_eq, Polynomial.eval_mul, Polynomial.eval_sub,
                    Polynomial.eval_X, Polynomial.eval_C]
              _ = (u' z * q'.eval z) * (z - a) := by dsimp only [u']; ring
          exact mul_right_cancel₀ (sub_ne_zero.mpr hza) hmul
        by_cases hwa : w = a
        · rw [hwa]
          have hf1 : ContinuousAt (fun z ↦ (M' z).det) a :=
            (differentiableOn_matrix_det hM'_d).continuousOn.continuousAt (hU₂.mem_nhds haU₂)
          have hf2 : ContinuousAt (fun z ↦ u' z * q'.eval z) a :=
            (hu'_c.mul q'.differentiable.continuous.continuousOn).continuousAt
              (hU₂.mem_nhds haU₂)
          refine eq_of_continuousAt_of_eventuallyEq_nhdsNE hf1 hf2 ?_
          filter_upwards [nhdsWithin_le_nhds (hU₂.mem_nhds haU₂), self_mem_nhdsWithin] with
            z hz hza
          exact hne_eq z hz hza
        · exact hne_eq w hw hwa
      have hainv_mem : a⁻¹ ∈ ball (0 : ℂ) t₁⁻¹ := by
        rw [mem_ball_zero_iff, norm_inv]
        exact inv_strictAnti₀ ht₁ haU₂
      let M_inf1 : ℂ → Matrix (Fin m) (Fin m) ℂ := fun ζ ↦ M_inf ζ * C
      have hMinf1_d : DifferentiableOn ℂ M_inf1 (ball (0 : ℂ) t₁⁻¹) :=
        hMinf_d.mul (differentiableOn_const C)
      have hMinf1_a : ∀ i : Fin m, M_inf1 a⁻¹ i j₀ = 0 := fun i ↦ by
        have hmem : a⁻¹ ∈ ball (0 : ℂ) t₁⁻¹ \ {0} := ⟨hainv_mem, inv_ne_zero ha_ne0⟩
        have heq : M_inf1 a⁻¹ = (a⁻¹) ^ d • M₁ a := by
          dsimp only [M_inf1, M₁]
          rw [hMinf_eq a⁻¹ hmem, inv_inv, Matrix.smul_mul]
        rw [heq, Matrix.smul_apply, hM₁_a i, smul_zero]
      let M_inf' : ℂ → Matrix (Fin m) (Fin m) ℂ := fun ζ ↦ Matrix.of fun i j ↦
        if j = j₀ then (-a⁻¹ * ζ) * dslope (fun z ↦ M_inf1 z i j₀) a⁻¹ ζ
        else M_inf1 ζ i j
      have hMinf'_d : DifferentiableOn ℂ M_inf' (ball (0 : ℂ) t₁⁻¹) := by
        refine differentiableOn_matrix_iff.mpr fun i j ↦ ?_
        by_cases hj : j = j₀
        · subst hj
          have heq : (fun ζ ↦ M_inf' ζ i j) =
              fun ζ ↦ (-a⁻¹ * ζ) * dslope (fun z ↦ M_inf1 z i j) a⁻¹ ζ :=
            funext fun ζ ↦ by simp [M_inf']
          rw [heq]
          exact ((differentiableOn_const (-a⁻¹)).mul differentiableOn_id).mul
            ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hainv_mem)).mpr
              (differentiableOn_matrix_iff.mp hMinf1_d i j))
        · have heq : (fun ζ ↦ M_inf' ζ i j) = fun ζ ↦ M_inf1 ζ i j :=
            funext fun ζ ↦ by simp [M_inf', hj]
          rw [heq]
          exact differentiableOn_matrix_iff.mp hMinf1_d i j
      have hMinf'_eq : ∀ ζ ∈ ball (0 : ℂ) t₁⁻¹ \ {0},
          M_inf' ζ = ζ ^ d • M' ζ⁻¹ := by
        have hne_eq :
            ∀ ζ ∈ ball (0 : ℂ) t₁⁻¹ \ {0}, ζ ≠ a⁻¹ →
              M_inf' ζ = ζ ^ d • M' ζ⁻¹ := by
          intro ζ hζ hζa
          have hζ0 : ζ ≠ 0 := hζ.2
          have hζinv_ne : ζ⁻¹ ≠ a := fun h ↦ hζa (by rw [← h, inv_inv])
          ext i j
          by_cases hj : j = j₀
          · subst hj
            simp only [M_inf', M', Matrix.of_apply, ↓reduceIte, Matrix.smul_apply, smul_eq_mul]
            rw [dslope_of_ne _ hζa, dslope_of_ne _ hζinv_ne, slope_def_field, slope_def_field,
              hMinf1_a i, hM₁_a i, sub_zero, sub_zero]
            have hrel : M_inf1 ζ i j = ζ ^ d * M₁ ζ⁻¹ i j := by
              have hmat : M_inf1 ζ = ζ ^ d • M₁ ζ⁻¹ := by
                dsimp only [M_inf1, M₁]
                rw [hMinf_eq ζ hζ, Matrix.smul_mul]
              rw [hmat]; rfl
            rw [hrel]
            have h1 : ζ - a⁻¹ ≠ 0 := sub_ne_zero.mpr hζa
            have h2 : ζ⁻¹ - a ≠ 0 := sub_ne_zero.mpr hζinv_ne
            have h3 : ζ * a - 1 ≠ 0 := by
              intro h0
              apply h1
              have hza : ζ * a = 1 := sub_eq_zero.mp h0
              have : ζ = a⁻¹ := eq_inv_of_mul_eq_one_left hza
              exact sub_eq_zero.mpr this
            have h1eq : ζ - a⁻¹ = (ζ * a - 1) / a := by field_simp [ha_ne0]
            have h2eq : ζ⁻¹ - a = -(ζ * a - 1) / ζ := by field_simp [hζ0]; ring
            rw [h1eq, h2eq]
            field_simp [ha_ne0, hζ0, h3]
          · simp only [M_inf', M', Matrix.of_apply, hj, ↓reduceIte,
              Matrix.smul_apply, smul_eq_mul]
            have hmat : M_inf1 ζ = ζ ^ d • M₁ ζ⁻¹ := by
              dsimp only [M_inf1, M₁]
              rw [hMinf_eq ζ hζ, Matrix.smul_mul]
            rw [hmat]; rfl
        intro ζ hζ
        by_cases hζa : ζ = a⁻¹
        · rw [hζa]
          have hopen : IsOpen (ball (0 : ℂ) t₁⁻¹ \ {0}) :=
            isOpen_ball.sdiff isClosed_singleton
          have hmem : a⁻¹ ∈ ball (0 : ℂ) t₁⁻¹ \ {0} :=
            ⟨hainv_mem, inv_ne_zero ha_ne0⟩
          have hf1 : ContinuousAt M_inf' a⁻¹ :=
            hMinf'_d.continuousOn.continuousAt (isOpen_ball.mem_nhds hainv_mem)
          have hmaps : MapsTo Inv.inv (ball (0 : ℂ) t₁⁻¹ \ {0}) U₂ := fun z hz ↦ by
            have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz.2
            have hzlt : ‖z‖ < t₁⁻¹ := by simpa [mem_ball_zero_iff] using hz.1
            change t₁ < ‖z⁻¹‖
            rw [norm_inv]
            simpa [inv_inv] using inv_strictAnti₀ hz0 hzlt
          have hcomp_d : DifferentiableOn ℂ (fun z ↦ z ^ d • M' z⁻¹)
              (ball (0 : ℂ) t₁⁻¹ \ {0}) :=
            (differentiableOn_id.pow d).smul
              (differentiableOn_matrix_comp_inv hM'_d
                (fun z (hz : z ∈ ball (0 : ℂ) t₁⁻¹ \ {0}) ↦ hz.2) hmaps)
          have hf2 : ContinuousAt (fun z ↦ z ^ d • M' z⁻¹) a⁻¹ :=
            hcomp_d.continuousOn.continuousAt (hopen.mem_nhds hmem)
          refine eq_of_continuousAt_of_eventuallyEq_nhdsNE hf1 hf2 ?_
          filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem), self_mem_nhdsWithin] with
            z hz hza
          exact hne_eq z hz hza
        · exact hne_eq ζ hζ hζa
      exact ih q' hq'_ne hq'_deg M' N' M_inf' u' hM'_d hN'_d hN'_u hfac' hu'_c hu'_ne hdet'
        hMinf'_d hMinf'_eq

/-! ### Step C: Grothendieck column reduction at `ζ = 0` -/
lemma birkhoff_finish_of_isUnit_zero {m : ℕ} {t₁ t₂ : ℝ} (ht₁ : 0 < t₁)
    {G L M N : ℂ → Matrix (Fin m) (Fin m) ℂ} {d : ℕ} {ν : Fin m → ℕ}
    (hL_d : DifferentiableOn ℂ L (ball (0 : ℂ) t₁⁻¹))
    (hL_u : ∀ ζ ∈ ball (0 : ℂ) t₁⁻¹ \ {0}, IsUnit (L ζ))
    (hL0_u : IsUnit (L 0))
    (hN_d : DifferentiableOn ℂ N (ball (0 : ℂ) t₂))
    (hN_u : ∀ w ∈ ball (0 : ℂ) t₂, IsUnit (N w))
    (hfac : ∀ w ∈ ball (0 : ℂ) t₂ ∩ {w : ℂ | t₁ < ‖w‖}, G w = M w * N w)
    (hL_rel : ∀ ζ ∈ ball (0 : ℂ) t₁⁻¹ \ {0},
      L ζ * Matrix.diagonal (fun j : Fin m ↦ ζ ^ (ν j)) = ζ ^ d • M ζ⁻¹) :
    ∃ (k : Fin m → ℤ) (Gp Gm : ℂ → Matrix (Fin m) (Fin m) ℂ),
      DifferentiableOn ℂ Gp (ball (0 : ℂ) t₂) ∧
      (∀ w ∈ ball (0 : ℂ) t₂, IsUnit (Gp w)) ∧
      DifferentiableOn ℂ Gm (ball (0 : ℂ) t₁⁻¹) ∧
      (∀ ζ ∈ ball (0 : ℂ) t₁⁻¹, IsUnit (Gm ζ)) ∧
      (∀ w ∈ ball (0 : ℂ) t₂ ∩ {w : ℂ | t₁ < ‖w‖},
        G w = Gm w⁻¹ * Matrix.diagonal (fun j ↦ w ^ (k j)) * Gp w) := by
  refine ⟨fun j ↦ (d : ℤ) - (ν j : ℤ), N, L, hN_d, hN_u, hL_d, fun ζ hζ ↦ ?_, fun w hw ↦ ?_⟩
  · by_cases h0 : ζ = 0
    · exact h0 ▸ hL0_u
    · exact hL_u ζ ⟨hζ, h0⟩
  · have hw0 : w ≠ 0 := norm_pos_iff.mp (ht₁.trans hw.2)
    have hwinv_mem : w⁻¹ ∈ ball (0 : ℂ) t₁⁻¹ \ {0} :=
      ⟨by rw [mem_ball_zero_iff, norm_inv]; exact inv_strictAnti₀ ht₁ hw.2, inv_ne_zero hw0⟩
    have hrel := hL_rel w⁻¹ hwinv_mem
    rw [inv_inv] at hrel
    have hM_eq :
        M w = L w⁻¹ * Matrix.diagonal (fun j : Fin m ↦ w ^ ((d : ℤ) - (ν j : ℤ))) := by
      calc M w = (w ^ d) • ((w⁻¹) ^ d • M w) := by
            rw [smul_smul, ← mul_pow, mul_inv_cancel₀ hw0, one_pow, one_smul]
        _ = (w ^ d) • (L w⁻¹ * Matrix.diagonal (fun j : Fin m ↦ (w⁻¹) ^ (ν j))) := by rw [hrel]
        _ = L w⁻¹ * ((w ^ d) • Matrix.diagonal (fun j : Fin m ↦ (w⁻¹) ^ (ν j))) := by
            rw [Matrix.mul_smul]
        _ = L w⁻¹ * Matrix.diagonal (fun j : Fin m ↦ w ^ ((d : ℤ) - (ν j : ℤ))) := by
            congr 1
            ext i j
            by_cases hij : i = j
            · subst hij
              simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
                zpow_sub₀ hw0, zpow_natCast, inv_pow, div_eq_mul_inv]
            · simp [hij]
    rw [hfac w hw, hM_eq]

lemma exists_grothendieck_reduction_step {m : ℕ} {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (_ht : t₁ < t₂)
    {G : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (d K : ℕ) {g : ℂ → ℂ} (hg_cont : ContinuousAt g 0) (hg0 : g 0 ≠ 0)
    {M_inf0 : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hdet0 : ∀ᶠ ζ in 𝓝 (0 : ℂ), (M_inf0 ζ).det = ζ ^ K * g ζ) :
    ∀ s : ℕ, ∀ (ν : Fin m → ℕ) (L M N : ℂ → Matrix (Fin m) (Fin m) ℂ),
      ∑ j : Fin m, ν j ≤ K →
      K - ∑ j : Fin m, ν j ≤ s →
      DifferentiableOn ℂ L (ball (0 : ℂ) t₁⁻¹) →
      (∀ ζ ∈ ball (0 : ℂ) t₁⁻¹ \ {0}, IsUnit (L ζ)) →
      DifferentiableOn ℂ M {w : ℂ | t₁ < ‖w‖} →
      (∀ w ∈ {w : ℂ | t₁ < ‖w‖}, IsUnit (M w)) →
      DifferentiableOn ℂ N (ball (0 : ℂ) t₂) →
      (∀ w ∈ ball (0 : ℂ) t₂, IsUnit (N w)) →
      (∀ w ∈ ball (0 : ℂ) t₂ ∩ {w : ℂ | t₁ < ‖w‖}, G w = M w * N w) →
      (∀ ζ ∈ ball (0 : ℂ) t₁⁻¹ \ {0},
        L ζ * Matrix.diagonal (fun j : Fin m ↦ ζ ^ (ν j)) = ζ ^ d • M ζ⁻¹) →
      (∀ ζ ∈ ball (0 : ℂ) t₁⁻¹ \ {0},
        (L ζ).det * ζ ^ (∑ j : Fin m, ν j) = (M_inf0 ζ).det) →
      ∃ (k : Fin m → ℤ) (Gp Gm : ℂ → Matrix (Fin m) (Fin m) ℂ),
        DifferentiableOn ℂ Gp (ball (0 : ℂ) t₂) ∧
        (∀ w ∈ ball (0 : ℂ) t₂, IsUnit (Gp w)) ∧
        DifferentiableOn ℂ Gm (ball (0 : ℂ) t₁⁻¹) ∧
        (∀ ζ ∈ ball (0 : ℂ) t₁⁻¹, IsUnit (Gm ζ)) ∧
        (∀ w ∈ ball (0 : ℂ) t₂ ∩ {w : ℂ | t₁ < ‖w‖},
          G w = Gm w⁻¹ * Matrix.diagonal (fun j ↦ w ^ (k j)) * Gp w) := by
  classical
  let U₁ : Set ℂ := ball (0 : ℂ) t₂
  let U₂ : Set ℂ := {w : ℂ | t₁ < ‖w‖}
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) t₁⁻¹ := mem_ball_self (inv_pos.mpr ht₁)
  intro s
  induction s with
  | zero =>
    intro ν L M N hsum_le hs_le hL_d hL_u _hM_d _hM_u hN_d hN_u hfac hL_rel hL_det
    have hsum_eq : ∑ j : Fin m, ν j = K := by omega
    have hL0_u : IsUnit (L 0) := by
      by_contra hnu
      have hdetL0 : (L 0).det = 0 := by
        by_contra hne
        exact hnu ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
      have hev : (fun ζ ↦ (L ζ).det) =ᶠ[𝓝[≠] (0 : ℂ)] g := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds h0_mem),
          nhdsWithin_le_nhds hdet0, self_mem_nhdsWithin] with ζ hζb hζd hζ0
        have h1 : (L ζ).det * ζ ^ K = g ζ * ζ ^ K := by
          rw [← hsum_eq, hL_det ζ ⟨hζb, hζ0⟩, hζd, hsum_eq, mul_comm]
        exact mul_right_cancel₀ (pow_ne_zero K hζ0) h1
      have hLdet_cont : ContinuousAt (fun ζ ↦ (L ζ).det) 0 :=
        (differentiableOn_matrix_det hL_d).continuousOn.continuousAt (isOpen_ball.mem_nhds h0_mem)
      exact hg0
        ((eq_of_continuousAt_of_eventuallyEq_nhdsNE hLdet_cont hg_cont hev).symm.trans hdetL0)
    exact birkhoff_finish_of_isUnit_zero ht₁ hL_d hL_u hL0_u hN_d hN_u hfac hL_rel
  | succ s ih =>
    intro ν L M N hsum_le hs_le hL_d hL_u hM_d hM_u hN_d hN_u hfac hL_rel hL_det
    by_cases hL0_u : IsUnit (L 0)
    · exact birkhoff_finish_of_isUnit_zero ht₁ hL_d hL_u hL0_u hN_d hN_u hfac hL_rel
    · have hdetL0 : (L 0).det = 0 := by
        by_contra hne
        exact hL0_u ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
      obtain ⟨v, hv_ne, hLv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetL0
      let S : Finset (Fin m) := Finset.univ.filter fun j ↦ v j ≠ 0
      have hS_ne : S.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply hv_ne
        ext j
        by_contra hne
        have : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
        rw [hempty] at this
        exact Finset.notMem_empty j this
      obtain ⟨j₀, hj₀S, hj₀_min⟩ := Finset.exists_min_image S ν hS_ne
      have hvj₀ : v j₀ ≠ 0 := (Finset.mem_filter.mp hj₀S).2
      let Umat : ℂ → Matrix (Fin m) (Fin m) ℂ := fun w ↦
        ∑ r ∈ S.erase j₀,
          ((v r / v j₀) * w ^ (ν r - ν j₀)) • Matrix.single r j₀ (1 : ℂ)
      let E : ℂ → Matrix (Fin m) (Fin m) ℂ := fun w ↦ 1 + Umat w
      let Einv : ℂ → Matrix (Fin m) (Fin m) ℂ := fun w ↦ 1 - Umat w
      have hUmat_sq : ∀ w : ℂ, Umat w * Umat w = 0 := fun w ↦ by
        dsimp only [Umat]
        rw [Finset.sum_mul]
        refine Finset.sum_eq_zero fun r₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun r₂ hr₂ ↦ ?_
        have hr₂_ne : j₀ ≠ r₂ := (Finset.ne_of_mem_erase hr₂).symm
        have hsingle : Matrix.single r₁ j₀ (1 : ℂ) * Matrix.single r₂ j₀ (1 : ℂ) = 0 := by
          ext i k
          rw [Matrix.mul_apply, Matrix.zero_apply]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hj : j = j₀
          · subst hj; simp [Matrix.single_apply, hr₂_ne.symm]
          · simp [Matrix.single_apply, Ne.symm hj]
        rw [Matrix.smul_mul, Matrix.mul_smul, hsingle, smul_zero, smul_zero]
      have hE_mul_inv : ∀ w : ℂ, E w * Einv w = 1 := fun w ↦ by
        dsimp only [E, Einv]
        calc (1 + Umat w) * (1 - Umat w) = 1 - Umat w * Umat w := by noncomm_ring
          _ = 1 := by rw [hUmat_sq w, sub_zero]
      have hEinv_mul : ∀ w : ℂ, Einv w * E w = 1 := fun w ↦ by
        dsimp only [E, Einv]
        calc (1 - Umat w) * (1 + Umat w) = 1 - Umat w * Umat w := by noncomm_ring
          _ = 1 := by rw [hUmat_sq w, sub_zero]
      have hE_u : ∀ w : ℂ, IsUnit (E w) := fun w ↦
        Units.isUnit ⟨E w, Einv w, hE_mul_inv w, hEinv_mul w⟩
      have hEinv_u : ∀ w : ℂ, IsUnit (Einv w) := fun w ↦
        Units.isUnit ⟨Einv w, E w, hEinv_mul w, hE_mul_inv w⟩
      have hUmat_d : ∀ t : Set ℂ, DifferentiableOn ℂ Umat t := fun t ↦ by
        refine differentiableOn_matrix_iff.mpr fun i j ↦ ?_
        have heq : (fun w ↦ Umat w i j) = fun w ↦
            ∑ r ∈ S.erase j₀,
              ((v r / v j₀) * w ^ (ν r - ν j₀)) * Matrix.single r j₀ (1 : ℂ) i j :=
          funext fun w ↦ by
            simp only [Umat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        rw [heq]
        refine differentiableOn_finset_sum_aux fun r _ ↦ ?_
        exact ((differentiableOn_const _).mul
          (differentiableOn_id.pow (ν r - ν j₀))).mul (differentiableOn_const _)
      have hE_d : DifferentiableOn ℂ E U₂ := (differentiableOn_const 1).add (hUmat_d U₂)
      have hEinv_d : DifferentiableOn ℂ Einv U₁ := (differentiableOn_const 1).sub (hUmat_d U₁)
      let Cv : Matrix (Fin m) (Fin m) ℂ :=
        (1 : Matrix (Fin m) (Fin m) ℂ).updateCol j₀ (fun r ↦ v r / v j₀)
      have hCv_det : Cv.det = 1 := by rw [det_one_updateCol, div_self hvj₀]
      have hdiag_E : ∀ ζ : ℂ, ζ ≠ 0 →
          Matrix.diagonal (fun j : Fin m ↦ ζ ^ (ν j)) * E ζ⁻¹ =
            Cv * Matrix.diagonal (fun j : Fin m ↦ ζ ^ (ν j)) := fun ζ hζ ↦ by
        ext r j
        rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
        by_cases hj : j = j₀
        · subst hj
          simp only [Cv, Matrix.updateCol_self, E, Umat, Matrix.add_apply, Matrix.sum_apply,
            Matrix.smul_apply, smul_eq_mul]
          by_cases hrj : r = j
          · subst hrj
            have hsum0 : ∑ x ∈ S.erase r,
                (v x / v r) * (ζ⁻¹) ^ (ν x - ν r) * Matrix.single x r (1 : ℂ) r r = 0 :=
              Finset.sum_eq_zero fun x hx ↦ by
                have hne : x ≠ r := Finset.ne_of_mem_erase hx
                rw [Matrix.single_apply, ite_eq_right (by simp [hne]), mul_zero]
            rw [hsum0, Matrix.one_apply_eq, add_zero, mul_one, div_self hvj₀, one_mul]
          · rw [Matrix.one_apply_ne hrj, zero_add]
            by_cases hrS : r ∈ S
            · have hr_er : r ∈ S.erase j := Finset.mem_erase.mpr ⟨hrj, hrS⟩
              rw [Finset.sum_eq_single r]
              · have h1 : Matrix.single r j (1 : ℂ) r j = 1 := by simp
                rw [h1, mul_one]
                have hle : ν j ≤ ν r := hj₀_min r hrS
                have hpow : ζ ^ (ν r) * (ζ⁻¹) ^ (ν r - ν j) = ζ ^ (ν j) := by
                  have hsplit : ζ ^ (ν r) = ζ ^ (ν j) * ζ ^ (ν r - ν j) := by
                    rw [← pow_add, Nat.add_sub_cancel' hle]
                  rw [hsplit, mul_assoc, ← mul_pow, mul_inv_cancel₀ hζ, one_pow, mul_one]
                calc ζ ^ (ν r) * ((v r / v j) * (ζ⁻¹) ^ (ν r - ν j))
                    = (v r / v j) * (ζ ^ (ν r) * (ζ⁻¹) ^ (ν r - ν j)) := by ring
                  _ = (v r / v j) * ζ ^ (ν j) := by rw [hpow]
              · intro x _ hxr
                rw [Matrix.single_apply, ite_eq_right (by simp [hxr]), mul_zero]
              · intro h; exact absurd hr_er h
            · have hvr0 : v r = 0 := by
                by_contra hne
                exact hrS (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩)
              have hsum0 : ∑ x ∈ S.erase j,
                  (v x / v j) * (ζ⁻¹) ^ (ν x - ν j) * Matrix.single x j (1 : ℂ) r j = 0 :=
                Finset.sum_eq_zero fun x hx ↦ by
                  have hxr : x ≠ r := fun h ↦ hrS (h ▸ Finset.mem_of_mem_erase hx)
                  rw [Matrix.single_apply, ite_eq_right (by simp [hxr]), mul_zero]
              rw [hsum0, hvr0, zero_div, zero_mul, mul_zero]
        · simp only [Cv, Matrix.updateCol_ne hj, E, Umat, Matrix.add_apply, Matrix.sum_apply,
            Matrix.smul_apply, smul_eq_mul]
          have hsum0 : ∑ x ∈ S.erase j₀,
              ((v x / v j₀) * (ζ⁻¹) ^ (ν x - ν j₀)) *
                Matrix.single x j₀ (1 : ℂ) r j = 0 :=
            Finset.sum_eq_zero fun x _ ↦ by
              rw [Matrix.single_apply, ite_eq_right (by simp [Ne.symm hj]), mul_zero]
          rw [hsum0, add_zero]
          by_cases hrj : r = j
          · subst hrj; simp
          · simp [hrj]
      let L₁ : ℂ → Matrix (Fin m) (Fin m) ℂ := fun ζ ↦ L ζ * Cv
      have hL₁_d : DifferentiableOn ℂ L₁ (ball (0 : ℂ) t₁⁻¹) :=
        hL_d.mul (differentiableOn_const Cv)
      have hL₁_0 : ∀ i : Fin m, L₁ 0 i j₀ = 0 := fun i ↦ by
        change (L 0 * Cv) i j₀ = 0
        rw [Matrix.mul_apply]
        have heq : ∑ r : Fin m, L 0 i r * Cv r j₀ = (v j₀)⁻¹ * (L 0 *ᵥ v) i := by
          simp only [Cv, Matrix.updateCol_self, Matrix.mulVec, dotProduct, Finset.mul_sum,
            div_eq_mul_inv]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
        rw [heq, hLv]; simp
      let L' : ℂ → Matrix (Fin m) (Fin m) ℂ := fun ζ ↦ Matrix.of fun i j ↦
        if j = j₀ then dslope (fun z ↦ L₁ z i j₀) 0 ζ else L₁ ζ i j
      have hL'_d : DifferentiableOn ℂ L' (ball (0 : ℂ) t₁⁻¹) := by
        refine differentiableOn_matrix_iff.mpr fun i j ↦ ?_
        by_cases hj : j = j₀
        · subst hj
          have heq : (fun ζ ↦ L' ζ i j) = dslope (fun z ↦ L₁ z i j) 0 :=
            funext fun ζ ↦ by simp [L']
          rw [heq]
          exact (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0_mem)).mpr
            (differentiableOn_matrix_iff.mp hL₁_d i j)
        · have heq : (fun ζ ↦ L' ζ i j) = fun ζ ↦ L₁ ζ i j :=
            funext fun ζ ↦ by simp [L', hj]
          rw [heq]
          exact differentiableOn_matrix_iff.mp hL₁_d i j
      let D0 : ℂ → Matrix (Fin m) (Fin m) ℂ := fun ζ ↦
        Matrix.diagonal (Function.update (fun _ : Fin m ↦ (1 : ℂ)) j₀ ζ)
      have hL'_mul : ∀ ζ : ℂ, L' ζ * D0 ζ = L ζ * Cv := fun ζ ↦ by
        ext i j
        rw [Matrix.mul_diagonal]
        by_cases hj : j = j₀
        · subst hj
          simp only [L', Matrix.of_apply, ↓reduceIte, Function.update_self]
          have hds := sub_smul_dslope (fun z ↦ L₁ z i j) 0 ζ
          rw [sub_zero, smul_eq_mul, hL₁_0 i, sub_zero, mul_comm] at hds
          exact hds
        · simp [L', L₁, hj]
      have hD0_det : ∀ ζ : ℂ, (D0 ζ).det = ζ := fun ζ ↦ by
        rw [Matrix.det_diagonal, Finset.prod_eq_single j₀]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      let ν' : Fin m → ℕ := Function.update ν j₀ (ν j₀ + 1)
      have hsum_ν' : ∑ j : Fin m, ν' j = (∑ j : Fin m, ν j) + 1 := by
        dsimp only [ν']
        rw [Finset.sum_update_of_mem (Finset.mem_univ j₀), Finset.sdiff_singleton_eq_erase]
        have h1 := Finset.add_sum_erase Finset.univ ν (Finset.mem_univ j₀)
        omega
      have hD0_diag : ∀ ζ : ℂ,
          D0 ζ * Matrix.diagonal (fun j : Fin m ↦ ζ ^ (ν j)) =
            Matrix.diagonal (fun j : Fin m ↦ ζ ^ (ν' j)) := fun ζ ↦ by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1
        ext j
        by_cases hj : j = j₀
        · subst hj; simp [ν', pow_succ']
        · simp [ν', hj]
      let M' : ℂ → Matrix (Fin m) (Fin m) ℂ := fun w ↦ M w * E w
      let N' : ℂ → Matrix (Fin m) (Fin m) ℂ := fun w ↦ Einv w * N w
      have hL'_rel : ∀ ζ ∈ ball (0 : ℂ) t₁⁻¹ \ {0},
          L' ζ * Matrix.diagonal (fun j : Fin m ↦ ζ ^ (ν' j)) = ζ ^ d • M' ζ⁻¹ :=
        fun ζ hζ ↦ by
        calc L' ζ * Matrix.diagonal (fun j : Fin m ↦ ζ ^ (ν' j))
            = L' ζ * (D0 ζ * Matrix.diagonal (fun j : Fin m ↦ ζ ^ (ν j))) := by rw [hD0_diag]
          _ = (L' ζ * D0 ζ) * Matrix.diagonal (fun j : Fin m ↦ ζ ^ (ν j)) := by
              simp only [Matrix.mul_assoc]
          _ = L ζ * (Cv * Matrix.diagonal (fun j : Fin m ↦ ζ ^ (ν j))) := by
              rw [hL'_mul, Matrix.mul_assoc]
          _ = L ζ * (Matrix.diagonal (fun j : Fin m ↦ ζ ^ (ν j)) * E ζ⁻¹) := by
              rw [hdiag_E ζ hζ.2]
          _ = (L ζ * Matrix.diagonal (fun j : Fin m ↦ ζ ^ (ν j))) * E ζ⁻¹ := by
              simp only [Matrix.mul_assoc]
          _ = (ζ ^ d • M ζ⁻¹) * E ζ⁻¹ := by rw [hL_rel ζ hζ]
          _ = ζ ^ d • M' ζ⁻¹ := by dsimp only [M']; rw [Matrix.smul_mul]
      have hL'_det : ∀ ζ ∈ ball (0 : ℂ) t₁⁻¹ \ {0},
          (L' ζ).det * ζ ^ (∑ j : Fin m, ν' j) = (M_inf0 ζ).det := fun ζ hζ ↦ by
        calc (L' ζ).det * ζ ^ (∑ j : Fin m, ν' j)
            = ((L' ζ).det * ζ) * ζ ^ (∑ j : Fin m, ν j) := by
                rw [hsum_ν', pow_succ]; ring
          _ = (L' ζ * D0 ζ).det * ζ ^ (∑ j : Fin m, ν j) := by
                rw [Matrix.det_mul, hD0_det]
          _ = (L ζ * Cv).det * ζ ^ (∑ j : Fin m, ν j) := by rw [hL'_mul]
          _ = (L ζ).det * ζ ^ (∑ j : Fin m, ν j) := by
                rw [Matrix.det_mul, hCv_det, mul_one]
          _ = (M_inf0 ζ).det := hL_det ζ hζ
      have hL'_u : ∀ ζ ∈ ball (0 : ℂ) t₁⁻¹ \ {0}, IsUnit (L' ζ) := fun ζ hζ ↦ by
        have hLu := hL_u ζ hζ
        have hdet_ne : (L' ζ).det * ζ ≠ 0 := by
          have h1 : (L' ζ).det * ζ = (L' ζ * D0 ζ).det := by rw [Matrix.det_mul, hD0_det]
          rw [h1, hL'_mul, Matrix.det_mul, hCv_det, mul_one]
          exact ((Matrix.isUnit_iff_isUnit_det _).mp hLu).ne_zero
        exact (Matrix.isUnit_iff_isUnit_det _).mpr
          (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hdet_ne))
      have hsum'_le : ∑ j : Fin m, ν' j ≤ K := by
        by_contra hgt
        push Not at hgt
        let r : ℕ := (∑ j : Fin m, ν' j) - K
        have hr_pos : 0 < r := Nat.sub_pos_of_lt hgt
        have hpow_split : ∑ j : Fin m, ν' j = K + r := by omega
        have hev : (fun ζ ↦ (L' ζ).det * ζ ^ r) =ᶠ[𝓝[≠] (0 : ℂ)] g := by
          filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds h0_mem),
            nhdsWithin_le_nhds hdet0, self_mem_nhdsWithin] with ζ hζb hζd hζ0
          have h1 : (L' ζ).det * ζ ^ r * ζ ^ K = g ζ * ζ ^ K := by
            calc (L' ζ).det * ζ ^ r * ζ ^ K
                = (L' ζ).det * ζ ^ (∑ j : Fin m, ν' j) := by rw [hpow_split, pow_add]; ring
              _ = (M_inf0 ζ).det := hL'_det ζ ⟨hζb, hζ0⟩
              _ = g ζ * ζ ^ K := by rw [hζd]; ring
          exact mul_right_cancel₀ (pow_ne_zero K hζ0) h1
        have hcont : ContinuousAt (fun ζ ↦ (L' ζ).det * ζ ^ r) 0 :=
          ((differentiableOn_matrix_det hL'_d).continuousOn.continuousAt
            (isOpen_ball.mem_nhds h0_mem)).mul (continuous_pow r).continuousAt
        have heq0 := eq_of_continuousAt_of_eventuallyEq_nhdsNE hcont hg_cont hev
        rw [zero_pow (Nat.ne_of_gt hr_pos), mul_zero] at heq0
        exact hg0 heq0.symm
      have hs'_le : K - ∑ j : Fin m, ν' j ≤ s := by omega
      have hfac' : ∀ w ∈ U₁ ∩ U₂, G w = M' w * N' w := fun w hw ↦ by
        dsimp only [M', N']
        calc G w = M w * N w := hfac w hw
          _ = M w * (E w * Einv w) * N w := by rw [hE_mul_inv, Matrix.mul_one]
          _ = (M w * E w) * (Einv w * N w) := by simp only [Matrix.mul_assoc]
      exact ih ν' L' M' N' hsum'_le hs'_le hL'_d hL'_u (hM_d.mul hE_d)
        (fun w hw ↦ (hM_u w hw).mul (hE_u w)) (hEinv_d.mul hN_d)
        (fun w hw ↦ (hEinv_u w).mul (hN_u w hw)) hfac' hL'_rel hL'_det

/-- Grothendieck column reduction at `ζ = 0`, converting a zero-free outer factor `M` with
meromorphic behavior at infinity into a Birkhoff factorization on `{t₁ < ‖w‖ < t₂}`. -/
theorem exists_grothendieck_reduction_at_zero {m : ℕ} {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht : t₁ < t₂)
    {G : ℂ → Matrix (Fin m) (Fin m) ℂ}
    {d : ℕ} {M N M_inf : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hM_diff : DifferentiableOn ℂ M {w : ℂ | t₁ < ‖w‖})
    (hM_unit : ∀ w ∈ {w : ℂ | t₁ < ‖w‖}, IsUnit (M w))
    (hN_diff : DifferentiableOn ℂ N (ball (0 : ℂ) t₂))
    (hN_unit : ∀ w ∈ ball (0 : ℂ) t₂, IsUnit (N w))
    (hfac : ∀ w ∈ ball (0 : ℂ) t₂ ∩ {w : ℂ | t₁ < ‖w‖}, G w = M w * N w)
    (hMinf_diff : DifferentiableOn ℂ M_inf (ball (0 : ℂ) t₁⁻¹))
    (hMinf_eq : ∀ ζ ∈ ball (0 : ℂ) t₁⁻¹ \ {0}, M_inf ζ = ζ ^ d • M ζ⁻¹) :
    ∃ (k : Fin m → ℤ) (Gp Gm : ℂ → Matrix (Fin m) (Fin m) ℂ),
      DifferentiableOn ℂ Gp (ball (0 : ℂ) t₂) ∧
      (∀ w ∈ ball (0 : ℂ) t₂, IsUnit (Gp w)) ∧
      DifferentiableOn ℂ Gm (ball (0 : ℂ) t₁⁻¹) ∧
      (∀ ζ ∈ ball (0 : ℂ) t₁⁻¹, IsUnit (Gm ζ)) ∧
      (∀ w ∈ ball (0 : ℂ) t₂ ∩ {w : ℂ | t₁ < ‖w‖},
        G w = Gm w⁻¹ * Matrix.diagonal (fun j ↦ w ^ (k j)) * Gp w) := by
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) t₁⁻¹ := mem_ball_self (inv_pos.mpr ht₁)
  have hMinf_u : ∀ ζ ∈ ball (0 : ℂ) t₁⁻¹ \ {0}, IsUnit (M_inf ζ) := fun ζ hζ ↦ by
    rw [hMinf_eq ζ hζ, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, isUnit_iff_ne_zero]
    have hζ0 : ζ ≠ 0 := hζ.2
    have hinv_mem : ζ⁻¹ ∈ {w : ℂ | t₁ < ‖w‖} := by
      change t₁ < ‖ζ⁻¹‖
      rw [norm_inv]
      have hlt : ‖ζ‖ < t₁⁻¹ := by simpa [mem_ball_zero_iff] using hζ.1
      simpa [inv_inv] using inv_strictAnti₀ (norm_pos_iff.mpr hζ0) hlt
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero d hζ0))
      ((Matrix.isUnit_iff_isUnit_det _).mp (hM_unit ζ⁻¹ hinv_mem)).ne_zero
  have hf_an : AnalyticAt ℂ (fun ζ ↦ (M_inf ζ).det) 0 :=
    (differentiableOn_matrix_det hMinf_diff).analyticAt (isOpen_ball.mem_nhds h0_mem)
  have hf_nzero : ∃ᶠ ζ in 𝓝 (0 : ℂ), (M_inf ζ).det ≠ 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hU
    let r : ℝ := min (ρ / 2) (t₁⁻¹ / 2)
    have hr : 0 < r := lt_min (half_pos hρ) (half_pos (inv_pos.mpr ht₁))
    refine ⟨(r : ℂ), hball ?_, ?_⟩
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hρ)
    · have hmem : (r : ℂ) ∈ ball (0 : ℂ) t₁⁻¹ \ {0} :=
        ⟨by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.le]
            exact (min_le_right _ _).trans_lt (half_lt_self (inv_pos.mpr ht₁)),
          Complex.ofReal_ne_zero.mpr hr.ne'⟩
      exact ((Matrix.isUnit_iff_isUnit_det _).mp (hMinf_u (r : ℂ) hmem)).ne_zero
  have hf_not_ev : ¬ ∀ᶠ ζ in 𝓝 (0 : ℂ), (M_inf ζ).det = 0 := fun h ↦
    (hf_nzero.and_eventually h).exists.elim fun _ h' ↦ h'.1 h'.2
  obtain ⟨K, g, hg_an, hg0, hdet0⟩ :=
    hf_an.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hf_not_ev
  have hdet0' : ∀ᶠ ζ in 𝓝 (0 : ℂ), (M_inf ζ).det = ζ ^ K * g ζ := by
    filter_upwards [hdet0] with ζ hζ
    simpa [sub_zero, smul_eq_mul] using hζ
  exact exists_grothendieck_reduction_step ht₁ ht d K hg_an.continuousAt hg0 hdet0' K
    (fun _ ↦ 0) M_inf M N (by simp) (by simp) hMinf_diff hMinf_u hM_diff hM_unit hN_diff hN_unit
    hfac (fun ζ hζ ↦ by simp [hMinf_eq ζ hζ]) (fun ζ _ ↦ by simp)

/-! ### Step D: Analytic continuation to the full annulus -/
/-- Analytically continues a Birkhoff factorization from a subannulus `{t₁ < ‖w‖ < t₂}` to the
full annulus `{r₁ < ‖w‖ < r₂}`. -/
theorem extend_birkhoff_factorization_on_annulus {m : ℕ} {r₁ t₁ t₂ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hrt₁ : r₁ < t₁) (ht₁₂ : t₁ < t₂) (ht₂r : t₂ < r₂)
    {G : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hG_diff : DifferentiableOn ℂ G {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂})
    (hG_unit : ∀ w, r₁ < ‖w‖ → ‖w‖ < r₂ → IsUnit (G w))
    {k : Fin m → ℤ} {Gp₀ Gm₀ : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hGp₀_d : DifferentiableOn ℂ Gp₀ (ball (0 : ℂ) t₂))
    (hGp₀_u : ∀ w ∈ ball (0 : ℂ) t₂, IsUnit (Gp₀ w))
    (hGm₀_d : DifferentiableOn ℂ Gm₀ (ball (0 : ℂ) t₁⁻¹))
    (hGm₀_u : ∀ ζ ∈ ball (0 : ℂ) t₁⁻¹, IsUnit (Gm₀ ζ))
    (hfac₀ : ∀ w ∈ ball (0 : ℂ) t₂ ∩ {w : ℂ | t₁ < ‖w‖},
      G w = Gm₀ w⁻¹ * Matrix.diagonal (fun j ↦ w ^ (k j)) * Gp₀ w) :
    ∃ (Gp Gm : ℂ → Matrix (Fin m) (Fin m) ℂ),
      DifferentiableOn ℂ Gp (ball (0 : ℂ) r₂) ∧
      (∀ w ∈ ball (0 : ℂ) r₂, IsUnit (Gp w)) ∧
      DifferentiableOn ℂ Gm (ball (0 : ℂ) r₁⁻¹) ∧
      (∀ ζ ∈ ball (0 : ℂ) r₁⁻¹, IsUnit (Gm ζ)) ∧
      (∀ w, r₁ < ‖w‖ → ‖w‖ < r₂ →
        G w = Gm w⁻¹ * Matrix.diagonal (fun j ↦ w ^ (k j)) * Gp w) := by
  have ht₁_pos : 0 < t₁ := hr₁.trans hrt₁
  have ht₂_pos : 0 < t₂ := ht₁_pos.trans ht₁₂
  let A : Set ℂ := {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂}
  let Gp : ℂ → Matrix (Fin m) (Fin m) ℂ := fun w ↦
    if ‖w‖ < t₂ then Gp₀ w
    else Matrix.diagonal (fun j ↦ w ^ (-k j)) * (Gm₀ w⁻¹)⁻¹ * G w
  let Gm : ℂ → Matrix (Fin m) (Fin m) ℂ := fun ζ ↦
    if ‖ζ‖ < t₁⁻¹ then Gm₀ ζ
    else G ζ⁻¹ * (Gp₀ ζ⁻¹)⁻¹ * Matrix.diagonal (fun j ↦ ζ ^ (k j))
  have hGp_eq_outer : ∀ w : ℂ, t₁ < ‖w‖ → ‖w‖ < r₂ →
      Gp w = Matrix.diagonal (fun j ↦ w ^ (-k j)) * (Gm₀ w⁻¹)⁻¹ * G w :=
    fun w hw1 hw2 ↦ by
    dsimp only [Gp]
    split_ifs with hlt
    · have hw0 : w ≠ 0 := norm_pos_iff.mp (ht₁_pos.trans hw1)
      have hwinv : w⁻¹ ∈ ball (0 : ℂ) t₁⁻¹ := by
        rw [mem_ball_zero_iff, norm_inv]; exact inv_strictAnti₀ ht₁_pos hw1
      have hGmu := (Matrix.isUnit_iff_isUnit_det _).mp (hGm₀_u w⁻¹ hwinv)
      have hf := hfac₀ w ⟨by simpa [mem_ball_zero_iff] using hlt, hw1⟩
      calc Gp₀ w = 1 * Gp₀ w := (Matrix.one_mul _).symm
        _ = (Matrix.diagonal (fun j ↦ w ^ (-k j)) * Matrix.diagonal (fun j ↦ w ^ (k j))) *
              Gp₀ w := by rw [diagonal_zpow_neg_mul k hw0]
        _ = Matrix.diagonal (fun j ↦ w ^ (-k j)) * ((Gm₀ w⁻¹)⁻¹ * Gm₀ w⁻¹) *
              Matrix.diagonal (fun j ↦ w ^ (k j)) * Gp₀ w := by
            rw [Matrix.nonsing_inv_mul _ hGmu, Matrix.mul_one]
        _ = Matrix.diagonal (fun j ↦ w ^ (-k j)) * (Gm₀ w⁻¹)⁻¹ *
              (Gm₀ w⁻¹ * Matrix.diagonal (fun j ↦ w ^ (k j)) * Gp₀ w) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun j ↦ w ^ (-k j)) * (Gm₀ w⁻¹)⁻¹ * G w := by rw [← hf]
    · rfl
  have hGm_eq_outer : ∀ ζ : ℂ, t₂⁻¹ < ‖ζ‖ → ‖ζ‖ < r₁⁻¹ →
      Gm ζ = G ζ⁻¹ * (Gp₀ ζ⁻¹)⁻¹ * Matrix.diagonal (fun j ↦ ζ ^ (k j)) :=
    fun ζ hζ1 hζ2 ↦ by
    dsimp only [Gm]
    split_ifs with hlt
    · have hζ0 : ζ ≠ 0 := norm_pos_iff.mp ((inv_pos.mpr ht₂_pos).trans hζ1)
      have hw0 : ζ⁻¹ ≠ 0 := inv_ne_zero hζ0
      have hlt2 : ‖ζ⁻¹‖ < t₂ := by
        rw [norm_inv]; simpa [inv_inv] using inv_strictAnti₀ (inv_pos.mpr ht₂_pos) hζ1
      have hgt1 : t₁ < ‖ζ⁻¹‖ := by
        rw [norm_inv]; simpa [inv_inv] using inv_strictAnti₀ (norm_pos_iff.mpr hζ0) hlt
      have hGpu := (Matrix.isUnit_iff_isUnit_det _).mp
        (hGp₀_u ζ⁻¹ (by simpa [mem_ball_zero_iff] using hlt2))
      have hf := hfac₀ ζ⁻¹ ⟨by simpa [mem_ball_zero_iff] using hlt2, hgt1⟩
      rw [inv_inv] at hf
      have hdiag : Matrix.diagonal (fun j ↦ (ζ⁻¹) ^ (k j)) *
          Matrix.diagonal (fun j ↦ ζ ^ (k j)) = 1 := by
        have hrew : (fun j : Fin m ↦ ζ ^ (k j)) = fun j : Fin m ↦ (ζ⁻¹) ^ (-k j) :=
          funext fun j ↦ by rw [zpow_neg, inv_zpow, inv_inv]
        rw [hrew]
        exact diagonal_zpow_mul_neg k hw0
      calc Gm₀ ζ = Gm₀ ζ * 1 := (Matrix.mul_one _).symm
        _ = Gm₀ ζ * (Matrix.diagonal (fun j ↦ (ζ⁻¹) ^ (k j)) *
              Matrix.diagonal (fun j ↦ ζ ^ (k j))) := by rw [hdiag]
        _ = Gm₀ ζ * Matrix.diagonal (fun j ↦ (ζ⁻¹) ^ (k j)) *
              (Gp₀ ζ⁻¹ * (Gp₀ ζ⁻¹)⁻¹) * Matrix.diagonal (fun j ↦ ζ ^ (k j)) := by
            rw [Matrix.mul_nonsing_inv _ hGpu, Matrix.mul_one, Matrix.mul_assoc]
        _ = (Gm₀ ζ * Matrix.diagonal (fun j ↦ (ζ⁻¹) ^ (k j)) * Gp₀ ζ⁻¹) *
              (Gp₀ ζ⁻¹)⁻¹ * Matrix.diagonal (fun j ↦ ζ ^ (k j)) := by
            simp only [Matrix.mul_assoc]
        _ = G ζ⁻¹ * (Gp₀ ζ⁻¹)⁻¹ * Matrix.diagonal (fun j ↦ ζ ^ (k j)) := by rw [← hf]
    · rfl
  have hGp_d : DifferentiableOn ℂ Gp (ball (0 : ℂ) r₂) := fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw
    by_cases hlt : ‖w‖ < t₂
    · have h1 : DifferentiableOn ℂ Gp (ball (0 : ℂ) t₂) :=
        hGp₀_d.congr fun z hz ↦ by
          have hzlt : ‖z‖ < t₂ := by simpa [mem_ball_zero_iff] using hz
          simp [Gp, hzlt]
      exact (h1.differentiableAt (isOpen_ball.mem_nhds
        (by simpa [mem_ball_zero_iff] using hlt))).differentiableWithinAt
    · have hgt : t₁ < ‖w‖ := ht₁₂.trans_le (not_lt.mp hlt)
      let V : Set ℂ := {z : ℂ | t₁ < ‖z‖ ∧ ‖z‖ < r₂}
      have hV_open : IsOpen V :=
        (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)
      have hmaps : MapsTo Inv.inv V (ball (0 : ℂ) t₁⁻¹) := fun z hz ↦ by
        rw [mem_ball_zero_iff, norm_inv]; exact inv_strictAnti₀ ht₁_pos hz.1
      have hGmc : DifferentiableOn ℂ (fun z ↦ (Gm₀ z⁻¹)⁻¹) V :=
        differentiableOn_matrix_inv
          (differentiableOn_matrix_comp_inv hGm₀_d
            (fun z hz ↦ norm_pos_iff.mp (ht₁_pos.trans hz.1)) hmaps)
          (fun z hz ↦ hGm₀_u z⁻¹ (hmaps hz))
      have hV_d : DifferentiableOn ℂ Gp V :=
        (((differentiableOn_diagonal_zpow (fun j ↦ -k j)
          (fun z (hz : z ∈ V) ↦ norm_pos_iff.mp (ht₁_pos.trans hz.1))).mul hGmc).mul
          (hG_diff.mono fun z hz ↦ ⟨hrt₁.trans hz.1, hz.2⟩)).congr
          fun z hz ↦ hGp_eq_outer z hz.1 hz.2
      exact (hV_d.differentiableAt (hV_open.mem_nhds ⟨hgt, hw⟩)).differentiableWithinAt
  have hGp_u : ∀ w ∈ ball (0 : ℂ) r₂, IsUnit (Gp w) := fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw
    by_cases hlt : ‖w‖ < t₂
    · simpa [Gp, hlt] using hGp₀_u w (by simpa [mem_ball_zero_iff] using hlt)
    · have hgt : t₁ < ‖w‖ := ht₁₂.trans_le (not_lt.mp hlt)
      rw [hGp_eq_outer w hgt hw]
      have hw0 : w ≠ 0 := norm_pos_iff.mp (ht₁_pos.trans hgt)
      have hwinv : w⁻¹ ∈ ball (0 : ℂ) t₁⁻¹ := by
        rw [mem_ball_zero_iff, norm_inv]; exact inv_strictAnti₀ ht₁_pos hgt
      have hGmu := (Matrix.isUnit_iff_isUnit_det _).mp (hGm₀_u w⁻¹ hwinv)
      have hGmiu : IsUnit (Gm₀ w⁻¹)⁻¹ :=
        Units.isUnit ⟨(Gm₀ w⁻¹)⁻¹, Gm₀ w⁻¹, Matrix.nonsing_inv_mul _ hGmu,
          Matrix.mul_nonsing_inv _ hGmu⟩
      exact ((isUnit_diagonal_zpow (fun j ↦ -k j) hw0).mul hGmiu).mul
        (hG_unit w (hrt₁.trans hgt) hw)
  have hGm_d : DifferentiableOn ℂ Gm (ball (0 : ℂ) r₁⁻¹) := fun ζ hζ ↦ by
    rw [mem_ball_zero_iff] at hζ
    by_cases hlt : ‖ζ‖ < t₁⁻¹
    · have h1 : DifferentiableOn ℂ Gm (ball (0 : ℂ) t₁⁻¹) :=
        hGm₀_d.congr fun z hz ↦ by
          have hzlt : ‖z‖ < t₁⁻¹ := by simpa [mem_ball_zero_iff] using hz
          simp [Gm, hzlt]
      exact (h1.differentiableAt (isOpen_ball.mem_nhds
        (by simpa [mem_ball_zero_iff] using hlt))).differentiableWithinAt
    · have hgt : t₂⁻¹ < ‖ζ‖ :=
        (inv_strictAnti₀ ht₁_pos ht₁₂).trans_le (not_lt.mp hlt)
      let W : Set ℂ := {z : ℂ | t₂⁻¹ < ‖z‖ ∧ ‖z‖ < r₁⁻¹}
      have hW_open : IsOpen W :=
        (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)
      have hmapsA : MapsTo Inv.inv W A := fun z hz ↦ by
        have hz0 : 0 < ‖z‖ := (inv_pos.mpr ht₂_pos).trans hz.1
        refine ⟨?_, ?_⟩
        · rw [norm_inv]; simpa [inv_inv] using inv_strictAnti₀ hz0 hz.2
        · rw [norm_inv]
          have hlt2 : ‖z‖⁻¹ < t₂ := by
            simpa [inv_inv] using inv_strictAnti₀ (inv_pos.mpr ht₂_pos) hz.1
          exact hlt2.trans ht₂r
      have hmapsU1 : MapsTo Inv.inv W (ball (0 : ℂ) t₂) := fun z hz ↦ by
        rw [mem_ball_zero_iff, norm_inv]
        simpa [inv_inv] using inv_strictAnti₀ (inv_pos.mpr ht₂_pos) hz.1
      have hGpc : DifferentiableOn ℂ (fun z ↦ (Gp₀ z⁻¹)⁻¹) W :=
        differentiableOn_matrix_inv
          (differentiableOn_matrix_comp_inv hGp₀_d
            (fun z hz ↦ norm_pos_iff.mp ((inv_pos.mpr ht₂_pos).trans hz.1)) hmapsU1)
          (fun z hz ↦ hGp₀_u z⁻¹ (hmapsU1 hz))
      have hGc : DifferentiableOn ℂ (fun z ↦ G z⁻¹) W :=
        differentiableOn_matrix_comp_inv hG_diff
          (fun z hz ↦ norm_pos_iff.mp ((inv_pos.mpr ht₂_pos).trans hz.1)) hmapsA
      have hW_d : DifferentiableOn ℂ Gm W :=
        ((hGc.mul hGpc).mul (differentiableOn_diagonal_zpow k
          (fun z (hz : z ∈ W) ↦ norm_pos_iff.mp ((inv_pos.mpr ht₂_pos).trans hz.1)))).congr
          fun z hz ↦ hGm_eq_outer z hz.1 hz.2
      exact (hW_d.differentiableAt (hW_open.mem_nhds ⟨hgt, hζ⟩)).differentiableWithinAt
  have hGm_u : ∀ ζ ∈ ball (0 : ℂ) r₁⁻¹, IsUnit (Gm ζ) := fun ζ hζ ↦ by
    rw [mem_ball_zero_iff] at hζ
    by_cases hlt : ‖ζ‖ < t₁⁻¹
    · simpa [Gm, hlt] using hGm₀_u ζ (by simpa [mem_ball_zero_iff] using hlt)
    · have hgt : t₂⁻¹ < ‖ζ‖ :=
        (inv_strictAnti₀ ht₁_pos ht₁₂).trans_le (not_lt.mp hlt)
      rw [hGm_eq_outer ζ hgt hζ]
      have hζ0 : ζ ≠ 0 := norm_pos_iff.mp ((inv_pos.mpr ht₂_pos).trans hgt)
      have hlt2 : ‖ζ⁻¹‖ < t₂ := by
        rw [norm_inv]; simpa [inv_inv] using inv_strictAnti₀ (inv_pos.mpr ht₂_pos) hgt
      have hgt1 : r₁ < ‖ζ⁻¹‖ := by
        rw [norm_inv]; simpa [inv_inv] using inv_strictAnti₀ (norm_pos_iff.mpr hζ0) hζ
      have hGpu := (Matrix.isUnit_iff_isUnit_det _).mp
        (hGp₀_u ζ⁻¹ (by simpa [mem_ball_zero_iff] using hlt2))
      have hGpiu : IsUnit (Gp₀ ζ⁻¹)⁻¹ :=
        Units.isUnit ⟨(Gp₀ ζ⁻¹)⁻¹, Gp₀ ζ⁻¹, Matrix.nonsing_inv_mul _ hGpu,
          Matrix.mul_nonsing_inv _ hGpu⟩
      exact ((hG_unit ζ⁻¹ hgt1 (hlt2.trans ht₂r)).mul hGpiu).mul
        (isUnit_diagonal_zpow k hζ0)
  refine ⟨Gp, Gm, hGp_d, hGp_u, hGm_d, hGm_u, fun w hw1 hw2 ↦ ?_⟩
  have hw0 : w ≠ 0 := norm_pos_iff.mp (hr₁.trans hw1)
  by_cases hlt2 : ‖w‖ < t₂
  · by_cases hgt1 : t₁ < ‖w‖
    · have hwinv_lt : ‖w⁻¹‖ < t₁⁻¹ := by
        rw [norm_inv]; exact inv_strictAnti₀ ht₁_pos hgt1
      dsimp only [Gp, Gm]
      rw [ite_eq_left hlt2, ite_eq_left hwinv_lt]
      exact hfac₀ w ⟨by simpa [mem_ball_zero_iff] using hlt2, hgt1⟩
    · have hle1 : ‖w‖ ≤ t₁ := not_lt.mp hgt1
      have hwinv_ge : t₁⁻¹ ≤ ‖w⁻¹‖ := by
        rw [norm_inv]; exact inv_anti₀ (hr₁.trans hw1) hle1
      have hGpeq : Gp w = Gp₀ w := by simp [Gp, hlt2]
      have hGmeq :
          Gm w⁻¹ = G w * (Gp₀ w)⁻¹ * Matrix.diagonal (fun j ↦ (w⁻¹) ^ (k j)) := by
        have hnot : ¬ ‖w⁻¹‖ < t₁⁻¹ := not_lt.mpr hwinv_ge
        dsimp only [Gm]
        rw [ite_eq_right hnot, inv_inv]
      have hGpu := (Matrix.isUnit_iff_isUnit_det _).mp
        (hGp₀_u w (by simpa [mem_ball_zero_iff] using hlt2))
      have hdiag : Matrix.diagonal (fun j ↦ (w⁻¹) ^ (k j)) *
          Matrix.diagonal (fun j ↦ w ^ (k j)) = 1 := by
        have hrew : (fun j : Fin m ↦ (w⁻¹) ^ (k j)) = fun j : Fin m ↦ w ^ (-k j) :=
          funext fun j ↦ by rw [inv_zpow, zpow_neg]
        rw [hrew]
        exact diagonal_zpow_neg_mul k hw0
      rw [hGpeq, hGmeq]
      calc G w = G w * ((Gp₀ w)⁻¹ * Gp₀ w) := by
            rw [Matrix.nonsing_inv_mul _ hGpu, Matrix.mul_one]
        _ = G w * (Gp₀ w)⁻¹ *
              (Matrix.diagonal (fun j ↦ (w⁻¹) ^ (k j)) *
                Matrix.diagonal (fun j ↦ w ^ (k j))) * Gp₀ w := by
            rw [hdiag, Matrix.mul_one, Matrix.mul_assoc]
        _ = G w * (Gp₀ w)⁻¹ * Matrix.diagonal (fun j ↦ (w⁻¹) ^ (k j)) *
              Matrix.diagonal (fun j ↦ w ^ (k j)) * Gp₀ w := by
            simp only [Matrix.mul_assoc]
  · have hge2 : t₂ ≤ ‖w‖ := not_lt.mp hlt2
    have hgt1 : t₁ < ‖w‖ := ht₁₂.trans_le hge2
    have hwinv_lt : ‖w⁻¹‖ < t₁⁻¹ := by
      rw [norm_inv]; exact inv_strictAnti₀ ht₁_pos hgt1
    have hGmeq : Gm w⁻¹ = Gm₀ w⁻¹ := by dsimp only [Gm]; rw [ite_eq_left hwinv_lt]
    have hGpeq : Gp w = Matrix.diagonal (fun j ↦ w ^ (-k j)) * (Gm₀ w⁻¹)⁻¹ * G w :=
      hGp_eq_outer w hgt1 hw2
    have hGmu := (Matrix.isUnit_iff_isUnit_det _).mp
      (hGm₀_u w⁻¹ (by simpa [mem_ball_zero_iff] using hwinv_lt))
    rw [hGmeq, hGpeq]
    calc G w = (Gm₀ w⁻¹ * (Gm₀ w⁻¹)⁻¹) * G w := by
          rw [Matrix.mul_nonsing_inv _ hGmu, Matrix.one_mul]
      _ = Gm₀ w⁻¹ *
            (Matrix.diagonal (fun j ↦ w ^ (k j)) * Matrix.diagonal (fun j ↦ w ^ (-k j))) *
            (Gm₀ w⁻¹)⁻¹ * G w := by rw [diagonal_zpow_mul_neg k hw0, Matrix.mul_one]
      _ = Gm₀ w⁻¹ * Matrix.diagonal (fun j ↦ w ^ (k j)) *
            (Matrix.diagonal (fun j ↦ w ^ (-k j)) * (Gm₀ w⁻¹)⁻¹ * G w) := by
          simp only [Matrix.mul_assoc]

end TauCeti.RiemannSurface.MeromorphicFunction

end

end

section

section

set_option maxHeartbeats 1000000

open scoped Matrix Matrix.Norms.Operator Topology Polynomial

open Bornology Complex Filter Metric Set

namespace TauCeti.RiemannSurface.MeromorphicFunction

attribute [local instance] Matrix.linftyOpTopologicalSpace

noncomputable def entryEvalCLM_BirkhoffFactorization {m : ℕ} (i j : Fin m) : Matrix (Fin m) (Fin m) ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun A ↦ by
      change ‖A i j‖ ≤ 1 * ‖A‖
      rw [one_mul]
      exact Matrix.norm_apply_le_linfty_opNorm A i j)

lemma exists_radial_cutoff_on_annulus {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht : t₁ < t₂) :
    let U₁ : Set ℂ := ball (0 : ℂ) t₂
    let U₂ : Set ℂ := {w : ℂ | t₁ < ‖w‖}
    ∃ (χ : ℂ → ℝ) (Md : ℝ),
      ContDiff ℝ 2 χ ∧
      (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧
      (∀ z ∈ U₁ \ U₂, χ =ᶠ[𝓝 z] 1) ∧
      (∀ z ∈ U₂ \ U₁, χ =ᶠ[𝓝 z] 0) ∧
      0 ≤ Md ∧
      (∀ z, ‖fderiv ℝ χ z‖ ≤ Md) ∧
      (∀ z ∈ U₁ ∩ U₂, fderiv ℝ χ z ≠ 0 → z ∈ closedBall (0 : ℂ) t₂) := by
  intro U₁ U₂
  let a : ℝ := (2 * t₁ + t₂) / 3
  let b : ℝ := (t₁ + 2 * t₂) / 3
  have ha1 : t₁ < a := by dsimp only [a]; linarith
  have hab : a < b := by dsimp only [a, b]; linarith
  have hb2 : b < t₂ := by dsimp only [b]; linarith
  have ha_pos : 0 < a := ht₁.trans ha1
  have hba_pos : 0 < b ^ 2 - a ^ 2 := by nlinarith
  let φ : ℂ → ℝ := fun w ↦ (b ^ 2 - (w.re ^ 2 + w.im ^ 2)) / (b ^ 2 - a ^ 2)
  let χ : ℂ → ℝ := fun w ↦ Real.smoothTransition (φ w)
  have hφ_cd : ContDiff ℝ 2 φ := by
    have hre : ContDiff ℝ 2 (fun w : ℂ ↦ w.re) := Complex.reCLM.contDiff
    have him : ContDiff ℝ 2 (fun w : ℂ ↦ w.im) := Complex.imCLM.contDiff
    exact (contDiff_const.sub ((hre.pow 2).add (him.pow 2))).div_const _
  have hχ_cd : ContDiff ℝ 2 χ := Real.smoothTransition.contDiff.comp hφ_cd
  have hχ_one_ball : ∀ w ∈ ball (0 : ℂ) a, χ w = 1 := fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw
    have hnorm2 : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hle : 1 ≤ φ w := by
      dsimp only [φ]
      rw [one_le_div hba_pos, hnorm2]
      nlinarith [norm_nonneg w]
    exact Real.smoothTransition.one_of_one_le hle
  have hχ_zero_out : ∀ w : ℂ, b < ‖w‖ → χ w = 0 := fun w hw ↦ by
    have hnorm2 : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hle : φ w ≤ 0 := by
      dsimp only [φ]
      exact div_nonpos_of_nonpos_of_nonneg
        (by rw [hnorm2]; nlinarith [ha_pos.trans hab]) hba_pos.le
    exact Real.smoothTransition.zero_of_nonpos hle
  have hfd_cpt : HasCompactSupport (fderiv ℝ χ) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) t₂) ?_
    intro z hz
    rw [Function.mem_support] at hz
    by_contra hnot
    rw [mem_closedBall_zero_iff, not_le] at hnot
    have hev : χ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
      filter_upwards
        [(isOpen_lt continuous_const continuous_norm).mem_nhds (hb2.trans hnot)] with w hw
      exact hχ_zero_out w hw
    exact hz (by rw [hev.fderiv_eq]; exact (hasFDerivAt_const (0 : ℝ) z).fderiv)
  have hfd_cont : Continuous (fderiv ℝ χ) := hχ_cd.continuous_fderiv (by norm_num)
  obtain ⟨C, hC⟩ := hfd_cont.norm.bounded_above_of_compact_support
    (hfd_cpt.comp_left norm_zero)
  refine ⟨χ, max 0 C, hχ_cd,
    fun z ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    ?_, ?_, le_max_left _ _, fun z ↦ ?_, ?_⟩
  · intro z hz
    have hz_le : ‖z‖ ≤ t₁ := not_lt.mp hz.2
    have hmem : z ∈ ball (0 : ℂ) a := by rw [mem_ball_zero_iff]; linarith
    filter_upwards [isOpen_ball.mem_nhds hmem] with w hw
    exact hχ_one_ball w hw
  · intro z hz
    have hz_ge : t₂ ≤ ‖z‖ := not_lt.mp (by simpa [U₁, mem_ball_zero_iff] using hz.2)
    have hopen : IsOpen {w : ℂ | b < ‖w‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [hopen.mem_nhds (hb2.trans_le hz_ge)] with w hw
    exact hχ_zero_out w hw
  · have hCz : ‖fderiv ℝ χ z‖ ≤ C := by
      simpa [Real.norm_of_nonneg (norm_nonneg _)] using hC z
    exact hCz.trans (le_max_right _ _)
  · intro z hz _
    exact ball_subset_closedBall hz.1

lemma deg_le_sup {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℂ[X]) (i j : Fin m) :
    (Q i j).natDegree ≤ (Finset.univ : Finset (Fin m × Fin m)).sup fun p ↦ (Q p.1 p.2).natDegree := by
  have h := Finset.le_sup (f := fun p : Fin m × Fin m ↦ (Q p.1 p.2).natDegree) (Finset.mem_univ (i, j))
  exact h

lemma matpoly_diff {m : ℕ} (S : Fin m → Fin m → ℂ[X]) (D : ℕ) (s : Set ℂ) :
    DifferentiableOn ℂ (fun ζ : ℂ ↦ (ζ ^ D) • (Matrix.of fun i j ↦ (S i j).eval ζ : Matrix (Fin m) (Fin m) ℂ)) s := by
  refine differentiableOn_matrix_iff.mpr fun i j ↦ ?_
  have h1 : (fun ζ : ℂ ↦ ((ζ ^ D) • (Matrix.of fun i j ↦ (S i j).eval ζ : Matrix (Fin m) (Fin m) ℂ)) i j) =
      fun ζ ↦ ζ ^ D * (S i j).eval ζ := by
    funext ζ; simp [Matrix.smul_apply]
  rw [h1]
  exact ((differentiable_id.pow D).mul (S i j).differentiable).differentiableOn

lemma revPoly_eval_inv (d : ℕ) (P : ℂ[X]) (hdeg : P.natDegree ≤ d) :
    let R : ℂ[X] := ∑ k ∈ Finset.range (d + 1),
      Polynomial.C (P.coeff k) * Polynomial.X ^ (d - k)
    ∀ ζ : ℂ, ζ ≠ 0 → R.eval ζ = ζ ^ d * P.eval ζ⁻¹ := by
  intro R ζ hζ
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
  dsimp only [R]
  rw [← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  have hpow : ζ ^ d = ζ ^ (d - k) * ζ ^ k := by rw [← pow_add, Nat.sub_add_cancel hkd]
  calc P.coeff k * ζ ^ (d - k)
      = P.coeff k * (ζ ^ (d - k) * (ζ ^ k * (ζ⁻¹) ^ k)) := by
          rw [← mul_pow, mul_inv_cancel₀ hζ, one_pow, mul_one]
    _ = ζ ^ d * (P.coeff k * (ζ⁻¹) ^ k) := by rw [hpow]; ring

/-! ### Main Birkhoff factorization and punctured-plane approximation theorems -/
/-- **Birkhoff–Grothendieck factorization on an annulus**: any holomorphic pointwise-invertible
matrix function `G` on `{w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂}` factors as
`G w = Gm w⁻¹ * diagonal (fun j ↦ w ^ k j) * Gp w` with `Gp` holomorphic and invertible on
`ball 0 r₂` and `Gm` holomorphic and invertible on `ball 0 r₁⁻¹`. -/
theorem exists_birkhoff_factorization_on_annulus {m : ℕ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {G : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hG_diff : DifferentiableOn ℂ G {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂})
    (hG_unit : ∀ w, r₁ < ‖w‖ → ‖w‖ < r₂ → IsUnit (G w)) :
    ∃ (k : Fin m → ℤ) (Gp Gm : ℂ → Matrix (Fin m) (Fin m) ℂ),
      DifferentiableOn ℂ Gp (ball (0 : ℂ) r₂) ∧
      (∀ w ∈ ball (0 : ℂ) r₂, IsUnit (Gp w)) ∧
      DifferentiableOn ℂ Gm (ball (0 : ℂ) r₁⁻¹) ∧
      (∀ ζ ∈ ball (0 : ℂ) r₁⁻¹, IsUnit (Gm ζ)) ∧
      (∀ w, r₁ < ‖w‖ → ‖w‖ < r₂ →
        G w = Gm w⁻¹ * Matrix.diagonal (fun j ↦ w ^ (k j)) * Gp w) := by
  classical
  let A : Set ℂ := {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂}
  have hA_open : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  let t₁ : ℝ := (2 * r₁ + r₂) / 3
  let t₂ : ℝ := (r₁ + 2 * r₂) / 3
  have hrt₁ : r₁ < t₁ := by dsimp only [t₁]; linarith
  have ht₁_pos : 0 < t₁ := hr₁.trans hrt₁
  have ht₁₂ : t₁ < t₂ := by dsimp only [t₁, t₂]; linarith
  have ht₂r : t₂ < r₂ := by dsimp only [t₂]; linarith
  have ht₂_pos : 0 < t₂ := ht₁_pos.trans ht₁₂
  let U₁ : Set ℂ := ball (0 : ℂ) t₂
  let U₂ : Set ℂ := {w : ℂ | t₁ < ‖w‖}
  let K : Set ℂ := {w : ℂ | t₁ ≤ ‖w‖ ∧ ‖w‖ ≤ t₂}
  have hU₁_open : IsOpen U₁ := isOpen_ball
  have hU₂_open : IsOpen U₂ := isOpen_lt continuous_const continuous_norm
  have hK_cpt : IsCompact K := by
    have heq : K = closedBall (0 : ℂ) t₂ ∩ {w : ℂ | t₁ ≤ ‖w‖} := by
      ext w; simp [K, and_comm]
    rw [heq]
    exact (isCompact_closedBall (0 : ℂ) t₂).inter_right
      (isClosed_le continuous_const continuous_norm)
  have hKA : K ⊆ A := fun w hw ↦ ⟨hrt₁.trans_le hw.1, hw.2.trans_lt ht₂r⟩
  have hU12_K : U₁ ∩ U₂ ⊆ K := fun w hw ↦
    ⟨hw.2.le, (mem_ball_zero_iff.mp hw.1).le⟩
  obtain ⟨χ, Md, hχ_cd, hχ_bd, hχ_one, hχ_zero, hMd, hχ_deriv, hχ_supp⟩ :=
    exists_radial_cutoff_on_annulus ht₁_pos ht₁₂
  have hC_ge : 1 ≤ additiveSplitConst t₂ Md := one_le_additiveSplitConst ht₂_pos hMd
  let δ : ℝ := (8 * additiveSplitConst t₂ Md)⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr (by linarith)
  have hGinv_cont : ContinuousOn (fun w ↦ (G w)⁻¹) K :=
    (continuousOn_matrix_inv hG_diff.continuousOn fun w hw ↦ hG_unit w hw.1 hw.2).mono hKA
  obtain ⟨M0, hM0⟩ := hK_cpt.exists_bound_of_continuousOn hGinv_cont
  let M_inv : ℝ := max M0 1
  have hMinv_pos : 0 < M_inv := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hGinv_le : ∀ w ∈ K, ‖(G w)⁻¹‖ ≤ M_inv := fun w hw ↦
    (hM0 w hw).trans (le_max_left _ _)
  let η : ℝ := δ / (M_inv * ((m : ℝ) + 1))
  have hη_pos : 0 < η := div_pos hδ_pos (mul_pos hMinv_pos (by positivity))
  have hex_poly : ∀ i j : Fin m, ∃ (P : ℂ[X]) (d : ℕ),
      ∀ w ∈ K, ‖G w i j - (w ^ d)⁻¹ * P.eval w‖ < η := fun i j ↦ by
    have hs1 : r₁ < (r₁ + t₁) / 2 := by linarith
    have hs1' : (r₁ + t₁) / 2 < t₁ := by linarith
    have hs2 : t₂ < (t₂ + r₂) / 2 := by linarith
    have hs2' : (t₂ + r₂) / 2 < r₂ := by linarith
    obtain ⟨χ', Md', c1, c2, c3, c4, c5, c6, c7⟩ :=
      exists_radial_cutoff_on_annulus (show 0 < (r₁ + t₁) / 2 by linarith)
        (show (r₁ + t₁) / 2 < (t₂ + r₂) / 2 by linarith)
    obtain ⟨P, Q, hPQ⟩ := NCL.Rg.polyAnn hr₁ hrt₁ ht₁₂ ht₂r (differentiableOn_matrix_iff.mp hG_diff i j)
      hs1 hs1' hs2 hs2' c1 c2 c3 c4 c5 c6 c7 hη_pos
    refine ⟨Polynomial.X ^ Q.natDegree * P + ∑ k ∈ Finset.range (Q.natDegree + 1),
      Polynomial.C (Q.coeff k) * Polynomial.X ^ (Q.natDegree - k), Q.natDegree, fun w hw ↦ ?_⟩
    have hw0 : w ≠ 0 := norm_pos_iff.mp (ht₁_pos.trans_le hw.1)
    have h1 := hPQ w hw.1 hw.2
    rw [Polynomial.eval_add, revPoly_eval_inv Q.natDegree Q le_rfl w hw0, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, ← mul_add, inv_mul_cancel_left₀ (pow_ne_zero _ hw0)]
    exact h1
  choose P d hP_lt using hex_poly
  let D : ℕ := (Finset.univ : Finset (Fin m × Fin m)).sup fun p ↦ d p.1 p.2
  let Q : Matrix (Fin m) (Fin m) ℂ[X] :=
    Matrix.of fun i j ↦ Polynomial.X ^ (D - d i j) * P i j
  let R : ℂ → Matrix (Fin m) (Fin m) ℂ := fun w ↦
    (w ^ D)⁻¹ • Matrix.of fun i j ↦ (Q i j).eval w
  have hR_entry : ∀ w : ℂ, w ≠ 0 → ∀ i j : Fin m,
      R w i j = (w ^ d i j)⁻¹ * (P i j).eval w := by
    intro w hw i j
    have hle : d i j ≤ D :=
      Finset.le_sup (f := fun p : Fin m × Fin m ↦ d p.1 p.2) (Finset.mem_univ (i, j))
    simp only [R, Q, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X]
    have hpow : w ^ D = w ^ (d i j) * w ^ (D - d i j) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [hpow, mul_inv]
    field_simp [hw]
  have hRG_norm : ∀ w ∈ K, ‖R w - G w‖ ≤ δ / M_inv := fun w hw ↦ by
    have hw0 : w ≠ 0 := norm_pos_iff.mp (ht₁_pos.trans_le hw.1)
    have hle := matrix_norm_le_of_entry_le hη_pos.le (A := R w - G w) fun i j ↦ by
      change ‖R w i j - G w i j‖ ≤ η
      rw [hR_entry w hw0 i j, norm_sub_rev]
      exact (hP_lt i j w hw).le
    calc ‖R w - G w‖ ≤ (m : ℝ) * η := hle
      _ ≤ ((m : ℝ) + 1) * η := by nlinarith [hη_pos]
      _ = δ / M_inv := by dsimp only [η]; field_simp [ne_of_gt hMinv_pos]
  have hR_diff : DifferentiableOn ℂ R U₂ := by
    refine differentiableOn_matrix_iff.mpr fun i j ↦ ?_
    have heq : (fun w ↦ R w i j) = fun w ↦ (w ^ D)⁻¹ * (Q i j).eval w := funext fun _ ↦ rfl
    rw [heq]
    have hinv_d : DifferentiableOn ℂ (fun w : ℂ ↦ (w ^ D)⁻¹) U₂ := fun w hw ↦
      ((differentiableAt_id.pow D).inv
        (pow_ne_zero D (norm_pos_iff.mp (ht₁_pos.trans hw)))).differentiableWithinAt
    exact hinv_d.mul (Q i j).differentiable.differentiableOn
  let F : ℂ → Matrix (Fin m) (Fin m) ℂ := fun w ↦ (G w)⁻¹ * R w
  have hF_diff : DifferentiableOn ℂ F (U₁ ∩ U₂) :=
    (differentiableOn_matrix_inv (hG_diff.mono (hU12_K.trans hKA))
      (fun w hw ↦ hG_unit w (hKA (hU12_K hw)).1 (hKA (hU12_K hw)).2)).mul
      (hR_diff.mono inter_subset_right)
  have hF_close : ∀ w ∈ U₁ ∩ U₂, ‖F w - 1‖ ≤ (8 * additiveSplitConst t₂ Md)⁻¹ :=
    fun w hw ↦ by
    have hGu := hG_unit w (hKA (hU12_K hw)).1 (hKA (hU12_K hw)).2
    have hmul : (G w)⁻¹ * G w = 1 :=
      Matrix.nonsing_inv_mul (G w) ((Matrix.isUnit_iff_isUnit_det _).mp hGu)
    have hdiff : F w - 1 = (G w)⁻¹ * (R w - G w) := by
      dsimp only [F]; rw [mul_sub, hmul]
    rw [hdiff]
    calc ‖(G w)⁻¹ * (R w - G w)‖ ≤ ‖(G w)⁻¹‖ * ‖R w - G w‖ := norm_mul_le _ _
      _ ≤ M_inv * (δ / M_inv) :=
          mul_le_mul (hGinv_le w (hU12_K hw)) (hRG_norm w (hU12_K hw))
            (norm_nonneg _) hMinv_pos.le
      _ = δ := by field_simp [ne_of_gt hMinv_pos]
  obtain ⟨H₁, H₂, hH₁_d, hH₂_d, hH₁_u, hH₂_u, hCartan, hH₂_inf⟩ :=
    exists_cartan_splitting_of_cutoff hU₁_open hU₂_open hχ_cd hχ_bd hχ_one hχ_zero
      hMd ht₂_pos hχ_deriv hχ_supp hF_diff hF_close
  have hU12_cob : ∀ᶠ w in cobounded ℂ, w ∉ U₁ ∩ U₂ := by
    have hmem : (ball (0 : ℂ) t₂)ᶜ ∈ cobounded ℂ :=
      Bornology.isBounded_def.mp (isBounded_ball (x := (0 : ℂ)) (r := t₂))
    filter_upwards [hmem] with w hw h12
    exact hw h12.1
  have hU₂_cob : U₂ ∈ cobounded ℂ := by
    have hmem : (closedBall (0 : ℂ) t₁)ᶜ ∈ cobounded ℂ :=
      Bornology.isBounded_def.mp (isBounded_closedBall (x := (0 : ℂ)) (r := t₁))
    filter_upwards [hmem] with w hw
    exact not_le.mp fun hle ↦ hw (mem_closedBall_zero_iff.mpr hle)
  have hH₂_lim : Tendsto H₂ (cobounded ℂ) (𝓝 1) := hH₂_inf hU12_cob hU₂_cob
  let M : ℂ → Matrix (Fin m) (Fin m) ℂ := fun w ↦ R w * H₂ w
  let N : ℂ → Matrix (Fin m) (Fin m) ℂ := fun w ↦ (H₁ w)⁻¹
  have hM_d : DifferentiableOn ℂ M U₂ := hR_diff.mul hH₂_d
  have hN_d : DifferentiableOn ℂ N U₁ := differentiableOn_matrix_inv hH₁_d hH₁_u
  have hN_u : ∀ w ∈ U₁, IsUnit (N w) := fun w hw ↦ by
    have hd := (Matrix.isUnit_iff_isUnit_det _).mp (hH₁_u w hw)
    exact Units.isUnit
      ⟨(H₁ w)⁻¹, H₁ w, Matrix.nonsing_inv_mul _ hd, Matrix.mul_nonsing_inv _ hd⟩
  have hfac : ∀ w ∈ U₁ ∩ U₂, G w = M w * N w := fun w hw ↦ by
    have hGu := (Matrix.isUnit_iff_isUnit_det _).mp
      (hG_unit w (hKA (hU12_K hw)).1 (hKA (hU12_K hw)).2)
    have hH1u := (Matrix.isUnit_iff_isUnit_det _).mp (hH₁_u w hw.1)
    have hH2u := (Matrix.isUnit_iff_isUnit_det _).mp (hH₂_u w hw.2)
    have h1 : R w = G w * (H₁ w * (H₂ w)⁻¹) := by
      calc R w = (G w * (G w)⁻¹) * R w := by rw [Matrix.mul_nonsing_inv _ hGu, Matrix.one_mul]
        _ = G w * F w := by dsimp only [F]; simp only [Matrix.mul_assoc]
        _ = G w * (H₁ w * (H₂ w)⁻¹) := by rw [hCartan w hw]
    dsimp only [M, N]
    calc G w = G w * (H₁ w * (H₁ w)⁻¹) := by rw [Matrix.mul_nonsing_inv _ hH1u, Matrix.mul_one]
      _ = G w * (H₁ w * ((H₂ w)⁻¹ * H₂ w) * (H₁ w)⁻¹) := by
          rw [Matrix.nonsing_inv_mul _ hH2u, Matrix.mul_one]
      _ = (G w * (H₁ w * (H₂ w)⁻¹)) * H₂ w * (H₁ w)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = R w * H₂ w * (H₁ w)⁻¹ := by rw [← h1]
  let q : ℂ[X] := Q.det
  let u : ℂ → ℂ := fun w ↦ ((w ^ D)⁻¹) ^ m * (H₂ w).det
  have hdet_M : ∀ w ∈ U₂, (M w).det = u w * q.eval w := fun w _ ↦ by
    have hQev : (Matrix.of fun i j ↦ (Q i j).eval w) = (Polynomial.evalRingHom w).mapMatrix Q := rfl
    dsimp only [M, R, u, q]
    rw [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, hQev,
      ← RingHom.map_det (Polynomial.evalRingHom w) Q]
    simp only [Polynomial.coe_evalRingHom]
    ring
  have hu_c : ContinuousOn u U₂ := by
    have h1 : ContinuousOn (fun w : ℂ ↦ ((w ^ D)⁻¹) ^ m) U₂ := fun w hw ↦
      (((continuousAt_id.pow D).inv₀
        (pow_ne_zero D (norm_pos_iff.mp (ht₁_pos.trans hw)))).pow m).continuousWithinAt
    exact h1.mul (differentiableOn_matrix_det hH₂_d).continuousOn
  have hu_ne : ∀ w ∈ U₂, u w ≠ 0 := fun w hw ↦
    mul_ne_zero
      (pow_ne_zero m (inv_ne_zero (pow_ne_zero D (norm_pos_iff.mp (ht₁_pos.trans hw)))))
      ((Matrix.isUnit_iff_isUnit_det _).mp (hH₂_u w hw)).ne_zero
  have hq_ne : q ≠ 0 := by
    let w₀ : ℂ := ((t₁ + t₂) / 2 : ℝ)
    have hw₀1 : w₀ ∈ U₁ := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    have hw₀2 : w₀ ∈ U₂ := by
      change t₁ < ‖w₀‖
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    have hGu0 := hG_unit w₀ (hKA (hU12_K ⟨hw₀1, hw₀2⟩)).1 (hKA (hU12_K ⟨hw₀1, hw₀2⟩)).2
    have hdetM0 : (M w₀).det ≠ 0 := by
      have hG0 := ((Matrix.isUnit_iff_isUnit_det _).mp hGu0).ne_zero
      rw [hfac w₀ ⟨hw₀1, hw₀2⟩, Matrix.det_mul] at hG0
      exact left_ne_zero_of_mul hG0
    intro h0
    rw [hdet_M w₀ hw₀2, h0, Polynomial.eval_zero, mul_zero] at hdetM0
    exact hdetM0 rfl
  let d₀ : ℕ :=
    (Finset.univ : Finset (Fin m × Fin m)).sup fun p ↦ (Q p.1 p.2).natDegree
  let R_inf : ℂ → Matrix (Fin m) (Fin m) ℂ := fun ζ ↦
    (ζ ^ D) • Matrix.of fun i j ↦
      (∑ k ∈ Finset.range (d₀ + 1),
        Polynomial.C ((Q i j).coeff k) * Polynomial.X ^ (d₀ - k)).eval ζ
  have hRinf_d : DifferentiableOn ℂ R_inf (ball (0 : ℂ) t₁⁻¹) := by
    exact matpoly_diff (fun i j ↦ ∑ k ∈ Finset.range (d₀ + 1),
      Polynomial.C ((Q i j).coeff k) * Polynomial.X ^ (d₀ - k)) D _
  have hRinf_eq : ∀ ζ : ℂ, ζ ≠ 0 → R_inf ζ = ζ ^ d₀ • R ζ⁻¹ := fun ζ hζ ↦ by
    ext i j
    have hdeg : (Q i j).natDegree ≤ d₀ := deg_le_sup Q i j
    simp only [R_inf, R, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [revPoly_eval_inv d₀ (Q i j) hdeg ζ hζ, inv_pow, inv_inv]
    ring
  let H₂_inf : ℂ → Matrix (Fin m) (Fin m) ℂ := fun ζ ↦ if ζ = 0 then 1 else H₂ ζ⁻¹
  have hH₂inf_d : DifferentiableOn ℂ H₂_inf (ball (0 : ℂ) t₁⁻¹) := by
    have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) t₁⁻¹ := mem_ball_self (inv_pos.mpr ht₁_pos)
    refine differentiableOn_matrix_iff.mpr fun i j ↦ ?_
    rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (isOpen_ball.mem_nhds h0_mem)]
    refine ⟨?_, ?_⟩
    · have hmaps : MapsTo Inv.inv (ball (0 : ℂ) t₁⁻¹ \ {0}) U₂ := fun ζ hζ ↦ by
        change t₁ < ‖ζ⁻¹‖
        rw [norm_inv]
        have hlt : ‖ζ‖ < t₁⁻¹ := by simpa [mem_ball_zero_iff] using hζ.1
        simpa [inv_inv] using inv_strictAnti₀ (norm_pos_iff.mpr hζ.2) hlt
      have hcomp := differentiableOn_matrix_comp_inv hH₂_d
        (fun _ (hζ : _ ∈ ball (0 : ℂ) t₁⁻¹ \ {0}) ↦ hζ.2) hmaps
      exact (differentiableOn_matrix_iff.mp hcomp i j).congr fun ζ hζ ↦ by
        have hne : ζ ≠ 0 := hζ.2
        dsimp only [H₂_inf]
        rw [ite_eq_right hne]
    · have hlim_mat : Tendsto (fun ζ : ℂ ↦ H₂ ζ⁻¹) (𝓝[≠] (0 : ℂ)) (𝓝 1) :=
        hH₂_lim.comp tendsto_inv₀_nhdsNE_zero
      have hlim_ij : Tendsto (fun ζ : ℂ ↦ H₂ ζ⁻¹ i j) (𝓝[≠] (0 : ℂ))
          (𝓝 ((1 : Matrix (Fin m) (Fin m) ℂ) i j)) :=
        ((entryEvalCLM_BirkhoffFactorization i j).continuous.tendsto 1).comp hlim_mat
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      rw [Metric.tendsto_nhds] at hlim_ij
      have hev := hlim_ij ε hε
      rw [eventually_nhdsWithin_iff] at hev
      filter_upwards [hev] with ζ hζ
      by_cases h0 : ζ = 0
      · subst h0; simpa [H₂_inf] using hε
      · simpa [H₂_inf, h0] using hζ h0
  let M_inf : ℂ → Matrix (Fin m) (Fin m) ℂ := fun ζ ↦ R_inf ζ * H₂_inf ζ
  have hMinf_d : DifferentiableOn ℂ M_inf (ball (0 : ℂ) t₁⁻¹) := hRinf_d.mul hH₂inf_d
  have hMinf_eq : ∀ ζ ∈ ball (0 : ℂ) t₁⁻¹ \ {0}, M_inf ζ = ζ ^ d₀ • M ζ⁻¹ := fun ζ hζ ↦ by
    have hne : ζ ≠ 0 := hζ.2
    dsimp only [M_inf, M, H₂_inf]
    rw [ite_eq_right hne, hRinf_eq ζ hne, Matrix.smul_mul]
  obtain ⟨M', N', M_inf', hM'_d, hM'_u, hN'_d, hN'_u, hfac', hMinf'_d, hMinf'_eq⟩ :=
    exists_zero_free_factorization_on_annulus ht₁_pos ht₁₂
      (fun w hw ↦ hG_unit w (hKA (hU12_K hw)).1 (hKA (hU12_K hw)).2)
      d₀ q.natDegree q hq_ne le_rfl M N M_inf u hM_d hN_d hN_u hfac hu_c hu_ne hdet_M
      hMinf_d hMinf_eq
  obtain ⟨k, Gp₀, Gm₀, hGp₀_d, hGp₀_u, hGm₀_d, hGm₀_u, hfac₀⟩ :=
    exists_grothendieck_reduction_at_zero ht₁_pos ht₁₂ hM'_d hM'_u hN'_d hN'_u hfac'
      hMinf'_d hMinf'_eq
  obtain ⟨Gp, Gm, hGp_d, hGp_u, hGm_d, hGm_u, hfac_full⟩ :=
    extend_birkhoff_factorization_on_annulus hr₁ hrt₁ ht₁₂ ht₂r hG_diff hG_unit
      hGp₀_d hGp₀_u hGm₀_d hGm₀_u hfac₀
  exact ⟨k, Gp, Gm, hGp_d, hGp_u, hGm_d, hGm_u, hfac_full⟩

end TauCeti.RiemannSurface.MeromorphicFunction

end

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

open scoped ComplexOrder

namespace NCL

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- a finite real orthogonal group with a set of basic invariants (no Coxeter element) -/
structure Pre (σ : Type) [Fintype σ] [DecidableEq σ] (W : Type) [Group W] [Fintype W] where
  ρ : W →* Matrix σ σ ℝ
  orth : ∀ w, (ρ w)ᵀ * ρ w = 1
  inj : Function.Injective ρ
  p : σ → MvPolynomial σ ℂ
  d : σ → ℕ
  hom : ∀ j, (p j).IsHomogeneous (d j)
  inv : ∀ w x j, eval ((ρ w).map (algebraMap ℝ ℂ) *ᵥ x) (p j) = eval x (p j)
  gen : ∀ f : MvPolynomial σ ℂ, (∀ w x, eval ((ρ w).map (algebraMap ℝ ℂ) *ᵥ x) f = eval x f) → ∃ q : MvPolynomial σ ℂ, f = aeval p q

namespace Pre

variable {W : Type} [Group W] [Fintype W] (D : Pre σ W)

noncomputable def R (w : W) : Matrix σ σ ℂ := (D.ρ w).map (algebraMap ℝ ℂ)

theorem R_mul (w u : W) : D.R (w * u) = D.R w * D.R u := by
  change (algebraMap ℝ ℂ).mapMatrix (D.ρ (w * u)) = _
  rw [map_mul, map_mul]; rfl

theorem R_one : D.R 1 = 1 := by simp [R]

theorem R_orth (w : W) : (D.R w)ᵀ * D.R w = 1 := by
  have := congrArg (algebraMap ℝ ℂ).mapMatrix (D.orth w)
  rw [map_mul, map_one] at this
  exact this

theorem R_inv (w : W) : D.R w⁻¹ = (D.R w)ᵀ := by
  have h1 : D.R w * D.R w⁻¹ = 1 := by rw [← R_mul, mul_inv_cancel, R_one]
  calc D.R w⁻¹ = ((D.R w)ᵀ * D.R w) * D.R w⁻¹ := by rw [R_orth, one_mul]
    _ = _ := by rw [mul_assoc, h1, mul_one]

noncomputable def act (w : W) : (σ → ℂ) →ₗ[ℂ] (σ → ℂ) := (D.R w).mulVecLin

theorem act_apply (w : W) (x : σ → ℂ) : D.act w x = D.R w *ᵥ x := rfl

theorem act_mul (w u : W) (x : σ → ℂ) : D.act (w * u) x = D.act w (D.act u x) := by
  simp [act_apply, R_mul, mulVec_mulVec]

theorem act_one (x : σ → ℂ) : D.act 1 x = x := by simp [act_apply, R_one]

theorem act_act_inv (w : W) (x : σ → ℂ) : D.act w (D.act w⁻¹ x) = x := by rw [← act_mul, mul_inv_cancel, act_one]

theorem dot_act (w : W) (x y : σ → ℂ) : D.act w x ⬝ᵥ D.act w y = x ⬝ᵥ y := by
  rw [act_apply, act_apply, dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec, R_orth, one_mulVec]

/-- the quotient map `V → V/W = C^n` -/
noncomputable def P (x : σ → ℂ) : σ → ℂ := fun j => eval x (D.p j)

noncomputable def grad (f : MvPolynomial σ ℂ) (x : σ → ℂ) : σ → ℂ := fun s => eval x (pderiv s f)

noncomputable def J (x : σ → ℂ) : Matrix σ σ ℂ := Matrix.of fun j s => eval x (pderiv s (D.p j))

theorem grad_sub (A : Matrix σ σ ℂ) (f : MvPolynomial σ ℂ) (x : σ → ℂ) : grad (sub A f) x = Aᵀ *ᵥ grad f (A *ᵥ x) := by
  funext s
  have h : ∀ i, pderiv s (∑ j, C (A i j) * X j : MvPolynomial σ ℂ) = C (A i s) := by
    intro i
    rw [map_sum, Finset.sum_eq_single s]
    · simp [pderiv_C_mul]
    · intro j _ hj; simp [pderiv_C_mul, pderiv_X_of_ne hj]
    · simp
  simp only [grad, sub, NCBez.pderiv_aeval, map_sum, map_mul, h, eval_C, mulVec, dotProduct, transpose_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mul_comm]; congr 1
  exact eval_sub A _ x

theorem grad_inv (f : MvPolynomial σ ℂ) (w : W) (hf : ∀ x, eval (D.act w x) f = eval x f) (x : σ → ℂ) :
    grad f (D.act w x) = D.act w (grad f x) := by
  have h1 : sub (D.R w) f = f := pext fun x => by rw [eval_sub]; exact hf x
  have h2 := grad_sub (D.R w) f x
  rw [h1] at h2
  rw [h2, ← R_inv]
  exact (D.act_act_inv w _).symm

theorem grad_comp (φ : MvPolynomial σ ℂ) (x : σ → ℂ) : grad (aeval D.p φ) x = (D.J x)ᵀ *ᵥ grad φ (D.P x) := by
  funext s
  simp only [grad, NCBez.pderiv_aeval, map_sum, map_mul, mulVec, dotProduct, transpose_apply, eval_aeval]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

/-- approximation of a function that is invariant under the stabilizer of `y` by an invariant of `W` -/
theorem loc1 (y : σ → ℂ) (M : ℕ) (f : MvPolynomial σ ℂ)
    (hf : ∀ w, D.act w y = y → ∀ x, eval (D.act w x) f = eval x f) :
    ∃ φ : MvPolynomial σ ℂ, tr y (aeval D.p φ) - f ∈ O σ M := by
  classical
  obtain ⟨g, hg1, hg0⟩ := NCBez.interp (Finset.univ.image fun w => D.act w y) y
    (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, D.act_one y⟩)
  let χ : MvPolynomial σ ℂ := 1 - (1 - g ^ M) ^ M
  let f' := χ * tr (-y) f
  let F := ∑ w : W, sub (D.R w) f'
  obtain ⟨φ, hφ⟩ := D.gen F (by
    intro u x
    simp only [F, map_sum, eval_sub]
    refine Fintype.sum_equiv (Equiv.mulRight u) _ _ fun w => ?_
    simp only [Equiv.coe_mulRight, R_mul, mulVec_mulVec]; rfl)
  let S := Finset.univ.filter fun w : W => D.act w y = y
  have hS : (S.card : ℂ) ≠ 0 := by
    have : 0 < S.card := Finset.card_pos.mpr ⟨1, by simp [S, D.act_one]⟩
    exact_mod_cast this.ne'
  have h1 : ∀ w, tr y (sub (D.R w) f') - (if D.act w y = y then f else 0) ∈ O σ M := by
    intro w
    have h2 : tr y (sub (D.R w) f') = tr y (sub (D.R w) χ) * sub (D.R w) (tr (D.act w y - y) f) := by
      refine pext fun x => ?_
      simp only [f', map_mul, eval_tr, eval_sub, mulVec_add, act_apply]
      congr 2; ext i; simp; ring
    rw [h2]
    split_ifs with hw
    · have h3 : sub (D.R w) (tr (D.act w y - y) f) = f := by
        refine pext fun x => ?_
        rw [eval_sub, eval_tr, hw, sub_self, add_zero]; exact hf w hw x
      have h4 : tr y (sub (D.R w) χ) = 1 - (tr y (sub (D.R w) (1 - g ^ M))) ^ M := by
        simp only [χ, tr, sub, map_sub, map_one, map_pow]
      rw [h3, h4]
      have h5 : (tr y (sub (D.R w) (1 - g ^ M))) ^ M ∈ O σ M := by
        refine pow_mem_O ?_ M
        rw [eval_tr, zero_add, eval_sub, ← act_apply, hw]; simp [hg1]
      have := Ideal.mul_mem_left _ (-f) h5
      convert this using 1; ring
    · have h4 : tr y (sub (D.R w) g) ^ M ∣ tr y (sub (D.R w) χ) := by
        have : g ^ M ∣ χ := by
          have := sub_dvd_pow_sub_pow (1 : MvPolynomial σ ℂ) (1 - g ^ M) M
          simpa [χ] using this
        obtain ⟨q, hq⟩ := this
        exact ⟨tr y (sub (D.R w) q), by rw [hq, sub_mul', tr_mul]; simp only [tr, sub, map_pow]⟩
      have h5 : (tr y (sub (D.R w) g)) ^ M ∈ O σ M := by
        refine pow_mem_O ?_ M
        rw [eval_tr, zero_add, eval_sub, ← act_apply]
        exact hg0 _ (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩) hw
      obtain ⟨q, hq⟩ := h4
      rw [sub_zero, hq, mul_assoc]
      exact Ideal.mul_mem_right _ _ h5
  refine ⟨C (S.card : ℂ)⁻¹ * φ, ?_⟩
  have h6 : tr y (aeval D.p (C (S.card : ℂ)⁻¹ * φ)) - f =
      C (S.card : ℂ)⁻¹ * ∑ w, (tr y (sub (D.R w) f') - (if D.act w y = y then f else 0)) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, map_mul, ← hφ, tr_mul, mul_sub]
    congr 1
    · simp only [F, tr, map_sum, aeval_C, algebraMap_eq]
    · have : (C (S.card : ℂ)⁻¹ : MvPolynomial σ ℂ) * C (S.card : ℂ) = 1 := by rw [← C_mul, inv_mul_cancel₀ hS, C_1]
      rw [nsmul_eq_mul, ← mul_assoc]
      have h7 : ((S.card : ℕ) : MvPolynomial σ ℂ) = C (S.card : ℂ) := by simp
      change f = C (S.card : ℂ)⁻¹ * ((S.card : ℕ) : MvPolynomial σ ℂ) * f
      rw [h7, this, one_mul]
  rw [h6]
  exact Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun w _ => h1 w)

/-- the gradients at `y` of the invariants span the fixed space of the stabilizer -/
theorem grad_span (y u : σ → ℂ) (hu : ∀ w, D.act w y = y → D.act w u = u) : ∃ a : σ → ℂ, (D.J y)ᵀ *ᵥ a = u := by
  obtain ⟨φ, hφ⟩ := D.loc1 y 2 (∑ i, C (u i) * X i) (by
    intro w hw x
    have : ∀ x : σ → ℂ, eval x (∑ i, C (u i) * X i) = u ⬝ᵥ x := fun x => by simp [dotProduct]
    rw [this, this, ← D.dot_act w u x, hu w hw])
  refine ⟨grad φ (D.P y), ?_⟩
  rw [← grad_comp]
  funext s
  have h1 := pderiv_mem_O _ 1 hφ s
  rw [O, pow_one, mem_O_one, map_sub, map_sub] at h1
  have h2 : eval 0 (pderiv s (∑ i, C (u i) * X i : MvPolynomial σ ℂ)) = u s := by
    rw [map_sum, Finset.sum_eq_single s]
    · simp [pderiv_C_mul]
    · intro j _ hj; simp [pderiv_C_mul, pderiv_X_of_ne hj]
    · simp
  have h3 : eval 0 (pderiv s (tr y (aeval D.p φ))) = grad (aeval D.p φ) y s := by
    rw [pderiv_tr, eval_tr, zero_add]; rfl
  rw [h2, h3, sub_eq_zero] at h1
  exact h1

theorem det_J_ne_zero (y : σ → ℂ) (hy : ∀ w, D.act w y = y → w = 1) : (D.J y).det ≠ 0 := by
  intro h0
  rw [← det_transpose] at h0
  obtain ⟨u, hu, hu0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  obtain ⟨a, ha⟩ := D.grad_span y (star u) (fun w hw => by rw [hy w hw, act_one])
  have : u ⬝ᵥ star u = 0 := by rw [← ha, dotProduct_mulVec, hu0, zero_dotProduct]
  exact hu (dotProduct_self_star_eq_zero.mp this)

noncomputable def fx (g : W) : Submodule ℂ (σ → ℂ) := LinearMap.eqLocus (D.act g) LinearMap.id

theorem mem_fx {g : W} {x : σ → ℂ} : x ∈ D.fx g ↔ D.act g x = x := LinearMap.mem_eqLocus

theorem ev_norm {g : W} {x : σ → ℂ} (hx : x ≠ 0) {μ : ℂ} (h : D.act g x = μ • x) : ‖μ‖ = 1 := by
  have h2 : ∀ k : ℕ, D.act (g ^ k) x = μ ^ k • x := by
    intro k
    induction k with
    | zero => simp [act_one]
    | succ k ih => rw [_root_.pow_succ', act_mul, ih, map_smul, h, smul_smul, _root_.pow_succ]
  have h3 := h2 (orderOf g)
  rw [pow_orderOf_eq_one, act_one] at h3
  have h4 : (μ ^ orderOf g - 1) • x = 0 := by rw [sub_smul, one_smul, ← h3, sub_self]
  have h5 := (smul_eq_zero.mp h4).resolve_right hx
  exact (isOfFinOrder_iff_pow_eq_one.mpr ⟨orderOf g, orderOf_pos g, sub_eq_zero.mp h5⟩).norm_eq_one

/-- the sum of the angles of an element -/
theorem tau_sum (g : W) {C : Matrix σ σ ℂ} {μ : σ → ℂ} (hC : IsUnit C.det) (hRC : D.R g * C = C * diagonal μ) :
    2 * ∑ k, tau (μ k) = (Fintype.card σ - finrank ℂ (D.fx g) : ℕ) := by
  classical
  have hμ1 : ∀ k, ‖μ k‖ = 1 := by
    intro k
    refine D.ev_norm (g := g) (x := fun i => C i k) (fun h => hC.ne_zero (det_eq_zero_of_column_eq_zero k fun i => congrFun h i)) ?_
    funext i
    have := congrFun (congrFun hRC i) k
    rw [mul_diagonal, mul_comm] at this
    exact this
  have hcp : ∀ (C' : Matrix σ σ ℂ) (ν : σ → ℂ), IsUnit C'.det → D.R g * C' = C' * diagonal ν → (D.R g).charpoly = ∏ k, (Polynomial.X - Polynomial.C (ν k)) := by
    intro C' ν hC' h
    have : D.R g = C' * (diagonal ν * C'⁻¹) := by rw [← mul_assoc, ← h, mul_assoc, mul_nonsing_inv _ hC', mul_one]
    rw [this, Matrix.charpoly_mul_comm, mul_assoc, nonsing_inv_mul _ hC', mul_one, charpoly_diagonal]
  let C' : Matrix σ σ ℂ := (starRingEnd ℂ).mapMatrix C
  have hC' : IsUnit C'.det := by
    simp only [C']; rw [← RingHom.map_det]; exact hC.map _
  have hR' : (starRingEnd ℂ).mapMatrix (D.R g) = D.R g := by
    ext i j; simp [R]
  have h2 : D.R g * C' = C' * diagonal (fun k => star (μ k)) := by
    have := congrArg (starRingEnd ℂ).mapMatrix hRC
    rw [map_mul, map_mul, hR'] at this
    rw [this]; congr 1
    ext i j; simp [diagonal_apply]; split_ifs <;> simp
  have h3 := (hcp C μ hC hRC).symm.trans (hcp C' _ hC' h2)
  have h4 : (Finset.univ.val.map μ) = Finset.univ.val.map (fun k => star (μ k)) := by
    have hr : ∀ ν : σ → ℂ, (∏ k, (Polynomial.X - Polynomial.C (ν k))).roots = Finset.univ.val.map ν := fun ν => by
      rw [← Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map ν), Multiset.map_map]; rfl
    have := congrArg Polynomial.roots h3
    rwa [hr, hr] at this
  have h5 : ∑ k, tau (μ k) = ∑ k, tau (star (μ k)) := by
    have := congrArg (fun m : Multiset ℂ => (m.map tau).sum) h4
    simp only [Multiset.map_map] at this
    exact this
  have h6 : 2 * ∑ k, tau (μ k) = ∑ k, (if μ k = 1 then (0 : ℝ) else 1) := by
    rw [two_mul]; nth_rewrite 2 [h5]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => tau_conj (hμ1 k)
  rw [h6]
  have h7 : (Fintype.card σ - finrank ℂ (D.fx g) : ℕ) = Fintype.card {k // μ k - 1 ≠ 0} := by
    have e1 : (D.R g - 1) * C = C * diagonal (fun k => μ k - 1) := by
      rw [sub_mul, one_mul, hRC]
      rw [show (diagonal fun k => μ k - 1) = diagonal μ - 1 by rw [← diagonal_one, diagonal_sub], mul_sub, mul_one]
    have e2 : (D.R g - 1).rank = Fintype.card {k // μ k - 1 ≠ 0} := by
      rw [← rank_diagonal, ← rank_mul_eq_left_of_isUnit_det C (D.R g - 1) hC, e1, rank_mul_eq_right_of_isUnit_det C _ hC]
    have e3 := LinearMap.finrank_range_add_finrank_ker (D.R g - 1).mulVecLin
    rw [finrank_fintype_fun_eq_card] at e3
    have e4 : LinearMap.ker (D.R g - 1).mulVecLin = D.fx g := by
      ext x; rw [mem_fx, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero]; rfl
    rw [e4] at e3
    rw [← e2, Matrix.rank]; omega
  rw [h7, Fintype.card_subtype, Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : μ k = 1
  · simp [h]
  · simp [h, sub_eq_zero]

end Pre

end NCL

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder

namespace NCL

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem O_line {f : MvPolynomial σ ℂ} (hf : f ∈ O σ 2) (b : σ → ℂ) : HasDerivAt (fun t : ℂ => eval (t • b) f) 0 0 := by
  have h1 := (hasStrictFDerivAt_eval f ((0 : ℂ) • b)).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℂ => t • b) b 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const b
  refine (h1.comp_hasDerivAt (0 : ℂ) h2).congr_deriv ?_
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun s _ => ?_
  have h3 := pderiv_mem_O f 1 hf s
  rw [O, pow_one, mem_O_one] at h3
  rw [zero_smul]; change eval 0 (pderiv s f) * b s = 0; rw [h3, zero_mul]

theorem det_diff (A : σ → σ → ℂ) : DifferentiableAt ℂ (fun A : σ → σ → ℂ => (Matrix.of A).det) A := by
  simp only [Matrix.det_apply', Matrix.of_apply]
  fun_prop

theorem det_rank1 (b : σ → ℂ) (hb : b ⬝ᵥ b = 1) (r : ℂ) : (Matrix.of fun i j => (if i = j then (1 : ℂ) else 0) + (r - 1) * b i * b j).det = r := by
  have : (Matrix.of fun i j => (if i = j then (1 : ℂ) else 0) + (r - 1) * b i * b j) = 1 + replicateCol Unit ((r - 1) • b) * replicateRow Unit b := by
    ext i j; simp [Matrix.one_apply, Matrix.mul_apply, _root_.mul_assoc]
  rw [this, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, hb]; simp

namespace Pre

variable {W : Type} [Group W] [Fintype W] (D : Pre σ W)

/-- the Jacobian has a simple zero on a hyperplane at a point whose stabilizer is generated by one reflection -/
theorem simple_zero (y b0 b : σ → ℂ) (h1 : b0 ⬝ᵥ b0 = 1) (hb : b0 ⬝ᵥ b ≠ 0)
    (hst : ∀ w, D.act w y = y → (∀ x, D.act w x = x) ∨ ∀ x, D.act w x = x - (2 * (b0 ⬝ᵥ x)) • b0)
    (h0 : (D.J y).det = 0) {δ : ℂ} (hδ : HasDerivAt (fun t : ℂ => (D.J (y + t • b)).det) δ 0) : δ ≠ 0 := by
  let l : MvPolynomial σ ℂ := ∑ k, C (b0 k) * X k
  have hl : ∀ x, eval x l = b0 ⬝ᵥ x := fun x => by simp [l, dotProduct]
  let f : σ → MvPolynomial σ ℂ := fun i => X i - C (b0 i) * l + C (b0 i / 2) * (l * l)
  have hf : ∀ i x, eval x (f i) = x i - b0 i * (b0 ⬝ᵥ x) + b0 i / 2 * ((b0 ⬝ᵥ x) * (b0 ⬝ᵥ x)) := fun i x => by simp [f, hl]
  choose φ hφ using fun i => D.loc1 y 3 (f i) (by
    intro w hw x
    rcases hst w hw with h | h
    · rw [h]
    · rw [h, hf, hf, dotProduct_sub, dotProduct_smul, h1]; simp; ring)
  have hpl : ∀ j, pderiv j l = C (b0 j) := by
    intro j
    simp only [l, map_sum]
    rw [Finset.sum_eq_single j]
    · simp [pderiv_C_mul]
    · intro k _ hk; simp [pderiv_C_mul, pderiv_X_of_ne hk]
    · simp
  have hpf : ∀ i j x, eval x (pderiv j (f i)) = (if i = j then 1 else 0) + (b0 ⬝ᵥ x - 1) * b0 i * b0 j := by
    intro i j x
    simp only [f, map_add, map_sub, pderiv_C_mul, hpl, pderiv_C, map_zero, Derivation.leibniz, smul_eq_mul, map_mul, eval_C, hl, smul_eval]
    have : eval x (pderiv j (X i : MvPolynomial σ ℂ)) = if i = j then 1 else 0 := by
      by_cases h : i = j
      · subst h; simp
      · rw [pderiv_X_of_ne h, if_neg h, map_zero]
    rw [this]; ring
  let E : σ → σ → MvPolynomial σ ℂ := fun i j => pderiv j (tr y (aeval D.p (φ i)) - f i)
  have hE : ∀ i j, E i j ∈ O σ 2 := fun i j => pderiv_mem_O _ 2 (hφ i) j
  let Φ : ℂ → Matrix σ σ ℂ := fun t => Matrix.of fun i j => eval (D.P (y + t • b)) (pderiv j (φ i))
  let A : ℂ → σ → σ → ℂ := fun t i j => ((if i = j then 1 else 0) + (t * (b0 ⬝ᵥ b) - 1) * b0 i * b0 j) + eval (t • b) (E i j)
  let G : ℂ → σ → σ → ℂ := fun t i j => (if i = j then 1 else 0) + (t * (b0 ⬝ᵥ b) - 1) * b0 i * b0 j
  have hprod : ∀ t, Φ t * D.J (y + t • b) = Matrix.of (A t) := by
    intro t
    refine Matrix.ext fun i j => ?_
    have e1 : (Φ t * D.J (y + t • b)) i j = grad (aeval D.p (φ i)) (y + t • b) j := by
      rw [D.grad_comp, Matrix.mul_apply, mulVec, dotProduct]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have e2 : eval (t • b) (pderiv j (tr y (aeval D.p (φ i)))) = grad (aeval D.p (φ i)) (y + t • b) j := by
      rw [pderiv_tr, eval_tr, add_comm]; rfl
    rw [e1, ← e2, Matrix.of_apply]
    simp only [A, E, map_sub, hpf, dotProduct_smul, smul_eq_mul]; ring
  let G' : σ → σ → ℂ := fun i j => (b0 ⬝ᵥ b) * b0 i * b0 j
  have hG : HasDerivAt G G' 0 := by
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
    have := ((((hasDerivAt_id (0 : ℂ)).mul_const (b0 ⬝ᵥ b)).sub_const 1).mul_const (b0 i)).mul_const (b0 j)
    have := this.const_add (if i = j then (1 : ℂ) else 0)
    simpa [G, G'] using this
  have hA : HasDerivAt A G' 0 := by
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
    have h2 := (hasDerivAt_pi.mp (hasDerivAt_pi.mp hG i) j).add (O_line (hE i j) b)
    rw [add_zero] at h2; exact h2
  have hA0 : A 0 = G 0 := by
    funext i j
    have : eval ((0 : ℂ) • b) (E i j) = 0 := by
      have h2 := hE i j
      have h3 : E i j ∈ O σ 1 := Ideal.pow_le_pow_right (by norm_num) h2
      rw [O, pow_one, mem_O_one] at h3; rw [zero_smul]; exact h3
    simp only [A, G, this, add_zero]
  have hL := (det_diff (G 0)).hasFDerivAt
  have hL' := hL
  rw [← hA0] at hL'
  have d1 := hL.comp_hasDerivAt (0 : ℂ) hG
  have d2 := hL'.comp_hasDerivAt (0 : ℂ) hA
  have d3 : HasDerivAt (fun t : ℂ => t * (b0 ⬝ᵥ b)) (b0 ⬝ᵥ b) 0 := by simpa using (hasDerivAt_id (0 : ℂ)).mul_const (b0 ⬝ᵥ b)
  have d4 : (fun A : σ → σ → ℂ => (Matrix.of A).det) ∘ G = fun t : ℂ => t * (b0 ⬝ᵥ b) := by
    funext t; exact det_rank1 b0 h1 _
  rw [d4] at d1
  have d5 := d1.unique d3
  rw [hA0, d5] at d2
  have d6 : (fun A : σ → σ → ℂ => (Matrix.of A).det) ∘ A = fun t => (Φ t).det * (D.J (y + t • b)).det := by
    funext t; rw [← det_mul, hprod]; rfl
  rw [d6] at d2
  have hΦ : DifferentiableAt ℂ (fun t => (Φ t).det) 0 := by
    have h2 : DifferentiableAt ℂ (fun t : ℂ => fun i j => eval (D.P (y + t • b)) (pderiv j (φ i))) 0 := by
      refine differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun j => ?_
      have h3 : ∀ q : MvPolynomial σ ℂ, ∀ x, DifferentiableAt ℂ (fun x : σ → ℂ => eval x q) x := fun q x => (hasStrictFDerivAt_eval q x).hasFDerivAt.differentiableAt
      have h4 : DifferentiableAt ℂ (fun t : ℂ => D.P (y + t • b)) 0 :=
        differentiableAt_pi.mpr fun k => (h3 (D.p k) _).comp (0 : ℂ) (f := fun t : ℂ => y + t • b) (by fun_prop)
      exact (h3 _ _).comp (0 : ℂ) (f := fun t : ℂ => D.P (y + t • b)) h4
    exact (det_diff (fun i j => eval (D.P (y + (0 : ℂ) • b)) (pderiv j (φ i)))).comp (0 : ℂ) (f := fun t : ℂ => fun i j => eval (D.P (y + t • b)) (pderiv j (φ i))) h2
  have d7 := hΦ.hasDerivAt.mul hδ
  have d8 := d2.unique d7
  rw [zero_smul, add_zero, h0, mul_zero, zero_add] at d8
  intro hz
  rw [hz, mul_zero] at d8
  exact hb d8

theorem J_smul (t : ℂ) (x : σ → ℂ) (j s : σ) : D.J (t • x) j s = t ^ (D.d j - 1) * D.J x j s :=
  Dat.hom_eval ((D.hom j).pderiv) t x

noncomputable def dJ : MvPolynomial σ ℂ := (Matrix.of fun j s => pderiv s (D.p j)).det

theorem eval_dJ (x : σ → ℂ) : eval x D.dJ = (D.J x).det := by rw [dJ, RingHom.map_det]; rfl

theorem dJ_hom : D.dJ.IsHomogeneous (∑ j, (D.d j - 1)) := by
  rw [dJ, ← det_transpose, Matrix.det_apply]
  refine IsHomogeneous.sum _ _ _ fun π _ => ?_
  have h1 : (∏ i, (Matrix.of fun j s => pderiv s (D.p j))ᵀ (π i) i).IsHomogeneous (∑ j, (D.d j - 1)) :=
    IsHomogeneous.prod _ _ _ fun i _ => (D.hom i).pderiv
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
  · rw [h, one_smul]; exact h1
  · rw [h, Units.neg_smul, one_smul]; exact h1.neg

end Pre

/-- restriction of a homogeneous polynomial to a line -/
noncomputable def lin1 (a b : σ → ℂ) (F : MvPolynomial σ ℂ) : Polynomial ℂ := aeval (fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i)) F

theorem lin1_eval (a b : σ → ℂ) (F : MvPolynomial σ ℂ) (t : ℂ) : (lin1 a b F).eval t = eval (a + t • b) F := by
  rw [lin1, ← Polynomial.coe_evalRingHom, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂, ← MvPolynomial.eval₂_id (g := a + t • b)]
  congr 1
  · ext z; simp [Polynomial.algebraMap_eq]
  · funext i; simp only [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

theorem lin1_coeff (a b : σ → ℂ) {F : MvPolynomial σ ℂ} {N : ℕ} (hF : F.IsHomogeneous N) : (lin1 a b F).coeff N = eval b F := by
  rw [lin1, F.as_sum, map_sum, Polynomial.finsetSum_coeff, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [aeval_monomial, eval_monomial, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
  congr 1
  have h1 : N = ∑ i ∈ m.support, m i := by
    have := hF (mem_support_iff.mp hm)
    rw [Finsupp.weight_apply] at this
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at this
    exact this.symm
  rw [Finsupp.prod, Finsupp.prod, h1]
  have h2 : ∀ i, (Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i)).natDegree ≤ 1 := fun i => by compute_degree
  have h3 : ∀ i, ((Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i)) ^ m i).natDegree ≤ m i := fun i =>
    (Polynomial.natDegree_pow_le).trans (by nlinarith [h2 i])
  have h4 : ∀ i, ((Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i)) ^ m i).coeff (m i) = b i ^ m i := fun i => by
    have := Polynomial.coeff_pow_of_natDegree_le (m := m i) (h2 i)
    rw [mul_one] at this
    rw [this]; simp
  have h5 : ∀ S : Finset σ, (∏ i ∈ S, (Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i)) ^ m i).coeff (∑ i ∈ S, m i) = ∏ i ∈ S, b i ^ m i := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi, Polynomial.coeff_mul_add_eq_of_natDegree_le (h3 i), ih, h4]
      exact (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => h3 i)
  exact h5 _

end NCL

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

open scoped ComplexOrder

namespace NCL

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace Pre

variable {W : Type} [Group W] [Fintype W] (D : Pre σ W)

/-- twice the degree of the Jacobian is at most the number of roots -/
theorem count (R : Finset (σ → ℂ)) (h1 : ∀ β ∈ R, β ⬝ᵥ β = 1) (hn : ∀ β ∈ R, -β ∈ R)
    (a : σ → ℂ) (ha : ∀ β ∈ R, β ⬝ᵥ a ≠ 0)
    (hs0 : ∀ y w, D.act w y = y → (∀ β ∈ R, β ⬝ᵥ y ≠ 0) → w = 1)
    (hs1 : ∀ y w, ∀ β ∈ R, D.act w y = y → β ⬝ᵥ y = 0 → (∀ β' ∈ R, β' ⬝ᵥ y = 0 → β' = β ∨ β' = -β) →
      (∀ x, D.act w x = x) ∨ ∀ x, D.act w x = x - (2 * (β ⬝ᵥ x)) • β) :
    2 * ∑ j, (D.d j - 1) ≤ R.card := by
  classical
  -- a direction in general position
  let ker : (σ → ℂ) → Submodule ℂ (σ → ℂ) := fun v => LinearMap.ker (dotProductBilin ℂ ℂ v)
  have mker : ∀ v x, x ∈ ker v ↔ v ⬝ᵥ x = 0 := fun v x => by simp [ker]
  have hker : ∀ v, v ≠ 0 → ker v ≠ ⊤ := fun v hv h => hv (dotProduct_eq_zero _ fun x => (mker v x).mp (h ▸ Submodule.mem_top))
  let e : (σ → ℂ) → (σ → ℂ) → (σ → ℂ) := fun β β' => (β ⬝ᵥ a) • β' - (β' ⬝ᵥ a) • β
  have he : ∀ β ∈ R, ∀ β' ∈ R, e β β' = 0 → β' = β ∨ β' = -β := by
    intro β hβ β' hβ' h0
    have h2 : β' = ((β' ⬝ᵥ a) / (β ⬝ᵥ a)) • β := by
      have h3 := sub_eq_zero.mp h0
      rw [div_eq_inv_mul, ← smul_smul, ← h3, smul_smul, inv_mul_cancel₀ (ha β hβ), one_smul]
    set z := (β' ⬝ᵥ a) / (β ⬝ᵥ a)
    have h4 := h1 β' hβ'
    rw [h2, smul_dotProduct, dotProduct_smul, h1 β hβ] at h4
    have h5 : (z - 1) * (z + 1) = 0 := by simp only [smul_eq_mul] at h4; linear_combination h4
    rcases mul_eq_zero.mp h5 with h | h
    · left; rw [h2, sub_eq_zero.mp h, one_smul]
    · right; rw [h2, eq_neg_of_add_eq_zero_left h, neg_one_smul]
  let S : Finset (Submodule ℂ (σ → ℂ)) := R.image ker ∪ ((R ×ˢ R).filter fun x => e x.1 x.2 ≠ 0).image fun x => ker (e x.1 x.2)
  have hS : ⊤ ∉ S := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨β, hβ, h⟩ := Finset.mem_image.mp h
      refine hker β (fun h0 => ?_) h
      have := h1 β hβ; rw [h0] at this; simp at this
    · obtain ⟨x, hx, h⟩ := Finset.mem_image.mp h
      exact hker _ (Finset.mem_filter.mp hx).2 h
  obtain ⟨b, hb⟩ := (Set.ne_univ_iff_exists_notMem _).mp (Subspace.biUnion_ne_univ_of_top_notMem hS)
  simp only [Set.mem_iUnion, not_exists] at hb
  have hb1 : ∀ β ∈ R, β ⬝ᵥ b ≠ 0 := fun β hβ h0 =>
    hb (ker β) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hβ)) ((mker _ _).mpr h0)
  have hb2 : ∀ β ∈ R, ∀ β' ∈ R, e β β' ⬝ᵥ b = 0 → β' = β ∨ β' = -β := by
    intro β hβ β' hβ' h0
    by_contra hne
    have h2 : e β β' ≠ 0 := fun h => hne (he β hβ β' hβ' h)
    exact hb (ker (e β β')) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(β, β'), Finset.mem_filter.mpr ⟨Finset.mk_mem_product hβ hβ', h2⟩, rfl⟩)) ((mker _ _).mpr h0)
  -- the polynomial on the line
  set q := lin1 a b D.dJ with hq
  have hqe : ∀ t, q.eval t = (D.J (a + t • b)).det := fun t => by rw [hq, lin1_eval, eval_dJ]
  have hN : q.coeff (∑ j, (D.d j - 1)) ≠ 0 := by
    rw [hq, lin1_coeff a b D.dJ_hom, eval_dJ]
    exact D.det_J_ne_zero b fun w hw => hs0 b w hw hb1
  have hq0 : q ≠ 0 := fun h => hN (by rw [h]; simp)
  have hdeg : ∑ j, (D.d j - 1) ≤ q.natDegree := Polynomial.le_natDegree_of_ne_zero hN
  -- roots
  let F : (σ → ℂ) → ℂ := fun β => -(β ⬝ᵥ a) / (β ⬝ᵥ b)
  have hF : ∀ β ∈ R, ∀ t, β ⬝ᵥ (a + t • b) = 0 ↔ F β = t := by
    intro β hβ t
    have := hb1 β hβ
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, div_eq_iff this]
    constructor <;> intro h <;> linear_combination -h
  have hroot : ∀ t, q.IsRoot t → ∃ β ∈ R, F β = t := by
    intro t ht
    by_contra hcon
    push Not at hcon
    refine D.det_J_ne_zero (a + t • b) (fun w hw => hs0 _ w hw fun β hβ h0 => hcon β hβ ((hF β hβ t).mp h0)) ?_
    rw [← hqe]; exact ht
  have hsimple : ∀ t, q.IsRoot t → ¬ (Polynomial.derivative q).IsRoot t := by
    intro t ht hd
    obtain ⟨β, hβ, hFt⟩ := hroot t ht
    have hy := (hF β hβ t).mpr hFt
    refine D.simple_zero (a + t • b) β b (h1 β hβ) (hb1 β hβ) (fun w hw => hs1 _ w β hβ hw hy ?_) (by rw [← hqe]; exact ht) (δ := (Polynomial.derivative q).eval t) ?_ hd
    · intro β' hβ' h0
      refine hb2 β hβ β' hβ' ?_
      have e1 : β ⬝ᵥ a = -t * (β ⬝ᵥ b) := by rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hy; linear_combination hy
      have e2 : β' ⬝ᵥ a = -t * (β' ⬝ᵥ b) := by rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at h0; linear_combination h0
      simp only [e]
      rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, e1, e2]; simp only [smul_eq_mul]; ring
    · have h2 : (fun x : ℂ => (D.J (a + t • b + x • b)).det) = fun x => q.eval (t + x) := by
        funext x; rw [hqe]; congr 2; rw [add_smul, add_assoc]
      rw [h2]
      have h3 := q.hasDerivAt (t + 0)
      have h4 := h3.comp_const_add t 0
      rwa [add_zero] at h4
  have hnd : q.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro t
    rw [Polynomial.count_roots]
    by_contra hcon
    push Not at hcon
    obtain ⟨h2, h3⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hq0).mp hcon
    exact hsimple t h2 h3
  have hcard : q.roots.toFinset.card = q.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnd]
    exact (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits q))
  -- two roots of the system on each zero
  have h2 : 2 * q.roots.toFinset.card ≤ R.card := by
    have hfib : ∀ t ∈ q.roots.toFinset, 2 ≤ (R.filter fun β => F β = t).card := by
      intro t ht
      have ht' : q.IsRoot t := Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp ht)
      obtain ⟨β, hβ, hFt⟩ := hroot t ht'
      have hne : β ≠ -β := fun h => by
        have h3 : β = 0 := by
          have : (2 : ℂ) • β = 0 := by rw [two_smul]; nth_rewrite 1 [h]; simp
          exact (smul_eq_zero.mp this).resolve_left two_ne_zero
        have := h1 β hβ; rw [h3] at this; simp at this
      rw [← Finset.card_pair hne]
      refine Finset.card_le_card fun x hx => ?_
      rcases Finset.mem_insert.mp hx with h | h
      · rw [h]; exact Finset.mem_filter.mpr ⟨hβ, hFt⟩
      · rw [Finset.mem_singleton.mp h]
        refine Finset.mem_filter.mpr ⟨hn β hβ, ?_⟩
        simp only [F, neg_dotProduct]; rw [neg_neg, div_neg, ← neg_div]; exact hFt
    calc 2 * q.roots.toFinset.card = ∑ t ∈ q.roots.toFinset, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ t ∈ q.roots.toFinset, (R.filter fun β => F β = t).card := Finset.sum_le_sum hfib
      _ = (q.roots.toFinset.biUnion fun t => R.filter fun β => F β = t).card := by
          rw [Finset.card_biUnion]
          intro x _ y _ hxy
          rw [Function.onFun, Finset.disjoint_left]
          intro β hβ hβ'
          exact hxy ((Finset.mem_filter.mp hβ).2.symm.trans (Finset.mem_filter.mp hβ').2)
      _ ≤ R.card := Finset.card_le_card fun x hx => by
          obtain ⟨t, -, h⟩ := Finset.mem_biUnion.mp hx
          exact (Finset.mem_filter.mp h).1
  omega

/-- the degrees from a Coxeter element -/
theorem degs (hpos : ∀ j, 0 < D.d j) (c : W) (hc : ∀ x, D.act c x = x → x = 0) {v : σ → ℂ} (hv0 : v ≠ 0)
    (hv : D.act c v = Complex.exp (2 * Real.pi * Complex.I / orderOf c) • v)
    (hreg : ∀ w, D.act w v = v → w = 1)
    (hm : ∀ x, D.act c x = Complex.exp (2 * Real.pi * Complex.I / orderOf c) • x → ∃ a : ℂ, x = a • v)
    (hN : 2 * ∑ j, (D.d j - 1) ≤ Fintype.card σ * orderOf c) :
    (∃ last, D.d last = orderOf c ∧ ∀ j, j ≠ last → D.d j < orderOf c) ∧ 2 * ∑ j, D.d j = Fintype.card σ * (orderOf c + 2) := by
  classical
  set h := orderOf c with hh
  have ho : 0 < h := orderOf_pos c
  have hoR : (0 : ℝ) < h := by exact_mod_cast ho
  set ζ := Complex.exp (2 * Real.pi * Complex.I / h) with hζ
  have hprim : IsPrimitiveRoot ζ h := Complex.isPrimitiveRoot_exp h ho.ne'
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  let C := (D.J v)ᵀ
  have hC : IsUnit C.det := by rw [det_transpose]; exact isUnit_iff_ne_zero.mpr (D.det_J_ne_zero v hreg)
  have hcol : ∀ j, D.act c (grad (D.p j) v) = ζ ^ (D.d j - 1) • grad (D.p j) v := by
    intro j
    rw [← D.grad_inv (D.p j) c (fun x => D.inv c x j), hv]
    funext s
    exact D.J_smul ζ v j s
  have hRC : D.R c * C = C * diagonal fun j => ζ ^ (D.d j - 1) := by
    refine Matrix.ext fun i j => ?_
    rw [mul_diagonal]
    have := congrFun (hcol j) i
    rw [act_apply] at this
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [mul_comm]; exact this
  have hsum := D.tau_sum c hC hRC
  have hfx : D.fx c = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx; exact hc x (D.mem_fx.mp hx)
  rw [hfx, finrank_bot, Nat.sub_zero] at hsum
  have htau : ∀ m : ℕ, tau (ζ ^ m) = ((m % h : ℕ) : ℝ) / h := by
    intro m
    have h2 : ζ ^ m = ζ ^ (m % h) := by
      conv_lhs => rw [← Nat.div_add_mod m h, pow_add, pow_mul, hprim.pow_eq_one, one_pow, one_mul]
    have h3 : ζ ^ (m % h) = Complex.exp (2 * Real.pi * Complex.I * (((m % h : ℕ) : ℝ) / h : ℝ)) := by
      rw [hζ, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [h2, h3, tau_exp, Int.fract_eq_self]
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one hoR]; exact_mod_cast Nat.mod_lt m ho
  simp only [htau] at hsum
  have hsum' : 2 * ∑ j, (D.d j - 1) % h = Fintype.card σ * h := by
    rw [← Finset.sum_div] at hsum
    have : 2 * (∑ j, (((D.d j - 1) % h : ℕ) : ℝ)) = Fintype.card σ * h := by field_simp at hsum; linarith
    exact_mod_cast this
  have hle : ∀ j, (D.d j - 1) % h ≤ D.d j - 1 := fun j => Nat.mod_le _ _
  have heq : ∀ j, (D.d j - 1) % h = D.d j - 1 := by
    have h2 : ∑ j, (D.d j - 1) % h = ∑ j, (D.d j - 1) := le_antisymm (Finset.sum_le_sum fun j _ => hle j) (by omega)
    exact fun j => (Finset.sum_eq_sum_iff_of_le fun j _ => hle j).mp h2 j (Finset.mem_univ _)
  have hlt : ∀ j, D.d j ≤ h := fun j => by
    have := Nat.mod_lt (D.d j - 1) ho
    rw [heq] at this; have := hpos j; omega
  have hreal : ∀ x, D.act c (star x) = star (D.act c x) := by
    intro x; funext i
    simp only [act_apply, mulVec, dotProduct, Pi.star_apply, star_sum, star_mul']
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1; simp [R]
  have hstar : star ζ = ζ⁻¹ := by
    rw [Complex.inv_eq_conj (hprim.norm'_eq_one ho.ne')]; rfl
  have hcolne : ∀ j, grad (D.p j) v ≠ 0 := fun j h0 => hC.ne_zero (det_eq_zero_of_column_eq_zero j fun i => congrFun h0 i)
  -- columns with degree h
  have hc1 : ∀ j, D.d j = h → ∃ a : ℂ, star (grad (D.p j) v) = a • v := by
    intro j hj
    apply hm
    rw [hreal, hcol, star_smul, star_pow, hstar, hj]
    congr 1
    have : ζ⁻¹ ^ (h - 1) * ζ⁻¹ = 1 := by rw [← _root_.pow_succ, Nat.sub_add_cancel ho, inv_pow, hprim.pow_eq_one, inv_one]
    field_simp at this ⊢
    exact this
  have hex : ∃ last, D.d last = h := by
    obtain ⟨a, ha⟩ : ∃ a, C *ᵥ a = star v := ⟨C⁻¹ *ᵥ star v, by rw [mulVec_mulVec, mul_nonsing_inv _ hC, one_mulVec]⟩
    have h2 : C *ᵥ (diagonal (fun j => ζ ^ (D.d j - 1)) *ᵥ a) = C *ᵥ (ζ⁻¹ • a) := by
      rw [mulVec_mulVec, ← hRC, ← mulVec_mulVec, ha, mulVec_smul, ha, ← act_apply, hreal, hv, star_smul, hstar]
    have h3 := congrArg (fun x => C⁻¹ *ᵥ x) h2
    simp only [mulVec_mulVec, ← Matrix.mul_assoc, nonsing_inv_mul _ hC, one_mulVec, Matrix.one_mul] at h3
    have ha0 : a ≠ 0 := fun h0 => hv0 (star_eq_zero.mp (by rw [← ha, h0, mulVec_zero]))
    obtain ⟨j, hj⟩ := Function.ne_iff.mp ha0
    refine ⟨j, ?_⟩
    have h4 := congrFun h3 j
    rw [mulVec_diagonal] at h4
    have h5 : ζ ^ (D.d j - 1) = ζ⁻¹ := mul_right_cancel₀ hj h4
    have h6 : ζ ^ D.d j = 1 := by
      rw [← Nat.sub_add_cancel (hpos j), _root_.pow_succ, h5, inv_mul_cancel₀ hζ0]
    exact le_antisymm (hlt j) (Nat.le_of_dvd (hpos j) (hprim.dvd_of_pow_eq_one _ h6))
  obtain ⟨last, hl⟩ := hex
  refine ⟨⟨last, hl, fun j hj => lt_of_le_of_ne (hlt j) fun hj' => ?_⟩, ?_⟩
  · obtain ⟨a, ha⟩ := hc1 j hj'
    obtain ⟨b, hb⟩ := hc1 last hl
    have ha0 : a ≠ 0 := fun h0 => hcolne j (star_eq_zero.mp (by rw [ha, h0, zero_smul]))
    have h2 : star (grad (D.p last) v) = (b / a) • star (grad (D.p j) v) := by
      rw [ha, hb, smul_smul, div_mul_cancel₀ _ ha0]
    have h3 : grad (D.p last) v = star (b / a) • grad (D.p j) v := by
      have := congrArg star h2; rwa [star_star, star_smul, star_star] at this
    -- a relation between columns
    have h4 : C *ᵥ (Pi.single last 1 - star (b / a) • Pi.single j 1) = 0 := by
      rw [mulVec_sub, mulVec_smul, mulVec_single_one, mulVec_single_one, sub_eq_zero]; exact h3
    have h5 := congrArg (fun x => C⁻¹ *ᵥ x) h4
    simp only [mulVec_mulVec, nonsing_inv_mul _ hC, one_mulVec, mulVec_zero] at h5
    have h6 := congrFun h5 last
    simp [Pi.single_apply, Ne.symm hj] at h6
  · have h2 : ∑ j, D.d j = ∑ j, (D.d j - 1) + Fintype.card σ := by
      rw [Fintype.card_eq_sum_ones, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => (Nat.sub_add_cancel (hpos j)).symm
    simp only [heq] at hsum'
    rw [h2]; ring_nf; ring_nf at hsum'; omega

end Pre

end NCL

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder

namespace NCL

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem el {c : ℝ} (hc : c < 0) : Tendsto (fun w : ℂ => Complex.exp (c * w)) (comap Complex.re atTop) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have : (fun w : ℂ => ‖Complex.exp (c * w)‖) = (fun x : ℝ => Real.exp (c * x)) ∘ Complex.re := by
    funext w; simp [Complex.norm_exp]
  rw [this]
  exact (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hc)).comp tendsto_comap

theorem eln : Tendsto (fun w : ℂ => Complex.exp (-w)) (comap Complex.re atTop) (𝓝 0) := by
  have := el (c := -1) (by norm_num)
  simpa using this

theorem bnd {E : Type} [TopologicalSpace E] {Ψ : E → ℂ} {z : E} (h : ContinuousAt Ψ z) : ∃ C, ∀ᶠ u in 𝓝 z, ‖Ψ u‖ ≤ C :=
  ⟨‖Ψ z‖ + 1, (h.norm.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le⟩

theorem expd (C : Matrix σ σ ℂ) (t : σ → ℝ) (x : ℂ) : (C * diagonal (fun k => Complex.exp (t k * x))).det = C.det * Complex.exp ((∑ k, t k : ℝ) * x) := by
  rw [det_mul, det_diagonal, ← Complex.exp_sum, Complex.ofReal_sum, Finset.sum_mul]

/-- the local logarithm at the point `exp w1` -/
noncomputable def lg (w1 z : ℂ) : ℂ := Complex.log (z / Complex.exp w1) + w1

theorem lg_exp (w1 : ℂ) {z : ℂ} (hz : z ≠ 0) : Complex.exp (lg w1 z) = z := by
  rw [lg, Complex.exp_add, Complex.exp_log (div_ne_zero hz (Complex.exp_ne_zero _)), div_mul_cancel₀ _ (Complex.exp_ne_zero _)]

theorem lg_self (w1 : ℂ) : lg w1 (Complex.exp w1) = w1 := by rw [lg, div_self (Complex.exp_ne_zero _), Complex.log_one, zero_add]

theorem lg_cont (w1 : ℂ) : ContinuousAt (lg w1) (Complex.exp w1) := by
  unfold lg
  refine ContinuousAt.add (ContinuousAt.clog (by fun_prop) ?_) continuousAt_const
  rw [div_self (Complex.exp_ne_zero _)]; exact Complex.one_mem_slitPlane

/-- transfer of a bound in the logarithmic coordinate -/
theorem bd_root {G : ℂ → ℂ} (hp : ∀ w, G (w + 2 * Real.pi * Complex.I) = G w) (w1 : ℂ) {C : ℝ} (h : ∀ᶠ u in 𝓝[≠] w1, ‖G u‖ ≤ C) :
    ∃ C, ∀ᶠ z in 𝓝[≠] (Complex.exp w1), ∀ w, Complex.exp w = z → ‖G w‖ ≤ C := by
  refine ⟨C, ?_⟩
  rw [eventually_nhdsWithin_iff] at h
  have h1 := (lg_cont w1).tendsto
  rw [lg_self] at h1
  filter_upwards [mem_nhdsWithin_of_mem_nhds (h1.eventually h), self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds (Complex.exp_ne_zero w1))] with z h2 h3 h4 w hw
  rw [per_exp hp (hw.trans (lg_exp w1 h4).symm)]
  exact h2 fun h5 => h3 (by rw [← lg_exp w1 h4, h5]; rfl)

namespace Dat

variable {W : Type} [Group W] [Fintype W] {D : Dat σ W} {M : ℕ} {a : ℤ → W}

theorem root_cases (hM : 1 ≤ M) {z : ℂ} (hz : z ^ M = 1) : ∃ j < M, z = Complex.exp ⟨0, st M j⟩ := by
  obtain ⟨i, hi⟩ := UU_cover hM z
  obtain ⟨j, _, h⟩ := root_ov hM hz hi
  exact ⟨j, j.2, h⟩

theorem deg (hM : 1 ≤ M) {e : σ → ℤ} {l0 : ℕ} {l : ℕ → ℕ} (hl : l0 + ∑ j ∈ Finset.range M, l j = Fintype.card σ)
    {C0 : Matrix σ σ ℂ} {t0 : σ → ℝ} {Ce : ℕ → Matrix σ σ ℂ} {te : ℕ → σ → ℝ} {Cc : Matrix σ σ ℂ} {b : σ → ℝ}
    (hC0 : IsUnit C0.det) (hCe : ∀ j, IsUnit (Ce j).det) (hCc : IsUnit Cc.det)
    (ht0 : 2 * ∑ k, t0 k = l0) (hte : ∀ j, 2 * ∑ k, te j k = l j) (hb : 2 * ∑ k, b k = 2 - Fintype.card σ)
    {φ0 : ℂ → Matrix σ σ ℂ} {φe : ℕ → ℂ → Matrix σ σ ℂ} {H Y : ℂ → Matrix σ σ ℂ}
    (y1 : ∀ w, Y (w + 2 * Real.pi * Complex.I) = D.R D.c * Y w) (y2 : ∀ w, IsUnit (Y w).det)
    (y3 : ∀ w0, Complex.exp w0 ^ M ≠ 1 → AnM (fun u => D.R (lf M a w0 u) * Y u) w0)
    (y4 : AnM φ0 0 ∧ IsUnit (φ0 0).det ∧ ∀ w, ‖Complex.exp w‖ < 1 → Y w = Ph0 D M a C0 t0 w * φ0 (Complex.exp w))
    (y5 : ∀ j < M, AnM (φe j) (Complex.exp ⟨0, st M j⟩) ∧ IsUnit (φe j (Complex.exp ⟨0, st M j⟩)).det ∧
        ∀ w ∈ hs' M j, Y w = PhE (Ce j) (te j) ⟨0, st M j⟩ w * φe j (Complex.exp w))
    (y6 : AnM H 0) (y7 : IsUnit (H 0).det) (y8 : ∀ w, 0 < w.re → Y w = PhI Cc b w * H (Complex.exp (-w)) * diagonal (fun k => Complex.exp (e k * w))) :
    ∑ k, e k ≤ Fintype.card σ - 1 := by
  classical
  by_contra hcon
  push Not at hcon
  let s : ℕ → ℂ := fun j => Complex.exp ⟨0, st M j⟩
  let G : ℂ → ℂ := fun w => Complex.exp (l0 * w) * (∏ j ∈ Finset.range M, (Complex.exp w - s j) ^ l j) * ((Y w).det ^ 2)⁻¹
  have hRs : ∀ g (A : Matrix σ σ ℂ), (D.R g * A).det ^ 2 = A.det ^ 2 := fun g A => by rw [det_mul, mul_pow, R_det_sq, one_mul]
  have hG1 : ∀ w, G (w + 2 * Real.pi * Complex.I) = G w := by
    intro w
    simp only [G]
    rw [y1, hRs]
    have : Complex.exp (l0 * (w + 2 * Real.pi * Complex.I)) = Complex.exp (l0 * w) := by
      rw [mul_add, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    rw [this]
    have h2 : Complex.exp (w + 2 * Real.pi * Complex.I) = Complex.exp w := by rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [h2]
  have hG2 : ∀ w : ℂ, Complex.exp w ^ M ≠ 1 → DifferentiableAt ℂ G w := by
    intro w hw
    have h1 := (y3 w hw).det.differentiableAt
    have h2 : (fun u => ((Y u).det ^ 2)⁻¹) = fun u => ((D.R (lf M a w u) * Y u).det ^ 2)⁻¹ := by funext u; rw [hRs]
    have h3 : DifferentiableAt ℂ (fun u => ((Y u).det ^ 2)⁻¹) w := by
      rw [h2]; exact (h1.pow 2).inv (by change (D.R (lf M a w w) * Y w).det ^ 2 ≠ 0; rw [hRs]; exact pow_ne_zero 2 (y2 w).ne_zero)
    exact DifferentiableAt.mul (by fun_prop) h3
  obtain ⟨Φ, hΦ1, hΦ2⟩ := desc hM hG2 hG1 (by
    intro z0 hz0
    rcases hz0 with rfl | hz0
    · let Ψ : ℂ → ℂ := fun z => (∏ j ∈ Finset.range M, (z - s j) ^ l j) * (C0.det ^ 2 * (φ0 z).det ^ 2)⁻¹
      have h1 : ContinuousAt Ψ 0 := by
        refine ContinuousAt.mul (by fun_prop) (ContinuousAt.inv₀ (continuousAt_const.mul (y4.1.det.continuousAt.pow 2)) ?_)
        exact mul_ne_zero (pow_ne_zero 2 hC0.ne_zero) (pow_ne_zero 2 y4.2.1.ne_zero)
      obtain ⟨C, hC⟩ := bnd h1
      refine ⟨C, ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds hC, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with z hz1 hz2 w hw
      have h2 : G w = Ψ z := by
        simp only [G, Ψ]
        rw [y4.2.2 w (by rw [hw]; simpa using hz2), Ph0, Matrix.mul_assoc, hRs, det_mul, PhI, expd, hw]
        have h3 : Complex.exp ((∑ k, t0 k : ℝ) * w) ^ 2 = Complex.exp (l0 * w) := by
          rw [← Complex.exp_nat_mul]; congr 1
          have : ((2 * ∑ k, t0 k : ℝ) : ℂ) = l0 := by rw [ht0]; simp
          rw [← this]; push_cast; ring
        rw [mul_pow, mul_pow, h3]
        have := Complex.exp_ne_zero (l0 * w)
        field_simp
      rw [h2]; exact hz1
    · obtain ⟨j, hj, rfl⟩ := root_cases hM hz0
      set w1 : ℂ := ⟨0, st M j⟩ with hw1
      let Ψ : ℂ → ℂ := fun u => Complex.exp (l0 * u) * ((∏ i ∈ (Finset.range M).erase j, (Complex.exp u - s i) ^ l i) * (dslope Complex.exp w1 u) ^ l j) * ((Ce j).det ^ 2 * (φe j (Complex.exp u)).det ^ 2)⁻¹
      have h1 : ContinuousAt Ψ w1 := by
        have h2 : ContinuousAt (dslope Complex.exp w1) w1 := continuousAt_dslope_same.mpr (Complex.differentiable_exp _)
        have h3 : ContinuousAt (fun u => (φe j (Complex.exp u)).det) w1 :=
          ContinuousAt.comp (f := Complex.exp) (g := fun z => (φe j z).det) (y5 j hj).1.det.continuousAt Complex.continuous_exp.continuousAt
        refine ContinuousAt.mul (ContinuousAt.mul (by fun_prop) (ContinuousAt.mul (by fun_prop) (h2.pow _))) (ContinuousAt.inv₀ (continuousAt_const.mul (h3.pow 2)) ?_)
        exact mul_ne_zero (pow_ne_zero 2 (hCe j).ne_zero) (pow_ne_zero 2 (y5 j hj).2.1.ne_zero)
      obtain ⟨C, hC⟩ := bnd h1
      refine bd_root hG1 w1 (C := C) ?_
      have h4 : hs' M j ∈ 𝓝 w1 := (strip_open _ _).mem_nhds ⟨by change _ < st M j; linarith [(piM hM).1], by change st M j < _; linarith [(piM hM).1]⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds hC, mem_nhdsWithin_of_mem_nhds h4, self_mem_nhdsWithin] with u hu1 hu2 hu3
      have hu0 : u - w1 ≠ 0 := sub_ne_zero.mpr hu3
      have h2 : G u = Ψ u := by
        simp only [G, Ψ]
        rw [(y5 j hj).2.2 u hu2, det_mul, PhE, expd, ← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hj)]
        have h3 : Complex.exp ((∑ k, te j k : ℝ) * Complex.log (u - w1)) ^ 2 = (u - w1) ^ l j := by
          rw [← Complex.exp_nat_mul]
          have : ((2 * ∑ k, te j k : ℝ) : ℂ) = l j := by rw [hte]; simp
          rw [← mul_assoc, show ((2 : ℕ) : ℂ) * ((∑ k, te j k : ℝ) : ℂ) = l j by rw [← this]; push_cast; ring, Complex.exp_nat_mul, Complex.exp_log hu0]
        have h5 : Complex.exp u - s j = dslope Complex.exp w1 u * (u - w1) := by
          rw [dslope_of_ne _ hu3, slope_def_field, div_mul_cancel₀ _ hu0]
        rw [mul_pow, mul_pow, h3, h5, mul_pow]
        have := pow_ne_zero (l j) hu0
        field_simp
      rw [h2]; exact hu1)
  -- infinity
  set N : ℤ := 2 * ∑ k, e k - 2 * (Fintype.card σ - 1) with hN
  have hN1 : 0 < N := by omega
  let Ψ : ℂ → ℂ := fun z => (∏ j ∈ Finset.range M, (1 - s j * z) ^ l j) * (Cc.det ^ 2 * (H z).det ^ 2)⁻¹
  have hΨ : ContinuousAt Ψ 0 := by
    refine ContinuousAt.mul (by fun_prop) (ContinuousAt.inv₀ (continuousAt_const.mul (y6.det.continuousAt.pow 2)) ?_)
    exact mul_ne_zero (pow_ne_zero 2 hCc.ne_zero) (pow_ne_zero 2 y7.ne_zero)
  have hG3 : Tendsto G (comap Complex.re atTop) (𝓝 0) := by
    have h1 := (hΨ.tendsto.comp eln).mul (el (c := -(N : ℝ)) (by simpa using hN1))
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with w hw
    simp only [Function.comp, Ψ, G]
    rw [y8 w hw, det_mul, det_mul, PhI, expd, det_diagonal, ← Complex.exp_sum]
    have h2 : ∀ j, (Complex.exp w - s j) ^ l j = Complex.exp (l j * w) * (1 - s j * Complex.exp (-w)) ^ l j := by
      intro j
      rw [Complex.exp_nat_mul, ← mul_pow, mul_sub, mul_one, mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    simp only [h2]
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum, mul_pow, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    simp only [mul_inv, ← Complex.exp_neg]
    have h3 : Complex.exp (((-(N : ℝ) : ℝ) : ℂ) * w) = Complex.exp (l0 * w) * Complex.exp (∑ j ∈ Finset.range M, l j * w) *
        Complex.exp (-(((2 : ℕ) : ℂ) * (((∑ k, b k : ℝ) : ℂ) * w))) * Complex.exp (-(((2 : ℕ) : ℂ) * ∑ k, e k * w)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      have e1 : (l0 : ℂ) + ∑ j ∈ Finset.range M, (l j : ℂ) = Fintype.card σ := by exact_mod_cast hl
      have e2 : ((2 * ∑ k, b k : ℝ) : ℂ) = 2 - Fintype.card σ := by rw [hb]; push_cast; ring
      have e3 : ((N : ℝ) : ℂ) = 2 * ∑ k, (e k : ℂ) - 2 * (Fintype.card σ - 1) := by rw [hN]; push_cast; ring
      push_cast at e2 e3 ⊢
      rw [e3]
      linear_combination (-w) * e1 + w * e2
    rw [h3]; ring
  have h4 := hΦ2 1 ((ns_iff hM 1).mp (Or.inl (by simp)))
  rw [entire_zero hΦ1 (desc_lim hM hΦ2 hG3)] at h4
  have h5 : G 1 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (sub_ne_zero.mpr fun h => ?_))) (inv_ne_zero (pow_ne_zero 2 (y2 1).ne_zero))
    exact (ns_iff hM 1).mp (Or.inl (by simp)) (by rw [h]; exact st_exp hM j)
  exact h5 h4.symm

end Dat

end NCL

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder

namespace NCL

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem pbd (q : MvPolynomial σ ℂ) (C : Matrix σ σ ℂ) (B : ℝ) : ∃ K, ∀ x : σ → ℂ, ‖x‖ ≤ B → ‖eval (C *ᵥ x) q‖ ≤ K := by
  have h1 : Continuous fun x : σ → ℂ => eval (C *ᵥ x) q := (MvPolynomial.continuous_eval q).comp (by fun_prop)
  obtain ⟨K, hK⟩ := ((isCompact_closedBall (0 : σ → ℂ) B).image h1).isBounded.exists_norm_le
  exact ⟨K, fun x hx => hK _ ⟨x, mem_closedBall_zero_iff.mpr hx, rfl⟩⟩

theorem colbd {φ : ℂ → Matrix σ σ ℂ} {z : ℂ} (h : AnM φ z) (m : σ) : ∃ B, ∀ᶠ u in 𝓝 z, ∀ c : σ → ℂ, (∀ k, ‖c k‖ ≤ 1) → ‖fun k => c k * φ u k m‖ ≤ B := by
  have h1 : ContinuousAt (fun u => fun k => φ u k m) z := continuousAt_pi.mpr fun k => (h k m).continuousAt
  refine ⟨‖fun k => φ z k m‖ + 1, (h1.norm.eventually_lt_const (lt_add_one _)).mono fun u hu c hc => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
  rw [norm_mul]
  calc ‖c k‖ * ‖φ u k m‖ ≤ 1 * ‖φ u k m‖ := by gcongr; exact hc k
    _ ≤ _ := by rw [one_mul]; exact (norm_le_pi_norm (fun k => φ u k m) k).trans hu.le

theorem colmul (C φ : Matrix σ σ ℂ) (g : σ → ℂ) (m : σ) : (fun i => (C * diagonal g * φ) i m) = C *ᵥ (fun k => g k * φ k m) := by
  funext i
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [diagonal_mul]; rfl

namespace Dat

variable {W : Type} [Group W] [Fintype W] {D : Dat σ W} {M : ℕ} {a : ℤ → W}

theorem fixS_conj (g x : W) (y : σ → ℂ) : y ∈ D.fixS (g * x * g⁻¹) ↔ D.act g⁻¹ y ∈ D.fixS x := by
  rw [mem_fixS, mem_fixS, act_mul, act_mul]
  constructor <;> intro h
  · have := congrArg (D.act g⁻¹) h
    rwa [← act_mul D g⁻¹ g, inv_mul_cancel, act_one] at this
  · rw [h, ← act_mul, mul_inv_cancel, act_one]

theorem cod_conj (g x : W) : D.cod (g * x * g⁻¹) = D.cod x := by
  have h1 : ∀ g x : W, D.cod (g * x * g⁻¹) ≤ D.cod x := by
    intro g x
    have h : finrank ℂ (D.fixS x) ≤ finrank ℂ (D.fixS (g * x * g⁻¹)) := by
      refine LinearMap.finrank_le_finrank_of_injective (f := ((D.act g).restrict (p := D.fixS x) (q := D.fixS (g * x * g⁻¹)) fun y hy => ?_)) ?_
      · rw [fixS_conj, ← act_mul, inv_mul_cancel, act_one]; exact hy
      · intro y y' h
        have := congrArg (fun z => D.act g⁻¹ z.1) h
        simp only [LinearMap.restrict_coe_apply] at this
        rw [← act_mul, ← act_mul, inv_mul_cancel, act_one, act_one] at this
        exact Subtype.ext this
    unfold cod; omega
  refine le_antisymm (h1 g x) ?_
  have := h1 g⁻¹ (g * x * g⁻¹)
  rwa [show g⁻¹ * (g * x * g⁻¹) * g⁻¹⁻¹ = x by group] at this

theorem sum_shift (ha : ∀ j, a (j + M) = D.c * a j * D.c⁻¹) : ∑ i ∈ Finset.range M, D.cod (a (i + 1)) = ∑ i ∈ Finset.range M, D.cod (a i) := by
  have h1 := Finset.sum_range_succ (fun i : ℕ => D.cod (a i)) M
  have h2 := Finset.sum_range_succ' (fun i : ℕ => D.cod (a i)) M
  have h3 : D.cod (a (M : ℤ)) = D.cod (a ((0 : ℕ) : ℤ)) := by
    have := ha 0; rw [zero_add] at this
    rw [this, cod_conj]; rfl
  push_cast at h1 h2 h3
  omega

/-- the exponents at infinity -/
theorem specInf (D : Dat σ W) : ∃ (C : Matrix σ σ ℂ) (b : σ → ℝ) (k0 : σ) (β : ℂ), IsUnit C.det ∧
    D.R D.c * C = C * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * b k)) ∧ 2 * ∑ k, b k = 2 - Fintype.card σ ∧
    b k0 = 1 / D.h ∧ (∀ k, k ≠ k0 → b k < 0) ∧ (fun i => C i k0) = β • D.v1 := by
  classical
  obtain ⟨C, t, hC, ht, hs, hsum⟩ := D.spec D.c
  have hh : (2 : ℝ) ≤ D.h := by exact_mod_cast D.h_ge
  have hcol : ∀ k, D.act D.c (fun i => C i k) = Complex.exp (2 * Real.pi * Complex.I * t k) • (fun i => C i k) := by
    intro k; funext i
    have := congrFun (congrFun hs i) k
    rw [mul_diagonal, mul_comm] at this
    exact this
  have hx : C *ᵥ (C⁻¹ *ᵥ D.v1) = D.v1 := by rw [mulVec_mulVec, mul_nonsing_inv _ hC, one_mulVec]
  set x := C⁻¹ *ᵥ D.v1
  have hx0 : ∃ k, x k ≠ 0 := by
    by_contra h; push Not at h
    apply D.v1_ne; rw [← hx, show x = 0 from funext h, mulVec_zero]
  obtain ⟨k0, hk0⟩ := hx0
  have h1 : Complex.exp (2 * Real.pi * Complex.I * t k0) = D.ze := by
    have h2 : C *ᵥ ((diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * t k))) *ᵥ x) = C *ᵥ (D.ze • x) := by
      rw [mulVec_mulVec, ← hs, ← mulVec_mulVec, hx, mulVec_smul, hx]; exact D.c_v1
    have h3 := congrArg (fun y => C⁻¹ *ᵥ y) h2
    simp only [mulVec_mulVec, ← Matrix.mul_assoc, nonsing_inv_mul _ hC, Matrix.one_mul, one_mulVec] at h3
    have h4 := congrFun h3 k0
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h4
    exact mul_right_cancel₀ hk0 h4
  have h2 : t k0 = 1 / D.h := by
    have h3 := tau_exp (t k0)
    have h4 := tau_exp (1 / D.h)
    rw [h1] at h3
    have h5 : Complex.exp (2 * Real.pi * Complex.I * ((1 / D.h : ℝ) : ℂ)) = D.ze := by rw [ze]; congr 1; push_cast; ring
    rw [h5, h3, Int.fract_eq_self.mpr (ht k0), Int.fract_eq_self.mpr ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩] at h4
    exact h4
  obtain ⟨β, hβ⟩ := D.v1_mult (fun i => C i k0) (by rw [hcol, h1])
  refine ⟨C, fun k => if k = k0 then t k else t k - 1, k0, β, hC, ?_, ?_, by simp [h2], fun k hk => ?_, hβ⟩
  · rw [hs]; congr 2; funext k
    beta_reduce
    split_ifs
    · rfl
    · push_cast; rw [mul_sub, Complex.exp_sub, mul_one, Complex.exp_two_pi_mul_I, div_one]
  · have h3 : ∀ k, (if k = k0 then t k else t k - 1) = t k - 1 + if k = k0 then 1 else 0 := fun k => by split_ifs <;> ring
    rw [cod_c] at hsum
    simp only [h3]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ k0]
    simp; linarith
  · simp only [if_neg hk]; linarith [(ht k).2]

theorem Web.smul {f : ℂ → σ → ℂ} (h : D.Web M a f) (s : ℂ) : D.Web M a (fun w => s • f w) := by
  refine ⟨fun w hw => (h.an1 w hw).const_smul (c := s), fun w hw => (h.an2 w hw).const_smul (c := s), fun j w h1 h2 => ?_, fun w => ?_⟩
  · refine ((h.an3 j w h1 h2).const_smul (c := s)).congr (Eventually.of_forall fun u => ?_)
    simp only [Pi.smul_apply]; split_ifs
    · rfl
    · rw [map_smul]
  · beta_reduce; rw [h.per, map_smul]

theorem Web.of (hM : 1 ≤ M) {Y : ℂ → Matrix σ σ ℂ} (y1 : ∀ w, Y (w + 2 * Real.pi * Complex.I) = D.R D.c * Y w)
    (y3 : ∀ w0, Complex.exp w0 ^ M ≠ 1 → AnM (fun u => D.R (lf M a w0 u) * Y u) w0) (m : σ) : D.Web M a (fun w i => Y w i m) := by
  have hc : ∀ (g : W) (A : Matrix σ σ ℂ), (fun i => (D.R g * A) i m) = D.act g (fun i => A i m) := fun g A => rfl
  have h1 : ∀ w0, Complex.exp w0 ^ M ≠ 1 → AnalyticAt ℂ (fun u => D.act (lf M a w0 u) (fun i => Y u i m)) w0 := fun w0 h =>
    analyticAt_pi_iff.mpr fun i => y3 w0 h i m
  refine ⟨fun w hw => ?_, fun w hw => ?_, fun j w h2 h3 => ?_, fun w => ?_⟩
  · refine (h1 w ((ns_iff hM w).mp (Or.inr hw))).congr (Eventually.of_forall fun u => ?_)
    beta_reduce; rw [lf_one (Or.inl (hw _)), act_one]
  · refine (h1 w ((ns_iff hM w).mp (Or.inl (ne_of_gt hw)))).congr (Eventually.of_forall fun u => ?_)
    beta_reduce; rw [lf_one (Or.inr hw.le), act_one]
  · refine (h1 w ((ns_iff hM w).mp (Or.inl (ne_of_lt h3)))).congr (Eventually.of_forall fun u => ?_)
    beta_reduce
    have hj : fl M w.im = j := (fl_iff hM _ _).mpr ⟨h2.ge, by rw [h2]; exact st_lt hM (lt_add_one j)⟩
    rw [lf, hj]
    by_cases h4 : u.im < st M j
    · rw [if_neg (fun h => h.2.2 h4), if_pos h4, act_one]
    · rw [if_pos ⟨h2, h3, h4⟩, if_neg h4]
  · beta_reduce; rw [y1, hc]

/-- no root of the pencil outside the marked points -/
theorem WL.rts (hM : 1 ≤ M) {p : σ → ℂ} {f : ℂ → σ → ℂ} (h : D.WL M a p f) : D.Rts M p := by
  intro z0 hz
  by_contra hne
  have hz0 : z0 ≠ 0 := fun h => hne (by rw [h, zero_mul])
  have hzM : z0 ^ M ≠ 1 := fun h => hne (by rw [h, sub_self, mul_zero])
  set w0 := Complex.log z0
  have he : Complex.exp w0 = z0 := Complex.exp_log hz0
  have hw0 := (ns_iff hM w0).mpr (by rwa [he])
  -- an analytic local lift
  have hF : ∃ F : ℂ → σ → ℂ, AnalyticAt ℂ F w0 ∧ ∀ᶠ u in 𝓝 w0, D.P (F u) = D.qe p u := by
    have ho : ∀ᶠ u in 𝓝 w0, Complex.exp u ^ M ≠ 1 := by
      have : Continuous fun u : ℂ => Complex.exp u ^ M := by fun_prop
      exact this.continuousAt.eventually_ne (by rwa [he])
    have hl : ∀ᶠ u in 𝓝 w0, D.P (f u) = D.qe p u := ho.mono fun u hu => h.lift u ((ns_iff hM u).mpr hu)
    by_cases h1 : ∀ j, w0.im ≠ st M j
    · exact ⟨f, h.an1 w0 h1, hl⟩
    · push Not at h1
      obtain ⟨j, hj⟩ := h1
      rcases lt_or_gt_of_ne (hw0.resolve_right fun h => h j hj) with h3 | h3
      · refine ⟨_, h.an3 j w0 hj h3, hl.mono fun u hu => ?_⟩
        beta_reduce; split_ifs
        · exact hu
        · rw [P_act]; exact hu
      · exact ⟨f, h.an2 w0 h3, hl⟩
  obtain ⟨F, hF1, hF2⟩ := hF
  have hP0 : D.P (F w0) = p - z0 • D.e := by rw [hF2.self_of_nhds, qe, he]
  have hd := (hasStrictFDerivAt_P (D := D) (F w0)).hasFDerivAt.comp_hasDerivAt w0 hF1.differentiableAt.hasDerivAt
  have hd2 : HasDerivAt (D.qe p) (-(z0 • D.e)) w0 := by
    have := ((Complex.hasDerivAt_exp w0).smul_const D.e).const_sub p
    rwa [he] at this
  have hd3 := hd.unique (hd2.congr_of_eventuallyEq hF2)
  obtain ⟨T, κ, h1, h2, h3⟩ := D.exists_kap p
  have hK : D.K p z0 ≠ ⊥ := by
    intro hb
    apply hz
    rw [mem_Q_iff_K]; exact hb
  have hlast : ∀ b ∈ D.K p z0, b D.last = 0 := by
    intro b hb
    have h4 : (D.J (F w0))ᵀ *ᵥ b = 0 := (D.K_ker hP0 b).mp hb
    have h5 : b ⬝ᵥ (D.J (F w0) *ᵥ deriv F w0) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, h4, zero_dotProduct]
    have h6 : D.J (F w0) *ᵥ deriv F w0 = -(z0 • D.e) := hd3
    rw [h6, dotProduct_neg, dotProduct_smul, neg_eq_zero, smul_eq_mul] at h5
    have := (mul_eq_zero.mp h5).resolve_left hz0
    rwa [e, dotProduct_single, mul_one] at this
  refine D.kap_ne h1 h3 (h2 z0 hK) hK (D.K_nondeg (h1 z0 (h2 z0 hK)) fun b hb => ?_)
  rw [D.eta_sym, D.kap_pair h1 h3 (h2 z0 hK) hb, hlast b hb, mul_zero]

theorem eLL : D.e D.last = 1 := by simp [Dat.e]

theorem eLN (j : σ) (h : j ≠ D.last) : D.e j = 0 := by simp [Dat.e, h]

/-- Lemma 10: each label with the length condition comes from a point (uses the splitting theorem) -/
theorem sur (hBG : BGSplit) (hM : 1 ≤ M) (ha : ∀ j, a (j + M) = D.c * a j * D.c⁻¹)
    (hlen : D.cod (pr a M * D.c) + ∑ i ∈ Finset.range M, D.cod (a (i + 1)) = Fintype.card σ) :
    ∃ p f, D.WL M a p f ∧ D.Rts M p := by
  classical
  obtain ⟨C0, t0, hC0, ht0, hs0, hc0⟩ := D.spec (pr a M * D.c)
  choose Ce te hCe hte hse hce using fun j : ℕ => D.spec (a j)⁻¹
  obtain ⟨Cc, b, k0, β, hCc, hsc, hb, hb0, hbn, hβ⟩ := D.specInf
  obtain ⟨e, φ0, φe, H, Y, y1, y2, y3, y4, y5, y6, y7, y8⟩ := glue hBG hM ha hC0 hs0 hCe hse hCc hsc
  have hh : (2 : ℝ) ≤ D.h := by exact_mod_cast D.h_ge
  have hh0 : (D.h : ℂ) ≠ 0 := by exact_mod_cast D.h_pos.ne'
  have hdeg := deg hM (l0 := D.cod (pr a M * D.c)) (l := fun j => D.cod (a j)) (by rw [← sum_shift ha]; exact hlen) hC0 hCe hCc hc0
    (fun j => by rw [hce, cod_inv]) hb y1 y2 y3 y4 y5 y6 y7 y8
  obtain ⟨m, hm⟩ : ∃ m, e m ≤ 0 := by
    by_contra h; push Not at h
    have : (Fintype.card σ : ℤ) ≤ ∑ k, e k := by
      calc (Fintype.card σ : ℤ) = ∑ _k : σ, (1 : ℤ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun k _ => h k
    omega
  let f0 : ℂ → σ → ℂ := fun w i => Y w i m
  have hf0 : D.Web M a f0 := Web.of hM y1 y3 m
  have hne0 : ∀ w, f0 w ≠ 0 := fun w h => (y2 w).ne_zero (Matrix.det_eq_zero_of_column_eq_zero m fun i => congrFun h i)
  let gI : ℂ → σ → ℂ := fun w k => Complex.exp (b k * w) * (H (Complex.exp (-w)) k m * Complex.exp (e m * w))
  have hfI : ∀ w : ℂ, 0 < w.re → f0 w = Cc *ᵥ gI w := by
    intro w hw
    simp only [f0]
    rw [y8 w hw, PhI, Matrix.mul_assoc, colmul]
    simp only [mul_diagonal]; rfl
  let xI : σ → ℂ := fun k => if k = k0 ∧ e m = 0 then H 0 k m else 0
  have hH : ∀ k, Tendsto (fun w : ℂ => H (Complex.exp (-w)) k m) (comap Complex.re atTop) (𝓝 (H 0 k m)) := fun k =>
    ((y6 k m).continuousAt.tendsto).comp eln
  have hem : (e m : ℝ) ≤ 0 := by exact_mod_cast hm
  have hlimI : Tendsto (fun w => Complex.exp (-(w / D.h)) • f0 w) (comap Complex.re atTop) (𝓝 (Cc *ᵥ xI)) := by
    have h1 : Tendsto (fun w => fun k => Complex.exp (((b k - 1 / D.h + e m : ℝ) : ℂ) * w) * H (Complex.exp (-w)) k m) (comap Complex.re atTop) (𝓝 xI) := by
      rw [tendsto_pi_nhds]; intro k
      by_cases h : k = k0 ∧ e m = 0
      · simp only [xI, if_pos h]
        refine (hH k).congr fun w => ?_
        rw [h.1, hb0, h.2]; simp
      · simp only [xI, if_neg h]
        have hneg : b k - 1 / D.h + e m < 0 := by
          have hp : (0 : ℝ) < 1 / D.h := by positivity
          by_cases hk : k = k0
          · have : e m ≠ 0 := fun h' => h ⟨hk, h'⟩
            have h2 : (e m : ℝ) < 0 := lt_of_le_of_ne hem (by exact_mod_cast this)
            rw [hk, hb0]; linarith
          · linarith [hbn k hk]
        simpa using (el hneg).mul (hH k)
    have hcts : Continuous fun x : σ → ℂ => Cc *ᵥ x := by fun_prop
    refine ((hcts.tendsto xI).comp h1).congr' ?_
    filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with w hw
    rw [hfI w hw, ← mulVec_smul]
    simp only [Function.comp]
    congr 1; funext k
    simp only [gI, Pi.smul_apply, smul_eq_mul]
    rw [show ((b k - 1 / D.h + e m : ℝ) : ℂ) * w = -(w / D.h) + b k * w + e m * w by push_cast; ring, Complex.exp_add, Complex.exp_add]; ring
  -- the basic invariants along the section
  let γ : σ → ℂ := fun j => if j = D.last then D.P (Cc *ᵥ xI) D.last else 0
  have key : ∀ j, ∃ q : ℂ, ∀ w, Complex.exp w ^ M ≠ 1 → eval (f0 w) (D.p j) = q + γ j * Complex.exp w := by
    intro j
    have hper : ∀ w, eval (f0 (w + 2 * Real.pi * Complex.I)) (D.p j) = eval (f0 w) (D.p j) := fun w => by rw [hf0.per]; exact inv_p j _ _
    obtain ⟨Φ, h1, h2⟩ := desc hM (G := fun w => eval (f0 w) (D.p j)) (hf0.inv_diff hM (D.p j) (inv_p j)) hper (by
      intro z0 hz0
      rcases hz0 with rfl | hz0
      · obtain ⟨B, hB⟩ := colbd y4.1 m
        obtain ⟨K, hK⟩ := pbd (D.p j) C0 B
        refine ⟨K, ?_⟩
        filter_upwards [mem_nhdsWithin_of_mem_nhds hB, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with z hz1 hz2 w hw
        have hz3 : ‖Complex.exp w‖ < 1 := by rw [hw]; simpa using hz2
        have h3 : f0 w = D.act (lam a (fl M w.im))⁻¹ (C0 *ᵥ fun k => Complex.exp (t0 k * w) * φ0 z k m) := by
          rw [← colmul, ← hw]
          simp only [f0]; rw [y4.2.2 w hz3, Ph0, Matrix.mul_assoc]; rfl
        rw [h3, inv_p]
        refine hK _ (hz1 _ fun k => ?_)
        rw [Complex.norm_exp] at hz3 ⊢
        have h5 : w.re < 0 := Real.exp_lt_one_iff.mp hz3
        have h6 : (t0 k * w : ℂ).re = t0 k * w.re := by simp
        rw [h6]; exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (ht0 k).1 h5.le)
      · obtain ⟨i, hi, rfl⟩ := root_cases hM hz0
        set w1 : ℂ := ⟨0, st M i⟩ with hw1
        obtain ⟨B, hB⟩ := colbd (y5 i hi).1 m
        obtain ⟨K, hK⟩ := pbd (D.p j) (Ce i) B
        refine bd_root hper w1 (C := K) ?_
        have h4 : hs' M i ∈ 𝓝 w1 := (strip_open _ _).mem_nhds ⟨by change _ < st M i; linarith [(piM hM).1], by change st M i < _; linarith [(piM hM).1]⟩
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Complex.continuous_exp.continuousAt.eventually hB), mem_nhdsWithin_of_mem_nhds h4,
          mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds w1 one_pos)] with u hu1 hu2 hu3
        have h3 : f0 u = Ce i *ᵥ fun k => Complex.exp (te i k * Complex.log (u - w1)) * φe i (Complex.exp u) k m := by
          rw [← colmul]
          simp only [f0]; rw [(y5 i hi).2.2 u hu2, PhE]
        rw [h3]
        refine hK _ (hu1 _ fun k => ?_)
        rw [Complex.norm_exp]
        have h6 : (te i k * Complex.log (u - w1) : ℂ).re = te i k * Real.log ‖u - w1‖ := by simp [Complex.log_re]
        rw [h6]
        refine Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (hte i k).1 (Real.log_nonpos (norm_nonneg _) ?_))
        rw [Metric.mem_ball, dist_eq_norm] at hu3; exact hu3.le)
    have h3 : Tendsto (fun w => (Complex.exp w)⁻¹ * eval (f0 w) (D.p j)) (comap Complex.re atTop) (𝓝 (γ j)) := by
      have h4 : Tendsto (fun w => eval (Complex.exp (-(w / D.h)) • f0 w) (D.p j)) (comap Complex.re atTop) (𝓝 (D.P (Cc *ᵥ xI) j)) :=
        ((MvPolynomial.continuous_eval (D.p j)).tendsto _).comp hlimI
      have h5 : ∀ w, (Complex.exp w)⁻¹ * eval (f0 w) (D.p j) = Complex.exp ((((D.d j : ℝ) / D.h - 1 : ℝ) : ℂ) * w) * eval (Complex.exp (-(w / D.h)) • f0 w) (D.p j) := by
        intro w
        rw [hom_eval (D.hom j), ← mul_assoc, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_neg]
        congr 2; push_cast; ring
      simp only [h5]
      by_cases hj : j = D.last
      · simp only [γ, if_pos hj]
        subst hj
        rw [D.d_last]
        have : ((D.h : ℝ) / D.h - 1) = 0 := by rw [div_self (by linarith), sub_self]
        simpa [this] using h4
      · simp only [γ, if_neg hj]
        have hneg : (D.d j : ℝ) / D.h - 1 < 0 := by
          have : (D.d j : ℝ) < D.h := by exact_mod_cast D.d_lt j hj
          rw [sub_neg, div_lt_one (by linarith)]; exact this
        simpa using (el hneg).mul h4
    refine ⟨Φ 0, fun w hw => ?_⟩
    have h4 := entire_affine h1 (desc_lim hM (G := fun w => (Complex.exp w)⁻¹ * eval (f0 w) (D.p j)) (Φ := fun z => z⁻¹ * Φ z) (fun w hw => by rw [h2 w hw]) h3) (Complex.exp w)
    rw [← h2 w hw]; exact h4
  choose q hq using key
  set g0 : ℂ := D.P (Cc *ᵥ xI) D.last with hg0
  have hPf : ∀ w, Complex.exp w ^ M ≠ 1 → D.P (f0 w) = q + (Complex.exp w * g0) • D.e := by
    intro w hw; funext j
    rw [Pi.add_apply, Pi.smul_apply]
    refine (hq j w hw).trans ?_
    simp only [γ]
    by_cases hj : j = D.last
    · subst hj; rw [if_pos rfl, eLL]; simp [hg0, mul_comm]
    · rw [if_neg hj, eLN _ hj]; simp
  have hg0n : g0 ≠ 0 := by
    intro h0
    -- constant on the right half plane
    have h1 : ∀ w ∈ {u : ℂ | 0 < u.re}, f0 w ∈ D.P ⁻¹' {q} := fun w hw => by
      rw [Set.mem_preimage, hPf w ((ns_iff hM w).mp (Or.inl (ne_of_gt hw))), h0, mul_zero, zero_smul, add_zero]; rfl
    have h2 : ContinuousOn f0 {u : ℂ | 0 < u.re} := fun w hw => (hf0.an2 w hw).continuousAt.continuousWithinAt
    have h3 : (f0 '' {u : ℂ | 0 < u.re}).Subsingleton :=
      Set.Countable.isTotallyDisconnected ((D.fiber_finite q).subset (Set.image_subset_iff.mpr h1)).countable _ subset_rfl ((right_convex 0).isPreconnected.image _ h2)
    have h4 : (1 : ℂ) ∈ {u : ℂ | 0 < u.re} := by simp
    have h5 := h3 ⟨_, sh_pos h4, rfl⟩ ⟨_, h4, rfl⟩
    rw [hf0.per] at h5
    exact hne0 1 (D.c_fix _ h5)
  have hxI : xI ≠ 0 := by
    intro h; apply hg0n; rw [hg0, h, mulVec_zero, P_zero]; rfl
  have hem0 : e m = 0 := by
    by_contra h; exact hxI (funext fun k => if_neg fun h' => h h'.2)
  have hxv : Cc *ᵥ xI = (H 0 k0 m * β) • D.v1 := by
    have h1 : xI = Pi.single k0 (H 0 k0 m) := by
      funext k; simp only [xI, hem0, and_true]
      by_cases h : k = k0
      · subst h; simp
      · simp [h]
    rw [h1, mulVec_single, mul_smul, ← hβ]; funext i; simp [mul_comm]
  set α : ℂ := H 0 k0 m * β with hα
  have hαn : α ≠ 0 := by
    intro h; apply hg0n; rw [hg0, hxv, h, zero_smul, P_zero]; rfl
  have hgα : g0 = -α ^ D.h := by
    rw [hg0, hxv, P_smul, P_v1, sc_e, Pi.smul_apply, eLL]; simp
  have hWL : D.WL M a (D.sc α⁻¹ q) (fun w => α⁻¹ • f0 w) := by
    refine ⟨hf0.smul _, fun w hw => ?_, ?_⟩
    · beta_reduce
      rw [P_smul, hPf w ((ns_iff hM w).mp hw), sc_line, qe, sub_eq_add_neg, ← neg_smul]
      congr 2
      rw [hgα, inv_pow]; field_simp
    · have h1 : Tendsto (fun w => fun k => gI w k - Complex.exp (w / D.h) * xI k) (comap Complex.re atTop) (𝓝 0) := by
        rw [tendsto_pi_nhds]; intro k
        by_cases hk : k = k0
        · subst hk
          have h2 : Tendsto (fun w : ℂ => dslope (fun z => H z k m) 0 (Complex.exp (-w))) (comap Complex.re atTop) (𝓝 (dslope (fun z => H z k m) 0 0)) :=
            ((continuousAt_dslope_same.mpr (y6 k m).differentiableAt).tendsto).comp eln
          have h3 := (el (c := 1 / D.h - 1) (by rw [sub_neg, div_lt_one (by linarith)]; linarith)).mul h2
          rw [zero_mul] at h3
          refine h3.congr fun w => ?_
          have h4 : H (Complex.exp (-w)) k m - H 0 k m = Complex.exp (-w) * dslope (fun z => H z k m) 0 (Complex.exp (-w)) := by
            rw [dslope_of_ne _ (Complex.exp_ne_zero _), slope_def_field, sub_zero, mul_div_cancel₀ _ (Complex.exp_ne_zero _)]
          simp only [gI, xI, hem0, and_true, if_true]
          rw [hb0]
          have h5 : Complex.exp (((1 / D.h - 1 : ℝ) : ℂ) * w) = Complex.exp (w / D.h) * Complex.exp (-w) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [h5, mul_assoc, ← h4]
          have h6 : (((1 / D.h : ℝ) : ℂ)) * w = w / D.h := by push_cast; ring
          rw [h6]; simp; ring
        · have h3 := (el (hbn k hk)).mul (hH k)
          rw [zero_mul] at h3
          refine h3.congr fun w => ?_
          simp only [gI, xI, hem0, and_true, if_neg hk]; simp
      have hcts : Continuous fun x : σ → ℂ => α⁻¹ • (Cc *ᵥ x) := by fun_prop
      have h2 := (hcts.tendsto 0).comp h1
      rw [mulVec_zero, smul_zero] at h2
      refine h2.congr' ?_
      filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with w hw
      simp only [Function.comp]
      have h3 : (fun k => gI w k - Complex.exp (w / D.h) * xI k) = gI w - Complex.exp (w / D.h) • xI := rfl
      rw [h3, mulVec_sub, mulVec_smul, hxv, ← hfI w hw, smul_sub, smul_smul, smul_smul, show α⁻¹ * Complex.exp (w / D.h) * α = Complex.exp (w / D.h) by field_simp]
  exact ⟨_, _, hWL, hWL.rts hM⟩

end Dat

end NCL

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder

namespace NCL

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace Dat

variable {W : Type} [Group W] [Fintype W] (D : Dat σ W) {M : ℕ}

def rp {G : Type} [Group G] {M : ℕ} (y : Fin M → G) : G := (List.ofFn y).reverse.prod

/-- extension of a tuple to all integers -/
def xt (hM : 1 ≤ M) (y : Fin M → W) (j : ℤ) : W :=
  D.c ^ (j / M) * y ⟨(j % M).toNat, by
    have h1 : (0 : ℤ) < M := by exact_mod_cast hM
    have := Int.emod_nonneg j h1.ne'; have := Int.emod_lt_of_pos j h1; omega⟩ * (D.c ^ (j / M))⁻¹

/-- the label of a tuple -/
def lab (hM : 1 ≤ M) (y : Fin M → W) (j : ℤ) : W := (D.xt hM y (j - 1))⁻¹

theorem xt_nat (hM : 1 ≤ M) (y : Fin M → W) (i : Fin M) : D.xt hM y ((i : ℕ) : ℤ) = y i := by
  have hi : ((i : ℕ) : ℤ) < M := by exact_mod_cast i.2
  have h1 : ((i : ℕ) : ℤ) / M = 0 := Int.ediv_eq_zero_of_lt (by omega) hi
  have h2 : ((i : ℕ) : ℤ) % M = (i : ℕ) := Int.emod_eq_of_lt (by omega) hi
  simp only [xt, h1, h2, zpow_zero, one_mul, inv_one, mul_one, Int.toNat_natCast]

theorem xt_per (hM : 1 ≤ M) (y : Fin M → W) (j : ℤ) : D.xt hM y (j + M) = D.c * D.xt hM y j * D.c⁻¹ := by
  have h1 : (M : ℤ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have h2 : (j + M) / M = j / M + 1 := by rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self h1]
  simp only [xt, Int.add_emod_right, h2]
  rw [add_comm (j / (M : ℤ)) 1, _root_.zpow_one_add]; group

theorem xt_uniq (hM : 1 ≤ M) {g : ℤ → W} (h : ∀ j, g (j + M) = D.c * g j * D.c⁻¹) {y : Fin M → W} (hy : ∀ i : Fin M, g ((i : ℕ) : ℤ) = y i) : g = D.xt hM y := by
  have h1 : (0 : ℤ) < M := by exact_mod_cast hM
  funext j
  have h2 := a_addM h (j % M) (j / M)
  rw [show j % M + j / M * M = j by have := Int.emod_add_mul_ediv j M; linarith] at h2
  have h3 := Int.emod_nonneg j h1.ne'
  have h4 := Int.emod_lt_of_pos j h1
  rw [h2, xt, ← hy]; simp only [Int.toNat_of_nonneg h3]

theorem lab_per (hM : 1 ≤ M) (y : Fin M → W) (j : ℤ) : D.lab hM y (j + M) = D.c * D.lab hM y j * D.c⁻¹ := by
  rw [lab, show j + M - 1 = j - 1 + M by ring, xt_per, lab]; group

theorem lab_succ (hM : 1 ≤ M) (y : Fin M → W) (i : Fin M) : D.lab hM y (((i : ℕ) : ℤ) + 1) = (y i)⁻¹ := by
  rw [lab, add_sub_cancel_right, xt_nat]

theorem pr_eq (a : ℤ → W) (k : ℕ) : pr a k = (rp fun i : Fin k => (a ((i : ℕ) + 1))⁻¹)⁻¹ := by
  induction k with
  | zero => simp [pr, rp]
  | succ k ih =>
    rw [pr, ih, rp, rp, List.ofFn_succ']
    simp

theorem pr_lab (hM : 1 ≤ M) (y : Fin M → W) : pr (D.lab hM y) M = (rp y)⁻¹ := by
  rw [pr_eq]; congr 2; funext i; rw [lab_succ, inv_inv]

theorem lab_of (hM : 1 ≤ M) {a : ℤ → W} (h : ∀ j, a (j + M) = D.c * a j * D.c⁻¹) : a = D.lab hM (fun i => (a ((i : ℕ) + 1))⁻¹) := by
  have h1 : (fun j => (a (j + 1))⁻¹) = D.xt hM (fun i => (a ((i : ℕ) + 1))⁻¹) := xt_uniq D hM (fun j => by
    rw [show j + M + 1 = j + 1 + M by ring, h]; group) (fun i => rfl)
  funext j
  have := congrFun h1 (j - 1)
  rw [lab, ← this, sub_add_cancel, inv_inv]

theorem lab_inj (hM : 1 ≤ M) {y y' : Fin M → W} (h : D.lab hM y = D.lab hM y') : y = y' := by
  funext i
  have := congrFun h (((i : ℕ) : ℤ) + 1)
  rwa [lab_succ, lab_succ, _root_.inv_inj] at this

/-- the length condition -/
def Len (y : Fin M → W) : Prop := D.cod ((rp y)⁻¹ * D.c) + ∑ i, D.cod (y i) = Fintype.card σ

/-- `z` is the limit at the centre of the section with label `y` -/
def IsB (hM : 1 ≤ M) (y : Fin M → W) (z : σ → ℂ) : Prop :=
  ∃ p f, D.WL M (D.lab hM y) p f ∧ D.Rts M p ∧ Tendsto f (le (st M 0) (st M (0 + 1))) (𝓝 z)

variable {D}

theorem sum_lab (hM : 1 ≤ M) (y : Fin M → W) : ∑ i ∈ Finset.range M, D.cod (D.lab hM y (i + 1)) = ∑ i, D.cod (y i) := by
  rw [Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => by rw [lab_succ, cod_inv]

theorem B_exists (hBG : BGSplit) (hM : 1 ≤ M) {y : Fin M → W} (h : D.Len y) : ∃ z, D.IsB hM y z := by
  obtain ⟨p, f, h1, h2⟩ := sur hBG hM (D.lab_per hM y) (by rw [pr_lab, sum_lab]; exact h)
  obtain ⟨Y, -, h3, -⟩ := h1.left hM
  exact ⟨Y 0, p, f, h1, h2, h3 0⟩

theorem lims (hM : 1 ≤ M) {a : ℤ → W} {p : σ → ℂ} {f : ℂ → σ → ℂ} (h1 : D.WL M a p f) {z : σ → ℂ} (h3 : Tendsto f (le (st M 0) (st M (0 + 1))) (𝓝 z)) :
    ∃ Y : ℤ → σ → ℂ, Y 0 = z ∧ (∀ j, D.P (Y j) = p) ∧ (∀ j, Tendsto f (le (st M j) (st M (j + 1))) (𝓝 (Y j))) ∧
      (∀ j, Y (j - 1) = D.act (a j) (Y j)) ∧ (∀ j, Y (j + M) = D.act D.c (Y j)) := by
  obtain ⟨Y, a1, a2, a3, a4⟩ := h1.left hM
  haveI := le_neBot (st_lt hM (lt_add_one 0))
  exact ⟨Y, tendsto_nhds_unique (a2 0) h3, a1, a2, a3, a4⟩

theorem IsB_P (hM : 1 ≤ M) {y : Fin M → W} {z z' : σ → ℂ} {y' : Fin M → W} (h : D.IsB hM y z) (h' : D.IsB hM y' z') (hP : D.P z = D.P z') : y = y' ∧ z = z' := by
  obtain ⟨p, f, h1, h2, h3⟩ := h
  obtain ⟨p', f', h1', h2', h3'⟩ := h'
  obtain ⟨Y, a0, a1, a2, -⟩ := lims hM h1 h3
  obtain ⟨Y', b0, b1, b2, -⟩ := lims hM h1' h3'
  have hp : p = p' := by rw [← a1 0, ← b1 0, a0, b0, hP]
  subst hp
  obtain ⟨c1, c2⟩ := h1.uniq h1' hM h2
  refine ⟨D.lab_inj hM c1, ?_⟩
  haveI := le_neBot (st_lt hM (lt_add_one 0))
  refine tendsto_nhds_unique (h3.congr' ?_) h3'
  exact ((le_basis _ _).eventually_iff).mpr ⟨-1, by norm_num, fun w hw => c2 0 w hw.1⟩

theorem B_uniq (hM : 1 ≤ M) {y : Fin M → W} {z z' : σ → ℂ} (h : D.IsB hM y z) (h' : D.IsB hM y z') : z = z' := by
  have hh := h; have hh' := h'
  obtain ⟨p, f, h1, h2, h3⟩ := h
  obtain ⟨p', f', h1', h2', h3'⟩ := h'
  obtain ⟨Y, a0, a1, -⟩ := lims hM h1 h3
  obtain ⟨Y', b0, b1, -⟩ := lims hM h1' h3'
  exact (IsB_P hM hh hh' (by rw [← a0, ← b0, a1, b1, h1.inj hM h1'])).2

theorem Th_of_Rts {p z : σ → ℂ} (h : D.Rts M p) (hz : D.P z = p) : D.Th M z = z := by
  rw [Th_fix, hz]; intro s hs
  exact h s fun h' => hs ((D.mem_Q_iff_K p s).mp h')

theorem Rts_of_Th {z : σ → ℂ} (h : D.Th M z = z) : D.Rts M (D.P z) := by
  rw [Th_fix] at h; intro s hs
  exact h s fun h' => hs ((D.mem_Q_iff_K _ s).mpr h')

theorem B_fix (hM : 1 ≤ M) {y : Fin M → W} {z : σ → ℂ} (h : D.IsB hM y z) :
    z ∈ D.fixS ((rp y)⁻¹ * D.c) ∧ D.fixS ((rp y)⁻¹ * D.c) = D.Fx z ∧ D.Th M z = z ∧ D.Len y := by
  obtain ⟨p, f, h1, h2, h3⟩ := h
  obtain ⟨Y, a0, a1, -, a3, a4⟩ := lims hM h1 h3
  obtain ⟨l1, l2, l3⟩ := h1.len hM a1 a3 a4
  rw [pr_lab] at l1 l2 l3
  rw [sum_lab] at l3
  rw [a0] at l1 l2
  exact ⟨D.mem_fixS.mpr l1, l2, Th_of_Rts h2 (by rw [← a0, a1]), l3⟩

theorem B_surj (hM : 1 ≤ M) {z : σ → ℂ} (h : D.Th M z = z) : ∃ y z' w, D.IsB hM y z' ∧ D.act w z' = z := by
  have h1 := Rts_of_Th h
  obtain ⟨a, f, h2, h3⟩ := exists_WL (D := D) hM h1
  obtain ⟨Y, a1, a2, -⟩ := h2.left hM
  have h4 := D.lab_of hM h3
  obtain ⟨w, hw⟩ := D.orbit (x := Y 0) (x' := z) (a1 0)
  exact ⟨_, Y 0, w, ⟨_, f, h4 ▸ h2, h1, a2 0⟩, hw⟩

theorem st0 (M : ℕ) : st M 0 = 0 := by simp [st]

theorem B_rot {m : ℕ} (hM : 1 ≤ m + 1) {y : Fin (m + 1) → W} {z : σ → ℂ} (h : D.IsB hM y z) :
    D.IsB hM (Fin.snoc (Fin.tail y) (D.c * y 0 * D.c⁻¹) : Fin (m + 1) → W) ((D.th (m + 1))⁻¹ • D.act (y 0) z) := by
  obtain ⟨p, f, h1, h2, h3⟩ := h
  obtain ⟨Y, a0, a1, a2, a3, a4⟩ := lims hM h1 h3
  have hl : (fun j => D.lab hM y (j + 1)) = D.lab hM (Fin.snoc (Fin.tail y) (D.c * y 0 * D.c⁻¹) : Fin (m + 1) → W) := by
    have h5 : (fun j => D.xt hM y (j + 1)) = D.xt hM (Fin.snoc (Fin.tail y) (D.c * y 0 * D.c⁻¹) : Fin (m + 1) → W) := by
      refine D.xt_uniq hM (fun j => by rw [show j + ((m + 1 : ℕ) : ℤ) + 1 = j + 1 + ((m + 1 : ℕ) : ℤ) by ring, xt_per]) fun i => ?_
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last]
        have h6 := D.xt_per hM y 0
        have h7 := D.xt_nat hM y 0
        rw [Fin.val_zero, Nat.cast_zero] at h7
        rw [h7, zero_add] at h6
        rw [← h6]; congr 1
      · rw [Fin.snoc_castSucc, Fin.tail, ← D.xt_nat hM y i.succ]; congr 1
    funext j
    have := congrFun h5 (j - 1)
    rw [lab, lab, ← this]; congr 2; ring
  have hr := h1.rot hM
  rw [hl] at hr
  refine ⟨_, _, hr, hr.rts hM, ?_⟩
  have h6 : Y 1 = D.act (y 0) z := by
    have h7 := a3 1
    have h8 := D.lab_succ hM y 0
    rw [Fin.val_zero, Nat.cast_zero, zero_add] at h8
    rw [sub_self, a0, h8] at h7
    rw [h7, ← act_mul, mul_inv_cancel, act_one]
  have h7 : Tendsto (fun w : ℂ => w + (st (m + 1) 1 : ℝ) * Complex.I) (le (st (m + 1) 0) (st (m + 1) (0 + 1))) (le (st (m + 1) 1) (st (m + 1) (1 + 1))) := by
    rw [(le_basis _ _).tendsto_iff (le_basis _ _)]
    intro r hr0
    refine ⟨r, hr0, fun w hw => ⟨⟨?_, ?_⟩, ?_⟩⟩
    · have := hw.1.1; rw [st0] at this; simp; exact this
    · have h9 := hw.1.2
      have h10 : st (m + 1) (1 + 1) = st (m + 1) 1 + st (m + 1) 1 := by unfold st; push_cast; ring
      rw [h10]; rw [zero_add] at h9; simpa using h9
    · have := hw.2; simpa using this
  have h8 := ((a2 1).comp h7).const_smul (D.th (m + 1))⁻¹
  rw [h6] at h8
  exact h8

variable (D) in
/-- parking elements, in the coordinates of the datum -/
def PkD (M : ℕ) : Set (Set W × (Fin M → W)) :=
  {a | (∃ u, a.1 = {g | ∃ t, D.fixS ((rp a.2)⁻¹ * D.c) ≤ D.fixS t ∧ g = u * t}) ∧ D.Len a.2}

variable (D) in
def Rel (hM : 1 ≤ M) (a : Set W × (Fin M → W)) (v : σ → ℂ) : Prop := ∃ z, ∃ u ∈ a.1, D.IsB hM a.2 z ∧ v = D.act u z

theorem R1 (hBG : BGSplit) (hM : 1 ≤ M) {a : Set W × (Fin M → W)} (h : a ∈ D.PkD M) : ∃ v, D.Rel hM a v := by
  obtain ⟨⟨u, hu⟩, h2⟩ := h
  obtain ⟨z, hz⟩ := B_exists hBG hM h2
  exact ⟨D.act u z, z, u, by rw [hu]; exact ⟨1, fun x _ => D.mem_fixS.mpr (D.act_one x), by simp⟩, hz, rfl⟩

theorem R2 (hM : 1 ≤ M) {a : Set W × (Fin M → W)} (h : a ∈ D.PkD M) {v v' : σ → ℂ} (h1 : D.Rel hM a v) (h2 : D.Rel hM a v') : v = v' := by
  obtain ⟨⟨u, hu⟩, -⟩ := h
  obtain ⟨z, g, hg, hz, rfl⟩ := h1
  obtain ⟨z', g', hg', hz', rfl⟩ := h2
  obtain rfl := B_uniq hM hz hz'
  have hf := (B_fix hM hz).1
  rw [hu] at hg hg'
  obtain ⟨t, ht, rfl⟩ := hg
  obtain ⟨t', ht', rfl⟩ := hg'
  rw [act_mul, act_mul, D.mem_fixS.mp (ht hf), D.mem_fixS.mp (ht' hf)]

theorem R3 (hM : 1 ≤ M) {a : Set W × (Fin M → W)} {v : σ → ℂ} (w : W) (h : D.Rel hM a v) : D.Rel hM ({g | ∃ t ∈ a.1, g = w * t}, a.2) (D.act w v) := by
  obtain ⟨z, u, hu, hz, rfl⟩ := h
  exact ⟨z, w * u, ⟨u, hu, rfl⟩, hz, by rw [act_mul]⟩

theorem R4 {m : ℕ} (hM : 1 ≤ m + 1) {a : Set W × (Fin (m + 1) → W)} {v : σ → ℂ} (h : D.Rel hM a v) :
    D.Rel hM ({g | ∃ t ∈ a.1, g = t * (a.2 0)⁻¹}, (Fin.snoc (Fin.tail a.2) (D.c * a.2 0 * D.c⁻¹) : Fin (m + 1) → W)) ((D.th (m + 1))⁻¹ • v) := by
  obtain ⟨z, u, hu, hz, rfl⟩ := h
  refine ⟨_, u * (a.2 0)⁻¹, ⟨u, hu, rfl⟩, B_rot hM hz, ?_⟩
  rw [map_smul, act_mul, ← act_mul D (a.2 0)⁻¹, inv_mul_cancel, act_one]

theorem R5 (hM : 1 ≤ M) {a a' : Set W × (Fin M → W)} (h : a ∈ D.PkD M) (h' : a' ∈ D.PkD M) {v : σ → ℂ} (h1 : D.Rel hM a v) (h2 : D.Rel hM a' v) : a = a' := by
  obtain ⟨A, y⟩ := a
  obtain ⟨A', y'⟩ := a'
  obtain ⟨⟨u, hu⟩, -⟩ := h
  obtain ⟨⟨u', hu'⟩, -⟩ := h'
  obtain ⟨z, g, hg, hz, hv⟩ := h1
  obtain ⟨z', g', hg', hz', hv'⟩ := h2
  simp only at hu hu' hg hg' hz hz'
  have hP : D.P z = D.P z' := by rw [← D.P_act g z, ← D.P_act g' z', ← hv, ← hv']
  obtain ⟨rfl, rfl⟩ := IsB_P hM hz hz' hP
  obtain ⟨hf, hF, -, -⟩ := B_fix hM hz
  rw [hu] at hg; rw [hu'] at hg'
  obtain ⟨t, ht, rfl⟩ := hg
  obtain ⟨t', ht', rfl⟩ := hg'
  rw [hv, act_mul, act_mul, D.mem_fixS.mp (ht hf), D.mem_fixS.mp (ht' hf)] at hv'
  have key : ∀ u u' : W, D.act u z = D.act u' z → {g | ∃ t, D.fixS ((rp y)⁻¹ * D.c) ≤ D.fixS t ∧ g = u * t} ⊆ {g | ∃ t, D.fixS ((rp y)⁻¹ * D.c) ≤ D.fixS t ∧ g = u' * t} := by
    rintro u u' he _ ⟨t, ht, rfl⟩
    refine ⟨u'⁻¹ * u * t, fun x hx => ?_, by group⟩
    rw [mem_fixS, act_mul, D.mem_fixS.mp (ht hx)]
    rw [hF] at hx
    refine hx _ ?_
    rw [act_mul, he, ← act_mul, inv_mul_cancel, act_one]
  refine Prod.ext ?_ rfl
  simp only
  rw [hu, hu']
  exact Set.Subset.antisymm (key u u' hv') (key u' u hv'.symm)

theorem R6 (hM : 1 ≤ M) {a : Set W × (Fin M → W)} {v : σ → ℂ} (h1 : D.Rel hM a v) : D.Th M v = v := by
  obtain ⟨z, u, -, hz, rfl⟩ := h1
  rw [Th_act, (B_fix hM hz).2.2.1]

theorem R7 (hM : 1 ≤ M) {v : σ → ℂ} (h : D.Th M v = v) : ∃ a ∈ D.PkD M, D.Rel hM a v := by
  obtain ⟨y, z, w, hz, hw⟩ := B_surj hM h
  exact ⟨({g | ∃ t, D.fixS ((rp y)⁻¹ * D.c) ≤ D.fixS t ∧ g = w * t}, y), ⟨⟨w, rfl⟩, (B_fix hM hz).2.2.2⟩, z, w,
    ⟨1, fun x _ => D.mem_fixS.mpr (D.act_one x), by simp⟩, hz, hw.symm⟩

end Dat

end NCL

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder

namespace NCL

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- real vector as a complex vector -/
def cr (x : σ → ℝ) : σ → ℂ := fun i => (x i : ℂ)

theorem cr_inj : Function.Injective (cr : (σ → ℝ) → σ → ℂ) := fun x y h => funext fun i => by
  have h1 : ((x i : ℝ) : ℂ) = y i := congrFun h i; exact_mod_cast h1

def re' (z : σ → ℂ) : σ → ℝ := fun i => (z i).re

def im' (z : σ → ℂ) : σ → ℝ := fun i => (z i).im

theorem re_im (z : σ → ℂ) : z = cr (re' z) + Complex.I • cr (im' z) := by
  funext i; simp only [cr, re', im', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_comm]; exact (Complex.re_add_im (z i)).symm

namespace Dat

variable {W : Type} [Group W] [Fintype W] (D : Dat σ W)

theorem act_cr (g : W) (x : σ → ℝ) : D.act g (cr x) = cr (D.ρ g *ᵥ x) := by
  rw [act_apply]; funext i
  simp [R, cr, mulVec, dotProduct]

theorem act_ri (g : W) (z : σ → ℂ) : D.act g z = cr (D.ρ g *ᵥ re' z) + Complex.I • cr (D.ρ g *ᵥ im' z) := by
  conv_lhs => rw [re_im z]
  rw [map_add, map_smul, act_cr, act_cr]

theorem fix_ri (g : W) (z : σ → ℂ) : z ∈ D.fixS g ↔ D.ρ g *ᵥ re' z = re' z ∧ D.ρ g *ᵥ im' z = im' z := by
  rw [mem_fixS]
  constructor
  · intro h
    rw [act_ri] at h
    constructor <;> funext i
    · have := congrArg Complex.re (congrFun h i); simpa [cr, re'] using this
    · have := congrArg Complex.im (congrFun h i); simpa [cr, im'] using this
  · rintro ⟨h1, h2⟩
    rw [act_ri, h1, h2]; exact (re_im z).symm

theorem fix_cr (g : W) (x : σ → ℝ) : cr x ∈ D.fixS g ↔ D.ρ g *ᵥ x = x := by
  rw [mem_fixS, act_cr]; exact cr_inj.eq_iff

theorem fix_le_iff (g t : W) : D.fixS g ≤ D.fixS t ↔ ∀ x : σ → ℝ, D.ρ g *ᵥ x = x → D.ρ t *ᵥ x = x := by
  constructor
  · intro h x hx; exact (D.fix_cr t x).mp (h ((D.fix_cr g x).mpr hx))
  · intro h z hz
    rw [fix_ri] at hz ⊢
    exact ⟨h _ hz.1, h _ hz.2⟩

/-- `s` acts as the reflection with root `α` -/
def IsRt (s : W) (α : σ → ℝ) : Prop := α ≠ 0 ∧ ∀ x, D.ρ s *ᵥ x = x - (2 * (α ⬝ᵥ x) / (α ⬝ᵥ α)) • α

variable {D}

theorem IsRt.cod_le {s : W} {α : σ → ℝ} (h : D.IsRt s α) : D.cod s ≤ 1 := by
  let φ : (σ → ℂ) →ₗ[ℂ] ℂ := dotProductBilin ℂ ℂ (cr α)
  have h1 : LinearMap.ker φ ≤ D.fixS s := by
    intro z hz
    have hz' : cr α ⬝ᵥ z = 0 := hz
    have e1 : α ⬝ᵥ re' z = 0 := by
      have := congrArg Complex.re hz'
      simpa [dotProduct, cr, re'] using this
    have e2 : α ⬝ᵥ im' z = 0 := by
      have := congrArg Complex.im hz'
      simpa [dotProduct, cr, im'] using this
    rw [fix_ri, h.2, h.2, e1, e2]; simp
  have h2 := LinearMap.finrank_range_add_finrank_ker φ
  have h3 := Submodule.finrank_mono h1
  have h4 := Submodule.finrank_le (LinearMap.range φ)
  rw [finrank_fintype_fun_eq_card] at h2
  rw [finrank_self] at h4
  unfold cod; omega

theorem cod_list (l : List W) (h : ∀ t ∈ l, ∃ α, D.IsRt t α) : D.cod l.prod ≤ l.length := by
  induction l with
  | nil => simp [cod_one]
  | cons t l ih =>
    rw [List.prod_cons, List.length_cons]
    obtain ⟨α, hα⟩ := h t (List.mem_cons_self ..)
    have := D.cod_mul t l.prod
    have := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    have := hα.cod_le
    omega

theorem dot_inv (g : W) (x y : σ → ℝ) : (D.ρ g *ᵥ x) ⬝ᵥ (D.ρ g *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_mulVec, vecMul_mulVec, D.orth, vecMul_one]

theorem step {g : W} (hg : g ≠ 1) : ∃ s α, D.IsRt s α ∧ D.cod (s * g) < D.cod g := by
  classical
  let X : Submodule ℝ (σ → ℝ) := LinearMap.eqLocus (D.ρ g).mulVecLin LinearMap.id
  have hX : ∀ x, x ∈ X ↔ D.ρ g *ᵥ x = x := fun x => LinearMap.mem_eqLocus
  -- a generic point of the fixed space
  obtain ⟨x, hx⟩ : ∃ x : X, ∀ t : W, D.ρ t *ᵥ (x : σ → ℝ) = x → ∀ y ∈ X, D.ρ t *ᵥ y = y := by
    let S : W → Submodule ℝ X := fun t => LinearMap.eqLocus ((D.ρ t).mulVecLin ∘ₗ X.subtype) X.subtype
    have h1 : (⋃ t ∈ (Finset.univ.filter fun t : W => S t ≠ ⊤), (S t : Set X)) ≠ Set.univ :=
      by
        have h0 := Subspace.biUnion_ne_univ_of_top_notMem (s := (Finset.univ.image S).erase ⊤) (Finset.notMem_erase _ _)
        intro h1; apply h0; rw [← h1]
        ext x; simp only [Set.mem_iUnion, Finset.mem_erase, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, ⟨h2, t, rfl⟩, h3⟩; exact ⟨t, h2, h3⟩
        · rintro ⟨t, h2, h3⟩; exact ⟨_, ⟨h2, t, rfl⟩, h3⟩
    obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem _).mp h1
    refine ⟨x, fun t ht y hy => ?_⟩
    by_contra hne
    apply hx
    simp only [Set.mem_iUnion]
    refine ⟨t, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro htop
      have : (⟨y, hy⟩ : X) ∈ S t := by rw [htop]; trivial
      exact hne (LinearMap.mem_eqLocus.mp this)
    · exact LinearMap.mem_eqLocus.mpr ht
  have h2 := D.stab (cr (x : σ → ℝ)) g (by
    have := (D.fix_cr g x).mpr ((hX _).mp x.2)
    exact D.mem_fixS.mp this)
  obtain ⟨s, ⟨hs1, α, hα⟩, hs2⟩ : ∃ s, ((D.ρ s).map (algebraMap ℝ ℂ) *ᵥ cr (x : σ → ℝ) = cr (x : σ → ℝ) ∧
      ∃ α : σ → ℝ, α ≠ 0 ∧ ∀ x, D.ρ s *ᵥ x = x - (2 * (α ⬝ᵥ x) / (α ⬝ᵥ α)) • α) ∧ True := by
    by_contra hc
    push Not at hc
    apply hg
    have h3 : {s : W | (D.ρ s).map (algebraMap ℝ ℂ) *ᵥ cr (x : σ → ℝ) = cr (x : σ → ℝ) ∧
      ∃ α : σ → ℝ, α ≠ 0 ∧ ∀ x, D.ρ s *ᵥ x = x - (2 * (α ⬝ᵥ x) / (α ⬝ᵥ α)) • α} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]; intro s hs; exact (hc s hs)
    rw [h3, Subgroup.closure_empty] at h2
    exact Subgroup.mem_bot.mp h2
  have hsX : ∀ y ∈ X, D.ρ s *ᵥ y = y := hx s ((D.fix_cr s x).mp (D.mem_fixS.mpr hs1))
  have hαα : α ⬝ᵥ α ≠ 0 := fun h => hα.1 (dotProduct_self_eq_zero.mp h)
  have hperp : ∀ y ∈ X, α ⬝ᵥ y = 0 := by
    intro y hy
    have h3 := hsX y hy
    rw [hα.2, sub_eq_self, smul_eq_zero] at h3
    have h4 := h3.resolve_right hα.1
    rw [div_eq_zero_iff] at h4
    have h5 := h4.resolve_right hαα
    linarith
  -- the root is in the range of g - 1
  obtain ⟨y, hy⟩ : ∃ y, D.ρ g *ᵥ y - y = α := by
    let T : (σ → ℝ) →ₗ[ℝ] (σ → ℝ) := (D.ρ g).mulVecLin - LinearMap.id
    let Bf : LinearMap.BilinForm ℝ (σ → ℝ) := dotProductBilin ℝ ℝ
    have hker : LinearMap.ker T = X := by
      ext x; rw [hX, LinearMap.mem_ker]; exact sub_eq_zero
    have hnd : Bf.Nondegenerate := by
      refine ⟨fun x h => dotProduct_self_eq_zero.mp (h x), fun x h => dotProduct_self_eq_zero.mp (h x)⟩
    have hrefl : Bf.IsRefl := fun x y h => by change y ⬝ᵥ x = 0; rw [dotProduct_comm]; exact h
    have h3 : LinearMap.range T ≤ Bf.orthogonal X := by
      rintro _ ⟨y, rfl⟩
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro x hx
      change x ⬝ᵥ (D.ρ g *ᵥ y - y) = 0
      have h4 := dot_inv (D := D) g x y
      rw [(hX x).mp hx] at h4
      rw [dotProduct_sub, h4, sub_self]
    have h4 := LinearMap.finrank_range_add_finrank_ker T
    have h5 := LinearMap.BilinForm.finrank_orthogonal hnd X
    have h6 : LinearMap.range T = Bf.orthogonal X := Submodule.eq_of_le_of_finrank_eq h3 (by rw [h5, ← h4, hker]; omega)
    have h7 : α ∈ Bf.orthogonal X := by
      rw [LinearMap.BilinForm.mem_orthogonal_iff]; intro x hx
      change x ⬝ᵥ α = 0
      rw [dotProduct_comm]; exact hperp x hx
    rw [← h6] at h7
    exact h7
  refine ⟨s, α, hα, ?_⟩
  have h8 : D.ρ s *ᵥ (D.ρ g *ᵥ y) = y := by
    rw [hα.2]
    have e1 : 2 * (α ⬝ᵥ (D.ρ g *ᵥ y)) = α ⬝ᵥ α := by
      have := dot_inv (D := D) g y y
      rw [← hy, sub_dotProduct, sub_dotProduct, dotProduct_sub, dotProduct_sub, this, dotProduct_comm y (D.ρ g *ᵥ y)]; ring
    rw [e1, div_self hαα, one_smul, ← hy]; abel
  have h9 : D.fixS g < D.fixS (s * g) := by
    refine lt_of_le_of_ne ?_ fun he => ?_
    · rw [fix_le_iff]; intro x hx
      rw [map_mul, ← mulVec_mulVec, hx]; exact hsX x ((hX x).mpr hx)
    · have : cr y ∈ D.fixS (s * g) := by rw [fix_cr, map_mul, ← mulVec_mulVec, h8]
      rw [← he, fix_cr] at this
      exact hα.1 (by rw [← hy, this, sub_self])
  have h10 := Submodule.finrank_lt_finrank_of_lt h9
  have h11 := D.fix_le (s * g)
  unfold cod; omega

/-- a word of reflections of length `cod g` -/
theorem carter (g : W) : ∃ l : List W, l.length = D.cod g ∧ (∀ t ∈ l, ∃ α, D.IsRt t α) ∧ l.prod = g := by
  suffices h : ∀ k, ∀ g : W, D.cod g ≤ k → ∃ l : List W, l.length ≤ D.cod g ∧ (∀ t ∈ l, ∃ α, D.IsRt t α) ∧ l.prod = g by
    obtain ⟨l, h1, h2, h3⟩ := h _ g le_rfl
    exact ⟨l, le_antisymm h1 (h3 ▸ cod_list l h2), h2, h3⟩
  intro k
  induction k with
  | zero =>
    intro g hg
    refine ⟨[], by simp, by simp, ?_⟩
    by_contra hne
    obtain ⟨s, α, -, h⟩ := step (D := D) (g := g) (Ne.symm hne)
    omega
  | succ k ih =>
    intro g hg
    by_cases h1 : g = 1
    · exact ⟨[], by simp, by simp, h1.symm⟩
    obtain ⟨s, α, hs, h⟩ := step (D := D) h1
    obtain ⟨l, l1, l2, l3⟩ := ih (s * g) (by omega)
    refine ⟨s⁻¹ :: l, by rw [List.length_cons]; omega, ?_, by rw [List.prod_cons, l3]; group⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · refine ⟨α, hs.1, fun x => ?_⟩
      have hss : s * s = 1 := by
        apply D.inj
        rw [map_mul, map_one]
        refine Matrix.ext_of_mulVec_single fun i => ?_
        have hαα : α ⬝ᵥ α ≠ 0 := fun h => hs.1 (dotProduct_self_eq_zero.mp h)
        rw [← mulVec_mulVec, hs.2, hs.2, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, _root_.sub_sub, ← add_smul]
        rw [sub_eq_self]
        have : 2 * (α ⬝ᵥ Pi.single i 1) / α ⬝ᵥ α + 2 * (α ⬝ᵥ Pi.single i 1 - 2 * (α ⬝ᵥ Pi.single i 1) / α ⬝ᵥ α * α ⬝ᵥ α) / α ⬝ᵥ α = 0 := by field_simp; ring
        rw [this, zero_smul]
      rw [inv_eq_of_mul_eq_one_left hss]; exact hs.2 x
    · exact l2 t ht

end Dat

end NCL

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter NCCount

open scoped ComplexOrder TensorProduct RealInnerProductSpace

namespace NCL

variable {n : ℕ}

abbrev EV (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- the matrix of an isometry in the standard basis -/
noncomputable def mat (g : EV n ≃ₗᵢ[ℝ] EV n) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix' ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap ∘ₗ (g.toLinearEquiv : EV n →ₗ[ℝ] EV n) ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap)

theorem mat_mulVec (g : EV n ≃ₗᵢ[ℝ] EV n) (x : Fin n → ℝ) : mat g *ᵥ x = (g (WithLp.toLp 2 x)).ofLp := by
  rw [mat, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl

theorem mat_ofLp (g : EV n ≃ₗᵢ[ℝ] EV n) (x : EV n) : mat g *ᵥ x.ofLp = (g x).ofLp := by rw [mat_mulVec]

theorem mext {A B : Matrix (Fin n) (Fin n) ℝ} (h : ∀ x : EV n, A *ᵥ x.ofLp = B *ᵥ x.ofLp) : A = B :=
  Matrix.ext_of_mulVec_single fun i => h (WithLp.toLp 2 (Pi.single i 1))

theorem inner_dot (x y : EV n) : ⟪x, y⟫ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl

noncomputable def matH (W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)) : W →* Matrix (Fin n) (Fin n) ℝ where
  toFun g := mat g.1
  map_one' := mext fun x => by rw [mat_ofLp, one_mulVec]; rfl
  map_mul' g h := mext fun x => by rw [← mulVec_mulVec, mat_ofLp, mat_ofLp, mat_ofLp]; rfl

/-- complexified matrix -/
noncomputable def cmat (g : EV n ≃ₗᵢ[ℝ] EV n) : Matrix (Fin n) (Fin n) ℂ := (mat g).map (algebraMap ℝ ℂ)

/-- basic invariants of `W`, over the complex numbers -/
structure BasicInv (W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)) (p : Fin n → MvPolynomial (Fin n) ℂ) (d : Fin n → ℕ) : Prop where
  hom : ∀ j, (p j).IsHomogeneous (d j)
  pos : ∀ j, 0 < d j
  inv : ∀ g ∈ W, ∀ x j, eval (cmat g *ᵥ x) (p j) = eval x (p j)
  alg : AlgebraicIndependent ℂ p
  gen : ∀ f : MvPolynomial (Fin n) ℂ, (∀ g ∈ W, ∀ x, eval (cmat g *ᵥ x) f = eval x f) → ∃ q : MvPolynomial (Fin n) ℂ, f = aeval p q

/-- Humphreys, Reflection groups and Coxeter groups, Section 3.5) -/
def ChevalleyThm : Prop := ∀ (n : ℕ) (W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)), IsFinIrrRefl W → ∃ p d, BasicInv W p d

/-- Steinberg 1959; Humphreys, Sections 3.16 to 3.20) -/
def CoxeterThm : Prop := ∀ (n : ℕ) (W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)) (c : W) (p : Fin n → MvPolynomial (Fin n) ℂ) (d : Fin n → ℕ),
  IsFinIrrRefl W → IsCoxeterElt W c → BasicInv W p d →
  (∃ last, d last = orderOf c ∧ ∀ j, j ≠ last → d j < orderOf c) ∧ 2 * ∑ j, d j = n * (orderOf c + 2) ∧
  ∃ v : Fin n → ℂ, cmat c.1 *ᵥ v = Complex.exp (2 * Real.pi * Complex.I / orderOf c) • v ∧ (∀ g ∈ W, cmat g *ᵥ v = v → g = 1) ∧
    ∀ x, cmat c.1 *ᵥ x = Complex.exp (2 * Real.pi * Complex.I / orderOf c) • x → ∃ a : ℂ, x = a • v

/-! ### a Coxeter element has no fixed vector -/
theorem refl_span {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {k : ℕ} {G : Subgroup (V ≃ₗᵢ[ℝ] V)} (α : Fin k → V) (s : Fin k → G) (hs : ∀ i, IsReflIn (α i) (s i : V ≃ₗᵢ[ℝ] V)) (x : V) :
    ((List.ofFn s).prod : V ≃ₗᵢ[ℝ] V) x - x ∈ Submodule.span ℝ (Set.range α) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons]
    set r := (List.ofFn fun i : Fin k => s i.succ).prod
    have h1 := ih (fun i => α i.succ) (fun i => s i.succ) fun i => hs i.succ
    have h2 : Submodule.span ℝ (Set.range fun i : Fin k => α i.succ) ≤ Submodule.span ℝ (Set.range α) :=
      Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)
    have h3 : ((s 0 * r : G) : V ≃ₗᵢ[ℝ] V) x = (s 0 : V ≃ₗᵢ[ℝ] V) ((r : V ≃ₗᵢ[ℝ] V) x) := rfl
    rw [h3, (hs 0).2, sub_right_comm]
    exact Submodule.sub_mem _ (h2 h1) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))

theorem refl_fix {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {k : ℕ} {G : Subgroup (V ≃ₗᵢ[ℝ] V)} (α : Fin k → V) (hα : LinearIndependent ℝ α) (s : Fin k → G) (hs : ∀ i, IsReflIn (α i) (s i : V ≃ₗᵢ[ℝ] V)) (x : V)
    (hx : ((List.ofFn s).prod : V ≃ₗᵢ[ℝ] V) x = x) : ∀ i, ⟪α i, x⟫ = 0 := by
  induction k with
  | zero => exact fun i => i.elim0
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons] at hx
    set r := (List.ofFn fun i : Fin k => s i.succ).prod
    have h3 : ((s 0 * r : G) : V ≃ₗᵢ[ℝ] V) x = (s 0 : V ≃ₗᵢ[ℝ] V) ((r : V ≃ₗᵢ[ℝ] V) x) := rfl
    have h1 : (r : V ≃ₗᵢ[ℝ] V) x - x ∈ _ := refl_span (fun i => α i.succ) (fun i => s i.succ) (fun i => hs i.succ) x
    rw [h3, (hs 0).2] at hx
    set y := (r : V ≃ₗᵢ[ℝ] V) x
    set t := 2 * ⟪α 0, y⟫ / ⟪α 0, α 0⟫ with ht
    have h4 : y - x = t • α 0 := sub_eq_iff_eq_add'.mpr (sub_eq_iff_eq_add.mp hx)
    rw [h4] at h1
    have h5 : LinearIndependent ℝ (fun i : Fin k => α i.succ) ∧ α 0 ∉ Submodule.span ℝ (Set.range fun i : Fin k => α i.succ) := by
      have := hα; rw [← Fin.cons_self_tail α] at this; exact linearIndependent_finCons.mp this
    have h6 : t = 0 := by
      by_contra hne
      exact h5.2 (by have := Submodule.smul_mem _ t⁻¹ h1; rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this)
    rw [h6, zero_smul, sub_eq_zero] at h4
    have hαα : ⟪α 0, α 0⟫ ≠ (0 : ℝ) := fun h => (hs 0).1 (inner_self_eq_zero.mp h)
    refine Fin.cases ?_ (ih _ h5.1 _ (fun i => hs i.succ) h4)
    rw [ht, h4, div_eq_zero_iff] at h6
    have := h6.resolve_right hαα
    linarith

theorem cox_fix {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} {c : W} (hc : IsCoxeterElt W c) (x : EV n) (hx : c.1 x = x) : x = 0 := by
  obtain ⟨α, s, -, hs, -, -, rfl⟩ := hc
  have h1 := refl_fix α α.linearIndependent s hs x hx
  refine InnerProductSpace.ext_inner_left_basis (𝕜 := ℝ) α fun i => ?_
  rw [h1 i, inner_zero_right]

theorem cmat_cr (g : EV n ≃ₗᵢ[ℝ] EV n) (x : Fin n → ℝ) : cmat g *ᵥ cr x = cr (mat g *ᵥ x) := by
  funext i; simp [cmat, cr, mulVec, dotProduct]

theorem cmat_ri (g : EV n ≃ₗᵢ[ℝ] EV n) (z : Fin n → ℂ) : cmat g *ᵥ z = z ↔ mat g *ᵥ re' z = re' z ∧ mat g *ᵥ im' z = im' z := by
  have h0 : cmat g *ᵥ z = cr (mat g *ᵥ re' z) + Complex.I • cr (mat g *ᵥ im' z) := by
    conv_lhs => rw [re_im z]
    rw [mulVec_add, mulVec_smul, cmat_cr, cmat_cr]
  constructor
  · intro h
    rw [h0] at h
    constructor <;> funext i
    · have := congrArg Complex.re (congrFun h i); simpa [cr, re'] using this
    · have := congrArg Complex.im (congrFun h i); simpa [cr, im'] using this
  · rintro ⟨h1, h2⟩
    rw [h0, h1, h2]; exact (re_im z).symm

theorem cox_fixC {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} {c : W} (hc : IsCoxeterElt W c) (z : Fin n → ℂ) (hx : cmat c.1 *ᵥ z = z) : z = 0 := by
  obtain ⟨h1, h2⟩ := (cmat_ri _ _).mp hx
  have h : ∀ y : Fin n → ℝ, mat c.1 *ᵥ y = y → y = 0 := fun y hy => by
    rw [mat_mulVec] at hy
    have := cox_fix hc (WithLp.toLp 2 y) (WithLp.ofLp_injective 2 hy)
    exact congrArg WithLp.ofLp this
  rw [re_im z, h _ h1, h _ h2]; funext i; simp [cr]

/-! ### the quadratic form as a basic invariant -/
theorem lin_form {f : MvPolynomial (Fin n) ℂ} (hf : f.IsHomogeneous 1) : ∃ a : Fin n → ℂ, f = ∑ i, C (a i) * X i := by
  refine ⟨fun i => f.coeff (Finsupp.single i 1), ?_⟩
  ext m
  rw [coeff_sum]
  simp only [coeff_C_mul, coeff_X']
  by_cases hm : ∃ i, m = Finsupp.single i 1
  · obtain ⟨i, rfl⟩ := hm
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; rw [if_neg (fun h => hj (Finsupp.single_left_injective one_ne_zero h)), mul_zero]
    · simp
  · rw [Finset.sum_eq_zero fun i _ => by rw [if_neg (fun h => hm ⟨i, h.symm⟩), mul_zero]]
    by_contra hne
    apply hm
    have h1 := hf hne
    rw [Finsupp.weight_apply] at h1
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at h1
    obtain ⟨i, hi⟩ := (Finsupp.sum_eq_one_iff m).mp h1
    exact ⟨i, hi⟩

theorem d_ge_two {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} {c : W} (hc : IsCoxeterElt W c) {p d} (h : BasicInv W p d) (j : Fin n) : 2 ≤ d j := by
  by_contra hlt
  have h1 : d j = 1 := by have := h.pos j; omega
  obtain ⟨a, ha⟩ := lin_form (h1 ▸ h.hom j)
  have h2 : ∀ x, eval x (p j) = a ⬝ᵥ x := fun x => by rw [ha]; simp [dotProduct]
  have h3 : ∀ x, (cmat c.1)ᵀ *ᵥ a ⬝ᵥ x = a ⬝ᵥ x := fun x => by
    rw [← h2 x, ← h.inv c.1 c.2 x j, h2, dotProduct_mulVec, ← mulVec_transpose]
  have h4 : (cmat c.1)ᵀ *ᵥ a = a := dotProduct_eq _ _ h3
  have ho : cmat c.1 * (cmat c.1)ᵀ = 1 := by
    have e1 : (mat c.1)ᵀ * mat c.1 = 1 := by
      refine mext fun x => ?_
      refine dotProduct_eq _ _ fun y => ?_
      rw [← mulVec_mulVec, one_mulVec, mulVec_transpose, ← dotProduct_mulVec]
      rw [show y = (WithLp.toLp 2 y).ofLp from rfl, mat_ofLp, mat_ofLp, ← inner_dot, ← inner_dot, LinearIsometryEquiv.inner_map_map]
    have e2 := mul_eq_one_comm.mp e1
    rw [cmat, ← transpose_map, ← Matrix.map_mul, e2]; simp
  have h5 : cmat c.1 *ᵥ a = a := by
    conv_lhs => rw [← h4, mulVec_mulVec, ho, one_mulVec]
  have h6 := cox_fixC hc a h5
  have h7 : p j = 0 := by rw [ha, h6]; simp
  exact h.alg.ne_zero j h7

theorem quad (n : ℕ) (x : Fin n → ℂ) : eval x (∑ i, C (1 / 2 : ℂ) * (X i * X i)) = (x ⬝ᵥ x) / 2 := by
  simp [dotProduct, Finset.mul_sum, div_eq_inv_mul]

theorem quad_hom (n : ℕ) : (∑ i : Fin n, C (1 / 2 : ℂ) * (X i * X i)).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun i _ => by
    have := (isHomogeneous_C (Fin n) (1 / 2 : ℂ)).mul ((isHomogeneous_X ℂ i).mul (isHomogeneous_X ℂ i))
    simpa using this

theorem quad_span {p : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hom : ∀ j, (p j).IsHomogeneous (d j)) (hd : ∀ j, 2 ≤ d j) (q : MvPolynomial (Fin n) ℂ) :
    homogeneousComponent 2 (aeval p q) ∈ Submodule.span ℂ (Set.range fun j : {j // d j = 2} => p j) := by
  rw [q.as_sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun m _ => ?_
  rw [aeval_monomial]
  have h1 : (m.prod fun j k => p j ^ k).IsHomogeneous (∑ j ∈ m.support, m j * d j) := by
    refine IsHomogeneous.prod _ _ _ fun j _ => ?_
    rw [mul_comm]; exact (hom j).pow _
  have h2 : (algebraMap ℂ (MvPolynomial (Fin n) ℂ) (q.coeff m) * m.prod fun j k => p j ^ k) = q.coeff m • (m.prod fun j k => p j ^ k) := by
    rw [Algebra.smul_def]
  rw [h2, map_smul]
  refine Submodule.smul_mem _ _ ?_
  by_cases h3 : ∑ j ∈ m.support, m j * d j = 2
  · rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr h1), if_pos h3.symm]
    obtain ⟨j, hj⟩ : m.support.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; rw [h] at h3; simp at h3
    have hm1 : 1 ≤ m j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
    have h4 : m j * d j ≤ 2 := h3 ▸ Finset.single_le_sum (f := fun j => m j * d j) (fun _ _ => Nat.zero_le _) hj
    have h5 : d j = 2 := le_antisymm ((Nat.le_mul_of_pos_left _ hm1).trans h4) (hd j)
    have h6 : m j = 1 := by rw [h5] at h4; omega
    have h7 : m = Finsupp.single j 1 := by
      ext k
      by_cases hk : k = j
      · subst hk; simp [h6]
      · rw [Finsupp.single_eq_of_ne hk]
        by_contra hne
        have hk' : k ∈ m.support := Finsupp.mem_support_iff.mpr hne
        have h8 := Finset.add_le_sum (f := fun j => m j * d j) (fun _ _ => Nat.zero_le _) hj hk' (Ne.symm hk)
        have h9 := hd k
        have : 1 ≤ m k := Nat.one_le_iff_ne_zero.mpr hne
        rw [h3] at h8; beta_reduce at h8; rw [h6, h5] at h8
        nlinarith
    rw [h7, Finsupp.prod_single_index (h := fun j k => p j ^ k) (pow_zero _), pow_one]
    exact Submodule.subset_span ⟨⟨j, h5⟩, rfl⟩
  · rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr h1), if_neg (Ne.symm h3)]
    exact Submodule.zero_mem _

/-- a set of basic invariants that contains the quadratic form -/
theorem exists_quad {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} {c : W} (hc : IsCoxeterElt W c) (hn : 0 < n) {p d} (h : BasicInv W p d) :
    ∃ (p' : Fin n → MvPolynomial (Fin n) ℂ) (one : Fin n), (∀ j, (p' j).IsHomogeneous (d j)) ∧ (∀ g ∈ W, ∀ x j, eval (cmat g *ᵥ x) (p' j) = eval x (p' j)) ∧
      (∀ f : MvPolynomial (Fin n) ℂ, (∀ g ∈ W, ∀ x, eval (cmat g *ᵥ x) f = eval x f) → ∃ q : MvPolynomial (Fin n) ℂ, f = aeval p' q) ∧
      ∀ x, eval x (p' one) = (x ⬝ᵥ x) / 2 := by
  classical
  set f0 : MvPolynomial (Fin n) ℂ := ∑ i, C (1 / 2 : ℂ) * (X i * X i) with hf0
  have hinv : ∀ g ∈ W, ∀ x, eval (cmat g *ᵥ x) f0 = eval x f0 := by
    intro g _ x
    have e1 : (cmat g)ᵀ * cmat g = 1 := by
      have e1 : (mat g)ᵀ * mat g = 1 := by
        refine mext fun x => ?_
        refine dotProduct_eq _ _ fun y => ?_
        rw [← mulVec_mulVec, one_mulVec, mulVec_transpose, ← dotProduct_mulVec]
        rw [show y = (WithLp.toLp 2 y).ofLp from rfl, mat_ofLp, mat_ofLp, ← inner_dot, ← inner_dot, LinearIsometryEquiv.inner_map_map]
      rw [cmat, ← transpose_map, ← Matrix.map_mul, e1]; simp
    rw [quad, quad, dotProduct_mulVec, vecMul_mulVec, e1, vecMul_one]
  obtain ⟨q, hq⟩ := h.gen f0 hinv
  have h1 := quad_span h.hom (d_ge_two hc h) q
  rw [← hq, homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr (quad_hom n)), if_pos rfl] at h1
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h1
  have hf0n : f0 ≠ 0 := by
    intro h0
    have := quad n (Pi.single ⟨0, hn⟩ 1)
    rw [← hf0, h0] at this; simp at this
  obtain ⟨k, hk⟩ : ∃ k, b k ≠ 0 := by
    by_contra hcon; push Not at hcon
    apply hf0n; rw [hf0, ← hb]; simp [hcon]
  let p' := Function.update p k.1 f0
  have hp1 : p' k.1 = f0 := Function.update_self ..
  have hp2 : ∀ j, j ≠ k.1 → p' j = p j := fun j hj => Function.update_of_ne hj ..
  have hpk : p k.1 = aeval p' (C (b k)⁻¹ * (X k.1 - ∑ j ∈ Finset.univ.erase k, C (b j) * X j.1)) := by
    have h2 : p k.1 = C (b k)⁻¹ * (f0 - ∑ j ∈ Finset.univ.erase k, C (b j) * p j.1) := by
      have h3 : f0 = C (b k) * p k.1 + ∑ j ∈ Finset.univ.erase k, C (b j) * p j.1 := by
        rw [hf0, ← hb, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        simp only [MvPolynomial.smul_eq_C_mul]
      rw [h3, add_sub_cancel_right, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hk, C_1, one_mul]
    rw [h2]
    simp only [map_mul, map_sub, map_sum, aeval_X, aeval_C, hp1]
    congr 2
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hp2 j.1 fun he => (Finset.ne_of_mem_erase hj) (Subtype.ext he)]; rfl
  refine ⟨p', k.1, fun j => ?_, fun g hg x j => ?_, fun f hf => ?_, fun x => by rw [hp1]; exact quad n x⟩
  · by_cases hj : j = k.1
    · subst hj; rw [hp1, k.2]; exact quad_hom n
    · rw [hp2 j hj]; exact h.hom j
  · by_cases hj : j = k.1
    · subst hj; rw [hp1]; exact hinv g hg x
    · rw [hp2 j hj]; exact h.inv g hg x j
  · obtain ⟨q, rfl⟩ := h.gen f hf
    have h2 : ∀ j, ∃ r, p j = aeval p' r := fun j => by
      by_cases hj : j = k.1
      · subst hj; exact ⟨_, hpk⟩
      · exact ⟨X j, by rw [aeval_X, hp2 j hj]⟩
    choose r hr using h2
    refine ⟨aeval r q, ?_⟩
    have h3 : (aeval p : MvPolynomial (Fin n) ℂ →ₐ[ℂ] _) = (aeval p').comp (aeval r) := by
      ext1 j; simp only [AlgHom.comp_apply, aeval_X]; exact hr j
    rw [h3]; rfl

theorem isRefl_mat {g : EV n ≃ₗᵢ[ℝ] EV n} : IsRefl g ↔ ∃ α : Fin n → ℝ, α ≠ 0 ∧ ∀ x, mat g *ᵥ x = x - (2 * (α ⬝ᵥ x) / (α ⬝ᵥ α)) • α := by
  constructor
  · rintro ⟨a, ha, h⟩
    refine ⟨a.ofLp, fun h0 => ha (WithLp.ofLp_injective 2 h0), fun x => ?_⟩
    rw [mat_mulVec, h, inner_dot, inner_dot]; rfl
  · rintro ⟨α, hα, h⟩
    refine ⟨WithLp.toLp 2 α, fun h0 => hα (congrArg WithLp.ofLp h0), fun x => ?_⟩
    apply WithLp.ofLp_injective 2
    rw [← mat_ofLp, h, inner_dot, inner_dot]; rfl

/-- the datum of a finite irreducible reflection group with a Coxeter element -/
theorem exists_dat (h1 : ChevalleyThm) (h3 : CoxeterThm) (W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)) (c : W) [Fintype W]
    (h2 : ∀ (y : Fin n → ℂ), ∀ g ∈ W, cmat g *ᵥ y = y → g ∈ Subgroup.closure {s | s ∈ W ∧ IsRefl s ∧ cmat s *ᵥ y = y})
    (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) : ∃ D : Dat (Fin n) W, D.c = c ∧ D.ρ = matH W := by
  obtain ⟨p, d, hp⟩ := h1 n W hW
  obtain ⟨⟨last, l1, l2⟩, hs, v, v1, v2, v3⟩ := h3 n W c p d hW hc hp
  obtain ⟨p', one, q1, q2, q3, q4⟩ := exists_quad hc last.pos hp
  refine ⟨{ ρ := matH W, orth := fun w => ?_, inj := fun g g' h => ?_, p := p', d := d, one := one, last := last, h := orderOf c, hom := q1,
            inv := fun w x j => q2 w.1 w.2 x j, gen := fun f hf => q3 f fun g hg x => hf ⟨g, hg⟩ x, p_one := q4, d_ge := d_ge_two hc hp, d_last := l1, d_lt := l2,
            d_sum := by simpa using hs, c := c, v := v, cv := v1, v_reg := fun w hw => Subtype.ext (v2 w.1 w.2 hw), c_mult := v3, c_fix := cox_fixC hc, c_ord := rfl,
            stab := fun y g hg => ?_ }, rfl, rfl⟩
  · refine mext fun x => ?_
    refine dotProduct_eq _ _ fun y => ?_
    rw [← mulVec_mulVec, one_mulVec, mulVec_transpose, ← dotProduct_mulVec]
    change mat w.1 *ᵥ x.ofLp ⬝ᵥ mat w.1 *ᵥ y = _
    rw [show y = (WithLp.toLp 2 y).ofLp from rfl, mat_ofLp, mat_ofLp, ← inner_dot, ← inner_dot, LinearIsometryEquiv.inner_map_map]
  · refine Subtype.ext (LinearIsometryEquiv.ext fun x => WithLp.ofLp_injective 2 ?_)
    rw [← mat_ofLp, ← mat_ofLp]; exact congrArg (· *ᵥ x.ofLp) h
  · have h4 := h2 y g.1 g.2 hg
    have h5 : ∀ s, s ∈ Subgroup.closure {s | s ∈ W ∧ IsRefl s ∧ cmat s *ᵥ y = y} → ∃ hs : s ∈ W, (⟨s, hs⟩ : W) ∈ Subgroup.closure {s : W | (matH W s).map (algebraMap ℝ ℂ) *ᵥ y = y ∧
        ∃ α : Fin n → ℝ, α ≠ 0 ∧ ∀ x, matH W s *ᵥ x = x - (2 * (α ⬝ᵥ x) / (α ⬝ᵥ α)) • α} := by
      intro s hs
      induction hs using Subgroup.closure_induction with
      | mem s hs => exact ⟨hs.1, Subgroup.subset_closure ⟨hs.2.2, isRefl_mat.mp hs.2.1⟩⟩
      | one => exact ⟨W.one_mem, Subgroup.one_mem _⟩
      | mul a b _ _ ha hb => obtain ⟨a1, a2⟩ := ha; obtain ⟨b1, b2⟩ := hb; exact ⟨W.mul_mem a1 b1, Subgroup.mul_mem _ a2 b2⟩
      | inv a _ ha => obtain ⟨a1, a2⟩ := ha; exact ⟨W.inv_mem a1, Subgroup.inv_mem _ a2⟩
    exact (h5 g.1 h4).2

end NCL

end

section

set_option linter.unusedSectionVars false

open Module NCCount

open scoped RealInnerProductSpace Matrix

namespace NCL

variable {n : ℕ}

/-- the simple system behind a Coxeter element -/
structure Sys (W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)) (α : Basis (Fin n) ℝ (EV n)) (s : Fin n → W) : Prop where
  unit : ∀ i, ‖α i‖ = 1
  refl : ∀ i, IsReflIn (α i) (s i : EV n ≃ₗᵢ[ℝ] EV n)
  gram : ∀ i j, i ≠ j → ⟪α i, α j⟫ = -Real.cos (Real.pi / orderOf (s i * s j))
  gen : Subgroup.closure (Set.range s) = ⊤

theorem Sys.apply {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} {α : Basis (Fin n) ℝ (EV n)} {s : Fin n → W} (h : Sys W α s) (i : Fin n) (x : EV n) :
    (s i).1 x = x - (2 * ⟪α i, x⟫) • α i := by
  rw [(h.refl i).2, real_inner_self_eq_norm_sq, h.unit]; simp

theorem Sys.sq {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} {α : Basis (Fin n) ℝ (EV n)} {s : Fin n → W} (h : Sys W α s) (i : Fin n) : s i * s i = 1 := by
  refine Subtype.ext (LinearIsometryEquiv.ext fun x => ?_)
  change (s i).1 ((s i).1 x) = x
  rw [h.apply, h.apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, h.unit, _root_.sub_sub, ← add_smul]
  have : 2 * ⟪α i, x⟫ + 2 * (⟪α i, x⟫ - 2 * ⟪α i, x⟫ * 1 ^ 2) = 0 := by ring
  rw [this, zero_smul, sub_zero]

theorem Sys.ne {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} {α : Basis (Fin n) ℝ (EV n)} {s : Fin n → W} (h : Sys W α s) {i j : Fin n} (hij : i ≠ j) : s i * s j ≠ 1 := by
  intro h1
  have h2 : s i = s j := by
    have := congrArg (· * s j) h1; simp only [mul_assoc, h.sq, one_mul, mul_one] at this; exact this
  have h3 := h.apply i (α i)
  rw [h2, h.apply j, real_inner_self_eq_norm_sq, h.unit] at h3
  have h4 := congrArg (α.repr · i) h3
  simp [Finsupp.single_apply, hij, Ne.symm hij] at h4
  norm_num at h4

/-- the Coxeter matrix -/
noncomputable def Sys.M {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} {α : Basis (Fin n) ℝ (EV n)} {s : Fin n → W} (h : Sys W α s) : CoxeterMatrix (Fin n) where
  M := Matrix.of fun i j => orderOf (s i * s j)
  isSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [← orderOf_inv (s i * s j), mul_inv_rev, inv_eq_of_mul_eq_one_left (h.sq i), inv_eq_of_mul_eq_one_left (h.sq j)]
  diagonal i := by simp [h.sq]
  off_diagonal i j hij := by simpa [orderOf_eq_one_iff] using h.ne hij

variable {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} {α : Basis (Fin n) ℝ (EV n)} {s : Fin n → W}

theorem Sys.lif (h : Sys W α s) : CoxeterMatrix.IsLiftable h.M s := fun i j => pow_orderOf_eq_one (s i * s j)

theorem Sys.form (h : Sys W α s) (u v : Fin n →₀ ℝ) : F16.CoxeterMatrix.geometricForm h.M u v = ⟪α.repr.symm u, α.repr.symm v⟫ := by
  have h1 : F16.CoxeterMatrix.geometricForm h.M = (innerₛₗ ℝ).compl₁₂ α.repr.symm.toLinearMap α.repr.symm.toLinearMap := by
    refine Finsupp.lhom_ext' fun i => LinearMap.ext_ring ?_
    refine Finsupp.lhom_ext' fun j => LinearMap.ext_ring ?_
    have e1 := F16.Glue.geometricForm_simpleRoot_simpleRoot (M := h.M) i j
    change F16.CoxeterMatrix.geometricForm h.M (F16.simpleRoot i) (F16.simpleRoot j) = ⟪α.repr.symm (Finsupp.single i 1), α.repr.symm (Finsupp.single j 1)⟫
    rw [e1, Basis.repr_symm_single_one, Basis.repr_symm_single_one]
    by_cases hij : i = j
    · subst hij; rw [real_inner_self_eq_norm_sq, h.unit, h.M.diagonal]; simp
    · rw [h.gram i j hij]; rfl
  rw [h1]; rfl

theorem Sys.toW_aux (h : Sys W α s) (g : h.M.Group) (v : Fin n →₀ ℝ) :
    α.repr.symm (F16.CoxeterSystem.geometricRepresentation h.M.toCoxeterSystem g v) = (h.M.toCoxeterSystem.lift ⟨s, h.lif⟩ g).1 (α.repr.symm v) := by
  revert v
  refine h.M.toCoxeterSystem.simple_induction_left (p := fun g => ∀ v : Fin n →₀ ℝ, α.repr.symm (F16.CoxeterSystem.geometricRepresentation h.M.toCoxeterSystem g v) =
    (h.M.toCoxeterSystem.lift ⟨s, h.lif⟩ g).1 (α.repr.symm v)) g (fun v => ?_) (fun g i ih v => ?_)
  · rw [F16.Glue.geometricRepresentation_one_apply, map_one]; rfl
  · rw [F16.Glue.geometricRepresentation_mul_apply, map_mul, CoxeterSystem.lift_apply_simple, F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul, ih]
    change _ = (s i).1 ((h.M.toCoxeterSystem.lift ⟨s, h.lif⟩ g).1 (α.repr.symm v))
    rw [h.apply, h.form, ih]
    congr 2

theorem Sys.exists_cs (h : Sys W α s) : ∃ cs : CoxeterSystem h.M W, cs.simple = s ∧
    ∀ (w : W) (v : Fin n →₀ ℝ), α.repr.symm (F16.CoxeterSystem.geometricRepresentation cs w v) = w.1 (α.repr.symm v) := by
  set φ : h.M.Group →* W := h.M.toCoxeterSystem.lift ⟨s, h.lif⟩ with hφ
  have h1 : Function.Injective φ := by
    intro g g' hg
    refine F16.Glue.geometricRepresentation_injective h.M.toCoxeterSystem (LinearMap.ext fun v => α.repr.symm.injective ?_)
    rw [h.toW_aux, h.toW_aux, ← hφ, hg]
  have h2 : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← h.gen, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨h.M.toCoxeterSystem.simple i, CoxeterSystem.lift_apply_simple _ _ i⟩
  let e : h.M.Group ≃* W := MulEquiv.ofBijective φ ⟨h1, h2⟩
  let cs : CoxeterSystem h.M W := h.M.toCoxeterSystem.map e
  have h3 : cs.simple = s := by
    funext i
    change φ (h.M.toCoxeterSystem.simple i) = s i
    exact CoxeterSystem.lift_apply_simple _ _ i
  refine ⟨cs, h3, fun w => ?_⟩
  refine cs.simple_induction_left (p := fun w => ∀ v : Fin n →₀ ℝ, α.repr.symm (F16.CoxeterSystem.geometricRepresentation cs w v) = w.1 (α.repr.symm v)) w (fun v => ?_) (fun g i ih v => ?_)
  · rw [F16.Glue.geometricRepresentation_one_apply]; rfl
  · rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul, ih, h3]
    change _ = (s i).1 (g.1 (α.repr.symm v))
    rw [h.apply, h.form, ih, show F16.simpleRoot i = Finsupp.single i 1 from rfl, Basis.repr_symm_single_one]

/-- roots of the simple system -/
def Sys.Rt (_ : Sys W α s) : Set (EV n) := {β | ∃ (w : W) (i : Fin n), w.1 (α i) = β}

theorem Sys.pos_or_neg (h : Sys W α s) {β : EV n} (hβ : β ∈ h.Rt) : (∀ i, 0 ≤ α.repr β i) ∨ (∀ i, α.repr β i ≤ 0) := by
  obtain ⟨cs, -, h2⟩ := h.exists_cs
  obtain ⟨w, i, rfl⟩ := hβ
  have h3 := h2 w (F16.simpleRoot i)
  rw [show F16.simpleRoot i = Finsupp.single i 1 from rfl, Basis.repr_symm_single_one] at h3
  have h4 := (F8.root_nonneg_or_nonpos cs (F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot i)) ⟨w, i, rfl⟩).1
  rw [← h3, LinearEquiv.apply_symm_apply]
  exact h4

/-- the fixer theorem of Steinberg, from the library -/
theorem Sys.fixer [Finite W] (h : Sys W α s) (X : Finset (EV n)) (g : W) (hg : ∀ x ∈ X, g.1 x = x) :
    g ∈ Subgroup.closure {t : W | (∀ x ∈ X, t.1 x = x) ∧ ∃ β ∈ h.Rt, IsReflIn β t.1} := by
  classical
  obtain ⟨cs, h1, h2⟩ := h.exists_cs
  obtain ⟨z, K, hK⟩ := F53.StabApi.fix_parabolic cs (X.image α.repr)
  have h3 : ∀ w : W, (∀ x ∈ X, w.1 x = x) ↔ w ∈ (F16.parabolic cs (K : Set (Fin n))).map (MulAut.conj z).toMonoidHom := by
    intro w
    rw [← hK w, Finset.forall_mem_image]
    refine forall₂_congr fun x _ => ?_
    constructor
    · intro hx; apply α.repr.symm.injective; rw [h2, LinearEquiv.symm_apply_apply, hx]
    · intro hx; have := congrArg α.repr.symm hx; rwa [h2, LinearEquiv.symm_apply_apply] at this
  have h4 := (h3 g).mp hg
  rw [F16.parabolic, MonoidHom.map_closure] at h4
  refine Subgroup.closure_mono ?_ h4
  rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
  refine ⟨(h3 _).mpr ⟨cs.simple k, Subgroup.subset_closure ⟨k, hk, rfl⟩, rfl⟩, z.1 (α k), ⟨z, k, rfl⟩, ?_, fun x => ?_⟩
  · intro h0; exact α.ne_zero k ((map_eq_zero_iff z.1 z.1.injective).mp h0)
  · rw [h1]
    change z.1 ((s k).1 (z.1⁻¹ x)) = _
    rw [h.apply, map_sub, map_smul]
    have e1 : z.1 (z.1⁻¹ x) = x := z.1.apply_symm_apply x
    have e2 : ⟪z.1 (α k), z.1 (α k)⟫ = (1 : ℝ) := by rw [LinearIsometryEquiv.inner_map_map, real_inner_self_eq_norm_sq, h.unit]; norm_num
    have e3 : ⟪z.1 (α k), x⟫ = ⟪α k, z.1⁻¹ x⟫ := by conv_lhs => rw [← e1, LinearIsometryEquiv.inner_map_map]
    rw [e1, e2, e3, div_one]

theorem cox_sys {c : W} (hc : IsCoxeterElt W c) : ∃ (α : Basis (Fin n) ℝ (EV n)) (s : Fin n → W), Sys W α s ∧ c = (List.ofFn s).prod := by
  obtain ⟨α, s, h1, h2, h3, h4, h5⟩ := hc
  have hn : finrank ℝ (EV n) = n := finrank_euclideanSpace_fin
  revert α s
  rw [hn]
  intro α s h1 h2 h3 h4 h5
  exact ⟨α, s, ⟨h1, h2, h3, h4⟩, h5⟩

theorem fixC_iff (g : EV n ≃ₗᵢ[ℝ] EV n) (y : Fin n → ℂ) : cmat g *ᵥ y = y ↔ ∀ x ∈ ({WithLp.toLp 2 (re' y), WithLp.toLp 2 (im' y)} : Finset (EV n)), g x = x := by
  classical
  rw [cmat_ri]
  have h : ∀ x : Fin n → ℝ, mat g *ᵥ x = x ↔ g (WithLp.toLp 2 x) = WithLp.toLp 2 x := fun x => by
    rw [mat_mulVec]; exact ⟨fun h => WithLp.ofLp_injective 2 h, fun h => congrArg WithLp.ofLp h⟩
  rw [h, h]; simp

/-- PROVED (from the fixer theorem of the library) -/
theorem Sys.stein [Finite W] (h : Sys W α s) (y : Fin n → ℂ) (g : W) (hg : cmat g.1 *ᵥ y = y) :
    g ∈ Subgroup.closure {t : W | cmat t.1 *ᵥ y = y ∧ ∃ β ∈ h.Rt, IsReflIn β t.1} := by
  classical
  have := h.fixer _ g ((fixC_iff _ _).mp hg)
  refine Subgroup.closure_mono ?_ this
  rintro t ⟨h1, h2⟩
  exact ⟨(fixC_iff _ _).mpr h1, h2⟩

end NCL

end

section

set_option linter.unusedSectionVars false

open Module NCCount Matrix

open scoped RealInnerProductSpace

namespace NCL

variable {n : ℕ}

def Irr (M : Matrix (Fin n) (Fin n) ℝ) : Prop := ∀ S : Set (Fin n), S.Nonempty → (∀ i ∈ S, ∀ j, M i j ≠ 0 → j ∈ S) → S = Set.univ

theorem pf_zero {M : Matrix (Fin n) (Fin n) ℝ} (h0 : ∀ i j, 0 ≤ M i j) (hI : Irr M) {μ : ℝ} {z : Fin n → ℝ} (hz : ∀ i, 0 ≤ z i) (he : M *ᵥ z = μ • z) {i : Fin n} (hi : z i = 0) : z = 0 := by
  have h1 := hI {i | z i = 0} ⟨i, hi⟩ (fun i hi j hj => by
    have h2 := congrFun he i
    rw [Pi.smul_apply, show z i = 0 from hi, smul_zero] at h2
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (h0 i j) (hz j))).mp (show ∑ j, M i j * z j = 0 from h2) j (Finset.mem_univ _)
    exact (mul_eq_zero.mp h3).resolve_left hj)
  funext j
  have : j ∈ {i | z i = 0} := by rw [h1]; trivial
  exact this

theorem pf {M : Matrix (Fin n) (Fin n) ℝ} (hn : 0 < n) (hs : Mᵀ = M) (h0 : ∀ i j, 0 ≤ M i j) (hI : Irr M) :
    ∃ (u : Fin n → ℝ) (μ : ℝ), (∀ i, 0 < u i) ∧ M *ᵥ u = μ • u ∧ ∀ w, M *ᵥ w = μ • w → ∃ t : ℝ, w = t • u := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let K : Set (Fin n → ℝ) := {x | x ⬝ᵥ x = 1}
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq (by fun_prop) continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := 1)).subset fun x hx => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h1 : x i * x i ≤ x ⬝ᵥ x := Finset.single_le_sum (f := fun i => x i * x i) (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)
    rw [show x ⬝ᵥ x = 1 from hx] at h1
    rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith
  have hne : K.Nonempty := ⟨Pi.single ⟨0, hn⟩ 1, by simp [K]⟩
  obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne (f := fun x => x ⬝ᵥ (M *ᵥ x)) (by fun_prop)
  let y : Fin n → ℝ := fun i => |x i|
  have hy : y ⬝ᵥ y = 1 := by rw [← show x ⬝ᵥ x = 1 from hx]; simp only [dotProduct, y, abs_mul_abs_self]
  have h1 : x ⬝ᵥ (M *ᵥ x) ≤ y ⬝ᵥ (M *ᵥ y) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    calc x i * (M i j * x j) = M i j * (x i * x j) := by ring
      _ ≤ M i j * |x i * x j| := by gcongr; exacts [h0 i j, le_abs_self _]
      _ = y i * (M i j * y j) := by rw [abs_mul]; ring
  set μ := y ⬝ᵥ (M *ᵥ y) with hμ
  have h2 : ∀ z : Fin n → ℝ, z ⬝ᵥ (M *ᵥ z) ≤ μ * (z ⬝ᵥ z) := by
    intro z
    by_cases hz : z = 0
    · subst hz; simp
    have hzz : 0 < z ⬝ᵥ z := by
      have h3 : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      exact lt_of_le_of_ne h3 fun h => hz (dotProduct_self_eq_zero.mp h.symm)
    set r := Real.sqrt (z ⬝ᵥ z)
    have hr : r * r = z ⬝ᵥ z := Real.mul_self_sqrt hzz.le
    have hr0 : 0 < r := Real.sqrt_pos.mpr hzz
    have h3 := hmax (show r⁻¹ • z ∈ K by
      change (r⁻¹ • z) ⬝ᵥ (r⁻¹ • z) = 1
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hr]; field_simp)
    have h4 : (r⁻¹ • z) ⬝ᵥ (M *ᵥ (r⁻¹ • z)) ≤ μ := le_trans h3 h1
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv, hr, inv_mul_le_iff₀ hzz] at h4
    linarith
  have h3 : (μ • (1 : Matrix (Fin n) (Fin n) ℝ) - M).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z => ?_
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_smul, transpose_one, hs]
    · rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]; linarith [h2 z]
  have h4 : M *ᵥ y = μ • y := by
    have h5 := (h3.dotProduct_mulVec_zero_iff (x := y)).mp (by
      rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hy, ← hμ]; ring)
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at h5; exact h5.symm
  have hy0 : y ≠ 0 := fun h => by rw [h] at hy; simp at hy
  have h5 : ∀ i, 0 < y i := fun i => lt_of_le_of_ne (abs_nonneg _) fun h => hy0 (pf_zero h0 hI (fun i => abs_nonneg _) h4 h.symm)
  refine ⟨y, μ, h5, h4, fun w hw => ?_⟩
  obtain ⟨i, hi⟩ := Finite.exists_min fun i => w i / y i
  refine ⟨w i / y i, ?_⟩
  have h6 : w - (w i / y i) • y = 0 := by
    refine pf_zero (μ := μ) h0 hI (fun j => ?_) ?_ (i := i) ?_
    · have := (div_le_div_iff₀ (h5 i) (h5 j)).mp (hi j)
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ (h5 i)]; exact this
    · rw [mulVec_sub, mulVec_smul, hw, h4, smul_sub, smul_comm]
    · rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ (h5 i).ne', sub_self]
  exact sub_eq_zero.mp h6

variable {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} {α : Basis (Fin n) ℝ (EV n)} {s : Fin n → W}

/-- adjacency weights of the Coxeter graph -/
noncomputable def Sys.A (_ : Sys W α s) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if i = j then 0 else -(2 * ⟪α i, α j⟫)

theorem Sys.A_ne (h : Sys W α s) {i j : Fin n} (hij : i ≠ j) : h.A i j = -(2 * ⟪α i, α j⟫) := if_neg hij

theorem Sys.A_self (h : Sys W α s) (i : Fin n) : h.A i i = 0 := if_pos rfl

theorem Sys.gA (h : Sys W α s) (i j : Fin n) : 2 * ⟪α i, α j⟫ = (if i = j then 2 else 0) - h.A i j := by
  by_cases hij : i = j
  · subst hij; rw [h.A_self, if_pos rfl, real_inner_self_eq_norm_sq, h.unit]; norm_num
  · rw [h.A_ne hij, if_neg hij]; ring

theorem Sys.A_symm (h : Sys W α s) : h.Aᵀ = h.A := by
  ext i j
  rw [Matrix.transpose_apply]
  by_cases hij : i = j
  · rw [hij]
  · rw [h.A_ne hij, h.A_ne (Ne.symm hij), real_inner_comm]

theorem Sys.A_ge [Finite W] (h : Sys W α s) (i j : Fin n) : h.A i j = 0 ∨ 1 ≤ h.A i j := by
  by_cases hij : i = j
  · left; rw [hij, h.A_self]
  rw [h.A_ne hij, h.gram i j hij]
  have h1 : 0 < orderOf (s i * s j) := orderOf_pos _
  have h2 : orderOf (s i * s j) ≠ 1 := fun h' => h.ne hij (orderOf_eq_one_iff.mp h')
  rcases Nat.lt_or_ge (orderOf (s i * s j)) 3 with h3 | h3
  · left; rw [show orderOf (s i * s j) = 2 by omega]; simp
  · right
    have h4 : Real.cos (Real.pi / 3) ≤ Real.cos (Real.pi / orderOf (s i * s j)) := by
      have h5 : (3 : ℝ) ≤ orderOf (s i * s j) := by exact_mod_cast h3
      refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) ?_
      gcongr
    rw [Real.cos_pi_div_three] at h4; linarith

theorem Sys.A_nonneg [Finite W] (h : Sys W α s) (i j : Fin n) : 0 ≤ h.A i j := by
  rcases h.A_ge i j with h | h <;> linarith

theorem Sys.quad (h : Sys W α s) (x : Fin n → ℝ) : 2 * ‖∑ i, x i • α i‖ ^ 2 = 2 * (x ⬝ᵥ x) - x ⬝ᵥ (h.A *ᵥ x) := by
  have e1 : 2 * ‖∑ i, x i • α i‖ ^ 2 = ∑ i, ∑ j, 2 * (x i * (x j * ⟪α i, α j⟫)) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
  have e2 : x ⬝ᵥ (h.A *ᵥ x) = ∑ i, ∑ j, x i * (h.A i j * x j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
  have e3 : 2 * (x ⬝ᵥ x) = ∑ i, ∑ j, if i = j then 2 * (x i * x j) else 0 := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, dotProduct, Finset.mul_sum]
  rw [e1, e2, e3, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := h.gA i j
  calc _ = x i * x j * (2 * ⟪α i, α j⟫) := by ring
    _ = _ := by rw [this]; split_ifs <;> ring

theorem Sys.A_irr (h : Sys W α s) (hW : IsFinIrrRefl W) : Irr h.A := by
  intro S hS hcl
  let E := Submodule.span ℝ (α '' S)
  have h1 : ∀ g : W, ∀ x ∈ E, g.1 x ∈ E := by
    intro g
    have hg : g ∈ Subgroup.closure (Set.range s) := by rw [h.gen]; trivial
    have hs : ∀ j, ∀ x ∈ E, (s j).1 x ∈ E := by
      intro j x hx
      refine Submodule.span_induction (p := fun x _ => (s j).1 x ∈ E) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, hi, rfl⟩
        rw [h.apply]
        by_cases hj : j ∈ S
        · exact E.sub_mem (Submodule.subset_span ⟨i, hi, rfl⟩) (E.smul_mem _ (Submodule.subset_span ⟨j, hj, rfl⟩))
        · have h2 : h.A i j = 0 := by by_contra h'; exact hj (hcl i hi j h')
          have h3 : i ≠ j := fun h' => hj (h' ▸ hi)
          rw [h.A_ne h3] at h2
          rw [real_inner_comm, show 2 * ⟪α i, α j⟫ = 0 by linarith, zero_smul, sub_zero]
          exact Submodule.subset_span ⟨i, hi, rfl⟩
      · rw [map_zero]; exact E.zero_mem
      · intro x y _ _ hx hy; rw [map_add]; exact E.add_mem hx hy
      · intro a x _ hx; rw [map_smul]; exact E.smul_mem _ hx
    induction hg using Subgroup.closure_induction with
    | mem g hg => obtain ⟨j, rfl⟩ := hg; exact hs j
    | one => exact fun x hx => hx
    | mul a b _ _ ha hb => exact fun x hx => ha _ (hb x hx)
    | inv a _ ha =>
      intro x hx
      have h2 : Function.Injective ((a.1.toLinearEquiv : EV n →ₗ[ℝ] EV n).restrict (p := E) (q := E) ha) := fun x y hxy =>
        Subtype.ext (a.1.injective (congrArg Subtype.val hxy))
      obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective.mp h2) ⟨x, hx⟩
      have h3 : a.1 y.1 = x := congrArg Subtype.val hy
      have h4 : (a⁻¹).1 x = y.1 := by rw [← h3]; exact a.1.symm_apply_apply y.1
      rw [h4]; exact y.2
  rcases hW.irr E (fun g hg => h1 ⟨g, hg⟩) with h2 | h2
  · obtain ⟨i, hi⟩ := hS
    have : α i ∈ E := Submodule.subset_span ⟨i, hi, rfl⟩
    rw [h2, Submodule.mem_bot] at this
    exact absurd this (α.ne_zero i)
  · rw [Set.eq_univ_iff_forall]; intro j
    have : α j ∈ E := by rw [h2]; trivial
    rw [Basis.mem_span_image, Basis.repr_self] at this
    exact this (by simp)

/-- the Coxeter graph has a potential (it is a tree) -/
theorem Sys.pot [Finite W] (h : Sys W α s) (S : Finset (Fin n)) : ∃ f : Fin n → ℤ, ∀ i ∈ S, ∀ j ∈ S, i < j → h.A i j ≠ 0 → f i = f j + 1 := by
  induction hk : S.card using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    by_cases hS : S = ∅
    · subst hS; exact ⟨0, by simp⟩
    obtain ⟨k0, hk0, hlt⟩ : ∃ k0 ∈ S, ∑ j ∈ S, h.A k0 j < 2 := by
      by_contra hcon; push Not at hcon
      let x : Fin n → ℝ := fun i => if i ∈ S then 1 else 0
      have h1 := h.quad x
      have h2 : x ⬝ᵥ x = S.card := by simp [dotProduct, x]
      have h3 : x ⬝ᵥ (h.A *ᵥ x) = ∑ i ∈ S, ∑ j ∈ S, h.A i j := by simp [dotProduct, mulVec, x]
      have h4 : ∑ i ∈ S, (2 : ℝ) ≤ ∑ i ∈ S, ∑ j ∈ S, h.A i j := Finset.sum_le_sum hcon
      rw [Finset.sum_const, nsmul_eq_mul] at h4
      have h5 : ‖∑ i, x i • α i‖ ^ 2 ≤ 0 := by linarith
      have h6 : ∑ i, x i • α i = 0 := by
        have : ‖∑ i, x i • α i‖ = 0 := by nlinarith [norm_nonneg (∑ i, x i • α i)]
        exact norm_eq_zero.mp this
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have := Fintype.linearIndependent_iff.mp α.linearIndependent x h6 i
      simp [x, hi] at this
    obtain ⟨f, hf⟩ := ih _ (by rw [← hk]; exact Finset.card_erase_lt_of_mem hk0) (S.erase k0) rfl
    have huniq : ∀ j ∈ S, ∀ j' ∈ S, h.A k0 j ≠ 0 → h.A k0 j' ≠ 0 → j = j' := by
      intro j hj j' hj' h1 h2
      by_contra hne
      have h3 := Finset.add_le_sum (f := fun j => h.A k0 j) (fun j _ => h.A_nonneg k0 j) hj hj' hne
      have h4 := (h.A_ge k0 j).resolve_left h1
      have h5 := (h.A_ge k0 j').resolve_left h2
      beta_reduce at h3; linarith
    have hsym : ∀ i j, h.A i j = h.A j i := fun i j => congrFun (congrFun h.A_symm j) i
    by_cases hnb : ∃ j ∈ S, h.A k0 j ≠ 0
    · obtain ⟨j0, hj0, hA⟩ := hnb
      have hjk : j0 ≠ k0 := fun h' => hA (by rw [h', h.A_self])
      refine ⟨Function.update f k0 (if k0 < j0 then f j0 + 1 else f j0 - 1), fun i hi j hj hij hne => ?_⟩
      by_cases h1 : i = k0
      · subst h1
        obtain rfl := huniq j hj j0 hj0 hne hA
        rw [Function.update_self, Function.update_of_ne hjk, if_pos hij]
      · by_cases h2 : j = k0
        · subst h2
          rw [hsym] at hne
          obtain rfl := huniq i hi j0 hj0 hne hA
          rw [Function.update_self, Function.update_of_ne h1, if_neg (not_lt.mpr hij.le)]; ring
        · rw [Function.update_of_ne h1, Function.update_of_ne h2]
          exact hf i (Finset.mem_erase.mpr ⟨h1, hi⟩) j (Finset.mem_erase.mpr ⟨h2, hj⟩) hij hne
    · push Not at hnb
      refine ⟨f, fun i hi j hj hij hne => ?_⟩
      by_cases h1 : i = k0
      · subst h1; exact absurd (hnb j hj) hne
      · by_cases h2 : j = k0
        · subst h2; rw [hsym] at hne; exact absurd (hnb i hi) hne
        · exact hf i (Finset.mem_erase.mpr ⟨h1, hi⟩) j (Finset.mem_erase.mpr ⟨h2, hj⟩) hij hne

end NCL

end

section

set_option linter.unusedSectionVars false

open Module NCCount Matrix

open scoped RealInnerProductSpace

namespace NCL

variable {n : ℕ} {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} {α : Basis (Fin n) ℝ (EV n)} {s : Fin n → W}

/-- product of the first `k` simple reflections -/
noncomputable def pre (s : Fin n → W) (k : ℕ) : W := ((List.ofFn s).take k).prod

theorem pre_zero : pre s 0 = 1 := by simp [pre]

theorem pre_succ (i : Fin n) : pre s (i + 1) = pre s i * s i := by
  rw [pre, pre, List.prod_take_succ _ _ (by simp)]; simp

theorem pre_all : pre s n = (List.ofFn s).prod := by rw [pre, List.take_of_length_le (by simp)]

/-- complex root vectors -/
noncomputable def ac (α : Basis (Fin n) ℝ (EV n)) (i : Fin n) : Fin n → ℂ := cr (α i).ofLp

theorem cr_dot (x y : Fin n → ℝ) : cr x ⬝ᵥ cr y = ((x ⬝ᵥ y : ℝ) : ℂ) := by simp [cr, dotProduct]

theorem ac_dot (i j : Fin n) : ac α i ⬝ᵥ ac α j = ((⟪α i, α j⟫ : ℝ) : ℂ) := by rw [ac, ac, cr_dot, inner_dot]

theorem cmat_mul (g h : W) : cmat (g * h).1 = cmat g.1 * cmat h.1 := by
  have := (matH W).map_mul g h
  change mat (g * h).1 = mat g.1 * mat h.1 at this
  rw [cmat, this, Matrix.map_mul]; rfl

theorem cmat_one : cmat (1 : W).1 = 1 := by
  have := (matH W).map_one
  change mat (1 : W).1 = 1 at this
  rw [cmat, this]; simp

theorem cmat_dot (g : W) (x y : Fin n → ℂ) : (cmat g.1 *ᵥ x) ⬝ᵥ (cmat g.1 *ᵥ y) = x ⬝ᵥ y := by
  have e1 : (mat g.1)ᵀ * mat g.1 = 1 := by
    refine mext fun x => ?_
    refine dotProduct_eq _ _ fun y => ?_
    rw [← mulVec_mulVec, one_mulVec, mulVec_transpose, ← dotProduct_mulVec]
    rw [show y = (WithLp.toLp 2 y).ofLp from rfl, mat_ofLp, mat_ofLp, ← inner_dot, ← inner_dot, LinearIsometryEquiv.inner_map_map]
  have e2 : (cmat g.1)ᵀ * cmat g.1 = 1 := by rw [cmat, ← transpose_map, ← Matrix.map_mul, e1]; simp
  rw [dotProduct_mulVec, vecMul_mulVec, e2, vecMul_one]

theorem cmat_real (g : W) (x : EV n) : cmat g.1 *ᵥ cr x.ofLp = cr (g.1 x).ofLp := by rw [cmat_cr, mat_ofLp]

theorem Sys.capply (h : Sys W α s) (i : Fin n) (z : Fin n → ℂ) : cmat (s i).1 *ᵥ z = z - (2 * (ac α i ⬝ᵥ z)) • ac α i := by
  have h1 : ∀ x : Fin n → ℝ, cmat (s i).1 *ᵥ cr x = cr x - (2 * (ac α i ⬝ᵥ cr x)) • ac α i := by
    intro x
    have h2 := cmat_real (s i) (WithLp.toLp 2 x)
    rw [show (WithLp.toLp 2 x).ofLp = x from rfl, h.apply] at h2
    rw [h2, ac, cr_dot, inner_dot]
    funext j; simp [cr]
  conv_lhs => rw [re_im z]
  rw [mulVec_add, mulVec_smul, h1, h1]
  conv_rhs => rw [re_im z]
  rw [dotProduct_add, dotProduct_smul, smul_sub, smul_smul, mul_add, add_smul, smul_eq_mul]
  have : ∀ (a b c d : Fin n → ℂ), a - c + (b - d) = a + b - (c + d) := fun a b c d => by abel
  rw [this]; congr 3; ring

/-- a chain under the simple reflections -/
theorem Sys.chain (h : Sys W α s) {Z : ℕ → Fin n → ℂ} (hZ : ∀ i : Fin n, Z (i + 1) = cmat (s i).1 *ᵥ Z i) (k : ℕ) (hk : k ≤ n) : cmat (pre s k).1 *ᵥ Z k = Z 0 := by
  induction k with
  | zero => rw [pre_zero, cmat_one, one_mulVec]
  | succ k ih =>
    have h1 := hZ ⟨k, hk⟩
    have h2 := pre_succ (s := s) ⟨k, hk⟩
    simp only at h1 h2
    rw [h1, h2, cmat_mul, ← mulVec_mulVec, mulVec_mulVec _ (cmat (s ⟨k, hk⟩).1), ← cmat_mul, h.sq, cmat_one, one_mulVec]
    exact ih (by omega)

theorem ac_li (α : Basis (Fin n) ℝ (EV n)) {x : Fin n → ℂ} (hx : ∑ i, x i • ac α i = 0) : x = 0 := by
  have h1 : ∀ y : Fin n → ℝ, ∑ i, y i • α i = 0 → y = 0 := fun y hy => funext fun i => Fintype.linearIndependent_iff.mp α.linearIndependent y hy i
  have h2 : ∀ j, ∑ i, x i * ((α i) j : ℂ) = 0 := fun j => by
    have := congrFun hx j; simpa [ac, cr] using this
  have h3 := h1 (re' x) (WithLp.ofLp_injective 2 (funext fun j => by
    have := congrArg Complex.re (h2 j); simpa [re'] using this))
  have h4 := h1 (im' x) (WithLp.ofLp_injective 2 (funext fun j => by
    have := congrArg Complex.im (h2 j); simpa [im'] using this))
  rw [re_im x, h3, h4]; funext i; simp [cr]

theorem ac_span (α : Basis (Fin n) ℝ (EV n)) (z : Fin n → ℂ) : ∃ x : Fin n → ℂ, z = ∑ i, x i • ac α i := by
  have h1 : ∀ y : Fin n → ℝ, cr y = ∑ i, ((α.repr (WithLp.toLp 2 y) i : ℝ) : ℂ) • ac α i := by
    intro y
    have h2 := α.sum_repr (WithLp.toLp 2 y)
    funext j
    have h3 := congrArg (fun v : EV n => v j) h2
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h3
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ac, cr]
    rw [← h3]; push_cast; rfl
  refine ⟨fun i => (α.repr (WithLp.toLp 2 (re' z)) i : ℂ) + Complex.I * (α.repr (WithLp.toLp 2 (im' z)) i : ℂ), ?_⟩
  conv_lhs => rw [re_im z, h1, h1]
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [add_smul, smul_smul]

/-- numbers attached to a potential and an angle -/
structure Ang (h : Sys W α s) (f : Fin n → ℤ) (u : Fin n → ℝ) (μ : ℝ) (κ : ℂ) : Prop where
  pot : ∀ i j, i < j → h.A i j ≠ 0 → f i = f j + 1
  pos : ∀ i, 0 < u i
  eig : h.A *ᵥ u = μ • u
  simp : ∀ w, h.A *ᵥ w = μ • w → ∃ t : ℝ, w = t • u
  kap : κ + κ⁻¹ = μ
  k0 : κ ≠ 0
  k1 : κ ^ 2 ≠ 1

variable {h : Sys W α s} {f : Fin n → ℤ} {u : Fin n → ℝ} {μ : ℝ} {κ : ℂ}

/-- partial sums -/
noncomputable def psum (α : Basis (Fin n) ℝ (EV n)) (κ : ℂ) (x : Fin n → ℂ) (k : ℕ) : Fin n → ℂ :=
  ∑ i, x i • ac α i - (1 - (κ ^ 2)⁻¹) • ∑ i : Fin n, (if (i : ℕ) < k then x i else 0) • ac α i

theorem psum_succ (x : Fin n → ℂ) (i : Fin n) : psum α κ x (i + 1) = psum α κ x i - ((1 - (κ ^ 2)⁻¹) * x i) • ac α i := by
  have : ∑ j : Fin n, (if (j : ℕ) < i + 1 then x j else 0) • ac α j = ∑ j : Fin n, (if (j : ℕ) < i then x j else 0) • ac α j + x i • ac α i := by
    have h1 : ∀ j : Fin n, (if (j : ℕ) < i + 1 then x j else 0) • ac α j = (if (j : ℕ) < i then x j else 0) • ac α j + (if j = i then x i • ac α i else 0) := by
      intro j
      rcases lt_trichotomy (j : ℕ) (i : ℕ) with h | h | h
      · rw [if_pos (by omega), if_pos h, if_neg (fun h' => by subst h'; omega), add_zero]
      · have : j = i := Fin.ext h
        subst this; rw [if_pos (by omega), if_neg (by omega), if_pos rfl, zero_smul, zero_add]
      · rw [if_neg (by omega), if_neg (by omega), if_neg (fun h' => by subst h'; omega), add_zero]
    simp only [h1]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i]; simp
  rw [psum, this, smul_add, smul_smul, psum]; abel

theorem psum_zero (x : Fin n → ℂ) : psum α κ x 0 = ∑ i, x i • ac α i := by simp [psum]

theorem psum_all (x : Fin n → ℂ) : psum α κ x n = (κ ^ 2)⁻¹ • ∑ i, x i • ac α i := by
  have : ∀ i : Fin n, (i : ℕ) < n := fun i => i.2
  simp only [psum, this, if_true]; rw [sub_smul, one_smul]; abel

/-- the key computation -/
theorem Ang.key (hA : Ang h f u μ κ) (w : Fin n → ℂ) (i : Fin n) :
    2 * (ac α i ⬝ᵥ psum α κ (fun j => κ ^ f j * w j) i) = 2 * (κ ^ f i * w i) - κ ^ (f i - 1) * ∑ j, (h.A i j : ℂ) * w j := by
  have h1 : psum α κ (fun j => κ ^ f j * w j) i = ∑ j : Fin n, ((κ ^ f j * w j) * (if j < i then (κ ^ 2)⁻¹ else 1)) • ac α j := by
    rw [psum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, ← sub_smul]; congr 1
    by_cases hj : j < i
    · rw [if_pos hj, if_pos (by exact hj)]; ring
    · rw [if_neg hj, if_neg (by exact hj)]; ring
  rw [h1, dotProduct_sum, Finset.mul_sum, Finset.mul_sum]
  have h2 : ∀ j, 2 * (ac α i ⬝ᵥ ((κ ^ f j * w j) * (if j < i then (κ ^ 2)⁻¹ else 1)) • ac α j) =
      (if i = j then 2 * (κ ^ f i * w i) else 0) - κ ^ (f i - 1) * ((h.A i j : ℂ) * w j) := by
    intro j
    rw [dotProduct_smul, smul_eq_mul, ac_dot]
    have hg : (2 : ℂ) * ((⟪α i, α j⟫ : ℝ) : ℂ) = (if i = j then 2 else 0) - h.A i j := by
      have := h.gA i j
      have h3 := congrArg (fun r : ℝ => (r : ℂ)) this
      push_cast at h3; rw [h3]; split_ifs <;> simp
    by_cases hij : i = j
    · subst hij
      rw [h.A_self, if_pos rfl] at hg
      rw [if_pos rfl, if_neg (lt_irrefl _), h.A_self]
      push_cast at hg ⊢
      linear_combination (κ ^ f i * w i) * hg
    · rw [if_neg hij] at hg ⊢
      by_cases h0 : h.A i j = 0
      · rw [h0] at hg ⊢; push_cast at hg ⊢
        linear_combination (κ ^ f j * w j * (if j < i then (κ ^ 2)⁻¹ else 1)) * hg
      · have h4 : κ ^ f j * (if j < i then (κ ^ 2)⁻¹ else 1) = κ ^ (f i - 1) := by
          rcases lt_or_gt_of_ne hij with h5 | h5
          · rw [if_neg (not_lt.mpr h5.le), mul_one, hA.pot i j h5 h0]; congr 1; ring
          · have h6 : h.A j i ≠ 0 := by rwa [show h.A j i = h.A i j from congrFun (congrFun h.A_symm i) j]
            rw [if_pos h5, hA.pot j i h5 h6, ← zpow_natCast, ← _root_.zpow_neg, ← zpow_add₀ hA.k0]; congr 1; push_cast; ring
        linear_combination (κ ^ f j * w j * (if j < i then (κ ^ 2)⁻¹ else 1)) * hg - ((h.A i j : ℂ) * w j) * h4
  simp only [h2]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

/-- the coordinates of the eigenvector -/
noncomputable def xe (f : Fin n → ℤ) (u : Fin n → ℝ) (κ : ℂ) : Fin n → ℂ := fun j => κ ^ f j * (u j : ℂ)

noncomputable def ve (α : Basis (Fin n) ℝ (EV n)) (f : Fin n → ℤ) (u : Fin n → ℝ) (κ : ℂ) : Fin n → ℂ := ∑ i, xe f u κ i • ac α i

theorem Ang.dot (hA : Ang h f u μ κ) (i : Fin n) : 2 * (ac α i ⬝ᵥ psum α κ (xe f u κ) i) = (1 - (κ ^ 2)⁻¹) * xe f u κ i := by
  have h1 := hA.key (fun j => (u j : ℂ)) i
  have h2 : ∑ j, (h.A i j : ℂ) * (u j : ℂ) = μ * u i := by
    have := congrFun hA.eig i
    have h3 : ∑ j, h.A i j * u j = μ * u i := this
    rw [← Complex.ofReal_mul, ← h3]; push_cast; rfl
  rw [h2, ← hA.kap, zpow_sub_one₀ hA.k0] at h1
  change 2 * (ac α i ⬝ᵥ psum α κ (fun j => κ ^ f j * (u j : ℂ)) i) = _
  rw [h1]; simp only [xe]
  have := hA.k0
  field_simp; ring

theorem Ang.chain (hA : Ang h f u μ κ) (i : Fin n) : psum α κ (xe f u κ) (i + 1) = cmat (s i).1 *ᵥ psum α κ (xe f u κ) i := by
  rw [h.capply, hA.dot, psum_succ]

theorem Ang.k2 (hA : Ang h f u μ κ) : (1 - (κ ^ 2)⁻¹) ≠ 0 := by
  intro h0; apply hA.k1
  have := inv_eq_one.mp (sub_eq_zero.mp h0).symm; exact this

theorem Ang.xe_ne (hA : Ang h f u μ κ) (i : Fin n) : xe f u κ i ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ hA.k0) (by exact_mod_cast (hA.pos i).ne')

theorem Ang.ve_eig (hA : Ang h f u μ κ) : cmat (List.ofFn s).prod.1 *ᵥ ve α f u κ = κ ^ 2 • ve α f u κ := by
  have h1 := h.chain hA.chain n le_rfl
  rw [psum_zero, psum_all, pre_all, mulVec_smul] at h1
  have h2 := congrArg (fun z => κ ^ 2 • z) h1
  simp only [smul_smul] at h2
  rw [mul_inv_cancel₀ (pow_ne_zero 2 hA.k0), one_smul] at h2
  exact h2

theorem Ang.mult (hA : Ang h f u μ κ) {z : Fin n → ℂ} (hz : cmat (List.ofFn s).prod.1 *ᵥ z = κ ^ 2 • z) : ∃ a : ℂ, z = a • ve α f u κ := by
  obtain ⟨x, hx⟩ := ac_span α z
  -- the chain that starts at z
  let Z : ℕ → Fin n → ℂ := fun k => Nat.rec z (fun k y => if hk : k < n then cmat (s ⟨k, hk⟩).1 *ᵥ y else y) k
  have hZ : ∀ i : Fin n, Z (i + 1) = cmat (s i).1 *ᵥ Z i := fun i => by
    change (if hk : (i : ℕ) < n then cmat (s ⟨i, hk⟩).1 *ᵥ Z i else Z i) = _
    rw [dif_pos i.2]
  have h1 := h.chain hZ n le_rfl
  rw [pre_all] at h1
  have h2 : Z n = (κ ^ 2)⁻¹ • z := by
    have h3 : cmat (List.ofFn s).prod.1 *ᵥ Z n = cmat (List.ofFn s).prod.1 *ᵥ ((κ ^ 2)⁻¹ • z) := by
      rw [h1, mulVec_smul, hz, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hA.k0), one_smul]; rfl
    have h4 := congrArg (fun y => cmat ((List.ofFn s).prod⁻¹).1 *ᵥ y) h3
    simp only [mulVec_mulVec, ← cmat_mul, inv_mul_cancel, cmat_one, one_mulVec] at h4
    exact h4
  let y : Fin n → ℂ := fun i => 2 * (ac α i ⬝ᵥ Z i)
  have h3 : ∀ k ≤ n, Z k = z - ∑ i : Fin n, (if (i : ℕ) < k then y i else 0) • ac α i := by
    intro k hk
    induction k with
    | zero => simp [Z]
    | succ k ih =>
      have h4 := hZ ⟨k, hk⟩
      simp only at h4
      rw [h4, h.capply]
      have h5 : ∑ j : Fin n, (if (j : ℕ) < k + 1 then y j else 0) • ac α j = ∑ j : Fin n, (if (j : ℕ) < k then y j else 0) • ac α j + y ⟨k, hk⟩ • ac α ⟨k, hk⟩ := by
        have h1 : ∀ j : Fin n, (if (j : ℕ) < k + 1 then y j else 0) • ac α j = (if (j : ℕ) < k then y j else 0) • ac α j + (if j = ⟨k, hk⟩ then y ⟨k, hk⟩ • ac α ⟨k, hk⟩ else 0) := by
          intro j
          rcases lt_trichotomy (j : ℕ) k with h | h | h
          · rw [if_pos (by omega), if_pos h, if_neg (fun h' => by rw [h'] at h; simp at h), add_zero]
          · have : j = ⟨k, hk⟩ := Fin.ext h
            subst this; rw [if_pos (by simp), if_neg (by simp), if_pos rfl, zero_smul, zero_add]
          · rw [if_neg (by omega), if_neg (by omega), if_neg (fun h' => by rw [h'] at h; simp at h), add_zero]
        simp only [h1]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ]; simp
      rw [h5]
      rw [← _root_.sub_sub, ← ih (by omega)]
  have h4 : ∀ i, y i = (1 - (κ ^ 2)⁻¹) * x i := by
    have h5 := h3 n le_rfl
    have h6 : ∀ i : Fin n, (i : ℕ) < n := fun i => i.2
    simp only [h6, if_true] at h5
    have h7 : ∑ i, (y i - (1 - (κ ^ 2)⁻¹) * x i) • ac α i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      have h8 : ∑ i, ((1 - (κ ^ 2)⁻¹) * x i) • ac α i = (1 - (κ ^ 2)⁻¹) • z := by rw [hx, Finset.smul_sum]; simp only [smul_smul]
      have h9 : ∑ i, y i • ac α i = z - Z n := by rw [h5]; abel
      rw [h8, h9, h2, sub_smul, one_smul]; abel
    intro i
    exact sub_eq_zero.mp (congrFun (ac_li α h7) i)
  have h5 : ∀ i : Fin n, Z i = psum α κ x i := by
    intro i
    rw [h3 i i.2.le, psum, ← hx, Finset.smul_sum]; congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, h4]; congr 1; split_ifs <;> ring
  let w : Fin n → ℂ := fun i => κ ^ (-f i) * x i
  have hxw : x = fun j => κ ^ f j * w j := by
    funext j; simp only [w]; rw [← mul_assoc, ← zpow_add₀ hA.k0, add_neg_cancel, zpow_zero, one_mul]
  have h6 : ∀ i, ∑ j, (h.A i j : ℂ) * w j = μ * w i := by
    intro i
    have h7 := hA.key w i
    rw [← hxw, ← h5 i] at h7
    have h8 : 2 * (ac α i ⬝ᵥ Z i) = (1 - (κ ^ 2)⁻¹) * x i := h4 i
    rw [h8, congrFun hxw i, zpow_sub_one₀ hA.k0] at h7
    have h9 := zpow_ne_zero (f i) hA.k0
    have h10 := hA.k0
    rw [← hA.kap]
    have h11 : κ ^ f i * κ⁻¹ * ∑ j, (h.A i j : ℂ) * w j = κ ^ f i * κ⁻¹ * ((κ + κ⁻¹) * w i) := by
      have e : κ ^ f i * κ⁻¹ * ((κ + κ⁻¹) * w i) = 2 * (κ ^ f i * w i) - (1 - (κ ^ 2)⁻¹) * (κ ^ f i * w i) := by field_simp; ring
      rw [e]; linear_combination h7
    exact mul_left_cancel₀ (mul_ne_zero h9 (inv_ne_zero h10)) h11
  obtain ⟨t1, ht1⟩ := hA.simp (re' w) (funext fun i => by
    have := congrArg Complex.re (h6 i); simpa [re', mulVec, dotProduct] using this)
  obtain ⟨t2, ht2⟩ := hA.simp (im' w) (funext fun i => by
    have := congrArg Complex.im (h6 i); simpa [im', mulVec, dotProduct] using this)
  refine ⟨t1 + Complex.I * t2, ?_⟩
  rw [hx, ve, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul]; congr 1
  have h7 : w i = (t1 + Complex.I * t2) * u i := by
    have := congrFun (re_im w) i
    rw [this, ht1, ht2]; simp [cr]; ring
  rw [congrFun hxw i, h7, xe]; ring

end NCL

end

section

set_option linter.unusedSectionVars false

open Module NCCount Matrix

open scoped RealInnerProductSpace

namespace NCL

variable {n : ℕ} {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} {α : Basis (Fin n) ℝ (EV n)} {s : Fin n → W}

theorem switch {P : ℕ → Prop} {a b : ℕ} (hab : a ≤ b) (ha : P a) (hb : ¬ P b) : ∃ k, a ≤ k ∧ k < b ∧ P k ∧ ¬ P (k + 1) := by
  by_contra hc
  push Not at hc
  have : ∀ m, a ≤ m → m ≤ b → P m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact fun _ => ha
    | succ m hm ih => exact fun h => hc m hm (by omega) (ih (by omega))
  exact hb (this b hab le_rfl)

def Pos (α : Basis (Fin n) ℝ (EV n)) (β : EV n) : Prop := ∀ i, 0 ≤ α.repr β i

theorem Sys.Rt_mul (h : Sys W α s) (g : W) {β : EV n} (hβ : β ∈ h.Rt) : g.1 β ∈ h.Rt := by
  obtain ⟨w, i, rfl⟩ := hβ; exact ⟨g * w, i, rfl⟩

theorem Sys.Rt_norm (h : Sys W α s) {β : EV n} (hβ : β ∈ h.Rt) : ‖β‖ = 1 := by
  obtain ⟨w, i, rfl⟩ := hβ; rw [LinearIsometryEquiv.norm_map, h.unit]

theorem Sys.Rt_ne (h : Sys W α s) {β : EV n} (hβ : β ∈ h.Rt) : β ≠ 0 := fun h0 => by
  have := h.Rt_norm hβ; rw [h0, norm_zero] at this; norm_num at this

theorem Sys.not_pos (h : Sys W α s) {β : EV n} (hβ : β ∈ h.Rt) : ¬ Pos α β ↔ ∀ i, α.repr β i ≤ 0 := by
  constructor
  · intro h1; exact (h.pos_or_neg hβ).resolve_left h1
  · intro h1 h2
    exact h.Rt_ne hβ (α.repr.map_eq_zero_iff.mp (Finsupp.ext fun i => le_antisymm (h1 i) (h2 i)))

theorem Sys.Rt_neg (h : Sys W α s) {β : EV n} (hβ : β ∈ h.Rt) : -β ∈ h.Rt := by
  obtain ⟨w, i, rfl⟩ := hβ
  refine ⟨w * s i, i, ?_⟩
  change w.1 ((s i).1 (α i)) = _
  rw [h.apply, real_inner_self_eq_norm_sq, h.unit, ← map_neg]; congr 1
  rw [show (2 * (1 : ℝ) ^ 2) = 2 by norm_num, two_smul]; abel

theorem pow_apply (g : W) (k : ℕ) (x : EV n) : (g ^ (k + 1)).1 x = g.1 ((g ^ k).1 x) := by rw [_root_.pow_succ']; rfl

theorem Sys.nofix (h : Sys W α s) (x : EV n) (hx : (List.ofFn s).prod.1 x = x) : x = 0 := by
  have h1 := refl_fix α α.linearIndependent s h.refl x hx
  refine InnerProductSpace.ext_inner_left_basis (𝕜 := ℝ) α fun i => ?_
  rw [h1 i, inner_zero_right]

/-- each root has a translate by a power of `c` in the list of the `n` roots `s_0 ... s_(i-1) α_i` -/
theorem Sys.orbit [Finite W] (h : Sys W α s) {β : EV n} (hβ : β ∈ h.Rt) :
    ∃ (i : Fin n) (k : ℕ), k < orderOf (List.ofFn s).prod ∧ ((List.ofFn s).prod ^ k).1 β = (pre s i).1 (α i) := by
  set c := (List.ofFn s).prod with hc
  have ho : 0 < orderOf c := orderOf_pos c
  let B : ℕ → EV n := fun k => (c ^ k).1 β
  have hB : ∀ k, B k ∈ h.Rt := fun k => h.Rt_mul _ hβ
  have hper : ∀ k, B (k + orderOf c) = B k := fun k => by simp only [B]; rw [pow_add, pow_orderOf_eq_one, mul_one]
  have hsum : ∑ k ∈ Finset.range (orderOf c), B k = 0 := by
    apply h.nofix
    have e1 : c.1 (∑ k ∈ Finset.range (orderOf c), B k) = ∑ k ∈ Finset.range (orderOf c), B (k + 1) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun k _ => (pow_apply c k β).symm
    rw [← hc, e1]
    have e2 := Finset.sum_range_succ B (orderOf c)
    rw [Finset.sum_range_succ'] at e2
    have e3 := hper 0
    rw [zero_add] at e3
    rw [e3] at e2; exact add_right_cancel e2
  have hcoord : ∀ i, ∑ k ∈ Finset.range (orderOf c), α.repr (B k) i = 0 := fun i => by
    have := congrArg (fun x => α.repr x i) hsum
    simpa using this
  have hneg : ∃ k0, ¬ Pos α (B k0) := by
    by_contra hcon; push Not at hcon
    refine h.Rt_ne (hB 0) (α.repr.map_eq_zero_iff.mp (Finsupp.ext fun i => ?_))
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hcon k i).mp (hcoord i) 0 (Finset.mem_range.mpr ho)
  have hpos : ∃ k1, Pos α (B k1) := by
    by_contra hcon; push Not at hcon
    refine h.Rt_ne (hB 0) (α.repr.map_eq_zero_iff.mp (Finsupp.ext fun i => ?_))
    exact (Finset.sum_eq_zero_iff_of_nonpos fun k _ => (h.not_pos (hB k)).mp (hcon k) i).mp (hcoord i) 0 (Finset.mem_range.mpr ho)
  obtain ⟨k0, hk0⟩ := hneg
  obtain ⟨k1, hk1⟩ := hpos
  have hk1' : Pos α (B (k1 + orderOf c * k0)) := by
    have : ∀ m, B (k1 + orderOf c * m) = B k1 := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [mul_add, mul_one, ← add_assoc, hper, ih]
    rw [this]; exact hk1
  obtain ⟨k, -, -, h1, h2⟩ := switch (P := fun k => ¬ Pos α (B k)) (a := k0) (b := k1 + orderOf c * k0) (by nlinarith) hk0 (not_not.mpr hk1')
  rw [not_not] at h2
  -- the switch in the word
  let Z : ℕ → EV n := fun j => ((pre s j)⁻¹).1 (B (k + 1))
  have hZ : ∀ j, Z j ∈ h.Rt := fun j => h.Rt_mul _ (hB _)
  have hZ0 : Z 0 = B (k + 1) := by simp only [Z, pre_zero, inv_one]; rfl
  have hZn : Z n = B k := by
    simp only [Z, pre_all, B]; rw [pow_apply]
    exact c.1.symm_apply_apply _
  obtain ⟨i, -, hi, h3, h4⟩ := switch (P := fun j => Pos α (Z j)) (a := 0) (b := n) (Nat.zero_le _) (hZ0 ▸ h2) (hZn ▸ h1)
  have h5 : Z (i + 1) = (s ⟨i, hi⟩).1 (Z i) := by
    have e := pre_succ (s := s) ⟨i, hi⟩
    simp only at e
    simp only [Z]; rw [e, _root_.mul_inv_rev, inv_eq_of_mul_eq_one_left (h.sq _)]; rfl
  have h6 : Z i = α ⟨i, hi⟩ := by
    have h7 := (h.not_pos (hZ (i + 1))).mp h4
    rw [h5, h.apply] at h7
    have h8 : ∀ j, j ≠ ⟨i, hi⟩ → α.repr (Z i) j = 0 := fun j hj => by
      have := h7 j
      rw [map_sub, map_smul, Basis.repr_self] at this
      simp [Finsupp.single_apply, Ne.symm hj] at this
      exact le_antisymm this (h3 j)
    have h9 : Z i = α.repr (Z i) ⟨i, hi⟩ • α ⟨i, hi⟩ := by
      conv_lhs => rw [← α.sum_repr (Z i)]
      exact Finset.sum_eq_single _ (fun j _ hj => by rw [h8 j hj, zero_smul]) (by simp)
    have h10 := h.Rt_norm (hZ i)
    rw [h9, norm_smul, h.unit, mul_one, Real.norm_eq_abs, abs_of_nonneg (h3 _)] at h10
    rw [h9, h10, one_smul]
  refine ⟨⟨i, hi⟩, (k + 1) % orderOf c, Nat.mod_lt _ ho, ?_⟩
  rw [pow_mod_orderOf, ← h6]
  exact ((pre s i).1.apply_symm_apply _).symm

/-- the number of roots is at most `n h` -/
theorem Sys.Rt_card [Finite W] (h : Sys W α s) : h.Rt.Finite ∧ h.Rt.ncard ≤ n * orderOf (List.ofFn s).prod := by
  classical
  let F : Fin n × Fin (orderOf (List.ofFn s).prod) → EV n := fun x => (((List.ofFn s).prod ^ (x.2 : ℕ))⁻¹).1 ((pre s x.1).1 (α x.1))
  have h1 : h.Rt ⊆ Set.range F := by
    intro β hβ
    obtain ⟨i, k, hk, he⟩ := h.orbit hβ
    refine ⟨(i, ⟨k, hk⟩), ?_⟩
    simp only [F]; rw [← he]
    exact ((List.ofFn s).prod ^ k).1.symm_apply_apply β
  have h2 := Set.finite_range F
  refine ⟨h2.subset h1, (Set.ncard_le_ncard h1 h2).trans ?_⟩
  rw [← Set.image_univ]
  refine (Set.ncard_image_le (Set.finite_univ)).trans ?_
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

theorem crefl {g : EV n ≃ₗᵢ[ℝ] EV n} {β : EV n} (hg : IsReflIn β g) (hβ : ‖β‖ = 1) (z : Fin n → ℂ) : cmat g *ᵥ z = z - (2 * (cr β.ofLp ⬝ᵥ z)) • cr β.ofLp := by
  have h1 : ∀ x : Fin n → ℝ, cmat g *ᵥ cr x = cr x - (2 * (cr β.ofLp ⬝ᵥ cr x)) • cr β.ofLp := by
    intro x
    have h2 := hg.2 (WithLp.toLp 2 x)
    rw [real_inner_self_eq_norm_sq, hβ] at h2
    rw [cmat_cr, mat_mulVec, h2, cr_dot, inner_dot]
    funext j; simp [cr]
  conv_lhs => rw [re_im z]
  rw [mulVec_add, mulVec_smul, h1, h1]
  conv_rhs => rw [re_im z]
  rw [dotProduct_add, dotProduct_smul, smul_sub, smul_smul, mul_add, add_smul, smul_eq_mul]
  have : ∀ (a b c d : Fin n → ℂ), a - c + (b - d) = a + b - (c + d) := fun a b c d => by abel
  rw [this]; congr 3; ring

variable {h : Sys W α s} {f : Fin n → ℤ} {u : Fin n → ℝ} {μ : ℝ} {κ : ℂ}

theorem Ang.pow (hA : Ang h f u μ κ) (k : ℕ) : cmat ((List.ofFn s).prod ^ k).1 *ᵥ ve α f u κ = (κ ^ 2) ^ k • ve α f u κ := by
  induction k with
  | zero => rw [pow_zero, pow_zero, cmat_one, one_mulVec, one_smul]
  | succ k ih => rw [_root_.pow_succ', cmat_mul, ← mulVec_mulVec, ih, mulVec_smul, hA.ve_eig, smul_smul, ← _root_.pow_succ]

/-- the eigenvector is on no root hyperplane -/
theorem Ang.reg [Finite W] (hA : Ang h f u μ κ) {β : EV n} (hβ : β ∈ h.Rt) : cr β.ofLp ⬝ᵥ ve α f u κ ≠ 0 := by
  intro h0
  obtain ⟨i, k, -, hk⟩ := h.orbit hβ
  have h1 : cr ((pre s i).1 (α i)).ofLp ⬝ᵥ ve α f u κ ≠ 0 := by
    have h2 := h.chain hA.chain i i.2.le
    rw [psum_zero] at h2
    change _ = ve α f u κ at h2
    rw [← h2, ← cmat_real, cmat_dot]
    intro h3
    have h4 := hA.dot i
    rw [show cr (α i).ofLp = ac α i from rfl] at h3
    rw [h3, mul_zero] at h4
    exact mul_ne_zero hA.k2 (hA.xe_ne i) h4.symm
  apply h1
  have h5 := cmat_dot ((List.ofFn s).prod ^ k) (cr β.ofLp) (ve α f u κ)
  rw [h0, cmat_real, hk, hA.pow, dotProduct_smul, smul_eq_mul] at h5
  exact (mul_eq_zero.mp h5).resolve_left (pow_ne_zero _ (pow_ne_zero 2 hA.k0))

/-- the eigenvector is regular -/
theorem Ang.free [Finite W] (hA : Ang h f u μ κ) (g : W) (hg : cmat g.1 *ᵥ ve α f u κ = ve α f u κ) : g = 1 := by
  have h1 := h.stein _ g hg
  have h2 : {t : W | cmat t.1 *ᵥ ve α f u κ = ve α f u κ ∧ ∃ β ∈ h.Rt, IsReflIn β t.1} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro t ⟨h3, β, hβ, ht⟩
    rw [crefl ht (h.Rt_norm hβ), sub_eq_self, smul_eq_zero] at h3
    rcases h3 with h3 | h3
    · exact hA.reg hβ ((mul_eq_zero.mp h3).resolve_left two_ne_zero)
    · have : β.ofLp = 0 := cr_inj (h3.trans (by funext i; simp [cr]))
      exact h.Rt_ne hβ (WithLp.ofLp_injective 2 this)
  rw [h2, Subgroup.closure_empty] at h1
  exact Subgroup.mem_bot.mp h1

theorem Ang.ve_ne (hA : Ang h f u μ κ) (hn : 0 < n) : ve α f u κ ≠ 0 := fun h0 => hA.xe_ne ⟨0, hn⟩ (congrFun (ac_li α h0) ⟨0, hn⟩)

theorem Ang.prim [Finite W] (hA : Ang h f u μ κ) (hn : 0 < n) : IsPrimitiveRoot (κ ^ 2) (orderOf (List.ofFn s).prod) := by
  constructor
  · have h1 := hA.pow (orderOf (List.ofFn s).prod)
    rw [pow_orderOf_eq_one, cmat_one, one_mulVec] at h1
    have h2 : ((κ ^ 2) ^ orderOf (List.ofFn s).prod - 1) • ve α f u κ = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right (hA.ve_ne hn))
  · intro l hl
    exact orderOf_dvd_of_pow_eq_one (hA.free _ (by rw [hA.pow, hl, one_smul]))

/-- the angle, when the first vertices are the sources -/
theorem Ang.angle [Finite W] (hA : Ang h f u μ κ) (hn : 0 < n) (hf : ∀ i, f i = 0 ∨ f i = 1) {φ : ℝ} (hκ : κ = Complex.exp (φ * Complex.I)) (h0 : 0 < φ) (h1 : φ ≤ Real.pi / 2) :
    φ = Real.pi / orderOf (List.ofFn s).prod := by
  set c := (List.ofFn s).prod with hc
  have hpi := Real.pi_pos
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have ho : 0 < orderOf c := orderOf_pos c
  have hsym : ∀ i j, h.A i j = h.A j i := fun i j => congrFun (congrFun h.A_symm j) i
  have hku : ∀ i, κ * ∑ j, (h.A i j : ℂ) * (u j : ℂ) = (κ ^ 2 + 1) * u i := by
    intro i
    have h3 : ∑ j, h.A i j * u j = μ * u i := congrFun hA.eig i
    have : ∑ j, (h.A i j : ℂ) * (u j : ℂ) = μ * u i := by rw [← Complex.ofReal_mul, ← h3]; push_cast; rfl
    rw [this, ← hA.kap]; have := hA.k0; field_simp
  -- pairing with the simple roots
  have hp : ∀ i, 2 * (ac α i ⬝ᵥ ve α f u κ) = 2 * xe f u κ i - ∑ j, (h.A i j : ℂ) * xe f u κ j := by
    intro i
    rw [ve, dotProduct_sum, Finset.mul_sum]
    have : ∀ j, 2 * (ac α i ⬝ᵥ xe f u κ j • ac α j) = (if i = j then 2 * xe f u κ i else 0) - (h.A i j : ℂ) * xe f u κ j := by
      intro j
      rw [dotProduct_smul, smul_eq_mul, ac_dot]
      have hg : (2 : ℂ) * ((⟪α i, α j⟫ : ℝ) : ℂ) = (if i = j then 2 else 0) - h.A i j := by
        have h3 := congrArg (fun r : ℝ => (r : ℂ)) (h.gA i j)
        push_cast at h3; rw [h3]; split_ifs <;> simp
      calc _ = xe f u κ j * (2 * ((⟪α i, α j⟫ : ℝ) : ℂ)) := by ring
        _ = _ := by rw [hg]; split_ifs with h' <;> [(subst h'; ring); ring]
    simp only [this]; rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  have hp1 : ∀ i, f i = 1 → 2 * (ac α i ⬝ᵥ ve α f u κ) * κ = (κ ^ 2 - 1) * u i := by
    intro i hi
    have h2 : ∑ j, (h.A i j : ℂ) * xe f u κ j = ∑ j, (h.A i j : ℂ) * (u j : ℂ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : h.A i j = 0
      · rw [hj]; simp
      · have : f j = 0 := by
          rcases lt_trichotomy i j with h' | h' | h'
          · have := hA.pot i j h' hj; omega
          · subst h'; exact absurd (h.A_self i) hj
          · have := hA.pot j i h' (by rwa [hsym]); rcases hf j with h | h <;> omega
        rw [xe, this, zpow_zero, one_mul]
    rw [hp, h2, sub_mul, mul_comm _ κ, mul_comm _ κ, hku, xe, hi, zpow_one]; ring
  have hp0 : ∀ i, f i = 0 → 2 * (ac α i ⬝ᵥ ve α f u κ) = -(κ ^ 2 - 1) * u i := by
    intro i hi
    have h2 : ∑ j, (h.A i j : ℂ) * xe f u κ j = κ * ∑ j, (h.A i j : ℂ) * (u j : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : h.A i j = 0
      · rw [hj]; simp
      · have : f j = 1 := by
          rcases lt_trichotomy i j with h' | h' | h'
          · have := hA.pot i j h' hj; rcases hf j with h | h <;> omega
          · subst h'; exact absurd (h.A_self i) hj
          · have := hA.pot j i h' (by rwa [hsym]); omega
        rw [xe, this, zpow_one]; ring
    rw [hp, h2, hku, xe, hi, zpow_zero]; ring
  -- pairing with every root
  have hroot : ∀ β ∈ h.Rt, ∃ P Q : ℝ, 0 ≤ P * Q ∧ 2 * (cr β.ofLp ⬝ᵥ ve α f u κ) * κ = (κ ^ 2 - 1) * (P - κ * Q) := by
    intro β hβ
    let b : Fin n → ℝ := fun i => α.repr β i
    have hb : cr β.ofLp = ∑ i, (b i : ℂ) • ac α i := by
      have h2 := α.sum_repr β
      funext j
      have h3 := congrArg (fun v : EV n => v j) h2
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h3
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ac, cr]
      rw [← h3]; push_cast; rfl
    refine ⟨∑ i, if f i = 1 then b i * u i else 0, ∑ i, if f i = 1 then 0 else b i * u i, ?_, ?_⟩
    · rcases h.pos_or_neg hβ with h2 | h2
      · exact mul_nonneg (Finset.sum_nonneg fun i _ => by split_ifs; exacts [mul_nonneg (h2 i) (hA.pos i).le, le_rfl])
          (Finset.sum_nonneg fun i _ => by split_ifs; exacts [le_rfl, mul_nonneg (h2 i) (hA.pos i).le])
      · exact mul_nonneg_of_nonpos_of_nonpos (Finset.sum_nonpos fun i _ => by split_ifs; exacts [mul_nonpos_of_nonpos_of_nonneg (h2 i) (hA.pos i).le, le_rfl])
          (Finset.sum_nonpos fun i _ => by split_ifs; exacts [le_rfl, mul_nonpos_of_nonpos_of_nonneg (h2 i) (hA.pos i).le])
    · rw [hb, sum_dotProduct, Finset.mul_sum, Finset.sum_mul]
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_dotProduct, smul_eq_mul]
      rcases hf i with h2 | h2
      · rw [if_neg (by omega), if_neg (by omega)]; push_cast
        linear_combination (b i * κ) * hp0 i h2
      · rw [if_pos h2, if_pos h2]; push_cast
        linear_combination (b i : ℂ) * hp1 i h2
  -- the sign condition
  have hk2 : κ ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hA.k1
  have hprim := hA.prim hn
  rw [← hc] at hprim
  have im_exp : ∀ x : ℝ, (Complex.exp (x * Complex.I)).im = Real.sin x := fun x => Complex.exp_ofReal_mul_I_im x
  have key : ∀ ψ : ℝ, Complex.exp (ψ * Complex.I) ^ orderOf c = 1 → 0 ≤ Real.sin ψ * Real.sin (ψ + φ) := by
    -- solve for the two real numbers
    have sol : ∀ (P Q : ℝ) (v x : ℝ), 0 < v → 0 ≤ P * Q → (P : ℂ) - κ * Q = Complex.exp (x * Complex.I) * v → 0 ≤ Real.sin x * Real.sin (x - φ) := by
      intro P Q v x hv hPQ he
      have e1 : -(Real.sin φ * Q) = Real.sin x * v := by
        have := congrArg Complex.im he
        rw [Complex.sub_im, Complex.ofReal_im, Complex.im_mul_ofReal, Complex.im_mul_ofReal, hκ, im_exp, im_exp] at this; linarith
      have e2 : -(Real.sin φ * P) = Real.sin (x - φ) * v := by
        have h3 : Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) * P - Q = Complex.exp (((x - φ : ℝ) : ℂ) * Complex.I) * v := by
          have h4 : Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) * κ = 1 := by rw [hκ, ← Complex.exp_add]; simp
          have h5 : Complex.exp (((x - φ : ℝ) : ℂ) * Complex.I) = Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) * Complex.exp (x * Complex.I) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [h5, mul_assoc, ← he]; linear_combination (Q : ℂ) * h4
        have := congrArg Complex.im h3
        rw [Complex.sub_im, Complex.ofReal_im, Complex.im_mul_ofReal, Complex.im_mul_ofReal, im_exp, im_exp, Real.sin_neg] at this; linarith
      have e3 : (Real.sin x * Real.sin (x - φ)) * (v * v) = (Real.sin φ * Real.sin φ) * (P * Q) := by
        calc _ = (Real.sin x * v) * (Real.sin (x - φ) * v) := by ring
          _ = _ := by rw [← e1, ← e2]; ring
      have e4 : 0 ≤ (Real.sin x * Real.sin (x - φ)) * (v * v) := by rw [e3]; positivity
      by_contra hcon
      push Not at hcon
      nlinarith [mul_pos hv hv]
    haveI : NeZero (orderOf c) := ⟨ho.ne'⟩
    let i0 : Fin n := ⟨0, hn⟩
    have hstep : ∀ ψ : ℝ, Complex.exp (ψ * Complex.I) ^ orderOf c = 1 → ∃ P Q : ℝ, 0 ≤ P * Q ∧
        2 * (Complex.exp (((-ψ : ℝ) : ℂ) * Complex.I) * (ac α i0 ⬝ᵥ ve α f u κ)) * κ = (κ ^ 2 - 1) * (P - κ * Q) := by
      intro ψ hψ
      obtain ⟨k, hk, hkψ⟩ := hprim.eq_pow_of_pow_eq_one hψ
      have h5 := cmat_dot (c ^ k) (cr (α i0).ofLp) (ve α f u κ)
      rw [cmat_real, hA.pow, dotProduct_smul, smul_eq_mul, hkψ] at h5
      have hinv : (Complex.exp (ψ * Complex.I))⁻¹ = Complex.exp (((-ψ : ℝ) : ℂ) * Complex.I) := by rw [← Complex.exp_neg]; congr 1; push_cast; ring
      have h6 : cr ((c ^ k).1 (α i0)).ofLp ⬝ᵥ ve α f u κ = Complex.exp (((-ψ : ℝ) : ℂ) * Complex.I) * (ac α i0 ⬝ᵥ ve α f u κ) := by
        rw [show ac α i0 = cr (α i0).ofLp from rfl, ← h5, ← hinv, ← mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul]
      obtain ⟨P, Q, hPQ, he⟩ := hroot ((c ^ k).1 (α i0)) (h.Rt_mul _ ⟨1, i0, rfl⟩)
      rw [h6] at he
      exact ⟨P, Q, hPQ, he⟩
    rcases hf i0 with h2 | h2
    · intro ψ hψ
      have hψ' : Complex.exp (((-ψ : ℝ) : ℂ) * Complex.I) ^ orderOf c = 1 := by
        rw [show ((-ψ : ℝ) : ℂ) * Complex.I = -(ψ * Complex.I) by push_cast; ring, Complex.exp_neg, inv_pow, hψ, inv_one]
      obtain ⟨P, Q, hPQ, he⟩ := hstep (-ψ) hψ'
      rw [neg_neg] at he
      have h3 : (P : ℂ) - κ * Q = Complex.exp (((ψ + φ + Real.pi : ℝ) : ℂ) * Complex.I) * u i0 := by
        have h4 : Complex.exp (((ψ + φ + Real.pi : ℝ) : ℂ) * Complex.I) = -(Complex.exp (ψ * Complex.I) * κ) := by
          rw [hκ, ← Complex.exp_add, ← neg_one_mul, ← Complex.exp_pi_mul_I, ← Complex.exp_add]; congr 1; push_cast; ring
        apply mul_left_cancel₀ hk2
        rw [← he, h4]
        linear_combination (Complex.exp (ψ * Complex.I) * κ) * hp0 i0 h2
      have h5 := sol P Q (u i0) _ (hA.pos i0) hPQ h3
      rw [Real.sin_add_pi, show ψ + φ + Real.pi - φ = ψ + Real.pi by ring, Real.sin_add_pi] at h5; linarith
    · intro ψ hψ
      obtain ⟨P, Q, hPQ, he⟩ := hstep ψ hψ
      have h3 : (P : ℂ) - κ * Q = Complex.exp (((-ψ : ℝ) : ℂ) * Complex.I) * u i0 := by
        apply mul_left_cancel₀ hk2
        rw [← he]
        linear_combination (Complex.exp (((-ψ : ℝ) : ℂ) * Complex.I)) * hp1 i0 h2
      have h5 := sol P Q (u i0) _ (hA.pos i0) hPQ h3
      rw [Real.sin_neg, show -ψ - φ = -(ψ + φ) by ring, Real.sin_neg] at h5; linarith
  -- arithmetic of the angle
  have hoR : (0 : ℝ) < orderOf c := by exact_mod_cast ho
  have hk2e : ∀ m : ℕ, (κ ^ 2) ^ m = Complex.exp (((2 * m * φ : ℝ) : ℂ) * Complex.I) := fun m => by
    rw [hκ, ← pow_mul, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  obtain ⟨a, ha⟩ := Complex.exp_eq_one_iff.mp ((hk2e _).symm.trans hprim.pow_eq_one)
  have ha' : orderOf c * φ = a * Real.pi := by
    have := congrArg Complex.im ha
    simp at this; linarith
  have ha0 : 0 < a := by
    have : (0 : ℝ) < a := by
      by_contra hcon; push Not at hcon
      nlinarith [mul_pos hoR h0]
    exact_mod_cast this
  have h2a : 2 * a ≤ orderOf c := by
    have : (2 * a : ℝ) ≤ orderOf c := by
      by_contra hcon; push Not at hcon
      nlinarith
    exact_mod_cast this
  have hφ : φ = a * (Real.pi / orderOf c) := by field_simp; linarith
  set δ := Real.pi / orderOf c with hδ
  have hδ0 : 0 < δ := by positivity
  have hδh : orderOf c * δ = Real.pi := by rw [hδ]; field_simp
  have hroot1 : ∀ m : ℤ, Complex.exp (((2 * m * δ : ℝ) : ℂ) * Complex.I) ^ orderOf c = 1 := fun m => by
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨m, ?_⟩
    have h3 : ((orderOf c : ℝ) : ℂ) * (δ : ℂ) = Real.pi := by rw [← Complex.ofReal_mul, hδh]
    push_cast at h3 ⊢
    linear_combination (2 * m * Complex.I) * h3
  have haδ : a * δ ≤ Real.pi / 2 := by rw [← hφ]; exact h1
  rcases lt_trichotomy a 2 with h3 | h3 | h3
  · have : a = 1 := by omega
    rw [hφ, this]; simp
  · exfalso
    subst h3
    -- the order is odd
    have hodd : ¬ 2 ∣ orderOf c := by
      rintro ⟨m, hm⟩
      have h4 := hprim.dvd_of_pow_eq_one m (by
        rw [hk2e, Complex.exp_eq_one_iff]
        refine ⟨1, ?_⟩
        have h5 : 2 * (m : ℝ) * φ = 2 * Real.pi := by
          have : (orderOf c : ℝ) = 2 * m := by rw [hm]; push_cast; ring
          rw [this] at ha'; push_cast at ha'; linarith
        rw [h5]; push_cast; ring)
      have := Nat.le_of_dvd (by omega) h4
      omega
    obtain ⟨m, hm⟩ : ∃ m, orderOf c = 2 * m + 1 := ⟨orderOf c / 2, by omega⟩
    have h4 := key (2 * (m : ℤ) * δ) (by exact_mod_cast hroot1 m)
    have h5 : 2 * ((m : ℤ) : ℝ) * δ = Real.pi - δ := by
      rw [← hδh, hm]; push_cast; ring
    push_cast at h4 h5 hφ
    rw [h5, Real.sin_pi_sub, hφ, show Real.pi - δ + 2 * δ = δ + Real.pi by ring, Real.sin_add_pi] at h4
    have h6 : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by push_cast at haδ; nlinarith)
    nlinarith
  · exfalso
    have h4 := key (2 * ((-1 : ℤ) : ℝ) * δ) (hroot1 (-1))
    have h3' : (3 : ℝ) ≤ a := by exact_mod_cast h3
    rw [hφ, show 2 * ((-1 : ℤ) : ℝ) * δ = -(2 * δ) by push_cast; ring, Real.sin_neg, show -(2 * δ) + a * δ = (a - 2) * δ by ring] at h4
    have h5 : 0 < Real.sin (2 * δ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by nlinarith)
    have h6 : 0 < Real.sin ((a - 2) * δ) := Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
    nlinarith [mul_pos h5 h6]

end NCL

end

section

set_option linter.unusedSectionVars false

open Module NCCount Matrix

open scoped RealInnerProductSpace

namespace NCL

variable {n : ℕ} {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} {α : Basis (Fin n) ℝ (EV n)} {s : Fin n → W}

theorem Sys.perm (h : Sys W α s) (π : Equiv.Perm (Fin n)) : Sys W (α.reindex π.symm) (fun i => s (π i)) := by
  refine ⟨fun i => by simpa using h.unit _, fun i => by simpa using h.refl _, fun i j hij => ?_, ?_⟩
  · simpa using h.gram (π i) (π j) (fun h' => hij (π.injective h'))
  · rw [show (fun i => s (π i)) = s ∘ π from rfl, π.surjective.range_comp]; exact h.gen

theorem Sys.perm_A (h : Sys W α s) (π : Equiv.Perm (Fin n)) (i j : Fin n) : (h.perm π).A i j = h.A (π i) (π j) := by
  simp [Sys.A, π.injective.eq_iff]

/-- Coxeter element: the eigenvector for `exp (2 pi i / h)` is regular and unique; at most `n h` roots -/
theorem Sys.zeta [Finite W] (h : Sys W α s) (hW : IsFinIrrRefl W) : ∃ v : Fin n → ℂ,
    v ≠ 0 ∧ cmat (List.ofFn s).prod.1 *ᵥ v = Complex.exp (2 * Real.pi * Complex.I / orderOf (List.ofFn s).prod) • v ∧
    (∀ g : W, cmat g.1 *ᵥ v = v → g = 1) ∧
    ∀ x, cmat (List.ofFn s).prod.1 *ᵥ x = Complex.exp (2 * Real.pi * Complex.I / orderOf (List.ofFn s).prod) • x → ∃ a : ℂ, x = a • v := by
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    haveI := hW.nontriv
    exact (not_nontrivial_iff_subsingleton.mpr inferInstance) this
  obtain ⟨u, μ, hu, he, hs⟩ := pf hn h.A_symm h.A_nonneg (h.A_irr hW)
  obtain ⟨f, hf⟩ := h.pot Finset.univ
  have i0 : Fin n := ⟨0, hn⟩
  have hμ0 : 0 ≤ μ := by
    have h1 : ∑ j, h.A i0 j * u j = μ * u i0 := congrFun he i0
    have h2 : 0 ≤ ∑ j, h.A i0 j * u j := Finset.sum_nonneg fun j _ => mul_nonneg (h.A_nonneg _ _) (hu j).le
    rw [h1] at h2
    exact nonneg_of_mul_nonneg_left h2 (hu i0)
  have huu : 0 < u ⬝ᵥ u := Finset.sum_pos (fun i _ => mul_pos (hu i) (hu i)) ⟨i0, Finset.mem_univ _⟩
  have hμ2 : μ < 2 := by
    have h1 := h.quad u
    rw [he, dotProduct_smul, smul_eq_mul] at h1
    have h2 : 0 < ‖∑ i, u i • α i‖ ^ 2 := by
      have : ∑ i, u i • α i ≠ 0 := fun h0 => (hu i0).ne' (Fintype.linearIndependent_iff.mp α.linearIndependent u h0 i0)
      have := norm_pos_iff.mpr this
      positivity
    nlinarith
  set φ := Real.arccos (μ / 2) with hφ
  have hcos : Real.cos φ = μ / 2 := Real.cos_arccos (by linarith) (by linarith)
  have h0 : 0 < φ := Real.arccos_pos.mpr (by linarith)
  have h1 : φ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr (by linarith)
  set κ := Complex.exp (φ * Complex.I) with hκ
  have k0 : κ ≠ 0 := Complex.exp_ne_zero _
  have kk : κ + κ⁻¹ = μ := by
    have h2 := Complex.two_cos (φ : ℂ)
    rw [hκ, ← Complex.exp_neg, ← neg_mul, ← h2, ← Complex.ofReal_cos, hcos]; push_cast; ring
  have k1 : κ ^ 2 ≠ 1 := by
    rw [hκ, ← Complex.exp_nat_mul, Ne, Complex.exp_eq_one_iff]
    rintro ⟨m, hm⟩
    have h2 := congrArg Complex.im hm
    simp at h2
    have h3 : φ = m * Real.pi := by linarith
    have hpi := Real.pi_pos
    have h4 : (0 : ℝ) < m := by by_contra hc; push Not at hc; nlinarith
    have h5 : (m : ℝ) < 1 := by by_contra hc; push Not at hc; nlinarith
    have h6 : 0 < m := by exact_mod_cast h4
    have h7 : m < 1 := by exact_mod_cast h5
    omega
  have hA : Ang h f u μ κ := ⟨fun i j hij hne => hf i (Finset.mem_univ _) j (Finset.mem_univ _) hij hne, hu, he, hs, kk, k0, k1⟩
  -- the order of the vertices with the even ones first
  let g : Fin n → ℕ := fun i => if Even (f i) then 0 else 1
  let π := Tuple.sort g
  have hπ : Monotone (g ∘ π) := Tuple.monotone_sort g
  let f' : Fin n → ℤ := fun i => if Even (f (π i)) then 1 else 0
  have hsum : ∀ (w : Fin n → ℝ) i, ((h.perm π).A *ᵥ (w ∘ π)) i = (h.A *ᵥ w) (π i) := fun w i => by
    simp only [mulVec, dotProduct, h.perm_A, Function.comp]
    exact Equiv.sum_comp π fun j => h.A (π i) j * w j
  have hB : Ang (h.perm π) f' (u ∘ π) μ κ := by
    refine ⟨fun i j hij hne => ?_, fun i => hu _, funext fun i => by rw [hsum, he]; rfl, fun w hw => ?_, kk, k0, k1⟩
    · rw [h.perm_A] at hne
      have h2 : g (π i) ≤ g (π j) := hπ hij.le
      have h3 : f (π i) = f (π j) + 1 ∨ f (π j) = f (π i) + 1 := by
        rcases lt_trichotomy (π i) (π j) with h' | h' | h'
        · exact Or.inl (hf _ (Finset.mem_univ _) _ (Finset.mem_univ _) h' hne)
        · rw [h', h.A_self] at hne; exact absurd rfl hne
        · right; refine hf _ (Finset.mem_univ _) _ (Finset.mem_univ _) h' ?_
          rwa [show h.A (π j) (π i) = h.A (π i) (π j) from congrFun (congrFun h.A_symm (π i)) (π j)]
      have h4 : Even (f (π i)) ↔ ¬ Even (f (π j)) := by
        rcases h3 with h3 | h3 <;> rw [h3] <;> simp [Int.even_add_one]
      simp only [g] at h2
      simp only [f']
      by_cases h5 : Even (f (π i))
      · rw [if_pos h5, if_neg (h4.mp h5)]; norm_num
      · have h6 : Even (f (π j)) := by by_contra h7; exact h5 (h4.mpr h7)
        rw [if_neg h5, if_pos h6] at h2; omega
    · obtain ⟨t, ht⟩ := hs (w ∘ π.symm) (funext fun i => by
        have h2 := hsum (w ∘ π.symm) (π.symm i)
        rw [show (w ∘ π.symm) ∘ π = w by funext j; simp, hw, Equiv.apply_symm_apply] at h2
        rw [← h2]; rfl)
      refine ⟨t, funext fun i => ?_⟩
      have := congrFun ht (π i)
      simpa using this
  have h2 := hB.angle hn (fun i => by simp only [f']; split_ifs <;> simp) hκ h0 h1
  have h3 := (hB.prim hn).unique (hA.prim hn)
  rw [h3] at h2
  have hk : κ ^ 2 = Complex.exp (2 * Real.pi * Complex.I / orderOf (List.ofFn s).prod) := by
    rw [hκ, ← Complex.exp_nat_mul]; congr 1; rw [h2]; push_cast; ring
  rw [← hk]
  exact ⟨ve α f u κ, hA.ve_ne hn, hA.ve_eig, hA.free, fun x hx => hA.mult hx⟩

end NCL

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module NCCount Matrix

open scoped RealInnerProductSpace

namespace NCL

variable {n : ℕ} {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)}

/-- basic invariants as a `Pre` datum -/
theorem exists_pre [Fintype W] {p : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hp : BasicInv W p d) :
    ∃ D : Pre (Fin n) W, D.ρ = matH W ∧ D.p = p ∧ D.d = d := by
  refine ⟨{ ρ := matH W, orth := fun w => ?_, inj := fun g g' h => ?_, p := p, d := d, hom := hp.hom,
            inv := fun w x j => hp.inv w.1 w.2 x j, gen := fun f hf => hp.gen f fun g hg x => hf ⟨g, hg⟩ x }, rfl, rfl, rfl⟩
  · refine mext fun x => ?_
    refine dotProduct_eq _ _ fun y => ?_
    rw [← mulVec_mulVec, one_mulVec, mulVec_transpose, ← dotProduct_mulVec]
    change mat w.1 *ᵥ x.ofLp ⬝ᵥ mat w.1 *ᵥ y = _
    rw [show y = (WithLp.toLp 2 y).ofLp from rfl, mat_ofLp, mat_ofLp, ← inner_dot, ← inner_dot, LinearIsometryEquiv.inner_map_map]
  · refine Subtype.ext (LinearIsometryEquiv.ext fun x => WithLp.ofLp_injective 2 ?_)
    rw [← mat_ofLp, ← mat_ofLp]; exact congrArg (· *ᵥ x.ofLp) h

/-- PROVED -/
theorem coxeterThm : CoxeterThm := by
  intro n W c p d hW hc hp
  classical
  haveI := hW.fin
  letI := Fintype.ofFinite W
  obtain ⟨α, s, h, rfl⟩ := cox_sys hc
  obtain ⟨v, v0, v1, v2, v3⟩ := h.zeta hW
  obtain ⟨D, hρ, rfl, rfl⟩ := exists_pre hp
  have hact : ∀ (g : W) x, D.act g x = cmat g.1 *ᵥ x := fun g x => by
    rw [Pre.act_apply, Pre.R, hρ]; rfl
  obtain ⟨hfin, hcard⟩ := h.Rt_card
  let R : Finset (Fin n → ℂ) := hfin.toFinset.image fun β => cr β.ofLp
  have mR : ∀ {x}, x ∈ R ↔ ∃ β ∈ h.Rt, cr β.ofLp = x := fun {x} => by simp [R]
  have cneg : ∀ β : EV n, cr (-β).ofLp = -cr β.ofLp := fun β => by funext i; simp [cr]
  have unit : ∀ β ∈ h.Rt, cr β.ofLp ⬝ᵥ cr β.ofLp = 1 := fun β hβ => by
    rw [cr_dot, ← inner_dot, real_inner_self_eq_norm_sq, h.Rt_norm hβ]; simp
  -- regularity of the eigenvector on every root
  have hra : ∀ β ∈ R, β ⬝ᵥ v ≠ 0 := by
    intro x hx h0
    obtain ⟨β, hβ, rfl⟩ := mR.mp hx
    obtain ⟨w, i, hw⟩ := hβ
    -- the reflection in β
    have h2 := v2 (w * s i * w⁻¹) (by
      have h3 : cmat (w⁻¹).1 *ᵥ v = cmat (w⁻¹).1 *ᵥ v := rfl
      have h4 : ac α i ⬝ᵥ (cmat (w⁻¹).1 *ᵥ v) = 0 := by
        have h5 := cmat_dot w (ac α i) (cmat (w⁻¹).1 *ᵥ v)
        rw [mulVec_mulVec, ← cmat_mul, mul_inv_cancel, cmat_one, one_mulVec, ac, cmat_real, hw, h0] at h5
        exact h5.symm
      rw [cmat_mul, cmat_mul, ← mulVec_mulVec, ← mulVec_mulVec, h.capply, h4, mul_zero, zero_smul, sub_zero, mulVec_mulVec, ← cmat_mul,
        mul_inv_cancel, cmat_one, one_mulVec])
    have h3 : s i = 1 := by
      have := congrArg (fun g => w⁻¹ * g * w) h2
      simpa [mul_assoc] using this
    have h4 := h.apply i (α i)
    rw [h3, real_inner_self_eq_norm_sq, h.unit] at h4
    have h5 : α i = α i - (2 * (1 : ℝ) ^ 2) • α i := h4
    have h6 : (2 * (1 : ℝ) ^ 2) • α i = 0 := by rw [eq_comm, sub_eq_self] at h5; exact h5
    exact α.ne_zero i ((smul_eq_zero.mp h6).resolve_left (by norm_num))
  have hcl : ∀ (y : Fin n → ℂ) (w : W), cmat w.1 *ᵥ y = y → ∀ β0 : Fin n → ℂ, (∀ β ∈ R, β ⬝ᵥ y = 0 → β = β0 ∨ β = -β0) → β0 ⬝ᵥ β0 = 1 →
      (∀ x, cmat w.1 *ᵥ x = x) ∨ ∀ x, cmat w.1 *ᵥ x = x - (2 * (β0 ⬝ᵥ x)) • β0 := by
    intro y w hw β0 h2 h3
    have h4 := h.stein y w hw
    clear hw
    have ss : ∀ x : Fin n → ℂ, x - (2 * (β0 ⬝ᵥ x)) • β0 - (2 * (β0 ⬝ᵥ (x - (2 * (β0 ⬝ᵥ x)) • β0))) • β0 = x := by
      intro x
      rw [dotProduct_sub, dotProduct_smul, h3]
      funext j; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    induction h4 using Subgroup.closure_induction with
    | mem t ht =>
      obtain ⟨h5, β, hβ, ht⟩ := ht
      right
      have h6 := crefl ht (h.Rt_norm hβ)
      have h7 : cr β.ofLp ⬝ᵥ y = 0 := by
        rw [h6, sub_eq_self, smul_eq_zero] at h5
        rcases h5 with h5 | h5
        · exact (mul_eq_zero.mp h5).resolve_left two_ne_zero
        · rw [h5, zero_dotProduct]
      rcases h2 _ (mR.mpr ⟨β, hβ, rfl⟩) h7 with h8 | h8
      · intro x; rw [h6, h8]
      · intro x; rw [h6, h8, neg_dotProduct, mul_neg, smul_neg, neg_smul, neg_neg]
    | one => left; intro x; rw [cmat_one, one_mulVec]
    | mul a b ha hb iha ihb =>
      have ra := iha
      have rb := ihb
      rcases ra with ra | ra <;> rcases rb with rb | rb
      · left; intro x; rw [cmat_mul, ← mulVec_mulVec, rb, ra]
      · right; intro x; rw [cmat_mul, ← mulVec_mulVec, rb, ra]
      · right; intro x; rw [cmat_mul, ← mulVec_mulVec, rb, ra]
      · left; intro x; rw [cmat_mul, ← mulVec_mulVec, rb, ra, ss]
    | inv a ha iha =>
      have hinv : ∀ x, cmat (a⁻¹).1 *ᵥ (cmat a.1 *ᵥ x) = x := fun x => by rw [mulVec_mulVec, ← cmat_mul, inv_mul_cancel, cmat_one, one_mulVec]
      rcases iha with ra | ra
      · left; intro x; conv_lhs => rw [← ra x]
        exact hinv x
      · right; intro x
        have := hinv (x - (2 * (β0 ⬝ᵥ x)) • β0)
        rwa [ra, ss] at this
  have hcnt := D.count R (fun x hx => by obtain ⟨β, hβ, rfl⟩ := mR.mp hx; exact unit β hβ)
    (fun x hx => by obtain ⟨β, hβ, rfl⟩ := mR.mp hx; exact mR.mpr ⟨-β, h.Rt_neg hβ, cneg β⟩) v hra
    (fun y w hw hy => by
      rw [hact] at hw
      have h1 := h.stein _ w hw
      have h2 : {t : W | cmat t.1 *ᵥ y = y ∧ ∃ β ∈ h.Rt, IsReflIn β t.1} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro t ⟨h3, β, hβ, ht⟩
        rw [crefl ht (h.Rt_norm hβ), sub_eq_self, smul_eq_zero] at h3
        rcases h3 with h3 | h3
        · exact hy _ (mR.mpr ⟨β, hβ, rfl⟩) ((mul_eq_zero.mp h3).resolve_left two_ne_zero)
        · have := unit β hβ; rw [h3] at this; simp at this
      rw [h2, Subgroup.closure_empty] at h1
      exact Subgroup.mem_bot.mp h1)
    (fun y w β hβ hw hy h2 => by
      simp only [hact] at hw ⊢
      obtain ⟨β', hβ', rfl⟩ := mR.mp hβ
      exact hcl y w hw _ h2 (unit β' hβ'))
  have hN : 2 * ∑ j, (D.d j - 1) ≤ Fintype.card (Fin n) * orderOf (List.ofFn s).prod := by
    rw [Fintype.card_fin]
    refine hcnt.trans (Finset.card_image_le.trans ?_)
    rwa [← Set.ncard_eq_toFinset_card _ hfin]
  obtain ⟨h1, h2⟩ := D.degs hp.pos (List.ofFn s).prod (fun x hx => cox_fixC hc x (by rwa [hact] at hx)) v0 (by rw [hact]; exact v1)
    (fun w hw => v2 w (by rwa [hact] at hw)) (fun x hx => v3 x (by rwa [hact] at hx)) hN
  rw [Fintype.card_fin] at h2
  exact ⟨h1, h2, v, v1, fun g hg hgv => congrArg Subtype.val (v2 ⟨g, hg⟩ hgv), v3⟩

end NCL

end

section

set_option linter.unusedSectionVars false

open MvPolynomial

namespace NCL.Chev

variable {n : ℕ} {G : Type} [Group G] [Fintype G]

/-- a finite linear group on the polynomial ring, generated by elements `s` for which `s f - f` is divisible by a linear form -/
structure RAct (n : ℕ) (G : Type) [Group G] where
  T : G →* (MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ)
  hom : ∀ g i, (T g (X i)).IsHomogeneous 1
  Q : Set G
  gen : Subgroup.closure Q = ⊤
  refl : ∀ s ∈ Q, ∃ l : MvPolynomial (Fin n) ℂ, l.IsHomogeneous 1 ∧ l ≠ 0 ∧ ∀ i, l ∣ T s (X i) - X i

local notation "S" => MvPolynomial (Fin n) ℂ

local notation "hc" => homogeneousComponent

theorem hc_mul (r : S) {q : S} {d : ℕ} (hq : q.IsHomogeneous d) (m : ℕ) : hc m (r * q) = if d ≤ m then hc (m - d) r * q else 0 := by
  classical
  letI : GradedAlgebra (homogeneousSubmodule (Fin n) ℂ) := MvPolynomial.gradedAlgebra
  have h1 := DirectSum.coe_decompose_mul_of_right_mem (homogeneousSubmodule (Fin n) ℂ) (a := r) m hq
  have h2 : ∀ (f : S) i, ((DirectSum.decompose (homogeneousSubmodule (Fin n) ℂ) f i : homogeneousSubmodule (Fin n) ℂ i) : S) = hc i f := fun f i => decomposition.decompose'_apply f i
  rw [h2, h2] at h1
  exact h1

theorem hc_self {q : S} {d : ℕ} (hq : q.IsHomogeneous d) : hc d q = q := by
  rw [homogeneousComponent_of_mem hq, if_pos rfl]

namespace RAct

variable (A : RAct n G)

theorem T_eq (g : G) : A.T g = aeval fun i => A.T g (X i) := by ext i; simp

theorem T_hom (g : G) {f : S} {d : ℕ} (hf : f.IsHomogeneous d) : (A.T g f).IsHomogeneous d := by
  rw [T_eq]; simpa using hf.aeval _ (A.hom g)

theorem T_mul (g k : G) (f : S) : A.T (g * k) f = A.T g (A.T k f) := by rw [map_mul]; rfl

theorem T_one (f : S) : A.T 1 f = f := by rw [map_one]; rfl

theorem T_hc (g : G) (f : S) (m : ℕ) : hc m (A.T g f) = A.T g (hc m f) := by
  conv_lhs => rw [← sum_homogeneousComponent f]
  rw [map_sum, map_sum]
  have : ∀ i, hc m (A.T g (hc i f)) = if m = i then A.T g (hc m f) else 0 := fun i => by
    rw [homogeneousComponent_of_mem (A.T_hom g (homogeneousComponent_isHomogeneous i f))]
    split_ifs with h
    · rw [h]
    · rfl
  simp only [this]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by simpa using h), map_zero]

theorem T_deg (g : G) (f : S) : (A.T g f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [← sum_homogeneousComponent f]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun i hi => ?_
  exact (A.T_hom g (homogeneousComponent_isHomogeneous i f)).totalDegree_le.trans (by have := Finset.mem_range.mp hi; omega)

def Inv (f : S) : Prop := ∀ g, A.T g f = f

noncomputable def Av (f : S) : S := C ((Fintype.card G : ℂ)⁻¹) * ∑ g, A.T g f

theorem Av_inv (f : S) : A.Inv (A.Av f) := by
  intro g
  rw [Av, map_mul, map_sum, show A.T g (C _) = C _ from (A.T g).commutes _]; congr 1
  simp only [← T_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ => rfl

theorem Av_mul (a : S) {f : S} (hf : A.Inv f) : A.Av (a * f) = A.Av a * f := by
  simp only [Av, map_mul, hf _]; rw [← Finset.sum_mul, mul_assoc]

theorem Av_sum {ι : Type} (s : Finset ι) (f : ι → S) : A.Av (∑ i ∈ s, f i) = ∑ i ∈ s, A.Av (f i) := by
  simp only [Av, map_sum]; rw [Finset.sum_comm, Finset.mul_sum]

theorem card_ne : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero

theorem Av_self {f : S} (hf : A.Inv f) : A.Av f = f := by
  simp only [Av, hf _]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, ← map_natCast C, ← C_mul, inv_mul_cancel₀ (card_ne (G := G)), C_1, one_mul]

theorem Av_hom {f : S} {d : ℕ} (hf : f.IsHomogeneous d) : (A.Av f).IsHomogeneous d := by
  have := (isHomogeneous_C (Fin n) ((Fintype.card G : ℂ)⁻¹)).mul (IsHomogeneous.sum Finset.univ (fun g => A.T g f) d fun g _ => A.T_hom g hf)
  rwa [zero_add] at this

theorem hc_inv {f : S} (hf : A.Inv f) (m : ℕ) : A.Inv (hc m f) := fun g => by rw [← T_hc, hf]

/-- the ideal of the invariants of positive degree -/
noncomputable def I : Ideal S := Ideal.span {f | A.Inv f ∧ ∃ d, 0 < d ∧ f.IsHomogeneous d}

theorem T_I (g : G) {f : S} (hf : f ∈ A.I) : A.T g f ∈ A.I := by
  induction hf using Submodule.span_induction with
  | mem x hx => rw [hx.1 g]; exact Ideal.subset_span hx
  | zero => rw [map_zero]; exact A.I.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact A.I.add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, map_mul]; exact A.I.mul_mem_left _ hx

/-- minimal homogeneous generators -/
theorem mingen : ∃ (r : ℕ) (p : Fin r → S) (d : Fin r → ℕ), (∀ i, (p i).IsHomogeneous (d i)) ∧ (∀ i, 0 < d i) ∧ (∀ i, A.Inv (p i)) ∧
    A.I = Ideal.span (Set.range p) ∧ ∀ i, p i ∉ Ideal.span (p '' {i}ᶜ) := by
  classical
  have h0 : ∃ r, ∃ p : Fin r → S, (∀ i, A.Inv (p i) ∧ ∃ d, 0 < d ∧ (p i).IsHomogeneous d) ∧ A.I = Ideal.span (Set.range p) := by
    obtain ⟨s, hs, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp (IsNoetherian.noetherian A.I)
    refine ⟨s.card, fun i => (s.equivFin.symm i : S), fun i => hs (s.equivFin.symm i).2, ?_⟩
    rw [I, Ideal.span, he]; congr 1
    ext x; constructor
    · intro hx; exact ⟨s.equivFin ⟨x, hx⟩, by simp⟩
    · rintro ⟨i, rfl⟩; exact (s.equivFin.symm i).2
  obtain ⟨p, hp, he⟩ := Nat.find_spec h0
  choose hp1 d hd1 hd2 using hp
  refine ⟨_, p, d, hd2, hd1, hp1, he, fun i hi => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, Nat.find h0 = r + 1 := ⟨Nat.find h0 - 1, by have := i.pos; omega⟩
  refine Nat.find_min h0 (m := r) (by omega) ?_
  let e : Fin r → Fin (Nat.find h0) := fun k => Fin.cast hr.symm ((Fin.cast hr i).succAbove k)
  refine ⟨fun k => p (e k), fun k => ⟨hp1 _, _, hd1 _, hd2 _⟩, ?_⟩
  rw [he]
  have hsub : p '' {i}ᶜ ⊆ Set.range fun k => p (e k) := by
    rintro _ ⟨j, hj, rfl⟩
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (x := Fin.cast hr j) (y := Fin.cast hr i) (fun h => hj (Fin.cast_injective hr h))
    exact ⟨k, by simp only [e]; rw [hk]; rfl⟩
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hj : j = i
    · subst hj; exact Ideal.span_mono hsub hi
    · exact Ideal.subset_span (hsub ⟨j, hj, rfl⟩)
  · exact Ideal.span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨_, rfl⟩)

theorem hom0 {f : S} (hf : f.IsHomogeneous 0) : f = C (f.coeff 0) := by
  rw [← homogeneousComponent_zero, hc_self hf]

variable {A} {r : ℕ} {p : Fin r → MvPolynomial (Fin n) ℂ} {d : Fin r → ℕ}

/-- the invariants are the polynomials in the generators -/
theorem gen_all (hp : ∀ i, (p i).IsHomogeneous (d i)) (hd : ∀ i, 0 < d i) (hi : ∀ i, A.Inv (p i)) (hI : A.I = Ideal.span (Set.range p)) {f : S} (hf : A.Inv f) :
    ∃ q : MvPolynomial (Fin r) ℂ, f = aeval p q := by
  classical
  have key : ∀ m, ∀ f : S, f.IsHomogeneous m → A.Inv f → ∃ q : MvPolynomial (Fin r) ℂ, f = aeval p q := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro f hf hfi
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; exact ⟨C (f.coeff 0), by rw [aeval_C]; exact hom0 hf⟩
      · have h1 : f ∈ A.I := Ideal.subset_span ⟨hfi, m, h0, hf⟩
        rw [hI, Ideal.mem_span_range_iff_exists_fun] at h1
        obtain ⟨c, hc1⟩ := h1
        have h2 : f = ∑ i, (if d i ≤ m then A.Av (homogeneousComponent (m - d i) (c i)) else 0) * p i := by
          conv_lhs => rw [← A.Av_self hfi, ← hc_self hf, ← hc1, map_sum, Av_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hc_mul _ (hp i)]
          split_ifs
          · rw [Av_mul _ _ (hi i)]
          · simp [Av]
        have h3 : ∀ i, ∃ q : MvPolynomial (Fin r) ℂ, (if d i ≤ m then A.Av (homogeneousComponent (m - d i) (c i)) else 0) = aeval p q := by
          intro i
          split_ifs with h
          · exact ih (m - d i) (by have := hd i; omega) _ (A.Av_hom (homogeneousComponent_isHomogeneous _ _)) (A.Av_inv _)
          · exact ⟨0, by simp⟩
        choose q hq using h3
        exact ⟨∑ i, q i * X i, by rw [h2, map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hq, map_mul, aeval_X]⟩
  choose q hq using fun m => key m _ (homogeneousComponent_isHomogeneous m f) (A.hc_inv hf m)
  exact ⟨∑ i ∈ Finset.range (f.totalDegree + 1), q i, by rw [map_sum]; conv_lhs => rw [← sum_homogeneousComponent f]
                                                         exact Finset.sum_congr rfl fun i _ => hq i⟩

theorem dvd_refl {s : G} {l : S} (hl : ∀ i, l ∣ A.T s (X i) - X i) (f : S) : l ∣ A.T s f - f := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  have : (Ideal.Quotient.mkₐ ℂ (Ideal.span {l})).comp (A.T s) = Ideal.Quotient.mkₐ ℂ (Ideal.span {l}) := by
    ext i
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (hl i))
  exact DFunLike.congr_fun this f

theorem sub_Av {f : S} (h : ∀ g, A.T g f - f ∈ A.I) : A.Av f - f ∈ A.I := by
  have : A.Av f - f = C ((Fintype.card G : ℂ)⁻¹) * ∑ g, (A.T g f - f) := by
    rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : C ((Fintype.card G : ℂ)⁻¹) * ((Fintype.card G : S) * f) = f := by
      rw [← mul_assoc, ← map_natCast C, ← C_mul, inv_mul_cancel₀ (card_ne (G := G)), C_1, one_mul]
    rw [this]; rfl
  rw [this]
  exact A.I.mul_mem_left _ (A.I.sum_mem fun g _ => h g)

/-- the lemma of Chevalley on relations between invariants -/
theorem rel {H : Fin r → S} {e : Fin r → ℕ} (hH : ∀ i, (H i).IsHomogeneous (e i)) (hHi : ∀ i, A.Inv (H i)) {M : Finset (Fin r)} {k : Fin r} (hk : k ∈ M)
    (hne : ¬ ∃ a : Fin r → S, (∀ i, A.Inv (a i)) ∧ H k = ∑ i ∈ M.erase k, a i * H i) (N : ℕ) :
    ∀ g : Fin r → S, (g k).totalDegree ≤ N → ∑ i ∈ M, g i * H i = 0 → g k ∈ A.I := by
  classical
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro g hg h0
  have h1 : ∀ s, A.T s (g k) - g k ∈ A.I := by
    intro s
    have hs : s ∈ Subgroup.closure A.Q := by rw [A.gen]; trivial
    induction hs using Subgroup.closure_induction with
    | mem s hs =>
      obtain ⟨l, l1, l2, l3⟩ := A.refl s hs
      choose h hh using fun i => dvd_refl l3 (g i)
      have h2 : ∑ i ∈ M, h i * H i = 0 := by
        have h3 : l * ∑ i ∈ M, h i * H i = 0 := by
          rw [Finset.mul_sum]
          have : ∀ i ∈ M, l * (h i * H i) = A.T s (g i * H i) - g i * H i := fun i _ => by
            rw [← mul_assoc, ← hh, map_mul, hHi]; ring
          rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← map_sum, h0, map_zero, sub_zero]
        exact (mul_eq_zero.mp h3).resolve_left l2
      rw [hh]
      refine A.I.mul_mem_left _ ?_
      by_cases h4 : h k = 0
      · rw [h4]; exact A.I.zero_mem
      · have h5 : (l * h k).totalDegree ≤ N := by
          rw [← hh]
          exact (totalDegree_sub _ _).trans (max_le ((A.T_deg s _).trans hg) hg)
        rw [totalDegree_mul_of_isDomain l2 h4, l1.totalDegree l2] at h5
        exact ih ((h k).totalDegree) (by omega) h le_rfl h2
    | one => rw [T_one, sub_self]; exact A.I.zero_mem
    | mul a b _ _ ha hb =>
      have : A.T (a * b) (g k) - g k = A.T a (A.T b (g k) - g k) + (A.T a (g k) - g k) := by rw [T_mul, map_sub]; ring
      rw [this]; exact A.I.add_mem (A.T_I a hb) ha
    | inv a _ ha =>
      have : A.T a⁻¹ (g k) - g k = - A.T a⁻¹ (A.T a (g k) - g k) := by rw [map_sub, ← T_mul, inv_mul_cancel, T_one]; ring
      rw [this]; exact A.I.neg_mem (A.T_I _ ha)
  have h2 := sub_Av h1
  -- the constant term of the mean value
  have h3 : ∑ i ∈ M, A.Av (g i) * H i = 0 := by
    have := A.Av_sum M fun i => g i * H i
    rw [h0] at this
    rw [show A.Av 0 = 0 by simp [Av]] at this
    rw [this]; exact Finset.sum_congr rfl fun i _ => (A.Av_mul _ (hHi i)).symm
  have h4 : (A.Av (g k)).coeff 0 = 0 := by
    by_contra hc0
    apply hne
    set c := (A.Av (g k)).coeff 0 with hcdef
    let b : Fin r → S := fun i => if e i ≤ e k then homogeneousComponent (e k - e i) (A.Av (g i)) else 0
    have hb : ∀ i, A.Inv (b i) := fun i => by
      simp only [b]; split_ifs
      · exact A.hc_inv (A.Av_inv _) _
      · intro g; exact map_zero _
    have h5 : ∑ i ∈ M, b i * H i = 0 := by
      have := congrArg (homogeneousComponent (e k)) h3
      rw [map_sum, map_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hc_mul _ (hH i)]; simp only [b]; split_ifs <;> simp
    rw [← Finset.add_sum_erase M _ hk] at h5
    have h6 : b k = C c := by simp only [b]; rw [if_pos le_rfl, Nat.sub_self, homogeneousComponent_zero]
    rw [h6] at h5
    refine ⟨fun i => C (-c⁻¹) * b i, fun i g => by rw [map_mul, hb i g, show A.T g (C _) = C _ from (A.T g).commutes _], ?_⟩
    simp only [mul_assoc]
    rw [← Finset.mul_sum, eq_neg_of_add_eq_zero_right h5, C_neg, neg_mul_neg, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc0, C_1, one_mul]
  have h5 : A.Av (g k) ∈ A.I := by
    rw [← sum_homogeneousComponent (A.Av (g k))]
    refine A.I.sum_mem fun i _ => ?_
    rcases Nat.eq_zero_or_pos i with h | h
    · rw [h, homogeneousComponent_zero, h4, C_0]; exact A.I.zero_mem
    · exact Ideal.subset_span ⟨A.hc_inv (A.Av_inv _) _, i, h, homogeneousComponent_isHomogeneous _ _⟩
  have := A.I.sub_mem h5 h2
  rwa [sub_sub_cancel] at this

theorem wh_aeval (hp : ∀ i, (p i).IsHomogeneous (d i)) {q : MvPolynomial (Fin r) ℂ} {m : ℕ} (hq : q.IsWeightedHomogeneous d m) : (aeval p q).IsHomogeneous m := by
  rw [q.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun e he => ?_
  rw [aeval_monomial]
  have h1 := hq (mem_support_iff.mp he)
  rw [Finsupp.weight_apply, Finsupp.sum] at h1
  have h2 : (e.prod fun i k => p i ^ k).IsHomogeneous m := by
    rw [← h1, Finsupp.prod]
    refine IsHomogeneous.prod _ _ _ fun i _ => ?_
    rw [smul_eq_mul, mul_comm]; exact (hp i).pow _
  have h3 := (isHomogeneous_C (Fin n) (q.coeff e)).mul h2
  rwa [zero_add] at h3

theorem Inv_aeval (hi : ∀ i, A.Inv (p i)) (q : MvPolynomial (Fin r) ℂ) : A.Inv (aeval p q) := by
  intro g
  have : (A.T g).comp (aeval p) = aeval p := by ext i; simp [hi i g]
  exact DFunLike.congr_fun this q

theorem chain (q : MvPolynomial (Fin r) ℂ) (k : Fin n) : pderiv k (aeval p q) = ∑ j, aeval p (pderiv j q) * pderiv k (p j) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp only [map_add, ha, hb, add_mul, Finset.sum_add_distrib]
  | mul_X a i ha =>
    have : ∀ j, aeval p (pderiv j (a * X i)) * pderiv k (p j) = p i * (aeval p (pderiv j a) * pderiv k (p j)) + if i = j then aeval p a * pderiv k (p i) else 0 := by
      intro j
      rw [Derivation.leibniz]
      by_cases h : i = j
      · subst h; rw [if_pos rfl, pderiv_X_self]; simp only [smul_eq_mul, map_add, map_mul, map_one, aeval_X]; ring
      · rw [if_neg h, pderiv_X_of_ne h]; simp only [smul_eq_mul, map_add, map_mul, map_zero, aeval_X]; ring
    simp only [this]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← ha, Finset.sum_ite_eq, if_pos (Finset.mem_univ _), map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

/-- algebraic independence, homogeneous case -/
theorem indep_hom (hp : ∀ i, (p i).IsHomogeneous (d i)) (hd : ∀ i, 0 < d i) (hi : ∀ i, A.Inv (p i)) (hI : A.I = Ideal.span (Set.range p)) (hm : ∀ i, p i ∉ Ideal.span (p '' {i}ᶜ)) (m : ℕ) :
    ∀ q : MvPolynomial (Fin r) ℂ, q.IsWeightedHomogeneous d m → aeval p q = 0 → q = 0 := by
  classical
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro q hq h0
  have hw : ∀ (e : Fin r →₀ ℕ) i, e i * d i ≤ Finsupp.weight d e := by
    intro e i
    rw [Finsupp.weight_apply]
    by_cases h : i ∈ e.support
    · exact Finset.single_le_sum (f := fun i => e i • d i) (fun _ _ => Nat.zero_le _) h
    · rw [Finsupp.notMem_support_iff.mp h]; simp
  have hbig : ∀ j, m < d j → pderiv j q = 0 := by
    intro j hj
    rw [q.as_sum, map_sum]
    refine Finset.sum_eq_zero fun e he => ?_
    have h1 := hw e j
    rw [hq (mem_support_iff.mp he)] at h1
    have h2 : e j = 0 := by by_contra h; have := Nat.mul_le_mul_right (d j) (Nat.one_le_iff_ne_zero.mpr h); omega
    rw [pderiv_monomial, h2]; simp
  have hwp : ∀ j, (pderiv j q).IsWeightedHomogeneous d (m - d j) := by
    intro j
    by_cases h : d j ≤ m
    · exact hq.pderiv (by omega)
    · rw [hbig j (by omega)]; exact isWeightedHomogeneous_zero _ _ _
  by_cases hall : ∀ j, aeval p (pderiv j q) = 0
  · have h1 : ∀ j, pderiv j q = 0 := by
      intro j
      by_cases h : d j ≤ m
      · exact ih (m - d j) (by have := hd j; omega) _ (hwp j) (hall j)
      · exact hbig j (by omega)
    have h2 := hq.sum_weight_X_mul_pderiv
    simp only [h1, mul_zero, smul_zero, Finset.sum_const_zero] at h2
    rcases Nat.eq_zero_or_pos m with h3 | h3
    · subst h3
      have h4 : q = C (q.coeff 0) := by
        ext e
        rw [coeff_C]
        split_ifs with h
        · rw [h]
        · by_contra h5
          apply h
          ext i
          have h6 := hw e i
          rw [hq h5] at h6
          have := hd i
          have h7 : e i * d i = 0 := by omega
          rcases Nat.mul_eq_zero.mp h7 with h8 | h8
          · simp [h8]
          · omega
      rw [h4, aeval_C] at h0
      have h5 : q.coeff 0 = 0 := by
        have := (C_injective (Fin n) ℂ) (h0.trans (C_0).symm); exact this
      rw [h4, h5, C_0]
    · rw [nsmul_eq_mul] at h2
      refine (mul_eq_zero.mp h2.symm).resolve_left ?_
      exact_mod_cast h3.ne'
  · exfalso
    push Not at hall
    obtain ⟨j0, hj0⟩ := hall
    let H : Fin r → S := fun j => aeval p (pderiv j q)
    have hH : ∀ j, (H j).IsHomogeneous (m - d j) := fun j => wh_aeval hp (hwp j)
    have hHi : ∀ j, A.Inv (H j) := fun j => Inv_aeval hi _
    -- a minimal set of generators of the H j
    let Good : Finset (Fin r) → Prop := fun M => ∀ j, ∃ a : Fin r → S, (∀ i, A.Inv (a i)) ∧ H j = ∑ i ∈ M, a i * H i
    have inv0 : A.Inv 0 := fun g => map_zero _
    have inv1 : A.Inv 1 := fun g => map_one _
    have hG : Good Finset.univ := fun j => ⟨fun i => if i = j then 1 else 0, fun i => by dsimp only; split_ifs; exacts [inv1, inv0], by simp⟩
    obtain ⟨M, hM, hmin⟩ := (Set.toFinite {M | Good M}).exists_minimal ⟨_, hG⟩
    have hMne : M.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; rintro rfl
      obtain ⟨a, -, ha⟩ := hM j0
      exact hj0 (by rw [Finset.sum_empty] at ha; exact ha)
    obtain ⟨k, hk⟩ := hMne
    have hne : ¬ ∃ a : Fin r → S, (∀ i, A.Inv (a i)) ∧ H k = ∑ i ∈ M.erase k, a i * H i := by
      rintro ⟨a, ha, he⟩
      have h1 : Good (M.erase k) := by
        intro j
        obtain ⟨b, hb, hbe⟩ := hM j
        refine ⟨fun i => b i + b k * a i, fun i g => by rw [map_add, map_mul, hb i g, hb k g, ha i g], ?_⟩
        rw [hbe, ← Finset.add_sum_erase M _ hk, he, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have := hmin h1 (Finset.erase_subset k M) hk
      simp at this
    -- coefficients with identity on M
    have hcoef : ∃ g : Fin r → Fin r → S, (∀ j i, A.Inv (g j i)) ∧ (∀ j, H j = ∑ i ∈ M, g j i * H i) ∧ g k k = 1 := by
      choose a ha hae using hM
      refine ⟨fun j i => if j = k then (if i = k then 1 else 0) else a j i, fun j i => ?_, fun j => ?_, by simp⟩
      · dsimp only; split_ifs; exacts [inv1, inv0, ha j i]
      · by_cases h : j = k
        · subst h; simp [hk]
        · simp only [if_neg h]; exact hae j
    obtain ⟨g, -, hg2, hg3⟩ := hcoef
    have h1 : ∀ x : Fin n, ∑ j, g j k * pderiv x (p j) ∈ A.I := by
      intro x
      refine rel hH hHi hk hne _ (fun i => ∑ j, g j i * pderiv x (p j)) le_rfl ?_
      have h2 := chain (p := p) q x
      rw [h0, map_zero] at h2
      have h3 : ∑ i ∈ M, (∑ j, g j i * pderiv x (p j)) * H i = ∑ j, H j * pderiv x (p j) := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        conv_rhs => rw [hg2 j, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h3, h2]
    -- Euler
    have h2 : ∑ j, C (d j : ℂ) * (g j k * p j) = ∑ x, X x * ∑ j, g j k * pderiv x (p j) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := (hp j).sum_X_mul_pderiv
      rw [nsmul_eq_mul] at this
      rw [show C (d j : ℂ) * (g j k * p j) = g j k * ((d j : S) * p j) by rw [map_natCast]; ring, ← this, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    simp only [hI, Ideal.mem_span_range_iff_exists_fun] at h1
    choose c hc1 using h1
    have h3 : ∑ j, C (d j : ℂ) * (g j k * p j) = ∑ j, (∑ x, c x j * X x) * p j := by
      rw [h2]; simp only [← hc1, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring
    -- the component of degree d k
    have h4 := congrArg (homogeneousComponent (d k)) h3
    have h5 : ∀ b : Fin r → S, homogeneousComponent (d k) (∑ j, b j * p j) = C ((b k).coeff 0) * p k + ∑ j ∈ Finset.univ.erase k, (if d j ≤ d k then homogeneousComponent (d k - d j) (b j) else 0) * p j := by
      intro b
      rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      congr 1
      · rw [hc_mul _ (hp k), if_pos le_rfl, Nat.sub_self, homogeneousComponent_zero]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [hc_mul _ (hp j)]; split_ifs <;> simp
    simp only [← mul_assoc] at h4
    rw [h5, h5, hg3] at h4
    have h6 : (∑ x, c x k * X x : S).coeff 0 = 0 := by rw [coeff_sum]; exact Finset.sum_eq_zero fun x _ => by simp [coeff_mul_X']
    have h7 : (C (d k : ℂ) * 1 : S).coeff 0 = d k := by simp
    rw [h6, h7, C_0, zero_mul, zero_add] at h4
    have hmem : ∀ b : Fin r → S, ∑ j ∈ Finset.univ.erase k, b j * p j ∈ Ideal.span (p '' {k}ᶜ) := fun b =>
      Ideal.sum_mem _ fun j hj => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, by simpa using Finset.ne_of_mem_erase hj, rfl⟩)
    have h8 : C (d k : ℂ) * p k ∈ Ideal.span (p '' {k}ᶜ) := by
      rw [eq_sub_of_add_eq h4]
      exact Ideal.sub_mem _ (hmem _) (hmem _)
    refine hm k ?_
    have h9 := Ideal.mul_mem_left _ (C ((d k : ℂ)⁻¹)) h8
    have hdk : (d k : ℂ) ≠ 0 := by exact_mod_cast (hd k).ne'
    rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ hdk, C_1, one_mul] at h9

theorem indep (hp : ∀ i, (p i).IsHomogeneous (d i)) (hd : ∀ i, 0 < d i) (hi : ∀ i, A.Inv (p i)) (hI : A.I = Ideal.span (Set.range p)) (hm : ∀ i, p i ∉ Ideal.span (p '' {i}ᶜ)) :
    AlgebraicIndependent ℂ p := by
  classical
  rw [algebraicIndependent_iff]
  intro q hq
  have h1 := weightedHomogeneousComponent_finsupp (w := d) q
  have h2 := sum_weightedHomogeneousComponent d q
  rw [finsum_eq_sum _ h1] at h2
  have h3 : ∀ m, aeval p (weightedHomogeneousComponent d m q) = 0 := by
    intro m
    have h4 := congrArg (homogeneousComponent m) hq
    rw [← h2, map_sum, map_sum, map_zero] at h4
    have h5 : ∀ i, homogeneousComponent m (aeval p (weightedHomogeneousComponent d i q)) = if m = i then aeval p (weightedHomogeneousComponent d m q) else 0 := fun i => by
      rw [homogeneousComponent_of_mem (wh_aeval hp (weightedHomogeneousComponent_isWeightedHomogeneous i q))]
      split_ifs with h
      · rw [h]
      · rfl
    simp only [h5, Finset.sum_ite_eq] at h4
    split_ifs at h4 with h6
    · exact h4
    · have h7 : weightedHomogeneousComponent d m q = 0 := by
        by_contra h8; exact h6 ((Set.Finite.mem_toFinset _).mpr h8)
      rw [h7, map_zero]
  rw [← h2]
  exact Finset.sum_eq_zero fun m _ => indep_hom hp hd hi hI hm m _ (weightedHomogeneousComponent_isWeightedHomogeneous m q) (h3 m)

theorem count (hp : AlgebraicIndependent ℂ p) (hg : ∀ f : S, A.Inv f → ∃ q : MvPolynomial (Fin r) ℂ, f = aeval p q) : r = n := by
  classical
  have h1 : IsTranscendenceBasis ℂ p := by
    rw [hp.isTranscendenceBasis_iff_isAlgebraic]
    have hx : ∀ f : S, IsIntegral (Algebra.adjoin ℂ (Set.range p)) f := by
      intro f
      let P : Polynomial S := ∏ g, (Polynomial.X - Polynomial.C (A.T g f))
      have hP : P.Monic := Polynomial.monic_prod_of_monic _ _ fun g _ => Polynomial.monic_X_sub_C _
      have hPi : ∀ g, P.map (A.T g : S →+* S) = P := by
        intro g
        simp only [P, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
        refine Fintype.prod_equiv (Equiv.mulLeft g) _ _ fun k => ?_
        simp [T_mul]
      have hc1 : ∀ m, P.coeff m ∈ Algebra.adjoin ℂ (Set.range p) := by
        intro m
        obtain ⟨q, hq⟩ := hg (P.coeff m) fun g => by
          have := congrArg (fun P : Polynomial S => P.coeff m) (hPi g)
          simpa using this
        rw [hq, ← aeval_range]; exact ⟨q, rfl⟩
      have hl : P ∈ Polynomial.lifts (algebraMap (Algebra.adjoin ℂ (Set.range p)) S) :=
        (Polynomial.lifts_iff_coeff_lifts P).mpr fun m => ⟨⟨_, hc1 m⟩, rfl⟩
      obtain ⟨P', hP', -, hm'⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hP
      refine ⟨P', hm', ?_⟩
      rw [← Polynomial.eval_map, hP', Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp [T_one])
    haveI : Nontrivial (Algebra.adjoin ℂ (Set.range p)) := inferInstance
    exact ⟨fun f => (hx f).isAlgebraic⟩
  have h2 := h1.cardinalMk_eq_trdeg
  rw [MvPolynomial.trdeg_of_isDomain] at h2
  simpa using h2

end RAct

/-- Chevalley's theorem -/
theorem chevalley (A : RAct n G) : ∃ (p : Fin n → S) (d : Fin n → ℕ), (∀ i, (p i).IsHomogeneous (d i)) ∧ (∀ i, 0 < d i) ∧ (∀ i, A.Inv (p i)) ∧
    AlgebraicIndependent ℂ p ∧ ∀ f, A.Inv f → ∃ q : S, f = aeval p q := by
  obtain ⟨r, p, d, hp, hd, hi, hI, hm⟩ := A.mingen
  have h1 := RAct.indep hp hd hi hI hm
  have h2 : ∀ f, A.Inv f → ∃ q : MvPolynomial (Fin r) ℂ, f = aeval p q := fun f hf => RAct.gen_all hp hd hi hI hf
  obtain rfl := RAct.count h1 h2
  exact ⟨p, d, hp, hd, hi, h1, h2⟩

end NCL.Chev

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module NCCount Matrix

open scoped RealInnerProductSpace

namespace NCL

variable {n : ℕ} {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)}

theorem creflG {g : EV n ≃ₗᵢ[ℝ] EV n} {β : EV n} (hg : IsReflIn β g) (z : Fin n → ℂ) :
    cmat g *ᵥ z = z - (2 * (cr β.ofLp ⬝ᵥ z) / (cr β.ofLp ⬝ᵥ cr β.ofLp)) • cr β.ofLp := by
  have h1 : ∀ x : Fin n → ℝ, cmat g *ᵥ cr x = cr x - (2 * (cr β.ofLp ⬝ᵥ cr x) / (cr β.ofLp ⬝ᵥ cr β.ofLp)) • cr β.ofLp := by
    intro x
    have h2 := hg.2 (WithLp.toLp 2 x)
    rw [cmat_cr, mat_mulVec, h2, cr_dot, cr_dot, inner_dot, inner_dot]
    funext j; simp [cr]
  conv_lhs => rw [re_im z]
  rw [mulVec_add, mulVec_smul, h1, h1]
  conv_rhs => rw [re_im z]
  rw [dotProduct_add, dotProduct_smul, smul_sub, smul_smul, mul_add, add_div, add_smul, smul_eq_mul]
  have : ∀ (a b c d : Fin n → ℂ), a - c + (b - d) = a + b - (c + d) := fun a b c d => by abel
  rw [this]; congr 3; ring

/-- the action on polynomials -/
noncomputable def Tact (W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)) (g : W) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  aeval fun i => ∑ j, C (cmat (g⁻¹ : W).1 i j) * X j

theorem Tact_eval (g : W) (f : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) : eval x (Tact W g f) = eval (cmat (g⁻¹ : W).1 *ᵥ x) f := by
  exact eval_sub (cmat (g⁻¹ : W).1) f x

noncomputable def ract (hW : IsFinIrrRefl W) : Chev.RAct n W where
  T := { toFun := Tact W
         map_one' := AlgHom.ext fun f => pext fun x => by rw [Tact_eval, inv_one, cmat_one, one_mulVec]; rfl
         map_mul' := fun g k => AlgHom.ext fun f => pext fun x => by
           rw [AlgHom.mul_apply, Tact_eval, Tact_eval, Tact_eval, mulVec_mulVec, ← cmat_mul, _root_.mul_inv_rev] }
  hom := fun g i => by
    change (Tact W g (X i)).IsHomogeneous 1
    rw [Tact, aeval_X]
    refine IsHomogeneous.sum _ _ _ fun j _ => ?_
    have := (isHomogeneous_C (Fin n) (cmat (g⁻¹ : W).1 i j)).mul (isHomogeneous_X ℂ j)
    rwa [zero_add] at this
  Q := {g | IsRefl g.1}
  gen := by
    rw [eq_top_iff]
    rintro g -
    have h := g.2
    have h1 : ∀ x (hx : x ∈ Subgroup.closure {g | g ∈ W ∧ IsRefl g}), ∃ h : x ∈ W, (⟨x, h⟩ : W) ∈ Subgroup.closure {g : W | IsRefl g.1} := by
      intro x hx
      induction hx using Subgroup.closure_induction with
      | mem s hs => exact ⟨hs.1, Subgroup.subset_closure hs.2⟩
      | one => exact ⟨W.one_mem, Subgroup.one_mem _⟩
      | mul a b _ _ ha hb => obtain ⟨a1, a2⟩ := ha; obtain ⟨b1, b2⟩ := hb; exact ⟨W.mul_mem a1 b1, Subgroup.mul_mem _ a2 b2⟩
      | inv a _ ha => obtain ⟨a1, a2⟩ := ha; exact ⟨W.inv_mem a1, Subgroup.inv_mem _ a2⟩
    obtain ⟨_, h2⟩ := h1 g.1 (by rw [hW.gen]; exact h)
    exact h2
  refl := by
    rintro s ⟨β, hβ⟩
    have hinv : ∀ x, cmat (s⁻¹ : W).1 *ᵥ x = cmat s.1 *ᵥ x := by
      have h1 : ∀ x : EV n, s.1 (s.1 x) = x := by
        intro x
        have hb : ⟪β, β⟫ ≠ 0 := fun h => hβ.1 (inner_self_eq_zero.mp h)
        rw [hβ.2, hβ.2, inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hb]
        rw [show 2 * (⟪β, x⟫ - 2 * ⟪β, x⟫) / ⟪β, β⟫ = -(2 * ⟪β, x⟫ / ⟪β, β⟫) by ring, neg_smul]; abel
      have h2 : s⁻¹ = s := inv_eq_of_mul_eq_one_left (Subtype.ext (LinearIsometryEquiv.ext h1))
      rw [h2]; exact fun _ => rfl
    let l : MvPolynomial (Fin n) ℂ := ∑ k, C (cr β.ofLp k) * X k
    have hl : ∀ x, eval x l = cr β.ofLp ⬝ᵥ x := fun x => by simp [l, dotProduct]
    have hb : cr β.ofLp ⬝ᵥ cr β.ofLp ≠ 0 := by
      rw [cr_dot, ← inner_dot]; exact_mod_cast fun h => hβ.1 (inner_self_eq_zero.mp h)
    refine ⟨l, IsHomogeneous.sum _ _ _ fun k _ => ?_, fun h => ?_, fun i => ⟨C (-(2 / (cr β.ofLp ⬝ᵥ cr β.ofLp)) * cr β.ofLp i), pext fun x => ?_⟩⟩
    · have := (isHomogeneous_C (Fin n) (cr β.ofLp k)).mul (isHomogeneous_X ℂ k)
      rwa [zero_add] at this
    · apply hb; rw [← hl, h, map_zero]
    · change eval x (Tact W s (X i) - X i) = _
      rw [map_sub, Tact_eval, hinv, creflG hβ, map_mul, hl, eval_C, eval_X, eval_X]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- PROVED -/
theorem chevalleyThm : ChevalleyThm := by
  intro n W hW
  haveI := hW.fin
  letI := Fintype.ofFinite W
  obtain ⟨p, d, h1, h2, h3, h4, h5⟩ := Chev.chevalley (ract hW)
  have hT : ∀ (g : W) f x, eval x ((ract hW).T g f) = eval (cmat (g⁻¹ : W).1 *ᵥ x) f := fun g f x => Tact_eval g f x
  refine ⟨p, d, h1, h2, fun g hg x j => ?_, h4, fun f hf => h5 f fun g => pext fun x => ?_⟩
  · have := hT (⟨g, hg⟩⁻¹ : W) (p j) x
    rw [h3 j, inv_inv] at this; exact this.symm
  · rw [hT]; exact hf _ (g⁻¹ : W).2 x

/-- PROVED -/
theorem steinbergW {c : W} (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) (y : Fin n → ℂ) (g : EV n ≃ₗᵢ[ℝ] EV n) (hg : g ∈ W) (h : cmat g *ᵥ y = y) :
    g ∈ Subgroup.closure {s | s ∈ W ∧ IsRefl s ∧ cmat s *ᵥ y = y} := by
  haveI := hW.fin
  obtain ⟨α, s, hs, -⟩ := cox_sys hc
  have h1 := hs.stein y ⟨g, hg⟩ h
  have h2 : ∀ x : W, x ∈ Subgroup.closure {t : W | cmat t.1 *ᵥ y = y ∧ ∃ β ∈ hs.Rt, IsReflIn β t.1} → x.1 ∈ Subgroup.closure {s | s ∈ W ∧ IsRefl s ∧ cmat s *ᵥ y = y} := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem t ht => obtain ⟨h3, β, -, h4⟩ := ht; exact Subgroup.subset_closure ⟨t.2, ⟨β, h4⟩, h3⟩
    | one => exact Subgroup.one_mem _
    | mul a b _ _ ha hb => exact Subgroup.mul_mem _ ha hb
    | inv a _ ha => exact Subgroup.inv_mem _ ha
  exact h2 _ h1

end NCL

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter NCCount

open scoped ComplexOrder TensorProduct RealInnerProductSpace

namespace NCL

variable {n : ℕ}

theorem refLen_cod {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} [Fintype W] (D : Dat (Fin n) W) (hρ : D.ρ = matH W) (g : W) : refLen W g = D.cod g := by
  have h : ∀ t : W, IsRefl t.1 ↔ ∃ α, D.IsRt t α := fun t => by
    rw [isRefl_mat]; unfold Dat.IsRt; rw [hρ]; rfl
  obtain ⟨l, l1, l2, l3⟩ := D.carter g
  refine le_antisymm (Nat.sInf_le ⟨l, l1, fun t ht => (h t).mpr (l2 t ht), l3⟩) ?_
  refine le_csInf ⟨_, l, l1, fun t ht => (h t).mpr (l2 t ht), l3⟩ ?_
  rintro k ⟨l', rfl, h2, h3⟩
  rw [← h3]; exact Dat.cod_list l' fun t ht => (h t).mp (h2 t ht)

theorem park_iff {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} [Fintype W] (D : Dat (Fin n) W) (hρ : D.ρ = matH W) {c : W} (hc : D.c = c) (M : ℕ) :
    Park W c M = D.PkD M := by
  ext a
  have h1 : ∀ u x : W, coset W u x = {g | ∃ t, D.fixS x ≤ D.fixS t ∧ g = u * t} := by
    intro u x
    have h2 : ∀ t : W, (∀ v : EV n, x.1 v = v → t.1 v = v) ↔ D.fixS x ≤ D.fixS t := by
      intro t
      rw [Dat.fix_le_iff, hρ]
      constructor
      · intro h y hy
        have h3 : x.1 (WithLp.toLp 2 y) = WithLp.toLp 2 y := WithLp.ofLp_injective 2 (by rw [← mat_ofLp]; exact hy)
        have h4 := congrArg WithLp.ofLp (h _ h3)
        rw [← mat_ofLp] at h4; exact h4
      · intro h v hv
        have h3 := h v.ofLp (by change mat x.1 *ᵥ _ = _; rw [mat_ofLp, hv])
        change mat t.1 *ᵥ _ = _ at h3
        rw [mat_ofLp] at h3; exact WithLp.ofLp_injective 2 h3
    unfold coset
    ext g; simp only [Set.mem_setOf_eq, h2]
  unfold Park Dat.PkD Dat.Len
  simp only [Set.mem_setOf_eq, h1, refLen_cod D hρ, hc, finrank_euclideanSpace, Fintype.card_fin]
  rfl

end NCL

end

section

open Metric Set Filter Topology Bornology

open scoped Matrix Matrix.Norms.Operator

noncomputable section

namespace NCL.Rg

open TauCeti.RiemannSurface.MeromorphicFunction Matrix

theorem anM_diff {m : ℕ} {f : ℂ → Matrix (Fin m) (Fin m) ℂ} {O : Set ℂ} (hO : IsOpen O) (h : ∀ z ∈ O, NCL.AnM f z) : DifferentiableOn ℂ f O :=
  differentiableOn_matrix_iff.mpr fun i j z hz => (h z hz i j).differentiableAt.differentiableWithinAt

theorem diff_anM {m : ℕ} {f : ℂ → Matrix (Fin m) (Fin m) ℂ} {O : Set ℂ} (hO : IsOpen O) (h : DifferentiableOn ℂ f O) {z : ℂ} (hz : z ∈ O) : NCL.AnM f z :=
  fun i j => (differentiableOn_matrix_iff.mp h i j).analyticAt (hO.mem_nhds hz)

theorem anM_congr {m : ℕ} {f f' : ℂ → Matrix (Fin m) (Fin m) ℂ} {z : ℂ} (h : NCL.AnM f z) (he : f' =ᶠ[𝓝 z] f) : NCL.AnM f' z :=
  fun i j => (h i j).congr (he.mono fun w hw => by change f w i j = f' w i j; rw [hw])

theorem bgFin (m : ℕ) (ι : Type) (U : ι → Set ℂ) (i0 : ι) (R : ℝ) (g : ι → ι → ℂ → Matrix (Fin m) (Fin m) ℂ)
    (hR : 0 < R) (hU : ∀ i, IsOpen (U i)) (hc : ∀ z, ∃ i, z ∈ U i) (hi0 : U i0 = {z | R < ‖z‖})
    (hga : ∀ i j z, z ∈ U i → z ∈ U j → NCL.AnM (g i j) z) (hg1 : ∀ i z, z ∈ U i → g i i z = 1)
    (hgc : ∀ i j k z, z ∈ U i → z ∈ U j → z ∈ U k → g i j z * g j k z = g i k z) :
    ∃ (e : Fin m → ℤ) (φ : ι → ℂ → Matrix (Fin m) (Fin m) ℂ) (H : ℂ → Matrix (Fin m) (Fin m) ℂ),
      (∀ i z, z ∈ U i → NCL.AnM (φ i) z ∧ IsUnit (φ i z).det) ∧ (∀ i j z, z ∈ U i → z ∈ U j → g i j z * φ j z = φ i z) ∧
      NCL.AnM H 0 ∧ IsUnit (H 0).det ∧ ∀ z ∈ U i0, φ i0 z = H z⁻¹ * diagonal (fun k => z ^ e k) := by
  classical
  have ud : ∀ {A : Matrix (Fin m) (Fin m) ℂ}, IsUnit A ↔ IsUnit A.det := Matrix.isUnit_iff_isUnit_det _
  have hgu : ∀ i j z, z ∈ U i → z ∈ U j → IsUnit (g i j z) := fun i j z h1 h2 =>
    Units.isUnit ⟨g i j z, g j i z, by rw [hgc i j i z h1 h2 h1, hg1 i z h1], by rw [hgc j i j z h2 h1 h2, hg1 j z h2]⟩
  have hgd : ∀ i j z, z ∈ U i → z ∈ U j → DifferentiableAt ℂ (g i j) z := fun i j z h1 h2 =>
    (anM_diff ((hU i).inter (hU j)) fun w hw => hga i j w hw.1 hw.2).differentiableAt (((hU i).inter (hU j)).mem_nhds ⟨h1, h2⟩)
  obtain ⟨η, hη, ψ, p1, p2⟩ := Fr.square hU hc hgu hgd hgc (show 0 < R + 1 by linarith)
  set O := oR (-(R + 1) - η) (R + 1 + η) (-(R + 1) - η) (R + 1 + η) with hO
  have hOo : IsOpen O := oR_open _ _ _ _
  have hball : ball (0 : ℂ) (R + 1) ⊆ O := fun z hz => by
    have h1 := mem_ball_zero_iff.mp hz
    have h2 := abs_lt.mp ((Complex.abs_re_le_norm z).trans_lt h1)
    have h3 := abs_lt.mp ((Complex.abs_im_le_norm z).trans_lt h1)
    exact ⟨by linarith [h2.1], by linarith [h2.2], by linarith [h3.1], by linarith [h3.2]⟩
  have hm0 : ∀ z : ℂ, R < ‖z‖ → z ∈ U i0 := fun z hz => by rw [hi0]; exact hz
  obtain ⟨k, Gp, Gm, a1, a2, a3, a4, a5⟩ := exists_birkhoff_factorization_on_annulus hR (show R < R + 1 by linarith) (G := ψ i0)
    (fun w hw => (p1 i0 w (hm0 w hw.1) (hball (mem_ball_zero_iff.mpr hw.2))).1.differentiableWithinAt)
    (fun w h1 h2 => (p1 i0 w (hm0 w h1) (hball (mem_ball_zero_iff.mpr h2))).2)
  let D : ℂ → Matrix (Fin m) (Fin m) ℂ := fun z => diagonal fun j => z ^ k j
  let A : ι → ℂ → Matrix (Fin m) (Fin m) ℂ := fun i z => ψ i z * (Gp z)⁻¹
  let B : ι → ℂ → Matrix (Fin m) (Fin m) ℂ := fun i z => g i i0 z * Gm z⁻¹ * D z
  let φ : ι → ℂ → Matrix (Fin m) (Fin m) ℂ := fun i z => if ‖z‖ < R + 1 then A i z else B i z
  have hAB : ∀ i z, z ∈ U i → R < ‖z‖ → ‖z‖ < R + 1 → A i z = B i z := by
    intro i z hi h1 h2
    have hb := mem_ball_zero_iff.mpr h2
    change ψ i z * (Gp z)⁻¹ = _
    rw [← p2 i i0 z hi (hm0 z h1) (hball hb), a5 z h1 h2, ← Matrix.mul_assoc, Matrix.mul_assoc _ (Gp z), mul_inv_u (a2 z hb), Matrix.mul_one, ← Matrix.mul_assoc]
  have hφB : ∀ i z, z ∈ U i → R < ‖z‖ → φ i z = B i z := fun i z hi h1 => by
    by_cases h2 : ‖z‖ < R + 1
    · exact (if_pos h2).trans (hAB i z hi h1 h2)
    · exact if_neg h2
  have hinv : ∀ z : ℂ, R < ‖z‖ → z⁻¹ ∈ ball (0 : ℂ) R⁻¹ := fun z hz => by
    rw [mem_ball_zero_iff, norm_inv]; exact inv_strictAnti₀ hR hz
  refine ⟨k, φ, Gm, fun i z hi => ?_, fun i j z hi hj => ?_, diff_anM isOpen_ball a3 (mem_ball_self (inv_pos.mpr hR)), ud.mp (a4 0 (mem_ball_self (inv_pos.mpr hR))), fun z hz => ?_⟩
  · by_cases h2 : ‖z‖ < R + 1
    · have hb := mem_ball_zero_iff.mpr h2
      have ho : IsOpen (U i ∩ ball (0 : ℂ) (R + 1)) := (hU i).inter isOpen_ball
      have h3 : DifferentiableOn ℂ (A i) (U i ∩ ball (0 : ℂ) (R + 1)) := by
        refine DifferentiableOn.mul (fun w hw => (p1 i w hw.1 (hball hw.2)).1.differentiableWithinAt) ?_
        exact differentiableOn_matrix_inv (a1.mono inter_subset_right) fun w hw => a2 w hw.2
      refine ⟨anM_congr (diff_anM ho h3 ⟨hi, hb⟩) ?_, ?_⟩
      · filter_upwards [isOpen_ball.mem_nhds hb] with w hw
        exact if_pos (mem_ball_zero_iff.mp hw)
      · rw [show φ i z = A i z from if_pos h2]
        exact ud.mp ((p1 i z hi (hball hb)).2.mul (inv_u (a2 z hb)))
    · have h1 : R < ‖z‖ := by linarith
      have ho : IsOpen (U i ∩ {w : ℂ | R < ‖w‖}) := (hU i).inter (isOpen_lt continuous_const continuous_norm)
      have hz0 : ∀ w : ℂ, R < ‖w‖ → w ≠ 0 := fun w hw h0 => by rw [h0, norm_zero] at hw; linarith
      have h3 : DifferentiableOn ℂ (B i) (U i ∩ {w : ℂ | R < ‖w‖}) := by
        have h4 : DifferentiableOn ℂ (g i i0) (U i ∩ {w : ℂ | R < ‖w‖}) := fun w hw => (hgd i i0 w hw.1 (hm0 w hw.2)).differentiableWithinAt
        refine (h4.mul ?_).mul ?_
        · exact a3.comp (fun w hw => (differentiableAt_inv (hz0 w hw.2)).differentiableWithinAt) fun w hw => hinv w hw.2
        · refine differentiableOn_matrix_iff.mpr fun a b w hw => ?_
          by_cases hab : a = b
          · subst hab
            have : (fun w : ℂ => D w a a) = fun w => w ^ k a := by funext w; exact diagonal_apply_eq _ _
            rw [this]; exact (differentiableAt_zpow.mpr (Or.inl (hz0 w hw.2))).differentiableWithinAt
          · have : (fun w : ℂ => D w a b) = fun _ => 0 := by funext w; exact diagonal_apply_ne _ hab
            rw [this]; exact differentiableWithinAt_const _
      refine ⟨anM_congr (diff_anM ho h3 ⟨hi, h1⟩) ?_, ?_⟩
      · filter_upwards [ho.mem_nhds ⟨hi, h1⟩] with w hw
        exact hφB i w hw.1 hw.2
      · rw [hφB i z hi h1]
        refine ud.mp (((hgu i i0 z hi (hm0 z h1)).mul (a4 _ (hinv z h1))).mul (ud.mpr ?_))
        rw [det_diagonal]
        exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun a _ => zpow_ne_zero _ (hz0 z h1))
  · by_cases h2 : ‖z‖ < R + 1
    · rw [show φ i z = A i z from if_pos h2, show φ j z = A j z from if_pos h2]
      change g i j z * (ψ j z * (Gp z)⁻¹) = ψ i z * (Gp z)⁻¹
      rw [← Matrix.mul_assoc, p2 i j z hi hj (hball (mem_ball_zero_iff.mpr h2))]
    · have h1 : R < ‖z‖ := by linarith
      rw [hφB i z hi h1, hφB j z hj h1]
      change g i j z * (g j i0 z * Gm z⁻¹ * D z) = g i i0 z * Gm z⁻¹ * D z
      rw [← hgc i j i0 z hi hj (hm0 z h1)]; simp only [Matrix.mul_assoc]
  · have h1 : R < ‖z‖ := by rw [hi0] at hz; exact hz
    rw [hφB i0 z hz h1]
    change g i0 i0 z * Gm z⁻¹ * D z = _
    rw [hg1 i0 z hz, Matrix.one_mul]

end NCL.Rg

namespace NCL

open Matrix

theorem bgSplit : BGSplit := by
  intro σ _ _ ι U i0 R g hR hU hc hi0 hga hg1 hgc
  let e := Fintype.equivFin σ
  obtain ⟨k, φ, H, h1, h2, h3, h4, h5⟩ := Rg.bgFin (Fintype.card σ) ι U i0 R (fun i j z => (g i j z).submatrix e.symm e.symm) hR hU hc hi0
    (fun i j z hi hj a b => hga i j z hi hj _ _) (fun i z hi => by rw [hg1 i z hi]; exact submatrix_one_equiv _)
    (fun i j k z hi hj hk => by rw [submatrix_mul_equiv, hgc i j k z hi hj hk])
  have back : ∀ A : Matrix σ σ ℂ, (A.submatrix e.symm e.symm).submatrix e e = A := fun A => by ext a b; simp
  refine ⟨fun s => k (e s), fun i z => (φ i z).submatrix e e, fun z => (H z).submatrix e e, fun i z hi => ⟨fun a b => (h1 i z hi).1 _ _, ?_⟩, fun i j z hi hj => ?_, fun a b => h3 _ _, ?_, fun z hz => ?_⟩
  · rw [det_submatrix_equiv_self]; exact (h1 i z hi).2
  · have := congrArg (fun A => A.submatrix e e) (h2 i j z hi hj)
    change ((g i j z).submatrix e.symm e.symm * φ j z).submatrix e e = (φ i z).submatrix e e at this
    change g i j z * (φ j z).submatrix e e = (φ i z).submatrix e e
    rw [← this, ← submatrix_mul_equiv _ _ _ e, back]
  · rw [det_submatrix_equiv_self]; exact h4
  · have h6 : (diagonal fun s => z ^ k (e s)) = (diagonal fun a => z ^ k a).submatrix e e := by rw [submatrix_diagonal_equiv]; rfl
    rw [h6, submatrix_mul_equiv]
    change (φ i0 z).submatrix e e = _
    rw [h5 z hz]

end NCL

end

end

