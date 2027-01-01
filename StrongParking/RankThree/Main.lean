/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.RankThree.System
public import StrongParking.RankThree.Pencil

/-! # The pencil of systems and its member with a multiple fixed point -/

@[expose] public section

namespace StrongParking.RankThree

open MvPolynomial Matrix Module NCL NCL.CRG

variable {W : Type} [Group W] [Fintype W] (D : CDat (Fin 3) W)

section family

variable (i j : Fin 3) (w0 : ℂ) (m : ℕ)

/-- the coefficient vector `(u f, v g + u w0 f ^ m)` -/
noncomputable def qv (u v : ℂ) (x : V3) : V3 := (u * eval x (D.p i)) • Pi.single i 1 + (v * eval x (D.p j) + u * w0 * eval x (D.p i) ^ m) • Pi.single j 1

/-- the field of the coefficient vector -/
noncomputable def Rp (u v : ℂ) (s : Fin 3) : S3 := C u * D.p i * D.q i s + (C v * D.p j + C (u * w0) * D.p i ^ m) * D.q j s

theorem eval_Rp (u v : ℂ) (x : V3) : (fun s => eval x (Rp D i j w0 m u v s)) = D.Tm x *ᵥ qv D i j w0 m u v x := by
  funext s
  rw [qv, mulVec_add, mulVec_smul, mulVec_smul, mulVec_single_one, mulVec_single_one]
  simp [Rp, CDat.Tm]

variable {i j w0 m}

theorem Rp_hom (hw : w0 = 0 ∨ D.d i * m = D.d j) (u v : ℂ) (s : Fin 3) : (Rp D i j w0 m u v s).IsHomogeneous (D.h + 1) := by
  have h1 := D.d_le i; have h2 := D.d_le j
  have e1 : (D.p i * D.q i s).IsHomogeneous (D.h + 1) := by
    have := (D.hom i).mul (D.qhom i s); rwa [show D.d i + (D.h + 1 - D.d i) = D.h + 1 by omega] at this
  have e2 : (D.p j * D.q j s).IsHomogeneous (D.h + 1) := by
    have := (D.hom j).mul (D.qhom j s); rwa [show D.d j + (D.h + 1 - D.d j) = D.h + 1 by omega] at this
  have hC : ∀ (c : ℂ) {P : S3}, P.IsHomogeneous (D.h + 1) → (C c * P).IsHomogeneous (D.h + 1) := fun c P hP => by
    have := (isHomogeneous_C (Fin 3) c).mul hP; rwa [zero_add] at this
  have e3 : (C (u * w0) * (D.p i ^ m * D.q j s)).IsHomogeneous (D.h + 1) := by
    rcases hw with rfl | hw
    · rw [mul_zero, map_zero, zero_mul]; exact isHomogeneous_zero _ _ _
    · refine hC _ ?_
      have := ((D.hom i).pow m).mul (D.qhom j s); rwa [hw, show D.d j + (D.h + 1 - D.d j) = D.h + 1 by omega] at this
  have : Rp D i j w0 m u v s = C u * (D.p i * D.q i s) + C v * (D.p j * D.q j s) + C (u * w0) * (D.p i ^ m * D.q j s) := by rw [Rp]; ring
  rw [this]; exact ((hC u e1).add (hC v e2)).add e3

variable (i j w0 m)

/-- the radial coefficient -/
noncomputable def ze (u v γ : ℂ) : S3 :=
  C (-(1 / (3 * (D.h : ℂ)))) * (aeval D.p (Kp D i) * (C u * D.p i) + aeval D.p (Kp D j) * (C v * D.p j + C (u * w0) * D.p i ^ m)) + C γ * aeval D.p (psi D)

/-- the system -/
noncomputable def TT (u v γ : ℂ) (s : Fin 3) : S3 := Rp D i j w0 m u v s + ze D i j w0 m u v γ * X s

theorem eval_TT (u v γ : ℂ) (x : V3) : (fun s => eval x (TT D i j w0 m u v γ s)) = D.Tm x *ᵥ qv D i j w0 m u v x + eval x (ze D i j w0 m u v γ) • x := by
  rw [← eval_Rp]; funext s; simp [TT]

variable {i j w0 m}

theorem ze_hom (hw : w0 = 0 ∨ D.d i * m = D.d j) (u v γ : ℂ) : (ze D i j w0 m u v γ).IsHomogeneous D.h := by
  refine NCL.hom_of_eval fun x => ?_
  have hP : D.P ((2 : ℂ) • x) = D.sc 2 (D.P x) := D.P_smul 2 x
  have h1 : ∀ k, eval ((2 : ℂ) • x) (D.p k) = 2 ^ D.d k * eval x (D.p k) := fun k => hsc (D.hom k) 2 x
  simp only [ze, map_add, map_mul, eval_C, eval_aeval, map_pow]
  change _ * (eval (D.P ((2 : ℂ) • x)) _ * _ + eval (D.P ((2 : ℂ) • x)) _ * _) + _ * eval (D.P ((2 : ℂ) • x)) _ =
    _ * (_ * (eval (D.P x) _ * _ + eval (D.P x) _ * _) + _ * eval (D.P x) _)
  rw [hP, psi_sc, h1, h1]
  have h2 := Kp_sc D (D.P x) i
  have h3 := Kp_sc D (D.P x) j
  have h4 : u * w0 * (2 ^ D.d i * eval x (D.p i)) ^ m = 2 ^ D.d j * (u * w0 * eval x (D.p i) ^ m) := by
    rcases hw with rfl | hw
    · simp
    · rw [mul_pow, ← pow_mul, hw]; ring
  rw [h4]
  linear_combination (-(1 / (3 * (D.h : ℂ))) * (u * eval x (D.p i))) * h2 + (-(1 / (3 * (D.h : ℂ))) * (v * eval x (D.p j) + u * w0 * eval x (D.p i) ^ m)) * h3

theorem TT_hom (hw : w0 = 0 ∨ D.d i * m = D.d j) (u v γ : ℂ) (s : Fin 3) : (TT D i j w0 m u v γ s).IsHomogeneous (D.h + 1) :=
  (Rp_hom D hw u v s).add ((ze_hom D hw u v γ).mul (isHomogeneous_X _ _))

theorem TT_act (u v γ : ℂ) (w : W) (x : V3) : (fun s => eval (D.act w x) (TT D i j w0 m u v γ s)) = D.act w fun s => eval x (TT D i j w0 m u v γ s) := by
  have h := D.P_act w x
  have h1 : ∀ k, eval (D.act w x) (D.p k) = eval x (D.p k) := fun k => congrFun h k
  have h2 : ∀ Q : S3, eval (D.act w x) (aeval D.p Q) = eval x (aeval D.p Q) := fun Q => by
    rw [eval_aeval, eval_aeval]; exact congrArg (fun z => eval z Q) h
  have h3 : eval (D.act w x) (ze D i j w0 m u v γ) = eval x (ze D i j w0 m u v γ) := by
    simp only [ze, map_add, map_mul, eval_C, h2, h1, map_pow]
  have h4 : qv D i j w0 m u v (D.act w x) = qv D i j w0 m u v x := by rw [qv, qv, h1, h1]
  rw [eval_TT, eval_TT, h3, h4, D.Tm_act, ← mulVec_mulVec, map_add, map_smul]; rfl

/-- the full coefficient vector of a system vanishes only at `0` -/
theorem al_zero (hij : i ≠ j) (hi : i ≠ D.last) (hj : j ≠ D.last) (hm : 1 ≤ m) {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) {c : ℂ} {x : V3}
    (h : qv D i j w0 m u v x + c • D.e = 0) : eval x (D.p i) = 0 ∧ eval x (D.p j) = 0 ∧ c = 0 := by
  have h1 := congrFun h i
  have h2 := congrFun h j
  have h3 := congrFun h D.last
  simp [qv, CDat.e, hij, hi, hu] at h1
  simp [qv, CDat.e, hj, h1, show m ≠ 0 by omega, hv] at h2
  simp [qv, CDat.e, hi.symm, hj.symm] at h3
  exact ⟨h1, h2, h3⟩

/-- two members of the family have no common zero `≠ 0` -/
theorem no_two (hij : i ≠ j) (hi : i ≠ D.last) (hj : j ≠ D.last) (hm : 1 ≤ m) {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) {γ γ' : ℂ} (hγ : γ ≠ γ') {x : V3} (hx : x ≠ 0)
    (h1 : (fun s => eval x (TT D i j w0 m u v γ s)) = 0) (h2 : (fun s => eval x (TT D i j w0 m u v γ' s)) = 0) : False := by
  have hh : (D.h : ℂ) ≠ 0 := by exact_mod_cast D.h_pos.ne'
  have hze : ∀ γ, eval x (ze D i j w0 m u v γ) = eval x (ze D i j w0 m u v 0) + γ * eval (D.P x) (psi D) := fun γ => by
    simp only [ze, map_add, map_mul, eval_C, eval_aeval]; change _ + γ * eval (D.P x) (psi D) = _; ring
  have hpsi : eval (D.P x) (psi D) = 0 := by
    have h3 : ((γ - γ') * eval (D.P x) (psi D)) • x = 0 := by
      have h4 := h1.trans h2.symm
      rw [eval_TT, eval_TT, hze γ, hze γ'] at h4
      have h5 := add_left_cancel h4
      rw [← sub_eq_zero, ← sub_smul] at h5
      rw [← h5]; congr 1; ring
    exact (mul_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right hx)).resolve_left (sub_ne_zero.mpr hγ)
  have hPx : D.P x ≠ 0 := fun h => hx (D.P_eq_zero h)
  set c := eval x (ze D i j w0 m u v γ) with hc
  have h3 : D.Tm x *ᵥ (qv D i j w0 m u v x + c • D.e) = 0 := by rw [mulVec_add, mulVec_smul, D.Tm_e, ← eval_TT]; exact h1
  have hK : c * (3 * (D.h : ℂ)) + (eval (D.P x) (Kp D i) * (u * eval x (D.p i)) + eval (D.P x) (Kp D j) * (v * eval x (D.p j) + u * w0 * eval x (D.p i) ^ m)) = 0 := by
    have : c = -(1 / (3 * (D.h : ℂ))) * (eval (D.P x) (Kp D i) * (u * eval x (D.p i)) + eval (D.P x) (Kp D j) * (v * eval x (D.p j) + u * w0 * eval x (D.p i) ^ m)) + γ * eval (D.P x) (psi D) := by
      rw [hc]; simp only [ze, map_add, map_mul, eval_C, eval_aeval, map_pow]; rfl
    rw [this, hpsi]; field_simp; ring
  have h4 := trace_kill D hPx (by rw [← eval_psi]; exact hpsi) (D.Bx x _ h3) (by
    rw [mulVec_add, mulVec_smul, D.eta_e, smul_smul, D.Ud_add, D.Ud_smul, D.Ud_e, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, ← eval_Kp, sum3 hij hi hj, Fintype.card_fin, smul_eq_mul]
    have e1 : qv D i j w0 m u v x i = u * eval x (D.p i) := by simp [qv, hij]
    have e2 : qv D i j w0 m u v x j = v * eval x (D.p j) + u * w0 * eval x (D.p i) ^ m := by simp [qv, hij.symm]
    have e3 : qv D i j w0 m u v x D.last = 0 := by simp [qv, hi.symm, hj.symm]
    rw [e1, e2, e3]; push_cast; linear_combination hK)
  obtain ⟨e1, e2, -⟩ := al_zero D hij hi hj hm hu hv h4
  obtain ⟨hU, hP⟩ := U_axis D hij hi hj e1 e2
  rw [eval_psi, hU, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Fintype.card_fin] at hpsi
  have : D.P x D.last = 0 := (mul_eq_zero.mp hpsi).resolve_right (by norm_num)
  exact hPx (by rw [hP, this, zero_smul])

/-- **The system criterion**: if the field of `(u, v)` is radial on no mirror, then some member of the family has the only zero `0`. -/
theorem exists_system (hij : i ≠ j) (hi : i ≠ D.last) (hj : j ≠ D.last) (hm : 1 ≤ m) (hw : w0 = 0 ∨ D.d i * m = D.d j) {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hgood : ∀ y, finrank ℂ (D.Fx y) = 2 → ¬ ∀ x ∈ D.Fx y, ∃ s : ℂ, D.Tm x *ᵥ qv D i j w0 m u v x = s • x) :
    ∃ γ, ∀ x, (fun s => eval x (TT D i j w0 m u v γ s)) = 0 → x = 0 := by
  classical
  have hrep : ∀ V : Set.range D.Fx, ∃ S : Set V3, S.Finite ∧ ∀ x, D.Fx x = V.1 → x ≠ 0 → D.Fx x ≠ ⊤ → (∃ s : ℂ, D.Tm x *ᵥ qv D i j w0 m u v x = s • x) →
      ∃ y ∈ S, ∃ c : ℂ, c ≠ 0 ∧ x = c • y := by
    rintro ⟨_, y, rfl⟩
    have h3 := Submodule.finrank_le (D.Fx y)
    rw [fin3] at h3
    by_cases h2 : finrank ℂ (D.Fx y) = 2
    · obtain ⟨S, hS, h⟩ := rep2 h2 (R := Rp D i j w0 m u v) (N := D.h + 1) (Rp_hom D hw u v) (by simp only [eval_Rp]; exact hgood y h2)
      refine ⟨S, hS, fun x hx hx0 _ hr => h x ((show D.Fx x = D.Fx y from hx) ▸ self_Fx D x) hx0 (by rw [eval_Rp]; exact hr)⟩
    by_cases h1 : finrank ℂ (D.Fx y) = 1
    · obtain ⟨⟨z, hz⟩, hz0, hz1⟩ := finrank_eq_one_iff'.mp h1
      refine ⟨{z}, Set.finite_singleton z, fun x hx hx0 _ _ => ⟨z, rfl, ?_⟩⟩
      obtain ⟨c, hc⟩ := hz1 ⟨x, (show D.Fx x = D.Fx y from hx) ▸ self_Fx D x⟩
      have hc' : c • z = x := congrArg Subtype.val hc
      exact ⟨c, fun h => hx0 (by rw [← hc', h, zero_smul]), hc'.symm⟩
    · refine ⟨∅, Set.finite_empty, fun x hx' hx0 ht _ => absurd ?_ hx0⟩
      have hx : D.Fx x = D.Fx y := hx'
      have h4 : finrank ℂ (D.Fx y) ≠ 3 := fun h => ht (by rw [hx]; exact Submodule.eq_top_of_finrank_eq (by rw [h, fin3]))
      have h5 : D.Fx y = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      have := self_Fx D x; rw [hx, h5, Submodule.mem_bot] at this; exact this
  have hfin : (Set.range D.Fx).Finite := by
    refine Set.Finite.subset (Set.finite_range fun S : Set W => (⨅ w ∈ S, fx D w : Submodule ℂ V3)) ?_
    rintro _ ⟨y, rfl⟩
    refine ⟨{w | D.act w y = y}, ?_⟩
    ext u; simp only [Submodule.mem_iInf, mem_fx, mem_Fx]; rfl
  have := hfin.to_subtype
  choose S hS hrepS using hrep
  have hB : (⋃ V, ⋃ y ∈ {y : V3 | y ∈ S V ∧ y ≠ 0}, {γ | (fun s => eval y (TT D i j w0 m u v γ s)) = 0}).Finite := by
    refine Set.finite_iUnion fun V => Set.Finite.biUnion (Set.Finite.subset (s := S V) (t := {y : V3 | y ∈ S V ∧ y ≠ 0}) (hS V) (fun y hy => hy.1)) fun y hy => ?_
    refine Set.Subsingleton.finite fun γ h γ' h' => ?_
    by_contra hne
    exact no_two D hij hi hj hm hu hv hne hy.2 h h'
  obtain ⟨γ, hγ⟩ := (hB.union (Set.finite_singleton 0)).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, not_or, Set.mem_iUnion, not_exists, Set.mem_singleton_iff] at hγ
  refine ⟨γ, fun x hx => ?_⟩
  by_contra hx0
  have hhom : ∀ (c : ℂ) y, (fun s => eval (c • y) (TT D i j w0 m u v γ s)) = c ^ (D.h + 1) • fun s => eval y (TT D i j w0 m u v γ s) := fun c y => by
    funext s; exact hsc (TT_hom D hw u v γ s) c y
  have hx' := hx
  rw [eval_TT] at hx
  by_cases ht : D.Fx x = ⊤
  · have h1 := D.finrank_ker_Tm x
    rw [ht, finrank_top, fin3] at h1
    have h2 : LinearMap.ker (D.Tm x).mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp (by rw [h1]; rfl)
    have h3 : qv D i j w0 m u v x + eval x (ze D i j w0 m u v γ) • D.e = 0 := by
      have : qv D i j w0 m u v x + eval x (ze D i j w0 m u v γ) • D.e ∈ LinearMap.ker (D.Tm x).mulVecLin := by
        rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_add, mulVec_smul, D.Tm_e]; exact hx
      rwa [h2, Submodule.mem_bot] at this
    obtain ⟨e1, e2, e3⟩ := al_zero D hij hi hj hm hu hv h3
    obtain ⟨hU, hP⟩ := U_axis D hij hi hj e1 e2
    have h4 : eval (D.P x) (psi D) = 0 := by
      simp only [ze, map_add, map_mul, eval_C, eval_aeval, map_pow, e1, e2, zero_pow (show m ≠ 0 by omega), mul_zero, add_zero, zero_add] at e3
      exact (mul_eq_zero.mp e3).resolve_left hγ.2
    rw [eval_psi, hU, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Fintype.card_fin] at h4
    have : D.P x D.last = 0 := (mul_eq_zero.mp h4).resolve_right (by norm_num)
    exact hx0 (D.P_eq_zero (by rw [hP, this, zero_smul]))
  · obtain ⟨y, hy, c, hc, hxy⟩ := hrepS ⟨D.Fx x, x, rfl⟩ x rfl hx0 ht ⟨-eval x (ze D i j w0 m u v γ), by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hx⟩
    have hy0 : y ≠ 0 := fun h => hx0 (by rw [hxy, h, smul_zero])
    refine hγ.1 ⟨D.Fx x, x, rfl⟩ y ⟨hy, hy0⟩ ?_
    rw [hxy, hhom] at hx'
    exact (smul_eq_zero.mp hx').resolve_left (pow_ne_zero _ hc)

end family

end StrongParking.RankThree
