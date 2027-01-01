/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.G29Corollary
public import StrongParking.Remarks.GramCorollary
public import StrongParking.Remarks.S12_7_Converse
public import StrongParking.Remarks.S12_7b
public import StrongParking.RankThree.NotReduced

@[expose] public section
set_option autoImplicit false

/-!
# Corollary 12.10 for the four named groups, and Remark 12.8

Place: the paper "The Strong Parking Conjecture for reflection groups", Section 12.

## Printed text

Corollary 12.10: "Let `W` be `G_29`, `G_32`, `G_33` or `G_34`. Then there is a system of degree `h + 1` that is not reduced."
Remark 12.8: "Let `n = 3`, and let `W` be not real. For `k ≥ 2` Proposition 12.5 gives a nonreduced system. For `k = 1` there is one also. By the classification [69] and [8, Theorem 2.4] these groups are `G(d,1,3)` and `G(d,d,3)` with `d ≥ 3`, for which we have Example 12.7, and `G_24`, `G_25`, `G_26` and `G_27`.
[…] So for `n = 3` there is a nonreduced system for every `W` with (D) that is not real and every `k ≥ 1`."

## Hand proof

(1) Let `G = g W g⁻¹`. If `f_i` are basic invariants and `ξ_j` basic fields for `G`, then `f_i(gx)` and `g⁻¹ ξ_j(gx)` are those for `W`, of the same degrees. `1 - g w g⁻¹ = g (1 - w) g⁻¹`, so reflections go to reflections, and the image of a stable subspace is stable.
So `W` is an irreducible reflection group with the degrees and with (D) for the same `h` if `G` is one (`crg_of_conj`, `degrees_of_conj`, `duality_of_conj`).
(2) `corollary_12_10`. The modules `G29Matrix` and `GramDuality` prove for the four groups of matrices that they are irreducible reflection groups with (D) for `h = 20, 30, 18, 42` and with the degrees of the printed table. By (1) this holds for the conjugates. Now use Theorem 12.9 with
`(a, b) = (4, 8), (12, 24), (6, 12), (6, 12)`.
(3) `remark_12_8_higher` is Proposition 12.5 for `n = 3`, `k ≥ 2`. `remark_12_8_groups`: for `k = 1` Example 12.7 and the four systems of Section B.7, carried to the conjugates. `remark_12_8`: for `k = 1` the theorem of `RankThree/` on all groups of rank three, for `k ≥ 2` Proposition 12.5.

## Fidelity

* `corollary_12_10`. `G_29`, `G_32`, `G_33`, `G_34` are names in the list of Shephard and Todd. Lean needs a definition for them. Here each is defined by its generating reflections, up to conjugation in `GL_n(ℂ)`: `IsG29`, `IsG32`, `IsG33`, `IsG34`. `h` is the number of (D), and it is the largest degree: `facts_29` to `facts_34`.
That the definitions give the groups with these names is a question about the definitions and not a theorem. `facts_29` to `facts_34` prove that the degrees are those of the table in the printed proof, which quotes Table VII of Shephard and Todd. The library theorems `OpenCase.G29` to `OpenCase.G34` give the same conclusion for each irreducible reflection group of the rank that has these degrees and satisfies (D), without these definitions. With these definitions the statement is the printed one, and it has no hypothesis.
* `remark_12_8_higher` : SAME for the sentence on `k ≥ 2`; real groups are included, and no list is used.
* `remark_12_8_groups` : each group of the printed list, each `k ≥ 1`, no hypothesis. `ConjTo` is conjugation in `GL_3(ℂ)`.
* `remark_12_8` : SAME as the last sentence of the remark. No list of groups is used. Until `strong-parking-v1.13` the list of Shephard and Todd for rank three was a hypothesis here.

There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace StrongParking.NamedGroups

open MvPolynomial Matrix
open ComplexParking (mat IsRefl IsCRG IsFinIrr IsDuality IsDegrees IsEquiv BasicInv BasicFields)

variable {n : ℕ}

/-- `W` is conjugate to `G` in `GL_n(ℂ)`: `g W g⁻¹ = G` for some `g` -/
def Conj (W G : Subgroup (GL (Fin n) ℂ)) : Prop := ∃ g : GL (Fin n) ℂ, W.map (MulAut.conj g).toMonoidHom = G

section transfer
variable {W : Subgroup (GL (Fin n) ℂ)} {g : GL (Fin n) ℂ}

/-- the element `g w g⁻¹` of the conjugate group -/
def cj (g : GL (Fin n) ℂ) (w : W) : W.map (MulAut.conj g).toMonoidHom := ⟨g * w.1 * g⁻¹, ⟨w.1, w.2, rfl⟩⟩

/-- Each element of the conjugate group is `g w g⁻¹`. FIDELITY: an auxiliary statement, not printed. -/
theorem cj_surj (w' : W.map (MulAut.conj g).toMonoidHom) : ∃ w : W, cj g w = w' := by
  obtain ⟨_, w, hw, rfl⟩ := w'
  exact ⟨⟨w, hw⟩, rfl⟩

/-- The matrix of `g w g⁻¹`. FIDELITY: an auxiliary statement, not printed. -/
theorem cj_mat (w : W) : mat (cj g w) = (g : Matrix (Fin n) (Fin n) ℂ) * mat w * ((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
  change ((g * w.1 * g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = _
  rw [Units.val_mul, Units.val_mul]

/-- `g⁻¹ g = 1` for the matrices. FIDELITY: an auxiliary statement, not printed. -/
theorem inv_left : ((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * (g : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  rw [← Units.val_mul, inv_mul_cancel]; rfl

/-- `g g⁻¹ = 1` for the matrices. FIDELITY: an auxiliary statement, not printed. -/
theorem inv_right : (g : Matrix (Fin n) (Fin n) ℂ) * ((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  rw [← Units.val_mul, mul_inv_cancel]; rfl

/-- `(g w g⁻¹)(g x) = g (w x)`. FIDELITY: an auxiliary statement, not printed. -/
theorem cj_act (w : W) (x : Fin n → ℂ) : mat (cj g w) *ᵥ ((g : Matrix (Fin n) (Fin n) ℂ) *ᵥ x) = (g : Matrix (Fin n) (Fin n) ℂ) *ᵥ (mat w *ᵥ x) := by
  rw [cj_mat, mulVec_mulVec, Matrix.mul_assoc, inv_left, Matrix.mul_one, mulVec_mulVec]

/-- `g⁻¹ ((g w g⁻¹) y) = w (g⁻¹ y)`. FIDELITY: an auxiliary statement, not printed. -/
theorem cj_act' (w : W) (y : Fin n → ℂ) : ((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ (mat (cj g w) *ᵥ y) = mat w *ᵥ (((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ y) := by
  rw [cj_mat, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, inv_left, Matrix.one_mul, mulVec_mulVec]

/-- `g w g⁻¹` is a reflection if and only if `w` is one. HAND PROOF: `1 - g w g⁻¹ = g (1 - w) g⁻¹`. FIDELITY: an auxiliary statement, not printed. -/
theorem cj_refl (w : W) : IsRefl (cj g w) ↔ IsRefl w := by
  have h1 : 1 - mat (cj g w) = (g : Matrix (Fin n) (Fin n) ℂ) * (1 - mat w) * ((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
    rw [cj_mat, mul_sub, sub_mul, mul_one, inv_right]
  have hu : IsUnit (g : Matrix (Fin n) (Fin n) ℂ).det := (Matrix.isUnit_iff_isUnit_det _).mp ⟨g, rfl⟩
  have hu' : IsUnit ((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).det := (Matrix.isUnit_iff_isUnit_det _).mp ⟨g⁻¹, rfl⟩
  unfold IsRefl
  rw [h1, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hu', Matrix.rank_mul_eq_right_of_isUnit_det _ _ hu]

/-- A conjugate of a finite irreducible reflection group is one. HAND PROOF: (1). FIDELITY: an auxiliary statement, not printed. -/
theorem crg_of_conj (h : IsCRG (W.map (MulAut.conj g).toMonoidHom)) : IsCRG W := by
  let e : W ≃* W.map (MulAut.conj g).toMonoidHom := W.equivMapOfInjective _ (MulAut.conj g).injective
  have he : ∀ w, e w = cj g w := fun w => rfl
  refine ⟨⟨?_, fun U hU => ?_, ?_⟩, ?_⟩
  · have := h.finite
    exact Finite.of_equiv _ e.symm.toEquiv
  · let A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) := (g : Matrix (Fin n) (Fin n) ℂ).mulVecLin
    have hA : ∀ x, ((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ (A x) = x := fun x => by
      rw [mulVecLin_apply, mulVec_mulVec, inv_left, one_mulVec]
    have hA' : ∀ x, A (((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ x) = x := fun x => by
      rw [mulVecLin_apply, mulVec_mulVec, inv_right, one_mulVec]
    rcases h.irr (U.map A) (fun w' y hy => by
      obtain ⟨w, rfl⟩ := cj_surj w'
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨mat w *ᵥ x, hU w x hx, (cj_act w x).symm⟩) with h1 | h1
    · left
      refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
      have h2 : A x ∈ U.map A := ⟨x, hx, rfl⟩
      rw [h1, Submodule.mem_bot] at h2
      rw [← hA x, h2, mulVec_zero]
    · right
      refine eq_top_iff.mpr fun x _ => ?_
      obtain ⟨y, hy, h2⟩ : A x ∈ U.map A := by rw [h1]; trivial
      have h3 : y = x := by rw [← hA y, h2, hA]
      rw [← h3]; exact hy
  · obtain ⟨w', hw'⟩ := h.nontriv
    exact ⟨e.symm w', fun h1 => hw' (by rw [← e.apply_symm_apply w', h1, map_one])⟩
  · have h1 : Subgroup.map e.toMonoidHom (Subgroup.closure {r : W | IsRefl r}) = ⊤ := by
      rw [MonoidHom.map_closure, ← h.gen]
      congr 1
      ext w'
      constructor
      · rintro ⟨r, hr, rfl⟩; exact (cj_refl r).mpr hr
      · intro hw'
        obtain ⟨w, rfl⟩ := cj_surj w'
        exact ⟨w, (cj_refl w).mp hw', rfl⟩
    rw [eq_top_iff]
    intro w _
    obtain ⟨u, hu, h2⟩ : e w ∈ Subgroup.map e.toMonoidHom (Subgroup.closure {r : W | IsRefl r}) := by rw [h1]; trivial
    rw [← e.injective h2]; exact hu

/-- the invariants of `W` from those of the conjugate group -/
noncomputable def pull (g : GL (Fin n) ℂ) (p : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℂ := aeval (fun i => ∑ j, C ((g : Matrix (Fin n) (Fin n) ℂ) i j) * X j) p

/-- The value of `f(gx)`. FIDELITY: an auxiliary statement, not printed. -/
theorem pull_eval (p : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) : eval x (pull g p) = eval ((g : Matrix (Fin n) (Fin n) ℂ) *ᵥ x) p := by
  rw [pull, NCL.eval_aeval]; congr 1; congr 1; funext i; simp [mulVec, dotProduct]

/-- `f(gx)` is homogeneous if `f` is. FIDELITY: an auxiliary statement, not printed. -/
theorem pull_hom {p : MvPolynomial (Fin n) ℂ} {m : ℕ} (hp : p.IsHomogeneous m) : (pull g p).IsHomogeneous m := by
  have h1 : ∀ i, (∑ j, C ((g : Matrix (Fin n) (Fin n) ℂ) i j) * X j : MvPolynomial (Fin n) ℂ).IsHomogeneous 1 := fun i => IsHomogeneous.sum _ _ _ fun j _ => by
    rw [← zero_add 1]; exact (isHomogeneous_C _ _).mul (isHomogeneous_X _ _)
  have h2 := hp.aeval _ h1
  rwa [one_mul] at h2

/-- Basic invariants of the conjugate group give basic invariants of `W`. HAND PROOF: (1). FIDELITY: an auxiliary statement, not printed. -/
theorem inv_of_conj {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (h : BasicInv (W.map (MulAut.conj g).toMonoidHom) f d) : BasicInv W (fun i => pull g (f i)) d := by
  refine ⟨fun i => pull_hom (h.hom i), fun i w x => by rw [pull_eval, pull_eval, ← cj_act, h.inv], fun p hp => ?_⟩
  obtain ⟨q, hq⟩ := h.gen (pull g⁻¹ p) fun w' y => by
    obtain ⟨w, rfl⟩ := cj_surj w'
    rw [pull_eval, pull_eval, cj_act', hp]
  refine ⟨q, MvPolynomial.funext fun x => ?_⟩
  have h1 := congrArg (eval ((g : Matrix (Fin n) (Fin n) ℂ) *ᵥ x)) hq
  rw [pull_eval, mulVec_mulVec, inv_left, one_mulVec, NCL.eval_aeval] at h1
  rw [h1, NCL.eval_aeval]
  congr 1; congr 1; funext i; rw [pull_eval]

/-- Conjugate groups have the same degrees. HAND PROOF: (1). FIDELITY: an auxiliary statement, not printed. -/
theorem degrees_of_conj {d : Fin n → ℕ} (h : IsDegrees (W.map (MulAut.conj g).toMonoidHom) d) : IsDegrees W d := by
  obtain ⟨f, hf⟩ := h
  exact ⟨_, inv_of_conj hf⟩

/-- the field `x ↦ g⁻¹ F(g x)` -/
noncomputable def pullF (g : GL (Fin n) ℂ) (F : Fin n → MvPolynomial (Fin n) ℂ) (s : Fin n) : MvPolynomial (Fin n) ℂ := ∑ t, C (((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) s t) * pull g (F t)

/-- The value of `g⁻¹ F(gx)`. FIDELITY: an auxiliary statement, not printed. -/
theorem pullF_eval (F : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    (fun s => eval x (pullF g F s)) = ((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ fun t => eval ((g : Matrix (Fin n) (Fin n) ℂ) *ᵥ x) (F t) := by
  funext s
  rw [pullF, map_sum]; exact Finset.sum_congr rfl fun t _ => by rw [map_mul, eval_C, pull_eval]

/-- Conjugate groups satisfy (D) for the same number. HAND PROOF: (1). FIDELITY: an auxiliary statement, not printed. -/
theorem duality_of_conj {h : ℕ} (H : IsDuality (W.map (MulAut.conj g).toMonoidHom) h) : IsDuality W h := by
  obtain ⟨f, d, θ, ds, hf, hθ, hd⟩ := H
  refine ⟨_, d, fun j => pullF g (θ j), ds, inv_of_conj hf, ⟨fun j s => ?_, fun j w x => ?_, fun F hF => ?_⟩, hd⟩
  · refine IsHomogeneous.sum _ _ _ fun t _ => ?_
    have := (isHomogeneous_C (Fin n) (((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) s t)).mul (pull_hom (g := g) (hθ.hom j t))
    rwa [zero_add] at this
  · rw [pullF_eval, pullF_eval, ← cj_act, hθ.equiv j, cj_act']
  · obtain ⟨a, ha⟩ := hθ.gen (pullF g⁻¹ F) fun w' y => by
      obtain ⟨w, rfl⟩ := cj_surj w'
      rw [pullF_eval, pullF_eval, cj_act', hF, inv_inv, cj_act]
    refine ⟨a, fun s => MvPolynomial.funext fun x => ?_⟩
    have h1 : (fun s => eval x (F s)) = ((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ fun t => eval ((g : Matrix (Fin n) (Fin n) ℂ) *ᵥ x) (pullF g⁻¹ F t) := by
      rw [pullF_eval, inv_inv, mulVec_mulVec, mulVec_mulVec, inv_left, one_mulVec, one_mulVec]
    have h2 := congrFun h1 s
    change eval x (F s) = _ at h2
    rw [h2, map_sum, mulVec, dotProduct]
    simp only [ha, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h3 : eval x (aeval (fun i => pull g (f i)) (a j)) = eval ((g : Matrix (Fin n) (Fin n) ℂ) *ᵥ x) (aeval f (a j)) := by
      rw [NCL.eval_aeval, NCL.eval_aeval]; congr 1; congr 1; funext i; rw [pull_eval]
    have h4 := congrFun (pullF_eval (g := g) (θ j) x) s
    change eval x (pullF g (θ j) s) = _ at h4
    rw [h3, h4, mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring

end transfer

/-! ## The four groups of Corollary 12.10 -/

open PARKDEGEN (IsSystem EqMaps RedSys)
open StrongParking.G29Matrix (W29)
open StrongParking.GramGroup (grp)
open StrongParking.GramDuality (M32 M33 M34)
open NONREAL (NotRed Mon)
open StrongParking.Remark127 (G24 G25 G26 G27 IsRealGp ConjTo)

/-- there is a system of degree `N` for `W` that is not reduced -/
def HasNonreduced (W : Subgroup (GL (Fin n) ℂ)) (N : ℕ) : Prop := ∃ T : Fin n → MvPolynomial (Fin n) ℂ, IsSystem W N T ∧ ¬ PaperP.Reduced T

/-- The two forms of "there is a system that is not reduced" in the library agree. HAND PROOF: the definitions. FIDELITY: an auxiliary statement, not printed. -/
theorem hasNonreduced_iff (W : Subgroup (GL (Fin n) ℂ)) (N : ℕ) : HasNonreduced W N ↔ NotRed W N :=
  ⟨fun ⟨T, h1, h2⟩ => ⟨⟨T, h1.1⟩, h1, fun h3 => h2 h3.2⟩, fun ⟨T, h1, h2⟩ => ⟨T.1, h1, fun h3 => h2 ⟨h1, h3⟩⟩⟩

/-- `G₂₉`: the conjugates of the group that is generated by the reflections `x ↦ x - (H_j x) e_j` of the matrix `H` with the rows `(2, -1, 0, 0)`, `(-1, 2, -1, 1 - i)`, `(0, -1, 2, -1)`, `(0, 1 + i, -1, 2)` -/
def IsG29 (W : Subgroup (GL (Fin 4) ℂ)) : Prop := Conj W W29

/-- `G₃₂`: the conjugates of the group that is generated by the four reflections of order 3 of the matrix `M32 ω`, `ω` a primitive third root of unity -/
def IsG32 (W : Subgroup (GL (Fin 4) ℂ)) : Prop := ∃ ω : ℂ, IsPrimitiveRoot ω 3 ∧ Conj W (grp (M32 ω))

/-- `G₃₃`: the conjugates of the group that is generated by the five reflections of order 2 of the matrix `M33 ω`, `ω` a primitive third root of unity -/
def IsG33 (W : Subgroup (GL (Fin 5) ℂ)) : Prop := ∃ ω : ℂ, IsPrimitiveRoot ω 3 ∧ Conj W (grp (M33 ω))

/-- `G₃₄`: the conjugates of the group that is generated by the six reflections of order 2 of the matrix `M34 ω`, `ω` a primitive third root of unity -/
def IsG34 (W : Subgroup (GL (Fin 6) ℂ)) : Prop := ∃ ω : ℂ, IsPrimitiveRoot ω 3 ∧ Conj W (grp (M34 ω))

/-- (1) in one statement. FIDELITY: an auxiliary statement, not printed. -/
theorem facts_of_conj {W G : Subgroup (GL (Fin n) ℂ)} {h : ℕ} {d : Fin n → ℕ} (hW : Conj W G) (H : IsCRG G ∧ IsDuality G h ∧ IsDegrees G d) : IsCRG W ∧ IsDuality W h ∧ IsDegrees W d := by
  obtain ⟨g, rfl⟩ := hW
  exact ⟨crg_of_conj H.1, duality_of_conj H.2.1, degrees_of_conj H.2.2⟩

/-- `G_29` is a finite irreducible reflection group and satisfies (D), `h = 20`, degrees 4, 8, 12, 20. HAND PROOF: (2). FIDELITY: the row of the table in the printed proof of Corollary 12.10. -/
theorem facts_29 {W : Subgroup (GL (Fin 4) ℂ)} (hW : IsG29 W) : IsCRG W ∧ IsDuality W 20 ∧ IsDegrees W ![4, 8, 12, 20] := facts_of_conj hW G29Matrix.main

/-- `G_32` is a finite irreducible reflection group and satisfies (D), `h = 30`, degrees 12, 18, 24, 30. HAND PROOF: (2). FIDELITY: the row of the table in the printed proof of Corollary 12.10. -/
theorem facts_32 {W : Subgroup (GL (Fin 4) ℂ)} (hW : IsG32 W) : IsCRG W ∧ IsDuality W 30 ∧ IsDegrees W ![12, 18, 24, 30] := by
  obtain ⟨ω, hω, h⟩ := hW; exact facts_of_conj h (GramDuality.duality32 hω)

/-- `G_33` is a finite irreducible reflection group and satisfies (D), `h = 18`, degrees 4, 6, 10, 12, 18. HAND PROOF: (2). FIDELITY: the row of the table in the printed proof of Corollary 12.10. -/
theorem facts_33 {W : Subgroup (GL (Fin 5) ℂ)} (hW : IsG33 W) : IsCRG W ∧ IsDuality W 18 ∧ IsDegrees W ![4, 6, 10, 12, 18] := by
  obtain ⟨ω, hω, h⟩ := hW; exact facts_of_conj h (GramDuality.duality33 hω)

/-- `G_34` is a finite irreducible reflection group and satisfies (D), `h = 42`, degrees 6, 12, 18, 24, 30, 42. HAND PROOF: (2). FIDELITY: the row of the table in the printed proof of Corollary 12.10. -/
theorem facts_34 {W : Subgroup (GL (Fin 6) ℂ)} (hW : IsG34 W) : IsCRG W ∧ IsDuality W 42 ∧ IsDegrees W ![6, 12, 18, 24, 30, 42] := by
  obtain ⟨ω, hω, h⟩ := hW; exact facts_of_conj h (GramDuality.duality34 hω)

/-- **Corollary 12.10.** HAND PROOF: (2). FIDELITY. SAME as the print for the definitions `IsG29`, `IsG32`, `IsG33`, `IsG34` of the four names. No hypothesis. -/
theorem corollary_12_10 :
    (∀ W : Subgroup (GL (Fin 4) ℂ), IsG29 W → HasNonreduced W (20 + 1)) ∧
    (∀ W : Subgroup (GL (Fin 4) ℂ), IsG32 W → HasNonreduced W (30 + 1)) ∧
    (∀ W : Subgroup (GL (Fin 5) ℂ), IsG33 W → HasNonreduced W (18 + 1)) ∧
    ∀ W : Subgroup (GL (Fin 6) ℂ), IsG34 W → HasNonreduced W (42 + 1) :=
  ⟨fun _ h => OpenCase.G29 (facts_29 h).1 (facts_29 h).2.2 (facts_29 h).2.1, fun _ h => OpenCase.G32 (facts_32 h).1 (facts_32 h).2.2 (facts_32 h).2.1,
    fun _ h => OpenCase.G33 (facts_33 h).1 (facts_33 h).2.2 (facts_33 h).2.1, fun _ h => OpenCase.G34 (facts_34 h).1 (facts_34 h).2.2 (facts_34 h).2.1⟩

/-! ## Remark 12.8 -/

/-- **Remark 12.8, `k ≥ 2`.** HAND PROOF: Proposition 12.5. FIDELITY: no list is used, and real groups are included. -/
theorem remark_12_8_higher {W : Subgroup (GL (Fin 3) ℂ)} {h : ℕ} (hW : IsCRG W) (hD : IsDuality W h) {k : ℕ} (hk : 2 ≤ k) : HasNonreduced W (k * h + 1) :=
  (hasNonreduced_iff _ _).mpr (Remark127.remark_12_7_higher hW hD hk)

/-- **Remark 12.8 for each group of the printed list**, `k ≥ 1`. HAND PROOF: (3). FIDELITY: no hypothesis; `Mon d d 3` is `G(d,1,3)` with `h = 3d`, and `Mon d 1 3` is `G(d,d,3)` with `h = 2d`. -/
theorem remark_12_8_groups {k : ℕ} (hk : 1 ≤ k) :
    (∀ (d : ℕ) [NeZero d], 3 ≤ d → (∀ W, ConjTo W (Mon d d 3) → HasNonreduced W (k * (3 * d) + 1)) ∧ ∀ W, ConjTo W (Mon d 1 3) → HasNonreduced W (k * (2 * d) + 1)) ∧
    (∀ W, ConjTo W G24 → HasNonreduced W (k * 14 + 1)) ∧ (∀ W, ConjTo W G25 → HasNonreduced W (k * 12 + 1)) ∧
    (∀ W, ConjTo W G26 → HasNonreduced W (k * 18 + 1)) ∧ ∀ W, ConjTo W G27 → HasNonreduced W (k * 30 + 1) := by
  have key : ∀ {W G : Subgroup (GL (Fin 3) ℂ)} {h : ℕ}, ConjTo W G → IsCRG G → IsDuality G h → NotRed G (h + 1) → HasNonreduced W (k * h + 1) := by
    rintro W _ h ⟨g, rfl⟩ h1 h2 h3
    by_cases hk2 : 2 ≤ k
    · exact remark_12_8_higher (crg_of_conj h1) (duality_of_conj h2) hk2
    · obtain rfl : k = 1 := by omega
      rw [one_mul]
      exact (hasNonreduced_iff _ _).mpr (Remark127.notRed_conj g h3)
  obtain ⟨c1, c24, c25, c26, c27⟩ := Remark127.remark_12_7_converse
  refine ⟨fun d _ hd => ⟨fun W hW => key hW (c1 d hd).1.1 (c1 d hd).1.2.1 ?_, fun W hW => key hW (c1 d hd).2.1 (c1 d hd).2.2.1 ?_⟩, fun W hW => key hW c24.1 c24.2.1 Remark127.G24_line.2,
    fun W hW => key hW c25.1 c25.2.1 Remark127.G25_line.2, fun W hW => key hW c26.1 c26.2.1 Remark127.G26_line.2, fun W hW => key hW c27.1 c27.2.1 Remark127.G27_line.2⟩
  · have := NONREAL.Gd1n_notRed d 3 1 le_rfl (Or.inl le_rfl); rwa [one_mul] at this
  · have := NONREAL.Gddn_notRed d 3 1 le_rfl (Or.inl le_rfl); rwa [one_mul] at this

/-- **Remark 12.8, last sentence**, with no list of groups. HAND PROOF: for `k = 1` see `RankThree/Statement.lean`, for `k ≥ 2` Proposition 12.5. FIDELITY: SAME; the proof does not use that `W` is not real. -/
theorem remark_12_8 {W : Subgroup (GL (Fin 3) ℂ)} {h : ℕ} (hW : IsCRG W) (hD : IsDuality W h) (_hR : ¬ IsRealGp W) {k : ℕ} (hk : 1 ≤ k) :
    HasNonreduced W (k * h + 1) := by
  by_cases hk2 : 2 ≤ k
  · exact remark_12_8_higher hW hD hk2
  · obtain rfl : k = 1 := by omega
    rw [one_mul]
    exact (hasNonreduced_iff _ _).mpr (RankThree.rank_three_notRed hW hD)

end StrongParking.NamedGroups
