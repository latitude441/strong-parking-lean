/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.OrbitEquationMultiplicity
public import StrongParking.Remarks.CountsForAllRoots
public import StrongParking.ExampleS4Subgroups

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Example 2.1 after Proposition 9.4: the stabilizer, the two orbits and the mean formula

The paper "The Strong Parking Conjecture for reflection groups", the paragraph after the proof of Proposition 9.4.
The next paragraph of the paper ("We now count all zeros of `G_X` in this example": the ten zeros and the sum 14) is not stated in this module.

* `stabilizer_S3` : `W_v = S_3`.
* `multiplicities` : the multiplicities 4, 2 and 1 of `v` in the fixed spaces.
* `mean_formula` : the multiplicity of `π(v)` is `1/6 (4 + 3·2 + 2·1) = 2`.
* `two_orbits` : the two orbits, of one and of three parking functions.

No published theorem is a hypothesis.
-/

set_option autoImplicit false

namespace StrongParking.OrbitMeanExample

open MvPolynomial Module Matrix
open PLF1 PARKDEGEN ComplexParking PARKSTRONG

local notation "W" => P6R95.cx W4
local notation "E" => HXP6R95Aux.e W4

/-- the point `(s, s, s)` -/
def pt (s0 : ℂ) : Fin 3 → ℂ := ![s0, s0, s0]

/-- the stabilizer of `(s, s, s)` in `W` -/
def Wv (s0 : ℂ) : Set W := {w | ComplexParking.mat w *ᵥ pt s0 = pt s0}

theorem pt_apply (s0 : ℂ) (i : Fin 3) : pt s0 i = s0 := by fin_cases i <;> rfl

theorem s0_ne {s0 : ℂ} (hs : 3 * s0 ^ 4 = 1) : s0 ≠ 0 := by rintro rfl; norm_num at hs

/-- the element of `W` that acts by the permutation `σ` of the coordinates -/
noncomputable def g (σ : Equiv.Perm (Fin 3)) : W4 := Classical.choose (lift σ.symm)

theorem g_mem (σ) : g σ ∈ S3 := (Classical.choose_spec (lift σ.symm)).1

theorem g_act (σ) (x : Fin 3 → ℂ) (i : Fin 3) : (C86.cM W4 (g σ) *ᵥ x) i = x (σ.symm i) := (Classical.choose_spec (lift σ.symm)).2 x i

theorem mat_g (σ) (x : Fin 3 → ℂ) (i : Fin 3) : (ComplexParking.mat (E (g σ)) *ᵥ x) i = x (σ.symm i) := by
  rw [mat_eq]; exact g_act σ x i

theorem g_mul (σ τ) : g (σ * τ) = g σ * g τ := cM_faithful fun x => funext fun i => by
  rw [cM_mul, ← mulVec_mulVec, g_act, g_act, g_act]; rfl

theorem g_one : g 1 = 1 := by
  have h := g_mul 1 1
  rw [mul_one] at h
  exact mul_left_cancel (a := g 1) (by rw [mul_one]; exact h.symm)

theorem g_inj : Function.Injective g := fun σ τ h => by
  have key : ∀ i, σ.symm i = τ.symm i := fun i => by
    have h1 := g_act σ (fun k => (k.val : ℂ)) i
    rw [h, g_act] at h1
    exact Fin.ext (by exact_mod_cast h1.symm)
  exact Equiv.symm_bijective.injective (Equiv.ext key)

theorem g_mem_Wv (s0 : ℂ) (σ) : E (g σ) ∈ Wv s0 := funext fun i => by rw [mat_g, pt_apply, pt_apply]

theorem Wv_eq {s0 : ℂ} (hs : 3 * s0 ^ 4 = 1) : Wv s0 = Set.range fun σ => E (g σ) := by
  ext w
  constructor
  · intro hw
    obtain ⟨u, rfl⟩ := HXP6R95Aux.e_surj w
    obtain ⟨σ, ε, -, -, h3⟩ := shape u
    have hw' : C86.cM W4 u *ᵥ pt s0 = pt s0 := by rw [← mat_eq]; exact hw
    have hε : ∀ i, ε i = 1 := fun i => by
      have h := congrFun hw' i
      rw [h3, pt_apply, pt_apply] at h
      exact mul_right_cancel₀ (s0_ne hs) (by rw [one_mul]; exact h)
    refine ⟨σ.symm, ?_⟩
    have : g σ.symm = u := cM_faithful fun x => funext fun i => by
      rw [g_act, h3, hε, one_mul, Equiv.symm_symm]
    exact congrArg E this
  · rintro ⟨σ, rfl⟩; exact g_mem_Wv s0 σ

theorem Eg_inj : Function.Injective fun σ => E (g σ) := fun _ _ h => g_inj (HXP6R95Aux.e_inj h)

theorem Wv_ncard {s0 : ℂ} (hs : 3 * s0 ^ 4 = 1) : (Wv s0).ncard = 6 := by
  rw [Wv_eq hs, ← Set.image_univ, Set.ncard_image_of_injective _ Eg_inj, Set.ncard_univ, Nat.card_eq_fintype_card]
  rfl

/-- **"Then `W_v = S_3`."** For `3 s^4 = 1` and `v = (s, s, s)` there is an injective multiplicative map `φ` from the group `S_3` of the permutations of three letters into `W`, whose image is the stabilizer of `v`, and `φ σ` permutes the
coordinates by `σ`.

Hand proof. An element of `W` permutes the coordinates and changes an even number of signs. It fixes `v` if and only if all signs are `+1`, as `s ≠ 0`. Each permutation of the coordinates is the action of one element, and the action is
faithful.

Fidelity. `W` is the complex group `cx W4` of the permutations and even sign changes. `W_v = S_3` is stated as an isomorphism that is compatible with the permutation of coordinates. That an element of `W × C_4` that fixes `v` has
the trivial component in `C_4` (Example 2.1) is not in it. -/
theorem stabilizer_S3 {s0 : ℂ} (hs : 3 * s0 ^ 4 = 1) :
    ∃ φ : Equiv.Perm (Fin 3) →* W, Function.Injective φ ∧ Set.range φ = {w : W | ComplexParking.mat w *ᵥ ![s0, s0, s0] = ![s0, s0, s0]} ∧
      ∀ σ x i, (ComplexParking.mat (φ σ) *ᵥ x) i = x (σ.symm i) :=
  ⟨{ toFun := fun σ => E (g σ), map_one' := by rw [g_one, map_one], map_mul' := fun σ τ => by rw [g_mul, map_mul] }, Eg_inj, (Wv_eq hs).symm, mat_g⟩

/-! ## The dimensions of the fixed spaces -/

theorem mem_FixW_g (σ) (x : Fin 3 → ℂ) : x ∈ Printed.FixW (E (g σ)) ↔ ∀ i, x (σ.symm i) = x i := by
  rw [Printed.mem_FixW, funext_iff]; simp only [mat_g]

/-- the dimension of the fixed space, from a labelling `r` of the orbits of the coordinates with a section `t` -/
theorem finrank_fix (σ : Equiv.Perm (Fin 3)) {d : ℕ} (r : Fin 3 → Fin d) (t : Fin d → Fin 3) (rt : ∀ k, r (t k) = k) (rσ : ∀ i, r (σ.symm i) = r i)
    (tr : ∀ x : Fin 3 → ℂ, (∀ i, x (σ.symm i) = x i) → ∀ i, x (t (r i)) = x i) : finrank ℂ (Printed.FixW (E (g σ))) = d := by
  let e : Printed.FixW (E (g σ)) ≃ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun x k => x.1 (t k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => ⟨fun i => y (r i), (mem_FixW_g _ _).mpr fun i => by rw [rσ]⟩
      left_inv := fun x => Subtype.ext (funext fun i => tr x.1 ((mem_FixW_g _ _).mp x.2) i)
      right_inv := fun y => funext fun k => by simp only [rt] }
  rw [e.finrank_eq, Module.finrank_fin_fun]

theorem finrank_two (σ : Equiv.Perm (Fin 3)) (h1 : σ ≠ 1) (h2 : σ * σ = 1) : finrank ℂ (Printed.FixW (E (g σ))) = 2 := by
  have key : ∀ σ : Equiv.Perm (Fin 3), σ ≠ 1 → σ * σ = 1 → ∃ (r : Fin 3 → Fin 2) (t : Fin 2 → Fin 3), (∀ k, r (t k) = k) ∧ (∀ i, r (σ.symm i) = r i) ∧
      ∀ i, t (r i) = i ∨ t (r i) = σ.symm i := by decide
  obtain ⟨r, t, a, b, c⟩ := key σ h1 h2
  refine finrank_fix σ r t a b fun x hx i => ?_
  rcases c i with h | h <;> rw [h]
  exact hx i

theorem finrank_one (σ : Equiv.Perm (Fin 3)) (h2 : σ * σ ≠ 1) : finrank ℂ (Printed.FixW (E (g σ))) = 1 := by
  have key : ∀ σ : Equiv.Perm (Fin 3), σ * σ ≠ 1 → ∀ i : Fin 3, i = 0 ∨ σ.symm 0 = i ∨ σ.symm (σ.symm 0) = i := by decide
  refine finrank_fix σ (fun _ => 0) (fun _ => 0) (fun k => Subsingleton.elim _ _) (fun _ => rfl) fun x hx i => ?_
  rcases key σ h2 i with h | h | h <;> subst h
  · rfl
  · exact (hx 0).symm
  · rw [hx, hx]

/-! ## The numbers `mult_Fix(w)(v)` -/

/-- the number that the text prints for the element of `W_v` that permutes the coordinates by `σ` -/
def term (σ : Equiv.Perm (Fin 3)) : ℕ := if σ = 1 then 4 else if σ * σ = 1 then 2 else 1

/-- the number of the parking functions over `v` that `g σ` fixes -/
theorem count_g {c : W4} (hc : NCCount.IsCoxeterElt W4 c) {s0 : ℂ} (hs : 3 * s0 ^ 4 = 1) {T' : Fin 3 → MvPolynomial (Fin 3) ℂ} {Φ} (hT' : IsGoodMap W 5 T')
    (hΦ : IsDeformMap (E c) 0 (om 1 4) Tex T' Φ) (σ : Equiv.Perm (Fin 3)) :
    {a | a ∈ LPark (E c) 1 ∧ Φ a = pt s0 ∧ Ract (E (g σ)) a = a}.ncard = term σ := by
  have one : ∀ a : Set W × (Fin (0 + 2) → W), Ract (E 1) a = a := fun a => by rw [map_one, Ract_one]
  have H := ((StrongParking.ExampleS4.example_subgroups hc hs).2 T' Φ hT' hΦ).1
  by_cases h1 : σ = 1
  · subst h1
    rw [term, if_pos rfl]
    refine Eq.trans (congrArg Set.ncard ?_) (example_four hc hs hT' hΦ)
    ext a; simp only [g_one, one, pt, Set.mem_setOf_eq, and_true]
  · let St : (Set W × (Fin (0 + 2) → W)) → Subgroup W4 := fun a =>
      { carrier := {u | Ract (E u) a = a}
        one_mem' := one a
        mul_mem' := fun {u u'} hu hu' => by
          have h : Ract (E u) (Ract (E u') a) = Ract (E (u * u')) a := by rw [Ract_comp, map_mul]
          show Ract (E (u * u')) a = a
          rw [← h, show Ract (E u') a = a from hu']; exact hu
        inv_mem' := fun {u} hu => by
          have h : Ract (E u⁻¹) (Ract (E u) a) = Ract (E (u⁻¹ * u)) a := by rw [Ract_comp, map_mul]
          rw [show Ract (E u) a = a from hu, inv_mul_cancel, one] at h
          exact h }
    have zle : Subgroup.zpowers (g σ) ≤ S3 := Subgroup.zpowers_le.mpr (g_mem σ)
    have sets : {a | a ∈ LPark (E c) 1 ∧ Φ a = pt s0 ∧ Ract (E (g σ)) a = a} =
        {a | a ∈ LPark (E c) 1 ∧ Φ a = ![s0, s0, s0] ∧ ∀ u ∈ Subgroup.zpowers (g σ), Ract (E u) a = a} := by
      ext a
      refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h u hu => ?_, fun h => h _ (Subgroup.mem_zpowers _)⟩
      exact (Subgroup.zpowers_le.mpr (show g σ ∈ St a from h) : Subgroup.zpowers (g σ) ≤ St a) hu
    have gne : g σ ≠ 1 := fun h => h1 (g_inj (h.trans g_one.symm))
    have card : Nat.card (Subgroup.zpowers (g σ)) = orderOf σ := by
      rw [Nat.card_zpowers]
      exact orderOf_injective (MonoidHom.mk' g g_mul) g_inj σ
    rw [sets]
    by_cases h2 : σ * σ = 1
    · rw [term, if_neg h1, if_pos h2]
      exact (H _ zle).2.1 (by rw [card]; exact orderOf_eq_prime (by rw [pow_two]; exact h2) h1)
    · rw [term, if_neg h1, if_neg h2]
      have h3 : ∀ σ : Equiv.Perm (Fin 3), σ * σ ≠ 1 → σ * σ * σ = 1 := by decide
      exact (H _ zle).2.2.1 (by rw [card]; exact orderOf_eq_prime (by rw [pow_succ, pow_two]; exact h3 σ h2) h1)

theorem tex_sys : Printed.IsSys W ((0 + 1) * 4 + 1) Tex := ⟨Tex_sys.1.2, Tex_sys.1.1, Tex_sys.2⟩

theorem v_fix {s0 : ℂ} (hs : 3 * s0 ^ 4 = 1) : pt s0 ∈ Printed.FixT Tex := by
  rw [StrongParking.LocalMultiplicity.fixT_eq]; exact v_mem hs

/-- the data of the setting exist for this group, and `Tex = T_Y` -/
theorem data_exist : ∃ (f : Fin 3 → MvPolynomial (Fin 3) ℂ) (d : Fin 3 → ℕ) (θ : Fin 3 → Fin 3 → MvPolynomial (Fin 3) ℂ) (ds : Fin 3 → ℕ) (last : Fin 3)
    (M0 M1 : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℂ)) (Y G : Fin 3 → MvPolynomial (Fin 3) ℂ), Printed.Setting W f d θ ds last 4 ∧ Printed.IsPencil f θ last M0 M1 ∧
      Y ∈ Printed.XX d 4 1 ∧ (∀ x, Printed.Pm Tex x = Printed.TX f θ 4 M1 Y x) ∧ Printed.IsPoly G (Printed.GX last M0 M1 Y) := by
  have hc : NCCount.IsCoxeterElt W4 c4 := isCox
  have hD := HXP6R95Aux.dual finIrr hc
  rw [ord_cox hc] at hD
  obtain ⟨f, d, θ, ds, last, S⟩ := StrongParking.GapSieve.setting_ex (HXP6R95Aux.crg finIrr hc) hD
  obtain ⟨⟨M0, M1⟩, hM, -⟩ := Printed.pencil_exists S
  obtain ⟨Ψ, hΨ, hΨT, -⟩ := Printed.theorem_orbit_one S hM (k := 1) le_rfl
  have hmem : Tex ∈ Printed.EqS W (1 * 4 + 1) := ⟨tex_sys.1, tex_sys.2.1⟩
  obtain ⟨Y, hY⟩ := hΨ.2 ⟨Tex, hmem⟩
  obtain ⟨G, hG, -⟩ := Printed.GX_poly S hM Y.1
  refine ⟨f, d, θ, ds, last, M0, M1, Y.1, G, S, hM, Y.2, fun x => ?_, hG⟩
  have h := hΨT Y x
  rwa [hY] at h

/-- **"The multiplicity of `v` is `4` in `V`, `2` in the plane fixed by a transposition and `1` in the line fixed by an element of order three."** For each `w` in `W_v` and all linear coordinates `B`, `A` of `Fix(w)`: if `w = 1`, then
`Fix(w)` has dimension 3 and the multiplicity is 4; if `w` has order 2, then `Fix(w)` has dimension 2 and the multiplicity is 2; if `w` has order 3, then `Fix(w)` has dimension 1 and the multiplicity is 1. Every `w` in `W_v` is in one of
these cases, and `mult_V(v) = 4`.

Hand proof. By the fibre theorem (Corollary 8.9, `fix_mark`) `mult_Fix(w)(v)` is the number of the parking functions over `v` that `w` fixes. By Example 2.1 the subgroups of `S_3` of order 1, 2, 3 fix 4, 2, 1 of the four. The fixed space of a
permutation of the coordinates is the space of the functions that are constant on its cycles.

Fidelity. `mult (resT B A Tex) (A v)` is the multiplicity of `v` for `T` restricted to `Fix(w)` in the coordinates `B`, `A`. -/
theorem multiplicities {s0 : ℂ} (hs : 3 * s0 ^ 4 = 1) :
    PARKDEGEN.mult Tex ![s0, s0, s0] = 4 ∧
    ∀ w : W, ComplexParking.mat w *ᵥ ![s0, s0, s0] = ![s0, s0, s0] → (orderOf w = 1 ∨ orderOf w = 2 ∨ orderOf w = 3) ∧
      finrank ℂ (Printed.FixW w) = (if orderOf w = 1 then 3 else if orderOf w = 2 then 2 else 1) ∧
      ∀ (r : ℕ) (B : Matrix (Fin 3) (Fin r) ℂ) (A : Matrix (Fin r) (Fin 3) ℂ), PLF1.IsCoord (Printed.FixW w) B A →
        PARKDEGEN.mult (PLF1.resT B A Tex) (A *ᵥ ![s0, s0, s0]) = (if orderOf w = 1 then 4 else if orderOf w = 2 then 2 else 1) := by
  refine ⟨mult_four hs, fun w hw => ?_⟩
  have hw' : w ∈ Wv s0 := hw
  rw [Wv_eq hs] at hw'
  obtain ⟨σ, rfl⟩ := hw'
  have hc : NCCount.IsCoxeterElt W4 c4 := isCox
  obtain ⟨T', Φ, hT', hΦ⟩ := (example_marks hc hs).1
  obtain ⟨f, d, θ, ds, last, M0, M1, Y, G, S, -⟩ := data_exist
  obtain ⟨-, h2, -, h4, h5⟩ := real_setup finIrr hc 0
  rw [ord_cox hc] at h2 h4 h5
  have ho : orderOf (E (g σ)) = orderOf σ := orderOf_injective (MonoidHom.mk' (fun σ => E (g σ)) fun a b => by rw [g_mul, map_mul]) Eg_inj σ
  have cases3 : ∀ σ : Equiv.Perm (Fin 3), σ = 1 ∨ (σ ≠ 1 ∧ σ * σ = 1) ∨ (σ ≠ 1 ∧ σ * σ ≠ 1 ∧ σ * σ * σ = 1) := by decide
  have mk : ∀ (r : ℕ) (B : Matrix (Fin 3) (Fin r) ℂ) (A : Matrix (Fin r) (Fin 3) ℂ), PLF1.IsCoord (Printed.FixW (E (g σ))) B A →
      PARKDEGEN.mult (PLF1.resT B A Tex) (A *ᵥ ![s0, s0, s0]) = term σ := fun r B A hBA => by
    have h := StrongParking.LocalMultiplicity.fix_mark S (m := 0) tex_sys h4 h5 hT' hΦ (v := pt s0) (v_mem hs) (w := E (g σ)) (g_mem_Wv s0 σ) hBA
    exact h.symm.trans (count_g hc hs hT' hΦ σ)
  rw [ho]
  rcases cases3 σ with h | ⟨h1, h2'⟩ | ⟨h1, h2', h3'⟩
  · subst h
    have dim : finrank ℂ (Printed.FixW (E (g 1))) = 3 := by
      rw [g_one, map_one]
      have : Printed.FixW (1 : W) = ⊤ := by rw [eq_top_iff]; intro x _; rw [Printed.mem_FixW, ComplexParking.mat_one, one_mulVec]
      rw [this, finrank_top, Module.finrank_fin_fun]
    refine ⟨Or.inl orderOf_one, by rw [orderOf_one, if_pos rfl]; exact dim, fun r B A hBA => ?_⟩
    rw [mk r B A hBA, orderOf_one, term, if_pos rfl, if_pos rfl]
  · have o : orderOf σ = 2 := orderOf_eq_prime (by rw [pow_two]; exact h2') h1
    refine ⟨Or.inr (Or.inl o), by rw [o]; exact finrank_two σ h1 h2', fun r B A hBA => ?_⟩
    rw [mk r B A hBA, o, term, if_neg h1, if_pos h2']; rfl
  · have o : orderOf σ = 3 := orderOf_eq_prime (by rw [pow_succ, pow_two]; exact h3') h1
    refine ⟨Or.inr (Or.inr o), by rw [o]; exact finrank_one σ h2', fun r B A hBA => ?_⟩
    rw [mk r B A hBA, o, term, if_neg h1, if_neg h2']; rfl

/-- **"So `π(v)` has the multiplicity `1/6 (4 + 3·2 + 2·1) = 2`."** `W_v` has 6 elements: one identity, 3 of order 2 and 2 of order 3. For all coordinates of the fixed spaces the sum over `W_v` of `mult_Fix(w)(v)` is `4 + 3·2 + 2·1`. There are basic
invariants, basic fields with `h = 4`, a pencil, `Y` in `X_1` with `T_Y = Tex` and polynomials `G = G_Y`; and for all such data the multiplicity of the zero `π(v)` of `G` is `1/6 (4 + 3·2 + 2·1)`, which is 2.

Hand proof. `W_v = S_3` has one identity, three transpositions and two 3-cycles, so the sum is `4 + 3·2 + 2·1 = 12` by `multiplicities`. The data exist: `W` has duality of degrees and codegrees with `h = 4`, and by Theorem 9.2 (1) the system
`Tex` is `T_Y` for a `Y` in `X_1`. By Proposition 9.4 (`multiplicity_mean`) the multiplicity of `π(v)` is `12/6 = 2`.

Fidelity. `W` is the complex group `cx W4`, `T = Tex`, `v = (s, s, s)` with `3 s^4 = 1`, `k = 1`, `h = 4`. `mlt G (π v)` is the multiplicity of the zero `π(v)` of `G`. The values hold for every choice of the data (invariants, fields, pencil, `Y`, `G`), and the data
exist. No difference from the printed sentence. -/
theorem mean_formula {s0 : ℂ} (hs : 3 * s0 ^ 4 = 1) :
    let Stab : Set W := {w | ComplexParking.mat w *ᵥ ![s0, s0, s0] = ![s0, s0, s0]}
    (Stab.ncard = 6 ∧ {w ∈ Stab | orderOf w = 1}.ncard = 1 ∧ {w ∈ Stab | orderOf w = 2}.ncard = 3 ∧ {w ∈ Stab | orderOf w = 3}.ncard = 2) ∧
    (∀ (r : W → ℕ) (B : ∀ w, Matrix (Fin 3) (Fin (r w)) ℂ) (A : ∀ w, Matrix (Fin (r w)) (Fin 3) ℂ), (∀ w ∈ Stab, PLF1.IsCoord (Printed.FixW w) (B w) (A w)) →
      ∑ᶠ w ∈ Stab, (PARKDEGEN.mult (PLF1.resT (B w) (A w) Tex) (A w *ᵥ ![s0, s0, s0]) : ℚ) = 4 + 3 * 2 + 2 * 1) ∧
    (∃ (f : Fin 3 → MvPolynomial (Fin 3) ℂ) (d : Fin 3 → ℕ) (θ : Fin 3 → Fin 3 → MvPolynomial (Fin 3) ℂ) (ds : Fin 3 → ℕ) (last : Fin 3)
      (M0 M1 : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℂ)) (Y G : Fin 3 → MvPolynomial (Fin 3) ℂ), Printed.Setting W f d θ ds last 4 ∧ Printed.IsPencil f θ last M0 M1 ∧
        Y ∈ Printed.XX d 4 1 ∧ (∀ x, Printed.Pm Tex x = Printed.TX f θ 4 M1 Y x) ∧ Printed.IsPoly G (Printed.GX last M0 M1 Y)) ∧
    ∀ (f : Fin 3 → MvPolynomial (Fin 3) ℂ) (d : Fin 3 → ℕ) (θ : Fin 3 → Fin 3 → MvPolynomial (Fin 3) ℂ) (ds : Fin 3 → ℕ) (last : Fin 3)
      (M0 M1 : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℂ)) (Y G : Fin 3 → MvPolynomial (Fin 3) ℂ), Printed.Setting W f d θ ds last 4 → Printed.IsPencil f θ last M0 M1 →
        Y ∈ Printed.XX d 4 1 → (∀ x, Printed.Pm Tex x = Printed.TX f θ 4 M1 Y x) → Printed.IsPoly G (Printed.GX last M0 M1 Y) →
        (Printed.mlt G (Printed.Pm f ![s0, s0, s0]) : ℚ) = 1 / 6 * (4 + 3 * 2 + 2 * 1) ∧ Printed.mlt G (Printed.Pm f ![s0, s0, s0]) = 2 := by
  intro Stab
  have hS : Stab = Set.range fun σ => E (g σ) := Wv_eq hs
  have ho : ∀ σ, orderOf (E (g σ)) = orderOf σ := fun σ => orderOf_injective (MonoidHom.mk' (fun σ => E (g σ)) fun a b => by rw [g_mul, map_mul]) Eg_inj σ
  have cnt : ∀ k : ℕ, {w ∈ Stab | orderOf w = k}.ncard = {σ : Equiv.Perm (Fin 3) | orderOf σ = k}.ncard := fun k => by
    rw [← Set.ncard_image_of_injective _ Eg_inj]
    congr 1; ext w
    rw [hS]
    constructor
    · rintro ⟨⟨σ, rfl⟩, h⟩; exact ⟨σ, (ho σ).symm.trans h, rfl⟩
    · rintro ⟨σ, h, rfl⟩; exact ⟨⟨σ, rfl⟩, (ho σ).trans h⟩
  have n1 : {σ : Equiv.Perm (Fin 3) | orderOf σ = 1}.ncard = 1 := by
    rw [Set.ncard_eq_one]; exact ⟨1, by ext σ; exact orderOf_eq_one_iff⟩
  have o2 : ∀ σ : Equiv.Perm (Fin 3), orderOf σ = 2 ↔ σ * σ = 1 ∧ σ ≠ 1 := fun σ => by
    rw [orderOf_eq_prime_iff, pow_two]
  have o3 : ∀ σ : Equiv.Perm (Fin 3), orderOf σ = 3 ↔ σ * σ * σ = 1 ∧ σ ≠ 1 := fun σ => by
    rw [orderOf_eq_prime_iff, pow_succ, pow_two]
  have n2 : {σ : Equiv.Perm (Fin 3) | orderOf σ = 2}.ncard = 3 := by
    simp only [o2]; rw [Set.ncard_eq_toFinset_card']; decide
  have n3 : {σ : Equiv.Perm (Fin 3) | orderOf σ = 3}.ncard = 2 := by
    simp only [o3]; rw [Set.ncard_eq_toFinset_card']; decide
  have h6 : Stab.ncard = 6 := Wv_ncard hs
  have sum : ∀ (r : W → ℕ) (B : ∀ w, Matrix (Fin 3) (Fin (r w)) ℂ) (A : ∀ w, Matrix (Fin (r w)) (Fin 3) ℂ), (∀ w ∈ Stab, PLF1.IsCoord (Printed.FixW w) (B w) (A w)) →
      ∑ᶠ w ∈ Stab, (PARKDEGEN.mult (PLF1.resT (B w) (A w) Tex) (A w *ᵥ ![s0, s0, s0]) : ℚ) = 4 + 3 * 2 + 2 * 1 := fun r B A hBA => by
    have val : ∀ σ, PARKDEGEN.mult (PLF1.resT (B (E (g σ))) (A (E (g σ))) Tex) (A (E (g σ)) *ᵥ ![s0, s0, s0]) = term σ := fun σ => by
      have hm : E (g σ) ∈ Stab := g_mem_Wv s0 σ
      have h := ((multiplicities hs).2 _ hm).2.2 _ _ _ (hBA _ hm)
      rw [h, ho]
      have key : ∀ σ : Equiv.Perm (Fin 3), σ ≠ 1 → σ * σ ≠ 1 → σ * σ * σ = 1 := by decide
      unfold term
      by_cases h1 : σ = 1
      · rw [if_pos h1, if_pos (orderOf_eq_one_iff.mpr h1)]
      · rw [if_neg h1, if_neg (fun h => h1 (orderOf_eq_one_iff.mp h))]
        by_cases h2 : σ * σ = 1
        · rw [if_pos h2, if_pos ((o2 σ).mpr ⟨h2, h1⟩)]
        · rw [if_neg h2, if_neg (fun h => h2 ((o2 σ).mp h).1)]
    rw [hS, finsum_mem_range Eg_inj, finsum_eq_sum_of_fintype]
    simp only [val]
    rw [← Nat.cast_sum, show ∑ σ, term σ = 12 by decide]
    norm_num
  refine ⟨⟨h6, (cnt 1).trans n1, (cnt 2).trans n2, (cnt 3).trans n3⟩, sum, data_exist, fun f d θ ds last M0 M1 Y G S hM hY hT hG => ?_⟩
  have co : ∀ w : W, ∃ (r : ℕ) (B : Matrix (Fin 3) (Fin r) ℂ) (A : Matrix (Fin r) (Fin 3) ℂ), PLF1.IsCoord (Printed.FixW w) B A := fun w => PLF1.exists_coord _
  choose r B A hBA using co
  have h := StrongParking.LocalMultiplicity.multiplicity_mean S hM (k := 1) le_rfl hY hT hG tex_sys (v := ![s0, s0, s0]) (v_fix hs) r B A (fun w _ => hBA w)
  have q : (Printed.mlt G (Printed.Pm f ![s0, s0, s0]) : ℚ) = 1 / 6 * (4 + 3 * 2 + 2 * 1) := by
    rw [h, sum r B A (fun w _ => hBA w), show {w : W | ComplexParking.mat w *ᵥ ![s0, s0, s0] = ![s0, s0, s0]}.ncard = 6 from h6]
    norm_num
  refine ⟨q, ?_⟩
  have : (Printed.mlt G (Printed.Pm f ![s0, s0, s0]) : ℚ) = ((2 : ℕ) : ℚ) := by rw [q]; norm_num
  exact_mod_cast this

/-- **"and the two orbits are those of one and of three parking functions in the example."** For each Coxeter element `c` there are a reduced system `T'` and a map `Φ` as in the proof of Theorem 8.8 from `Tex` to `T'`; and for all such `T'` and `Φ` the set of
the `W_v`-orbits in the fibre `F` of `Φ` over `v` consists of exactly two sets, one `{a0}` of one element and one of three elements, which is `F` without `a0`.

Hand proof. By Example 2.1 (`example_triple`) `S_3` fixes one element `a0` of the four and is transitive on the other three. `S_3` is the stabilizer of `v`.

Fidelity. The orbit of `a` is `{w a : w in W, w v = v}`; `Φ` is a limit map (`IsDeformMap`). Differences from the print: `c` is a Coxeter element and `ω = exp(2πi/4)`, where Proposition 9.4 allows each `c` and primitive `ω` of Theorem 3.1; that the maps
constructed in the proof of Theorem 8.8 are limit maps of this kind is `ConstructedMaps.constructed_deform`. -/
theorem two_orbits {c : W4} (hc : NCCount.IsCoxeterElt W4 c) {s0 : ℂ} (hs : 3 * s0 ^ 4 = 1) :
    (∃ T' Φ, IsGoodMap W 5 T' ∧ IsDeformMap (E c) 0 (om 1 4) Tex T' Φ) ∧
    ∀ T' Φ, IsGoodMap W 5 T' → IsDeformMap (E c) 0 (om 1 4) Tex T' Φ →
      let F := {a | a ∈ LPark (E c) 1 ∧ Φ a = ![s0, s0, s0]}
      let Orb := {O | ∃ a ∈ F, O = {b | ∃ w : W, ComplexParking.mat w *ᵥ ![s0, s0, s0] = ![s0, s0, s0] ∧ b = Ract w a}}
      Orb.ncard = 2 ∧ ∃ a0 ∈ F, Orb = {{a0}, F \ {a0}} ∧ ({a0} : Set _).ncard = 1 ∧ (F \ {a0}).ncard = 3 := by
  refine ⟨(example_marks hc hs).1, fun T' Φ hT' hΦ => ?_⟩
  intro F Orb
  obtain ⟨st, a0, ha0, fx, n3, tr⟩ := example_triple hc hs hT' hΦ
  have mem : ∀ w : W, ComplexParking.mat w *ᵥ ![s0, s0, s0] = ![s0, s0, s0] ↔ ∃ u ∈ S3, w = E u := fun w => by
    constructor
    · intro hw
      have hw' : w ∈ Wv s0 := hw
      rw [Wv_eq hs] at hw'
      obtain ⟨σ, rfl⟩ := hw'
      exact ⟨g σ, g_mem σ, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      rw [mat_eq]; exact S3_fix s0 hu
  let O : Set W × (Fin 2 → W) → Set (Set W × (Fin 2 → W)) := fun a => {b | ∃ w : W, ComplexParking.mat w *ᵥ ![s0, s0, s0] = ![s0, s0, s0] ∧ b = Ract w a}
  have O0 : O a0 = {a0} := by
    ext b; constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨u, hu, rfl⟩ := (mem w).mp hw
      exact fx u hu
    · rintro rfl; exact ⟨E 1, (mem _).mpr ⟨1, S3.one_mem, rfl⟩, by rw [fx 1 S3.one_mem]⟩
  have R : F \ {a0} = {a | (a ∈ LPark (E c) 1 ∧ Φ a = ![s0, s0, s0]) ∧ a ≠ a0} := rfl
  have c3 : (F \ {a0}).ncard = 3 := by rw [R]; exact n3
  have O1 : ∀ a ∈ F, a ≠ a0 → O a = F \ {a0} := fun a ha ne => by
    ext b; constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨u, hu, rfl⟩ := (mem w).mp hw
      refine ⟨st u hu a ha, fun h => ne ?_⟩
      have h' := congrArg (Ract (E u⁻¹)) (Set.mem_singleton_iff.mp h)
      rwa [fx _ (inv_mem hu), Ract_comp, ← map_mul, inv_mul_cancel, map_one, Ract_one] at h'
    · intro hb
      obtain ⟨u, hu, h⟩ := tr a b ⟨ha, ne⟩ ⟨hb.1, fun e => hb.2 (Set.mem_singleton_iff.mpr e)⟩
      exact ⟨E u, (mem _).mpr ⟨u, hu, rfl⟩, h.symm⟩
  obtain ⟨a1, ha1⟩ := Set.nonempty_of_ncard_ne_zero (by rw [c3]; norm_num : (F \ {a0}).ncard ≠ 0)
  have eq : Orb = {{a0}, F \ {a0}} := by
    ext Q
    constructor
    · rintro ⟨a, ha, rfl⟩
      by_cases h : a = a0
      · subst h; exact Or.inl O0
      · exact Or.inr (O1 a ha h)
    · rintro (rfl | rfl)
      · exact ⟨a0, ha0, O0.symm⟩
      · exact ⟨a1, ha1.1, (O1 a1 ha1.1 ha1.2).symm⟩
  have ne : ({a0} : Set _) ≠ F \ {a0} := fun h => by
    have : a0 ∈ F \ {a0} := h ▸ Set.mem_singleton a0
    exact this.2 rfl
  exact ⟨by rw [eq]; exact Set.ncard_pair ne, a0, ha0, eq, Set.ncard_singleton _, c3⟩

end StrongParking.OrbitMeanExample
