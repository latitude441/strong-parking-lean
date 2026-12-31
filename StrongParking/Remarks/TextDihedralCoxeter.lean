/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.TextDihedral
public import StrongParking.Remarks.AllSystemsRoots
public import StrongParking.Remarks.TextEndNode

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Place: the paper "The Strong Parking Conjecture for reflection groups".

=== PRINTED TEXT (Section 13.1)
"Let $W = I_2(m)$, $m \ge 3$. Then $h = m$ and $\zeta = \omega_0^k$. We use coordinates $(z,w)$ of $V = \C^2$ for which the real form is $w = \overline z$. The group $W$ consists of the rotations $(z,w) \mapsto (\zeta^j z, \zeta^{-j}w)$ and of the $m$ reflections
\[ s_l(z,w) = (\zeta^{-l}w,\ \zeta^{l}z), \qquad l \in \Z/m . \]
The mirror of $s_l$ is the line $w = \zeta^l z$. We take the Coxeter element $c(z,w) = (\zeta^{-1}z, \zeta w)$."

=== HAND PROOF
dihedral_coxeter. Put z = x_0 + i x_1, w = x_0 - i x_1 on R^2 and t = pi/m, so zeta = (cos t + i sin t)^2. The reflection in the unit vector a = (sin t, cos t) is z -> -a^2 (conjugate of z) with a = i e^(-it), that is z -> zeta^(-1) w; this is s_1. The reflection in b = (0,-1) is z -> w; this is s_0. Let W be the group of the isometries of R^2 that are elements of I_2(m) in the coordinates (z,w). A matrix is determined by its values on the points (1,1) and (i,-i), and these points are in the real form; so W is isomorphic to a subgroup of I_2(m). It contains s_1 and s_0. s_l s_(l-1) = c for each l, so the group that s_1 and s_0 generate contains c = s_1 s_0 and, by induction up and down, each s_l. If g is a rotation, then g s_0 is a reflection s_l, so g is in this group also. So s_1 and s_0 generate I_2(m), and W is isomorphic to I_2(m). c^j is the diagonal matrix (zeta^(-j), zeta^j), so c has the order m. (a,b) = -cos(pi/m), so a, b are the simple roots of a simple system of W with the simple reflections s_1, s_0, and c = s_1 s_0 is a Coxeter element. W is irreducible: a stable subspace that is not orthogonal to a contains a, then b, as (a,b) is not 0, and so the plane; in the same way for b; a subspace that is orthogonal to a and b is 0. (D) holds for I_2(m) with the number m (the basic data of Section 13.1). If (D) holds with h and with m, then the sum of all d_i + d*_i is 2h and 2m, so h = m. A reflection of I_2(m) is one of the s_l, each s_l is a reflection, and s_l = s_l' if and only if l = l' modulo m. So there are m reflections.

=== STATEMENTS
m >= 3, Dih m = I_2(m) as a group of matrices in the coordinates (z,w), sD m l = s_l, cD m = c, ze m = zeta = e^(2 pi i/m), J x = (x_0 + i x_1, x_0 - i x_1) for x in the Euclidean plane.
* dihedral_coxeter : (1) (z,w) has w = the conjugate of z if and only if it is J x for a point x of the plane. (2) There are a finite irreducible real reflection group W in the plane, an isomorphism phi from W onto I_2(m) with J(w x) = phi(w) J(x), and a Coxeter element c' of W with phi(c') = c; its order is m. (3) c(z,w) = (zeta^(-1) z, zeta w), and c has the order m. (4) (D) holds for I_2(m) with the number m, and with no other number. (5) s_l(z,w) = (zeta^(-l) w, zeta^l z); the reflections of I_2(m) are the s_l with l in Z/m, and their number is m.

Differences. (1) "Coxeter element" is defined for real groups only: a product of the simple reflections of a simple system. So (2) states it for the real form. (2) "h = m" is stated in both senses of h: the order of a Coxeter element, and the number of (D). (3) The mirror of s_l, zeta = omega_0^k, and the vector (1,0) are in TextRotationMaps.vector_regular; s_l s_(l-1) = c and the factorizations are in TextDihedral.factorizations.

No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the printed sentence.
* dihedral_coxeter : SAME, for the sentences that c is a Coxeter element, that h = m, and that the reflections are the m maps s_l. Not in it: the mirror of s_l and the two sentences on (1,0), which TextClaims.vector_regular has, and s_l s_(l-1) = c with the m reduced factorizations, which TextClaims.factorizations has.
-/

set_option autoImplicit false

namespace StrongParking.TextDihedralCoxeter

open Module Matrix
open ComplexParking ComplexParking.Printed ComplexParking.PLP8
open StrongParking.Remarks (E2 inner2 refl2 refl2_apply)
open scoped RealInnerProductSpace

variable {m : ℕ}

/-- the coordinates `(z, w) = (x_0 + i x_1, x_0 - i x_1)` of a point of the real plane; so `w` is the complex conjugate of `z` -/
noncomputable def J (x : E2) : Fin 2 → ℂ := ![(x 0 : ℂ) + Complex.I * x 1, (x 0 : ℂ) - Complex.I * x 1]

theorem J_form (y : Fin 2 → ℂ) : y 1 = (starRingEnd ℂ) (y 0) ↔ ∃ x : E2, J x = y := by
  constructor
  · intro h
    refine ⟨!₂[(y 0).re, (y 0).im], funext fun i => ?_⟩
    fin_cases i
    · apply Complex.ext <;> simp [J]
    · change _ = y 1
      rw [h]; apply Complex.ext <;> simp [J]
  · rintro ⟨x, rfl⟩
    simp [J, Complex.conj_ofReal, sub_eq_add_neg]

theorem J_inj {x y : E2} (h : J x = J y) : x = y := by
  have h0 := congrFun h 0
  have h1 := congrArg Complex.re h0
  have h2 := congrArg Complex.im h0
  simp [J] at h1 h2
  ext i; fin_cases i
  · exact h1
  · exact h2

theorem mat_det {d d' : Dih m} (h : ∀ x, mat d *ᵥ J x = mat d' *ᵥ J x) : d = d' := by
  have h0 := h !₂[1, 0]
  have h1 := h !₂[0, 1]
  refine mat_inj (Matrix.ext fun i j => ?_)
  have h2 := congrFun h0 i
  have h3 := congrFun h1 i
  simp [J, mulVec, dotProduct, Fin.sum_univ_two] at h2 h3
  have h4 : mat d i 0 - mat d i 1 = mat d' i 0 - mat d' i 1 := by
    refine mul_right_cancel₀ Complex.I_ne_zero ?_
    linear_combination h3
  fin_cases j
  · change mat d i 0 = mat d' i 0; linear_combination (h2 + h4) / 2
  · change mat d i 1 = mat d' i 1; linear_combination (h2 - h4) / 2

/-- the isometries of the real plane that are elements of `I_2(m)` in the coordinates `(z, w)` -/
noncomputable def RD (m : ℕ) : Subgroup (E2 ≃ₗᵢ[ℝ] E2) where
  carrier := {g | ∃ d : Dih m, ∀ x, J (g x) = mat d *ᵥ J x}
  mul_mem' := by
    rintro g g' ⟨d, h⟩ ⟨d', h'⟩
    exact ⟨d * d', fun x => by rw [ComplexParking.mat_mul, ← mulVec_mulVec, ← h', ← h]; rfl⟩
  one_mem' := ⟨1, fun x => by rw [show mat (1 : Dih m) = 1 from rfl, one_mulVec]; rfl⟩
  inv_mem' := by
    rintro g ⟨d, h⟩
    refine ⟨d⁻¹, fun x => ?_⟩
    have h1 := h (g⁻¹ x)
    rw [show g (g⁻¹ x) = x from g.apply_symm_apply x] at h1
    rw [h1, mulVec_mulVec, ← ComplexParking.mat_mul, inv_mul_cancel, show mat (1 : Dih m) = 1 from rfl, one_mulVec]

noncomputable def ph (m : ℕ) : RD m →* Dih m := MonoidHom.mk' (fun w => w.2.choose) fun w w' => mat_det fun x => by
  rw [← (w * w').2.choose_spec, ComplexParking.mat_mul, ← mulVec_mulVec, ← w'.2.choose_spec, ← w.2.choose_spec]; rfl

theorem ph_spec (w : RD m) (x : E2) : J (w.1 x) = mat (ph m w) *ᵥ J x := w.2.choose_spec x

theorem ph_eq {w : RD m} {d : Dih m} (h : ∀ x, J (w.1 x) = mat d *ᵥ J x) : ph m w = d := mat_det fun x => by rw [← ph_spec, h]

theorem ph_inj : Function.Injective (ph m) := fun w w' h => Subtype.ext (LinearIsometryEquiv.ext fun x => J_inj (by rw [ph_spec, ph_spec, h]))

/-! ## The two simple reflections -/

noncomputable def ra (m : ℕ) : E2 := !₂[Real.sin (Real.pi / m), Real.cos (Real.pi / m)]
noncomputable def rb : E2 := !₂[0, -1]

theorem na : ⟪ra m, ra m⟫ = 1 := by rw [inner2]; simp [ra]; nlinarith [Real.sin_sq_add_cos_sq (Real.pi / m)]
theorem nb : ⟪rb, rb⟫ = 1 := by rw [inner2]; simp [rb]
theorem nab : ⟪ra m, rb⟫ = -Real.cos (Real.pi / m) := by rw [inner2]; simp [ra, rb]

theorem ze_half (m : ℕ) : ze m = ((Real.cos (Real.pi / m) : ℂ) + Complex.I * (Real.sin (Real.pi / m) : ℂ)) ^ 2 ∧
    (ze m)⁻¹ = ((Real.cos (Real.pi / m) : ℂ) - Complex.I * (Real.sin (Real.pi / m) : ℂ)) ^ 2 := by
  have h1 : ze m = ((Real.cos (Real.pi / m) : ℂ) + Complex.I * (Real.sin (Real.pi / m) : ℂ)) ^ 2 := by
    rw [mul_comm Complex.I, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, ← Complex.exp_nat_mul, ze]
    congr 1; push_cast; ring
  have h2 : ((Real.sin (Real.pi / m) : ℂ)) ^ 2 + ((Real.cos (Real.pi / m) : ℂ)) ^ 2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq (Real.pi / m)
  refine ⟨h1, inv_eq_of_mul_eq_one_right ?_⟩
  rw [h1, ← mul_pow]
  have h3 : ((Real.cos (Real.pi / m) : ℂ) + Complex.I * (Real.sin (Real.pi / m) : ℂ)) * ((Real.cos (Real.pi / m) : ℂ) - Complex.I * (Real.sin (Real.pi / m) : ℂ)) = 1 := by
    linear_combination h2 - ((Real.sin (Real.pi / m) : ℂ)) ^ 2 * Complex.I_sq
  rw [h3, one_pow]

theorem J_ra (x : E2) : J (refl2 (ra m) x) = mat (sD m 1) *ᵥ J x := by
  have h2 : ((Real.sin (Real.pi / m) : ℂ)) ^ 2 + ((Real.cos (Real.pi / m) : ℂ)) ^ 2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq (Real.pi / m)
  have hI := Complex.I_sq
  rw [refl2_apply na, inner2]
  change _ = mat (sD m 1) *ᵥ ![(x 0 : ℂ) + Complex.I * x 1, (x 0 : ℂ) - Complex.I * x 1]
  rw [sD_vec, zpow_one, (ze_half m).2, (ze_half m).1]
  generalize hS : Real.sin (Real.pi / m) = S at *
  generalize hC : Real.cos (Real.pi / m) = C at *
  have e0 : (x - (2 * (ra m 0 * x 0 + ra m 1 * x 1)) • ra m) 0 = x 0 - 2 * (S * x 0 + C * x 1) * S := by simp [ra, hS, hC]
  have e1 : (x - (2 * (ra m 0 * x 0 + ra m 1 * x 1)) • ra m) 1 = x 1 - 2 * (S * x 0 + C * x 1) * C := by simp [ra, hS, hC]
  unfold J
  rw [e0, e1]
  push_cast
  funext i; fin_cases i
  · simp only [Fin.zero_eta, cons_val_zero]
    linear_combination (-((x 0 : ℂ) + Complex.I * x 1)) * h2 + (-2 * S * C * x 1 - S ^ 2 * x 0 + Complex.I * S ^ 2 * x 1) * hI
  · simp only [Fin.mk_one, cons_val_one, cons_val_zero]
    linear_combination (-((x 0 : ℂ) - Complex.I * x 1)) * h2 + (-2 * S * C * x 1 - S ^ 2 * x 0 - Complex.I * S ^ 2 * x 1) * hI

theorem J_rb (x : E2) : J (refl2 rb x) = mat (sD m 0) *ᵥ J x := by
  rw [refl2_apply nb, inner2]
  change _ = mat (sD m 0) *ᵥ ![(x 0 : ℂ) + Complex.I * x 1, (x 0 : ℂ) - Complex.I * x 1]
  rw [sD_vec]
  funext i; fin_cases i
  · simp [J, rb]; ring
  · simp [J, rb]; ring

noncomputable def sg (m : ℕ) : Fin 2 → RD m := ![⟨refl2 (ra m), _, J_ra⟩, ⟨refl2 rb, _, J_rb⟩]

theorem ph0 : ph m (sg m 0) = sD m 1 := ph_eq J_ra
theorem ph1 : ph m (sg m 1) = sD m 0 := ph_eq J_rb

theorem dih_gen (hm : 3 ≤ m) : Subgroup.closure {sD m 1, sD m 0} = ⊤ := by
  rw [eq_top_iff]
  set H := Subgroup.closure {sD m 1, sD m 0}
  have h1 : sD m 1 ∈ H := Subgroup.subset_closure (by simp)
  have h0 : sD m 0 ∈ H := Subgroup.subset_closure (by simp)
  have hc : cD m ∈ H := by rw [← ss 1]; exact H.mul_mem h1 (by rwa [sub_self])
  have hs : ∀ l : ℤ, sD m l ∈ H := fun l => by
    induction l using Int.induction_on with
    | zero => exact h0
    | succ i ih =>
      have := ss (m := m) ((i : ℤ) + 1)
      rw [add_sub_cancel_right] at this
      rw [eq_mul_inv_of_mul_eq this]; exact H.mul_mem hc (H.inv_mem ih)
    | pred i ih =>
      have := ss (m := m) (-(i : ℤ))
      rw [eq_inv_mul_of_mul_eq this]; exact H.mul_mem (H.inv_mem ih) hc
  intro g _
  rcases el_cases hm g with ⟨a, b, hab, h⟩ | ⟨l, rfl⟩
  · have h2 : g * sD m 0 ∈ H := by
      rcases el_cases hm (g * sD m 0) with ⟨a', b', hab', h'⟩ | ⟨l, hl⟩
      · rw [ComplexParking.mat_mul, h, sD_mat] at h'
        have h3 := congrFun (congrFun h' 0) 0
        simp [Matrix.mul_apply, Fin.sum_univ_two] at h3
        rw [← h3, zero_mul] at hab'; exact absurd hab' zero_ne_one
      · rw [hl]; exact hs l
    have := H.mul_mem h2 (H.inv_mem h0)
    rwa [mul_inv_cancel_right] at this
  · exact hs l

theorem gen (hm : 3 ≤ m) : Subgroup.closure {sg m 0, sg m 1} = ⊤ := by
  rw [eq_top_iff]
  intro w _
  have h1 : ph m w ∈ (Subgroup.closure {sg m 0, sg m 1}).map (ph m) := by
    rw [MonoidHom.map_closure, Set.image_pair, ph0, ph1, dih_gen hm]; trivial
  obtain ⟨w', h2, h3⟩ := h1
  exact ph_inj h3 ▸ h2

theorem ph_surj (hm : 3 ≤ m) : Function.Surjective (ph m) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← dih_gen hm, Subgroup.closure_le]
  rintro _ (rfl | rfl)
  · exact ⟨_, ph0⟩
  · exact ⟨_, ph1⟩

theorem cD_pow (k : ℕ) : mat (cD m ^ k) = !![((ze m)⁻¹) ^ k, 0; 0, ze m ^ k] := by
  induction k with
  | zero => rw [pow_zero, pow_zero, pow_zero, show mat (1 : Dih m) = 1 from rfl, Matrix.one_fin_two]
  | succ k ih => rw [pow_succ, ComplexParking.mat_mul, ih, cD_mat, Matrix.mul_fin_two]; simp [pow_succ]

theorem ord_cD (hm : 3 ≤ m) : orderOf (cD m) = m := by
  have hz := Complex.isPrimitiveRoot_exp m (by omega)
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (mat_inj ?_)) (hz.dvd_of_pow_eq_one _ ?_)
  · rw [cD_pow, inv_pow, ze_pow, inv_one, show mat (1 : Dih m) = 1 from rfl, Matrix.one_fin_two]
  · have h1 := cD_pow (m := m) (orderOf (cD m))
    rw [pow_orderOf_eq_one, show mat (1 : Dih m) = 1 from rfl] at h1
    have h2 := congrFun (congrFun h1 1) 1
    have h3 : ze m ^ orderOf (cD m) = 1 := by simpa using h2.symm
    exact h3

theorem sin_pos (hm : 3 ≤ m) : 0 < Real.sin (Real.pi / m) := by
  have h1 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos]

theorem cos_pos (hm : 3 ≤ m) : 0 < Real.cos (Real.pi / m) := by
  have h1 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  refine Real.cos_pos_of_mem_Ioo ⟨by have : 0 < Real.pi / m := by positivity
                                     linarith [Real.pi_pos], ?_⟩
  rw [div_lt_div_iff_of_pos_left Real.pi_pos (by linarith) two_pos]; linarith

theorem isReflIn (i : Fin 2) : NCCount.IsReflIn (![ra m, rb] i) (sg m i).1 := by
  have key : ∀ b : E2, ⟪b, b⟫ = 1 → NCCount.IsReflIn b (refl2 b) := fun b hb =>
    ⟨fun h => by rw [h, inner_zero_left] at hb; exact zero_ne_one hb, fun x => by rw [refl2_apply hb, hb, div_one]⟩
  fin_cases i
  · exact key _ na
  · exact key _ nb

theorem finIrr (hm : 3 ≤ m) : NCCount.IsFinIrrRefl (RD m) := by
  have hf : Finite (Dih m) := (dih_crg hm).finite
  refine ⟨Finite.of_injective _ ph_inj, le_antisymm ?_ ?_, inferInstance, fun E hE => ?_⟩
  · rw [Subgroup.closure_le]; exact fun g hg => hg.1
  · have h1 := congrArg (Subgroup.map (RD m).subtype) (gen hm)
    rw [MonoidHom.map_closure, Set.image_pair, ← MonoidHom.range_eq_map, Subgroup.range_subtype] at h1
    conv_lhs => rw [← h1]
    refine Subgroup.closure_mono ?_
    rintro _ (rfl | rfl)
    · exact ⟨(sg m 0).2, ra m, isReflIn 0⟩
    · exact ⟨(sg m 1).2, rb, isReflIn 1⟩
  · have step : ∀ b : E2, ⟪b, b⟫ = 1 → refl2 b ∈ RD m → ∀ x ∈ E, ⟪b, x⟫ ≠ 0 → b ∈ E := fun b hb hW x hx h => by
      have h1 := E.sub_mem hx (hE _ hW x hx)
      rw [refl2_apply hb, sub_sub_cancel] at h1
      exact (E.smul_mem_iff (mul_ne_zero two_ne_zero h)).mp h1
    have hS := (sin_pos hm).ne'
    have g : ⟪ra m, rb⟫ ≠ 0 := by rw [nab]; exact neg_ne_zero.mpr (cos_pos hm).ne'
    have s0 := step (ra m) na (sg m 0).2
    have s1 := step rb nb (sg m 1).2
    have both : ra m ∈ E → rb ∈ E → E = ⊤ := fun h0 h1 => by
      rw [eq_top_iff]
      intro x _
      have e : x = (x 0 / Real.sin (Real.pi / m)) • ra m + (x 0 / Real.sin (Real.pi / m) * Real.cos (Real.pi / m) - x 1) • rb := by
        ext i; fin_cases i
        · simp [ra, rb]; field_simp
        · simp [ra, rb]
      rw [e]; exact E.add_mem (E.smul_mem _ h0) (E.smul_mem _ h1)
    by_cases h0 : ra m ∈ E
    · exact Or.inr (both h0 (s1 _ h0 (by rwa [real_inner_comm])))
    by_cases h1 : rb ∈ E
    · exact Or.inr (both (s0 rb h1 g) h1)
    left
    rw [Submodule.eq_bot_iff]
    intro x hx
    have a0 : ⟪ra m, x⟫ = 0 := by by_contra h; exact h0 (s0 x hx h)
    have a1 : ⟪rb, x⟫ = 0 := by by_contra h; exact h1 (s1 x hx h)
    rw [inner2] at a0 a1
    simp [rb] at a1
    simp [ra, a1] at a0
    ext i; fin_cases i
    · exact a0.resolve_left hS
    · exact a1

theorem ord_sg (hm : 3 ≤ m) : orderOf (sg m 0 * sg m 1) = m := by
  rw [← orderOf_injective (ph m) ph_inj, map_mul, ph0, ph1]
  have := ss (m := m) 1
  rw [sub_self] at this
  rw [this, ord_cD hm]

theorem sg_sq (i : Fin 2) : sg m i * sg m i = 1 := by
  refine ph_inj ?_
  have h : ∀ l : ℤ, sD m l * sD m l = 1 := fun l => mat_inj (by
    have h2 := zpow_ne_zero l (ze_ne m)
    rw [ComplexParking.mat_mul, sD_mat, Matrix.mul_fin_two, show mat (1 : Dih m) = 1 from rfl, Matrix.one_fin_two]; simp [h2])
  rw [map_mul, map_one]
  fin_cases i
  · change ph m (sg m 0) * ph m (sg m 0) = 1; rw [ph0, h]
  · change ph m (sg m 1) * ph m (sg m 1) = 1; rw [ph1, h]

theorem ord_sg' (hm : 3 ≤ m) : orderOf (sg m 1 * sg m 0) = m := by
  rw [show sg m 1 * sg m 0 = (sg m 0 * sg m 1)⁻¹ from (inv_eq_of_mul_eq_one_right (by rw [mul_assoc, ← mul_assoc (sg m 1), sg_sq 1, one_mul, sg_sq 0])).symm, orderOf_inv, ord_sg hm]

theorem lin (hm : 3 ≤ m) : LinearIndependent ℝ ![ra m, rb] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h0 := congrArg (fun v : E2 => v 0) h
  have h1 := congrArg (fun v : E2 => v 1) h
  simp [ra, rb] at h0 h1
  have hs : s = 0 := h0.resolve_right (sin_pos hm).ne'
  rw [hs] at h1
  exact ⟨hs, by simpa using h1⟩

theorem sys (hm : 3 ≤ m) : ∃ α : Basis (Fin 2) ℝ E2, NCL.Sys (RD m) α (sg m) := by
  let α : Basis (Fin 2) ℝ E2 := basisOfLinearIndependentOfCardEqFinrank (lin hm) (by simp)
  have hα : ∀ i, α i = ![ra m, rb] i := fun i => by simp [α]
  have h0 : α 0 = ra m := hα 0
  have h1 : α 1 = rb := hα 1
  refine ⟨α, ⟨fun i => ?_, fun i => by rw [hα]; exact isReflIn i, fun i j hij => ?_, ?_⟩⟩
  · rw [norm_eq_sqrt_real_inner]
    fin_cases i
    · change Real.sqrt ⟪α 0, α 0⟫ = 1; rw [h0, na, Real.sqrt_one]
    · change Real.sqrt ⟪α 1, α 1⟫ = 1; rw [h1, nb, Real.sqrt_one]
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change ⟪α 0, α 1⟫ = -Real.cos (Real.pi / orderOf (sg m 0 * sg m 1))
      rw [ord_sg hm, h0, h1, nab]
    · change ⟪α 1, α 0⟫ = -Real.cos (Real.pi / orderOf (sg m 1 * sg m 0))
      rw [ord_sg' hm, h0, h1, real_inner_comm, nab]
    · exact absurd rfl hij
  · rw [← gen hm]; congr 1; ext x; simp [Fin.exists_fin_two, eq_comm]

theorem coxeter (hm : 3 ≤ m) : NCCount.IsCoxeterElt (RD m) (sg m 0 * sg m 1) := by
  obtain ⟨α, h⟩ := sys hm
  obtain ⟨c, hc, e⟩ := TextEndNode.sys_cox h
  have e2 : (List.ofFn (sg m)).prod = sg m 0 * sg m 1 := by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons, List.prod_nil, mul_one]; rfl
  rw [← e2, ← e]; exact hc

/-- the number `h` of (D) is `m` and no other number -/
theorem duality_eq (hm : 3 ≤ m) {h : ℕ} (hh : IsDuality (Dih m) h) : h = m := by
  have hC := dih_crg hm
  have hD : IsDuality (Dih m) m := (dih_setting hm).isDual
  obtain ⟨⟨d, hd⟩, ds, hds⟩ := exists_degrees hC
  obtain ⟨σ, h5⟩ := (duality_iff_lists hC hd hds).mp hh
  obtain ⟨τ, h6⟩ := (duality_iff_lists hC hd hds).mp hD
  have h7 : ∑ i, (d i + ds (σ i)) = ∑ i, (d i + ds (τ i)) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp σ ds, Equiv.sum_comp τ ds]
  simp only [h5, h6, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h7
  omega

/-- **Section 13.1, first paragraph**: `h = m`, the `m` reflections `s_l`, and `c(z,w) = (ζ⁻¹ z, ζ w)` is a Coxeter element of `I_2(m)`. -/
theorem dihedral_coxeter (hm : 3 ≤ m) :
    (∀ y : Fin 2 → ℂ, y 1 = (starRingEnd ℂ) (y 0) ↔ ∃ x : E2, J x = y) ∧
    (∃ (W : Subgroup (E2 ≃ₗᵢ[ℝ] E2)) (φ : W ≃* Dih m) (c : W), NCCount.IsFinIrrRefl W ∧ (∀ (w : W) (x : E2), J (w.1 x) = mat (φ w) *ᵥ J x) ∧
      NCCount.IsCoxeterElt W c ∧ φ c = cD m ∧ orderOf c = m) ∧
    (∀ z w : ℂ, mat (cD m) *ᵥ ![z, w] = ![(ze m)⁻¹ * z, ze m * w]) ∧ orderOf (cD m) = m ∧
    IsDuality (Dih m) m ∧ (∀ h, IsDuality (Dih m) h → h = m) ∧
    (∀ (l : ℤ) (z w : ℂ), mat (sD m l) *ᵥ ![z, w] = ![(ze m ^ l)⁻¹ * w, ze m ^ l * z]) ∧
    {r : Dih m | IsRefl r} = Set.range (fun l : ZMod m => sD m (l.val : ℤ)) ∧ {r : Dih m | IsRefl r}.ncard = m := by
  have : NeZero m := ⟨by omega⟩
  have hs := (TextClaims.factorizations hm).2.2.2.1
  have hset : {r : Dih m | IsRefl r} = Set.range (fun l : ZMod m => sD m (l.val : ℤ)) := by
    ext r
    constructor
    · intro hr
      obtain ⟨l, rfl⟩ := (TextClaims.refl_iff hm r).mp hr
      exact ⟨(l : ZMod m), by change sD m _ = _; rw [hs]; simp⟩
    · rintro ⟨l, rfl⟩; exact (TextClaims.refl_iff hm _).mpr ⟨_, rfl⟩
  refine ⟨J_form, ⟨RD m, MulEquiv.ofBijective (ph m) ⟨ph_inj, ph_surj hm⟩, sg m 0 * sg m 1, finIrr hm, ph_spec, coxeter hm, ?_, ord_sg hm⟩, cD_vec, ord_cD hm,
    (dih_setting hm).isDual, fun h hh => duality_eq hm hh, sD_vec, hset, ?_⟩
  · change ph m (sg m 0 * sg m 1) = _
    have := ss (m := m) 1
    rw [sub_self] at this
    rw [map_mul, ph0, ph1, this]
  · rw [hset, ← Set.image_univ, Set.ncard_image_of_injective, Set.ncard_univ, Nat.card_zmod]
    intro l l' H
    have h1 : sD m (l.val : ℤ) = sD m (l'.val : ℤ) := H
    rw [hs] at h1; simpa using h1

end StrongParking.TextDihedralCoxeter
