/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Statements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# For which roots of unity every system has the bijection

## Hand proof

Let W be a finite irreducible real reflection group of rank n, c a Coxeter element, h its order, k ≥ 1, D = kh + 1, u prime to kh and ω = exp(2πiu/(kh)). A bijection for T is a bijection V^T → Park_c(k) that commutes with W and
carries the multiplication by ω to g.

All or none (`some_or_all`). The complexified group W satisfies (D), and c has a regular eigenvector for exp(-2πi/h). By Theorem 1.4 (in the form with one system) the following are equivalent: some system has the bijection; exp(2πiu/h) is
an eigenvalue of c; u is congruent to an exponent modulo h; every reduced system has the bijection. (The eigenvalues of the real matrix c are closed under complex conjugation, so exp(2πiu/h) can replace its inverse.)

The sentence (`bijection_for_all_systems`). Let every system have the bijection. A reduced system T_0 with a bijection for exp(2πi/(kh)) exists (Theorem 1.1), and it has D^n fixed points, so Park_c(k) has D^n elements. So every system has D^n
fixed points. The multiplicities of the fixed points are at least 1, and their sum is D^n, so all are 1, and every system is reduced. By Theorem 1.2 (3) the pair (W,k) is one of the cases listed there. As T_0 has the bijection for ω, u is
congruent to an exponent. Conversely, in the cases of Theorem 1.2 (3) every system is reduced, and if u is congruent to an exponent then every reduced system has the bijection.

The example. Let W be a finite irreducible real reflection group of rank 2 with 10 elements, with the simple reflections s_0, s_1 and c = s_0 s_1 (`order_five`). From s_0 c = c^(-1) s_0 each element of W is c^i or c^i s_0, so 10 ≤ 2h. Also h
divides 10. If h = 10, then c generates W, so W is commutative and c = c^(-1), which is false. So h = 5. By Theorem 1.2 (3) every system for k = 1 is reduced. The exponents are congruent to 1 and -1 modulo 5, because
exp(2πi/5) is an eigenvalue of c and with it its conjugate; there are only two of them. So 2 is not congruent to an exponent, and no system has the bijection for u = 2.

The group exists (`exists_dihedral_ten`). Take the unit vectors (1, 0) and (-cos(π/5), sin(π/5)) and their reflections s_0, s_1 in ℝ^2. The product s_0 s_1 is the rotation through 2π/5, of the order 5. Each element of the group W that
they generate is a power of s_0 s_1 or such a power times s_0, so |W| ≤ 10; and 5 and 2 divide |W|, so |W| = 10. The two vectors are a basis and are not orthogonal, so an invariant subspace that contains a vector not orthogonal to both
contains both; thus W is irreducible. Their scalar product is -cos(π/5), so s_0, s_1 are the reflections of a simple system, and s_0 s_1 is a Coxeter element.

The same for the group of the matrices diag(a, a^(-1)) and antidiag(a^(-1), a) with a^5 = 1, which has 10 elements, the degrees 2, 5 and the codegrees 3, 0: 2 is not congruent to 4 or 1 modulo 5.

## Fidelity statement

Fidelity (verdicts of a reader who did not write the file): `bijection_for_all_systems` SAME. `some_or_all` STRONGER: one system with the bijection, reduced or not, gives it for every reduced system; the printed reason (Theorem 1.3) is
not a part of the statement. `dihedral_ten` SAME; it adds that the group and a system exist and that h = 5. `dihedral_ten_matrices` SAME, for the matrix group of Section 13.

Printed (Section 1, after Theorem 1.4): "For the dihedral group of order 10, k = 1 and u = 2, every system is reduced, and no system has the bijection in (1)." And: "Statement (1) concerns only the reduced systems. By Theorem 1.3 their fixed point sets are all isomorphic, with the actions of W and of multiplication by ω, so the bijection exists for all of them or for none.
For real W it exists for all systems if and only if (W,k) is one of the cases of Theorem 1.2(3) and u is congruent to an exponent of W modulo h. Indeed, suppose that every system has the bijection. Then every system has (kh+1)^n fixed points and is reduced.
So Theorem 1.2(3) gives the first condition, on the group and the parameter, and Theorem 1.4 gives the second, on the root of unity. The converse follows from the same two theorems."

Lean states: `bijection_for_all_systems`, the equivalence, with k = m + 1, h the order of c, u an integer prime to kh, and the exponents d_i - 1 for each list d of the degrees of the group of complex matrices of W; `some_or_all`, one system has the
bijection if and only if all reduced systems have it; `dihedral_ten`, a finite irreducible real reflection group of rank 2 with 10 elements and a Coxeter element exist, and for each such
group and each Coxeter element c: h = 5, systems of degree 6 exist, all are reduced and none has the bijection for exp(2πi·2/5); `dihedral_ten_matrices`, the same for the matrix group above and each c with the eigenvalue
exp(-2πi/5). Differences: "dihedral group of order 10" is written as "finite irreducible real reflection group of rank 2 with 10 elements"; the matrix group is the one of Section 13 in the coordinates (z, w). The condition "u prime to kh" is the one of Theorem 1.4.
-/

namespace StrongParking.Remarks

/-! ## The real dihedral group with 10 elements -/
section existence

open Module
open scoped RealInnerProductSpace

/-- in a group that two involutions `a`, `b` generate, each element is a power of `ab` or such a power times `a` -/
theorem cover_two {G : Type*} [Group G] {a b : G} (ha : a * a = 1) (hb : b * b = 1) (hg : Subgroup.closure {a, b} = ⊤) (w : G) :
    ∃ i : ℤ, w = (a * b) ^ i ∨ w = (a * b) ^ i * a := by
  have i0 : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have i1 : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  have hsc : SemiconjBy a (a * b) (a * b)⁻¹ := by
    unfold SemiconjBy
    rw [_root_.mul_inv_rev, i0, i1, ← mul_assoc, ha, one_mul, mul_assoc, ha, mul_one]
  have hj : ∀ j : ℤ, a * (a * b) ^ j = (a * b) ^ (-j) * a := fun j => by
    have := hsc.zpow_right j
    rw [_root_.inv_zpow'] at this
    exact this
  have hw : w ∈ Subgroup.closure {a, b} := by rw [hg]; trivial
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨0, Or.inr (by simp)⟩
    · exact ⟨-1, Or.inr (by rw [← hj, zpow_one, ← mul_assoc, ha, one_mul])⟩
  | one => exact ⟨0, Or.inl (by simp)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨i, rfl | rfl⟩ := hx <;> obtain ⟨j, rfl | rfl⟩ := hy
    · exact ⟨i + j, Or.inl (_root_.zpow_add _ _ _).symm⟩
    · exact ⟨i + j, Or.inr (by rw [_root_.zpow_add, mul_assoc])⟩
    · exact ⟨i + -j, Or.inr (by rw [mul_assoc, hj, _root_.zpow_add, mul_assoc])⟩
    · exact ⟨i + -j, Or.inl (by rw [mul_assoc, ← mul_assoc a, hj, mul_assoc, ha, mul_one, _root_.zpow_add])⟩
  | inv x _ hx =>
    obtain ⟨i, rfl | rfl⟩ := hx
    · exact ⟨-i, Or.inl (_root_.zpow_neg _ _).symm⟩
    · exact ⟨i, Or.inr (by rw [_root_.mul_inv_rev, i0, ← _root_.zpow_neg, hj, neg_neg])⟩

abbrev E2 := EuclideanSpace ℝ (Fin 2)

theorem inner2 (x y : E2) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-- the reflection in the unit vector `b` -/
noncomputable def refl2 (b : E2) : E2 ≃ₗᵢ[ℝ] E2 := (ℝ ∙ b)ᗮ.reflection

theorem refl2_apply {b : E2} (hb : ⟪b, b⟫ = 1) (x : E2) : refl2 b x = x - (2 * ⟪b, x⟫) • b := by
  have h1 : ‖b‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hb]
  rw [refl2, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id, id_eq, h1, div_one]
  module

noncomputable def v0 : E2 := !₂[1, 0]
noncomputable def v1 : E2 := !₂[-Real.cos (Real.pi / 5), Real.sin (Real.pi / 5)]

theorem n0 : ⟪v0, v0⟫ = 1 := by rw [inner2]; simp [v0]
theorem n1 : ⟪v1, v1⟫ = 1 := by rw [inner2]; simp [v1, -Real.cos_pi_div_five]; nlinarith [Real.sin_sq_add_cos_sq (Real.pi / 5)]
theorem n01 : ⟪v0, v1⟫ = -Real.cos (Real.pi / 5) := by rw [inner2]; simp [v0, v1, -Real.cos_pi_div_five]

theorem sin5 : 0 < Real.sin (Real.pi / 5) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
theorem cos5 : 0 < Real.cos (Real.pi / 5) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- the product of the two reflections is the rotation through `2π/5` -/
theorem rot_step (x : E2) : (refl2 v0 (refl2 v1 x)) 0 = Real.cos (2 * (Real.pi / 5)) * x 0 - Real.sin (2 * (Real.pi / 5)) * x 1 ∧
    (refl2 v0 (refl2 v1 x)) 1 = Real.sin (2 * (Real.pi / 5)) * x 0 + Real.cos (2 * (Real.pi / 5)) * x 1 := by
  have h := Real.sin_sq_add_cos_sq (Real.pi / 5)
  rw [refl2_apply n0, refl2_apply n1, inner2, inner2, Real.cos_two_mul, Real.sin_two_mul]
  constructor
  · simp [v0, v1, -Real.cos_pi_div_five]; ring
  · simp [v0, v1, -Real.cos_pi_div_five]; linear_combination (-2 * x 1) * h

/-- the group that the two reflections generate -/
noncomputable def W10 : Subgroup (E2 ≃ₗᵢ[ℝ] E2) := Subgroup.closure {refl2 v0, refl2 v1}

noncomputable def s10 : Fin 2 → W10 := ![⟨refl2 v0, Subgroup.subset_closure (by simp)⟩, ⟨refl2 v1, Subgroup.subset_closure (by simp)⟩]

theorem sq_refl2 {b : E2} : refl2 b * refl2 b = 1 := by
  refine LinearIsometryEquiv.ext fun x => ?_
  change refl2 b (refl2 b x) = x
  exact Submodule.reflection_reflection _ x

theorem s10_sq (i : Fin 2) : s10 i * s10 i = 1 := by
  fin_cases i <;> exact Subtype.ext sq_refl2

theorem rot_pow (k : ℕ) (x : E2) : (((s10 0 * s10 1) ^ k : W10).1 x) 0 = Real.cos (k * (2 * (Real.pi / 5))) * x 0 - Real.sin (k * (2 * (Real.pi / 5))) * x 1 ∧
    (((s10 0 * s10 1) ^ k : W10).1 x) 1 = Real.sin (k * (2 * (Real.pi / 5))) * x 0 + Real.cos (k * (2 * (Real.pi / 5))) * x 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    have h := rot_step (((s10 0 * s10 1) ^ k : W10).1 x)
    have e : ((k + 1 : ℕ) : ℝ) * (2 * (Real.pi / 5)) = 2 * (Real.pi / 5) + k * (2 * (Real.pi / 5)) := by push_cast; ring
    rw [e, Real.cos_add, Real.sin_add]
    rw [ih.1, ih.2] at h
    refine ⟨Eq.trans h.1 (by ring), Eq.trans h.2 (by ring)⟩

theorem ord10 : orderOf (s10 0 * s10 1) = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine orderOf_eq_prime (Subtype.ext (LinearIsometryEquiv.ext fun x => ?_)) fun h => ?_
  · have h := rot_pow 5 x
    have e : ((5 : ℕ) : ℝ) * (2 * (Real.pi / 5)) = 2 * Real.pi := by push_cast; ring
    rw [e, Real.cos_two_pi, Real.sin_two_pi] at h
    ext i; fin_cases i
    · exact h.1.trans (by simp)
    · exact h.2.trans (by simp)
  · have h1 := (rot_pow 1 v0).1
    rw [pow_one, h] at h1
    have h2 : (1 : ℝ) = Real.cos (2 * (Real.pi / 5)) := by simpa [v0] using h1
    rw [Real.cos_two_mul] at h2
    nlinarith [sin5, Real.sin_sq_add_cos_sq (Real.pi / 5)]

theorem gen10 : Subgroup.closure {s10 0, s10 1} = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨g, hg⟩ -
  have h : (Subgroup.closure {s10 0, s10 1}).map W10.subtype = W10 := by
    rw [MonoidHom.map_closure, Set.image_pair]; rfl
  rw [← h] at hg
  obtain ⟨g', hg', e⟩ := hg
  rwa [show (⟨g, _⟩ : W10) = g' from Subtype.ext e.symm]

theorem card10 : Nat.card W10 = 10 := by
  have hs := fun w => cover_two (s10_sq 0) (s10_sq 1) gen10 w
  have hf : Function.Surjective fun p : Subgroup.zpowers (s10 0 * s10 1) × Fin 2 => (p.1 : W10) * s10 0 ^ (p.2 : ℕ) := fun w => by
    obtain ⟨i, h | h⟩ := hs w
    · exact ⟨(⟨_, i, rfl⟩, 0), by simp [h]⟩
    · exact ⟨(⟨_, i, rfl⟩, 1), by simp [h]⟩
  have hz : Nat.card (Subgroup.zpowers (s10 0 * s10 1)) = 5 := by rw [Nat.card_zpowers, ord10]
  have : Finite (Subgroup.zpowers (s10 0 * s10 1)) := Nat.finite_of_card_ne_zero (by rw [hz]; norm_num)
  have hfin : Finite W10 := Finite.of_surjective _ hf
  have h1 := Nat.card_le_card_of_surjective _ hf
  rw [Nat.card_prod, hz, Nat.card_eq_fintype_card (α := Fin 2), Fintype.card_fin] at h1
  have h2 : 5 ∣ Nat.card W10 := ord10 ▸ orderOf_dvd_natCard _
  have h3 : 2 ∣ Nat.card W10 := by
    have : orderOf (s10 0) = 2 := orderOf_eq_prime (by rw [pow_two]; exact s10_sq 0) fun h => by
      have h4 := congrArg (fun g : W10 => (g.1 v0) 0) h
      have h5 : (refl2 v0 v0) 0 = v0 0 := h4
      rw [refl2_apply n0, n0] at h5
      norm_num [v0] at h5
    have h5 := orderOf_dvd_natCard (s10 0)
    rwa [this] at h5
  have h4 := Nat.card_pos (α := W10)
  omega

theorem isRefl10 (i : Fin 2) : NCCount.IsReflIn (![v0, v1] i) (s10 i).1 := by
  have key : ∀ b : E2, ⟪b, b⟫ = 1 → NCCount.IsReflIn b (refl2 b) := fun b hb =>
    ⟨fun h => by rw [h, inner_zero_left] at hb; exact zero_ne_one hb, fun x => by rw [refl2_apply hb, hb, div_one]⟩
  fin_cases i
  · exact key _ n0
  · exact key _ n1

theorem finIrr10 : NCCount.IsFinIrrRefl W10 := by
  refine ⟨Nat.finite_of_card_ne_zero (by rw [card10]; norm_num), le_antisymm ?_ ?_, inferInstance, fun E hE => ?_⟩
  · rw [Subgroup.closure_le]; exact fun g hg => hg.1
  · refine Subgroup.closure_mono ?_
    rintro _ (rfl | rfl)
    · exact ⟨(s10 0).2, v0, isRefl10 0⟩
    · exact ⟨(s10 1).2, v1, isRefl10 1⟩
  · have step : ∀ b : E2, ⟪b, b⟫ = 1 → refl2 b ∈ W10 → ∀ x ∈ E, ⟪b, x⟫ ≠ 0 → b ∈ E := fun b hb hW x hx h => by
      have h1 := E.sub_mem hx (hE _ hW x hx)
      rw [refl2_apply hb, sub_sub_cancel] at h1
      exact (E.smul_mem_iff (mul_ne_zero two_ne_zero h)).mp h1
    have g : ⟪v0, v1⟫ ≠ 0 := by rw [n01]; exact neg_ne_zero.mpr cos5.ne'
    have s0 := step v0 n0 (s10 0).2
    have s1 := step v1 n1 (s10 1).2
    have both : v0 ∈ E → v1 ∈ E → E = ⊤ := fun h0 h1 => by
      rw [eq_top_iff]
      intro x _
      have e : x = (x 0 + x 1 / Real.sin (Real.pi / 5) * Real.cos (Real.pi / 5)) • v0 + (x 1 / Real.sin (Real.pi / 5)) • v1 := by
        have := sin5.ne'
        ext i; fin_cases i
        · simp [v0, v1, -Real.cos_pi_div_five]
        · simp [v0, v1, -Real.cos_pi_div_five]; field_simp
      rw [e]; exact E.add_mem (E.smul_mem _ h0) (E.smul_mem _ h1)
    by_cases h0 : v0 ∈ E
    · exact Or.inr (both h0 (s1 v0 h0 (by rwa [real_inner_comm])))
    by_cases h1 : v1 ∈ E
    · exact Or.inr (both (s0 v1 h1 g) h1)
    left
    rw [Submodule.eq_bot_iff]
    intro x hx
    have a0 : ⟪v0, x⟫ = 0 := by by_contra h; exact h0 (s0 x hx h)
    have a1 : ⟪v1, x⟫ = 0 := by by_contra h; exact h1 (s1 x hx h)
    rw [inner2] at a0 a1
    simp [v0, v1, -Real.cos_pi_div_five] at a0 a1
    rw [a0, mul_zero, neg_zero, zero_add] at a1
    have a2 := (mul_eq_zero.mp a1).resolve_left sin5.ne'
    ext i; fin_cases i
    · exact a0
    · exact a2

theorem coxeter10 : NCCount.IsCoxeterElt W10 (s10 0 * s10 1) := by
  have hli : LinearIndependent ℝ ![v0, v1] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have h0 := congrArg (fun v : E2 => v 0) h
    have h1 := congrArg (fun v : E2 => v 1) h
    simp [v0, v1, -Real.cos_pi_div_five] at h0 h1
    have ht : t = 0 := h1.resolve_right sin5.ne'
    rw [ht] at h0
    exact ⟨by simpa using h0, ht⟩
  let α : Basis (Fin 2) ℝ E2 := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hα : ∀ i, α i = ![v0, v1] i := fun i => by simp [α]
  unfold NCCount.IsCoxeterElt
  rw [finrank_euclideanSpace_fin]
  refine ⟨α, s10, fun i => ?_, fun i => by rw [hα]; exact isRefl10 i, fun i j hij => ?_, ?_, by simp [List.ofFn_succ]⟩
  · rw [hα, norm_eq_sqrt_real_inner]
    fin_cases i
    · exact (congrArg Real.sqrt n0).trans Real.sqrt_one
    · exact (congrArg Real.sqrt n1).trans Real.sqrt_one
  · have o' : orderOf (s10 1 * s10 0) = 5 := by
      rw [show s10 1 * s10 0 = (s10 0 * s10 1)⁻¹ from (inv_eq_of_mul_eq_one_right (by rw [mul_assoc, ← mul_assoc (s10 1), s10_sq 1, one_mul, s10_sq 0])).symm, orderOf_inv, ord10]
    rw [hα, hα]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change ⟪v0, v1⟫ = -Real.cos (Real.pi / orderOf (s10 0 * s10 1))
      rw [ord10, n01]; norm_num
    · change ⟪v1, v0⟫ = -Real.cos (Real.pi / orderOf (s10 1 * s10 0))
      rw [o', real_inner_comm, n01]; norm_num
    · exact absurd rfl hij
  · rw [← gen10]; congr 1; ext x; simp [Fin.exists_fin_two, eq_comm]

/-- a real dihedral group with 10 elements exists, and it has a Coxeter element -/
theorem exists_dihedral_ten : ∃ (W : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))) (c : W),
    NCCount.IsFinIrrRefl W ∧ NCCount.IsCoxeterElt W c ∧ Nat.card W = 10 :=
  ⟨W10, s10 0 * s10 1, finIrr10, coxeter10, card10⟩

end existence

end StrongParking.Remarks

open MvPolynomial Module Matrix
open ComplexParking
open HXP6R95Aux (e e_surj mat_e Ps Ps_inj Ps_surj Ps_act Ps_gen mem_park crg dual regular order_pos conj_ze)
open P6R95 (cx Three)
open NCL (cmat)

namespace StrongParking.Remarks

section real

variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))}

/-- `ω = exp(2πiu/(kh))`, `k = m + 1`, `h` the order of `c` -/
noncomputable def omU (c : W) (m : ℕ) (u : ℤ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * u / (((m + 1 : ℕ) : ℂ) * orderOf c))

/-- a bijection `V^T → Park_c(k)`, `k = m + 1`, that commutes with `W` and carries the multiplication by `exp(2πiu/(kh))` to `g` -/
def IsoU (c : W) (m : ℕ) (u : ℤ) (T : Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ Φ : (Fin n → ℂ) → Set W × (Fin (m + 2) → W), Set.BijOn Φ (VT T) (C86.RPark W c (m + 1)) ∧
    (∀ w : W, ∀ x ∈ VT T, C86.cM W w *ᵥ x ∈ VT T ∧ Φ (C86.cM W w *ᵥ x) = PaperP.lact w (Φ x)) ∧
    ∀ x ∈ VT T, omU c m u • x ∈ VT T ∧ Φ (omU c m u • x) = PaperP.rot c (Φ x)

theorem omU_eq (c : W) (m : ℕ) (u : ℤ) : omU c m u = om (m + 1) (orderOf c) ^ u := by
  rw [omU, om, ← Complex.exp_int_mul]; congr 1; ring

theorem omU_one (c : W) (m : ℕ) : omU c m 1 = PaperP.omR c m := by
  rw [omU, PaperP.omR]; congr 1; push_cast; ring

theorem isoU_iff (c : W) (m : ℕ) (u : ℤ) (T : Fin n → MvPolynomial (Fin n) ℂ) : IsoU c m u T ↔ Three W c m (om (m + 1) (orderOf c) ^ u) T := by
  unfold IsoU Three; rw [GSTRONG.VT_eq, omU_eq]; rfl

theorem isReal : Galois.IsRealGroup (cx W) := by
  refine ⟨1, fun w i j => ?_⟩
  obtain ⟨w, rfl⟩ := e_surj w
  rw [inv_one, Units.val_one, one_mul, mul_one, mat_e]
  exact Complex.ofReal_im _

/-- the bijection for `W` and for its group of complex matrices -/
theorem three_iff {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (m : ℕ) (ω : ℂ) (θ : Fin n → MvPolynomial (Fin n) ℂ) :
    Three W c m ω θ ↔ ∃ Φ : (Fin n → ℂ) → Set (cx W) × (Fin (m + 2) → cx W), Set.BijOn Φ (VT θ) (LPark (e W c) (m + 1)) ∧
      (∀ w : cx W, ∀ x ∈ VT θ, mat w *ᵥ x ∈ VT θ ∧ Φ (mat w *ᵥ x) = Ract w (Φ x)) ∧
      ∀ x ∈ VT θ, ω • x ∈ VT θ ∧ Φ (ω • x) = Rgen (e W c) (Φ x) := by
  have hb : Set.BijOn Ps (C86.RPark W c (m + 1)) (LPark (e W c) (m + 1)) :=
    ⟨fun a ha => (mem_park hW hc _ a).mpr ha, Ps_inj.injOn, fun b hb => by
      obtain ⟨a, rfl⟩ := Ps_surj b
      exact ⟨a, (mem_park hW hc _ a).mp hb, rfl⟩⟩
  unfold Three
  rw [← GSTRONG.VT_eq]
  constructor
  · rintro ⟨Φ, h1, h2, h3⟩
    refine ⟨fun x => Ps (Φ x), hb.comp h1, fun w x hx => ?_, fun x hx => ⟨(h3 x hx).1, by change Ps (Φ (ω • x)) = _; rw [(h3 x hx).2, Ps_gen]⟩⟩
    obtain ⟨w, rfl⟩ := e_surj w
    have := h2 w x hx
    rw [C86.cM_eq] at this
    exact ⟨this.1, by change Ps (Φ (cmat w.1 *ᵥ x)) = _; rw [this.2, Ps_act]⟩
  · rintro ⟨Φ, h1, h2, h3⟩
    choose f hf using Ps_surj (W := W) (k := m + 2)
    refine ⟨fun x => f (Φ x), ⟨fun x hx => ?_, fun x hx y hy h => ?_, fun a ha => ?_⟩, fun w x hx => ?_, fun x hx => ⟨(h3 x hx).1, Ps_inj ?_⟩⟩
    · rw [← mem_park hW hc, hf]; exact h1.mapsTo hx
    · refine h1.injOn hx hy ?_
      rw [← hf (Φ x), ← hf (Φ y)]; exact congrArg Ps h
    · obtain ⟨x, hx, h⟩ := h1.surjOn (hb.mapsTo ha)
      exact ⟨x, hx, Ps_inj (by rw [hf, h])⟩
    · have := h2 (e W w) x hx
      rw [mat_e] at this
      rw [C86.cM_eq]
      exact ⟨this.1, Ps_inj (by rw [hf, this.2, Ps_act, hf])⟩
    · rw [hf, (h3 x hx).2, Ps_gen, hf]

/-- the eigenvalues of a real matrix come in conjugate pairs -/
theorem eig_conj (w : W) (μ : ℂ) (h : ∃ x : Fin n → ℂ, x ≠ 0 ∧ cmat w.1 *ᵥ x = μ • x) : ∃ x : Fin n → ℂ, x ≠ 0 ∧ cmat w.1 *ᵥ x = (starRingEnd ℂ) μ • x := by
  obtain ⟨x, h0, h1⟩ := h
  refine ⟨star x, fun h => h0 (star_eq_zero.mp h), funext fun i => ?_⟩
  have h2 := congrArg (starRingEnd ℂ) (congrFun h1 i)
  simp only [mulVec, dotProduct, map_sum, map_mul, Pi.smul_apply, smul_eq_mul] at h2 ⊢
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h2
  rw [show (starRingEnd ℂ) (cmat w.1 i j) = cmat w.1 i j from Complex.conj_ofReal _]
  rfl

theorem eig_iff (w : W) {h : ℕ} (u : ℤ) : (∃ x : Fin n → ℂ, x ≠ 0 ∧ cmat w.1 *ᵥ x = Complex.exp (2 * Real.pi * Complex.I / h) ^ u • x) ↔
    Galois.IsEig (e W w) (Complex.exp (2 * Real.pi * Complex.I / h) ^ u)⁻¹ := by
  constructor
  · intro H
    have := eig_conj w _ H
    rwa [conj_ze] at this
  · intro H
    have := eig_conj w _ H
    rwa [map_inv₀, conj_ze, inv_inv] at this

/-- one system, the eigenvalue, the exponent, all reduced systems -/
theorem tfae_real {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) {d : Fin n → ℕ} (hd : IsDegrees (cx W) d) (m : ℕ) {u : ℤ}
    (hu : IsCoprime u (((m + 1) * orderOf c : ℕ) : ℤ)) :
    List.TFAE [
      ∃ T, PaperP.IsSys W ((m + 1) * orderOf c + 1) T ∧ IsoU c m u T,
      ∃ x : Fin n → ℂ, x ≠ 0 ∧ cmat c.1 *ᵥ x = Complex.exp (2 * Real.pi * Complex.I / orderOf c) ^ u • x,
      ∃ i, u ≡ (d i : ℤ) - 1 [ZMOD (orderOf c : ℤ)],
      ∀ T, PaperP.IsSys W ((m + 1) * orderOf c + 1) T → PaperP.Reduced T → IsoU c m u T] := by
  have hG := crg hW hc
  have hD := dual hW hc
  have hr : WellGen.IsRegEl (e W c) (Galois.ze (orderOf c))⁻¹ := regular hW hc
  have hh := order_pos hW c
  obtain ⟨-, ds, hds⟩ := exists_degrees hG
  have key := Galois.roots_main hG hD hds hr m hu
  have eig : Galois.IsEig (e W c) ((om (m + 1) (orderOf c) ^ u) ^ (m + 1))⁻¹ ↔
      ∃ x : Fin n → ℂ, x ≠ 0 ∧ cmat c.1 *ᵥ x = Complex.exp (2 * Real.pi * Complex.I / orderOf c) ^ u • x := by
    rw [eig_iff, Galois.om_zpow _ hh]
    rfl
  have k1 : Galois.InjSome (orderOf c) m (e W c) (om (m + 1) (orderOf c) ^ u) ↔ Galois.IsEig (e W c) ((om (m + 1) (orderOf c) ^ u) ^ (m + 1))⁻¹ := key.out 2 3
  have k2 : Galois.IsEig (e W c) ((om (m + 1) (orderOf c) ^ u) ^ (m + 1))⁻¹ ↔ Galois.BijAll (orderOf c) m (e W c) (om (m + 1) (orderOf c) ^ u) := key.out 3 1
  tfae_have 1 → 2 := by
    rintro ⟨T, h1, h3⟩
    rw [isoU_iff, three_iff hW hc] at h3
    obtain ⟨Φ, a1, a2, a3⟩ := h3
    obtain ⟨F, f1, -, f2, f3⟩ := Galois.inv_map a1 a2 a3
    have hE : IsEquiv (cx W) T := by
      rintro ⟨_, w, rfl⟩ x
      funext i
      change eval (((GSTRONG.cρ W w : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ x) (T i) = (((GSTRONG.cρ W w : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ fun s => eval x (T s)) i
      rw [GSTRONG.cρ_coe, h1.1.2]; rfl
    exact eig.mp (k1.mp ⟨T, ⟨h1.1.1, h1.2, hE⟩, F, f1.mapsTo, f1.injOn, f2, f3⟩)
  tfae_have 2 → 4 := by
    intro H T hT hR
    rw [isoU_iff, three_iff hW hc]
    exact k2.mp (eig.mpr H) T (GSTRONG.good_of hT.1 hT.2 ((PaperP.reduced_iff_det T).mp hR))
  tfae_have 4 → 1 := by
    intro H
    obtain ⟨T, h1, h2⟩ := (PaperP.intro_main hW hc m).2.1
    exact ⟨T, h1, H T h1 h2⟩
  tfae_have 2 ↔ 3 := by
    rw [← Galois.real_exponents hG hD hd hds isReal u, ← eig]
    exact key.out 3 6
  tfae_finish

/-- **Section 1, after Theorem 1.4: all or none.** If one system has the bijection for `exp(2πiu/(kh))`, then all reduced systems have it, and conversely. -/
theorem some_or_all {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (m : ℕ) {u : ℤ} (hu : IsCoprime u (((m + 1) * orderOf c : ℕ) : ℤ)) :
    (∃ T, PaperP.IsSys W ((m + 1) * orderOf c + 1) T ∧ IsoU c m u T) ↔ ∀ T, PaperP.IsSys W ((m + 1) * orderOf c + 1) T → PaperP.Reduced T → IsoU c m u T := by
  obtain ⟨⟨d, hd⟩, -⟩ := exists_degrees (crg hW hc)
  exact (tfae_real hW hc hd m hu).out 1 4

/-- **Section 1, after Theorem 1.4.** The bijection for `ω = exp(2πiu/(kh))` exists for all systems if and only if `(W,k)` is one of the cases of Theorem 1.2 (3) and `u` is congruent to an exponent modulo `h`. -/
theorem bijection_for_all_systems {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) {d : Fin n → ℕ} (hd : IsDegrees (cx W) d) (m : ℕ) {u : ℤ}
    (hu : IsCoprime u (((m + 1) * orderOf c : ℕ) : ℤ)) :
    (∀ T, PaperP.IsSys W ((m + 1) * orderOf c + 1) T → IsoU c m u T) ↔
      (n = 1 ∨ (n = 2 ∧ m + 1 = 1) ∨ (n = 2 ∧ m + 1 = 2 ∧ Odd (orderOf c))) ∧ ∃ i, u ≡ (d i : ℤ) - 1 [ZMOD (orderOf c : ℤ)] := by
  have key := tfae_real hW hc hd m hu
  have key13 : (∃ T, PaperP.IsSys W ((m + 1) * orderOf c + 1) T ∧ IsoU c m u T) ↔ ∃ i, u ≡ (d i : ℤ) - 1 [ZMOD (orderOf c : ℤ)] := key.out 1 3
  have key34 : (∃ i, u ≡ (d i : ℤ) - 1 [ZMOD (orderOf c : ℤ)]) ↔ ∀ T, PaperP.IsSys W ((m + 1) * orderOf c + 1) T → PaperP.Reduced T → IsoU c m u T := key.out 3 4
  constructor
  · intro H
    refine ⟨(PaperP.strongRed_iff hW hc m).mp fun T hT => ?_, ?_⟩
    · have hD := PARKDEGEN.deg_two (order_pos hW c) m
      have hP : (C86.RPark W c (m + 1)).ncard = ((m + 1) * orderOf c + 1) ^ n := by
        obtain ⟨θ0, a, z, f, e, -, s, Φ, h1, -⟩ := C86.unit_RHOINT _ W c m hW hc
        rw [← (PARKRANGE.conclusion_of_simple hW hc ⟨a, z, f, e⟩ s).1, ← h1.image_eq, h1.injOn.ncard_image]
      have hcount : (VT T).ncard = ((m + 1) * orderOf c + 1) ^ n := by
        obtain ⟨Φ, b, -⟩ := H T hT
        rw [← hP, ← b.image_eq, b.injOn.ncard_image]
      have := (PARKDEGEN.quot_finrank hD hT.1.1 hT.2).1
      exact fun x hx => (PARKDEGEN.mult_eq_one_iff hx).mp (PARKSTRONGBIJ.simple_of_count hD hT.1.1 hT.2 hcount x hx)
    · obtain ⟨T, h1, -⟩ := (PaperP.intro_main hW hc m).2.1
      exact key13.mp ⟨T, h1, H T h1⟩
  · rintro ⟨h1, h2⟩ T hT
    exact key34.mp h2 T hT ((PaperP.strongRed_iff hW hc m).mpr h1 T hT)

end real

section dihedral

variable {W : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))}

/-- a Coxeter element of the dihedral group with 10 elements has the order 5 -/
theorem order_five {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (h10 : Nat.card W = 10) : orderOf c = 5 := by
  have := hW.fin
  obtain ⟨α, s, hs, hcs⟩ := NCL.cox_sys hc
  have hc2 : c = s 0 * s 1 := by rw [hcs]; simp [List.ofFn_succ]
  have q0 := hs.sq 0
  have q1 := hs.sq 1
  have i0 : (s 0)⁻¹ = s 0 := inv_eq_of_mul_eq_one_right q0
  have i1 : (s 1)⁻¹ = s 1 := inv_eq_of_mul_eq_one_right q1
  have hsc : SemiconjBy (s 0) c c⁻¹ := by
    unfold SemiconjBy
    rw [hc2, _root_.mul_inv_rev, i0, i1, ← mul_assoc, q0, one_mul, mul_assoc, q0, mul_one]
  have hj : ∀ j : ℤ, s 0 * c ^ j = c ^ (-j) * s 0 := fun j => by
    have := hsc.zpow_right j
    rw [_root_.inv_zpow'] at this
    exact this
  have cover : ∀ w : W, ∃ i : ℤ, w = c ^ i ∨ w = c ^ i * s 0 := by
    intro w
    have hw : w ∈ Subgroup.closure (Set.range s) := by rw [hs.gen]; trivial
    induction hw using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      fin_cases i
      · exact ⟨0, Or.inr (by simp)⟩
      · refine ⟨-1, Or.inr ?_⟩
        rw [← hj, zpow_one, hc2, ← mul_assoc, q0, one_mul]; rfl
    | one => exact ⟨0, Or.inl (by simp)⟩
    | mul x y _ _ hx hy =>
      obtain ⟨i, rfl | rfl⟩ := hx <;> obtain ⟨j, rfl | rfl⟩ := hy
      · exact ⟨i + j, Or.inl (_root_.zpow_add _ _ _).symm⟩
      · exact ⟨i + j, Or.inr (by rw [_root_.zpow_add, mul_assoc])⟩
      · exact ⟨i + -j, Or.inr (by rw [mul_assoc, hj, _root_.zpow_add, mul_assoc])⟩
      · exact ⟨i + -j, Or.inl (by rw [mul_assoc, ← mul_assoc (s 0), hj, mul_assoc, q0, mul_one, _root_.zpow_add])⟩
    | inv x _ hx =>
      obtain ⟨i, rfl | rfl⟩ := hx
      · exact ⟨-i, Or.inl (_root_.zpow_neg _ _).symm⟩
      · exact ⟨i, Or.inr (by rw [_root_.mul_inv_rev, i0, ← _root_.zpow_neg, hj, neg_neg])⟩
  have hle : 10 ≤ orderOf c * 2 := by
    have h1 := Nat.card_le_card_of_surjective (fun p : Subgroup.zpowers c × Fin 2 => (p.1 : W) * s 0 ^ (p.2 : ℕ)) fun w => by
      obtain ⟨i, h | h⟩ := cover w
      · exact ⟨(⟨c ^ i, i, rfl⟩, 0), by simp [h]⟩
      · exact ⟨(⟨c ^ i, i, rfl⟩, 1), by simp [h]⟩
    rwa [Nat.card_prod, Nat.card_zpowers, h10, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
  have hdvd : orderOf c ∣ 10 := h10 ▸ orderOf_dvd_natCard c
  have hne : orderOf c ≠ 10 := fun h => by
    have ht : Subgroup.zpowers c = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, h, h10])
    obtain ⟨k, hk⟩ : s 0 ∈ Subgroup.zpowers c := by rw [ht]; trivial
    have h1 : c ^ k = s 0 := hk
    have h2 : c⁻¹ * s 0 = c * s 0 := by
      have h3 : s 0 * c = c⁻¹ * s 0 := hsc
      rw [← h3, ← h1, ← _root_.zpow_add_one, ← _root_.zpow_one_add, add_comm]
    have h4 : c⁻¹ = c := mul_right_cancel h2
    have h5 : c ^ 2 = 1 := by rw [pow_two]; nth_rewrite 1 [← h4]; exact inv_mul_cancel c
    have h6 := orderOf_le_of_pow_eq_one (by norm_num) h5
    omega
  have hle' := Nat.le_of_dvd (by norm_num) hdvd
  obtain ⟨t, ht⟩ := hdvd
  interval_cases h : orderOf c <;> omega

/-- the example for one group with 10 elements -/
theorem dihedral_ten_each {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (h10 : Nat.card W = 10) :
    orderOf c = 5 ∧ (∃ T, PaperP.IsSys W 6 T) ∧ (∀ T, PaperP.IsSys W 6 T → PaperP.Reduced T) ∧ ∀ T, PaperP.IsSys W 6 T → ¬ IsoU c 0 2 T := by
  have h5 := order_five hW hc h10
  have e6 : (0 + 1) * orderOf c + 1 = 6 := by rw [h5]
  obtain ⟨⟨d, hd⟩, -⟩ := exists_degrees (crg hW hc)
  have k1 := tfae_real hW hc hd 0 (u := 1) isCoprime_one_left
  have k2 := tfae_real hW hc hd 0 (u := -1) isCoprime_one_left.neg_left
  have k3 := tfae_real hW hc hd 0 (u := 2) (by rw [h5]; exact ⟨-2, 1, by norm_num⟩)
  have h0 := PaperP.intro_main hW hc 0
  obtain ⟨T0, t1, t2⟩ := h0.2.1
  have g1 : IsoU c 0 1 T0 := by
    have := h0.2.2.1 T0 t1 t2
    unfold IsoU; rw [omU_one]; exact this
  have a1 : ∃ x : Fin 2 → ℂ, x ≠ 0 ∧ cmat c.1 *ᵥ x = Complex.exp (2 * Real.pi * Complex.I / orderOf c) ^ (1 : ℤ) • x :=
    (List.TFAE.out k1 1 2 (a := ∃ T, PaperP.IsSys W ((0 + 1) * orderOf c + 1) T ∧ IsoU c 0 1 T) (b := ∃ x : Fin 2 → ℂ, x ≠ 0 ∧ cmat c.1 *ᵥ x = Complex.exp (2 * Real.pi * Complex.I / orderOf c) ^ (1 : ℤ) • x)).mp ⟨T0, t1, g1⟩
  have a2 := eig_conj c _ a1
  rw [conj_ze, ← _root_.zpow_neg] at a2
  obtain ⟨i, hi⟩ : ∃ i, (1 : ℤ) ≡ (d i : ℤ) - 1 [ZMOD (orderOf c : ℤ)] := (List.TFAE.out k1 2 3 rfl rfl).mp a1
  obtain ⟨j, hj⟩ : ∃ j, (-1 : ℤ) ≡ (d j : ℤ) - 1 [ZMOD (orderOf c : ℤ)] := (List.TFAE.out k2 2 3 rfl rfl).mp a2
  have hred := (PaperP.strongRed_iff hW hc 0).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hno : ¬ ∃ T, PaperP.IsSys W ((0 + 1) * orderOf c + 1) T ∧ IsoU c 0 2 T := fun h => by
    obtain ⟨k, hk⟩ : ∃ k, (2 : ℤ) ≡ (d k : ℤ) - 1 [ZMOD (orderOf c : ℤ)] := (List.TFAE.out k3 1 3 rfl rfl).mp h
    rw [h5] at hi hj hk
    unfold Int.ModEq at hi hj hk
    have hij : i ≠ j := fun h => by subst h; omega
    have : k = i ∨ k = j := by omega
    rcases this with rfl | rfl <;> omega
  rw [e6] at t1 hred hno
  exact ⟨h5, ⟨T0, t1⟩, hred, fun T hT hI => hno ⟨T, hT, hI⟩⟩

/-- **Section 1, after Theorem 1.4, the example**: the dihedral group with 10 elements, `k = 1`, `u = 2`. The group exists; for each such group each system is reduced, and no system has the bijection. -/
theorem dihedral_ten :
    (∃ (W : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))) (c : W), NCCount.IsFinIrrRefl W ∧ NCCount.IsCoxeterElt W c ∧ Nat.card W = 10) ∧
    ∀ (W : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))) (c : W), NCCount.IsFinIrrRefl W → NCCount.IsCoxeterElt W c → Nat.card W = 10 →
      orderOf c = 5 ∧ (∃ T, PaperP.IsSys W 6 T) ∧ (∀ T, PaperP.IsSys W 6 T → PaperP.Reduced T) ∧ ∀ T, PaperP.IsSys W 6 T → ¬ IsoU c 0 2 T :=
  ⟨exists_dihedral_ten, fun _ _ hW hc h10 => dihedral_ten_each hW hc h10⟩

/-- **The same example for the matrix group** with the elements `diag(a, a⁻¹)` and `antidiag(a⁻¹, a)`, `a^5 = 1`: it has 10 elements and the degrees 2 and 5; no hypothesis is left. -/
theorem dihedral_ten_matrices :
    (IsCRG (Printed.Dih 5) ∧ Nat.card (Printed.Dih 5) = 10 ∧ PaperP.DualData (Printed.Dih 5) ![2, 5] ![3, 0] 5) ∧
    (∃ T : PARKDEGEN.EqMaps (Printed.Dih 5) 6, PARKDEGEN.IsSystem (Printed.Dih 5) 6 T.1) ∧
    (∀ T : PARKDEGEN.EqMaps (Printed.Dih 5) 6, PARKDEGEN.IsSystem (Printed.Dih 5) 6 T.1 → T ∈ PARKDEGEN.RedSys (Printed.Dih 5) 6) ∧
    (∃ c : Printed.Dih 5, Galois.IsEig c (Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ)))⁻¹) ∧
    ∀ c : Printed.Dih 5, Galois.IsEig c (Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ)))⁻¹ →
      ∀ T : PARKDEGEN.EqMaps (Printed.Dih 5) 6, PARKDEGEN.IsSystem (Printed.Dih 5) 6 T.1 →
        ¬ PaperP.Iso c 0 (Complex.exp (2 * Real.pi * Complex.I * (2 : ℤ) / ((0 + 1) * 5 : ℕ))) T.1 := by
  have S := Printed.dih_setting (m := 5) (by norm_num)
  have hd : IsDegrees (Printed.Dih 5) ![2, 5] := ⟨_, S.inv⟩
  have hds : IsCodegrees (Printed.Dih 5) ![3, 0] := ⟨_, _, _, S.inv, S.fields⟩
  have D : PaperP.DualData (Printed.Dih 5) ![2, 5] ![3, 0] 5 := ⟨S.crg, hd, hds, fun i => by fin_cases i <;> rfl⟩
  have hz := Complex.isPrimitiveRoot_exp 5 (by norm_num)
  refine ⟨⟨S.crg, PLP8.dih_card (by norm_num), D⟩, ?_, ?_, ?_, fun c hc T hT hI => ?_⟩
  · obtain ⟨T, hT⟩ := (PaperP.intro_all_duality D 0).1.2
    exact ⟨T, hT.1⟩
  · exact (NONREAL.rank_two S.crg S.isDual hd (k := 1) le_rfl).mpr (Or.inl rfl)
  · obtain ⟨c, hc⟩ := (WellGen.parkingSpaces_of_duality S.crg S.isDual).regular _ hz.inv
    exact ⟨c, Galois.eig_of_reg S.fin ((WellGen.regFor S.crg _ _).mpr hc)⟩
  · have hr := (WellGen.regFor S.crg _ _).mp (D.reg hz.inv hc)
    have key := Galois.roots_main S.crg S.isDual hds hr 0 (u := 2) ⟨-2, 1, by norm_num⟩
    have e1 : Complex.exp (2 * Real.pi * Complex.I * (2 : ℤ) / ((0 + 1) * 5 : ℕ)) = om (0 + 1) 5 ^ (2 : ℤ) := by
      rw [om, ← Complex.exp_int_mul]; congr 1; push_cast; ring
    rw [e1] at hI
    obtain ⟨Φ, a1, a2, a3⟩ := hI
    obtain ⟨F, f1, -, f2, f3⟩ := Galois.inv_map a1 a2 a3
    have h1 : Galois.InjSome 5 0 c (om (0 + 1) 5 ^ (2 : ℤ)) := ⟨T.1, ⟨T.2.1, hT.2, T.2.2⟩, F, f1.mapsTo, f1.injOn, f2, f3⟩
    obtain ⟨i, hi⟩ := (key.out 2 6).mp h1
    fin_cases i <;> simp [Int.ModEq] at hi

end dihedral

end StrongParking.Remarks

#print axioms StrongParking.Remarks.some_or_all
#print axioms StrongParking.Remarks.bijection_for_all_systems
#print axioms StrongParking.Remarks.dihedral_ten
#print axioms StrongParking.Remarks.dihedral_ten_matrices
