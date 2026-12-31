/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.RootSystem.Interfaces
public import Library.RootSystem.Bridge
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. M is a Coxeter matrix over an index set I: M_kk = 1, M_kl = M_lk, and M_kl /= 1 for k /= l; the entry 0 stands for infinity. On the real vector space with the basis alpha_k, k in I (finitely supported functions), B is the bilinear form with B(alpha_k, alpha_l) = -cos(pi/M_kl). For M_kl = 0 the quotient is 0 by convention, so B(alpha_k, alpha_l) = -1. If (W, S) is a Coxeter system with the matrix M, W acts on this space by s_i v = v - 2 B(alpha_i, v) alpha_i, and B is invariant.

geometricForm_pos'. Let W be finite. Then I is finite (finite_index), because the simple reflections are different elements of W. If I is empty, there is no v /= 0.
(1) An invariant inner product. Q(u, v) = sum over w in W and k in I of (w u)_k (w v)_k. Q is symmetric and invariant, and Q(v, v) > 0 for v /= 0, because the summands with w = 1 give the sum of the squares of the coordinates (invForm_comm, invForm_self_pos, invForm_invariant).
(2) The smallest ratio. The sphere of the vectors with the largest absolute coordinate 1 is compact, and B(v, v)/Q(v, v) is continuous on it and does not change if v is multiplied by a number /= 0. So there are lambda and u /= 0 with B(v, v) >= lambda Q(v, v) for all v and B(u, u) = lambda Q(u, u) (exists_min_ratio).
(3) lambda > 0. Put phi = B - lambda Q. phi is symmetric, invariant and phi(v, v) >= 0 for all v, and phi(u, u) = 0. For such a form phi(u, v) = 0 for all v: phi(u + t v, u + t v) = 2 t phi(u, v) + t^2 phi(v, v) >= 0 for all real t (psd_radical). So u is in the radical R of phi. Some i has B(alpha_i, u) /= 0. If not, every s_k fixes u, so Q(u, alpha_k) = Q(s_k u, s_k alpha_k) = Q(u, -alpha_k), Q(u, alpha_k) = 0 for all k, and Q(u, u) = 0, against u /= 0. For this i the vector s_i u is in R by the invariance, so 2 B(alpha_i, u) alpha_i = u - s_i u is in R, and alpha_i is in R. So 0 = phi(alpha_i, alpha_i) = 1 - lambda Q(alpha_i, alpha_i), and lambda = 1/Q(alpha_i, alpha_i) > 0.
(4) For v /= 0, B(v, v) >= lambda Q(v, v) > 0 (pd_of_fintype).

=== STATEMENTS
* geometricForm_pos' : Let M be a Coxeter matrix over an index set I (entry 0 read as infinity), W a finite group and cs a Coxeter system for W with the matrix M. For every finitely supported real vector v on I with v /= 0, B(v, v) > 0, where B is the bilinear form with B(alpha_k, alpha_l) = -cos(pi/M_kl) (and -1 for M_kl = 0).
  Reader verdict: FAITHFUL
-/

/-! # The form of a finite Coxeter group is positive definite

-/

namespace F8.PD

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

open Real

section InvForm

/-- Expansion in the first argument: `β v y = Σ_a v_a β(α_a, y)`. -/
theorem bilin_expand [Fintype B] (β : LinearMap.BilinForm ℝ (B →₀ ℝ)) (v y : B →₀ ℝ) :
    β v y = ∑ a : B, v a * β (simpleRoot a) y := by
  conv_lhs => rw [← Finsupp.univ_sum_single v]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finsupp.smul_single_one, map_smul, LinearMap.smul_apply, smul_eq_mul, simpleRoot]

variable [Fintype W] [Fintype B]

/-- `Q(u, v) = Σ_{w ∈ W} Σ_k (σ w u)_k (σ w v)_k`. -/
noncomputable def invForm (cs : CoxeterSystem M W) : LinearMap.BilinForm ℝ (B →₀ ℝ) :=
  ∑ w : W, ∑ k : B, (LinearMap.mul ℝ ℝ).compl₁₂
    ((Finsupp.lapply k).comp (CoxeterSystem.geometricRepresentation cs w))
    ((Finsupp.lapply k).comp (CoxeterSystem.geometricRepresentation cs w))

theorem invForm_apply (cs : CoxeterSystem M W) (u v : B →₀ ℝ) :
    invForm cs u v = ∑ w : W, ∑ k : B,
      CoxeterSystem.geometricRepresentation cs w u k *
        CoxeterSystem.geometricRepresentation cs w v k := by
  simp only [invForm, LinearMap.sum_apply, LinearMap.compl₁₂_apply,
    LinearMap.mul_apply', LinearMap.coe_comp, Function.comp_apply, Finsupp.lapply_apply]

theorem invForm_comm (cs : CoxeterSystem M W) (u v : B →₀ ℝ) :
    invForm cs u v = invForm cs v u := by
  rw [invForm_apply, invForm_apply]
  simp_rw [mul_comm]

theorem invForm_self_pos (cs : CoxeterSystem M W) (v : B →₀ ℝ) (hv : v ≠ 0) :
    0 < invForm cs v v := by
  rw [invForm_apply]
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (Finsupp.ext h)
  have hterm : ∀ (w : W) (a : B), 0 ≤ CoxeterSystem.geometricRepresentation cs w v a *
      CoxeterSystem.geometricRepresentation cs w v a := fun _ _ => mul_self_nonneg _
  calc (0 : ℝ) < v k * v k := mul_self_pos.mpr hk
    _ = CoxeterSystem.geometricRepresentation cs 1 v k *
          CoxeterSystem.geometricRepresentation cs 1 v k := by
        rw [Bridge.geometricRepresentation_one_apply]
    _ ≤ ∑ a : B, CoxeterSystem.geometricRepresentation cs 1 v a *
          CoxeterSystem.geometricRepresentation cs 1 v a :=
        Finset.single_le_sum (f := fun a => CoxeterSystem.geometricRepresentation cs 1 v a *
          CoxeterSystem.geometricRepresentation cs 1 v a) (fun a _ => hterm 1 a)
          (Finset.mem_univ k)
    _ ≤ ∑ w : W, ∑ a : B, CoxeterSystem.geometricRepresentation cs w v a *
          CoxeterSystem.geometricRepresentation cs w v a :=
        Finset.single_le_sum (f := fun w => ∑ a : B, CoxeterSystem.geometricRepresentation cs w v a *
          CoxeterSystem.geometricRepresentation cs w v a)
          (fun w _ => Finset.sum_nonneg fun a _ => hterm w a) (Finset.mem_univ 1)

/-- `Q` is `σ`-invariant (reindex `w ↦ w g`). -/
theorem invForm_invariant (cs : CoxeterSystem M W) (g : W) (u v : B →₀ ℝ) :
    invForm cs (CoxeterSystem.geometricRepresentation cs g u)
        (CoxeterSystem.geometricRepresentation cs g v) = invForm cs u v := by
  rw [invForm_apply, invForm_apply]
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun w => ?_
  simp only [Equiv.coe_mulRight, Bridge.geometricRepresentation_mul_apply]

end InvForm

/-! ### Internal: a positive semidefinite symmetric form vanishes on its isotropic vectors -/
theorem psd_radical {V : Type*} [AddCommGroup V] [Module ℝ V] (φ : LinearMap.BilinForm ℝ V)
    (hsymm : ∀ x y, φ x y = φ y x) (hpsd : ∀ x, 0 ≤ φ x x) {u : V} (hu : φ u u = 0) (y : V) :
    φ u y = 0 := by
  have h : ∀ t : ℝ, 0 ≤ φ y y * (t * t) + (2 * φ u y) * t + φ u u := by
    intro t
    have hexp : φ (u + t • y) (u + t • y) = φ y y * (t * t) + (2 * φ u y) * t + φ u u := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [hsymm y u]
      ring
    rw [← hexp]
    exact hpsd _
  have hd := discrim_le_zero h
  rw [discrim, hu, mul_zero, sub_zero] at hd
  have h2 : (2 * φ u y) ^ 2 = 0 := le_antisymm hd (sq_nonneg _)
  have h3 : 2 * φ u y = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h2
  linarith

section Minimise

/-- The coordinate isomorphism `(B → ℝ) ≃ₗ (B →₀ ℝ)`. -/
noncomputable def coordEquiv [Finite B] : (B → ℝ) ≃ₗ[ℝ] (B →₀ ℝ) :=
  (Finsupp.linearEquivFunOnFinite ℝ ℝ B).symm

variable [Fintype B]

theorem continuous_quad (β : LinearMap.BilinForm ℝ (B →₀ ℝ)) :
    Continuous fun x : B → ℝ => β (coordEquiv x) (coordEquiv x) := by
  have h : (fun x : B → ℝ => β (coordEquiv x) (coordEquiv x)) =
      fun x => ∑ a : B, x a * ((β (simpleRoot a)).comp (coordEquiv (B := B)).toLinearMap) x := by
    funext x
    rw [bilin_expand β]
    rfl
  rw [h]
  refine continuous_finsetSum _ fun a _ => (continuous_apply a).mul ?_
  exact LinearMap.continuous_of_finiteDimensional _

theorem quad_smul (β : LinearMap.BilinForm ℝ (B →₀ ℝ)) (c : ℝ) (x : B → ℝ) :
    β (coordEquiv (c • x)) (coordEquiv (c • x)) = c * c * β (coordEquiv x) (coordEquiv x) := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

variable [Fintype W]

/-- The least value `λ` of `B(v, v) / Q(v, v)`, attained at some `u ≠ 0`. -/
theorem exists_min_ratio [Nonempty B] (cs : CoxeterSystem M W) :
    ∃ (lam : ℝ) (u : B →₀ ℝ), u ≠ 0 ∧
      (∀ v : B →₀ ℝ, lam * invForm cs v v ≤ CoxeterMatrix.geometricForm M v v) ∧
      CoxeterMatrix.geometricForm M u u = lam * invForm cs u u := by
  set F : (B → ℝ) → ℝ := fun x =>
    CoxeterMatrix.geometricForm M (coordEquiv x) (coordEquiv x) with hF
  set G : (B → ℝ) → ℝ := fun x => invForm cs (coordEquiv x) (coordEquiv x) with hG
  have hGpos : ∀ x : B → ℝ, x ≠ 0 → 0 < G x := fun x hx =>
    invForm_self_pos cs _ ((LinearEquiv.map_ne_zero_iff coordEquiv).mpr hx)
  have hsph : ∀ x ∈ Metric.sphere (0 : B → ℝ) 1, x ≠ 0 := by
    intro x hx h
    rw [mem_sphere_zero_iff_norm, h, norm_zero] at hx
    exact zero_ne_one hx
  have hK : IsCompact (Metric.sphere (0 : B → ℝ) 1) := isCompact_sphere 0 1
  have hKne : (Metric.sphere (0 : B → ℝ) 1).Nonempty :=
    (NormedSpace.sphere_nonempty).mpr zero_le_one
  have hcont : ContinuousOn (fun x => F x / G x) (Metric.sphere (0 : B → ℝ) 1) :=
    (continuous_quad _).continuousOn.div (continuous_quad _).continuousOn
      fun x hx => (hGpos x (hsph x hx)).ne'
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hKne hcont
  have hx₀ne := hsph x₀ hx₀
  refine ⟨F x₀ / G x₀, coordEquiv x₀, (LinearEquiv.map_ne_zero_iff coordEquiv).mpr hx₀ne,
    fun v => ?_, ?_⟩
  · set x : B → ℝ := (coordEquiv (B := B)).symm v with hx
    have hv : coordEquiv x = v := by rw [hx, LinearEquiv.apply_symm_apply]
    rw [← hv]
    by_cases hx0 : x = 0
    · rw [hx0]
      simp
    have hc : ‖x‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hx0)
    have hy : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : B → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
    have h1 := isMinOn_iff.mp hmin _ hy
    simp only [hF, hG, quad_smul] at h1
    rw [mul_div_mul_left _ _ (mul_ne_zero hc hc)] at h1
    exact (le_div_iff₀ (hGpos x hx0)).mp h1
  · exact (div_mul_cancel₀ _ (hGpos x₀ hx₀ne).ne').symm

theorem pd_of_fintype (cs : CoxeterSystem M W) (v : B →₀ ℝ) (hv : v ≠ 0) :
    0 < CoxeterMatrix.geometricForm M v v := by
  rcases isEmpty_or_nonempty B with hB | hB
  · exact absurd (Finsupp.ext fun a => isEmptyElim a) hv
  obtain ⟨lam, u, hu0, hle, heq⟩ := exists_min_ratio cs
  let φ : LinearMap.BilinForm ℝ (B →₀ ℝ) := CoxeterMatrix.geometricForm M - lam • invForm cs
  have hφapp : ∀ x y, φ x y =
      CoxeterMatrix.geometricForm M x y - lam * invForm cs x y := fun x y => by
    simp only [φ, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  have hφsymm : ∀ x y, φ x y = φ y x := by
    intro x y
    rw [hφapp, hφapp, Bridge.geometricForm_comm, invForm_comm]
  have hφpsd : ∀ x, 0 ≤ φ x x := fun x => by
    rw [hφapp]
    linarith [hle x]
  have hφu : φ u u = 0 := by
    rw [hφapp, heq]
    ring
  have hrad : ∀ y, φ u y = 0 := psd_radical φ hφsymm hφpsd hφu
  have hφinv : ∀ (g : W) (x y : B →₀ ℝ), φ (CoxeterSystem.geometricRepresentation cs g x)
      (CoxeterSystem.geometricRepresentation cs g y) = φ x y := by
    intro g x y
    rw [hφapp, hφapp, Bridge.geometricForm_geometricRepresentation, invForm_invariant]
  -- some simple root is not `B`-orthogonal to `u` (else `u` is `W`-fixed, so `Q(u, ·) = 0`)
  obtain ⟨i, hi⟩ : ∃ i, CoxeterMatrix.geometricForm M (simpleRoot i) u ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply (invForm_self_pos cs u hu0).ne'
    have hfix : ∀ k, CoxeterSystem.geometricRepresentation cs (cs.simple k) u = u := fun k => by
      rw [Bridge.geometricRepresentation_simple_apply, hcon k, mul_zero, zero_smul, sub_zero]
    have hQk : ∀ k, invForm cs u (simpleRoot k) = 0 := by
      intro k
      have h1 := invForm_invariant cs (cs.simple k) u (simpleRoot k)
      rw [hfix k, Bridge.geometricRepresentation_simple_simpleRoot, map_neg] at h1
      linarith
    rw [bilin_expand (invForm cs) u u]
    exact Finset.sum_eq_zero fun a _ => by rw [invForm_comm, hQk, mul_zero]
  -- `σ(s_i) u` is in the radical of `φ` too, hence so is `α_i`
  have hrad' : ∀ y, φ (CoxeterSystem.geometricRepresentation cs (cs.simple i) u) y = 0 := by
    intro y
    have h1 := hφinv (cs.simple i) u
      (CoxeterSystem.geometricRepresentation cs (cs.simple i)⁻¹ y)
    rw [Bridge.geometricRepresentation_apply_inv_apply] at h1
    rw [h1, hrad]
  have hαrad : φ (simpleRoot i) (simpleRoot i) = 0 := by
    have h1 := hrad (simpleRoot i)
    have h2 := hrad' (simpleRoot i)
    rw [Bridge.geometricRepresentation_simple_apply, map_sub, LinearMap.sub_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul, h1] at h2
    have hc : 2 * CoxeterMatrix.geometricForm M (simpleRoot i) u ≠ 0 :=
      mul_ne_zero two_ne_zero hi
    have h3 : (2 * CoxeterMatrix.geometricForm M (simpleRoot i) u) *
        φ (simpleRoot i) (simpleRoot i) = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left hc
  have hlam : 0 < lam := by
    rw [hφapp, Bridge.geometricForm_simpleRoot_self] at hαrad
    have hQ := invForm_self_pos cs (simpleRoot i) (Bridge.simpleRoot_ne_zero i)
    by_contra h
    push Not at h
    nlinarith
  calc 0 < lam * invForm cs v v := mul_pos hlam (invForm_self_pos cs v hv)
    _ ≤ CoxeterMatrix.geometricForm M v v := hle v

end Minimise

/-- For finite `W`, `B(v, v) > 0` for `v ≠ 0`. -/
theorem geometricForm_pos' [Finite W] (cs : CoxeterSystem M W) (v : B →₀ ℝ) (hv : v ≠ 0) :
    0 < CoxeterMatrix.geometricForm M v v := by
  have : Finite B := Bridge.finite_index cs
  have : Fintype W := Fintype.ofFinite W
  have : Fintype B := Fintype.ofFinite B
  exact pd_of_fintype cs v hv

end F8.PD
