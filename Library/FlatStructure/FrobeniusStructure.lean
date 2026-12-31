/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FlatStructure.Associativity

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Flat invariants give a Frobenius structure

Notation. W is a finite irreducible reflection group on R^n, N the number of its reflections, h its Coxeter number, p_1, .., p_n basic invariants of the degrees d_1, .., d_n, p_n the one of degree h. J is the matrix of the gradients of the p_i, delta = det J, B the matrix of polynomials with J J^T = B(p), eta the derivative of B
along the last coordinate. For a reflection s let beta_s be a unit normal of its mirror and b_s(x) = beta_s . x. For x on no mirror, u * v = sum over s of 2 (beta_s . u)(beta_s . v)/b_s(x) beta_s. X = adj(J) e_n, and Xi = sum of X_s d/dx_s, so Xi(q(p)) = delta (dq/dy_n)(p). The weight of the coordinate y_i is d_i.

A flat system (FlatSys) has homogeneous polynomials p_b of the degrees d_b >= 2 with d_u grad p_b = c_b u * grad p_b, c_b = (d_b - 1)/h, off the mirrors; a matrix B with B_ab(p) = grad p_a . grad p_b and with constant derivative E along the last coordinate; det E is not 0, and E_ab not 0 only for d_a + d_b = h + 2.

## Hand proof

Put eta = E^(-1), H_ab = sum over a', b' of eta_aa' eta_bb' (h/(d_a' + d_b' - 2)) B_a'b', and c_kab = dH_ab/dt_k.
(1) FlatSys.point. Let x be on no mirror, and let e_k be the dual basis of the grad p_i at x. The chain rule gives (dB_ab/dt_k)(p) = (c_a + c_b) (e_k * grad p_a) . grad p_b. For k = n this is E_ab, and c_a + c_b = 1 where E_ab is not 0. So (e_n * grad p_a) . grad p_b = E_ab.
Put g_a = sum over b of eta_ab grad p_b. Then e_n * g_a = e_a, and c_kab(p) = (e_k * g_a) . g_b.
(2) c is symmetric: (e_k * g_a) . g_b = (e_n * g_k * g_a) . g_b, and * is commutative, associative and symmetric for the form.
(3) The product is associative: sum over a, b of c_ija E_ab c_bkl = (e_n * g_i * g_j * g_k) . g_l. This is symmetric in i and k.
(4) The unit: c_nij = (e_n * g_i) . g_j = e_i . g_j = eta_ij.
(5) The derivative of c_ijk in the direction t_l is a third derivative of H_jk, up to the symmetry (2): it is symmetric in i and l.
(6) Weights: B_ab has the weight d_a + d_b - 2 by Euler, and eta_ab is not 0 only for d_a + d_b = h + 2. So H_ab has the weight 2h + 2 - d_a - d_b.
(7) FlatSys.mulE. The field x/h is the lift of the Euler field, and x * v = h v by the Casimir identity. So the product of the Euler field with e_j is g_j = sum over a, b of eta_ja B_ab e_b: the matrix is B eta.
(8) FlatSys.potential. With the weights, f_k = (2h + 2 - d_k)^(-1) sum of d_m t_m H_mk has df_k/dt_j = H_jk, and F = (2h + 2)^(-1) sum of d_m t_m f_m has dF/dt_k = f_k. So c_ijk is the third derivative of F.

## Fidelity statement

IsFrobenius is the definition of a Frobenius structure (Dubrovin) on C^n in flat coordinates: a constant metric that is symmetric and not degenerate; a product with polynomial structure functions that is commutative and associative, with the unit field d/dt_n; the metric is invariant under the product; the derivative of the tensor c is symmetric in its four
indices; metric and product are homogeneous for the Euler field. In flat coordinates the covariant derivative is the partial derivative, so flat metric and flat unit field are part of the form of the definition. mul is the product of two tangent vectors at a point.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open MvPolynomial Matrix Module NCCount

namespace StrongParking.Frobenius
variable {n : ℕ}

/-- **A Frobenius structure on `ℂ^n`, in flat coordinates `t_1, .., t_n`** (Dubrovin): a constant metric `η`, and the polynomials `c_ijk(t) = ⟨∂_i · ∂_j, ∂_k⟩`.
`d` and `h` give the weights: the Euler field is `E = h⁻¹ ∑ d_i t_i ∂_i`, and `∂_last` is the unit. -/
structure IsFrobenius (last : Fin n) (d : Fin n → ℕ) (h : ℕ) (η : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → Fin n → Fin n → MvPolynomial (Fin n) ℂ) : Prop where
  /-- the metric is symmetric and not degenerate -/
  symm : ηᵀ = η
  det : η.det ≠ 0
  /-- `c` is a symmetric tensor: the product is commutative and the metric is invariant, `⟨a · b, e⟩ = ⟨a, b · e⟩` -/
  comm : ∀ i j k, c i j k = c j i k
  invt : ∀ i j k, c i j k = c i k j
  /-- the product is associative -/
  assoc : ∀ i j k l, ∑ a, ∑ b, c i j a * C (η⁻¹ a b) * c b k l = ∑ a, ∑ b, c k j a * C (η⁻¹ a b) * c b i l
  /-- `∂_last` is the unit -/
  unit : ∀ i j, c last i j = C (η i j)
  /-- the derivative `∂_l c_ijk` is symmetric in the four indices (the condition of the potential) -/
  pot : ∀ i j k l, pderiv l (c i j k) = pderiv i (c l j k)
  /-- the metric and the product are homogeneous for the Euler field -/
  eulη : ∀ i j, ((d i : ℂ) + d j) * η i j = (h + 2) * η i j
  eulc : ∀ i j k, ∑ m, C (d m : ℂ) * X m * pderiv m (c i j k) = C (2 * h + 2 - d i - d j - d k : ℂ) * c i j k

/-- the product of two tangent vectors at the point `t`, in the coordinates `t` -/
def mul (η : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → Fin n → Fin n → MvPolynomial (Fin n) ℂ) (t u v : Fin n → ℂ) : Fin n → ℂ :=
  fun m => ∑ i, ∑ j, ∑ k, u i * v j * eval t (c i j k) * η⁻¹ k m

end StrongParking.Frobenius

namespace FlatStructure
namespace Star
open StrongParking.Frobenius
variable {n : ℕ}

theorem st_comm {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} [Fintype W] [Fintype (Refl W)] (β : Refl W → NCL.EV n) (x u v : Fin n → ℂ) : st β x u v = st β x v u :=
  funext fun t => tri_comm12 β x u v _

/-- flat invariants: homogeneous polynomials `p_b` on `V` with `∂_u ∇p_b = ((d_b - 1)/h) u ⋆ ∇p_b`, their Gram matrix `B` with the constant derivative `E` along the last coordinate -/
structure FlatSys {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} [Fintype W] [Fintype (Refl W)] (β : Refl W → NCL.EV n) (last : Fin n) (d : Fin n → ℕ) (h : ℕ)
    (p : Fin n → MvPolynomial (Fin n) ℂ) (B : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) (E : Matrix (Fin n) (Fin n) ℂ) : Prop where
  h0 : h ≠ 0
  two : ∀ b, 2 ≤ d b
  hom : ∀ b, ∑ s, X s * pderiv s (p b) = C (d b : ℂ) * p b
  gram : ∀ i j, aeval p (B i j) = ∑ s, pderiv s (p i) * pderiv s (p j)
  der : ∀ i j, pderiv last (B i j) = C (E i j)
  det : E.det ≠ 0
  wt : ∀ i j, E i j ≠ 0 → d i + d j = h + 2
  dunkl : ∀ x, Off β x → ∀ (b : Fin n) (u : Fin n → ℂ) (t : Fin n),
    ∑ s, u s * eval x (pderiv s (pderiv t (p b))) = (((d b : ℂ) - 1) / h) * st β x u (fun r => eval x (pderiv r (p b))) t
  jac : ∀ x, Off β x → (Matrix.of fun i s => eval x (pderiv s (p i))).det ≠ 0
  dense : ∀ q : MvPolynomial (Fin n) ℂ, (∀ x, Off β x → eval (fun i => eval x (p i)) q = 0) → q = 0
  ass : ∀ x, Off β x → ∀ u v w : Fin n → ℂ, st β x u (st β x v w) = st β x v (st β x u w)
  cas : ∀ a b : Fin n → ℂ, ∑ s, 2 * (NCL.cr (β s).ofLp ⬝ᵥ a) * (NCL.cr (β s).ofLp ⬝ᵥ b) = h * (a ⬝ᵥ b)

section
variable {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} [Fintype W] [Fintype (Refl W)] {β : Refl W → NCL.EV n} {last : Fin n} {d : Fin n → ℕ} {h : ℕ}
  {p : Fin n → MvPolynomial (Fin n) ℂ} {B : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} {E : Matrix (Fin n) (Fin n) ℂ}

/-- the covariant matrix `(h / (d_a + d_b - 2)) B_ab` with lowered indices -/
def Hl (d : Fin n → ℕ) (h : ℕ) (B : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) (E : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) : MvPolynomial (Fin n) ℂ :=
  ∑ a', ∑ b', C (E⁻¹ a a' * E⁻¹ b b' * (h / ((d a' : ℂ) + d b' - 2))) * B a' b'

/-- the structure polynomials `c_kab = ∂_k H_ab` -/
def cc (d : Fin n → ℕ) (h : ℕ) (B : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) (E : Matrix (Fin n) (Fin n) ℂ) (k a b : Fin n) : MvPolynomial (Fin n) ℂ :=
  pderiv k (Hl d h B E a b)

/-- the point data at `x`: `J` the Jacobian matrix, `ε_k` the dual vectors, `γ_a` the gradients with lowered index -/
theorem FlatSys.point (S : FlatSys β last d h p B E) {x : Fin n → ℂ} (hx : Off β x) :
    ∃ (J : Fin n → Fin n → ℂ) (ε γ : Fin n → Fin n → ℂ), (∀ i s, J i s = eval x (pderiv s (p i))) ∧ (∀ i k, J i ⬝ᵥ ε k = if i = k then 1 else 0) ∧
      (∀ v : Fin n → ℂ, v = ∑ i, (J i ⬝ᵥ v) • ε i) ∧ (∀ a, γ a = ∑ b, E⁻¹ a b • J b) ∧ (∀ f, ∑ e, E e f • γ e = J f) ∧
      (∀ k a b, eval (fun i => eval x (p i)) (pderiv k (B a b)) = ((d a : ℂ) + d b - 2) / h * tri β x (ε k) (J a) (J b)) ∧
      (∀ a, st β x (ε last) (γ a) = ε a) ∧ (∀ k a b, eval (fun i => eval x (p i)) (cc d h B E k a b) = tri β x (ε k) (γ a) (γ b)) ∧
      (∀ a b, J a ⬝ᵥ J b = eval (fun i => eval x (p i)) (B a b)) ∧ (∀ u v, tri β x x u v = h * (u ⬝ᵥ v)) ∧ (∀ i, J i ⬝ᵥ x = d i * eval x (p i)) := by
  classical
  have hh : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr S.h0
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin n) (Fin n) ℂ, M = Matrix.of fun i s => eval x (pderiv s (p i)) := ⟨_, rfl⟩
  have hMd : IsUnit M.det := by rw [hM]; exact (S.jac x hx).isUnit
  have hMJ : ∀ i s, M i s = eval x (pderiv s (p i)) := fun i s => by rw [hM]; rfl
  have hEs : E⁻¹ * E = 1 := nonsing_inv_mul E S.det.isUnit
  have hEsym : Eᵀ = E := by
    refine Matrix.ext fun i j => ?_
    have h1 : B j i = B i j := by
      rw [← sub_eq_zero]
      refine S.dense _ fun y _ => ?_
      have h2 : ∀ i j, eval (fun i => eval y (p i)) (B i j) = eval y (∑ s, pderiv s (p i) * pderiv s (p j)) := fun i j => by rw [← S.gram, NCL.eval_aeval]
      rw [map_sub, h2, h2, sub_eq_zero]; congr 1
      exact Finset.sum_congr rfl fun s _ => mul_comm _ _
    have h3 := S.der j i
    rw [h1, S.der] at h3
    exact (C_injective _ _ h3).symm
  have hdot : ∀ i k, M i ⬝ᵥ (fun s => M⁻¹ s k) = if i = k then 1 else 0 := fun i k => by
    have := congrFun (congrFun (mul_nonsing_inv M hMd) i) k
    rw [Matrix.one_apply] at this; rw [← this]; rfl
  have hexp : ∀ v : Fin n → ℂ, v = ∑ i, (M i ⬝ᵥ v) • (fun s => M⁻¹ s i) := fun v => by
    have h1 : M⁻¹ *ᵥ (M *ᵥ v) = v := by rw [mulVec_mulVec, nonsing_inv_mul M hMd, one_mulVec]
    conv_lhs => rw [← h1]
    funext s
    rw [Finset.sum_apply]
    change ∑ i, M⁻¹ s i * (M i ⬝ᵥ v) = ∑ i, (M i ⬝ᵥ v) * M⁻¹ s i
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hder : ∀ k a b, eval (fun i => eval x (p i)) (pderiv k (B a b)) = ((d a : ℂ) + d b - 2) / h * tri β x (fun s => M⁻¹ s k) (M a) (M b) := fun k a b => by
    have h1 : ∀ s, eval x (pderiv s (aeval p (B a b))) = ∑ t, eval (fun i => eval x (p i)) (pderiv t (B a b)) * M t s := fun s => by
      rw [NCBez.pderiv_aeval, map_sum]
      exact Finset.sum_congr rfl fun t _ => by rw [map_mul, NCL.eval_aeval, hMJ]
    have h2 : ∑ s, M⁻¹ s k * eval x (pderiv s (aeval p (B a b))) = eval (fun i => eval x (p i)) (pderiv k (B a b)) := by
      simp only [h1, Finset.mul_sum]
      rw [Finset.sum_comm]
      have h3 : ∀ t, ∑ s, M⁻¹ s k * (eval (fun i => eval x (p i)) (pderiv t (B a b)) * M t s) = eval (fun i => eval x (p i)) (pderiv t (B a b)) * if t = k then 1 else 0 := fun t => by
        rw [← hdot t k, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
      simp only [h3]; simp
    have hg : ∀ b, M b = fun r => eval x (pderiv r (p b)) := fun b => funext fun r => hMJ b r
    have h4 : ∀ a b, ∑ s, M⁻¹ s k * ∑ r, eval x (pderiv s (pderiv r (p a))) * M b r = ((d a : ℂ) - 1) / h * tri β x (fun s => M⁻¹ s k) (M a) (M b) := fun a b => by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm, ← dot_st, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h5 := S.dunkl x hx a (fun s => M⁻¹ s k) r
      rw [← hg a] at h5
      calc ∑ s, M⁻¹ s k * (eval x (pderiv s (pderiv r (p a))) * M b r) = (∑ s, M⁻¹ s k * eval x (pderiv s (pderiv r (p a)))) * M b r := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ => by ring
        _ = _ := by rw [h5]; ring
    rw [← h2, S.gram]
    have h6 : ∀ s, eval x (pderiv s (∑ r, pderiv r (p a) * pderiv r (p b))) = ∑ r, eval x (pderiv s (pderiv r (p a))) * M b r + ∑ r, eval x (pderiv s (pderiv r (p b))) * M a r := fun s => by
      rw [map_sum, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hMJ, hMJ]; ring
    simp only [h6, mul_add, Finset.sum_add_distrib]
    rw [h4, h4, tri_comm23 β x _ (M b) (M a)]; ring
  have h2ne : ∀ a b, ((d a : ℂ) + d b - 2) ≠ 0 := fun a b h1 => by
    have h2 : ((d a + d b : ℕ) : ℂ) = ((2 : ℕ) : ℂ) := by push_cast; linear_combination h1
    have h3 : d a + d b = 2 := by exact_mod_cast h2
    have := S.two a; have := S.two b; omega
  have hEtri : ∀ a b, E a b = tri β x (fun s => M⁻¹ s last) (M a) (M b) := fun a b => by
    have h1 := hder last a b
    rw [S.der, eval_C] at h1
    by_cases h2 : E a b = 0
    · rw [h2] at h1 ⊢
      exact ((mul_eq_zero.mp h1.symm).resolve_left (div_ne_zero (h2ne a b) hh)).symm
    · have h3 : ((d a + d b : ℕ) : ℂ) = ((h + 2 : ℕ) : ℂ) := by rw [S.wt a b h2]
      push_cast at h3
      rw [h1, show ((d a : ℂ) + d b - 2) / h = 1 by rw [h3]; field_simp; ring, one_mul]
  have hstJ : ∀ b, st β x (fun s => M⁻¹ s last) (M b) = ∑ a, E a b • (fun s => M⁻¹ s a) := fun b => by
    rw [hexp (st β x (fun s => M⁻¹ s last) (M b))]
    exact Finset.sum_congr rfl fun a _ => by rw [dot_st, tri_comm23, ← hEtri]
  have hst_sum : ∀ (u : Fin n → ℂ) (r : Fin n → ℂ) (v : Fin n → Fin n → ℂ), st β x u (∑ b, r b • v b) = ∑ b, r b • st β x u (v b) := fun u r v => by
    funext t
    rw [Finset.sum_apply]
    change tri β x u (∑ b, r b • v b) _ = _
    rw [tri_comm23, tri_sum3]
    exact Finset.sum_congr rfl fun b _ => by rw [tri_comm23]; rfl
  have htri_sum : ∀ (u w : Fin n → ℂ) (r : Fin n → ℂ) (v : Fin n → Fin n → ℂ), tri β x u (∑ b, r b • v b) w = ∑ b, r b * tri β x u (v b) w := fun u w r v => by
    rw [tri_comm23, tri_sum3]
    exact Finset.sum_congr rfl fun b _ => by rw [tri_comm23]
  refine ⟨M, fun k s => M⁻¹ s k, fun a => ∑ b, E⁻¹ a b • M b, hMJ, hdot, hexp, fun a => rfl, fun f => ?_, hder, fun a => ?_, fun k a b => ?_, fun a b => ?_, fun u v => ?_, fun i => ?_⟩
  · change ∑ e, E e f • ∑ b, E⁻¹ e b • M b = M f
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have h1 : ∀ b, ∑ e, (E e f * E⁻¹ e b) = if b = f then 1 else 0 := fun b => by
      have h2 := congrFun (congrFun hEs b) f
      rw [Matrix.one_apply, Matrix.mul_apply] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun e _ => ?_
      have h3 : E⁻¹ᵀ = E⁻¹ := by rw [transpose_nonsing_inv, hEsym]
      have h4 : E⁻¹ e b = E⁻¹ b e := congrFun (congrFun h3 b) e
      rw [h4, mul_comm]
    simp only [← Finset.sum_smul, h1, ite_smul, one_smul, zero_smul]
    exact (Finset.sum_eq_single f (fun b _ hb => if_neg hb) (by simp)).trans (if_pos rfl)
  · change st β x (fun s => M⁻¹ s last) (∑ b, E⁻¹ a b • M b) = fun s => M⁻¹ s a
    rw [hst_sum _ (fun b => E⁻¹ a b) (fun b => M b)]
    simp only [hstJ, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have h1 : ∀ k, ∑ b, E⁻¹ a b * E k b = if k = a then 1 else 0 := fun k => by
      have h2 := congrFun (congrFun hEs a) k
      rw [Matrix.one_apply, Matrix.mul_apply] at h2
      rw [show (if k = a then (1 : ℂ) else 0) = if a = k then 1 else 0 by simp only [eq_comm], ← h2]
      exact Finset.sum_congr rfl fun e _ => by rw [show E k e = E e k from congrFun (congrFun hEsym e) k]
    simp only [← Finset.sum_smul, h1]; simp
  · change _ = tri β x (fun s => M⁻¹ s k) (∑ b, E⁻¹ a b • M b) (∑ c, E⁻¹ b c • M c)
    rw [cc, Hl, map_sum, map_sum, htri_sum _ _ (fun b => E⁻¹ a b) (fun b => M b)]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [map_sum, map_sum, tri_sum3 β Finset.univ (fun c => E⁻¹ b c) (fun c => M c), Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [pderiv_C_mul, map_mul, eval_C, hder]
    have := h2ne a' b'
    field_simp
  · have h2 : eval (fun i => eval x (p i)) (B a b) = eval x (∑ s, pderiv s (p a) * pderiv s (p b)) := by rw [← S.gram, NCL.eval_aeval]
    rw [h2, map_sum, dotProduct]
    exact Finset.sum_congr rfl fun s _ => by rw [map_mul, hMJ, hMJ]
  · rw [← S.cas u v, tri]
    refine Finset.sum_congr rfl fun s _ => ?_
    have := hx s
    field_simp
  · have h2 := congrArg (eval x) (S.hom i)
    rw [map_sum, map_mul, eval_C] at h2
    rw [← h2, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul, eval_X, hMJ, mul_comm]
end
end Star
end FlatStructure

noncomputable section
open MvPolynomial Matrix Module NCCount

namespace StrongParking.Frobenius
variable {n : ℕ} {last : Fin n} {d : Fin n → ℕ} {h : ℕ} {η : Matrix (Fin n) (Fin n) ℂ} {c : Fin n → Fin n → Fin n → MvPolynomial (Fin n) ℂ}

theorem mul_add_left (t u u' v : Fin n → ℂ) : mul η c t (u + u') v = mul η c t u v + mul η c t u' v := by
  funext m; simp only [mul, Pi.add_apply, add_mul, Finset.sum_add_distrib]
theorem mul_add_right (t u v v' : Fin n → ℂ) : mul η c t u (v + v') = mul η c t u v + mul η c t u v' := by
  funext m; simp only [mul, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
theorem mul_smul_left (t : Fin n → ℂ) (r : ℂ) (u v : Fin n → ℂ) : mul η c t (r • u) v = r • mul η c t u v := by
  funext m; simp only [mul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
theorem mul_smul_right (t : Fin n → ℂ) (r : ℂ) (u v : Fin n → ℂ) : mul η c t u (r • v) = r • mul η c t u v := by
  funext m; simp only [mul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem IsFrobenius.mul_comm (F : IsFrobenius last d h η c) (t u v : Fin n → ℂ) : mul η c t u v = mul η c t v u := by
  funext m; simp only [mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [F.comm j i k]; ring

theorem IsFrobenius.mul_unit (F : IsFrobenius last d h η c) (t v : Fin n → ℂ) : mul η c t (Pi.single last 1) v = v := by
  classical
  funext m; simp only [mul]
  rw [Finset.sum_eq_single last (fun b _ hb => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by rw [Pi.single_eq_of_ne hb]; ring) (by simp)]
  simp only [Pi.single_eq_same, one_mul, F.unit, eval_C, mul_assoc, ← Finset.mul_sum]
  have h1 : ∀ j, ∑ k, η j k * η⁻¹ k m = if j = m then 1 else 0 := fun j => by
    rw [← Matrix.mul_apply, mul_nonsing_inv η F.det.isUnit, Matrix.one_apply]
  simp only [h1]; simp

theorem IsFrobenius.mul_assoc' (F : IsFrobenius last d h η c) (t u v w : Fin n → ℂ) : mul η c t (mul η c t u v) w = mul η c t u (mul η c t v w) := by
  have key : ∀ u v w m, mul η c t (mul η c t u v) w m = ∑ l, η⁻¹ l m * ∑ i, ∑ j, ∑ k, u i * v j * w k * eval t (∑ a, ∑ b, c i j a * C (η⁻¹ a b) * c b k l) := fun u v w m => by
    simp only [mul, map_sum, map_mul, eval_C, Finset.mul_sum, Finset.sum_mul]
    calc _ = ∑ b, ∑ k, ∑ l, ∑ i, ∑ j, ∑ a, u i * v j * eval t (c i j a) * η⁻¹ a b * w k * eval t (c b k l) * η⁻¹ l m := rfl
      _ = ∑ l, ∑ b, ∑ k, ∑ i, ∑ j, ∑ a, u i * v j * eval t (c i j a) * η⁻¹ a b * w k * eval t (c b k l) * η⁻¹ l m := by
        exact (Finset.sum_congr rfl fun b _ => Finset.sum_comm).trans Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun l _ => by
        simp only [← Fintype.sum_prod_type']
        refine Finset.sum_bij' (fun x _ => (x.2.2.1, x.2.2.2.1, x.2.1, x.2.2.2.2, x.1)) (fun x _ => (x.2.2.2.2, x.2.2.1, x.1, x.2.1, x.2.2.2.1)) (by simp) (by simp) (by simp) (by simp) (fun x _ => by ring)
  have h2 : ∀ m, mul η c t (mul η c t u v) w m = mul η c t (mul η c t w v) u m := fun m => by
    rw [key, key]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [F.assoc i j k l]; ring
  rw [funext h2, F.mul_comm t (mul η c t w v) u, F.mul_comm t w v]

end StrongParking.Frobenius

namespace FlatStructure
namespace Star
open StrongParking.Frobenius
variable {n : ℕ} {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} [Fintype W] [Fintype (Refl W)] {β : Refl W → NCL.EV n} {last : Fin n} {d : Fin n → ℕ} {h : ℕ}
  {p : Fin n → MvPolynomial (Fin n) ℂ} {B : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} {E : Matrix (Fin n) (Fin n) ℂ}

theorem tri_sum1 {ι : Type*} (S : Finset ι) (r : ι → ℂ) (v : ι → Fin n → ℂ) (x a b : Fin n → ℂ) : tri β x (∑ j ∈ S, r j • v j) a b = ∑ j ∈ S, r j * tri β x (v j) a b := by
  rw [tri_comm12, tri_comm23, tri_sum3]
  exact Finset.sum_congr rfl fun j _ => by rw [tri_comm23, tri_comm12]

theorem FlatSys.sym (S : FlatSys β last d h p B E) (i j : Fin n) : B j i = B i j := by
  rw [← sub_eq_zero]
  refine S.dense _ fun y _ => ?_
  have h2 : ∀ i j, eval (fun i => eval y (p i)) (B i j) = eval y (∑ s, pderiv s (p i) * pderiv s (p j)) := fun i j => by rw [← S.gram, NCL.eval_aeval]
  rw [map_sub, h2, h2, sub_eq_zero]; congr 1
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

theorem FlatSys.symE (S : FlatSys β last d h p B E) : Eᵀ = E := Matrix.ext fun i j => by
  have h3 := S.der j i
  rw [S.sym, S.der] at h3
  exact (C_injective _ _ h3).symm

theorem FlatSys.symI (S : FlatSys β last d h p B E) : E⁻¹ᵀ = E⁻¹ := by rw [transpose_nonsing_inv, S.symE]
theorem FlatSys.symI' (S : FlatSys β last d h p B E) (i j : Fin n) : E⁻¹ i j = E⁻¹ j i := congrFun (congrFun S.symI j) i

theorem FlatSys.wtI (S : FlatSys β last d h p B E) (i j : Fin n) : ((d i : ℂ) + d j) * E⁻¹ i j = (h + 2) * E⁻¹ i j := by
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : Matrix (Fin n) (Fin n) ℂ, Δ = diagonal fun i => (d i : ℂ) := ⟨_, rfl⟩
  have h1 : Δ * E + E * Δ = ((h : ℂ) + 2) • E := Matrix.ext fun i j => by
    rw [hΔ, Matrix.add_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
    by_cases h2 : E i j = 0
    · rw [h2]; ring
    · have h3 : ((d i + d j : ℕ) : ℂ) = ((h + 2 : ℕ) : ℂ) := by rw [S.wt i j h2]
      push_cast at h3; rw [← h3]; ring
  have h4 : E⁻¹ * Δ + Δ * E⁻¹ = ((h : ℂ) + 2) • E⁻¹ := by
    calc E⁻¹ * Δ + Δ * E⁻¹ = E⁻¹ * (Δ * E + E * Δ) * E⁻¹ := by
          rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul E S.det.isUnit, Matrix.one_mul, Matrix.mul_assoc _ E, mul_nonsing_inv E S.det.isUnit, Matrix.mul_one]
      _ = _ := by rw [h1, Matrix.mul_smul, nonsing_inv_mul E S.det.isUnit, Matrix.smul_mul, Matrix.one_mul]
  have h5 := congrFun (congrFun h4 i) j
  rw [hΔ, Matrix.add_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul] at h5
  rw [← h5]; ring

theorem eul_pk (κ : ℂ) (q : MvPolynomial (Fin n) ℂ) (hq : ∑ m, C (d m : ℂ) * X m * pderiv m q = C κ * q) (k : Fin n) :
    ∑ m, C (d m : ℂ) * X m * pderiv m (pderiv k q) = C (κ - d k) * pderiv k q := by
  classical
  have h1 := congrArg (pderiv k) hq
  rw [map_sum, pderiv_C_mul] at h1
  have h2 : ∀ m, pderiv k (C (d m : ℂ) * X m * pderiv m q) = C (d m : ℂ) * X m * pderiv m (pderiv k q) + if m = k then C (d k : ℂ) * pderiv k q else 0 := fun m => by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_C_mul, pderiv_X, pd_comm k m]
    congr 1
    by_cases h : m = k
    · subst h; rw [if_pos rfl, Pi.single_eq_same]; ring
    · rw [if_neg h, Pi.single_eq_of_ne h]; ring
  simp only [h2, Finset.sum_add_distrib] at h1
  rw [Finset.sum_ite_eq' Finset.univ k, if_pos (Finset.mem_univ k)] at h1
  rw [C_sub, sub_mul, ← h1]; ring

theorem FlatSys.eulB (S : FlatSys β last d h p B E) (a b : Fin n) : ∑ m, C (d m : ℂ) * X m * pderiv m (B a b) = C ((d a : ℂ) + d b - 2) * B a b := by
  rw [← sub_eq_zero]
  refine S.dense _ fun x hx => ?_
  obtain ⟨J, ε, γ, -, -, h3, -, -, h6, -, -, h9, h10, h11⟩ := S.point hx
  have hh : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr S.h0
  rw [map_sub, map_mul, eval_C, ← h9, map_sum]
  simp only [map_mul, eval_C, eval_X, h6, ← h11]
  have h12 : ∑ m, J m ⬝ᵥ x * (((d a : ℂ) + d b - 2) / h * tri β x (ε m) (J a) (J b)) = ((d a : ℂ) + d b - 2) / h * tri β x x (J a) (J b) := by
    conv_rhs => rw [show tri β x x (J a) (J b) = tri β x (∑ m, (J m ⬝ᵥ x) • ε m) (J a) (J b) by rw [← h3 x], tri_sum1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [h12, h10]; field_simp; ring

theorem FlatSys.eulH (S : FlatSys β last d h p B E) (a b : Fin n) : ∑ m, C (d m : ℂ) * X m * pderiv m (Hl d h B E a b) = C (2 * h + 2 - d a - d b : ℂ) * Hl d h B E a b := by
  have h1 : ∀ m, C (d m : ℂ) * X m * pderiv m (Hl d h B E a b) = ∑ a', ∑ b', C (E⁻¹ a a' * E⁻¹ b b' * (h / ((d a' : ℂ) + d b' - 2))) * (C (d m : ℂ) * X m * pderiv m (B a' b')) := fun m => by
    rw [Hl, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b' _ => by rw [pderiv_C_mul]; ring
  simp only [h1]
  rw [Finset.sum_comm, Hl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [← Finset.mul_sum, S.eulB, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
  congr 2
  have h2 := S.wtI a a'
  have h3 := S.wtI b b'
  linear_combination (h / ((d a' : ℂ) + d b' - 2)) * (E⁻¹ b b' * h2 + E⁻¹ a a' * h3)

/-- **the Frobenius structure of a flat system of invariants** -/
theorem FlatSys.frobenius (S : FlatSys β last d h p B E) : IsFrobenius last d h E⁻¹ (cc d h B E) := by
  have hII : E⁻¹⁻¹ = E := nonsing_inv_nonsing_inv E S.det.isUnit
  have hs : ∀ {x}, Off β x → ∀ (ε γ : Fin n → Fin n → ℂ), (∀ a, st β x (ε last) (γ a) = ε a) → ∀ i j, st β x (ε i) (γ j) = st β x (ε last) (st β x (γ j) (γ i)) := fun hx ε γ h7 i j => by
    rw [← h7 i, st_comm β _ (st β _ (ε last) (γ i)) (γ j), S.ass _ hx]
  refine ⟨S.symI, ?_, fun i j k => ?_, fun i j k => ?_, fun i j k l => ?_, fun i j => ?_, fun i j k l => pd_comm _ _ _, S.wtI, fun i j k => ?_⟩
  · rw [det_nonsing_inv]; rw [Ring.inverse_eq_inv']; exact inv_ne_zero S.det
  · rw [← sub_eq_zero]
    refine S.dense _ fun x hx => ?_
    obtain ⟨J, ε, γ, -, -, h3, -, -, h6, h7, h8, -⟩ := S.point hx
    rw [map_sub, h8, h8, ← dot_st, ← dot_st, hs hx ε γ h7, hs hx ε γ h7, st_comm β x (γ i), sub_self]
  · rw [← sub_eq_zero]
    refine S.dense _ fun x hx => ?_
    obtain ⟨J, ε, γ, -, -, h3, -, -, h6, h7, h8, -⟩ := S.point hx
    rw [map_sub, h8, h8, tri_comm23, sub_self]
  · rw [← sub_eq_zero, hII]
    refine S.dense _ fun x hx => ?_
    obtain ⟨J, ε, γ, -, -, h3, -, h5, h6, h7, h8, -⟩ := S.point hx
    have key : ∀ i j k l, eval (fun i => eval x (p i)) (∑ a, ∑ b, cc d h B E i j a * C (E a b) * cc d h B E b k l) = γ l ⬝ᵥ st β x (ε last) (st β x (γ k) (st β x (γ i) (γ j))) := fun i j k l => by
      simp only [map_sum, map_mul, eval_C, h8]
      rw [Finset.sum_comm]
      have e1 : ∀ b, ∑ a, tri β x (ε i) (γ j) (γ a) * E a b * tri β x (ε b) (γ k) (γ l) = (J b ⬝ᵥ st β x (ε i) (γ j)) * tri β x (ε b) (γ k) (γ l) := fun b => by
        rw [← Finset.sum_mul, dot_st, ← h5 b, tri_sum3]
        congr 1
        exact Finset.sum_congr rfl fun a _ => mul_comm _ _
      simp only [e1]
      rw [← tri_sum1, ← h3, ← dot_st, st_comm β x _ (γ k), hs hx ε γ h7, S.ass x hx, st_comm β x (γ j)]
    rw [map_sub, key, key, S.ass x hx (γ k) (γ i), st_comm β x (γ k) (γ j), sub_self]
  · rw [← sub_eq_zero]
    refine S.dense _ fun x hx => ?_
    obtain ⟨J, ε, γ, -, h2, h3, h4, h5, h6, h7, h8, -⟩ := S.point hx
    rw [map_sub, h8, eval_C, ← dot_st, h7, h4, sum_dotProduct]
    simp only [smul_dotProduct, h2, smul_eq_mul]
    rw [S.symI' i j]; simp
  · rw [cc, eul_pk _ _ (S.eulH j k)]
    congr 2; ring

/-- the product with the Euler field is `G η⁻¹` -/
theorem FlatSys.mulE (S : FlatSys β last d h p B E) (t v : Fin n → ℂ) :
    mul E⁻¹ (cc d h B E) t (fun m => (h : ℂ)⁻¹ * (d m * t m)) v = (B.map (eval t) * E⁻¹) *ᵥ v := by
  classical
  have hh : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr S.h0
  have hII : E⁻¹⁻¹ = E := nonsing_inv_nonsing_inv E S.det.isUnit
  have h1 : ∀ j k, ∑ i, C ((h : ℂ)⁻¹ * d i) * X i * cc d h B E i j k = ∑ a, ∑ b, C (E⁻¹ j a * E⁻¹ k b) * B a b := fun j k => by
    rw [← sub_eq_zero]
    refine S.dense _ fun x hx => ?_
    obtain ⟨J, ε, γ, -, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := S.point hx
    simp only [map_sub, map_sum, map_mul, eval_C, eval_X, h8, ← h9]
    have e1 : ∑ i, (h : ℂ)⁻¹ * d i * eval x (p i) * tri β x (ε i) (γ j) (γ k) = (h : ℂ)⁻¹ * tri β x x (γ j) (γ k) := by
      conv_rhs => rw [show tri β x x (γ j) (γ k) = tri β x (∑ m, (J m ⬝ᵥ x) • ε m) (γ j) (γ k) by rw [← h3 x], tri_sum1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [h11]; ring
    rw [e1, h10, h4 j, h4 k, sum_dotProduct]
    simp only [smul_dotProduct, dotProduct_sum, dotProduct_smul, smul_eq_mul, Finset.mul_sum]
    rw [sub_eq_zero]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by field_simp
  have h2 : ∀ j k, ∑ i, (h : ℂ)⁻¹ * (d i * t i) * eval t (cc d h B E i j k) = ∑ a, ∑ b, E⁻¹ j a * E⁻¹ k b * eval t (B a b) := fun j k => by
    have := congrArg (eval t) (h1 j k)
    simp only [map_sum, map_mul, eval_C, eval_X] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by ring
  funext m
  simp only [mul, hII]
  rw [Finset.sum_comm, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  have e2 : ∀ k, ∑ i, (h : ℂ)⁻¹ * (d i * t i) * v j * eval t (cc d h B E i j k) * E k m = v j * E k m * ∑ a, ∑ b, E⁻¹ j a * E⁻¹ k b * eval t (B a b) := fun k => by
    rw [← h2, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  simp only [e2]
  have e3 : ∀ b, ∑ k, E⁻¹ k b * E k m = if b = m then 1 else 0 := fun b => by
    have := congrFun (congrFun (nonsing_inv_mul E S.det.isUnit) b) m
    rw [Matrix.one_apply, Matrix.mul_apply] at this
    rw [← this]; exact Finset.sum_congr rfl fun k _ => by rw [S.symI' k b]
  calc ∑ k, v j * E k m * ∑ a, ∑ b, E⁻¹ j a * E⁻¹ k b * eval t (B a b) = ∑ a, ∑ b, v j * E⁻¹ j a * eval t (B a b) * ∑ k, E⁻¹ k b * E k m := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ a, v j * E⁻¹ j a * eval t (B a m) := Finset.sum_congr rfl fun a _ => by simp only [e3]; simp
    _ = _ := by
        rw [Matrix.mul_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by rw [Matrix.map_apply, S.sym m a, S.symI' j a]; ring

theorem FlatSys.symH (S : FlatSys β last d h p B E) (a b : Fin n) : Hl d h B E a b = Hl d h B E b a := by
  rw [Hl, Hl, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [S.sym i j, mul_comm (E⁻¹ a j), add_comm (d j : ℂ)]

theorem pd_eul (g : Fin n → MvPolynomial (Fin n) ℂ) (j : Fin n) :
    pderiv j (∑ m, C (d m : ℂ) * X m * g m) = ∑ m, C (d m : ℂ) * X m * pderiv j (g m) + C (d j : ℂ) * g j := by
  classical
  have h2 : ∀ m, pderiv j (C (d m : ℂ) * X m * g m) = C (d m : ℂ) * X m * pderiv j (g m) + if m = j then C (d j : ℂ) * g j else 0 := fun m => by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_C_mul, pderiv_X]
    congr 1
    by_cases h : m = j
    · subst h; rw [ite_eq_left rfl, Pi.single_eq_same]; ring
    · rw [ite_eq_right h, Pi.single_eq_of_ne h]; ring
  rw [map_sum, Finset.sum_congr rfl fun m _ => h2 m, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j, ite_eq_left (Finset.mem_univ j)]

/-- **the potential**: the structure polynomials are the third derivatives of one polynomial -/
theorem FlatSys.potential (S : FlatSys β last d h p B E) : ∃ Φ : MvPolynomial (Fin n) ℂ, ∀ i j k, pderiv i (pderiv j (pderiv k Φ)) = cc d h B E i j k := by
  have F := S.frobenius
  have hle : ∀ k, d k ≤ h := fun k => by
    by_contra h1
    refine S.det (det_eq_zero_of_row_eq_zero k fun j => ?_)
    by_contra h2
    have := S.wt k j h2; have := S.two j; omega
  have hw : ∀ k, (2 * h + 2 - d k : ℂ) ≠ 0 := fun k h1 => by
    have h2 : ((2 * h + 2 : ℕ) : ℂ) = ((d k : ℕ) : ℂ) := by push_cast; linear_combination h1
    have h3 : 2 * h + 2 = d k := by exact_mod_cast h2
    have := hle k; omega
  have hw0 : (2 * h + 2 : ℂ) ≠ 0 := by
    have : ((2 * h + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at this; exact this
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin n → MvPolynomial (Fin n) ℂ, ∀ k, φ k = C (2 * h + 2 - d k : ℂ)⁻¹ * ∑ m, C (d m : ℂ) * X m * Hl d h B E m k := ⟨_, fun _ => rfl⟩
  have h1 : ∀ j k, pderiv j (φ k) = Hl d h B E j k := fun j k => by
    have e1 : ∀ m, pderiv j (Hl d h B E m k) = pderiv m (Hl d h B E j k) := fun m => F.comm j m k
    rw [hφ, pderiv_C_mul, pd_eul]
    simp only [e1]
    rw [S.eulH, ← add_mul, ← C_add, ← mul_assoc, ← C_mul, show (2 * h + 2 - d k : ℂ)⁻¹ * (2 * h + 2 - d j - d k + d j) = 1 by rw [show (2 * h + 2 - d j - d k + d j : ℂ) = 2 * h + 2 - d k by ring]; exact inv_mul_cancel₀ (hw k), C_1, one_mul]
  refine ⟨C (2 * h + 2 : ℂ)⁻¹ * ∑ m, C (d m : ℂ) * X m * φ m, fun i j k => ?_⟩
  have h2 : pderiv k (C (2 * h + 2 : ℂ)⁻¹ * ∑ m, C (d m : ℂ) * X m * φ m) = φ k := by
    have e2 : ∑ m, C (d m : ℂ) * X m * Hl d h B E m k = C (2 * h + 2 - d k : ℂ) * φ k := by
      rw [hφ, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (hw k), C_1, one_mul]
    rw [pderiv_C_mul, pd_eul]
    simp only [h1, S.symH k]
    rw [e2, ← add_mul, ← C_add, ← mul_assoc, ← C_mul, sub_add_cancel, inv_mul_cancel₀ hw0, C_1, one_mul]
  rw [h2, h1]; rfl

end Star
end FlatStructure
