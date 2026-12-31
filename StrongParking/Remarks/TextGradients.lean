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
# Hand proof and fidelity statement

Place: the paper "The Strong Parking Conjecture for reflection groups".

=== HAND PROOF
This proof differs from the printed one (it uses no divisibility by the linear forms of the mirrors). An invariant p gives p(wx) = p(x), so w^T grad p(wx) = grad p(x); the matrices of W are orthogonal, so grad p is equivariant. Let theta_1, .., theta_n be a homogeneous basis of the equivariant fields with codegrees d*_j (it exists by the freeness theorem). Then grad f_i = sum_j a_ij(f) theta_j with polynomials a_ij, so det J = det A(f) det Theta. Both det J and det Theta are not 0 at a regular vector. The polynomial det J is homogeneous of degree sum (d_i - 1), and det Theta of degree sum (d*_j + 1). By (D) and 2 sum d_i = n(h+2) both sums are nh/2. So det A(f) is a constant r, not 0. With the adjugate matrix, theta = r^{-1} adj(A)(f) grad f, so the gradients generate the module. If sum a_i(f) grad f_i = 0, then all a_i(f) = 0, because det J is not 0, and a_i = 0, because the f_i are algebraically independent. The coefficients of grad f_i have degree d_i - 1, so the codegrees of this basis are d_i - 2, and the codegrees do not depend on the basis. For the last formula, let the degrees increase; the lists h + 2 - d_i and d_i are equal up to order, and the first one decreases, so d_i + d_{n+1-i} = h + 2.

pencil_gram. The entry (i,j) of J(x)(xi_1 | .. | xi_n) is the product of grad f_i and xi_j. M_0 and M_1 do not contain s_n, so the derivative of M_0 + s_n M_1 along s_n is M_1.

=== PRINTED TEXT
(a) Section 3.3: "The gradients $\grad f_1, \ldots, \grad f_n$ for this form are equivariant fields, and they are a basis of the module of the equivariant fields. [...] The coefficients of $\grad f_i$ have the degree $d_i - 1$, and this is a codegree plus $1$. So the codegrees are the numbers $d_i - 2$, and (D) is the equation [(d_i - 1) + (d_{n+1-i} - 1) = h]".
(b) Section 5.3: "The matrix $M$ of Section 4.2 is then, up to the order of its columns, the Gram matrix $G = ((\grad f_i, \grad f_j))$ as a function on the orbit space $\C^n$. The matrix $M_1$ becomes $\eta \coloneqq \partial G/\partial s_n$."

=== STATEMENTS
* gradients_basis : (a). W is a finite irreducible real reflection group with a Coxeter element c, cx W its complexification, f a system of basic invariants of degrees d. (1) BasicFields: grad f_i is equivariant, its coefficients are homogeneous of degree (d_i - 2) + 1, and each equivariant field is a combination of the grad f_i with invariant coefficients. (2) d_i >= 2. (3) The grad f_i are linearly independent over the invariants. (4) Each list of codegrees of cx W is the list d_i - 2 up to order. (5) If d is increasing, (d_i - 1) + (d_{n+1-i} - 1) = h.
* pencil_gram : (b). For the fields xi_j = grad f_{n+1-j} and a pencil M = M_0 + s_n M_1, the entry (i,j) of M at pi(x) is (grad f_i(x), grad f_{n+1-j}(x)), and the derivative of this entry along s_n is the entry of M_1.

Differences. (1) The coordinates are orthonormal, so the form is the standard bilinear form. (2) The bracket in (a) is the display of the paper in our words. (3) The flat metric of Saito and the flat pencil of Dubrovin are citations and are not stated.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed sentence.
* gradients_basis : SAME. The number h is the order of c here; clauses 1, 2 and 5 give h = d_n. Section 3.3 also says that W is irreducible over C and names the eigenvalues and a regular eigenvector of c; this theorem does not state these sentences; the module TextRealGroups has them.
* pencil_gram : SAME.
-/

namespace StrongParking.TextGradients

open MvPolynomial Module Matrix
open ComplexParking
open HXP6R95Aux (e e_surj e_inj)
open P6R95 (cx)

variable {n : ℕ}

theorem det_hom {M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} {k : Fin n → ℕ} (h : ∀ i j, (M i j).IsHomogeneous (k i)) : M.det.IsHomogeneous (∑ i, k i) := by
  rw [Matrix.det_apply]
  refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
  have h1 : (∏ i, M (σ i) i).IsHomogeneous (∑ i, k (σ i)) := IsHomogeneous.prod _ _ _ fun i _ => h _ _
  rw [Equiv.sum_comp σ k] at h1
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs]
  · simpa using h1
  · simpa using h1.neg

theorem grad_equiv {W : Subgroup (GL (Fin n) ℂ)} [Finite W] (ho : ∀ w : W, mat w * (mat w)ᵀ = 1) {p : MvPolynomial (Fin n) ℂ} (hp : ∀ (w : W) x, eval (mat w *ᵥ x) p = eval x p) :
    IsEquiv W fun s => pderiv s p := by
  classical
  haveI := Fintype.ofFinite W
  intro w x
  let D0 : NCL.CRG.Rp (Fin n) W := { ρ := (Units.coeHom (Matrix (Fin n) (Fin n) ℂ)).comp W.subtype, c := 1 }
  have h2 : (mat w)ᵀ *ᵥ (fun s => eval (mat w *ᵥ x) (pderiv s p)) = fun s => eval x (pderiv s p) := D0.grad_inv p w (fun z => hp w z) x
  rw [← h2, mulVec_mulVec, ho, one_mulVec]

theorem cmat_orth {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} (g : W) : NCL.cmat g.1 * (NCL.cmat g.1)ᵀ = 1 := by
  refine mul_eq_one_comm.mp (Matrix.ext_of_mulVec_single fun i => ?_)
  refine dotProduct_eq _ _ fun y => ?_
  rw [← mulVec_mulVec, one_mulVec, mulVec_transpose, ← dotProduct_mulVec, NCL.cmat_dot]

theorem gradients_basis {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}
    (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hf : BasicInv (cx W) f d) :
    BasicFields (cx W) f (fun i s => pderiv s (f i)) (fun i => d i - 2) ∧ (∀ i, 2 ≤ d i) ∧
    (∀ a : Fin n → MvPolynomial (Fin n) ℂ, (∀ s, ∑ i, aeval f (a i) * pderiv s (f i) = 0) → a = 0) ∧
    (∀ ds, IsCodegrees (cx W) ds → ∃ σ : Equiv.Perm (Fin n), ∀ i, ds i = d (σ i) - 2) ∧
    (Monotone d → ∀ i, (d i - 1) + (d (Fin.rev i) - 1) = orderOf c) := by
  classical
  have hG := HXP6R95Aux.crg hW hc
  have hfin := hG.finite
  haveI := hfin
  haveI := Fintype.ofFinite (cx W)
  obtain ⟨p, dp, hp⟩ := NCL.chevalleyThm n W hW
  obtain ⟨⟨last, l1, l2⟩, hs, -⟩ := NCL.coxeterThm n W c p dp hW hc hp
  obtain ⟨f', d', θ, ds', hf', hθ', hD⟩ := HXP6R95Aux.dual hW hc
  obtain ⟨p', hp'⟩ := HXP6R95Aux.deg_of hp
  have hθ := fields_change hf hf' hθ'
  obtain ⟨v, hv⟩ := exists_reg hfin
  have hd2 := degree_ge_two hG.toIsFinIrr hf hθ hv
  obtain ⟨σ1, hσ1⟩ := degrees_unique hfin hf hf' hθ
  obtain ⟨σ2, hσ2⟩ := degrees_unique hfin hf hp' hθ
  set h := orderOf c with hh
  have s1 : ∑ j, d' j = ∑ j, d j := by rw [← Equiv.sum_comp σ1 d]; exact Finset.sum_congr rfl fun j _ => hσ1 j
  have s2 : ∑ j, dp j = ∑ j, d j := by rw [← Equiv.sum_comp σ2 d]; exact Finset.sum_congr rfl fun j _ => hσ2 j
  have s3 : ∑ j, d' j + ∑ j, ds' j = n * h := by rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ => hD j]; simp
  have s4 : ∑ j, (d j - 1) + n = ∑ j, d j := by
    have : ∑ j : Fin n, ((d j - 1) + 1) = ∑ j, d j := Finset.sum_congr rfl fun j _ => by have := hd2 j; omega
    rw [Finset.sum_add_distrib] at this; simpa using this
  have s5 : ∑ j, (ds' j + 1) = ∑ j, ds' j + n := by rw [Finset.sum_add_distrib]; simp
  have hsum : ∑ j, (d j - 1) = ∑ j, (ds' j + 1) := by
    rw [s5]; rw [s2] at hs; rw [s1] at s3
    have : n * (h + 2) = n * h + 2 * n := by ring
    omega
  have ho : ∀ w : cx W, mat w * (mat w)ᵀ = 1 := fun w => by
    obtain ⟨w, rfl⟩ := e_surj w
    rw [HXP6R95Aux.mat_e]
    exact cmat_orth w
  have heq : ∀ i, IsEquiv (cx W) fun s => pderiv s (f i) := fun i => grad_equiv ho (hf.inv i)
  choose a ha using fun i => hθ.gen _ (heq i)
  let JP : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ) := Matrix.of fun i s => pderiv s (f i)
  let TP : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ) := Matrix.of fun j s => θ j s
  let A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ) := Matrix.of a
  let φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ := aeval f
  have e1 : JP = A.map φ * TP := by ext1 i s; exact ha i s
  have hJ0 := (Jac_ne hfin hf hθ hv)
  have dJ : JP.det ≠ 0 := fun h0 => hJ0.1 (by
    have : Jac f v = JP.map (eval v) := rfl
    rw [this, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero])
  have dT : TP.det ≠ 0 := fun h0 => hJ0.2 (by
    have : (Matrix.of fun s j => eval v (θ j s)) = (TP.map (eval v))ᵀ := rfl
    rw [this, det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero])
  have e2 : JP.det = (A.map φ).det * TP.det := by rw [e1, det_mul]
  have dA : (A.map φ).det ≠ 0 := fun h0 => dJ (by rw [e2, h0, zero_mul])
  have hJh : JP.det.IsHomogeneous (∑ i, (d i - 1)) := det_hom fun i s => (hf.hom i).pderiv
  have hTh : TP.det.IsHomogeneous (∑ i, (ds' i + 1)) := det_hom fun i s => hθ.hom i s
  have t0 : (A.map φ).det.totalDegree = 0 := by
    have h1 := congrArg totalDegree e2
    rw [totalDegree_mul_of_isDomain dA dT, hJh.totalDegree dJ, hTh.totalDegree dT, hsum] at h1
    omega
  obtain ⟨r, hr⟩ : ∃ r : ℂ, (A.map φ).det = C r := ⟨_, totalDegree_eq_zero_iff_eq_C.mp t0⟩
  have hr0 : r ≠ 0 := fun h0 => dA (by rw [hr, h0, C_0])
  have hB : BasicFields (cx W) f (fun i s => pderiv s (f i)) (fun i => d i - 2) := by
    refine ⟨fun i s => ?_, heq, fun F hF => ?_⟩
    · have := (hf.hom i).pderiv (i := s)
      rwa [show d i - 1 = d i - 2 + 1 by have := hd2 i; omega] at this
    · obtain ⟨b, hb⟩ := hθ.gen F hF
      refine ⟨(C r⁻¹ : MvPolynomial (Fin n) ℂ) • (b ᵥ* A.adjugate), fun s => ?_⟩
      have h1 : (A.adjugate.map φ) * JP = (C r : MvPolynomial (Fin n) ℂ) • TP := by
        have h0 : A.adjugate.map φ = (A.map φ).adjugate := AlgHom.map_adjugate φ A
        rw [e1, ← mul_assoc, h0, adjugate_mul, hr, smul_mul_assoc, one_mul]
      have h2 : F = (fun j => φ (b j)) ᵥ* TP := funext fun s => hb s
      have h3 : F = ((C r⁻¹ : MvPolynomial (Fin n) ℂ) • ((fun j => φ (b j)) ᵥ* (A.adjugate.map φ))) ᵥ* JP := by
        rw [smul_vecMul, vecMul_vecMul, h1, vecMul_smul, smul_smul, ← C_mul, inv_mul_cancel₀ hr0, C_1, one_smul, h2]
      have h4 := congrFun h3 s
      rw [h4]
      change ∑ i : Fin n, ((C r⁻¹ : MvPolynomial (Fin n) ℂ) • ((fun j => φ (b j)) ᵥ* (A.adjugate.map φ))) i * JP i s = _
      refine Finset.sum_congr rfl fun i _ => ?_
      change _ * pderiv s (f i) = φ _ * _
      congr 1
      have h5 : φ (C r⁻¹) = C r⁻¹ := (aeval_C _ _).trans rfl
      change (C r⁻¹ : MvPolynomial (Fin n) ℂ) * ∑ k : Fin n, φ (b k) * φ (A.adjugate k i) = φ ((C r⁻¹ : MvPolynomial (Fin n) ℂ) * ∑ k : Fin n, b k * A.adjugate k i)
      rw [map_mul, h5, map_sum]
      simp only [map_mul]
  have hcod : ∀ ds, IsCodegrees (cx W) ds → ∃ σ : Equiv.Perm (Fin n), ∀ i, ds i = d (σ i) - 2 := by
    rintro ds ⟨f1, d1, θ1, hf1, hθ1⟩
    exact codegrees_unique hfin hf hf1 hB hθ1
  let D0 : NCL.CRG.PDat (Fin n) (cx W) := { ρ := (Units.coeHom (Matrix (Fin n) (Fin n) ℂ)).comp (cx W).subtype, c := 1, p := f, q := θ, gen := fun p hp => hf.gen p hp, qgen := fun F hF => hθ.gen F hF }
  refine ⟨hB, hd2, fun b hb => ?_, hcod, fun hm => ?_⟩
  · have h1 : (fun i => φ (b i)) ᵥ* JP = 0 := funext fun s => hb s
    have h2 := Matrix.eq_zero_of_vecMul_eq_zero dJ h1
    exact funext fun i => D0.aeval_inj ((congrFun h2 i).trans (map_zero _).symm)
  · obtain ⟨σ, hσ⟩ := hcod ds' ⟨f', d', θ, hf', hθ'⟩
    -- `h - d (σ1 j) = d (σ j) - 2`
    have h1 : ∀ j, d (σ j) + d (σ1 j) = h + 2 := fun j => by
      have := hD j; have := hσ j; have := hσ1 j; have := hd2 (σ j); omega
    have h2 : ∀ j, d (σ j) = h + 2 - d (σ1 j) := fun j => by have := h1 j; omega
    let g : Fin n → ℕ := fun j => d (σ j)
    have h3 : Monotone (g ∘ σ.symm) := fun i j hij => by simpa [g] using hm hij
    have h4 : Monotone (g ∘ (Fin.revPerm.trans σ1.symm)) := fun i j hij => by
      simp only [g, Function.comp, Equiv.trans_apply, h2, Equiv.apply_symm_apply, Fin.revPerm_apply]
      have := hm (Fin.rev_le_rev.mpr hij)
      omega
    have h5 := Tuple.unique_monotone h3 h4
    intro i
    have h6 := congrFun h5 i
    simp only [g, Function.comp, Equiv.trans_apply, Equiv.apply_symm_apply, Fin.revPerm_apply] at h6
    have h7 := h1 (σ1.symm (Fin.rev i))
    rw [Equiv.apply_symm_apply, ← h6] at h7
    have := hd2 i; have := hd2 (Fin.rev i)
    omega

/-- the matrix of the pencil for the fields `ξ_j = grad f_(n+1-j)` is the Gram matrix of the gradients, up to the order of the columns, and `M_1` is its derivative in the direction `e_n` -/
theorem pencil_gram {f : Fin n → MvPolynomial (Fin n) ℂ} {last : Fin n} {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}
    (hM : Printed.IsPencil f (fun j s => pderiv s (f (Fin.rev j))) last M0 M1) :
    (∀ x i j, (M0 i j + X last * M1 i j).eval (Printed.Pm f x) = (fun s => eval x (pderiv s (f i))) ⬝ᵥ fun s => eval x (pderiv s (f (Fin.rev j)))) ∧
    ∀ i j, pderiv last (M0 i j + X last * M1 i j) = M1 i j := by
  classical
  have h0 : ∀ p : MvPolynomial (Fin n) ℂ, Printed.NoLast last p → pderiv last p = 0 := fun p hp => MvPolynomial.funext fun x => by
    have h1 : HasFDerivAt (fun x => eval x p) (∑ s, NCL.Dat.grad p x s • (ContinuousLinearMap.proj s : (Fin n → ℂ) →L[ℂ] ℂ)) (x + (0 : ℂ) • Printed.en last) := by
      rw [zero_smul, add_zero]; exact (NCL.hasStrictFDerivAt_eval p x).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℂ => x + t • Printed.en last) (Printed.en last) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Printed.en last)).const_add x
    have h3 := h1.comp_hasDerivAt (0 : ℂ) h2
    have h4 : ((fun x => eval x p) ∘ fun t : ℂ => x + t • Printed.en last) = fun _ => eval x p := funext fun t => hp x t
    rw [h4] at h3
    have h5 := h3.unique (hasDerivAt_const (0 : ℂ) (eval x p))
    rw [map_zero, ← h5]
    simp [Printed.en, NCL.Dat.grad, Pi.single_apply]
  refine ⟨fun x i j => ?_, fun i j => ?_⟩
  · have h1 := congrFun (congrFun (hM.eq x) i) j
    have h2 : (Printed.evm M0 (Printed.Pm f x) + Printed.Pm f x last • Printed.evm M1 (Printed.Pm f x)) i j = (M0 i j + X last * M1 i j).eval (Printed.Pm f x) := by
      simp [Printed.evm]
    rw [← h2, ← h1]; rfl
  · rw [map_add, Derivation.leibniz, h0 _ (hM.free0 i j), h0 _ (hM.free1 i j), pderiv_X_self]; simp

end StrongParking.TextGradients
