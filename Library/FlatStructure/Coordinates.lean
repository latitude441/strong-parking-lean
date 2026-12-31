/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FlatStructure.MetricMatrix

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The flat coordinates are coordinates

Notation. W is a finite irreducible reflection group on R^n, N the number of its reflections, h its Coxeter number, p_1, .., p_n basic invariants of the degrees d_1, .., d_n, p_n the one of degree h. J is the matrix of the gradients of the p_i, delta = det J, B the matrix of polynomials with J J^T = B(p), eta the derivative of B
along the last coordinate. For a reflection s let beta_s be a unit normal of its mirror and b_s(x) = beta_s . x. For x on no mirror, u * v = sum over s of 2 (beta_s . u)(beta_s . v)/b_s(x) beta_s. X = adj(J) e_n, and Xi = sum of X_s d/dx_s, so Xi(q(p)) = delta (dq/dy_n)(p). The weight of the coordinate y_i is d_i.

Let a^k be vectors of polynomials without y_n: a^k_j has the weight d_k - d_j, it is 1 for j = k and 0 for the other j with d_j = d_k, and Gamma a^k = ((d_k - 1)/h) eta a^k. Put T_k = d_k^(-1) times the sum of d_j a^k_j y_j.

## Hand proof

(1) a^k_j is 0 for d_j > d_k, and for d_j < d_k it contains only y_i with d_i < d_k. So T_k is y_k plus a polynomial in the y_i with d_i < d_k. By induction on the degree each y_k is a polynomial in the T_i (Tk_surj).
(2) A surjective endomorphism of a noetherian ring is injective: the kernels of its powers are an increasing chain (hopf). So y -> T is an automorphism (Tk_inj).
(3) E_const. Put E_ab = (a^a)^T eta a^b. By eta = Gamma + Gamma^T it is (c_a + c_b) E_ab, c_a = (d_a - 1)/h. The weight of E_ab is h (c_a + c_b - 1). If this is not 0, then E_ab = 0 = eta_ab(0). If it is 0, then E_ab is constant, and its value at 0 is eta_ab(0).

## Fidelity statement

Tk is T_k. The theorems are the steps above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
open MvPolynomial Matrix Module NCCount
open scoped RealInnerProductSpace
namespace FlatStructure
namespace Star
variable {n : ℕ}
theorem hopf {R : Type*} [CommRing R] [IsNoetherianRing R] (f : R →+* R) (hf : Function.Surjective f) : Function.Injective f := by
  have e : ∀ (k : ℕ) (x : R), (f ^ (k + 1)) x = f ((f ^ k) x) := fun k x => by rw [pow_succ']; rfl
  have hs : ∀ k : ℕ, Function.Surjective (f ^ k) := fun k => by
    induction k with
    | zero => rw [pow_zero]; exact fun x => ⟨x, rfl⟩
    | succ k ih => intro x; obtain ⟨y, hy⟩ := hf x; obtain ⟨z, hz⟩ := ih y; exact ⟨z, by rw [e, hz, hy]⟩
  let K : ℕ →o Ideal R := ⟨fun k => RingHom.ker (f ^ k), monotone_nat_of_le_succ fun k x hx => by
    rw [RingHom.mem_ker] at hx ⊢
    rw [e, hx, map_zero]⟩
  obtain ⟨m, hm⟩ := monotone_stabilizes_iff_noetherian.mpr ‹IsNoetherianRing R› K
  refine (injective_iff_map_eq_zero f).mpr fun x hx => ?_
  obtain ⟨y, hy⟩ := hs m x
  have h1 : y ∈ K (m + 1) := by
    change y ∈ RingHom.ker (f ^ (m + 1))
    rw [RingHom.mem_ker, e, hy, hx]
  have h2 : y ∈ K m := by rw [hm (m + 1) (Nat.le_succ m)]; exact h1
  change y ∈ RingHom.ker (f ^ m) at h2
  rw [RingHom.mem_ker] at h2
  rw [← hy, h2]
theorem mem_adj {q : MvPolynomial (Fin n) ℂ} {s : Set (Fin n)} (h : ∀ m, q.coeff m ≠ 0 → ∀ i, m i ≠ 0 → i ∈ s) :
    q ∈ Algebra.adjoin ℂ ((X : Fin n → MvPolynomial (Fin n) ℂ) '' s) := by
  have h1 : q ∈ supported ℂ s := by
    rw [mem_supported]
    intro i hi
    obtain ⟨m, hm, hi'⟩ := (mem_vars_iff_mem_support i).mp hi
    exact h m (mem_support_iff.mp hm) i (Finsupp.mem_support_iff.mp hi')
  exact h1
section
variable {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} [Fintype W] [Fintype (Refl W)] {D : NCL.Dat (Fin n) W}
theorem WH.eval_zero {q : MvPolynomial (Fin n) ℂ} {κ : ℂ} (h : WH D q κ) (hκ : κ ≠ 0) : eval 0 q = 0 := by
  have h1 : eval (0 : Fin n → ℂ) q = q.coeff 0 := by rw [MvPolynomial.eval_zero]; rfl
  rw [h1]
  by_contra h0
  have h2 := h.supp h0
  simp at h2
  exact hκ h2.symm
variable (D)
noncomputable def Tk (α : Fin n → Fin n → MvPolynomial (Fin n) ℂ) (k : Fin n) : MvPolynomial (Fin n) ℂ :=
  C ((D.d k : ℂ)⁻¹) * ∑ j, C (D.d j : ℂ) * α k j * X j
variable {α : Fin n → Fin n → MvPolynomial (Fin n) ℂ} (hw : ∀ k j, WH D (α k j) ((D.d k : ℂ) - D.d j))
  (h1 : ∀ k j, D.d j = D.d k → α k j = C (if j = k then 1 else 0)) (hfr : ∀ k j, pderiv D.last (α k j) = 0)
include hw h1 in
theorem X_mem (S : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)) (I : Set (Fin n)) (hI : ∀ c ∈ I, ∀ i, D.d i < D.d c → i ∈ I)
    (hS : ∀ c ∈ I, Tk D α c ∈ S) : ∀ c ∈ I, (X c : MvPolynomial (Fin n) ℂ) ∈ S := by
  have hC : ∀ r : ℂ, (C r : MvPolynomial (Fin n) ℂ) ∈ S := fun r => S.algebraMap_mem r
  have key : ∀ N c, c ∈ I → D.d c = N → (X c : MvPolynomial (Fin n) ℂ) ∈ S := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro c hc hN
      have hd0 : (D.d c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := D.d_ge c; omega)
      have h2 : ∀ j, j ≠ c → C (D.d j : ℂ) * α c j * X j ∈ S := fun j hj => by
        rcases lt_trichotomy (D.d j) (D.d c) with h3 | h3 | h3
        · have h4 : α c j ∈ S := by
            have h5 : α c j ∈ Algebra.adjoin ℂ ((X : Fin n → MvPolynomial (Fin n) ℂ) '' {i | D.d i < D.d c}) := mem_adj fun m hm i hi => by
              have h6 := (hw c j).supp hm
              have h7 : (∑ k, D.d k * m k) + D.d j = D.d c := by
                have : ((∑ k, D.d k * m k : ℕ) : ℂ) + D.d j = D.d c := by rw [h6]; ring
                exact_mod_cast this
              have h8 : D.d i * m i ≤ ∑ k, D.d k * m k := Finset.single_le_sum (f := fun k => D.d k * m k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              have h9 : D.d i ≤ D.d i * m i := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hi)
              have h10 := D.d_ge j
              change D.d i < D.d c
              omega
            refine Algebra.adjoin_le ?_ h5
            rintro _ ⟨i, hi, rfl⟩
            have hi' : D.d i < D.d c := hi
            exact ih (D.d i) (by omega) i (hI c hc i hi') rfl
          exact S.mul_mem (S.mul_mem (hC _) h4) (ih (D.d j) (by omega) j (hI c hc j h3) rfl)
        · rw [h1 c j h3, ite_eq_right hj, C_0, mul_zero, zero_mul]; exact S.zero_mem
        · have h4 : α c j = 0 := (hw c j).zero fun k hk => by
            have h5 : ((k + D.d j : ℕ) : ℂ) = D.d c := by push_cast; rw [hk]; ring
            have h6 : k + D.d j = D.d c := by exact_mod_cast h5
            omega
          rw [h4, mul_zero, zero_mul]; exact S.zero_mem
      have h3 : (X c : MvPolynomial (Fin n) ℂ) = Tk D α c - C ((D.d c : ℂ)⁻¹) * ∑ j ∈ Finset.univ.erase c, C (D.d j : ℂ) * α c j * X j := by
        have h4 : (C ((D.d c : ℂ)⁻¹) : MvPolynomial (Fin n) ℂ) * C (D.d c : ℂ) = 1 := by rw [← C_mul, inv_mul_cancel₀ hd0, C_1]
        rw [Tk, ← Finset.add_sum_erase _ _ (Finset.mem_univ c), h1 c c rfl, ite_eq_left rfl, C_1]
        linear_combination (-(X c)) * h4
      rw [h3]
      exact S.sub_mem (hS c hc) (S.mul_mem (hC _) (S.sum_mem fun j hj => h2 j (Finset.ne_of_mem_erase hj)))
  exact fun c hc => key _ c hc rfl
include hw h1 in
theorem Tk_surj : Function.Surjective (aeval (Tk D α) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ) := fun q => by
  have h2 : ∀ c, (X c : MvPolynomial (Fin n) ℂ) ∈ (aeval (Tk D α) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).range := fun c =>
    X_mem D hw h1 (aeval (Tk D α) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).range Set.univ (fun _ _ _ _ => Set.mem_univ _)
      (fun c _ => (AlgHom.mem_range _).mpr ⟨X c, aeval_X _ _⟩) c (Set.mem_univ c)
  have h3 : (⊤ : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)) ≤ (aeval (Tk D α) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).range := by
    rw [← adjoin_range_X]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨c, rfl⟩; exact h2 c
  exact h3 Algebra.mem_top
include hw h1 in
theorem Tk_inj : Function.Injective (aeval (Tk D α) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ) :=
  hopf (aeval (Tk D α) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom (Tk_surj D hw h1)
theorem Tk_p (α : Fin n → Fin n → MvPolynomial (Fin n) ℂ) (k : Fin n) :
    aeval D.p (Tk D α k) = C ((D.d k : ℂ)⁻¹) * ∑ t, X t * FF D (α k) t := by
  have hC : ∀ r : ℂ, aeval D.p (C r : MvPolynomial (Fin n) ℂ) = C r := fun r => by rw [aeval_C, algebraMap_eq]
  have hE : ∀ j, ∑ t, X t * pderiv t (D.p j) = C (D.d j : ℂ) * D.p j := fun j => by
    rw [← eux_apply]; exact HX.of_hom (D.hom j)
  rw [Tk, map_mul, hC, map_sum]
  congr 1
  simp only [FF, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, hC, aeval_X]
  calc C (D.d j : ℂ) * aeval D.p (α k j) * D.p j = aeval D.p (α k j) * (C (D.d j : ℂ) * D.p j) := by ring
    _ = _ := by rw [← hE j, Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
include hw in
theorem Tk_wh (k : Fin n) : WH D (Tk D α k) (D.d k : ℂ) := by
  refine WH.C_mul (WH.sum _ _ _ fun j _ => ?_) _
  exact (((hw k j).C_mul _).mul ((show WH D (X j) (D.d j : ℂ) from eul_X D j))).congr (by ring)
include h1 hfr in
theorem Tk_last : pderiv D.last (Tk D α D.last) = 1 := by
  have h2 : ∀ j, pderiv D.last (C (D.d j : ℂ) * α D.last j * X j) = if j = D.last then C (D.h : ℂ) else 0 := fun j => by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, der_C_mul, hfr, mul_zero, mul_zero, add_zero]
    split_ifs with hj
    · rw [hj, pderiv_X_self, h1 D.last D.last rfl, ite_eq_left rfl, C_1, D.d_last]; ring
    · rw [pderiv_X_of_ne hj, mul_zero]
  rw [Tk, der_C_mul, map_sum]
  simp only [h2, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← C_mul, D.d_last, inv_mul_cancel₀ (h_ne D), C_1]
variable {Γ : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (hΓ : ∀ i j, uu D i j = del D * aeval D.p (Γ i j))
  (hL : ∀ k i, Lam D Γ (α k) i = C (((D.d k : ℂ) - 1) / D.h) * ∑ j, D.etap i j * α k j)
theorem etap_symm (i j : Fin n) : D.etap i j = D.etap j i := NCL.pext fun z => by
  rw [eval_etap, eval_etap]; exact congrFun (congrFun (D.eta_symm z) j) i
include hw h1 hΓ hL hfr in
theorem E_const (a b : Fin n) : ∑ i, α a i * ∑ j, D.etap i j * α b j = C (D.eta 0 a b) := by
  have hh := h_ne D
  have hG : ∀ k i, ∑ j, Γ i j * α k j = C (((D.d k : ℂ) - 1) / D.h) * ∑ j, D.etap i j * α k j := fun k i => by
    rw [← hL k i, Lam_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [hfr, mul_zero, zero_add]
  have hs : ∑ i, α b i * ∑ j, D.etap i j * α a j = ∑ i, α a i * ∑ j, D.etap i j * α b j := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [etap_symm D j i]; ring
  have h2 : ∑ i, α a i * ∑ j, D.etap i j * α b j =
      C (((D.d b : ℂ) - 1) / D.h) * (∑ i, α a i * ∑ j, D.etap i j * α b j) + C (((D.d a : ℂ) - 1) / D.h) * (∑ i, α b i * ∑ j, D.etap i j * α a j) := by
    have h3 : ∑ i, α a i * ∑ j, D.etap i j * α b j = ∑ i, α a i * (∑ j, Γ i j * α b j) + ∑ j, α b j * (∑ i, Γ j i * α a i) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm (f := fun j i => α b j * (Γ j i * α a i)), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [← Gm_sym D hΓ i j]; ring
    have h4 : ∀ a b, ∑ i, α a i * (∑ j, Γ i j * α b j) = C (((D.d b : ℂ) - 1) / D.h) * ∑ i, α a i * ∑ j, D.etap i j * α b j := fun a b => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hG b i]; ring
    refine h3.trans ?_
    rw [h4 a b, h4 b a]
  rw [hs] at h2
  have hwt : WH D (∑ i, α a i * ∑ j, D.etap i j * α b j) ((D.d a : ℂ) + D.d b - (D.h + 2)) := WH.sum _ _ _ fun i _ =>
    ((hw a i).mul (WH.sum _ _ _ fun j _ => (((etap_WM D).wt i j).mul (hw b j)).congr (show _ = (D.d i : ℂ) + D.d b - (D.h + 2) by ring))).congr (by ring)
  by_cases hab : (D.d a : ℂ) + D.d b - (D.h + 2) = 0
  · have h3 := (hwt.congr hab).const (0 : Fin n → ℂ)
    rw [h3]
    congr 1
    have hα : ∀ k j, eval (0 : Fin n → ℂ) (α k j) = if j = k then 1 else 0 := fun k j => by
      by_cases hd : D.d j = D.d k
      · rw [h1 k j hd, eval_C]
      · have hne : j ≠ k := fun h => hd (by rw [h])
        rw [ite_eq_right hne]
        exact (hw k j).eval_zero (sub_ne_zero.mpr fun h => hd (by exact_mod_cast h.symm))
    rw [map_sum]
    simp only [map_mul, map_sum, hα, eval_etap, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · have h3 : (C (((D.d a : ℂ) + D.d b - (D.h + 2)) / D.h) : MvPolynomial (Fin n) ℂ) * (∑ i, α a i * ∑ j, D.etap i j * α b j) = 0 := by
      have h4 : ((D.d a : ℂ) + D.d b - (D.h + 2)) / D.h = ((D.d b : ℂ) - 1) / D.h + ((D.d a : ℂ) - 1) / D.h - 1 := by field_simp; ring
      rw [h4, C_sub, C_add, C_1]
      linear_combination -h2
    have h5 := (mul_eq_zero.mp h3).resolve_left (C_ne_zero.mpr (div_ne_zero hab hh))
    have h6 : D.eta 0 a b = 0 := by rw [← eval_etap]; exact ((etap_WM D).wt a b).eval_zero hab
    rw [h5, h6, C_0]
end
end Star
end FlatStructure
end
