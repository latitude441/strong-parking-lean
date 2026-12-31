/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Strong.MonomialGroups

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Proposition 12.5 of the paper The Strong Parking Conjecture for reflection groups.

Setting. D is a datum of a finite group W of n x n matrices: basic invariants p_1, ..., p_n of degrees d_j with d_n = h and d_j < h for j < n, the quotient map pi = (p_1, ..., p_n), basic equivariant fields of degrees h + 1 - d_j as the columns of a matrix F(x), the last field being x itself, and an element with an eigenvector with trivial stabilizer for exp(2 pi i/h). U(z) is the matrix of polynomials with J(x)*F(x) = B(pi(x)) and B(z) = eta(z)*U(z), where J is the Jacobian matrix of pi and eta(z) = B(z+e_n) - B(z) is invertible. For every z the matrix U(z) is diagonalizable, F(x)*e_n = x, the kernel of F(x) is the kernel of U(pi(x)), and the image of F(x) is the space V^(W_x) of the vectors fixed by the stabilizer of x. Every eigenvalue of U(z) has a component of e_n that is not 0. Th_k(x) = F(x)*U(pi(x))^k*e_n is an equivariant map with homogeneous coordinates of degree k*h+1.

The map. Let S(x) = trace U(pi(x)); it is an invariant of degree h. For natural numbers m and k put T(x) = k*S(x)*Th_(k-1)(x) - m*(k-1)*Th_k(x). So T(x) = F(x)*Q(x)*e_n with Q = k*S*U^(k-1) - m*(k-1)*U^k, U = U(pi(x)).

fuT_hom. For t not 0 the matrix U(pi(t*x)) is conjugate to t^h*U(pi(x)), so S is homogeneous of degree h. Both terms of T have degree h + (k-1)*h + 1 = k*h + 1.
fuT_act. pi and S are invariant and F(w x) = w*F(x).

fuT_zero. Let k >= 2, let k not divide m, and let T(x) = 0. As F(x) and U have the same kernel, U*Q*e_n = 0. Compare the components in the eigenspaces of U: for each eigenvalue u, u*(k*S*u^(k-1) - m*(k-1)*u^k) = 0, so u = 0 or k*S = m*(k-1)*u. Suppose that S is not 0. Then all eigenvalues that are not 0 are equal to k*S/(m*(k-1)). If there are q of them, counted with multiplicity, then S = q*k*S/(m*(k-1)), so m*(k-1) = q*k. As k and k-1 are coprime, k divides m, a contradiction. So S = 0, and all eigenvalues are 0. As U is diagonalizable, U = 0, and x = F(x)*e_n = 0.

exists_spec. For 0 <= m <= n there is a point z such that U(pi(z))^2 = U(pi(z)), with trace m, and dim V^(W_z) = m. The element c is a product of n reflections. Let w be the product of the first m of them. By subadditivity the codimensions of the fixed spaces of w and of w^-1*c are m and n - m. By the existence theorem for points with a given label (B_exists for one cut) there is z such that all eigenvalues of U(pi(z)) are 0 or 1 and Fix(w^-1*c) = V^(W_z). So the dimension is m. The rank of U(pi(z)) is dim V^(W_z), and the trace of an idempotent is its rank.

fuT_mult. Let k >= 2 and 2 <= m <= n. Take z as above, and t with (t^h)^k = 1/m; put c = t^h, x = t*z and U = U(pi(x)). Then U^2 = c*U, S(x) = c*m, dim V^(W_x) = m, and Q = (k*c*m*c^(k-2) - m*(k-1)*c^(k-1))*U = m*c^(k-1)*U.
x is fixed: put y = e_n - Q*e_n. Then U*y = U*e_n - m*c^k*U*e_n = 0, so F(x)*y = 0, and T(x) = F(x)*Q*e_n = F(x)*e_n = x.
A fixed direction: as dim V^(W_x) = m >= 2, there is v in V^(W_x), v not 0, with dS(x)v = 0. Let a prime be the derivative at x in the direction v. The last column of F is x, so F'*e_n = v. The derivative of T is F'*Q*e_n + F*Q'*e_n = v - F'*y + F*Q'*e_n. It remains to show F*Q'*e_n = F'*y. The derivative of the identity J*F = eta*U (composed with pi), applied to y, gives J*F'*y = eta*A*y with A = U', since F*y = 0 and U*y = 0. The vector F'*y is in V^(W_x) (dv_Tm_fixed), so it is F*b for some b. Then eta*A*y = J*F*b = eta*U*b, so A*y = U*b. From U^2 = c*U and S' = 0 a calculation with the derivatives of the powers of U gives U*Q'*e_n = A*y. So U*(Q'*e_n - b) = 0, F*(Q'*e_n - b) = 0, and F*Q'*e_n = F*b = F'*y. Hence dT(x)v = v.

fuss_notRed. For the group W of the statement a datum exists (exists_regular, exists_datum). Choose m = 2 if k >= 3, and m = 3 if k = 2 and n >= 3. Then 2 <= m <= n and k does not divide m. By the four statements T is a system of degree k*h+1, and at the fixed point x of fuT_mult the differential has the eigenvalue 1. So T is not reduced.

=== STATEMENTS
* fuT_hom : For a datum D of a finite group W, every k >= 1, every natural number m and every coordinate i: the polynomial T_i, where T(x) = k*S(x)*Th_(k-1)(x) - m*(k-1)*Th_k(x), is homogeneous of degree k*h + 1. Here S(x) = trace U(pi(x)) and Th_k(x) = F(x)*U(pi(x))^k*e_n.
  Reader verdict: FAITHFUL
* fuT_act : For a datum D of W, all natural numbers m, k, every w in W and every x in C^n: T(w x) = w T(x), for the same map T (with k-1 read as 0 for k = 0).
  Reader verdict: FAITHFUL
* fuT_zero : For a datum D of W, k >= 2 and a natural number m that is not divisible by k: if T(x) = 0 for the same map T, then x = 0.
  Reader verdict: FAITHFUL
* fuT_mult : For a datum D of W on C^n, k >= 2 and 2 <= m <= n: there are x in C^n with T(x) = x and v in C^n, v not 0, such that the derivative of T at x in the direction v is v. (Here k may divide m.)
  Reader verdict: FAITHFUL
* fuss_notRed : Let W be a finite irreducible subgroup of GL_n(C), W not 1, with basic invariants of degrees d_i and a basis of the equivariant polynomial fields of codegrees d*_i such that d_i + d*_i = h for all i. Let k >= 2 and n >= 2, and let k >= 3 or n >= 3. Then there is a W-equivariant map T: C^n -> C^n with homogeneous polynomial coordinates of degree k*h+1 and the only zero 0 that is not reduced: at some fixed point x of T the differential dT(x) has the eigenvalue 1. (The case n = k = 2 is excluded; the statement says nothing about it.)
  Reader verdict: FAITHFUL
-/

/-! # A system that is not reduced for every group and k at least two

-/

set_option linter.unusedSectionVars false

open MvPolynomial Matrix Module

namespace NONREAL

open ComplexParking (mat IsFinIrr IsCRG IsDuality IsDegrees IsEquiv VT IsRegFor)

open PARKDEGEN (EqMaps IsSystem RedSys)

open NCL NCL.CRG

section abstractD

variable {σ : Type} [Fintype σ] [DecidableEq σ] {W : Type} [Group W] [Fintype W] (D : CDat σ W)

theorem matext {A B : Matrix σ σ (MvPolynomial σ ℂ)} (h : ∀ x, ev x A = ev x B) : A = B := by
  ext1 i j; exact pext fun x => congrFun (congrFun (h x) i) j

/-- the trace of `U`: the sum of the roots, an invariant of degree `h` -/
noncomputable def Sp : MvPolynomial σ ℂ := (D.cp D.Up).trace

theorem Sp_eval (x : σ → ℂ) : eval x (Sp D) = (D.U (D.P x)).trace := by
  rw [← D.ev_Up, ← D.ev_cp, Sp, Matrix.trace, map_sum]; rfl

/-- the map `k s Θ_{k-1} - m (k-1) Θ_k` -/
noncomputable def fuT (m k : ℕ) (i : σ) : MvPolynomial σ ℂ := C (k : ℂ) * Sp D * D.Tp (k - 1) i - C ((m : ℂ) * (k - 1 : ℕ)) * D.Tp k i

noncomputable def Qm (m k : ℕ) (x : σ → ℂ) : Matrix σ σ ℂ :=
  ((k : ℂ) * (D.U (D.P x)).trace) • D.U (D.P x) ^ (k - 1) - ((m : ℂ) * (k - 1 : ℕ)) • D.U (D.P x) ^ k

theorem fuT_eval (m k : ℕ) (x : σ → ℂ) : (fun i => eval x (fuT D m k i)) = D.Tm x *ᵥ (Qm D m k x *ᵥ D.e) := by
  have h1 := D.Th_eq (k - 1) x
  have h2 := D.Th_eq k x
  rw [Qm, sub_mulVec, smul_mulVec, smul_mulVec, mulVec_sub, mulVec_smul, mulVec_smul, ← h1, ← h2]
  funext i
  simp only [fuT, map_sub, map_mul, eval_C, Sp_eval, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; rfl

theorem trace_sc (x : σ → ℂ) {t : ℂ} (ht : t ≠ 0) : ∃ Δ : Matrix σ σ ℂ, IsUnit Δ.det ∧ Δ * D.U (D.P (t • x)) = t ^ D.h • (D.U (D.P x) * Δ) := by
  refine ⟨_, ?_, by rw [D.P_smul]; exact D.U_sc (D.P x) ht⟩
  rw [det_diagonal]; exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ ht)

theorem conj_trace {Δ A B : Matrix σ σ ℂ} (hΔ : IsUnit Δ.det) (h : Δ * A = B * Δ) : A.trace = B.trace := by
  have h1 : A = Δ⁻¹ * (B * Δ) := by rw [← h, ← mul_assoc, nonsing_inv_mul _ hΔ, one_mul]
  rw [h1, Matrix.trace_mul_comm, mul_assoc, mul_nonsing_inv _ hΔ, mul_one]

theorem U_trace_smul (x : σ → ℂ) {t : ℂ} (ht : t ≠ 0) : (D.U (D.P (t • x))).trace = t ^ D.h * (D.U (D.P x)).trace := by
  obtain ⟨Δ, h1, h2⟩ := trace_sc D x ht
  rw [conj_trace (B := t ^ D.h • D.U (D.P x)) h1 (by rw [h2, smul_mul_assoc]), trace_smul, smul_eq_mul]

theorem fuT_hom {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (i : σ) : (fuT D m k i).IsHomogeneous (k * D.h + 1) := by
  have h1 : (Sp D).IsHomogeneous D.h := hom_of_eval fun x => by rw [Sp_eval, Sp_eval, U_trace_smul D x two_ne_zero]
  have h2 := ((isHomogeneous_C σ (k : ℂ)).mul h1).mul (D.Tp_hom (k - 1) i)
  have h3 := (isHomogeneous_C σ ((m : ℂ) * (k - 1 : ℕ))).mul (D.Tp_hom k i)
  have e : 0 + D.h + ((k - 1) * D.h + 1) = k * D.h + 1 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  rw [e] at h2; rw [zero_add] at h3
  exact h2.sub h3

theorem fuT_act (m k : ℕ) (w : W) (x : σ → ℂ) : (fun i => eval (D.act w x) (fuT D m k i)) = D.act w (fun i => eval x (fuT D m k i)) := by
  rw [fuT_eval, fuT_eval, Qm, Qm, D.P_act, D.Tm_act, ← mulVec_mulVec]; rfl

/-- a zero of the map is `0` -/
theorem fuT_zero {m k : ℕ} (hk : 2 ≤ k) (hmk : ¬ k ∣ m) (x : σ → ℂ) (h : (fun i => eval x (fuT D m k i)) = 0) : x = 0 := by
  set U := D.U (D.P x) with hU
  set S := U.trace with hS
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hk1 : ((k - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : k - 1 ≠ 0)
  have hm0 : (m : ℂ) ≠ 0 := by
    have : m ≠ 0 := fun h => hmk (h ▸ dvd_zero k)
    exact_mod_cast this
  -- the roots
  have hr : ∀ s, D.K (D.P x) s ≠ ⊥ → s = 0 ∨ (k : ℂ) * S = (m : ℂ) * (k - 1 : ℕ) * s := by
    obtain ⟨T, κ, h1, h2, h3⟩ := D.exists_kap (D.P x)
    have h4 := D.Bx x _ ((fuT_eval D m k x).symm.trans h)
    have h5 : ∀ s ∈ T, U *ᵥ (Qm D m k x *ᵥ κ s) = (((k : ℂ) * S) * s ^ (k - 1) - ((m : ℂ) * (k - 1 : ℕ)) * s ^ k) • (s • κ s) := fun s hs => by
      have e1 := (D.mem_K).mp (h1 s hs)
      rw [Qm, sub_mulVec, smul_mulVec, smul_mulVec, D.K_pow (h1 s hs), D.K_pow (h1 s hs), smul_smul, smul_smul, ← sub_smul, mulVec_smul, e1]
    rw [← h3, mulVec_sum, mulVec_sum] at h4
    have h6 := D.K_sum_zero (v := fun s => U *ᵥ (Qm D m k x *ᵥ κ s)) (fun s hs => by
      rw [h5 s hs]; exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (h1 s hs))) h4
    intro s hs
    have h7 := h6 s (h2 s hs)
    simp only [h5 s (h2 s hs), smul_smul] at h7
    have h8 := (smul_eq_zero.mp h7).resolve_right (D.kap_ne h1 h3 (h2 s hs) hs)
    by_cases h0 : s = 0
    · exact Or.inl h0
    · right
      have h9 : s ^ (k - 1) * ((k : ℂ) * S - (m : ℂ) * (k - 1 : ℕ) * s) = 0 := by
        have e : s ^ k = s ^ (k - 1) * s := by rw [← pow_succ]; congr 1; omega
        rw [e] at h8
        have h10 := (mul_eq_zero.mp h8).resolve_right h0
        linear_combination h10
      exact sub_eq_zero.mp ((mul_eq_zero.mp h9).resolve_left (pow_ne_zero _ h0))
  obtain ⟨C, μ, hC, hd⟩ := D.eigC (D.P x)
  have hμ : ∀ i, μ i = 0 ∨ (k : ℂ) * S = (m : ℂ) * (k - 1 : ℕ) * μ i := fun i => hr _ fun hb => by
    have h1 := D.eig_col hd i
    rw [hb, Submodule.mem_bot] at h1
    have h2 : C.det = 0 := det_eq_zero_of_column_eq_zero i fun j => congrFun h1 j
    exact not_isUnit_zero (h2 ▸ hC)
  have hUC : U = C * diagonal μ * C⁻¹ := by rw [← hd, mul_assoc, mul_nonsing_inv _ hC, mul_one]
  have hSs : S = ∑ i, μ i := by
    rw [hS, hUC, Matrix.trace_mul_comm, ← mul_assoc, nonsing_inv_mul _ hC, one_mul, trace_diagonal]
  have hS0 : S = 0 := by
    by_contra hS0
    let p := (Finset.univ.filter fun i => μ i ≠ 0).card
    have h1 : (m : ℂ) * (k - 1 : ℕ) * S = p * (k * S) := by
      conv_lhs => rw [hSs]
      rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => μ i ≠ 0)]
      rw [Finset.sum_congr rfl fun i hi => ((hμ i).resolve_left (Finset.mem_filter.mp hi).2).symm, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_eq_zero fun i hi => by rw [not_not.mp (Finset.mem_filter.mp hi).2, mul_zero], add_zero]
    have h2 : ((m * (k - 1) : ℕ) : ℂ) = ((p * k : ℕ) : ℂ) := by
      push_cast; exact mul_right_cancel₀ hS0 (by linear_combination h1)
    have h3 : m * (k - 1) = p * k := by exact_mod_cast h2
    have h4 : Nat.Coprime k (k - 1) := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp
    exact hmk (h4.dvd_of_dvd_mul_right ⟨p, by rw [h3, mul_comm]⟩)
  have hμ0 : μ = 0 := funext fun i => (hμ i).elim id fun h1 => by
    rw [hS0, mul_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (mul_ne_zero hm0 hk1)
  have hU0 : U = 0 := by rw [hUC, hμ0]; simp
  rw [← D.Tm_e x]
  refine (D.ker_B x _).mp ?_
  rw [← D.eta_U, ← hU, hU0, mul_zero, zero_mulVec]

/-- `m` equal roots `1` and `n - m` roots `0` -/
theorem exists_spec {m : ℕ} (hm : m ≤ Fintype.card σ) : ∃ z : σ → ℂ, D.U (D.P z) * D.U (D.P z) = D.U (D.P z) ∧ (D.U (D.P z)).trace = m ∧
    finrank ℂ (D.Fx z) = m := by
  obtain ⟨l, h1, h2, h3⟩ := CDat.rank_len (D := D) bgSplit (w := D.c) (by rw [inv_mul_cancel, D.cod_one, D.cod_c, add_zero])
  rw [D.cod_c] at h2
  have hs : ∀ l' : List W, (∀ x ∈ l', D.cod x = 1) → (l'.map D.cod).sum = l'.length := fun l' h => by
    rw [List.map_congr_left (g := fun _ => 1) h]; simp
  set w := (l.take m).prod with hw
  have h4 : w * (l.drop m).prod = D.c := by rw [hw, List.prod_take_mul_prod_drop, h3]
  have h5 : w⁻¹ * D.c = (l.drop m).prod := by rw [← h4, inv_mul_cancel_left]
  have h6 := (D.cod_list (l.take m)).trans_eq (hs _ fun x hx => h1 x (List.mem_of_mem_take hx))
  have h7 := (D.cod_list (l.drop m)).trans_eq (hs _ fun x hx => h1 x (List.mem_of_mem_drop hx))
  rw [List.length_take, h2, min_eq_left hm, ← hw] at h6
  rw [List.length_drop, h2, ← h5] at h7
  have h8 := D.cod_mul w (w⁻¹ * D.c)
  rw [mul_inv_cancel_left, D.cod_c] at h8
  have hL : D.Len (fun _ : Fin 1 => w) := by
    have e : Rp.rp (fun _ : Fin 1 => w) = w := by simp [Rp.rp]
    rw [Rp.Len, e, Fin.sum_univ_one]; omega
  obtain ⟨z, hz⟩ := CDat.B_exists bgSplit le_rfl hL
  obtain ⟨-, a2, a3, -⟩ := CDat.B_fix le_rfl hz
  have e : Rp.rp (fun _ : Fin 1 => w) = w := by simp [Rp.rp]
  rw [e] at a2
  have hF : finrank ℂ (D.Fx z) = m := by
    rw [← a2]
    have h9 := D.fix_le (w⁻¹ * D.c)
    have h10 : D.cod (w⁻¹ * D.c) = Fintype.card σ - finrank ℂ (D.fixS (w⁻¹ * D.c)) := rfl
    omega
  have hid : D.U (D.P z) * D.U (D.P z) = D.U (D.P z) := by
    obtain ⟨C, μ, hC, hd⟩ := D.eigC (D.P z)
    have hfix := (D.Th_fix 1 z).mp (D.Th_of_Rts a3)
    have hμ : ∀ i, μ i * μ i = μ i := fun i => by
      have := hfix (μ i) fun hb => by
        have h1 := D.eig_col hd i
        rw [hb, Submodule.mem_bot] at h1
        have h2 : C.det = 0 := det_eq_zero_of_column_eq_zero i fun j => congrFun h1 j
        exact not_isUnit_zero (h2 ▸ hC)
      linear_combination this
    have hUC : D.U (D.P z) = C * diagonal μ * C⁻¹ := by rw [← hd, mul_assoc, mul_nonsing_inv _ hC, mul_one]
    have h9 : diagonal μ * diagonal μ = diagonal μ := by rw [diagonal_mul_diagonal]; exact congrArg diagonal (funext hμ)
    rw [hUC]
    calc C * diagonal μ * C⁻¹ * (C * diagonal μ * C⁻¹) = C * diagonal μ * (C⁻¹ * C) * diagonal μ * C⁻¹ := by simp only [mul_assoc]
      _ = C * (diagonal μ * diagonal μ) * C⁻¹ := by rw [nonsing_inv_mul _ hC, mul_one, mul_assoc C]
      _ = _ := by rw [h9]
  refine ⟨z, hid, ?_, hF⟩
  set f := (D.U (D.P z)).mulVecLin with hf
  have hp : LinearMap.IsProj (LinearMap.range f) f := ⟨fun x => ⟨x, rfl⟩, by
    rintro _ ⟨x, rfl⟩
    change D.U (D.P z) *ᵥ (D.U (D.P z) *ᵥ x) = D.U (D.P z) *ᵥ x
    rw [mulVec_mulVec, hid]⟩
  have h1 := hp.trace
  have h2 : LinearMap.trace ℂ (σ → ℂ) f = (D.U (D.P z)).trace := Matrix.trace_toLin'_eq _
  rw [h2] at h1
  rw [h1]
  have h3 := LinearMap.finrank_range_add_finrank_ker f
  have h4 : LinearMap.ker f = D.K (D.P z) 0 := by
    ext a; rw [D.mem_K, zero_smul]; rfl
  have h5 := D.K_finrank (z := D.P z) (y := z) (s := 0) (by rw [zero_smul, sub_zero])
  rw [h4, h5, hF, finrank_fintype_fun_eq_card] at h3
  have : finrank ℂ (LinearMap.range f) = m := by omega
  rw [this]

theorem Fx_smul (z : σ → ℂ) {t : ℂ} (ht : t ≠ 0) : D.Fx (t • z) = D.Fx z := by
  ext u
  refine ⟨fun h w hw => h w (by rw [map_smul, hw]), fun h w hw => h w ?_⟩
  rw [map_smul] at hw; exact smul_right_injective _ ht hw

/-- the first order term of a power of a matrix with `U² = c U` -/
theorem dpow_two {U A : Matrix σ σ ℂ} {c : ℂ} (h : U * U = c • U) (j : ℕ) :
    c • (U * dpow U A (j + 1)) = c ^ j • ((j : ℂ) • (U * A * U) + c • (U * A)) := by
  have hp : ∀ j : ℕ, U * U ^ j = c ^ j • U := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, h, smul_smul, pow_succ]
  induction j with
  | zero => simp [dpow]
  | succ j ih =>
    rw [dpow, mul_add, ← mul_assoc, ← mul_assoc U (U ^ (j + 1)) A, hp, smul_add, ← smul_mul_assoc, ih]
    simp only [smul_mul_assoc, add_mul, smul_add, smul_smul]
    rw [mul_assoc (U * A) U U, h]
    simp only [mul_smul_comm, smul_smul]
    rw [← add_smul]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; ring

theorem dv_fsmul (x v : σ → ℂ) (f : MvPolynomial σ ℂ) (M : Matrix σ σ (MvPolynomial σ ℂ)) : dv x v (f • M) = de x v f • ev x M + eval x f • dv x v M := by
  ext a b; exact de_mul x v f (M a b)

theorem ev_fsmul (x : σ → ℂ) (f : MvPolynomial σ ℂ) (M : Matrix σ σ (MvPolynomial σ ℂ)) : ev x (f • M) = eval x f • ev x M := by
  ext a b; exact map_mul (eval x) f (M a b)

theorem ev_msub (x : σ → ℂ) (M N : Matrix σ σ (MvPolynomial σ ℂ)) : ev x (M - N) = ev x M - ev x N := map_sub _ _ _

/-- the matrix of polynomials of the map, for `k = j + 2` -/
noncomputable def Qp (m j : ℕ) : Matrix σ σ (MvPolynomial σ ℂ) :=
  (C ((j + 2 : ℕ) : ℂ) * Sp D) • (D.cp D.Up) ^ (j + 1) - (C ((m : ℂ) * (j + 1 : ℕ)) : MvPolynomial σ ℂ) • (D.cp D.Up) ^ (j + 2)

theorem Qp_ev (m j : ℕ) (y : σ → ℂ) : ev y (Qp D m j) = Qm D m (j + 2) y := by
  rw [Qp, ev_msub, ev_fsmul, ev_fsmul, ev_pow, ev_pow, D.ev_cp, D.ev_Up, map_mul, eval_C, eval_C, Sp_eval]; rfl

theorem Qp_field (m j : ℕ) (i : σ) : fuT D m (j + 2) i = (D.Tmp * Qp D m j) i D.last := pext fun y => by
  have h1 := congrFun (fuT_eval D m (j + 2) y) i
  have h3 : ev y (D.Tmp * Qp D m j) = D.Tm y * Qm D m (j + 2) y := by rw [ev_mul, D.ev_Tmp, Qp_ev]
  refine h1.trans ?_
  rw [mulVec_mulVec, ← h3, CDat.e, mulVec_single_one]; rfl

theorem Qp_dv (m j : ℕ) (x v : σ → ℂ) (hv : de x v (Sp D) = 0) :
    dv x v (Qp D m j) = (((j + 2 : ℕ) : ℂ) * (D.U (D.P x)).trace) • dpow (D.U (D.P x)) (dv x v (D.cp D.Up)) (j + 1) -
      ((m : ℂ) * (j + 1 : ℕ)) • dpow (D.U (D.P x)) (dv x v (D.cp D.Up)) (j + 2) := by
  rw [Qp, dv_sub, dv_fsmul, dv_fsmul, de_mul, de_C, de_C, hv, dv_pow, dv_pow, D.ev_cp, D.ev_Up, map_mul, eval_C, eval_C, Sp_eval]
  simp

/-- the map is not reduced at a point with `m ≥ 2` equal roots and `n - m` roots `0` -/
theorem fuT_mult {m k : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) (hmn : m ≤ Fintype.card σ) :
    ∃ x : σ → ℂ, (fun i => eval x (fuT D m k i)) = x ∧ ∃ v : σ → ℂ, v ≠ 0 ∧ ∀ i, de x v (fuT D m k i) = v i := by
  obtain ⟨z, z1, z2, z3⟩ := exists_spec D hmn
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq ((m : ℂ)⁻¹) (n := D.h * k) (Nat.mul_pos D.h_pos (by omega))
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_pow (Nat.mul_pos D.h_pos (by omega)).ne'] at ht
    exact inv_ne_zero hm0 ht.symm
  set c := t ^ D.h with hc
  have hc0 : c ≠ 0 := pow_ne_zero _ ht0
  have hck : (m : ℂ) * c ^ k = 1 := by rw [hc, ← pow_mul, ht, mul_inv_cancel₀ hm0]
  set x := t • z with hx
  set U := D.U (D.P x) with hU
  have hUU : U * U = c • U := by
    obtain ⟨Δ, h1, h2⟩ := trace_sc D z ht0
    have h3 : Δ * (U * U) = Δ * (c • U) := by
      rw [← mul_assoc, h2, smul_mul_assoc, mul_assoc, h2, mul_smul_comm, ← mul_assoc, z1, mul_smul_comm, h2]
    have := congrArg (Δ⁻¹ * ·) h3
    simpa only [← mul_assoc, nonsing_inv_mul _ h1, one_mul] using this
  have hS : U.trace = c * m := by rw [hU, hx, U_trace_smul D z ht0, z2]
  have hF : finrank ℂ (D.Fx x) = m := by rw [hx, Fx_smul D z ht0, z3]
  have hp : ∀ j : ℕ, U ^ (j + 1) = c ^ j • U := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ih, smul_mul_assoc, hUU, smul_smul, pow_succ]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have hk1 : j + 2 - 1 = j + 1 := rfl
  have hQ : Qm D m (j + 2) x = ((m : ℂ) * c ^ (j + 1)) • U := by
    rw [Qm, ← hU, hk1, hS, hp j, hp (j + 1), smul_smul, smul_smul, ← sub_smul]
    congr 1; push_cast; ring
  -- the vector `κ`, in the kernel of `U`
  set κ : σ → ℂ := D.e - ((m : ℂ) * c ^ (j + 1)) • (U *ᵥ D.e) with hκ
  have hck' : (m : ℂ) * c ^ (j + 1) * c = 1 := by rw [← hck]; ring
  have hUκ : U *ᵥ κ = 0 := by
    rw [hκ, mulVec_sub, mulVec_smul, mulVec_mulVec, hUU, smul_mulVec, smul_smul, hck', one_smul, sub_self]
  have hTκ : D.Tm x *ᵥ κ = 0 := (D.ker_B x κ).mp (by rw [← D.eta_U, ← mulVec_mulVec, ← hU, hUκ, mulVec_zero])
  have hfix : (fun i => eval x (fuT D m (j + 2) i)) = x := by
    rw [fuT_eval, hQ, smul_mulVec]
    have := hTκ
    rw [hκ, mulVec_sub, D.Tm_e, sub_eq_zero] at this
    exact this.symm
  refine ⟨x, hfix, ?_⟩
  -- a direction in the flat of `x` in which the trace does not move
  let φ : (σ → ℂ) →ₗ[ℂ] ℂ := ∑ i, (eval x (pderiv i (Sp D))) • LinearMap.proj i
  have hφ : ∀ v, φ v = de x v (Sp D) := fun v => by simp [φ, de, LinearMap.sum_apply]
  obtain ⟨⟨v, hvF⟩, hv1, hv2⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := φ.domRestrict (D.Fx x)) (by rw [hF, finrank_self]; omega))
  have hv0 : v ≠ 0 := fun h => hv2 (Subtype.ext h)
  have hvS : de x v (Sp D) = 0 := by rw [← hφ]; exact LinearMap.mem_ker.mp hv1
  refine ⟨v, hv0, ?_⟩
  set A := dv x v (D.cp D.Up) with hA
  -- the map minus the identity as a matrix of polynomials
  set Q := Qp D m j with hQd
  have hUp : ev x (D.cp D.Up) = U := by rw [D.ev_cp, D.ev_Up]
  have hQe : ev x Q = Qm D m (j + 2) x := Qp_ev D m j x
  have hTQ : ∀ i, fuT D m (j + 2) i = (D.Tmp * Q) i D.last := Qp_field D m j
  have hdT : (fun i => de x v (fuT D m (j + 2) i)) = dv x v D.Tmp *ᵥ (Qm D m (j + 2) x *ᵥ D.e) + D.Tm x *ᵥ (dv x v Q *ᵥ D.e) := by
    have h1 : dv x v (D.Tmp * Q) = dv x v D.Tmp * Qm D m (j + 2) x + D.Tm x * dv x v Q := by rw [dv_mul, hQe, D.ev_Tmp]
    rw [mulVec_mulVec, mulVec_mulVec, ← add_mulVec, ← h1, CDat.e, mulVec_single_one]
    funext i; rw [hTQ]; rfl
  have hTe : dv x v D.Tmp *ᵥ D.e = v := by
    rw [CDat.e, mulVec_single_one]; funext i
    change de x v (D.q D.last i) = v i
    rw [D.q_last]; exact NCL.de_X x v i
  -- the first order term of the pencil matrix on `κ`
  have hJ : D.J x *ᵥ (dv x v D.Tmp *ᵥ κ) = D.eta (D.P x) *ᵥ (A *ᵥ κ) := by
    have h1 : D.Jp * D.Tmp = D.cp D.etap * D.cp D.Up := matext fun y => by
      rw [ev_mul, ev_mul, D.ev_cp, D.ev_cp, D.ev_Up, D.ev_etap, D.ev_Jp, D.ev_Tmp, ← D.B_P, D.eta_U]
    have h2 := congrArg (fun M => dv x v M *ᵥ κ) h1
    simp only [dv_mul, add_mulVec, ← mulVec_mulVec, D.ev_Tmp, D.ev_Jp, hUp, hTκ, hUκ, mulVec_zero, zero_add, D.ev_cp, D.ev_etap] at h2
    exact h2
  have hw1 : dv x v D.Tmp *ᵥ κ ∈ D.Fx x := D.dv_Tm_fixed x v κ hvF
  obtain ⟨b, hb⟩ := D.field_span x _ hw1
  have hAκ : A *ᵥ κ = U *ᵥ b := by
    have h1 : D.eta (D.P x) *ᵥ (A *ᵥ κ - U *ᵥ b) = 0 := by
      rw [mulVec_sub, ← hJ, ← hb, mulVec_mulVec, ← D.B_P, mulVec_mulVec, D.eta_U, sub_self]
    exact sub_eq_zero.mp (D.eta_inj _ h1)
  have hUA : U *ᵥ (A *ᵥ κ) = c • (A *ᵥ κ) := by rw [hAκ, mulVec_mulVec, hUU, smul_mulVec]
  -- the first order term of `Q`
  have hdQ : U *ᵥ (dv x v Q *ᵥ D.e) = A *ᵥ κ := by
    have h1 : dv x v Q = (((j + 2 : ℕ) : ℂ) * (c * m)) • dpow U A (j + 1) - ((m : ℂ) * (j + 1 : ℕ)) • dpow U A (j + 2) := by
      rw [hQd, Qp_dv D m j x v hvS, hS]
    have h2 : c • (c • (U * dv x v Q)) = c • (((m : ℂ) * c ^ (j + 1)) • (c • (U * A) - U * A * U)) := by
      rw [h1, mul_sub, mul_smul_comm, mul_smul_comm, smul_sub, smul_comm c (((j + 2 : ℕ) : ℂ) * (c * m)), smul_comm c ((m : ℂ) * (j + 1 : ℕ)),
        dpow_two hUU j, dpow_two hUU (j + 1)]
      simp only [smul_add, smul_sub, smul_smul]
      rw [add_sub_add_comm, ← sub_smul, ← sub_smul, sub_eq_add_neg _ ((c * ((m : ℂ) * c ^ (j + 1))) • (U * A * U)), ← neg_smul, add_comm]
      congr 1 <;> congr 1 <;> push_cast <;> ring
    have h3 := smul_right_injective _ hc0 h2
    have h4 := congrArg (fun M => M *ᵥ D.e) h3
    have h5 : (c • (U * A) - U * A * U) *ᵥ D.e = c • (U *ᵥ (A *ᵥ κ)) := by
      have e1 : c • κ = c • D.e - U *ᵥ D.e := by
        rw [hκ, smul_sub, smul_smul, show c * ((m : ℂ) * c ^ (j + 1)) = 1 by rw [← hck']; ring, one_smul]
      rw [← mulVec_smul, ← mulVec_smul, e1, mulVec_sub, mulVec_sub, sub_mulVec, smul_mulVec, mulVec_smul, mulVec_smul]
      simp only [← mulVec_mulVec]
    simp only [smul_mulVec, h5, ← mulVec_mulVec, hUA, smul_smul] at h4
    have h6 : (m : ℂ) * c ^ (j + 1) * (c * c) = c := by linear_combination c * hck'
    rw [h6] at h4
    exact smul_right_injective _ hc0 h4
  -- the two terms cancel
  have hfin : D.Tm x *ᵥ (dv x v Q *ᵥ D.e) - dv x v D.Tmp *ᵥ κ = 0 := by
    have h1 : D.B (D.P x) *ᵥ (dv x v Q *ᵥ D.e - b) = 0 := by
      rw [← D.eta_U, ← mulVec_mulVec, ← hU, mulVec_sub, hdQ, hAκ, sub_self, mulVec_zero]
    have h2 := (D.ker_B x _).mp h1
    rwa [mulVec_sub, hb] at h2
  intro i
  refine (congrFun hdT i).trans ?_
  have h1 : Qm D m (j + 2) x *ᵥ D.e = D.e - κ := by rw [hQ, smul_mulVec, hκ, sub_sub_cancel]
  rw [h1, mulVec_sub, hTe, sub_eq_zero.mp hfin]
  simp

end abstractD

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {h : ℕ}

/-- **Higher degrees.** For every irreducible `W` of rank `n ≥ 2` with `d_i + d_i^* = h` and every `k ≥ 2` there is a system of the
degree `k h + 1` that is not reduced, except perhaps for `n = 2`, `k = 2`. -/
theorem fuss_notRed (hW : IsFinIrr W) (hD : IsDuality W h) {k : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) (hkn : 3 ≤ k ∨ 3 ≤ n) : NotRed W (k * h + 1) := by
  classical
  have := hW.finite
  have := Fintype.ofFinite W
  have hh := ComplexParking.duality_pos hW hD
  obtain ⟨c, hc⟩ := ComplexParking.exists_regular hW hD (Complex.isPrimitiveRoot_exp h hh.ne')
  obtain ⟨D, rfl, -, hR⟩ := ComplexParking.exists_datum hW hD hc
  obtain ⟨m, hm, hmn, hkm⟩ : ∃ m, 2 ≤ m ∧ m ≤ n ∧ ¬ k ∣ m := by
    by_cases h3 : 3 ≤ k
    · exact ⟨2, le_rfl, hn, fun h => by have := Nat.le_of_dvd two_pos h; omega⟩
    · exact ⟨3, by omega, by omega, by obtain rfl : k = 2 := by omega
                                       omega⟩
  have h1 : fuT D m k ∈ EqMaps W (k * D.h + 1) := ⟨fuT_hom D (by omega) m, fun w x => by
    have := fuT_act D m k w x
    rw [Rp.act_apply, Rp.act_apply, hR] at this; exact this⟩
  refine ⟨⟨_, h1⟩, ⟨h1, fun x hx => fuT_zero D hk hkm x (funext hx)⟩, fun h2 => ?_⟩
  obtain ⟨x, hx, v, hv, hdv⟩ := fuT_mult D hk hm (by rwa [Fintype.card_fin])
  exact hv (h2.2 x (fun i => congrFun hx i) v (funext hdv))

end NONREAL
