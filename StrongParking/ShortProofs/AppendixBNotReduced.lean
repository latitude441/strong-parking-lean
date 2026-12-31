/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.ShortProofs.AppendixBDegreeThree
public import StrongParking.ShortProofs.AppendixBLinearSpaces
public import StrongParking.Statements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# A system that is not reduced

Printed source: the same appendix, its proposition: "Let n >= 3 and k >= 1. Then there is a system of (W,k) that is not reduced.", and the subsection "The end of the proof".

=== HAND PROOF
Take an end node, its vector v = x, the harmonic invariant F of the degree d and j with 1 <= j <= d - 2 and eps(G_j) not 0, as in the file on the end node; if j = 1, then F(v) is not 0.
For kh even put psi = 1. For kh odd, h is odd, so d = 3; put psi = F, so psi(v) and eps(psi) are not 0. Put 2a = kh + 2 - deg psi. By 2d <= h + 2 (two_second) a >= d in the
even case, and a >= 2 in the odd case. B is the space of the fields grad f + psi grad g with invariants f, g of the degrees kh + 2 and 2a. It holds p grad psi = grad(psi p) - psi grad p
(in_reverse). Put G = f_1^(a-d+j) G_j. Then Upsilon(psi grad G) is not 0. Let H be the kernel of Upsilon on B and suppose that H has no system.
B has a system by (4). Take the cone K and at a general point z of K the vector nu by (3), so Upsilon(T) = (nu, T(z)) for T in B.
(even_case) H consists of gradients. By (2) and Euler's formula each p of the degree 2a with eps(p) = 0 is 0 on K. For p = f_1^a this gives f_1 = 0 on K, so G = 0 on K, and so
all p of the degree 2a are 0 on K. If a - d + j >= 2, then grad G(z) = 0, a contradiction. So a = d and j = 1, and F(v) is not 0. F^2 is 0 on K, so F(z) = 0 and grad(F^2)(z) = 0; but
eps(F^2) = 2 F(v) eps(F) is not 0.
(odd_case) The formula for p grad psi reads p(z)(nu, grad psi(z)) = p(v) eps(psi). For p = f_1^a it gives f_1(z) not 0. With p = G it gives f_1(v)^a G = G(v) f_1^a at the general points
of K, so on K. psi grad(f_1^a) is in H and has a nonzero multiple of z as its value at z. So z is in B(z) and (nu, z) = 0. For d_i odd take grad(f_1^c f_i), for d_i even psi grad(f_1^c f_i), with
the c that gives the right degree; so grad f_i(z) is in B(z) for all i. So B(z) holds the smallest flat Y that contains z. For general z all elements of W that fix z fix K, so K lies
in Y. As dim K >= dim B(z) >= dim Y, K = Y (eq_flat). Replace nu by the sum nu' of its images under the stabilizer of z; nu' is in Y, and (nu', u) is a multiple of (nu, u), not by 0, for u in Y.
Differentiate the relation f_1(v)^a G = G(v) f_1^a on Y at z along nu' (de_flat): (nu, grad G(z)) is a multiple of (nu, z) = 0, a contradiction.
(not_reduced_of_line) So H has a system T. Its derivative at the fixed point on the line of v has the eigenvalue 1, so T is not reduced, by (R4).

=== FIDELITY
* not_reduced_three is the proposition of the print: for a finite irreducible reflection group W of R^n with n >= 3, a Coxeter element c of the order h and k = m + 1 there is a W-equivariant
polynomial map of C^n, homogeneous of the degree kh + 1, with only the zero 0, for which the ring C[x]/(T_1 - x_1, .., T_n - x_n) is not reduced.
* not_reduced_exists has exactly the type of `StrongParking.not_reduced_exists`; the last lines check this.
* in_grad, in_twist and in_reverse are the numbered line on B; value_ne is the numbered inequality for psi(y)(nu, grad G(y)).
* two_second is the inequality of (R1), second_degree_three the claim "if h is odd, then d = 3", not_reduced_of_line is (R4).
Differences:
- not_reduced_exists has the hypothesis that none of the three cases of the range theorem holds. For n >= 3 this is true. The hypothesis allows also n = 2 outside the range, which this
appendix does not treat; that case is the library theorem for k >= 2 (`fuss`).
- "Not reduced" is said of the ring of the fixed points; the print says that some fixed point is not simple. This is the same condition.
- The vector v and the invariant psi are not normalized: the factors f_1(v) and psi(v), which are not 0, stay in the formulas. f_1 is half of the squared length.
- The orthogonal projection of nu to Y is replaced by the sum over the stabilizer, which is the projection times the order of the stabilizer.
- The basic invariants, the regular eigenvector and the first system come from the uniform theorems of the library.
The proof has no case split on the type of W and uses no classification and no computation over types. No published theorem is a hypothesis. The axioms are
`propext`, `Classical.choice` and `Quot.sound`.

=== STATEMENTS
* second_degree_three : Lemma B.2, "let n >= 3; if h is odd, then d_2 = 3". D is a record of basic invariants of W with its Coxeter element c and the number h. The degree d_o is the least degree of the invariants other than the quadratic one, and it is at least 3. If h is odd, then d_o = 3.
  Hand proof: by `degree_three` of `AppendixBDegreeThree.lean` some degree d_i is 3. The quadratic invariant has the degree 2, so i is another index, and d_o <= d_i = 3. With d_o >= 3 this is d_o = 3.
  Reader: SAME (the reader saw the Lean statement without its comment and without the paper)
* not_reduced_exists : Proposition B.1 in the form of the theorem `StrongParking.not_reduced_exists` of `Statements.lean`. The two theorems have exactly the same type; the last line of this file checks it. So the
  reader's verdict for that theorem holds here, and this theorem had no reading of its own.
  Reader verdict: FAITHFUL (the verdict for `StrongParking.not_reduced_exists`)
* not_reduced_three : the case n >= 3, which is the printed proposition. `not_reduced_exists` uses it for n >= 3. The case n = 2 of `not_reduced_exists` is not a part of the appendix; it uses the library theorem
  `PARKRANGE.fuss`.
  Reader verdict: SAME as the printed Proposition B.1
-/

noncomputable section

open Module Matrix NCCount NCL MvPolynomial NRK2 PARKRANGE
open scoped RealInnerProductSpace

namespace AppendixB

variable {n : ℕ}

/-! ### Two facts on the zero set of a prime ideal -/

/-- an irreducible closed subset of a linear space `Y` with a dimension not less than `dim Y` is `Y` -/
theorem eq_flat {P : Ideal (Pol n)} (hP : P.IsPrime) (Y : Submodule ℂ (Fin n → ℂ)) (hK : ∀ z ∈ KK P, z ∈ Y)
    (hd : ((finrank ℂ Y : ℕ) : Cardinal) ≤ Algebra.trdeg ℂ (Pol n ⧸ P)) : ∀ z ∈ Y, z ∈ KK P := by
  classical
  let v := Module.finBasis ℂ Y
  have hv : LinearIndependent ℂ (fun i => (v i : Fin n → ℂ)) := v.linearIndependent.map' Y.subtype (Submodule.ker_subtype Y)
  obtain ⟨g, hg⟩ := exists_dual hv
  have hz : ∀ z ∈ Y, ∀ j, z j = ∑ i, g z i * (v i : Fin n → ℂ) j := by
    intro z hz j
    have h1 : z = ∑ i, v.repr ⟨z, hz⟩ i • (v i : Fin n → ℂ) := by
      have h0 := congrArg (Submodule.subtype Y) (v.sum_repr ⟨z, hz⟩)
      rw [map_sum] at h0
      exact h0.symm
    have h2 : ∀ i, g z i = v.repr ⟨z, hz⟩ i := fun i => by
      conv_lhs => rw [h1, map_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single i]
      · rw [map_smul, hg]; simp
      · intro k _ hk; rw [map_smul, hg]; simp [Ne.symm hk]
      · simp
    conv_lhs => rw [h1]
    simp [h2]
  let l : Fin (finrank ℂ Y) → Pol n := fun i => ∑ j, C (g (Pi.single j 1) i) * X j
  have hl : ∀ z i, eval z (l i) = g z i := fun z i => by
    rw [dual_apply]; simp only [l, map_sum, map_mul, eval_C, eval_X]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  let ξ : Fin (finrank ℂ Y) → Pol n ⧸ P := fun i => Ideal.Quotient.mk P (l i)
  let lam : Pol n →ₐ[ℂ] MvPolynomial (Fin (finrank ℂ Y)) ℂ := aeval fun j => ∑ i, C ((v i : Fin n → ℂ) j) * X i
  have hcomp : (aeval ξ).comp lam = Ideal.Quotient.mkₐ ℂ P := MvPolynomial.algHom_ext fun j => by
    rw [AlgHom.comp_apply, aeval_X, map_sum]
    have h1 : (∑ i, C ((v i : Fin n → ℂ) j) * l i) - X j ∈ P := mem_of_vanish hP fun z hzK => by
      rw [map_sub, map_sum, eval_X, sub_eq_zero, hz z (hK z hzK) j]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, eval_C, hl, mul_comm]
    have h2 := Ideal.Quotient.eq.mpr h1
    change _ = Ideal.Quotient.mk P (X j)
    rw [← h2, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_mul, aeval_C, aeval_X]; rfl
  have hsurj : Function.Surjective (aeval ξ : MvPolynomial (Fin (finrank ℂ Y)) ℂ →ₐ[ℂ] Pol n ⧸ P) := fun x => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨lam f, DFunLike.congr_fun hcomp f⟩
  have hprime := hP
  have : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range ξ)) (Pol n ⧸ P) := ⟨fun x => by
    have hx : x ∈ Algebra.adjoin ℂ (Set.range ξ) := by
      rw [Algebra.adjoin_range_eq_range_aeval]; exact hsurj x
    exact isAlgebraic_algebraMap (⟨x, hx⟩ : Algebra.adjoin ℂ (Set.range ξ))⟩
  have hbas := Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite (R := ℂ) (x := ξ) (by
    simpa using hd)
  intro z hzY f hf
  have h1 : aeval ξ (lam f) = 0 := (DFunLike.congr_fun hcomp f).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hf)
  have h2 : lam f = 0 := hbas.1 (h1.trans (map_zero _).symm)
  have h3 : eval (g z) (lam f) = eval z f := by
    have h4 : ((aeval (g z) : MvPolynomial (Fin (finrank ℂ Y)) ℂ →ₐ[ℂ] ℂ).comp lam) = aeval z := MvPolynomial.algHom_ext fun j => by
      rw [AlgHom.comp_apply, aeval_X, aeval_X, map_sum, hz z hzY j]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, aeval_C, aeval_X, mul_comm]; rfl
    have h5 := DFunLike.congr_fun h4 f
    simpa [AlgHom.comp_apply, coe_aeval_eq_eval] using h5
  rw [← h3, h2, map_zero]

/-- the derivative along a linear space of a polynomial that is `0` on it -/
theorem de_flat (Y : Submodule ℂ (Fin n → ℂ)) {f : Pol n} (hf : ∀ z ∈ Y, eval z f = 0) {z v : Fin n → ℂ} (hz : z ∈ Y) (hv : v ∈ Y) :
    de z v f = 0 := by
  let l : Pol n →ₐ[ℂ] Polynomial ℂ := aeval fun j => Polynomial.C (z j) + Polynomial.X * Polynomial.C (v j)
  have h1 : ∀ s : ℂ, ∀ f, Polynomial.eval s (l f) = eval (z + s • v) f := fun s f => by
    induction f using MvPolynomial.induction_on with
    | C a => simp [l]
    | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
    | mul_X p i hp => 
      rw [map_mul, Polynomial.eval_mul, hp, map_mul]
      simp only [l, aeval_X, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h2 : ∀ f, Polynomial.eval 0 (Polynomial.derivative (l f)) = de z v f := fun f => by
    induction f using MvPolynomial.induction_on with
    | C a => rw [de_C]; simp [l]
    | add p q hp hq => rw [map_add, Polynomial.derivative_add, Polynomial.eval_add, hp, hq, de_add]
    | mul_X p i hp =>
      rw [map_mul, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, hp, h1, h1, de_mul]
      have h3 : de z v (X i) = v i := by
        rw [de, Finset.sum_eq_single i]
        · simp
        · intro j _ hj; rw [pderiv_X_of_ne hj.symm]; simp
        · simp
      rw [h3]; simp [l]
  have h3 : l f = 0 := Polynomial.funext fun s => by
    rw [h1, Polynomial.eval_zero]; exact hf _ (Y.add_mem hz (Y.smul_mem s hv))
  rw [← h2, h3]; simp

theorem de_comb (z v : Fin n → ℂ) (a b : ℂ) (f g : Pol n) : de z v (C a * f - C b * g) = a * de z v f - b * de z v g := by
  rw [sub_eq_add_neg, ← neg_mul, ← map_neg C, de_add, de_mul, de_mul, de_C, de_C, eval_C, eval_C]; ring

/-! ### The linear form -/

/-- the linear form `Υ` -/
def ups (x u : Fin n → ℂ) : Fields n →ₗ[ℂ] ℂ where
  toFun T := (∑ j, u j * de x u (T j)) / (u ⬝ᵥ u) - (∑ j, x j * eval x (T j)) / (x ⬝ᵥ x)
  map_add' T U := by
    simp only [Pi.add_apply, de_add, map_add, mul_add, Finset.sum_add_distrib]; ring
  map_smul' c T := by
    simp only [Pi.smul_apply, smul_eq_C_mul, de_mul, de_C, eval_C, zero_mul, zero_add, map_mul, RingHom.id_apply, smul_eq_mul]
    simp only [mul_left_comm _ c, ← Finset.mul_sum]; ring

theorem ups_line {x u : Fin n → ℂ} {T : Fields n} {e : ℂ} (hx : x ⬝ᵥ x ≠ 0) (hu : x ⬝ᵥ u = 0) (huu : u ⬝ᵥ u ≠ 0) (h : Line x T e) :
    ups x u T = e := by
  obtain ⟨b, h1, h2⟩ := h
  change (∑ j, u j * de x u (T j)) / (u ⬝ᵥ u) - (∑ j, x j * eval x (T j)) / (x ⬝ᵥ x) = e
  simp only [h1, h2 u hu, mul_left_comm (u _), mul_left_comm (x _), ← Finset.mul_sum]
  change (e + b) * (u ⬝ᵥ u) / (u ⬝ᵥ u) - b * (x ⬝ᵥ x) / (x ⬝ᵥ x) = e
  rw [mul_div_cancel_right₀ _ huu, mul_div_cancel_right₀ _ hx]; ring

/-! ### The space `ℬ` -/

section Space

variable {W : Type} [Group W] [Fintype W] {D : Dat (Fin n) W} {f g ψ : Pol n} {L r k m : ℕ} {T : Fields n}

/-- `ℬ`: the sums `grad f + ψ grad g` with invariants `f` of degree `L` and `g` of degree `r` -/
def spaceB (D : Dat (Fin n) W) (L r : ℕ) (ψ : Pol n) : Submodule ℂ (Fields n) where
  carrier := {T | ∃ f ∈ Inv D.p L, ∃ g ∈ Inv D.p r, T = gr f + wt ψ (gr g)}
  zero_mem' := ⟨0, (Inv D.p L).zero_mem, 0, (Inv D.p r).zero_mem, by funext j; simp [gr, wt]⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, g, hg, rfl⟩ ⟨a, ha, b, hb, rfl⟩
    refine ⟨_, (Inv D.p L).add_mem hf ha, _, (Inv D.p r).add_mem hg hb, ?_⟩
    funext j
    simp only [Pi.add_apply, gr, wt, map_add, mul_add]
    ring
  smul_mem' := by
    rintro c _ ⟨f, hf, g, hg, rfl⟩
    refine ⟨_, (Inv D.p L).smul_mem c hf, _, (Inv D.p r).smul_mem c hg, ?_⟩
    funext j
    simp only [Pi.smul_apply, Pi.add_apply, gr, wt, smul_eq_C_mul, pderiv_C_mul]
    ring

theorem in_grad (hf : f ∈ Inv D.p L) : gr f ∈ spaceB D L r ψ :=
  ⟨f, hf, 0, (Inv D.p r).zero_mem, by funext j; simp [gr, wt]⟩

theorem in_twist (hf : f ∈ Inv D.p r) : wt ψ (gr f) ∈ spaceB D L r ψ :=
  ⟨0, (Inv D.p L).zero_mem, f, hf, by funext j; simp [gr, wt]⟩

/-- `p grad ψ = grad (ψ p) - ψ grad p` -/
theorem in_reverse (hψ : ψ ∈ Inv D.p k) (hf : f ∈ Inv D.p r) (he : k+r=L) : wt f (gr ψ) ∈ spaceB D L r ψ := by
  have h : ψ*f ∈ Inv D.p L := he ▸ Inv.mul hψ hf
  have h' : gr (ψ*f) - wt ψ (gr f) ∈ spaceB D L r ψ := (spaceB D L r ψ).sub_mem (in_grad h) (in_twist hf)
  rwa [gr_mul, add_sub_cancel_left] at h'

theorem bhom (hψ : ψ ∈ Inv D.p k) (he : k+r=L) (hr : 0 < r) (hT : T ∈ spaceB D L r ψ) (j : Fin n) : (T j).IsHomogeneous (L-1) := by
  obtain ⟨f, hf, g, hg, rfl⟩ := hT
  have h := IsHomogeneous.mul hψ.1 (hg.1.pderiv (i := j))
  rw [show k+(r-1) = L-1 by omega] at h
  exact (homogeneousSubmodule (Fin n) ℂ (L-1)).add_mem (hf.1.pderiv (i := j)) h

theorem bequiv (hψ : ψ ∈ Inv D.p k) (hT : T ∈ spaceB D L r ψ) (w : W) (z : Fin n → ℂ) :
    (fun j => eval (D.act w z) (T j)) = D.act w (fun j => eval z (T j)) := by
  obtain ⟨f, hf, g, hg, rfl⟩ := hT
  have hv (y : Fin n → ℂ) : (fun j => eval y ((gr f + wt ψ (gr g)) j)) = Dat.grad f y + eval y ψ • Dat.grad g y := by
    funext j
    simp [gr, wt, Dat.grad]
  rw [hv, hv, map_add, map_smul, inv_of_range hψ.2, D.grad_inv f w (inv_of_range hf.2 w), D.grad_inv g w (inv_of_range hg.2 w)]

theorem ev_wt (z : Fin n → ℂ) (p : Pol n) (T : Fields n) : ev z (wt p T) = eval z p • ev z T := funext fun j => map_mul (eval z) p (T j)

theorem ev_gr_mul (z : Fin n → ℂ) (f g : Pol n) : ev z (gr (f * g)) = eval z f • ev z (gr g) + eval z g • ev z (gr f) := by
  rw [gr_mul, map_add, ev_wt, ev_wt]

theorem ev_q (z : Fin n → ℂ) : ev z (gr (q D)) = z := funext fun j => by change eval z (pderiv j (q D)) = z j; rw [dq, eval_X]

theorem ev_qpow (z : Fin n → ℂ) (a : ℕ) : ev z (gr (q D ^ a)) = (a * eval z (q D) ^ (a-1)) • z := funext fun j => by
  change eval z (pderiv j (q D ^ a)) = _
  rw [Derivation.leibniz_pow, dq]; simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast, map_pow, eval_X, Pi.smul_apply]; ring

/-- (R1): `2 d ≤ h + 2` -/
theorem two_second (hn : 3 ≤ n) {o : Fin n} (hmin : ∀ i, i ≠ D.one → D.d o ≤ D.d i) : 2 * D.d o ≤ D.h + 2 := by
  obtain ⟨j, hj⟩ := dual D o
  by_cases h1 : j = D.one
  · exfalso
    rw [h1, D.d_one] at hj
    obtain ⟨i, hi⟩ : ∃ i, i ∉ ({D.one, D.last} : Finset (Fin n)) := by
      by_contra hcon
      push Not at hcon
      have h2 := Finset.card_le_card (fun x _ => hcon x : (Finset.univ : Finset (Fin n)) ⊆ {D.one, D.last})
      have h3 : ({D.one, D.last} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_univ, Fintype.card_fin] at h2; omega
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    have h2 := hmin i hi.1
    have h3 := D.d_lt i hi.2
    omega
  · have := hmin j h1; omega

/-- the numbered inequality after the choice of `ν`: `ψ(z) (ν, grad G(z)) ≠ 0` -/
theorem value_ne {x u z ν : Fin n → ℂ} (hν : ∀ T ∈ spaceB D L r ψ, ups x u T = ν ⬝ᵥ ev z T) (hg : g ∈ Inv D.p r) (h0 : ups x u (wt ψ (gr g)) ≠ 0) :
    eval z ψ * (ν ⬝ᵥ ev z (gr g)) ≠ 0 := by
  rwa [hν _ (in_twist hg), ev_wt, dotProduct_smul, smul_eq_mul] at h0

/-! ### The two cases -/

/-- the hyperplane `ℋ` of `ℬ` -/
def spaceH (D : Dat (Fin n) W) (L r : ℕ) (ψ : Pol n) (x u : Fin n → ℂ) : Submodule ℂ (Fields n) :=
  spaceB D L r ψ ⊓ LinearMap.ker (ups x u)

/-- **The end of the proof, `kh` even.** -/
theorem even_case {x u : Fin n → ℂ} (hx : Vert D x) (hu : x ⬝ᵥ u = 0) (huu : u ⬝ᵥ u ≠ 0) {M a d j : ℕ} (hM : 1 ≤ M) (ha : 2 * a = M * D.h + 2) (hda : d ≤ a) (hj : 1 ≤ j) (hjd : j ≤ d - 2) {F Γ : Pol n} (hF : F ∈ Inv D.p d) (hΓ : Γ ∈ Inv D.p (2 * (d - j)))
    {e : ℂ} (he : e ≠ 0) (hΓe : Line x (gr Γ) e) (hj1 : j = 1 → eval x F ≠ 0 ∧ ∃ e', e' ≠ 0 ∧ Line x (gr F) e') :
    ∃ T ∈ spaceH D (M*D.h+2) (M*D.h+2) 1 x u, IsSys T := by
  by_contra hcon
  have hone : (1 : Pol n) ∈ Inv D.p 0 := by simpa using qp D 0
  have hup := fun {T : Fields n} {e : ℂ} (h : Line x T e) => ups_line hx.1 hu huu h
  have hH : ∀ T, T ∈ spaceH D (M*D.h+2) (M*D.h+2) 1 x u ↔ T ∈ spaceB D (M*D.h+2) (M*D.h+2) 1 ∧ ups x u T = 0 := fun T => Iff.rfl
  have hB : ∀ T ∈ spaceB D (M*D.h+2) (M*D.h+2) 1, ∀ i, (T i).IsHomogeneous (M*D.h+1) := fun T hT i => bhom hone (Nat.zero_add _) (by omega) hT i
  obtain ⟨P, hP⟩ := exists_cone (fun T hT i => hB T ((hH T).mp hT).1 i) hcon
  have hprime := hP.prime
  let G := q D ^ (a - d + j) * Γ
  have hG : G ∈ Inv D.p (M*D.h+2) := by
    have := Inv.mul (qp D (a - d + j)) hΓ
    rwa [show 2 * (a - d + j) + 2 * (d - j) = M*D.h+2 by omega] at this
  have hGe : Line x (gr G) (eval x (q D) ^ (a - d + j) * e) := line_pad hx _ hΓ hΓe
  have hG0 : eval x (q D) ^ (a - d + j) * e ≠ 0 := mul_ne_zero (pow_ne_zero _ (qx hx)) he
  obtain ⟨S, hS, hSs⟩ := gradient_system D hM
  obtain ⟨b, hbP, hb⟩ := hP.functional (ups x u) hB hH ⟨_, in_grad hS, hSs⟩ ⟨gr G, in_grad hG, by rw [hup hGe]; exact hG0⟩
  have hgrad : ∀ T ∈ spaceH D (M*D.h+2) (M*D.h+2) 1 x u, ∃ p : Pol n, p.IsHomogeneous (M*D.h+2) ∧ T = gr p := by
    intro T hT
    obtain ⟨f, hf, g, hg, h⟩ := ((hH T).mp hT).1
    exact ⟨f+g, ((Inv D.p _).add_mem hf hg).1, by rw [h]; funext j; simp [wt, gr]⟩
  have hvan0 : ∀ p ∈ Inv D.p (M*D.h+2), ups x u (gr p) = 0 → p ∈ P := fun p hp h0 => mem_of_vanish hprime fun z hz => by
    have h1 := hP.gradient (by omega) hgrad ((hH (gr p)).mpr ⟨in_grad hp, h0⟩) hz
    have h2 := Dat.euler_eval hp.1 z
    rw [dotProduct_comm] at h2
    exact (mul_eq_zero.mp (h2.symm.trans h1)).resolve_left (by exact_mod_cast (by omega : M*D.h+2 ≠ 0))
  have hq : q D ∈ P := by
    have h1 := hvan0 (q D ^ a) (ha ▸ qp D a) (hup (line_q hx a))
    exact hprime.mem_of_pow_mem _ h1
  have hGP : G ∈ P := P.mul_mem_right _ (Ideal.pow_mem_of_mem P hq _ (by omega))
  have hvan : ∀ p ∈ Inv D.p (M*D.h+2), p ∈ P := fun p hp => by
    let t := ups x u (gr p) / ups x u (gr G)
    have h1 := hvan0 (p - t • G) ((Inv D.p _).sub_mem hp ((Inv D.p _).smul_mem t hG)) (by
      have h2 : gr (p - t • G) = gr p - t • gr G := by funext j; simp [gr, smul_eq_C_mul]
      rw [h2, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ (by rw [hup hGe]; exact hG0), sub_self])
    have h3 : p = (p - t • G) + C t * G := by rw [smul_eq_C_mul, sub_add_cancel]
    rw [h3]; exact P.add_mem h1 (P.mul_mem_left _ hGP)
  obtain ⟨z, hz, hbz⟩ := exists_point hprime hbP
  obtain ⟨ν, hν⟩ := hb z hz hbz
  have hqz : eval z (q D) = 0 := hz _ hq
  have hsmall : a - d + j ≤ 1 := by
    by_contra h
    apply hG0
    rw [← hup hGe, hν _ (in_grad hG), ev_gr_mul, ev_qpow, map_pow, hqz, zero_pow (by omega), zero_pow (by omega)]; simp
  obtain ⟨hFx, e', he', hFe⟩ := hj1 (by omega)
  have hFF : F * F ∈ Inv D.p (M*D.h+2) := by
    have := Inv.mul hF hF
    rwa [show d + d = M*D.h+2 by omega] at this
  have hFz : eval z F = 0 := by
    have h1 := hz _ (hvan _ hFF)
    rw [map_mul] at h1; exact mul_self_eq_zero.mp h1
  have h1 := hup (line_prod hx hF hF hFe hFe)
  rw [hν _ (in_grad hFF), ev_gr_mul, hFz] at h1
  simp only [zero_smul, add_zero, dotProduct_zero] at h1
  exact mul_ne_zero hFx he' (by linear_combination (-1/2 : ℂ) * h1)

/-- **The end of the proof, `kh` odd.** -/
theorem odd_case {x u : Fin n → ℂ} (hx : Vert D x) (hu : x ⬝ᵥ u = 0) (huu : u ⬝ᵥ u ≠ 0) {M a c : ℕ} (hM : 1 ≤ M) (ha : 3 + 2 * a = M * D.h + 2) (ha0 : 0 < a) (hh : Odd D.h) {ψ Γ : Pol n} (hψ : ψ ∈ Inv D.p 3) {e1 : ℂ} (he1 : e1 ≠ 0) (hψe : Line x (gr ψ) e1)
    (hψx : eval x ψ ≠ 0) (hΓ : Γ ∈ Inv D.p (2 * c)) (hc : c ≤ a) {e : ℂ} (he : e ≠ 0) (hΓe : Line x (gr Γ) e) :
    ∃ T ∈ spaceH D (M*D.h+2) (2 * a) ψ x u, IsSys T := by
  classical
  by_contra hcon
  have hup := fun {T : Fields n} {e : ℂ} (h : Line x T e) => ups_line hx.1 hu huu h
  set B := spaceB D (M*D.h+2) (2 * a) ψ with hBdef
  have hH : ∀ T, T ∈ spaceH D (M*D.h+2) (2 * a) ψ x u ↔ T ∈ B ∧ ups x u T = 0 := fun T => Iff.rfl
  have hB : ∀ T ∈ B, ∀ i, (T i).IsHomogeneous (M*D.h+1) := fun T hT i => bhom hψ ha (by omega) hT i
  obtain ⟨P, hP⟩ := exists_cone (fun T hT i => hB T ((hH T).mp hT).1 i) hcon
  have hprime := hP.prime
  let G := q D ^ (a - c) * Γ
  have hG : G ∈ Inv D.p (2 * a) := by
    have := Inv.mul (qp D (a - c)) hΓ
    rwa [show 2 * (a - c) + 2 * c = 2 * a by omega] at this
  have hGe : Line x (wt ψ (gr G)) (eval x ψ * (eval x (q D) ^ (a - c) * e)) := (line_pad hx _ hΓ hΓe).weight (perp_inv hx hψ)
  have hG0 : eval x ψ * (eval x (q D) ^ (a - c) * e) ≠ 0 := mul_ne_zero hψx (mul_ne_zero (pow_ne_zero _ (qx hx)) he)
  obtain ⟨S, hS, hSs⟩ := gradient_system D hM
  have hGΥ : ∃ G ∈ B, ups x u G ≠ 0 := ⟨_, in_twist hG, by rw [hup hGe]; exact hG0⟩
  obtain ⟨b, hbP, hb⟩ := hP.functional (ups x u) hB hH ⟨_, in_grad hS, hSs⟩ hGΥ
  -- the formula for `p grad ψ`
  have hrev : ∀ p ∈ Inv D.p (2 * a), ∀ z ν, (∀ T ∈ B, ups x u T = ν ⬝ᵥ ev z T) → eval z p * (ν ⬝ᵥ ev z (gr ψ)) = eval x p * e1 := fun p hp z ν hν => by
    rw [← hup (hψe.weight (perp_inv hx hp)), hν _ (in_reverse hψ hp ha), ev_wt, dotProduct_smul, smul_eq_mul]
  have hqν : ∀ z ν, (∀ T ∈ B, ups x u T = ν ⬝ᵥ ev z T) → eval z (q D) ≠ 0 ∧ ν ⬝ᵥ ev z (gr ψ) ≠ 0 := fun z ν hν => by
    have h1 := hrev _ (qp D a) z ν hν
    rw [map_pow, map_pow] at h1
    have h2 : eval z (q D) ^ a * (ν ⬝ᵥ ev z (gr ψ)) ≠ 0 := by rw [h1]; exact mul_ne_zero (pow_ne_zero _ (qx hx)) he1
    exact ⟨fun h0 => left_ne_zero_of_mul h2 (by rw [h0, zero_pow ha0.ne']), right_ne_zero_of_mul h2⟩
  -- the relation between `G` and the power of the quadratic invariant holds on the cone
  let R := C (eval x (q D) ^ a) * G - C (eval x G) * q D ^ a
  have hR : R ∈ P := by
    refine (hprime.mem_or_mem (mem_of_vanish hprime (f := b * R) fun z hz => ?_)).resolve_left hbP
    rw [map_mul]
    by_cases hbz : eval z b = 0
    · rw [hbz, zero_mul]
    obtain ⟨ν, hν⟩ := hb z hz hbz
    have h1 := hrev _ (qp D a) z ν hν
    have h2 := hrev _ hG z ν hν
    have h3 : eval z R = 0 := by
      apply mul_right_cancel₀ (hqν z ν hν).2
      simp only [R, map_sub, map_mul, eval_C, map_pow] at h1 h2 ⊢
      linear_combination (eval x (q D) ^ a) * h2 - (eval x G) * h1
    rw [h3, mul_zero]
  -- a general point: its stabilizer fixes the whole cone
  let lin : W → Fin n → Pol n := fun w j => ∑ i, C (D.R w j i) * X i - X j
  have hlin : ∀ w j z, eval z (lin w j) = D.act w z j - z j := fun w j z => by
    simp only [lin, map_sub, map_sum, map_mul, eval_C, eval_X]; rfl
  let lw : W → Pol n := fun w => if h : ∃ j, lin w j ∉ P then lin w h.choose else 1
  have hlw : ∀ w, lw w ∉ P := fun w => by
    simp only [lw]; split_ifs with h
    · exact h.choose_spec
    · exact fun h1 => hprime.ne_top ((Ideal.eq_top_iff_one P).mpr h1)
  have hprod : b * ∏ w, lw w ∉ P := fun h => by
    rcases hprime.mem_or_mem h with h1 | h1
    · exact hbP h1
    · obtain ⟨w, -, hw⟩ := (Ideal.IsPrime.prod_mem_iff (p := P)).mp h1
      exact hlw w hw
  obtain ⟨z, hz, hzz⟩ := exists_point hprime hprod
  rw [map_mul, map_prod] at hzz
  have hbz := left_ne_zero_of_mul hzz
  have hlz : ∀ w, eval z (lw w) ≠ 0 := fun w => Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hzz) w (Finset.mem_univ w)
  let Y : Submodule ℂ (Fin n → ℂ) :=
    { carrier := {v | ∀ w, D.act w z = z → D.act w v = v}
      zero_mem' := fun w _ => map_zero _
      add_mem' := fun h1 h2 w hw => by rw [map_add, h1 w hw, h2 w hw]
      smul_mem' := fun c v h1 w hw => by rw [map_smul, h1 w hw] }
  have hKY : ∀ z' ∈ KK P, z' ∈ Y := fun z' hz' w hw => by
    have h1 : ∀ j, lin w j ∈ P := by
      by_contra hc
      push Not at hc
      apply hlz w
      simp only [lw, dite_eq_left hc, hlin, hw, sub_self]
    funext j
    have h2 := hz' _ (h1 j)
    rw [hlin, sub_eq_zero] at h2; exact h2
  obtain ⟨ν, hν⟩ := hb z hz hbz
  obtain ⟨hqz, hψν⟩ := hqν z ν hν
  have hGν : eval z ψ * (ν ⬝ᵥ ev z (gr G)) ≠ 0 := value_ne hν hG (by rw [hup hGe]; exact hG0)
  have hψz := left_ne_zero_of_mul hGν
  -- the radial direction
  have hqa0 : (a : ℂ) * eval z (q D) ^ (a - 1) ≠ 0 := mul_ne_zero (by exact_mod_cast ha0.ne') (pow_ne_zero _ hqz)
  have hzB : z ∈ B.map (ev z) := by
    have h1 : ev z (wt ψ (gr (q D ^ a))) ∈ B.map (ev z) := ⟨_, in_twist (qp D a), rfl⟩
    rw [ev_wt, ev_qpow, smul_smul] at h1
    have h2 := (B.map (ev z)).smul_mem (eval z ψ * (a * eval z (q D) ^ (a - 1)))⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero hψz hqa0), one_smul] at h2
  have hνz : ν ⬝ᵥ z = 0 := by
    have h1 := hup ((line_q hx a).weight (perp_inv hx hψ))
    rw [mul_zero, hν _ (in_twist (qp D a)), ev_wt, ev_qpow, smul_smul, dotProduct_smul, smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hψz hqa0)
  -- all basic gradients occur
  have hgi : ∀ i, ev z (gr (D.p i)) ∈ B.map (ev z) := fun i => by
    have strip : ∀ c : ℕ, ev z (gr (q D ^ c * D.p i)) ∈ B.map (ev z) → ev z (gr (D.p i)) ∈ B.map (ev z) := fun c h1 => by
      rw [ev_gr_mul, ev_qpow, smul_smul, map_pow] at h1
      have h2 := (B.map (ev z)).sub_mem h1 ((B.map (ev z)).smul_mem (eval z (D.p i) * (c * eval z (q D) ^ (c - 1))) hzB)
      rw [add_sub_cancel_right] at h2
      have h3 := (B.map (ev z)).smul_mem (eval z (q D) ^ c)⁻¹ h2
      rwa [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hqz), one_smul] at h3
    have hdi := NRK2.d_le D i
    have hMh := Nat.le_mul_of_pos_left D.h hM
    rcases Nat.even_or_odd (D.d i) with ⟨v, hv⟩ | ⟨v, hv⟩
    · obtain ⟨w, hw⟩ := hh
      have h1 := Inv.mul (qp D (a - v)) (gen' D.hom i)
      rw [show 2 * (a - v) + D.d i = 2 * a by omega] at h1
      apply strip (a - v)
      have h2 : ev z (wt ψ (gr (q D ^ (a - v) * D.p i))) ∈ B.map (ev z) := ⟨_, in_twist h1, rfl⟩
      rw [ev_wt] at h2
      have h3 := (B.map (ev z)).smul_mem (eval z ψ)⁻¹ h2
      rwa [smul_smul, inv_mul_cancel₀ hψz, one_smul] at h3
    · have h1 := Inv.mul (qp D (a + 1 - v)) (gen' D.hom i)
      rw [show 2 * (a + 1 - v) + D.d i = M * D.h + 2 by omega] at h1
      exact strip _ ⟨_, in_grad h1, rfl⟩
  -- `ℬ(z)` is the smallest flat that contains `z`, and the cone is this flat
  have hYB : Y ≤ B.map (ev z) := fun v hv => by
    obtain ⟨c, hc⟩ := D.grad_span z v hv
    have h1 : v = ∑ i, c i • ev z (gr (D.p i)) := by
      rw [← hc]; funext j
      simp only [mulVec, dotProduct, transpose_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h1]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hgi i)
  have hYK := eq_flat hprime Y hKY ((Nat.cast_le.mpr (Submodule.finrank_mono hYB)).trans (hP.dim_space (ups x u) hH hGΥ hz))
  -- the projection of `ν` to the flat, up to a factor
  let Wz : Finset W := Finset.univ.filter fun w => D.act w z = z
  let ν' := ∑ w ∈ Wz, D.act w ν
  have hν'Y : ν' ∈ Y := fun g hg => by
    simp only [ν', map_sum]
    refine Finset.sum_bij (fun w _ => g * w) (fun w hw => ?_) (fun a _ b _ h => mul_left_cancel h) (fun w hw => ⟨g⁻¹ * w, ?_, by simp⟩) (fun w _ => by rw [D.act_mul])
    · simp only [Wz, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rw [D.act_mul, hw, hg]
    · simp only [Wz, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rw [D.act_mul, hw]
      exact D.act_injective g (by rw [D.act_act_inv, hg])
  have hν' : ∀ v ∈ Y, ν' ⬝ᵥ v = Wz.card * (ν ⬝ᵥ v) := fun v hv => by
    simp only [ν']
    rw [sum_dotProduct, Finset.sum_congr rfl fun w hw => ?_, Finset.sum_const, nsmul_eq_mul]
    have h1 : D.act w z = z := by simpa [Wz] using hw
    conv_lhs => rw [← hv w h1]
    exact D.dot_act w _ _
  have hcard : (Wz.card : ℂ) ≠ 0 := by
    have : 1 ∈ Wz := by simp [Wz, D.act_one]
    exact_mod_cast (Finset.card_pos.mpr ⟨1, this⟩).ne'
  have hzY : z ∈ Y := fun w hw => hw
  have hgY : ev z (gr G) ∈ Y := fun w hw => by
    have h1 := D.grad_inv G w (inv_of_range hG.2 w) z
    rw [hw] at h1; exact h1.symm
  -- differentiate the relation along `ν'`
  have hder := de_flat Y (f := R) (fun v hv => hYK v hv R hR) hzY hν'Y
  have h1 : de z ν' R = eval x (q D) ^ a * (ν' ⬝ᵥ ev z (gr G)) - eval x G * (ν' ⬝ᵥ ev z (gr (q D ^ a))) := by
    have h2 : ∀ f : Pol n, de z ν' f = ν' ⬝ᵥ ev z (gr f) := fun f => by rw [dotProduct_comm]; rfl
    rw [← h2, ← h2]
    exact de_comb _ _ _ _ _ _
  rw [h1, hν' _ hgY, ev_qpow, dotProduct_smul, hν' _ hzY, hνz, mul_zero, smul_zero, mul_zero, sub_zero] at hder
  exact mul_ne_zero (pow_ne_zero _ (qx hx)) (mul_ne_zero hcard (right_ne_zero_of_mul hGν)) hder

end Space

section RealGroup

variable {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} [Fintype W] {c : W} {m : ℕ}

/-- **If `h` is odd, then `d = 3`.** Here `d = d_o` is the least degree of a basic invariant after the quadratic one. -/
theorem second_degree_three (hn : 3 ≤ n) (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) {D : Dat (Fin n) W} (hDc : D.c = c) (hρ : D.ρ = matH W)
    (hh : Odd D.h) {o : Fin n} (hmin : ∀ i, i ≠ D.one → D.d o ≤ D.d i) (hd3 : 3 ≤ D.d o) : D.d o = 3 := by
  obtain ⟨α, s, hs, hprod⟩ := cox_sys hc
  obtain ⟨i, hi⟩ := degree_three hs hW hn hρ (hDc.trans hprod) hh
  have := hmin i (by rintro rfl; rw [D.d_one] at hi; omega)
  omega

/-- **The hyperplane has a system, `n ≥ 3`.** A Coxeter element, an end node with the vector `v = x`, a space `ℬ` and its hyperplane
`ℋ = {Υ = 0}` with a system. -/
theorem exists_system (hn : 3 ≤ n) (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) (m : ℕ) {D : Dat (Fin n) W} (hDc : D.c = c) (hρ : D.ρ = matH W) :
    ∃ (T : Fields n) (x u : Fin n → ℂ), (∀ j, (T j).IsHomogeneous ((m+1)*D.h+1)) ∧ Equi D T ∧ IsSys T ∧ x ≠ 0 ∧ u ≠ 0 ∧ x ⬝ᵥ u = 0 ∧ Line x T 0 := by
  classical
  obtain ⟨α, s, hs, hprod⟩ := cox_sys hc
  obtain ⟨a, t, -, hat, -, -, hleaf⟩ := leaf hs hW hn
  set x := oc α a with hxd
  set u := ac α t with hud
  have hx : Vert D x := vert_oc (D := D) hs hρ a
  have hu : x ⬝ᵥ u = 0 := by rw [oc_ac, ite_eq_right hat.symm]
  have huu : u ⬝ᵥ u ≠ 0 := by rw [ac_self hs t]; exact one_ne_zero
  have hx0 : x ≠ 0 := fun h0 => hx.1 (by rw [h0, zero_dotProduct])
  have hu0 : u ≠ 0 := fun h0 => huu (by rw [h0, zero_dotProduct])
  have hl : ∀ {k} {f : Pol n}, f ∈ Inv D.p k → ∃ e, Line x (gr f) e := fun hf => line_exists hs hW hρ hat hleaf (equi_grad hf)
  have hM : 1 ≤ m + 1 := by omega
  obtain ⟨o, ho, hmin, hd3⟩ := exists_second D (by omega)
  have h2d := two_second hn hmin
  have hMh := Nat.le_mul_of_pos_left D.h hM
  obtain ⟨F, hF, hFl, hF0, hFr⟩ := exists_real_harmonic D (by omega) ho hmin
  obtain ⟨j, hj1, hjd, ⟨e, he, hΓe⟩, hjF⟩ := exists_norm hn hs hW hρ hat hleaf hF hd3 hFl hF0 hFr
  have hΓ := N_mem hF hFl j
  have fin : ∀ {k r : ℕ} {ψ : Pol n}, ψ ∈ Inv D.p k → k + r = (m+1)*D.h+2 → 0 < r → (∃ T ∈ spaceH D ((m+1)*D.h+2) r ψ x u, IsSys T) →
      ∃ (T : Fields n) (x u : Fin n → ℂ), (∀ j, (T j).IsHomogeneous ((m+1)*D.h+1)) ∧ Equi D T ∧ IsSys T ∧ x ≠ 0 ∧ u ≠ 0 ∧ x ⬝ᵥ u = 0 ∧ Line x T 0 := by
    rintro k r ψ hψ hk hr ⟨T, ⟨hT, hΥ⟩, hsys⟩
    have hE : Equi D T := bequiv hψ hT
    obtain ⟨e, he⟩ := line_exists hs hW hρ hat hleaf hE
    have h0 : e = 0 := (ups_line hx.1 hu huu he).symm.trans hΥ
    exact ⟨T, x, u, bhom hψ hk hr hT, hE, hsys, hx0, hu0, hu, h0 ▸ he⟩
  rcases Nat.even_or_odd ((m+1)*D.h) with ⟨v, hv⟩ | hodd
  · -- `kh` even
    have hone : (1 : Pol n) ∈ Inv D.p 0 := by simpa using qp D 0
    refine fin hone (Nat.zero_add _) (by omega) (even_case hx hu huu hM (a := v + 1) (d := D.d o) (j := j) (by omega) (by omega) hj1 hjd hF hΓ he hΓe
      fun h1 => ?_)
    have hA := hjF h1
    obtain ⟨e', he'⟩ := hl hF
    obtain ⟨e1, he1⟩ := hl (N_mem hF hFl 1)
    exact ⟨hA, e', (eps_iff hn hx hF (by omega) hFl hu hu0 he' he1).1.mpr hA, he'⟩
  · -- `kh` odd
    have hh : Odd D.h := (Nat.odd_mul.mp hodd).2
    have hdo : D.d o = 3 := second_degree_three hn hW hc hDc hρ hh hmin hd3
    rw [hdo] at hF hjd hΓ
    obtain rfl : j = 1 := by omega
    obtain ⟨hFx, e1, he1, hFe⟩ := cubic_ne hn hs hW hρ hat hleaf hF hFl hF0 hFr
    obtain ⟨v, hv⟩ := hodd
    exact fin hF (r := 2 * v) (by omega) (by omega) (odd_case hx hu huu hM (a := v) (c := 3 - 1) (by omega) (by omega) hh hF he1 hFe hFx hΓ (by omega) he hΓe)

/-- (R4): a system with `Υ(T) = 0` is not reduced -/
theorem not_reduced_of_line {T : Fields n} {x u : Fin n → ℂ} (hT : PARKSTRONG.Choice W c m T) (hx : x ≠ 0) (hu : u ≠ 0) (hxu : x ⬝ᵥ u = 0)
    (ht : Line x T 0) : ¬ IsReduced (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal T) := by
  obtain ⟨b, hb, hb'⟩ := ht
  have hb'' := hb' u hxu
  simp only [zero_add] at hb''
  have hd := two_le_deg c m
  obtain ⟨_, _, hfix, hdet⟩ := NRK1.fixed_singular hd hT.hom hT.zero (a := b) hx hu (funext hb) (funext hb'')
  exact NRK1.not_reduced_of_singular (NRK1.fix_finite hd T hT.hom hT.zero) hfix hdet

end RealGroup

/-- **The proposition of the print**, `n ≥ 3` and `k = m + 1 ≥ 1`. -/
theorem not_reduced_three {n : ℕ} (W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)) (c : W) (m : ℕ) (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) (hn : 3 ≤ n) :
    ∃ θ : Fin n → MvPolynomial (Fin n) ℂ, PARKSTRONG.Choice W c m θ ∧ ¬ IsReduced (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal θ) := by
  have := hW.fin
  have := Fintype.ofFinite W
  obtain ⟨D, hDc, hρ, hh⟩ := get_dat hW hc
  obtain ⟨T, x, u, hom, hE, hsys, hx, hu, hxu, hl⟩ := exists_system hn hW hc m hDc hρ
  have hT : PARKSTRONG.Choice W c m T := {
    hom := fun j => by rw [← hh]; exact hom j
    zero := hsys
    fin := C86.finite_quot hsys
    equiv := fun w z i => by
      have hm : C86.cM W w = D.R w := by rw [C86.cM_eq, Dat.R, hρ]; rfl
      rw [hm]
      exact congrFun (hE w z) i }
  exact ⟨T, hT, not_reduced_of_line hT hx hu hxu hl⟩

/-- **The theorem with the hypothesis of the list of statements.** For `n ≥ 3` it is the proposition of the print. The case `n = 2`, which the
appendix does not treat, is the theorem on `k ≥ 2` of the library. -/
theorem not_reduced_exists {n : ℕ} (W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)) (c : W) (m : ℕ) (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c)
    (h : ¬ InRange n (m + 1) (orderOf c)) : ∃ θ : Fin n → MvPolynomial (Fin n) ℂ, PARKSTRONG.Choice W c m θ ∧
      ¬ IsReduced (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal θ) := by
  have hn : n ≠ 0 := by
    rintro rfl
    exact (not_subsingleton_iff_nontrivial.mpr hW.nontriv) inferInstance
  have hn1 : n ≠ 1 := fun e => h (Or.inl e)
  by_cases ht : n = 2
  · subst n
    have hm : 1 ≤ m := by
      by_contra h'
      exact h (Or.inr (Or.inl ⟨rfl, by omega⟩))
    obtain ⟨θ, h1, h2, -⟩ := fuss (c := c) (m := m) le_rfl hm (fun he => h (Or.inr (Or.inr ⟨rfl, by omega, he.2.2⟩))) hW hc
    exact ⟨θ, h1, h2⟩
  · exact not_reduced_three W c m hW hc (by omega)

end AppendixB

end

example : type_of% @StrongParking.not_reduced_exists := @AppendixB.not_reduced_exists
