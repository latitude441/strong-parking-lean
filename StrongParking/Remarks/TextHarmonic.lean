/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.TextEndNode

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Place: the paper "The Strong Parking Conjecture for reflection groups".

=== HAND PROOF
product_rules. For an invariant p the vector grad p(v) is a multiple of v. So the derivative of p at v along each u orthogonal to v is 0. The derivative of p' grad p along u is therefore p'(v) times the derivative of grad p, so mu and lambda are both multiplied by p'(v): this is the first rule. The second follows from grad(p'p) = p' grad p + p grad p'. As grad f_1 = 2x, lambda = mu = 2 for f_1, so eps(f_1) = 0, and f_1(v) = 1. Induction gives eps(f_1^m) = 0 and eps(f_1^m p) = eps(p).

laplace_powers. The Laplace operator of (x,x)^m is 2m(2m+n-2)(x,x)^(m-1) by the product rule.

harmonic_exists. Lap f_2 is an invariant of degree d - 2 < d, so it is a multiple of a power of f_1. Then Lap(f_1 Lap f_2) = d(d+n-2) Lap f_2 by the formula for the powers. Put F = f_2 - f_1 Lap f_2 / (d(d+n-2)). It is harmonic, and it is not 0, because f_2 is not a polynomial in f_1. The basic invariants can be taken real.

harmonic_rules. Put A = F(v). The second derivative of F at v is d(d-1)A along v and b on the orthogonal space of v. As Lap F = 0, b = -d(d-1)A/(n-1). As grad F(v) = dAv, eps(F) = b - dA, and this is (B.3). For G_1 = (grad F, grad F) one gets eps(G_1) = 2(b - dA)(b + d(d-1)A). As n >= 3, it is 0 if and only if A = 0. If A is not 0, take j = 1. If A = 0, let m be the least order with a derivative of F that is not 0 at v; then m >= 3. If m = d, then F is constant along v and along all vectors of Wv, which span the space, so F is constant; this is false. So m < d. Put j = m - 1. All derivatives of order j are 0 at v, so the second derivative of G_j at v along a real u is twice the sum of the squares of the derivatives of order m contracted with u, and for one u it is positive. So eps(G_j) is not 0.

cubic_rules. Let psi be an invariant of degree 3. Lap psi is an invariant of degree 1, so it is 0. If psi is not 0, then d_2 <= 3, because an invariant of odd degree less than d_2 is 0; as d_2 > 2, d_2 = 3. Now let psi be real. (B.4) for d = 3 gives j = 1, so eps(G_1) is not 0, so psi(v) is not 0, and eps(psi) is not 0 by (B.3).

=== PRINTED TEXT
(a) (B.2): "\Upsilon(T) \coloneqq \mu - \lambda, \qquad \varepsilon(p) \coloneqq \Upsilon(\grad p) \quad \text{for an invariant } p ."
(b) (B.2): "For an invariant $p$ the vector $\grad p(v)$ lies in $\C v$. So the derivative of $p$ at $v$ in every direction $u \in v^\perp$ is $0$. So for invariants $p$ and $p'$ \begin{equation} \Upsilon(p'\grad p) = p'(v)\,\varepsilon(p), \qquad \varepsilon(p'p) = p'(v)\,\varepsilon(p) + p(v)\,\varepsilon(p') . \end{equation} As $\grad f_1(x) = 2x$, $\varepsilon(f_1) = 0$. As $f_1(v) = 1$, we get $\varepsilon(f_1^m) = 0$ and $\varepsilon(f_1^mp) = \varepsilon(p)$ for $m \ge 0$."
(c) Section B.4: "Let $\Delta$ be the Laplace operator of $V_\R$. There is a real invariant $F \ne 0$ of degree $d$ with $\Delta F = 0$. Indeed, $\Delta f_2$ is an invariant of degree $d-2$, so it is a multiple of a power of $f_1$ by (R1). As $\Delta f_1^m = 2m(2m+n-2)f_1^{m-1}$, $\Delta(f_1\Delta f_2) = d(d+n-2)\Delta f_2$. So we can take $F = f_2 - f_1\Delta f_2/(d(d+n-2))$. It is not $0$, because $f_2$ is not a polynomial in $f_1$."
(d) (B.3): "Let $F$ be any such invariant, and put $A \coloneqq F(v)$. The second derivative of $F$ at $v$ is $d(d-1)A$ in the direction $v$, and it is a scalar $b$ on $v^\perp$. As $\Delta F = 0$, $b = -d(d-1)A/(n-1)$. As $\grad F(v) = dAv$, \begin{equation} \varepsilon(F) = b - dA = -\frac{d(d+n-2)}{n-1}\,A . \end{equation}"
(e) (B.4): "For $j \ge 0$ let $D^jF(x)$ be the tensor of the partial derivatives of $F$ of order $j$ at $x$ in orthonormal coordinates of $V_\R$. Let $G_j(x)$ be the sum of the squares of its entries. This is a real invariant, of degree $2(d-j)$ for $j < d$. We show that $\varepsilon(G_1) \ne 0$ if and only if $A \ne 0$, and that in every case \begin{equation} \varepsilon(G_j) \ne 0 \quad\text{for some } j \text{ with } 1 \le j \le d-2 ."
(f) Section B.4: "Let $\psi \ne 0$ be a real invariant of degree $3$. Then $d = 3$, and $\Delta\psi = 0$ because $\Delta\psi$ is an invariant linear form. So the above holds for $F = \psi$. If $\psi(v) = 0$, then there is $m$ with $3 \le m < d = 3$, a contradiction. Therefore $\psi(v) \ne 0$, and $\varepsilon(\psi) \ne 0$ by (B.3)."

=== STATEMENTS
H : EndNode W .. is the end node with the vector v (module TextEndNode). E is the function Upsilon: a linear form with E(T) = mu - lambda for each equivariant T (IsUps); ups_exists proves that it exists. grad, lapl, f1 and G are the gradient, the Laplace operator, (x,x) and G_j; G_j is the sum of the squares over all sequences (i_1, .., i_j).
* product_rules : (a), (b). Both rules of (B.2) for homogeneous invariants p and p'; eps(f_1) = 0, f_1(v) = 1, eps(f_1^m) = 0, eps(f_1^m p) = eps(p).
* laplace_powers : (c). Lap f_1^(m+1) = 2(m+1)(2(m+1)+n-2) f_1^m.
* harmonic_exists : (c). For basic invariants f with increasing degrees d there is a real invariant F of degree d_2, not 0, with Lap F = 0.
* harmonic_rules : (d), (e). For a real invariant F of any degree d >= 3, not 0, with Lap F = 0: (B.3); G_j is a real invariant of degree 2(d-j); eps(G_1) is not 0 if and only if F(v) is not 0; and (B.4).
* cubic_rules : (f). For an invariant psi of degree 3: Lap psi = 0; if psi is not 0, then d_2 = 3; if psi is also real, then psi(v) and eps(psi) are not 0.

Differences. (1) harmonic_rules holds for each degree d >= 3, not only for d = d_2. (2) The coordinates are orthonormal, so the scalar product is the standard one. (3) The formula for eps(G_1) as a product is in the proof (AppendixB.eps_iff), not in the statement.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed sentence.
* ups_exists : STRONGER: one linear form for the equivariant maps of all degrees.
* product_rules : SAME.
* laplace_powers : SAME.
* harmonic_exists : SAME. The formula for F is in the proof only.
* harmonic_rules : STRONGER: each degree d >= 3, and the degree of G_j.
* cubic_rules : SAME.
-/

namespace StrongParking.TextHarmonic

open MvPolynomial Module Matrix
open ComplexParking HXP6R95Aux P6R95 TextEndNode
open scoped RealInnerProductSpace

variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))}
variable {α : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {s : Fin n → W} {a t : Fin n} {v : EuclideanSpace ℝ (Fin n)}

/-- the gradient -/
noncomputable def grad (p : MvPolynomial (Fin n) ℂ) : Fin n → MvPolynomial (Fin n) ℂ := fun j => pderiv j p

/-- the invariant `f_1(x) = (x, x)` -/
noncomputable def f1 (n : ℕ) : MvPolynomial (Fin n) ℂ := ∑ i, X i ^ 2

/-- the Laplace operator -/
noncomputable def lapl (p : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℂ := ∑ i, pderiv i (pderiv i p)

/-- the partial derivative `∂_(i_1) ... ∂_(i_j) p` -/
noncomputable def pd : {j : ℕ} → (Fin j → Fin n) → MvPolynomial (Fin n) ℂ → MvPolynomial (Fin n) ℂ
  | 0, _, p => p
  | _ + 1, i, p => pd (Fin.tail i) (pderiv (i 0) p)

/-- `G_j`: the sum of the squares of all partial derivatives of order `j` -/
noncomputable def G (j : ℕ) (p : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℂ := ∑ i : Fin j → Fin n, pd i p ^ 2

/-- the coefficients are real -/
def RealPol (p : MvPolynomial (Fin n) ℂ) : Prop := ∀ m, (p.coeff m).im = 0

/-- `E` is the function `Υ`: `E(T) = μ - λ` for each equivariant polynomial map `T` with `T(v) = λ v` and `dT(v) = μ` on the orthogonal space of `v` -/
def IsUps (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n))
    (E : (Fin n → MvPolynomial (Fin n) ℂ) →ₗ[ℂ] ℂ) : Prop :=
  ∀ T, Equivar W T → ∀ l m, Scalars (cv v) T l m → E T = m - l

theorem ups_exists (H : EndNode W α s a t v) : ∃ E, IsUps W v E := by
  obtain ⟨L, M, h⟩ := scalars_linear H
  exact ⟨M - L, fun T hT l m hs => by obtain ⟨h1, h2⟩ := (h T hT).2 l m hs; rw [LinearMap.sub_apply, h1, h2]⟩

theorem G_eq (j : ℕ) : ∀ p : MvPolynomial (Fin n) ℂ, G j p = AppendixB.N j p := by
  induction j with
  | zero => intro p; simp [G, pd, AppendixB.N, pow_two]
  | succ j ih =>
    intro p
    change _ = ∑ i, AppendixB.N j (pderiv i p)
    simp only [← ih, G]
    rw [← (Fin.consEquiv fun _ : Fin (j + 1) => Fin n).sum_comp, Fintype.sum_prod_type]
    rfl

theorem real_iff (p : MvPolynomial (Fin n) ℂ) : RealPol p ↔ AppendixB.IsReal p := by
  unfold RealPol AppendixB.IsReal
  rw [MvPolynomial.ext_iff]
  refine forall_congr' fun m => ?_
  rw [coeff_map]; exact Complex.conj_eq_iff_im.symm

section tools

variable [Fintype W] {D : NCL.Dat (Fin n) W}

theorem inv_iff (hρ : D.ρ = NCL.matH W) {p : MvPolynomial (Fin n) ℂ} {k : ℕ} : p ∈ NRK2.Inv D.p k ↔ p.IsHomogeneous k ∧ Invt W p := by
  constructor
  · intro h; exact ⟨h.1, fun w x => by rw [← NRK2.act_cmat hρ]; exact NRK2.inv_of_range h.2 w x⟩
  · rintro ⟨h1, h2⟩; exact AppendixB.inv_mem h1 fun w x => by rw [NRK2.act_cmat hρ]; exact h2 w x

theorem equi_iff (hρ : D.ρ = NCL.matH W) {T : Fin n → MvPolynomial (Fin n) ℂ} (h : AppendixB.Equi D T) : Equivar W T := fun w x => by
  have := h w x
  rwa [NRK2.act_cmat hρ, NRK2.act_cmat hρ] at this

theorem ups_of (hρ : D.ρ = NCL.matH W) {E : (Fin n → MvPolynomial (Fin n) ℂ) →ₗ[ℂ] ℂ} (hE : IsUps W v E) {T : Fin n → MvPolynomial (Fin n) ℂ}
    (hT : AppendixB.Equi D T) {e : ℂ} (h : AppendixB.Line (cv v) T e) : E T = e := by
  obtain ⟨l, hl⟩ := line_scalars h
  rw [hE T (equi_iff hρ hT) _ _ hl, add_sub_cancel_right]

theorem line_ups (H : EndNode W α s a t v) (hρ : D.ρ = NCL.matH W) {E : (Fin n → MvPolynomial (Fin n) ℂ) →ₗ[ℂ] ℂ} (hE : IsUps W v E)
    {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : AppendixB.Equi D T) : AppendixB.Line (cv v) T (E T) := by
  obtain ⟨l, m, h⟩ := scalars_exist H (equi_iff hρ hT)
  have h1 := scalars_line h
  rwa [← ups_of hρ hE hT h1] at h1

theorem vert (H : EndNode W α s a t v) (hρ : D.ρ = NCL.matH W) : NRK2.Vert D (cv v) := by
  obtain ⟨κ, hκ, hv⟩ := cv_oc H
  rw [hv]; exact vert_smul (NRK2.vert_oc H.roots hρ a) hκ

theorem f1_eq (D : NCL.Dat (Fin n) W) : f1 n = C 2 * AppendixB.q D := MvPolynomial.funext fun x => by
  rw [map_mul, eval_C, AppendixB.q, D.p_one]; simp [f1, dotProduct, pow_two]; ring

theorem f1_mem (D : NCL.Dat (Fin n) W) (m : ℕ) : f1 n ^ m ∈ NRK2.Inv D.p (2 * m) := by
  rw [f1_eq D, mul_pow, ← map_pow, ← smul_eq_C_mul]
  exact (NRK2.Inv D.p _).smul_mem _ (AppendixB.qp D m)

end tools

theorem get (H : EndNode W α s a t v) : ∃ (_ : Fintype W) (D : NCL.Dat (Fin n) W), D.ρ = NCL.matH W := by
  have := H.group.fin
  let F := Fintype.ofFinite W
  obtain ⟨c, hc, -⟩ := sys_cox H.roots
  obtain ⟨D, -, hρ, -⟩ := PARKRANGE.get_dat H.group hc
  exact ⟨F, D, hρ⟩

theorem f1_v (H : EndNode W α s a t v) : eval (cv v) (f1 n) = 1 := by
  rw [← cv_one H]; simp [f1, dotProduct, pow_two]

/-! ## The rules (B.2) -/
theorem product_rules (H : EndNode W α s a t v) {E : (Fin n → MvPolynomial (Fin n) ℂ) →ₗ[ℂ] ℂ} (hE : IsUps W v E) :
    (∀ p p' : MvPolynomial (Fin n) ℂ, ∀ k k', p.IsHomogeneous k → p'.IsHomogeneous k' → Invt W p → Invt W p' →
      E (fun j => p' * grad p j) = eval (cv v) p' * E (grad p) ∧
      E (grad (p' * p)) = eval (cv v) p' * E (grad p) + eval (cv v) p * E (grad p')) ∧
    E (grad (f1 n)) = 0 ∧ eval (cv v) (f1 n) = 1 ∧ (∀ m, E (grad (f1 n ^ m)) = 0) ∧
    ∀ (m : ℕ) (p : MvPolynomial (Fin n) ℂ) (k : ℕ), p.IsHomogeneous k → Invt W p → E (grad (f1 n ^ m * p)) = E (grad p) := by
  obtain ⟨_, D, hρ⟩ := get H
  have hx := vert H hρ
  have h1 : ∀ p p' : MvPolynomial (Fin n) ℂ, ∀ k k', p.IsHomogeneous k → p'.IsHomogeneous k' → Invt W p → Invt W p' →
      E (fun j => p' * grad p j) = eval (cv v) p' * E (grad p) ∧
      E (grad (p' * p)) = eval (cv v) p' * E (grad p) + eval (cv v) p * E (grad p') := fun p p' k k' h1 h2 h3 h4 => by
    have m1 := (inv_iff hρ).mpr ⟨h1, h3⟩
    have m2 := (inv_iff hρ).mpr ⟨h2, h4⟩
    have l1 := line_ups H hρ hE (AppendixB.equi_grad m1)
    have l2 := line_ups H hρ hE (AppendixB.equi_grad m2)
    refine ⟨ups_of hρ hE (fun w z => ?_) (l1.weight (AppendixB.perp_inv hx m2)), ups_of hρ hE (AppendixB.equi_grad (NRK2.Inv.mul m2 m1)) (AppendixB.line_prod hx m2 m1 l2 l1)⟩
    have e1 := AppendixB.equi_grad m1 w z
    have e2 : ∀ y : Fin n → ℂ, (fun j => eval y (p' * AppendixB.gr p j)) = eval y p' • fun j => eval y (AppendixB.gr p j) := fun y => funext fun j => by simp
    change (fun j => eval (D.act w z) (p' * AppendixB.gr p j)) = D.act w fun j => eval z (p' * AppendixB.gr p j)
    rw [e2, e2, map_smul, e1, NRK2.inv_of_range m2.2]
  have h2 : ∀ m, E (grad (f1 n ^ m)) = 0 := fun m => by
    have l1 : AppendixB.Line (cv v) (AppendixB.gr (f1 n ^ m)) 0 := by
      have l2 := (AppendixB.line_q hx m).scale (2 ^ m)
      rw [mul_zero] at l2
      convert l2 using 1
      funext j
      rw [f1_eq D, mul_pow, ← map_pow]
      simp only [AppendixB.gr, Pi.smul_apply, pderiv_C_mul, smul_eq_C_mul]
    exact ups_of hρ hE (AppendixB.equi_grad (f1_mem D m)) l1
  refine ⟨h1, by simpa using h2 1, f1_v H, h2, fun m p k hp hi => ?_⟩
  have m1 := (inv_iff hρ).mp (f1_mem D m)
  rw [(h1 p (f1 n ^ m) k (2 * m) hp m1.1 hi m1.2).2, h2, map_pow, f1_v H]; ring

/-! ## The Laplace operator -/
theorem laplace_powers (H : EndNode W α s a t v) (m : ℕ) : lapl (f1 n ^ (m + 1)) = C (2 * (m + 1) * (2 * (m + 1) + n - 2) : ℂ) * f1 n ^ m := by
  obtain ⟨_, D, hρ⟩ := get H
  change NRK2.lap _ = _
  rw [f1_eq D, mul_pow, ← map_pow, AppendixB.lap_C_mul, AppendixB.lap_qpow, mul_pow, ← map_pow, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
  congr 2; ring

/-- a harmonic invariant of the second degree exists -/
theorem harmonic_exists (H : EndNode W α s a t v) (hn : 3 ≤ n) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hf : BasicInv (cx W) f d) (hd : Monotone d) :
    ∃ F : MvPolynomial (Fin n) ℂ, F.IsHomogeneous (d ⟨1, by omega⟩) ∧ Invt W F ∧ RealPol F ∧ F ≠ 0 ∧ lapl F = 0 := by
  obtain ⟨c, hc, -⟩ := sys_cox H.roots
  obtain ⟨_, D, hρ⟩ := get H
  obtain ⟨-, b0, b1, -⟩ := TextFacts.facts_one H.group hc hn hf hd
  obtain ⟨σ, hσ⟩ := degrees_perm (crg H.group hc) ⟨f, hf⟩ ⟨D.p, TextFacts.dat_basic hρ⟩
  obtain ⟨o, ho, hmin, h3⟩ := AppendixB.exists_second D (by omega)
  have e1 : D.d o = d ⟨1, by omega⟩ := by
    refine le_antisymm ?_ ?_
    · have h4 := hmin (σ.symm ⟨1, by omega⟩) fun h => by
        have h5 := D.d_one
        rw [← h, hσ, Equiv.apply_symm_apply] at h5
        have := b1 ⟨1, by omega⟩ le_rfl; omega
      rwa [hσ (σ.symm _), Equiv.apply_symm_apply] at h4
    · rw [hσ]
      refine hd (Fin.le_def.mpr ?_)
      rcases Nat.eq_zero_or_pos (σ o).1 with h0 | h0
      · rw [hσ, (Fin.ext h0 : σ o = ⟨0, by omega⟩), b0] at h3; omega
      · exact h0
  obtain ⟨F, hF, hl, h0, hr⟩ := AppendixB.exists_real_harmonic D (by omega) ho hmin
  obtain ⟨g1, g2⟩ := (inv_iff hρ).mp hF
  exact ⟨F, e1 ▸ g1, g2, (real_iff F).mpr hr, h0, hl⟩

theorem line_smul {x : Fin n → ℂ} {T : Fin n → MvPolynomial (Fin n) ℂ} {N : ℕ} (hT : ∀ j, (T j).IsHomogeneous (N + 1)) {e : ℂ} (h : AppendixB.Line x T e) {κ : ℂ} (hκ : κ ≠ 0) :
    AppendixB.Line (κ • x) T (κ ^ N * e) := by
  obtain ⟨b, h1, h2⟩ := h
  have hd : ∀ u j, NCL.de (κ • x) u (T j) = κ ^ N * NCL.de x u (T j) := fun u j => by
    unfold NCL.de
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [NCL.Dat.hom_eval ((hT j).pderiv (i := k)), Nat.add_sub_cancel, mul_assoc]
  refine ⟨κ ^ N * b, fun j => ?_, fun u hu j => ?_⟩
  · rw [NCL.Dat.hom_eval (hT j), h1, Pi.smul_apply, smul_eq_mul]; ring
  · rw [smul_dotProduct, smul_eq_mul] at hu
    rw [hd, h2 u ((mul_eq_zero.mp hu).resolve_left hκ)]; ring

/-! ## (B.3) and (B.4) -/
theorem harmonic_rules (H : EndNode W α s a t v) (hn : 3 ≤ n) {E : (Fin n → MvPolynomial (Fin n) ℂ) →ₗ[ℂ] ℂ} (hE : IsUps W v E)
    {F : MvPolynomial (Fin n) ℂ} {d : ℕ} (hd : 3 ≤ d) (hF : F.IsHomogeneous d) (hi : Invt W F) (hr : RealPol F) (h0 : F ≠ 0) (hl : lapl F = 0) :
    E (grad F) = -(d * (d + n - 2) / (n - 1) : ℂ) * eval (cv v) F ∧
    (∀ j, (G j F).IsHomogeneous (2 * (d - j)) ∧ Invt W (G j F) ∧ RealPol (G j F)) ∧
    (E (grad (G 1 F)) ≠ 0 ↔ eval (cv v) F ≠ 0) ∧
    ∃ j, 1 ≤ j ∧ j ≤ d - 2 ∧ E (grad (G j F)) ≠ 0 := by
  obtain ⟨_, D, hρ⟩ := get H
  have hx := vert H hρ
  have mF := (inv_iff hρ).mpr ⟨hF, hi⟩
  have hr' := (real_iff F).mp hr
  have lF := line_ups H hρ hE (AppendixB.equi_grad mF)
  have mG : ∀ j, G j F ∈ NRK2.Inv D.p (2 * (d - j)) := fun j => by rw [G_eq]; exact AppendixB.N_mem mF hl j
  have lG := fun j => line_ups H hρ hE (AppendixB.equi_grad (mG j))
  obtain ⟨hu, huu⟩ := root_perp H
  have hu0 : NCL.ac α t ≠ 0 := fun h => by rw [h, zero_dotProduct] at huu; exact zero_ne_one huu
  have hG1 := lG 1
  rw [G_eq] at hG1
  have hiff := AppendixB.eps_iff hn hx mF (by omega) hl hu hu0 lF hG1
  have hreal : ∀ (j : ℕ) (p : MvPolynomial (Fin n) ℂ), AppendixB.IsReal p → AppendixB.IsReal (AppendixB.N j p) := fun j => by
    induction j with
    | zero => intro p hp; change MvPolynomial.map _ (p * p) = p * p; rw [map_mul, hp]
    | succ j ih => intro p hp; exact AppendixB.IsReal.sum fun i _ => ih _ (hp.pderiv i)
  refine ⟨?_, fun j => ⟨(mG j).1, ((inv_iff hρ).mp (mG j)).2, (real_iff _).mpr (by rw [G_eq]; exact hreal j F hr')⟩, by rw [G_eq]; exact hiff.2, ?_⟩
  · have h1 := AppendixB.harmonic_eps hx mF (by omega) hl lF
    rw [cv_one H, div_one] at h1
    have hn1 : (n : ℂ) - 1 ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast (by omega : n ≠ 1)
    change E (AppendixB.gr F) = _
    field_simp
    linear_combination h1
  · obtain ⟨j, j1, j2, ⟨e, he, hle⟩, -⟩ := AppendixB.exists_norm hn H.roots H.group hρ H.ne H.only mF hd hl h0 hr'
    refine ⟨j, j1, j2, ?_⟩
    obtain ⟨κ, hκ, hv⟩ := cv_oc H
    have hh : ∀ i, (AppendixB.gr (AppendixB.N j F) i).IsHomogeneous (2 * (d - j) - 2 + 1) := fun i => by
      have := (AppendixB.N_mem mF hl j).1.pderiv (i := i)
      rwa [show 2 * (d - j) - 1 = 2 * (d - j) - 2 + 1 by omega] at this
    have h1 := line_smul hh hle hκ
    rw [← hv, ← G_eq] at h1
    change E (AppendixB.gr (G j F)) ≠ 0
    rw [ups_of hρ hE (AppendixB.equi_grad (mG j)) h1]
    exact mul_ne_zero (pow_ne_zero _ hκ) he

/-! ## Invariants of degree three -/
theorem cubic_rules (H : EndNode W α s a t v) (hn : 3 ≤ n) {E : (Fin n → MvPolynomial (Fin n) ℂ) →ₗ[ℂ] ℂ} (hE : IsUps W v E)
    {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hf : BasicInv (cx W) f d) (hd : Monotone d)
    {ψ : MvPolynomial (Fin n) ℂ} (hψ : ψ.IsHomogeneous 3) (hi : Invt W ψ) :
    lapl ψ = 0 ∧ (ψ ≠ 0 → d ⟨1, by omega⟩ = 3 ∧ (RealPol ψ → eval (cv v) ψ ≠ 0 ∧ E (grad ψ) ≠ 0)) := by
  obtain ⟨c, hc, -⟩ := sys_cox H.roots
  obtain ⟨_, D, hρ⟩ := get H
  obtain ⟨-, b0, b1, -, -, -, low⟩ := TextFacts.facts_one H.group hc hn hf hd
  have cxi : ∀ {p : MvPolynomial (Fin n) ℂ}, Invt W p → ∀ (w : cx W) x, eval (mat w *ᵥ x) p = eval x p := fun h w x => by
    obtain ⟨w, rfl⟩ := e_surj w; exact h w x
  have m3 := (inv_iff hρ).mpr ⟨hψ, hi⟩
  have ml := NRK2.lap_mem (D := D) (NRK2.inv_of_range m3.2) m3.1
  have l0 : lapl ψ = 0 := by
    obtain ⟨g1, g2⟩ := (inv_iff hρ).mp ml
    exact (low _ 1 g1 (cxi g2)).1 rfl
  refine ⟨l0, fun h0 => ⟨?_, fun hr => ?_⟩⟩
  · have h1 := b1 ⟨1, by omega⟩ le_rfl
    by_contra h2
    obtain ⟨a, ha, ho⟩ := (low ψ 3 hψ (cxi hi)).2.2 (by omega)
    exact h0 (by rw [ha, ho (by decide), map_zero, zero_mul])
  · obtain ⟨r1, -, r3, j, j1, j2, j3⟩ := harmonic_rules H hn hE le_rfl hψ hi hr h0 l0
    obtain rfl : j = 1 := by omega
    have h1 := r3.mp j3
    refine ⟨h1, ?_⟩
    rw [r1]
    have hn1 : (n : ℂ) - 1 ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast (by omega : n ≠ 1)
    refine mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (by norm_num) ?_) hn1)) h1
    have : ((3 : ℕ) : ℂ) + n - 2 = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [this]; exact_mod_cast (by omega : n + 1 ≠ 0)

end StrongParking.TextHarmonic
