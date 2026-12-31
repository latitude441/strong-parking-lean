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
# Proposition B.1

This file proves Proposition B.1. It has the plan of the printed proof (a hyperplane of maps without a system, an
even and an odd case), but a generic zero over a function field replaces the incidence variety; see THE LEAN PROOF. The statement is the one of `Statements.lean`. The file does not use the other proof of
Proposition B.1 in the library; it uses library theorems for other statements.

=== NOTATION
V = ℂ^n. W ⊂ GL_n(ℂ) is a finite irreducible reflection group with the degrees d_1 <= .. <= d_n and the codegrees d*_i. (D) says that
d_i + d*_i = h for all i, h = d_n. f_1, .., f_n are basic invariants, π = (f_1, .., f_n) is the orbit map, J its Jacobian matrix, and
ξ_i are the basic equivariant fields. s is a point of ℂ^n and e_n the last unit vector. U(s) and E(x) are the matrices of Lemma 4.6 with
J(x) E(x) = U(π(x)). The roots of s are the zeros t of det(U(s) + t), with the multiplicity m_t. λ*s = (λ^{d_i} s_i)_i. ℓ is the
reflection length. A system of degree D is an equivariant map T : V -> V whose coordinates are homogeneous of degree D and which has
only the zero 0; V^T is the set of its fixed points, and T is reduced if all fixed points are simple. Park_c(k) is the set of the pairs
(u W_{Fix(v_0)}; v_0, .., v_k) with v_0 .. v_k = c and Σ ℓ(v_i) = ℓ(c), and g is its rotation. All numbers of statements and formulas
are the numbers of the paper "The Strong Parking Conjecture for reflection groups".

=== HAND PROOF
Notation of Appendix B. (.,.) is the bilinear extension of the invariant scalar product, f_1(x) = (x, x), and d = d_2 is the least
degree of a basic invariant after f_1. v is a real vector of length 1 orthogonal to all simple roots except the one of an end
node of the diagram. For an equivariant homogeneous map T one has T(v) = λ v, and dT(v) is a scalar μ on the orthogonal space of v.
Put Υ(T) = μ - λ and ε(p) = Υ(grad p) for an invariant p. Then Υ(p' grad p) = p'(v) ε(p), ε(p'p) = p'(v) ε(p) + p(v) ε(p'), and
ε(f_1^m) = 0. If T is a system with Υ(T) = 0, then a multiple of v is a fixed point of T at which dT has the eigenvalue 1, so T is not
reduced (R4). So it is enough to find a system in the kernel of Υ on a suitable space ℬ of equivariant maps of degree kh + 1.

The space ℬ. For kh even put ψ = 1. For kh odd, h is odd and d = 3; take a real invariant cubic ψ with ψ(v) = 1 and
ε(ψ) not 0 (Sections B.2 and B.4). Put 2a = kh + 2 - deg ψ. By (R1) a >= d in the even case and a >= 2 in the odd case. ℬ is spanned by the
gradients of the invariants of degree kh + 2 and the maps ψ grad p, p an invariant of degree 2a. It contains also
p grad ψ = grad(ψ p) - ψ grad p. Take a harmonic invariant F of degree d. For 1 <= j <= d - 2
let G_j be the sum of the squares of the partial derivatives of F of the order j; it has the degree 2(d - j). By (B.4) there is such
a j with ε(G_j) not 0, and ε(G_1) is not 0 if and only if F(v) is not 0. Put G = f_1^{a-d+j} G_j. Then deg G = 2a and Υ(ψ grad G) = ε(G) = ε(G_j) is not 0.

Suppose that ℋ = ker(Υ on ℬ) contains no system. ℬ contains a system. So by the count of dimensions (3) of Section B.3 there is an
irreducible cone 𝒦, in which each element of ℋ has a zero besides 0, such that at a general point y of 𝒦 the dimension of 𝒦 is at least dim ℬ(y), and there is a
vector ν with Υ(T) = (ν, T(y)) for all T in ℬ. In particular ψ(y)(ν, grad G(y)) is not 0.

Case kh even. For each invariant p of degree 2a the map grad(ε(G) p - ε(p) G) is in ℋ. By (2) of Section B.3 and Euler's formula
    ε(G) p(y) = ε(p) G(y).
For p = f_1^a, ε(p) = 0 gives f_1(y) = 0, since ε(G) is not 0. The exponent a - d + j of f_1 in G is positive, so G(y) = 0, and then every
invariant p of degree 2a vanishes at y. If a - d + j >= 2, then also grad G(y) = 0, a contradiction. So a = d and j = 1, and F(v) is not 0.
The invariant F² has the degree 2a, so F(y)² = 0 and grad(F²)(y) = 2F(y) grad F(y) = 0. But
(ν, grad(F²)(y)) = Υ(grad F²) = ε(F²) = 2 F(v) ε(F) is not 0. This is a contradiction.

Case kh odd. The formula for T = p grad ψ reads
    p(y)(ν, grad ψ(y)) = p(v) ε(ψ).
For p = f_1^a this gives that f_1(y) and (ν, grad ψ(y)) are not 0. For p = G, compared with p = f_1^a, it gives G = G(v) f_1^a on 𝒦 (with
f_1(v) = 1), by density of the general points. Also ψ grad(f_1^a) is in ℋ, and its value at y is a nonzero multiple of y, so (ν, y) = 0
and y is in ℬ(y). For odd d_i use grad(f_1^{(kh+2-d_i)/2} f_i), and for even d_i use ψ grad(f_1^{(2a-d_i)/2} f_i); here d_i <= h - 1 <= 2a.
Modulo ℂy their values at y are nonzero multiples of grad f_i(y). So by (R3) ℬ(y) is the smallest intersection of mirrors
that contains y. By finiteness and irreducibility it is, for general y, the smallest such space Y that contains 𝒦. The bound for
the dimensions gives 𝒦 = Y. The form is nondegenerate on Y; replace ν by its orthogonal projection to Y, which does not change the
values (ν, T(y)). Differentiate G = G(v) f_1^a on Y along ν:
    (ν, grad G(y)) = 2a G(v) f_1(y)^{a-1} (ν, y) = 0,
since grad f_1(y) = 2y. This is a contradiction. So ℋ contains a system, and it is not reduced.

=== THE LEAN PROOF
`Line` and `line_basic` to `line_pad` describe the vertex line; `family`, `generic`, `potentials`, `gradient_system` the count of
dimensions; `even_system` and `odd_system` the two cases; `singular` and `finish` the singular fixed point; `higher` is n >= 3.
- The incidence count is replaced by a generic zero over a function field: a family of systems without a common generic system has
  a zero with coordinates in an extension field at which evaluation detects each nonzero value of Υ. The potentials vanish at
  this zero by Euler's formula and by differentiation in the parameters. The bound for the dimension is a bound for
  the transcendence degree.
- The quadratic form is half of the squared length, and the factors f_1(v) and ψ(v) are kept, not normalized to 1.
- For kh odd the Lean proof takes for ψ an odd harmonic invariant of least degree. It does not need that this degree is 3. The bound
  d_i <= 2a comes from the duality of degrees and codegrees.
- If all degrees are even, the point v and the component G are given directly by the library, with at least two factors f_1.
- The Lean statement has the case n = 2 outside the exact range also. There the argument with the generic zero is applied to the
  two coefficients of the map: the coefficient of the second basic field is divisible by the square of the quadratic form
  (`two_coeff`), which gives a multiple zero in the projective line.

=== FIDELITY
The printed statement:
Let $n \ge 3$ and $k \ge 1$. Then there is a system of $(W,k)$ that is not reduced.

The Lean statements in words (these are the words of the list in `Statements.lean`, and names of lemmas in them refer to that list):
* not_reduced_exists_short : Let W be a real reflection group on R^n, c a Coxeter element of order h, m a natural number and k = m + 1, and let not (n = 1, or n = 2 and k = 1, or n = 2, k = 2 and h odd). Then there is a W-equivariant polynomial map T : C^n -> C^n that is homogeneous of degree kh + 1 with only the zero 0 (and the quotient of the polynomial ring by the ideal of the coordinates of T has a finite dimension) such that the ring C[x]/(T_1 - x_1..T_n - x_n) is not reduced.
  It has the type of the theorem not_reduced_exists of the file `Statements.lean`; the last lines of this file check this.

Differences between the Lean statements and the printed statement:
- The Lean theorem has the hypothesis that none of the three cases of Theorem 12.1 holds (`InRange`, with `m + 1` for `k`). For `n ≥ 3` this is true, so the print is the case `n ≥ 3` of the Lean statement.
- `Choice` is "system". "Not reduced" is said of the ring `ℂ[x] / (T_1 - x_1, ..., T_n - x_n)` of the fixed points: this ring is not reduced. It is the same condition, because the derivative of `T - x` is invertible at each fixed point exactly when all fixed points have multiplicity one.
No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
-/

noncomputable section
namespace ShortProofs.SB_1

open MvPolynomial Matrix NCL NCCount NRK2 PARKRANGE
open scoped RealInnerProductSpace

set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

variable {n : ℕ}
private abbrev Pol (n : ℕ) := MvPolynomial (Fin n) ℂ
private abbrev Fields (n : ℕ) := Fin n → Pol n
private def gr (f : Pol n) : Fields n := fun j => pderiv j f
private def wt (f : Pol n) (T : Fields n) : Fields n := fun j => f * T j
private def IsSys (T : Fields n) := ∀ z : Fin n → ℂ, (∀ j, eval z (T j) = 0) → z = 0

private theorem gr_mul (f g : Pol n) :
    gr (f * g) = wt f (gr g) + wt g (gr f) := by
  funext j
  simp only [gr, wt, Pi.add_apply, Derivation.leibniz, smul_eq_mul]

private def Line (x u : Fin n → ℂ) (T : Fields n) (e : ℂ) : Prop :=
  ∃ b : ℂ, (∀ j, eval x (T j) = b * x j) ∧ ∀ j, de x u (T j) = (e + b) * u j

variable {x u : Fin n → ℂ} {T U : Fields n} {e e' : ℂ}

private theorem Line.plus (h : Line x u T e) (k : Line x u U e') :
    Line x u (T + U) (e + e') := by
  obtain ⟨a, ha, ha'⟩ := h
  obtain ⟨b, hb, hb'⟩ := k
  refine ⟨a+b, fun j => ?_, fun j => ?_⟩
  · rw [Pi.add_apply, map_add, ha, hb, add_mul]
  · rw [Pi.add_apply, de_add, ha', hb']
    ring

private theorem Line.scale (h : Line x u T e) (c : ℂ) :
    Line x u (c • T) (c * e) := by
  obtain ⟨a, ha, ha'⟩ := h
  refine ⟨c*a, fun j => ?_, fun j => ?_⟩
  · rw [Pi.smul_apply, smul_eq_C_mul, map_mul, eval_C, ha, mul_assoc]
  · rw [Pi.smul_apply, smul_eq_C_mul, de_mul, de_C, eval_C, ha']
    ring

private theorem Line.weight (h : Line x u T e) {f : Pol n} (hf : de x u f = 0) :
    Line x u (wt f T) (eval x f * e) := by
  obtain ⟨b, hb, hb'⟩ := h
  refine ⟨eval x f * b, fun j => ?_, fun j => ?_⟩
  · rw [wt, map_mul, hb, mul_assoc]
  · rw [wt, de_mul, hf, hb']
    ring

variable {W : Type} [Group W] [Fintype W] {D : Dat (Fin n) W} {s : W}
variable {f g ψ : Pol n} {L r k : ℕ}

private theorem perp_inv (hu : D.Rt x s u) (hf : f ∈ Inv D.p k) :
    de x u f = 0 := by
  have hz := Dat.Rt.perp hu (u := Dat.grad f x) (fun w hw => by
    rw [← D.grad_inv f w (inv_of_range hf.2 w), hw])
  rw [← hz, dotProduct, de]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private theorem line_basic (hx : Vert D x) (hu : D.Rt x s u) (i : Fin n) :
    Line x u (gr (D.p i)) (ee D x u i) := by
  refine ⟨D.d i * eval x (D.p i) / (x ⬝ᵥ x),
    fun j => congrFun (grad_vert hx (D.hom i) (fun w z => D.inv w z i)) j, ?_⟩
  have h := hs_ee hu i
  rw [hs_HH] at h
  exact fun j => congrFun h j

private theorem line_inv (hx : Vert D x) (hu : D.Rt x s u) (hf : f ∈ Inv D.p k) :
    ∃ a, Line x u (gr f) a := by
  have hi : D.Inv x (tr x f) := by
    obtain ⟨p, hp⟩ := hf.2
    change aeval D.p p = f at hp
    rw [← hp]
    exact Dat.Inv.tr
  obtain ⟨l, hl⟩ := Dat.hs_root hi hu
  rw [hs_HH] at hl
  let b := (k : ℂ) * eval x f / (x ⬝ᵥ x)
  refine ⟨l-b, b, fun j => congrFun (grad_vert hx hf.1 (inv_of_range hf.2)) j, ?_⟩
  rw [sub_add_cancel]
  exact fun j => congrFun hl j

private abbrev q (D : Dat (Fin n) W) := D.p D.one

private theorem qp (D : Dat (Fin n) W) (a : ℕ) : q D ^ a ∈ Inv D.p (2*a) := by
  have h := Inv.pow (gen' D.hom D.one) a
  rw [D.d_one] at h
  exact h

private theorem qx (hx : Vert D x) : eval x (q D) ≠ 0 := by
  rw [q, D.p_one]
  exact div_ne_zero hx.1 two_ne_zero

private theorem line_prod (hu : D.Rt x s u) {m : ℕ} (hf : f ∈ Inv D.p k)
    (hg : g ∈ Inv D.p m) (h : Line x u (gr f) e) (h' : Line x u (gr g) e') :
    Line x u (gr (f*g)) (eval x f * e' + eval x g * e) := by
  rw [gr_mul]
  exact (h'.weight (perp_inv hu hf)).plus (h.weight (perp_inv hu hg))

private theorem line_q (hx : Vert D x) (hu : D.Rt x s u) (a : ℕ) :
    Line x u (gr (q D ^ a)) 0 := by
  induction a with
  | zero => exact ⟨0, by simp [gr], by simp [gr, de]⟩
  | succ a ih =>
    have h := line_prod hu (qp D a) (gen' D.hom D.one) ih (line_basic hx hu D.one)
    rw [ee_one hx hu, mul_zero, mul_zero, add_zero] at h
    rw [pow_succ]
    exact h

private theorem line_pad (hx : Vert D x) (hu : D.Rt x s u) (a : ℕ) (i : Fin n) :
    Line x u (gr (q D ^ a * D.p i)) (eval x (q D) ^ a * ee D x u i) := by
  have h := line_prod hu (qp D a) (gen' D.hom i) (line_q hx hu a) (line_basic hx hu i)
  rwa [map_pow, mul_zero, add_zero] at h

/- The two summands of B and its hyperplane. -/
private def spaceB (D : Dat (Fin n) W) (L r : ℕ) (ψ : Pol n) : Submodule ℂ (Fields n) where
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

private theorem in_grad (hf : f ∈ Inv D.p L) : gr f ∈ spaceB D L r ψ :=
  ⟨f, hf, 0, (Inv D.p r).zero_mem, by funext j; simp [gr, wt]⟩

private theorem in_twist (hf : f ∈ Inv D.p r) : wt ψ (gr f) ∈ spaceB D L r ψ :=
  ⟨0, (Inv D.p L).zero_mem, f, hf, by funext j; simp [gr, wt]⟩

private theorem in_reverse (hψ : ψ ∈ Inv D.p k) (hf : f ∈ Inv D.p r) (he : k+r=L) :
    wt f (gr ψ) ∈ spaceB D L r ψ := by
  have h : ψ*f ∈ Inv D.p L := he ▸ Inv.mul hψ hf
  have h' : gr (ψ*f) - wt ψ (gr f) ∈ spaceB D L r ψ :=
    (spaceB D L r ψ).sub_mem (in_grad h) (in_twist hf)
  rwa [gr_mul, add_sub_cancel_left] at h'

private theorem bhom (hψ : ψ ∈ Inv D.p k) (he : k+r=L) (hr : 0 < r)
    (hT : T ∈ spaceB D L r ψ) (j : Fin n) : (T j).IsHomogeneous (L-1) := by
  obtain ⟨f, hf, g, hg, rfl⟩ := hT
  have h := IsHomogeneous.mul hψ.1 (hg.1.pderiv (i := j))
  rw [show k+(r-1) = L-1 by omega] at h
  exact (homogeneousSubmodule (Fin n) ℂ (L-1)).add_mem (hf.1.pderiv (i := j)) h

private theorem bequiv (hψ : ψ ∈ Inv D.p k) (hT : T ∈ spaceB D L r ψ) (w : W) (z : Fin n → ℂ) :
    (fun j => eval (D.act w z) (T j)) = D.act w (fun j => eval z (T j)) := by
  obtain ⟨f, hf, g, hg, rfl⟩ := hT
  have hv (y : Fin n → ℂ) : (fun j => eval y ((gr f + wt ψ (gr g)) j)) =
      Dat.grad f y + eval y ψ • Dat.grad g y := by
    funext j
    simp [gr, wt, Dat.grad]
  rw [hv, hv, map_add, map_smul, inv_of_range hψ.2,
    D.grad_inv f w (inv_of_range hf.2 w), D.grad_inv g w (inv_of_range hg.2 w)]

private def kerB (D : Dat (Fin n) W) (L r : ℕ) (ψ : Pol n) (x u : Fin n → ℂ) :
    Submodule ℂ (Fields n) where
  carrier := {T | T ∈ spaceB D L r ψ ∧ Line x u T 0}
  zero_mem' := ⟨(spaceB D L r ψ).zero_mem, 0, by simp, by simp [de]⟩
  add_mem' := by
    intro _ _ a b
    exact ⟨(spaceB D L r ψ).add_mem a.1 b.1, by simpa using Line.plus a.2 b.2⟩
  smul_mem' := by
    intro c _ a
    exact ⟨(spaceB D L r ψ).smul_mem c a.1, by simpa using Line.scale a.2 c⟩

private theorem adjust (hT : T ∈ spaceB D L r ψ) (h : Line x u T e)
    (hU : U ∈ spaceB D L r ψ) (h' : Line x u U e') (hne : e' ≠ 0) :
    T + (-(e/e')) • U ∈ kerB D L r ψ x u := by
  refine ⟨(spaceB D L r ψ).add_mem hT ((spaceB D L r ψ).smul_mem _ hU), ?_⟩
  have hh := h.plus (h'.scale (-(e/e')))
  rwa [neg_mul, div_mul_cancel₀ _ hne, add_neg_cancel] at hh

section Generic

variable {ι : Type} [Fintype ι]
private abbrev tau (i : ι) := algebraMap (MvPolynomial ι ℂ) (Om ι) (X i)
private def Van (A : ι → Fields n) (y : Fin n → Om ι) :=
  ∀ j, ∑ i, tau i * aeval y (A i j) = 0

private theorem generic {A : ι → Fields n} (h : ∀ t : ι → ℂ, ¬ IsSys (∑ i, t i • A i)) :
    ∃ y, y ≠ 0 ∧ Van A y := by
  apply generic_zero A
  intro t
  by_contra hn
  apply h t
  intro z hz
  by_contra hne
  exact hn ⟨z, hne, fun j => by
    simpa only [Finset.sum_apply, Pi.smul_apply, map_sum, smul_eval] using hz j⟩

/-- Euler's formula followed by differentiation with respect to one parameter. -/
private theorem potentials {A : ι → Fields n} {y : Fin n → Om ι}
    (hy : Van A y) (hL : 0 < L) (p : ι → Pol n)
    (hp : ∀ i, (p i).IsHomogeneous L) (ha : ∀ i, A i = gr (p i)) (i : ι) :
    aeval y (p i) = 0 := by
  classical
  have hz : ∑ b, tau b * aeval y (p b) = 0 := by
    apply mul_left_cancel₀ (show (L : Om ι) ≠ 0 by exact_mod_cast hL.ne')
    rw [mul_zero, Finset.mul_sum]
    have h (b : ι) : (L : Om ι) * (tau b * aeval y (p b)) =
        ∑ j, tau b * aeval y (A b j) * y j := by
      rw [mul_left_comm, ← euler_aeval (hp b), Finset.mul_sum, ha]
      exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
    simp only [h]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => by rw [← Finset.sum_mul, hy j, zero_mul]
  obtain ⟨δ, hδ⟩ := exists_der i
  have dh := congrArg δ hz
  rw [map_sum, map_zero] at dh
  simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib] at dh
  have h1 : ∑ b, tau b * δ (aeval y (p b)) = 0 := by
    simp only [der_aeval, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj := hy j
    simp only [ha, gr] at hj
    rw [← Finset.sum_mul, hj, zero_mul]
  rw [h1, zero_add, Finset.sum_eq_single i] at dh
  · simpa [tau, hδ] using dh
  · intro b _ hb
    rw [tau, hδ, pderiv_X_of_ne hb, map_zero, mul_zero]
  · simp

/-- Part (4) of the incidence argument, using only the products gᵢ fᵢ. -/
private theorem gradient_system (D : Dat (Fin n) W) {M : ℕ} (hM : 1 ≤ M) :
    ∃ f ∈ Inv D.p (M*D.h+2), IsSys (gr f) := by
  classical
  let p := fun i => gM D M i * D.p i
  have hp : ∀ i, p i ∈ Inv D.p (M*D.h+2) := fun i =>
    (eM_ge D hM i) ▸ Inv.mul (gM_mem D M i) (gen' D.hom i)
  let A := fun i => gr (p i)
  have ha : ∀ i j, (A i j).IsHomogeneous (M*D.h+1) := fun i j => (hp i).1.pderiv (i := j)
  by_contra hc
  obtain ⟨y, hy, hz⟩ := generic (A := A) (fun t ht => by
    refine hc ⟨∑ i, t i • p i, Submodule.sum_mem _ (fun i _ =>
      (Inv D.p _).smul_mem _ (hp i)), ?_⟩
    have he : gr (∑ i, t i • p i) = ∑ i, t i • A i := by
      funext j
      simp only [gr, A, Finset.sum_apply, Pi.smul_apply, map_sum, smul_eq_C_mul, pderiv_C_mul]
    rwa [he])
  have hv := potentials hz (L := M*D.h+2) (by omega) p (fun i => (hp i).1) (fun _ => rfl)
  let S := TH D.p (gM D M)
  refine no_line _ (tau_indep _) A S (M*D.h+1) ha (TH_homM D hM (gM_mem D M)) y hy hz
    (fun i => if aeval y (gM D M i) = 0 then 0 else 1) ?_ 1 0 ?_
  · intro j
    rw [show S j = ∑ i, gM D M i * pderiv j (D.p i) from rfl, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := hv i
    rw [show p i = gM D M i * D.p i from rfl, map_mul] at hi
    by_cases h : aeval y (gM D M i) = 0
    · rw [ite_eq_left h, map_mul, h, zero_mul, zero_mul]
    · have h0 := (mul_eq_zero.mp hi).resolve_left h
      rw [ite_eq_right h, one_mul]
      simp only [A, gr, p, Derivation.leibniz, smul_eq_mul, map_add, map_mul, h0, zero_mul, add_zero]
  · intro z hz'
    exact gM_zero D M z fun j => by simpa [S] using hz' j

private def ev {K : Type} [Field K] [Algebra ℂ K] (y : Fin n → K) (T : Fields n) :
    Fin n → K := fun j => aeval y (T j)

private theorem ev_adj {K : Type} [Field K] [Algebra ℂ K] (y : Fin n → K) (T U : Fields n) (c : ℂ) :
    ev y (T + c • U) = ev y T + algebraMap ℂ K c • ev y U := by
  funext j
  simp only [ev, Pi.add_apply, Pi.smul_apply, smul_eq_C_mul, map_add, map_mul, aeval_C, smul_eq_mul]

private theorem ev_wt {K : Type} [Field K] [Algebra ℂ K] (y : Fin n → K) (p : Pol n) (T : Fields n) :
    ev y (wt p T) = aeval y p • ev y T := by
  funext j
  exact map_mul (aeval y) p (T j)

private theorem qpow_deriv {K : Type} [Field K] [Algebra ℂ K] (y : Fin n → K)
    (D : Dat (Fin n) W) (b : ℕ) (j : Fin n) :
    aeval y (pderiv j (q D ^ b)) = (b * aeval y (q D) ^ (b-1)) * y j := by
  have hj : aeval y (pderiv j (q D)) = y j := by rw [q, NRK2.pderiv_one, aeval_X]
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      map_pow, hj, ih, Nat.succ_sub_one, Nat.cast_succ]
    cases b with
    | zero => simp
    | succ b =>
      rw [Nat.succ_sub_one, pow_succ]
      ring

private theorem ev_pad {K : Type} [Field K] [Algebra ℂ K] (y : Fin n → K)
    (D : Dat (Fin n) W) (b : ℕ) (i : Fin n) :
    ev y (gr (q D ^ b * D.p i)) =
      aeval y (q D) ^ b • ev y (gr (D.p i)) +
        (aeval y (D.p i) * (b * aeval y (q D) ^ (b-1))) • y := by
  funext j
  simp only [ev, gr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Derivation.leibniz,
    map_add, map_mul, map_pow, qpow_deriv, mul_assoc]

private def matE (A : ι → Fields n) (y : Fin n → Om ι) : Matrix (Fin n) ι (Om ι) :=
  Matrix.of fun j a => aeval y (A a j)

private def Spans (H : Submodule ℂ (Fields n)) (A : ι → Fields n) :=
  ∀ T ∈ H, ∃ t : ι → ℂ, ∑ a, t a • A a = T

private theorem spans_ev {H : Submodule ℂ (Fields n)} {A : ι → Fields n}
    (hs : Spans H A) (y : Fin n → Om ι) (hT : T ∈ H) :
    ev y T ∈ LinearMap.range (matE A y).mulVecLin := by
  obtain ⟨t, rfl⟩ := hs _ hT
  refine ⟨fun a => algebraMap ℂ _ (t a), ?_⟩
  funext j
  change (matE A y *ᵥ _) j = aeval y ((∑ a, t a • A a) j)
  simp only [mulVec, dotProduct, matE, of_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_C_mul, map_sum, map_mul, aeval_C]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

private theorem family (H : Submodule ℂ (Fields n)) (m : ℕ)
    (hh : ∀ T ∈ H, ∀ i, (T i).IsHomogeneous m)
    (hn : ¬ ∃ T ∈ H, IsSys T) :
    ∃ (N : ℕ) (A : Fin N → Fields n) (y : Fin n → Om (Fin N)),
      (∀ a, A a ∈ H) ∧ Spans H A ∧ y ≠ 0 ∧ Van A y := by
  have h1 : (Submodule.pi Set.univ fun _ : Fin n => homogeneousSubmodule (Fin n) ℂ m).FG :=
    Submodule.fg_pi fun _ => homogeneousSubmodule_fg (Fin n) ℂ _
  have h2 : H.FG := isNoetherian_submodule.mp (isNoetherian_of_fg_of_noetherian _ h1) _
    fun T hT j _ => hh T hT j
  obtain ⟨N, A, hA⟩ := Submodule.fg_iff_exists_fin_generating_family.mp h2
  have hm : ∀ a, A a ∈ H := fun a => hA ▸ Submodule.subset_span ⟨a, rfl⟩
  obtain ⟨y, hy, hz⟩ := generic (A := A) (fun t ht =>
    hn ⟨∑ i, t i • A i, H.sum_mem (fun a _ => H.smul_mem (t a) (hm a)), ht⟩)
  refine ⟨N, A, y, hm, ?_, hy, hz⟩
  intro T hT
  rw [← hA] at hT
  exact (Submodule.mem_span_range_iff_exists_fun ℂ).mp hT

/-- Evaluation separates a field with nonzero functional from the kernel. -/
private theorem detects {A : ι → Fields n} {y : Fin n → Om ι}
    (hy : y ≠ 0) (hz : Van A y) (_hL : 0 < L)
    (ha : ∀ a j, (A a j).IsHomogeneous (L-1))
    (hs : Spans (kerB D L r ψ x u) A)
    (hS : ∃ S ∈ spaceB D L r ψ, IsSys S ∧ ∃ b, Line x u S b)
    (hT : T ∈ spaceB D L r ψ) (hh : ∀ j, (T j).IsHomogeneous (L-1))
    (ht : Line x u T e) (he : e ≠ 0) : ev y T ∉ LinearMap.range (matE A y).mulVecLin := by
  rintro ⟨v, h0⟩
  obtain ⟨S, hS, hsys, b, hb⟩ := hS
  obtain ⟨t, ht'⟩ := hs _ (adjust hS hb hT ht he)
  refine no_line _ (tau_indep _) A T (L-1) ha hh y hy hz v ?_ (b/e) t ?_
  · intro j
    change ev y T j = _
    rw [← h0]
    change ∑ i, aeval y (A i j) * v i = _
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · intro z hz'
    apply hsys z
    intro j
    have h := congrArg (fun F : Fields n => eval z (F j)) ht'
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, map_add, map_sum, smul_eval] at h
    linear_combination hz' j - h

end Generic

/-- In the even case the whole space consists of gradients. -/
private theorem even_system {M : ℕ} (hM : 1 ≤ M)
    (hx : Vert D x) (hu : D.Rt x s u) {l : Fin n}
    (hl : Even (D.d l)) (hel : ee D x u l ≠ 0)
    (hpar : Even (M*D.h+2)) (hle : D.d l + 2 ≤ M*D.h+2)
    (hborder : D.d l + 2 = M*D.h+2 → ∃ o, D.d o + D.d o = M*D.h+2 ∧
      eval x (D.p o) ≠ 0 ∧ ee D x u o ≠ 0) :
    ∃ T ∈ kerB D (M*D.h+2) (M*D.h+2) 1 x u, IsSys T := by
  classical
  let d := M*D.h+2
  have hd : 0 < d := by unfold d; omega
  change Even d at hpar
  change D.d l + 2 ≤ d at hle
  let H := kerB D d d 1 x u
  have hv : ∀ T ∈ H, ∃ f ∈ Inv D.p d, T = gr f := by
    intro T hT
    obtain ⟨f, hf, g, hg, h⟩ := hT.1
    exact ⟨f+g, (Inv D.p d).add_mem hf hg, by rw [h]; funext j; simp [wt, gr]⟩
  have hh : ∀ T ∈ H, ∀ j, (T j).IsHomogeneous (d-1) := by
    intro T hT j
    obtain ⟨f, hf, rfl⟩ := hv T hT
    exact hf.1.pderiv (i := j)
  by_contra hn
  obtain ⟨N, A, y, ha, hs, hy, hz⟩ := family H (d-1) hh hn
  choose p hp hap using fun i => hv _ (ha i)
  have hpot := potentials hz hd p (fun i => (hp i).1) hap
  have orth : ∀ T ∈ H, ev y T ⬝ᵥ y = 0 := by
    intro T hT
    obtain ⟨t, rfl⟩ := hs _ hT
    have hv' : ev y (∑ i, t i • A i) = ∑ i, algebraMap ℂ (Om (Fin N)) (t i) • ev y (A i) := by
      funext j
      simp only [ev, Finset.sum_apply, Pi.smul_apply, map_sum, smul_eq_C_mul, map_mul,
        aeval_C, smul_eq_mul]
    rw [hv', dotProduct]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [hap, ev, gr, mul_assoc, ← Finset.mul_sum, euler_aeval (hp i).1, hpot, mul_zero]
  have van : ∀ f ∈ Inv D.p d, Line x u (gr f) 0 → aeval y f = 0 := by
    intro f hf ht
    have h := orth _ ⟨in_grad hf, ht⟩
    change ∑ j, aeval y (pderiv j f) * y j = 0 at h
    rw [euler_aeval hf.1] at h
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hd.ne')
  have hS : ∃ S ∈ spaceB D d d 1, IsSys S ∧ ∃ b, Line x u S b := by
    obtain ⟨f, hf, hsys⟩ := gradient_system D hM
    exact ⟨_, in_grad hf, hsys, line_inv hx hu hf⟩
  have det : ∀ f ∈ Inv D.p d, ∀ b, Line x u (gr f) b → b ≠ 0 → ev y (gr f) ≠ 0 :=
    fun _ hf _ hline hne heq => detects hy hz hd (fun i => hh _ (ha i)) hs hS
      (in_grad hf) (fun j => hf.1.pderiv (i := j)) hline hne (by rw [heq]; exact Submodule.zero_mem _)
  obtain ⟨a, ha'⟩ := hpar
  have hq0 : aeval y (q D) = 0 := by
    have hqa : q D ^ a ∈ Inv D.p d := by rw [show d = 2*a by omega]; exact qp D a
    have h := van _ hqa (line_q hx hu a)
    rw [map_pow] at h
    exact eq_zero_of_pow_eq_zero h
  obtain ⟨v, hv'⟩ := hl
  let b := a-v
  have hb : 0 < b := by unfold b; omega
  have hb' : 2*b + D.d l = d := by unfold b; omega
  let G := q D ^ b * D.p l
  have hg : G ∈ Inv D.p d := hb' ▸ Inv.mul (qp D b) (gen' D.hom l)
  have he := mul_ne_zero (pow_ne_zero b (qx hx)) hel
  have hline := line_pad hx hu b l
  have hgy : aeval y G = 0 := by
    unfold G
    rw [map_mul, map_pow, hq0, zero_pow hb.ne', zero_mul]
  have hvan : ∀ f ∈ Inv D.p d, aeval y f = 0 := by
    intro f hf
    obtain ⟨c, hc⟩ := line_inv hx hu hf
    let t := -(c / (eval x (q D) ^ b * ee D x u l))
    have ht : gr (f + t • G) = gr f + t • gr G := by
      funext j
      simp only [gr, Pi.add_apply, Pi.smul_apply, smul_eq_C_mul, map_add, pderiv_C_mul]
    have h' := adjust (r := d) (ψ := 1) (in_grad hf) hc (in_grad hg) hline he
    have hh' := van _ ((Inv D.p d).add_mem hf ((Inv D.p d).smul_mem t hg)) (by rw [ht]; exact h'.2)
    simpa only [map_add, smul_eq_C_mul, map_mul, hgy, mul_zero, add_zero] using hh'
  have hsmall : b ≤ 1 := by
    by_contra h
    apply det _ hg _ hline he
    change ev y (gr (q D ^ b * D.p l)) = 0
    rw [ev_pad, hq0, zero_pow hb.ne', zero_pow (show b-1 ≠ 0 by omega)]
    simp
  obtain ⟨o, ho, hox, hoe⟩ := hborder (by change D.d l + 2 = d; omega)
  have hsquare : D.p o * D.p o ∈ Inv D.p d := by
    change D.d o + D.d o = d at ho
    rw [← ho]
    exact Inv.mul (gen' D.hom o) (gen' D.hom o)
  have hzero := hvan _ hsquare
  rw [map_mul] at hzero
  have hyo : aeval y (D.p o) = 0 := (mul_eq_zero.mp hzero).elim id id
  have hsq := line_prod hu (gen' D.hom o) (gen' D.hom o) (line_basic hx hu o) (line_basic hx hu o)
  apply det _ hsquare _ hsq (by rw [← two_mul]; exact mul_ne_zero two_ne_zero (mul_ne_zero hox hoe))
  funext j
  simp [ev, gr, Derivation.leibniz, hyo]

/-- The dimension argument in basic coordinates on q=1. The derivative image
contains the image of every tangent direction under the basic Jacobian. -/
private theorem tangent {ι : Type} [Fintype ι] {A : ι → Fields n} {y : Fin n → Om ι}
    (hz : Van A y) (hq : aeval y (q D) = 1) (o : Fin n)
    (hfull : ∀ i, ∃ c : Om ι, ev y (gr (D.p i)) - c • ev y (gr (D.p o)) ∈
      LinearMap.range (matE A y).mulVecLin)
    (v : Fin n → Om ι) (hv : y ⬝ᵥ v = 0) :
    ∃ δ : Derivation ℂ (Om ι) (Om ι), ∀ i, δ (aeval y (D.p i)) = ev y (gr (D.p i)) ⬝ᵥ v := by
  classical
  choose δ hδ using (exists_der (ι := ι))
  let J : Matrix (Fin n) (Fin n) (Om ι) := of fun i j => aeval y (pderiv j (D.p i))
  let P : Matrix (Fin n) ι (Om ι) := of fun i a => δ a (aeval y (D.p i))
  let diff (t : ι → Om ι) := ∑ a, t a • δ a
  have hd : ∀ t z, diff t z = ∑ a, t a * δ a z := by
    intro t z
    unfold diff
    rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    rfl
  have hp : ∀ t i, (P *ᵥ t) i = diff t (aeval y (D.p i)) := by
    intro t i
    rw [hd]
    simp only [P, mulVec, dotProduct, of_apply]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have ht : ∀ t b, diff t (tau b) = t b := by
    intro t b
    rw [hd, Finset.sum_eq_single b]
    · rw [tau, hδ, pderiv_X_self, map_one, mul_one]
    · intro a _ ha
      rw [tau, hδ, pderiv_X_of_ne ha.symm, map_zero, mul_zero]
    · simp
  have hone : J D.one = y := by funext j; simp [J, NRK2.pderiv_one]
  have hyy : y ⬝ᵥ y = 2 := by
    have h := euler_aeval (D.hom D.one) y
    rw [D.d_one, show aeval y (D.p D.one) = 1 from hq, mul_one] at h
    rw [← Nat.cast_two, ← h]
    exact Finset.sum_congr rfl fun j _ => by rw [NRK2.pderiv_one, aeval_X]
  have hker : ∀ t, P *ᵥ t = 0 → matE A y *ᵥ t = 0 := by
    intro t ht0
    have hdy := der_zero D.p D.d (fun i => by have := D.d_ge i; omega) D.hom
      (fun z h => D.P_eq_zero (funext h)) (diff t) y (fun i => by rw [← hp]; exact congrFun ht0 i)
    have hdv : ∀ f, diff t (aeval y f) = 0 := fun f => by rw [der_aeval]; simp [hdy]
    funext j
    have h := congrArg (diff t) (hz j)
    rw [map_sum, map_zero] at h
    rw [Pi.zero_apply, ← h]
    simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Derivation.leibniz, hdv, ht, smul_zero, zero_add, smul_eq_mul]
    rfl
  obtain ⟨hr, _⟩ := rank_lemma J y D.one o hone (by rw [hyy]; exact two_ne_zero) (matE A y) P hker
    (fun i => by
      obtain ⟨c,t,h⟩ := hfull i
      exact ⟨c,t,h.symm⟩)
    (fun t => by
      refine ⟨fun j => diff t (y j), ?_, ?_⟩
      · have h := der_aeval (diff t) y (q D)
        rw [hq, Derivation.map_one_eq_zero] at h
        rw [h]
        exact Finset.sum_congr rfl fun j _ => by rw [q, NRK2.pderiv_one, aeval_X]
      · funext i; rw [hp, der_aeval]; rfl)
  obtain ⟨t, ht'⟩ := hr v hv
  exact ⟨diff t, fun i => by rw [← hp, ht']; rfl⟩

private theorem ev_qpow {K : Type} [Field K] [Algebra ℂ K] {y : Fin n → K}
    (hq : aeval y (q D) = 1) (a : ℕ) : ev y (gr (q D ^ a)) = (a : K) • y := by
  funext j
  simp only [ev, gr, Pi.smul_apply, qpow_deriv, smul_eq_mul, hq, one_pow, mul_one]

private theorem odd_system {M a : ℕ} (hM : 1 ≤ M)
    (hx : Vert D x) (hu : D.Rt x s u) {o l : Fin n}
    (hox : eval x (D.p o) ≠ 0) (hoe : ee D x u o ≠ 0)
    (hel : ee D x u l ≠ 0) (ha : 0 < a) (he : D.d o + 2*a = M*D.h+2)
    (hpad : ∀ i, (∃ b, 2*b+D.d i = 2*a) ∨ (∃ b, 2*b+D.d i = M*D.h+2))
    (b : ℕ) (hb : 2*b+D.d l = 2*a) :
    ∃ T ∈ kerB D (M*D.h+2) (2*a) (D.p o) x u, IsSys T := by
  classical
  let B := spaceB D (M*D.h+2) (2*a) (D.p o)
  let H := kerB D (M*D.h+2) (2*a) (D.p o) x u
  have hψ := gen' D.hom o
  have hh : ∀ T ∈ B, ∀ j, (T j).IsHomogeneous (M*D.h+1) :=
    fun _ h => bhom hψ he (by omega) h
  have hS : ∃ S ∈ B, IsSys S ∧ ∃ e, Line x u S e := by
    obtain ⟨f, hf, hsys⟩ := gradient_system D hM
    exact ⟨_, in_grad hf, hsys, line_inv hx hu hf⟩
  let R := wt (q D ^ a) (gr (D.p o))
  let c := eval x (q D ^ a) * ee D x u o
  have hc : c ≠ 0 := by
    unfold c
    rw [map_pow]
    exact mul_ne_zero (pow_ne_zero _ (qx hx)) hoe
  have hR : R ∈ B := in_reverse hψ (qp D a) he
  have hr : Line x u R c := (line_basic hx hu o).weight (perp_inv hu (qp D a))
  let G := q D ^ b * D.p l
  have hg : G ∈ Inv D.p (2*a) := hb ▸ Inv.mul (qp D b) (gen' D.hom l)
  have hG : wt (D.p o) (gr G) ∈ B := in_twist hg
  have hge := (line_pad hx hu b l).weight (perp_inv hu hψ)
  have hne := mul_ne_zero hox (mul_ne_zero (pow_ne_zero b (qx hx)) hel)
  by_contra hn
  obtain ⟨N, A, z, hm, hs, hz, hz'⟩ :=
    family H (M*D.h+1) (fun _ h => hh _ h.1) hn
  have hd : ∀ y : Fin n → Om (Fin N), y ≠ 0 → Van A y →
      ∀ T ∈ B, ∀ e, Line x u T e → e ≠ 0 → ev y T ∉ LinearMap.range (matE A y).mulVecLin :=
    fun _ hy hv _ ht _ ht' hne' => detects hy hv (by omega : 0 < M*D.h+2)
      (fun i => hh _ (hm i).1) hs hS ht (hh _ ht) ht' hne'
  have hqz : aeval z (q D) ≠ 0 := by
    intro h
    apply hd z hz hz' R hR c hr hc
    unfold R
    rw [ev_wt, map_pow, h, zero_pow ha.ne', zero_smul]
    exact Submodule.zero_mem _
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (aeval z (q D))⁻¹ (n := 2) (by norm_num)
  let y := fun j => t * z j
  have hq : aeval y (q D) = 1 := by
    unfold y
    rw [q, hom_aeval (D.hom D.one), D.d_one, ht, inv_mul_cancel₀ hqz]
  have hy : y ≠ 0 := by
    intro hy0
    have h := euler_aeval (D.hom D.one) y
    rw [D.d_one, show aeval y (D.p D.one) = 1 from hq, hy0] at h
    simp at h
  have hv : Van A y := by
    intro j
    have h (i : Fin N) : aeval y (A i j) = t ^ (M*D.h+1) * aeval z (A i j) :=
      hom_aeval (hh _ (hm i).1 j) t z
    simp only [h]
    rw [← mul_zero (t ^ (M*D.h+1)), ← hz' j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hψy : aeval y (D.p o) ≠ 0 := by
    intro h
    apply hd y hy hv _ hG _ hge hne
    rw [ev_wt, h, zero_smul]
    exact Submodule.zero_mem _
  let E := LinearMap.range (matE A y).mulVecLin
  let J := fun i => ev y (gr (D.p i))
  have hRy : ev y R = J o := by
    unfold R J
    rw [ev_wt, map_pow, hq, one_pow, one_smul]
  have hJo : J o ∉ E := hRy ▸ hd y hy hv R hR c hr hc
  let ιc := algebraMap ℂ (Om (Fin N))
  obtain ⟨ν, hν, hν'⟩ := exists_dot (matE A y) (J o)
    (fun t h => hJo ⟨t,h⟩) (ιc c)
  have kill : ∀ v ∈ E, v ⬝ᵥ ν = 0 := by rintro _ ⟨w, rfl⟩; exact hν' w
  have proj : ∀ T ∈ B, ∀ e, Line x u T e → ev y T - ιc (e/c) • J o ∈ E := by
    intro T hT e ht'
    have h := spans_ev hs y (adjust hT ht' hR hr hc)
    rw [ev_adj, hRy, map_neg, neg_smul, ← sub_eq_add_neg] at h
    exact h
  have pair : ∀ T ∈ B, ∀ e, Line x u T e → ev y T ⬝ᵥ ν = ιc e := by
    intro T hT e ht'
    have h := kill _ (proj T hT e ht')
    rw [sub_dotProduct, smul_dotProduct, hν, smul_eq_mul, ← map_mul, div_mul_cancel₀ _ hc] at h
    exact sub_eq_zero.mp h
  -- p grad ψ, first for q^a and then for G
  have hconst : aeval y (D.p l) = ιc (eval x G * ee D x u o) / ιc c := by
    have h := pair _ (in_reverse hψ hg he) _ ((line_basic hx hu o).weight (perp_inv hu hg))
    rw [ev_wt, smul_dotProduct, smul_eq_mul, show ev y (gr (D.p o)) ⬝ᵥ ν = ιc c from hν] at h
    rw [eq_div_iff ((map_ne_zero ιc).mpr hc)]
    have hg' : aeval y G = aeval y (D.p l) := by
      unfold G
      rw [map_mul, map_pow, hq, one_pow, one_mul]
    rwa [hg'] at h
  have yr : y ∈ E := by
    have ht' : wt (D.p o) (gr (q D ^ a)) ∈ H := by
      refine ⟨in_twist (qp D a), ?_⟩
      simpa using (line_q hx hu a).weight (perp_inv hu hψ)
    have h := spans_ev hs y ht'
    rw [ev_wt, ev_qpow hq, smul_smul] at h
    have hnon := mul_ne_zero hψy (show (a : Om (Fin N)) ≠ 0 by exact_mod_cast ha.ne')
    have hm' := E.smul_mem (aeval y (D.p o) * (a : Om (Fin N)))⁻¹ h
    rwa [smul_smul, inv_mul_cancel₀ hnon, one_smul] at hm'
  have yn := kill _ yr
  -- All basic gradients occur modulo the radial direction.
  have full : ∀ i, ∃ c' : Om (Fin N), J i - c' • J o ∈ E := by
    intro i
    have strip (v : Fin n → Om (Fin N)) (k : Om (Fin N)) (h : v + k • y ∈ E) : v ∈ E := by
      have h' := E.sub_mem h (E.smul_mem k yr)
      rwa [add_sub_cancel_right] at h'
    rcases hpad i with ⟨d, hd'⟩ | ⟨d, hd'⟩
    · have hf : q D ^ d * D.p i ∈ Inv D.p (2*a) := hd' ▸ Inv.mul (qp D d) (gen' D.hom i)
      have h := proj _ (in_twist hf) _ ((line_pad hx hu d i).weight (perp_inv hu hψ))
      rw [ev_wt, ev_pad, hq, one_pow, one_pow, one_smul, mul_one] at h
      have h' := E.smul_mem (aeval y (D.p o))⁻¹ h
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hψy, one_smul, smul_smul] at h'
      rw [add_sub_right_comm] at h'
      exact ⟨_, strip _ _ h'⟩
    · have hf : q D ^ d * D.p i ∈ Inv D.p (M*D.h+2) := hd' ▸ Inv.mul (qp D d) (gen' D.hom i)
      have h := proj _ (in_grad hf) _ (line_pad hx hu d i)
      rw [ev_pad, hq, one_pow, one_pow, one_smul, mul_one, add_sub_right_comm] at h
      exact ⟨_, strip _ _ h⟩
  obtain ⟨δ, hδ⟩ := tangent hv hq o full ν yn
  have hl0 : J l ⬝ᵥ ν = 0 := by
    change ev y (gr (D.p l)) ⬝ᵥ ν = 0
    rw [← hδ l, hconst, ← map_div₀]
    exact Derivation.map_algebraMap δ _
  have h := pair _ hG _ hge
  unfold G at h
  rw [ev_wt, ev_pad,
    smul_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, yn,
    show ev y (gr (D.p l)) ⬝ᵥ ν = 0 from hl0] at h
  exact (map_ne_zero ιc).mpr hne (by simpa using h.symm)

section RealGroup

variable {V : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} [Fintype V] {c : V} {m : ℕ}
variable {P : Dat (Fin n) V}

private theorem singular (hT : PARKSTRONG.Choice V c m T)
    (hx : x ≠ 0) (hu : u ≠ 0) (ht : Line x u T 0) :
    ¬ IsReduced (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal T) := by
  obtain ⟨b, hb, hb'⟩ := ht
  simp only [zero_add] at hb'
  have hd := two_le_deg c m
  obtain ⟨_, _, hfix, hdet⟩ := NRK1.fixed_singular hd hT.hom hT.zero (a := b) hx hu
    (funext hb) (funext hb')
  exact NRK1.not_reduced_of_singular (NRK1.fix_finite hd T hT.hom hT.zero) hfix hdet

private theorem finish {w : V} (hh : P.h = orderOf c) (hρ : P.ρ = matH V)
    (hx : Vert P x) (hu : P.Rt x w u)
    (hψ : ψ ∈ Inv P.p k) (he : k+r = (m+1)*P.h+2) (hr : 0 < r)
    (hex : ∃ T ∈ kerB P ((m+1)*P.h+2) r ψ x u, IsSys T) :
    ∃ θ : Fin n → MvPolynomial (Fin n) ℂ, PARKSTRONG.Choice V c m θ ∧
      ¬ IsReduced (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal θ) := by
  obtain ⟨T, h, hz⟩ := hex
  have ht : PARKSTRONG.Choice V c m T := {
    hom := fun j => by rw [← hh]; exact bhom hψ he hr h.1 j
    zero := hz
    fin := C86.finite_quot hz
    equiv := fun w z i => by
      have hm : C86.cM V w = P.R w := by rw [C86.cM_eq, Dat.R, hρ]; rfl
      rw [hm]
      exact congrFun (bequiv hψ h.1 w z) i
  }
  exact ⟨T, ht, singular ht (fun h0 => hx.1 (by rw [h0, zero_dotProduct])) hu.2.1 h.2⟩

private theorem higher (hn : 3 ≤ n) (hW : IsFinIrrRefl V) (hc : IsCoxeterElt V c) (m : ℕ) :
    ∃ θ : Fin n → MvPolynomial (Fin n) ℂ, PARKSTRONG.Choice V c m θ ∧
      ¬ IsReduced (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal θ) := by
  classical
  obtain ⟨D, _, hρ, hh⟩ := get_dat hW hc
  obtain ⟨α, s, hs, _⟩ := cox_sys hc
  have hM : 1 ≤ m+1 := by omega
  have hle := Nat.le_mul_of_pos_left D.h hM
  have hone : (1 : Pol n) ∈ Inv D.p 0 := by simpa only [pow_zero, mul_zero] using qp D 0
  by_cases hall : ∀ i, Even (D.d i)
  · obtain ⟨t, j, hj, i, hi, hei⟩ := exists_good hs hW hn hρ
    have hx := vert_oc (D := D) hs hρ t
    have hu := rt_ac (D := D) hs hρ hj
    have hdh : Even D.h := D.d_last ▸ hall D.last
    have hev : Even ((m+1)*D.h+2) := by
      obtain ⟨v, hv⟩ := hdh
      exact ⟨(m+1)*v+1, by rw [hv]; ring⟩
    have hlt : D.d i + 2 < (m+1)*D.h+2 := by
      have := D.d_lt i hi
      obtain ⟨v,hv⟩ := hall i
      obtain ⟨w,hw⟩ := hdh
      omega
    exact finish (m := m) hh hρ hx hu hone (Nat.zero_add _) (by omega)
      (even_system hM hx hu (hall i) hei hev hlt.le (fun h => False.elim (hlt.ne h)))
  push Not at hall
  obtain ⟨i, hi⟩ := hall
  obtain ⟨o, ho, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun j => Odd (D.d j))
    D.d ⟨i, by simpa using hi⟩
  have ho' : Odd (D.d o) := by simpa using ho
  have hmin' : ∀ j, Odd (D.d j) → D.d o ≤ D.d j := fun j hj => hmin j (by simpa using hj)
  obtain ⟨a, t, hat, ha, hf⟩ := leaf_dat hn hW hρ hs ho' hmin'
  have hx := vert_oc (D := D) hs hρ a
  have hu := rt_ac (D := D) hs hρ (Ne.symm hat)
  -- Harmonic trace and the squared-gradient variation.
  have htr := leaf_trace (D := D) hs hW hρ hat ha o
  rw [lap_odd ho' hmin'] at htr
  set b := bb D (oc α a) o with hb
  have hd := D.d_ge o
  have hd0 : (D.d o : ℂ) ≠ 0 := by exact_mod_cast (by omega : D.d o ≠ 0)
  have hb0 : b ≠ 0 := div_ne_zero (mul_ne_zero hd0 hf) hx.1
  have h1 : ((n : ℂ)-1) * ee D (oc α a) (ac α t) o = -(b * (D.d o + n - 2)) := by
    linear_combination -htr
  have h2 : ((n : ℂ)-1) * (ee D (oc α a) (ac α t) o + D.d o*b) =
      b * ((D.d o - 1) * (n - 2)) := by linear_combination h1
  have heo : ee D (oc α a) (ac α t) o ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at h1
    have h3 : (D.d o : ℂ) + n - 2 ≠ 0 := by
      have : (D.d o : ℂ) + n - 2 = ((D.d o + n - 2 : ℕ) : ℂ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [this]
      exact_mod_cast (by omega : D.d o + n - 2 ≠ 0)
    exact mul_ne_zero hb0 h3 (neg_eq_zero.mp h1.symm)
  have heo' : ee D (oc α a) (ac α t) o + D.d o*b ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at h2
    have h3 : ((D.d o : ℂ) - 1) ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast (by omega : D.d o ≠ 1)
    have h4 : ((n : ℂ) - 2) ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast (by omega : n ≠ 2)
    exact mul_ne_zero hb0 (mul_ne_zero h3 h4) h2.symm
  obtain ⟨l, hl, hlt, hel⟩ := second_var hx hu ho' hmin' heo heo'
  have hdle := d_le D o
  obtain ⟨v, hv⟩ := ho'
  obtain ⟨w, hw⟩ := hl
  rcases Nat.even_or_odd ((m+1)*D.h+2) with hev | hodd
  · have bound : 2*D.d o ≤ (m+1)*D.h+2 := by
      by_cases hm : m = 0
      · subst m
        obtain ⟨j, hj⟩ := dual D o
        obtain ⟨z, hz⟩ := hev
        rw [zero_add, one_mul] at hz ⊢
        have hj' := hmin' j ⟨z-v-1, by omega⟩
        omega
      · have := Nat.mul_le_mul_right D.h (show 2 ≤ m+1 by omega)
        omega
    exact finish (m := m) hh hρ hx hu hone (Nat.zero_add _) (by omega)
      (even_system hM hx hu ⟨w,hw⟩ hel hev (by omega) (fun _ => ⟨o, by omega, hf, heo⟩))
  · obtain ⟨z,hz⟩ := hodd
    have hho : Odd D.h := by
      apply Nat.not_even_iff_odd.mp
      rintro ⟨j,hj⟩
      rw [hj, mul_add] at hz
      omega
    obtain ⟨j,hj⟩ := hho
    let r := z-v
    have hr : 0 < r := by unfold r; omega
    have he : D.d o + 2*r = (m+1)*D.h+2 := by unfold r; omega
    have lo : ∀ i, Even (D.d i) → D.d i ≤ 2*r := by
      rintro i ⟨t,ht⟩
      obtain ⟨i',hi'⟩ := dual D i
      have := hmin' i' ⟨j+1-t, by omega⟩
      omega
    have pad : ∀ i, (∃ d, 2*d+D.d i = 2*r) ∨ (∃ d, 2*d+D.d i = (m+1)*D.h+2) := by
      intro i
      rcases Nat.even_or_odd (D.d i) with ⟨t,ht⟩ | ⟨t,ht⟩
      · have := lo i ⟨t,ht⟩
        exact Or.inl ⟨r-t, by omega⟩
      · have := d_le D i
        exact Or.inr ⟨z-t, by omega⟩
    have := lo l ⟨w,hw⟩
    exact finish (m := m) hh hρ hx hu (gen' D.hom o) he (by omega)
      (odd_system hM hx hu hf heo hel hr he pad (r-w) (by omega))

end RealGroup

/-- The extra rank-two case in the Lean statement. A radial field rules out
q = 0 at the generic zero. If a top factor is needed, a second radial field
rules out its vanishing as well. The two rows of the known system are then
in the evaluation image. -/
private theorem two_coeff (D : Dat (Fin 2) W) {u : Fin 2 → ℂ}
    (hu : ∀ i, Dat.grad (D.p i) D.v ⬝ᵥ u = if i = D.one then 1 else 0)
    {M : ℕ} (hM : 2 ≤ M) (hex : M = 2 → ¬ Odd D.h) :
    ∃ g ∈ HS D M u, IsSys (TH D.p g) := by
  classical
  by_contra hn
  have hh := two_lt D le_rfl
  have hm : 1 ≤ M := by omega
  have h1 := one_ne_last D le_rfl
  obtain ⟨N, G, hg, hs⟩ := exists_famM D M u
  let A := fun i => TH D.p (G i)
  have ha : ∀ i j, (A i j).IsHomogeneous (M*D.h+1) := fun i => TH_homM D hm (hg i).1
  obtain ⟨y, hy, hz⟩ := generic (A := A) (fun t ht => by
    refine hn ⟨∑ i, t i • G i, (HS D M u).sum_mem (fun i _ => (HS D M u).smul_mem (t i) (hg i)), ?_⟩
    have h : TH D.p (∑ i, t i • G i) = ∑ i, t i • A i := by
      funext j
      simp only [A, TH_sum, Finset.sum_apply, Pi.smul_apply]
    rwa [h])
  have hdeg : eM D M D.one = M*D.h := by rw [eM, D.d_one]; omega
  have hlast : D.p D.last ^ M ∈ Inv D.p (eM D M D.one) := by
    have h := Inv.pow (gen' D.hom D.last) M
    rwa [D.d_last, mul_comm D.h, ← hdeg] at h
  have radial : ∀ f ∈ Inv D.p (eM D M D.one), Pi.single D.one f ∈ HS D M u :=
    fun f hf => ⟨single_mem (m := eM D M) D.one hf, by rw [Pi.single_eq_of_ne h1.symm]; simp [de]⟩
  have hnon : ∀ i j : Fin 2, i ≠ j → ∀ a : ℕ, 0 < a →
      D.p j ^ a ∈ Inv D.p (eM D M D.one) → aeval y (D.p i) ≠ 0 := by
    intro i j hij a ha' hf he
    obtain ⟨t, ht⟩ := hs _ (radial _ hf)
    apply hy
    refine generic_ne _ (tau_indep _) A _ ha _ _ (D.hom i) t ?_ y hz he
    intro z hzi hzero
    by_contra hzn
    have hj : eval z (D.p j) ≠ 0 := by
      intro he'
      apply hzn
      apply D.P_eq_zero
      funext k
      rcases (show k = i ∨ k = j by omega) with rfl | rfl
      · exact hzero
      · exact he'
    apply hzn
    funext k
    have h : eval z (TH D.p (Pi.single D.one (D.p j ^ a)) k) = 0 := by
      rw [← ht, TH_sum, map_sum]
      simpa only [A, smul_eval] using hzi k
    rw [TH_single, map_mul, map_pow, NRK2.pderiv_one, eval_X] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hj)
  have hyq := hnon D.one D.last h1 M hm hlast
  have hyl : Even (M*D.h) → aeval y (D.p D.last) ≠ 0 := by
    rintro ⟨a,ha'⟩
    have := Nat.le_mul_of_pos_left D.h hm
    apply hnon D.last D.one h1.symm a (by omega)
    rw [hdeg, show M*D.h = 2*a by omega]
    exact qp D a
  obtain ⟨a,b,ha',hab,hb⟩ : ∃ a b : ℕ, a ≠ 0 ∧ 2*(a+1) + D.h*b = eM D M D.last ∧
      aeval y (D.p D.last) ^ b ≠ 0 := by
    have hdl := eM_ge D hm D.last
    rw [D.d_last] at hdl
    have h2 := Nat.mul_le_mul_right D.h hM
    rcases Nat.even_or_odd (M*D.h - D.h) with ⟨a, h⟩ | ho
    · exact ⟨a, 0, by omega, by rw [mul_zero]; omega, by simp⟩
    · have hodd : Odd D.h := by
        apply Nat.not_even_iff_odd.mp
        rintro ⟨v,hv⟩
        obtain ⟨z,hz'⟩ := ho
        rw [hv, mul_add] at hz'
        omega
      have heven : Even (M*D.h) := by
        obtain ⟨v,hv⟩ := hodd
        obtain ⟨z,hz'⟩ := ho
        exact ⟨v+z+1, by omega⟩
      have hm3 : 3 ≤ M := by
        by_contra h
        exact hex (by omega) hodd
      have h3 := Nat.mul_le_mul_right D.h hm3
      obtain ⟨a,ha''⟩ := heven
      exact ⟨a-D.h, 1, by omega, by rw [mul_one]; omega, by rw [pow_one]; exact hyl ⟨a,ha''⟩⟩
  let f := D.p D.one ^ (a+1) * D.p D.last ^ b
  have hf : f ∈ Inv D.p (eM D M D.last) := hab ▸ mon_mem (D := D) (a+1) b
  have hf0 : aeval y f ≠ 0 := by
    unfold f
    rw [map_mul, map_pow, map_pow]
    exact mul_ne_zero (pow_ne_zero _ hyq) hb
  have htop : Pi.single D.last f ∈ HS D M u := by
    refine ⟨single_mem (m := eM D M) D.last hf, ?_⟩
    unfold f
    rw [Pi.single_eq_same, de_mon le_rfl hu, ite_eq_right ha']
  let E := LinearMap.range (matE A y).mulVecLin
  have hrow : ∀ i p, Pi.single i p ∈ HS D M u → aeval y p • ev y (gr (D.p i)) ∈ E := by
    intro i p hp
    obtain ⟨t,ht⟩ := hs _ hp
    refine ⟨fun a => algebraMap ℂ _ (t a), ?_⟩
    funext j
    have h := aeval_smul_sum (D := D) G t y j
    rw [ht, TH_single, map_mul] at h
    change ∑ a, aeval y (A a j) * algebraMap ℂ _ (t a) = aeval y p * aeval y (pderiv j (D.p i))
    rw [h]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hsys : ev y (TH D.p (gM D M)) ∈ E := by
    have h : ev y (TH D.p (gM D M)) = ∑ i, aeval y (gM D M i) • ev y (gr (D.p i)) := by
      funext j
      simp only [ev, TH, gr, map_sum, map_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [h]
    refine E.sum_mem fun i _ => ?_
    rcases one_or_last (D := D) i with rfl | rfl
    · exact hrow _ _ (radial _ (gM_mem D M D.one))
    · have ht := E.smul_mem (aeval y f)⁻¹ (hrow _ _ htop)
      rw [smul_smul, inv_mul_cancel₀ hf0, one_smul] at ht
      exact E.smul_mem _ ht
  obtain ⟨t,ht⟩ := hsys
  refine no_line _ (tau_indep _) A (TH D.p (gM D M)) _ ha (TH_homM D hm (gM_mem D M))
    y hy hz t ?_ 1 0 ?_
  · intro j
    change ev y (TH D.p (gM D M)) j = _
    rw [← ht]
    change ∑ i, aeval y (A i j) * t i = _
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · intro z hz'
    exact gM_zero D M z fun j => by simpa using hz' j

/-- **Proposition B.1.** -/
theorem not_reduced_exists_short {n : ℕ} (W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)) (c : W) (m : ℕ) (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c)
    (h : ¬ InRange n (m + 1) (orderOf c)) : ∃ θ : Fin n → MvPolynomial (Fin n) ℂ, PARKSTRONG.Choice W c m θ ∧
      ¬ IsReduced (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal θ) := by
  have := hW.fin
  have := Fintype.ofFinite W
  have hn : n ≠ 0 := by
    rintro rfl
    exact (not_subsingleton_iff_nontrivial.mpr hW.nontriv) inferInstance
  have hn1 : n ≠ 1 := fun e => h (Or.inl e)
  by_cases ht : n = 2
  · subst n
    have hm : 2 ≤ m+1 := by
      by_contra h'
      exact h (Or.inr (Or.inl ⟨rfl, by omega⟩))
    obtain ⟨D, hd, hρ, hh⟩ := get_dat hW hc
    obtain ⟨v, hv⟩ := exists_u D
    obtain ⟨g, hg, hz⟩ := two_coeff D hv hm (fun he ho =>
      h (Or.inr (Or.inr ⟨rfl, he, hh ▸ ho⟩)))
    have hT := choice_ofM D hd hρ (m := m) hg.1 hz
    obtain ⟨a, hfix, heig⟩ := assembleM (M := m+1) le_rfl (by omega) hv hg.1 hg.2
    refine ⟨_, hT, singular hT (v_ne D) (u_ne hv) ⟨a, fun i => congrFun hfix i, ?_⟩⟩
    rw [zero_add]
    exact fun i => congrFun heig i
  · exact higher (by omega) hW hc m

end ShortProofs.SB_1
end

/-! The statements are the statements of the paper: each theorem has the same type as the theorem for this statement in `Statements.lean` or `Separate.lean`. -/

example : type_of% @StrongParking.not_reduced_exists := @ShortProofs.SB_1.not_reduced_exists_short
