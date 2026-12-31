/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Main.Introduction
public import Library.Strong.Intermediate
public import Library.ParkingSpace.Monodromy
public import Library.ParkingSpace.RootSpeed

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Two unitary degrees and a system of degree h + 1 that is not reduced

Source. "The Strong Parking Conjecture for reflection groups", Section 12,
"Two unitary degrees, and the groups G₂₉, G₃₂, G₃₃ and G₃₄" (`strong:nr:fourss`),
Theorem 12.9 (`strong:nr:pair`) and Corollary 12.10 (`strong:nr:four`).

=== HAND PROOF

Let W be a finite irreducible nontrivial complex reflection group with (D).
Choose a nonzero v fixed by as many reflections as possible. Some reflection
moves v, since otherwise W fixes v. Its displacements span a line. Thus
for any y fixed by every reflection fixing v, the chosen reflection fixes
y − c v for some c. Maximality forces y = c v. Such a v is a vertex.
In rank at least two some reflection r fixes v, since otherwise the common
fixed space would be the whole space. Take u = x − r x ≠ 0. Equivariance
gives T(v) = s v and dT(v)u = t u for an equivariant field T, since the
derivative commutes with r and preserves the image of 1 − r. Put L(T) = t − s.
For an invariant q the derivative along u vanishes at v, so L(qT) = q(v)L(T).

Two local facts. For a degree dⱼ < h with dⱼ − 1 prime to h we need an
invariant of degree dⱼ nonzero at v and an equivariant field of degree
Nⱼ = h + 1 − dⱼ with L ≠ 0. We use the quotient and basic fields of
`NCL.CRG.CDat`. Write P for the quotient, J for its Jacobian, Q for the
matrix of fields, e for the last unit vector and Θ for the parking map
at level one. Then JQ = ηU, U(z + t e) = U(z) + t I, Q(x)e = x and
Θ(x) = Q(x)U(P(x))e.

Expand dQⱼ(x)Θ(x) in the basic fields with coefficient column Kⱼ(P(x)).
Equivariance gives the expansion. Entry i has weight h + dᵢ − dⱼ < 2h,
so K is affine on each line z + t e. Write S for the slope and put
A = 2 diag(N) − S. On the line through zero Euler's formula gives
S = diag(N). Thus at z = P(v) a nonzero off-diagonal entry Aᵢⱼ supplies
an invariant of positive degree dᵢ − dⱼ nonzero at v. Products add
such differences.

Write Q(v) = v ℓ, Φ = U(z)e and τ = ℓΦ. Then ℓe = 1, U(z) = Φℓ and
Θ(v) = τv, so τ ≠ 0. At a lift y of z − τe the kernel of Q(y) is ℂΦ
and Θ(y) = −τy. Comparing the expansion at v and y gives
K(z) = τ(S − diag(N)) + ΦℓA. Hence for P(x) = z + t e the direction
w = (2t + τ)x − Θ(x) satisfies
    J(x)w = h t(t + τ)e,    dQ(x)w = Q(x)((t + τ)I − Φℓ)A.

If Aξ = Nⱼξ and ℓξ = 0, the field G = Qξ satisfies dG w = b(t + τ)G
with b = Nⱼ. If cA = Nⱼc and cΦ = 0, the row c η(z)⁻¹ J satisfies
the same equation with b = h − Nⱼ, by differentiating its product with Q.
A Hermitian pairing obtained by summing over the group turns the row into
a vector, with conjugation handled on the coefficients of the invariants.
In either case evaluation of a basic invariant of degree d on the field
descends to a polynomial p(t) satisfying h t p′ = b d p. Since b is prime
to h, comparison of coefficients gives zero below degree h and a constant
times t^b at degree h. At −τ the input has a nontrivial stabilizer. The
output therefore cannot lie over a nonzero multiple of e, where the
stabilizer is trivial. The constant is zero too. At t = τ this contradicts
invertibility for a nonzero eigenvector.

Choose right and left eigenvectors for Nⱼ supported where dᵢ − dⱼ and
dⱼ − dᵢ, respectively, are degrees of invariants nonzero at v. Indeed
each support condition defines a stable coordinate space by the product
rule for differences. On it the shifted matrix or its transpose has zero
row j. On the left, cΦ ≠ 0 gives a nonzero Φᵢ in the support. Its pullback
has degree dᵢ, so multiplication gives the invariant of degree dⱼ.
On the right, write ν for the row of normal scalars of Q and μ = νΦ.
Simplicity of Θ at a rescaling of v gives μ ≠ τ. Differentiating the
expansion in the direction u and using Euler's formula gives
    (μ − τ)ν = μℓA − τνA.
Thus νξ = ℓξ ≠ 0 would give Nⱼ = 1. Some column in the support has
different scalars. Multiplication by the invariant for the difference
gives degree Nⱼ and preserves the inequality. A permutation of the
degrees transfers both facts to the given list.

Call k supported if a homogeneous invariant of degree k is nonzero at v
(`ValueAt`). Supported weights add. For k > 0, expand in basic invariants.
A term of weight k nonzero at v gives Pᵢ(v) ≠ 0 with k − dᵢ supported.
Since (ηΦ)ᵢ = dᵢPᵢ(v) and a nonzero ηᵢⱼ gives the supported difference
dᵢ − dⱼ, we can choose j with Φⱼ ≠ 0 and k − dⱼ supported.

We show by induction that every supported k < h is a sum of weights
with both a nonvanishing invariant and a field separating the scalars
(`factorList`). Use the empty sum for zero. If any such j has dⱼ < k,
apply induction to dⱼ and k − dⱼ. Otherwise k = dⱼ. Lift the degree k
part of Φ to a right eigenvector z′ of A of eigenvalue b = h + 1 − k,
preserving its degree k entries. Indeed the diagonal blocks of A are
scalar. Solving in order of increasing degree gives z′ supported where
dᵢ − k is supported. Dually every left eigenvector c for b is supported
where k − dᵢ is supported. Hence c z′ = c Φ, since any lower nonzero
contribution to c Φ would have given a split.

Suppose ℓz′ = 0. Put G = Qz′. The polynomial equation above, now without
coprimality, says that a nonzero term tʳ in Pᵢ(G(x)) requires hr = b dᵢ.
At t = τ invertibility gives a nonzero component Pᵢ(G(x)) = yᵢ tʳ.
For t = s^h with s ≠ 0 the vector Y = s^(−b) G(x) therefore has constant
quotient y. Write H = dPᵢ(G(x)). Each entry of H Q descends to a
polynomial pⱼ(t), and homogeneity gives
    s^b pⱼ(s^h) = s^(hr) dPᵢ(Y) Qⱼ(x).
Properness of P bounds Y, bounds x near zero and bounds x/s at infinity.
Since b < h the bound at zero implies that tʳ divides pⱼ. At infinity
the quotient grows at most as |s|^Nⱼ with Nⱼ < h, so it is constant
by Liouville's theorem applied to its difference quotient at zero.

Thus H Q = tʳ c for a constant row c. Euler's formula gives c z′ = dᵢ yᵢ ≠ 0.
Differentiating in direction w and cancelling tʳ gives
    (t + τ)(c A − b c) = (c Φ) ℓ A.
Taking t = τ and 2τ gives c A = b c. Since Ae = e and ℓe = 1, we get
c Φ = 0, contradicting c z′ = c Φ. Thus ℓz′ ≠ 0. The normal derivative
argument above supplies a separating field and completes the induction.

Now take the unitary degrees a and ma < h with m ≥ 2. They are distinct,
so the rank is at least two. The first local fact gives an invariant g
of degree a nonzero at v. Its power g^(m−1) supplies weight (m−1)a.
For the complementary weight take Pᵢ(v) ≠ 0 with a − dᵢ supported and
choose j with ℓⱼ ≠ 0 in the support of a right eigenvector for ma as
above. Then dⱼ − ma is supported. Entry (i,j) of J(v)Q(v) equals
dᵢPᵢ(v)ℓⱼ ≠ 0 and has weight h + dᵢ − dⱼ. Adding the two differences
gives h + a − ma. Both complementary weights are below h. Applying
the induction to each gives the required list of total weight h.

The construction. Take a reduced system T₀ of degree h + 1 by `theorem_generic`.
For a separating field B of degree h + 1 − ma the value L(g^m B) is nonzero.
Put T = T₀ − (L(T₀)/L(g^m B))g^m B. Since m ≥ 2, the value and derivative
on g = 0 are unchanged. Thus there is no nonzero pair (x, λ) there with
T(x) = λ^h x and det(dT(x) − λ^h I) = 0 (`Clean`). For λ ≠ 0 use reducedness
at x/λ. For λ = 0 use the zero condition on T₀.

Take the product p of the invariants q for the list of total weight h.
For each q a correction by a multiple of q times its separating field
makes L zero and leaves T₀ unchanged on q = 0. Having only the zero 0
there is open, as is the condition `Clean`. Intersect these conditions
one at a time on lines joining the choices. Each nonempty open on such
a line omits only finitely many points. This gives T with L(T) = 0,
`Clean` and no common zero with p outside the origin.

Some αT + βp id is a system. Otherwise `NRK2.generic_zero` gives a zero y ≠ 0 over
the algebraic closure of the field of the two indeterminates α and β,
with p(y) ≠ 0. Rescale y to a fixed point z of T, so βp(z) = −α.
Every derivation over ℂ kills z. Indeed a nonzero derivative would put
(z, 1) on the homogeneous singular eigenpair locus above. Its intersection
with g = 0 is only the origin. After scaling to make g = 1, the derivation
criterion for homogeneous forms with only the zero 0 makes the coordinates
constant for the derivation, hence also their ratios. Differentiating
βp(z) = −α with respect to α now gives a contradiction. The system still
has L = 0 since L(p id) = 0. Its common scalar s is nonzero, so for
ε^h s = 1 it fixes εv and its differential there fixes u ≠ 0.

For G₂₉, G₃₂, G₃₃ and G₃₄ apply the theorem with m = 2 and a = 4, 12, 6
and 6 respectively. The degree lists give the two membership tests,
the two coprimality tests and the strict upper bound in each case.

=== FIDELITY

* `unitary_pair_general` assumes `IsCRG`, a degree list and (D) in the form
  `IsDuality W h`. The degrees a and ma < h have predecessors prime to h
  and m ≥ 2. No decomposition of h is assumed. The conclusion is a system
  of degree h + 1 that is not reduced. The gradient of an invariant and
  polynomial bounds give the part of Step 3 needed when a supported
  weight cannot be split.
* For `G29`, `G32`, `G33` and `G34` the respective degree lists are
  (4,8,12,20), (12,18,24,30), (4,6,10,12,18) and (6,12,18,24,30,42).
  The statements give a system that is not reduced, of degree 21, 31, 19
  and 43 respectively, for every W as above with the given degrees.
  The names refer to the table in the paper (Shephard and Todd, Table VII).
  No matrix realization is identified here. `IsSystem` includes the condition
  on zeros and `PaperP.Reduced` tests every fixed point.
* `invariantValues` and `normalSeparation` are the existence conclusions
  used from Steps 1 and 2, for every vertex and every unitary degree below
  h, and for every r and x as above in the second assertion. Neither assumes
  a decomposition of h. They do not specify the normalized fields of the
  paper. The argument uses polynomial identities in place of continuation
  and Puiseux expansions.
-/

noncomputable section
open MvPolynomial Matrix ComplexParking PARKDEGEN
open NCL (de de_mul de_add de_X de_C)
open scoped Topology

namespace StrongParking.OpenCase
variable {n h a m : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {d ds : Fin n → ℕ}

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℂ
abbrev FieldMap (n : ℕ) := Fin n → Poly n
abbrev Vec (n : ℕ) := Fin n → ℂ

/-- A degree in the list whose predecessor is prime to h. -/
def UnitaryDegree (d : Fin n → ℕ) (h a : ℕ) : Prop :=
  (∃ i, d i = a) ∧ Nat.Coprime (a - 1) h


/-- An expression for h as a sum of smaller unitary degrees, with repetitions allowed. -/
def ProperSum (d : Fin n → ℕ) (h : ℕ) : Prop :=
  ∃ l : List ℕ, l.sum = h ∧ ∀ k ∈ l, UnitaryDegree d h k ∧ k < h


section Differential
variable {K : Type} [Field K] [Algebra ℂ K]

/-- Transport the project's derivation criterion to arbitrary finite coordinates. -/
theorem constant_coordinates {ι σ : Type} [Fintype ι] [Fintype σ]
    (P : σ → MvPolynomial ι ℂ) (k : σ → ℕ) (hk : ∀ i, 0 < k i)
    (hP : ∀ i, (P i).IsHomogeneous (k i))
    (h0 : ∀ x, (∀ i, eval x (P i) = 0) → x = 0)
    (D : Derivation ℂ K K) (z : ι → K) (hz : ∀ i, D (aeval z (P i)) = 0)
    (j : ι) : D (z j) = 0 := by
  classical
  let e := Fintype.equivFin ι
  have H := NRK2.der_zero (fun i => rename e (P i)) k hk
    (fun i => (hP i).rename_isHomogeneous) (by
      intro x hx
      have he : x ∘ e = 0 := h0 _ fun i => by simpa only [eval_rename] using hx i
      funext s
      simpa using congrFun he (e.symm s)) D (z ∘ e.symm) (by
        intro i
        rw [aeval_rename, show (z ∘ e.symm) ∘ e = z by funext t; simp]
        exact hz i) (e j)
  simpa using H

/-- Projective constancy on a homogeneous zero set cut down to the origin by g. -/
theorem constant_ratios [IsAlgClosed K] {ι σ : Type} [Fintype ι] [Fintype σ]
    (P : σ → MvPolynomial ι ℂ) (k : σ → ℕ) (hk : ∀ i, 0 < k i)
    (hP : ∀ i, (P i).IsHomogeneous (k i))
    (g : MvPolynomial ι ℂ) (ha : 0 < a) (hg : g.IsHomogeneous a)
    (h0 : ∀ x, eval x g = 0 → (∀ i, eval x (P i) = 0) → x = 0)
    (D : Derivation ℂ K K) (z : ι → K) (hz : ∀ i, aeval z (P i) = 0)
    (j : ι) (hj : z j = 1) (i : ι) : D (z i) = 0 := by
  classical
  let Q : Option σ → MvPolynomial ι ℂ := fun t => t.elim g P
  have aux (w : ι → K) (hw : ∀ t, aeval w (P t) = 0) (hw' : D (aeval w g) = 0) :=
    constant_coordinates Q (fun t => t.elim a k)
      (by rintro (_ | t); exact ha; exact hk t)
      (by rintro (_ | t); exact hg; exact hP t)
      (fun x hx => h0 x (hx none) (fun t => hx (some t))) D w
      (by rintro (_ | t); exact hw'; change D (aeval w (P t)) = 0; rw [hw, map_zero])
  by_cases hgz : aeval z g = 0
  · exact aux z hz (by rw [hgz, map_zero]) i
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (aeval z g)⁻¹ ha
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow ha.ne'] at hc
    exact inv_ne_zero hgz hc.symm
  have scale {f : MvPolynomial ι ℂ} {b : ℕ} (hf : f.IsHomogeneous b) :
      aeval (fun s => c * z s) f = c ^ b * aeval z f := by
    rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu' : ∑ s, u s = b := by
      have H := hf (mem_support_iff.mp hu)
      rw [show Finsupp.weight (1 : ι → ℕ) u = u.degree by rw [Finsupp.degree_eq_weight_one]; rfl] at H
      rwa [Finsupp.degree_eq_sum] at H
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hu']
    ring
  have H := aux (fun s => c * z s) (fun t => by rw [scale (hP t), hz, mul_zero])
    (by rw [scale hg, hc, inv_mul_cancel₀ hgz, D.map_one_eq_zero])
  have hdc : D c = 0 := by simpa [hj] using H j
  have hi := H i
  rw [D.leibniz, hdc, smul_zero, add_zero, smul_eq_mul] at hi
  exact (mul_eq_zero.mp hi).resolve_left hc0

end Differential

/-- There is no singular homogeneous eigenpair over the hypersurface g = 0. -/
def Clean (h : ℕ) (g : Poly n) (F : FieldMap n) : Prop :=
  ∀ z, eval z (rename some g) = 0 → (∀ i, eval z (GSTRONG.GG (h + 1) F i) = 0) → z = 0

def Avoid (p : Poly n) (F : FieldMap n) : Prop :=
  ∀ x, eval x p = 0 → (∀ i, eval x (F i) = 0) → x = 0

def times (q : Poly n) (F : FieldMap n) : FieldMap n := fun i => q * F i

section Pencil
variable {K : Type} [Field K] [Algebra ℂ K] [IsAlgClosed K]

/-- All fixed points over an extension are constant for every derivation. -/
theorem fixed_constant (hn : 0 < n) (hh : 0 < h) {F : FieldMap n}
    (hF : ∀ i, (F i).IsHomogeneous (h + 1))
    {g : Poly n} (ha : 0 < a) (hg : g.IsHomogeneous a) (hc : Clean h g F)
    (D : Derivation ℂ K K) (y : Fin n → K) (hy : ∀ i, aeval y (F i) = y i) :
    ∀ i, D (y i) = 0 := by
  classical
  by_contra hnz
  let u := fun i => D (y i)
  have hu : u ≠ 0 := fun e => hnz fun i => congrFun e i
  let z : Option (Fin n) → K := fun j => j.elim 1 y
  have hz : ∀ i, aeval z (GSTRONG.GG (h + 1) F i) = 0 := by
    intro i
    cases i with
    | some i =>
      simp only [GSTRONG.GG, map_sub, aeval_rename, map_mul, map_pow, aeval_X]
      change aeval y (F i) - (1 : K) ^ h * y i = 0
      rw [hy, one_pow, one_mul, sub_self]
    | none =>
      change aeval z (Matrix.det _) = 0
      rw [AlgHom.map_det]
      refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hu, funext fun i => ?_⟩
      change ∑ j, aeval z (rename some (pderiv j (F i)) -
        X none ^ h * C (if i = j then (1 : ℂ) else 0)) * u j = 0
      simp only [map_sub, aeval_rename, map_mul, map_pow, aeval_X, aeval_C]
      change ∑ j, (aeval y (pderiv j (F i)) - (1 : K) ^ h *
        algebraMap ℂ K (if i = j then 1 else 0)) * u j = 0
      have H := congrArg D (hy i)
      rw [NRK2.der_aeval] at H
      simp [sub_mul, Finset.sum_sub_distrib, ite_mul, u, H]
  have hk : ∀ j, 0 < GSTRONG.dg n (h + 1) j := by
    rintro (_ | i)
    · exact Nat.mul_pos hn hh
    · exact Nat.succ_pos _
  exact hnz fun i => constant_ratios (GSTRONG.GG (h + 1) F) _ hk
    (GSTRONG.GG_hom (by omega) hF) (rename some g) ha hg.rename_isHomogeneous hc D z hz none rfl (some i)

/-- The generic radial pencil contains a system. -/
theorem radial_pencil (hn : 0 < n) (hh : 0 < h) {F : FieldMap n}
    (hF : ∀ i, (F i).IsHomogeneous (h + 1))
    {g p : Poly n} (ha : 0 < a) (hg : g.IsHomogeneous a) (hc : Clean h g F)
    (hp : p.IsHomogeneous h) (hA : Avoid p F) :
    ∃ s t : ℂ, ∀ x, (∀ i, eval x ((s • F + t • times p X) i) = 0) → x = 0 := by
  classical
  by_contra! bad
  let R := NRK2.Om (Fin 2)
  let τ : Fin 2 → R := fun i => algebraMap (MvPolynomial (Fin 2) ℂ) R (X i)
  let A : Fin 2 → FieldMap n := ![F, times p X]
  have hA' : ∀ j i, (A j i).IsHomogeneous (h + 1) := by
    intro j i
    fin_cases j
    · exact hF i
    · exact hp.mul (isHomogeneous_X ℂ i)
  obtain ⟨y, hy0, hy⟩ := NRK2.generic_zero A (by
    intro t
    obtain ⟨x, hx, hx0⟩ := bad (t 0) (t 1)
    refine ⟨x, hx0, fun i => ?_⟩
    simpa [Fin.sum_univ_two, A, smul_eval] using hx i)
  have hpy : aeval y p ≠ 0 := by
    intro he
    refine hy0 (NRK2.generic_ne τ (NRK2.tau_indep _) A _ hA' p h hp ![1, 0] ?_ y hy he)
    intro x hx hx'
    exact hA x hx' fun i => by simpa [Fin.sum_univ_two, A] using hx i
  obtain ⟨D, hD⟩ := NRK2.exists_der (0 : Fin 2)
  have d0 : D (τ 0) = 1 := by dsimp only [τ, R]; rw [hD, pderiv_X_self, map_one]
  have d1 : D (τ 1) = 0 := by
    dsimp only [τ, R]
    rw [hD, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), map_zero]
  have ht0 : τ 0 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at d0
    exact zero_ne_one d0
  have ht1 : τ 1 ≠ 0 := by
    obtain ⟨D', hD'⟩ := NRK2.exists_der (1 : Fin 2)
    have H : D' (τ 1) = 1 := by dsimp only [τ, R]; rw [hD', pderiv_X_self, map_one]
    intro h1
    rw [h1, map_zero] at H
    exact zero_ne_one H
  obtain ⟨c, hc'⟩ := IsAlgClosed.exists_pow_nat_eq (-τ 0 / (τ 1 * aeval y p)) hh
  have e := (eq_div_iff (mul_ne_zero ht1 hpy)).mp hc'
  let z := fun i => c * y i
  have hz : ∀ i, aeval z (F i) = z i := by
    intro i
    have H : τ 0 * aeval y (F i) + τ 1 * (aeval y p * y i) = 0 := by
      have H := hy i
      rw [Fin.sum_univ_two] at H
      change τ 0 * aeval y (F i) + τ 1 * aeval y (p * X i) = 0 at H
      rwa [map_mul, aeval_X] at H
    change aeval (fun i => c * y i) (F i) = c * y i
    rw [NRK2.hom_aeval (hF i), pow_succ]
    apply mul_left_cancel₀ ht0
    linear_combination c ^ h * c * H - c * y i * e
  have dz := fixed_constant hn hh hF ha hg hc D z hz
  have hdp : D (aeval z p) = 0 := by rw [NRK2.der_aeval]; simp [dz]
  have ep : τ 1 * aeval z p = -τ 0 := by
    change τ 1 * aeval (fun i => c * y i) p = _
    rw [NRK2.hom_aeval hp, ← e]
    ring
  have H := congrArg D ep
  rw [D.leibniz, hdp, d1, smul_zero, smul_zero, add_zero, map_neg, d0] at H
  exact neg_ne_zero.mpr one_ne_zero H.symm

end Pencil

section Opens
open GSTRONG

/-- Pull an open condition back along the line joining two choices. -/
theorem along_line {E : Type} [AddCommGroup E] [Module ℂ E]
    {U : Set E} (ho : ZOpen U) {v : E} (hv : v ∈ U) (w : E) :
    ∀ᶠ t : ℂ in 𝓝[≠] 0, v + t • w ∈ U := by
  obtain ⟨S, hS, rfl⟩ := ho
  obtain ⟨f, hf, he⟩ := hv
  obtain ⟨P, hP⟩ := polyFun_line (hS f hf) v w
  have h0 : P.eval 0 ≠ 0 := by rw [← hP, zero_smul, add_zero]; exact he
  have H : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ), P.eval t ≠ 0 :=
    P.continuous.continuousAt.eventually_ne h0
  exact (H.filter_mono nhdsWithin_le_nhds).mono fun t ht => ⟨f, hf, by rwa [hP]⟩

theorem clean_open {g : Poly n} (hg : g.IsHomogeneous a) :
    ZOpen {F : EqMaps W (h + 1) | Clean h g F.val} := by
  let I := Option (Fin n)
  let P : Option I → EqMaps W (h + 1) → MvPolynomial I ℂ :=
    fun t F => t.elim (rename some g) (GG (h + 1) F.val)
  have e : {F : EqMaps W (h + 1) | Clean h g F.val} =
      {F | ∀ z, (∀ i, eval z (P i F) = 0) → z = 0} := by
    ext F
    exact ⟨fun H z hz => H z (hz none) (fun i => hz (some i)),
      fun H z hg' hz => H z (by rintro (_ | i); exact hg'; exact hz i)⟩
  rw [e]
  refine open_only_zero P (fun t => t.elim a (dg n (h + 1))) ?_ ?_
  · rintro (_ | i) F
    · exact hg.rename_isHomogeneous
    · exact GG_hom (Nat.succ_pos _) F.2.1 i
  have pr : ∀ i, CP fun F : EqMaps W (h + 1) => rename (some : Fin n → I) (F.val i) :=
    fun i => CP.lin ((rename (R := ℂ) (some : Fin n → I)).toLinearMap.comp
      ((LinearMap.proj i).comp (EqMaps W (h + 1)).subtype))
  have pd : ∀ i j, CP fun F : EqMaps W (h + 1) =>
      rename (some : Fin n → I) (pderiv j (F.val i)) :=
    fun i j => CP.lin ((rename (R := ℂ) (some : Fin n → I)).toLinearMap.comp
      ((pderiv j).toLinearMap.comp ((LinearMap.proj i).comp (EqMaps W (h + 1)).subtype)))
  rintro (_ | (_ | i))
  · exact CP.const _
  · exact CP.det fun i j => (pd i j).sub (CP.const _)
  · exact (pr i).sub (CP.const _)

theorem avoid_open [Nonempty (Fin n)] {p : Poly n} (hp : p.IsHomogeneous a) :
    ZOpen {F : EqMaps W (h + 1) | Avoid p F.val} := by
  let P : Option (Fin n) → EqMaps W (h + 1) → Poly n :=
    fun t F => t.elim p F.val
  have e : {F : EqMaps W (h + 1) | Avoid p F.val} =
      {F | ∀ z, (∀ i, eval z (P i F) = 0) → z = 0} := by
    ext F
    exact ⟨fun H z hz => H z (hz none) (fun i => hz (some i)),
      fun H z hp' hz => H z (by rintro (_ | i); exact hp'; exact hz i)⟩
  rw [e]
  refine open_only_zero P (fun t => t.elim a (fun _ => h + 1)) ?_ ?_
  · rintro (_ | i) F
    · exact hp
    · exact F.2.1 i
  rintro (_ | i)
  · exact CP.const _
  · exact CP.lin ((LinearMap.proj i).comp (EqMaps W (h + 1)).subtype)

theorem combine_opens {E : Type} [AddCommGroup E] [Module ℂ E]
    {U V : Set E} (ho : ZOpen U) (hp : ZOpen V) {v w : E} (hv : v ∈ U) (hw : w ∈ V) :
    ∃ t : ℂ, v + t • (w - v) ∈ U ∧ v + t • (w - v) ∈ V := by
  have H := along_line ho hv (w - v)
  exact (H.and (line_open hp (v := v) (w := w - v) (by rwa [add_comm, sub_add_cancel]))).exists

/-- A double factor preserves both equations defining a singular eigenpair. -/
theorem clean_correction {F : EqMaps W (h + 1)} (hh : 0 < h) (hF : F ∈ RedSys W (h + 1))
    (g : Poly n) (B : FieldMap n) (c : ℂ) (hm : 2 ≤ m) :
    Clean h g (F.val + c • times (g ^ m) B) := by
  intro z hz he
  let x := fun i => z (some i)
  have hg : eval x g = 0 := by rw [eval_rename] at hz; exact hz
  have hp : eval x (g ^ m) = 0 := by rw [map_pow, hg, zero_pow (by omega)]
  have hd (j : Fin n) : eval x (pderiv j (g ^ m)) = 0 := by
    simp [hg, zero_pow (show m - 1 ≠ 0 by omega)]
  apply (good_iff_forms (by omega) F).mp hF z
  rintro (_ | i)
  · have H := he none
    rw [eval_none] at H ⊢
    change (Matrix.of fun i j => eval x (pderiv j ((F.val + c • times (g ^ m) B) i)) - _).det = 0 at H
    simp only [Pi.add_apply, Pi.smul_apply, times, smul_eq_C_mul, map_add, Derivation.leibniz,
      pderiv_C, smul_eq_mul, map_mul, hd, hp, mul_zero, zero_mul, add_zero] at H
    exact H
  · have H := he (some i)
    rw [eval_some] at H ⊢
    change eval x ((F.val + c • times (g ^ m) B) i) - _ = 0 at H
    simp only [Pi.add_apply, Pi.smul_apply, times, map_add, smul_eval, map_mul, hp, zero_mul,
      mul_zero, add_zero] at H
    exact H

end Opens

section Jets
variable {v u : Vec n} {F B : FieldMap n} {s t : ℂ}

/-- Scalars of a field on a line and of its derivative on a second line. -/
def Scalars (v u : Vec n) (F : FieldMap n) (s t : ℂ) : Prop :=
  (∀ i, eval v (F i) = s * v i) ∧ (∀ i, de v u (F i) = t * u i)

def Match (v u : Vec n) (F : FieldMap n) : Prop := ∃ s, Scalars v u F s s

theorem Scalars.add {l r : ℂ} (hF : Scalars v u F s t) (hB : Scalars v u B l r) :
    Scalars v u (F + B) (s + l) (t + r) := by
  constructor <;> intro i
  · rw [Pi.add_apply, map_add, hF.1, hB.1, add_mul]
  · rw [Pi.add_apply, de_add, hF.2, hB.2, add_mul]

theorem Scalars.mul {q : Poly n} (hF : Scalars v u F s t) (hq : de v u q = 0) :
    Scalars v u (times q F) (eval v q * s) (eval v q * t) := by
  constructor <;> intro i
  · rw [times, map_mul, hF.1, mul_assoc]
  · rw [times, de_mul, hq, zero_mul, zero_add, hF.2, mul_assoc]

theorem Scalars.smul (hF : Scalars v u F s t) (c : ℂ) :
    Scalars v u (c • F) (c * s) (c * t) := by
  have e : c • F = times (C c) F := by funext i; rw [Pi.smul_apply, smul_eq_C_mul, times]
  rw [e]
  simpa using hF.mul (de_C v u c)

theorem Match.add (hF : Match v u F) (hB : Match v u B) : Match v u (F + B) := by
  obtain ⟨_, hf⟩ := hF
  obtain ⟨_, hb⟩ := hB
  exact ⟨_, hf.add hb⟩

theorem Match.smul (hF : Match v u F) (c : ℂ) : Match v u (c • F) := by
  obtain ⟨_, hf⟩ := hF
  exact ⟨_, hf.smul c⟩

theorem Match.line (hF : Match v u F) (hB : Match v u B) (c : ℂ) :
    Match v u (F + c • (B - F)) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ F]
  exact hF.add ((hB.add (hF.smul _)).smul c)

theorem correct {l r : ℂ} (hF : Scalars v u F s t) (hB : Scalars v u B l r)
    (hne : l ≠ r) : ∃ c : ℂ, Match v u (F + c • B) := by
  let c := (t - s) / (l - r)
  have e : s + c * l = t + c * r := by
    have H : c * (l - r) = t - s := div_mul_cancel₀ _ (sub_ne_zero.mpr hne)
    linear_combination H
  exact ⟨c, _, (hF.add (hB.smul c)).1, by rw [e]; exact (hF.add (hB.smul c)).2⟩

theorem times_mem {q : Poly n} {b k : ℕ} (hq : q.IsHomogeneous b) (hi : IsInv W q)
    (hF : F ∈ EqMaps W k) : times q F ∈ EqMaps W (b + k) := by
  refine ⟨fun i => hq.mul (hF.1 i), fun w x => ?_⟩
  simp only [times, map_mul, hi w x]
  change eval x q • (fun i => eval (mat w *ᵥ x) (F i)) =
    mat w *ᵥ (eval x q • fun i => eval x (F i))
  rw [hF.2 w x, mulVec_smul]

theorem radial_mem {p : Poly n} (hp : p.IsHomogeneous h) (hi : IsInv W p) :
    times p X ∈ EqMaps W (h + 1) :=
  times_mem hp hi ⟨fun i => isHomogeneous_X ℂ i, fun w x => by simp⟩

theorem radial_match {p : Poly n} (hp : de v u p = 0) : Match v u (times p X) := by
  have H : Scalars v u X 1 1 :=
    ⟨fun i => by rw [eval_X, one_mul], fun i => by rw [de_X, one_mul]⟩
  exact ⟨_, H.mul hp⟩

theorem multiple_fixed (hh : 0 < h) (hv : v ≠ 0) (hu : u ≠ 0)
    (hF : IsSystem W (h + 1) F) (he : Match v u F) : ¬ PaperP.Reduced F := by
  obtain ⟨s, hs⟩ := he
  obtain ⟨c, -, hc, hdet⟩ := NRK1.fixed_singular (by omega : 2 ≤ h + 1)
    hF.1.1 hF.2 hv hu (a := s) (funext hs.1) (funext hs.2)
  rw [GSTRONG.VT_eq] at hc
  exact fun red => (det_iff F _).mp (red _ hc) hdet

end Jets

section Construction
variable {v u : Vec n}

def Seed (W : Subgroup (GL (Fin n) ℂ)) (v u : Vec n) (k : ℕ) : Prop :=
  ∃ q : Poly n, q.IsHomogeneous k ∧ IsInv W q ∧ de v u q = 0 ∧ eval v q ≠ 0

/-- An equivariant field whose value and normal derivative have different scalars. -/
def Column (W : Subgroup (GL (Fin n) ℂ)) (h : ℕ) (v u : Vec n) (k : ℕ) : Prop :=
  ∃ B ∈ EqMaps W (h + 1 - k), ∃ s t, Scalars v u B s t ∧ s ≠ t

theorem correction {F : EqMaps W (h + 1)} {s t : ℂ} (he : Scalars v u F.val s t)
    {k : ℕ} (hk : k < h) (hb : Column W h v u k)
    {q : Poly n} (hq : q.IsHomogeneous k) (hi : IsInv W q)
    (hd : de v u q = 0) (hv : eval v q ≠ 0) :
    ∃ (B : FieldMap n) (c : ℂ), F.val + c • times q B ∈ EqMaps W (h + 1) ∧ Match v u (F.val + c • times q B) := by
  obtain ⟨B, hB, l, r, hsc, hn⟩ := hb
  have hmem := times_mem hq hi hB
  rw [show k + (h + 1 - k) = h + 1 by omega] at hmem
  obtain ⟨c, hc⟩ := correct he (hsc.mul hd) (fun e => hn (mul_left_cancel₀ hv e))
  exact ⟨B, c, (EqMaps W _).add_mem F.2 ((EqMaps W _).smul_mem c hmem), hc⟩

theorem seed_power {g : Poly n} (hi : IsInv W g) (hd : de v u g = 0) (k : ℕ) :
    IsInv W (g ^ k) ∧ de v u (g ^ k) = 0 := by
  induction k with
  | zero => simp [IsInv, de]
  | succ k ih =>
    rw [pow_succ, de_mul, ih.2, hd, zero_mul, mul_zero, add_zero]
    exact ⟨ih.1.mul hi, rfl⟩

/-- Multiply the required factors, combining their open conditions one at a time. -/
theorem avoid_product [Nonempty (Fin n)] {F : EqMaps W (h + 1)} {s t : ℂ}
    (hF : IsSystem W (h + 1) F.val) (he : Scalars v u F.val s t)
    (l : List ℕ) (hl : ∀ k ∈ l, k < h ∧ Seed W v u k ∧ Column W h v u k) :
    ∃ (p : Poly n) (G : EqMaps W (h + 1)), p.IsHomogeneous l.sum ∧ IsInv W p ∧
      de v u p = 0 ∧ Match v u G.val ∧ Avoid p G.val := by
  induction l with
  | nil =>
    refine ⟨1, 0, ?_, fun w x => by simp, by simp [de], ?_, ?_⟩
    · simpa using isHomogeneous_C (Fin n) (1 : ℂ)
    · exact ⟨0, fun i => by simp, fun i => by simp [de]⟩
    · intro x hx
      simp at hx
  | cons k l ih =>
    obtain ⟨hk, ⟨q, hq, hi, hd, hv⟩, hb⟩ := hl k (by simp)
    obtain ⟨p, G, hp, hip, hdp, hG, hA⟩ := ih (fun j hj => hl j (List.mem_cons_of_mem k hj))
    obtain ⟨B, c, hmem, hm⟩ := correction he hk hb hq hi hd hv
    let H : EqMaps W (h + 1) := ⟨_, hmem⟩
    have hB : Avoid q H.val := by
      intro x hx hz
      apply hF.2 x
      intro i
      have e : eval x ((F.val + c • times q B) i) = 0 := hz i
      simpa only [Pi.add_apply, Pi.smul_apply, times, map_add, smul_eval, map_mul, hx,
        zero_mul, mul_zero, add_zero] using e
    obtain ⟨r, hr, hr'⟩ := combine_opens (avoid_open (W := W) (h := h) hp)
      (avoid_open hq) (v := G) (w := H) hA hB
    refine ⟨q * p, G + r • (H - G), hq.mul hp, hi.mul hip, ?_, hG.line hm r, ?_⟩
    · rw [de_mul, hd, hdp, zero_mul, mul_zero, add_zero]
    · intro x hx hz
      rw [map_mul, mul_eq_zero] at hx
      exact hx.elim (fun e => hr' x e hz) (fun e => hr x e hz)

theorem construct {F : EqMaps W (h + 1)} {s t : ℂ}
    (hF : F ∈ RedSys W (h + 1)) (he : Scalars v u F.val s t)
    (hv : v ≠ 0) (hu : u ≠ 0) (ha : 0 < a) (hm : 2 ≤ m) (hb : m * a < h)
    (hs : Seed W v u a) (hc : Column W h v u (m * a))
    (l : List ℕ) (hl : l.sum = h)
    (hdata : ∀ k ∈ l, k < h ∧ Seed W v u k ∧ Column W h v u k) :
    ∃ T, IsSystem W (h + 1) T ∧ ¬ PaperP.Reduced T := by
  have hn : 0 < n := by obtain ⟨i, -⟩ := Function.ne_iff.mp hv; exact Nat.zero_lt_of_lt i.isLt
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hh : 0 < h := Nat.zero_lt_of_lt hb
  obtain ⟨g, hg, hi, hd, hnv⟩ := hs
  have hgm : (g ^ m).IsHomogeneous (m * a) := by simpa [mul_comm] using hg.pow m
  obtain ⟨him, hdm⟩ := seed_power hi hd m
  obtain ⟨B, c, hmem, hmatch⟩ := correction he hb hc hgm him hdm (by rw [map_pow]; exact pow_ne_zero _ hnv)
  let G : EqMaps W (h + 1) := ⟨_, hmem⟩
  have hclean : Clean h g G.val := clean_correction hh hF g B c hm
  obtain ⟨p, H, hp, hip, hdp, hH, hA⟩ := avoid_product hF.1 he l hdata
  rw [hl] at hp
  obtain ⟨r, hr, hr'⟩ := combine_opens (clean_open (W := W) (h := h) hg)
    (avoid_open hp) (v := G) (w := H) hclean hA
  let U := G + r • (H - G)
  have hU : Match v u U.val := hmatch.line hH r
  obtain ⟨α, β, h0⟩ := radial_pencil hn hh U.2.1 ha hg hr hp hr'
  have sys : IsSystem W (h + 1) (α • U.val + β • times p X) :=
    ⟨(EqMaps W _).add_mem ((EqMaps W _).smul_mem α U.2)
      ((EqMaps W _).smul_mem β (radial_mem hp hip)), h0⟩
  exact ⟨_, sys, multiple_fixed hh hv hu sys ((hU.smul α).add ((radial_match hdp).smul β))⟩

end Construction

section Lines
open Module

/-- The common fixed space of the mirrors through v is the line through v. -/
def Vertex (W : Subgroup (GL (Fin n) ℂ)) (v : Vec n) : Prop :=
  v ≠ 0 ∧ ∀ y : Vec n, (∀ r : W, IsRefl r → mat r *ᵥ v = v → mat r *ᵥ y = y) →
    ∃ c : ℂ, y = c • v

theorem moved (hW : IsCRG W) {v : Vec n} (hv : v ≠ 0) :
    ∃ r : W, IsRefl r ∧ mat r *ᵥ v ≠ v := by
  by_contra! h
  have hfix (w : W) : mat w *ᵥ v = v := by
    have hw : w ∈ Subgroup.closure {r : W | IsRefl r} := by rw [hW.gen]; trivial
    induction hw using Subgroup.closure_induction with
    | mem x hx => exact h x hx
    | one => exact one_mulVec v
    | mul x y _ _ hx hy => rw [mat_mulVec, hy, hx]
    | inv x _ hx => exact mat_inv_mulVec hx
  have stable : ∀ w : W, ∀ x ∈ Submodule.span ℂ {v}, mat w *ᵥ x ∈ Submodule.span ℂ {v} := by
    intro w x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [mulVec_smul, hfix]
    exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
  rcases hW.irr _ stable with e | e
  · exact hv (Submodule.span_singleton_eq_bot.mp e)
  · obtain ⟨w, hw⟩ := hW.nontriv
    apply hw
    apply mat_ext
    intro x
    have hx : x ∈ Submodule.span ℂ {v} := by rw [e]; trivial
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [mulVec_smul, hfix]

/-- A nonzero displacement of a reflection spans its image. -/
theorem displacement {r : W} (hr : IsRefl r) {v : Vec n} (hv : mat r *ᵥ v ≠ v)
    (x : Vec n) : ∃ c : ℂ, x - mat r *ᵥ x = c • (v - mat r *ᵥ v) := by
  obtain ⟨u, -, hu⟩ := finrank_eq_one_iff'.mp
    (show finrank ℂ (LinearMap.range (1 - mat r).mulVecLin) = 1 from hr)
  have H (z : Vec n) : ∃ c : ℂ, z - mat r *ᵥ z = c • u.val := by
    obtain ⟨c, hc⟩ := hu ⟨_, LinearMap.mem_range_self (1 - mat r).mulVecLin z⟩
    have he : c • u.val = (1 - mat r) *ᵥ z := congrArg Subtype.val hc
    rw [sub_mulVec, one_mulVec] at he
    exact ⟨c, he.symm⟩
  obtain ⟨c, hc⟩ := H v
  obtain ⟨b, hb⟩ := H x
  have hn : c ≠ 0 := by
    rintro rfl
    rw [zero_smul, sub_eq_zero] at hc
    exact hv hc.symm
  exact ⟨b / c, by rw [hc, smul_smul, div_mul_cancel₀ _ hn, hb]⟩

theorem vertex_exists (hW : IsCRG W) (i : Fin n) : ∃ v, Vertex W v := by
  classical
  let := hW.finite
  let := Fintype.ofFinite W
  let S (x : Vec n) := Finset.univ.filter (fun r : W => IsRefl r ∧ mat r *ᵥ x = x)
  let L := (Finset.univ : Finset W).powerset.filter (fun s => ∃ x : Vec n, x ≠ 0 ∧ S x = s)
  have mem (x : Vec n) (hx : x ≠ 0) : S x ∈ L :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), x, hx, rfl⟩
  have hne : L.Nonempty := ⟨_, mem (Pi.single i 1) (by
    intro e
    have := congrFun e i
    simp at this)⟩
  obtain ⟨s, hs, hmax⟩ := L.exists_max_image Finset.card hne
  obtain ⟨v, hv, rfl⟩ := (Finset.mem_filter.mp hs).2
  obtain ⟨r, hr, hrv⟩ := moved hW hv
  refine ⟨v, hv, fun y hy => ?_⟩
  obtain ⟨c, hc⟩ := displacement hr hrv y
  refine ⟨c, sub_eq_zero.mp ?_⟩
  by_contra hn
  have hlt : S v ⊂ S (y - c • v) := by
    constructor
    · intro w hw
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, by rw [mulVec_sub, mulVec_smul, hy w h1 h2, h2]⟩
    · intro H
      have hfix : mat r *ᵥ (y - c • v) = y - c • v := by
        rw [mulVec_sub, mulVec_smul]
        rw [smul_sub] at hc
        calc
          _ = y - c • v + ((c • v - c • (mat r *ᵥ v)) - (y - mat r *ᵥ y)) := by abel
          _ = _ := by rw [hc, sub_self, add_zero]
      exact hrv (Finset.mem_filter.mp (H (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, hfix⟩))).2.2
  exact (Finset.card_lt_card hlt).not_ge (hmax _ (mem _ hn))

theorem Vertex.mirror {v : Vec n} (hv : Vertex W v) {i j : Fin n} (hij : i ≠ j) :
    ∃ r : W, IsRefl r ∧ mat r *ᵥ v = v := by
  by_contra! hn
  have all (x : Vec n) := hv.2 x fun r hr hr' => (hn r hr hr').elim
  obtain ⟨c, hc⟩ := all (Pi.single i 1)
  obtain ⟨b, hb⟩ := all (Pi.single j 1)
  have h1 : 1 = c * v i := by simpa using congrFun hc i
  have h2 : 1 = b * v j := by simpa using congrFun hb j
  have h3 : 0 = c * v j := by simpa [Pi.single_eq_of_ne hij.symm] using congrFun hc j
  rcases mul_eq_zero.mp h3.symm with e | e
  · simp [e] at h1
  · simp [e] at h2

theorem de_action {r : W} {v : Vec n} (hr : mat r *ᵥ v = v) (x : Vec n) (q : Poly n) :
    de v x (sb r q) = de v (mat r *ᵥ x) q := by
  change NCL.Dat.grad (NCL.sub (mat r) q) v ⬝ᵥ x = NCL.Dat.grad q v ⬝ᵥ (mat r *ᵥ x)
  rw [NCL.Dat.grad_sub, hr, mulVec_transpose, dotProduct_mulVec]

theorem invariant_normal {r : W} {v : Vec n} (hr : mat r *ᵥ v = v)
    (x : Vec n) {q : Poly n} (hi : IsInv W q) : de v (x - mat r *ᵥ x) q = 0 := by
  have he := de_action hr x q
  rw [(isInv_iff.mp hi) r] at he
  change NCL.Dat.grad q v ⬝ᵥ (x - mat r *ᵥ x) = 0
  rw [dotProduct_sub, sub_eq_zero]
  exact he

theorem field_normal {r : W} {v : Vec n} (hr : IsRefl r) (hrv : mat r *ᵥ v = v)
    {x : Vec n} (hx : mat r *ᵥ x ≠ x) {F : FieldMap n} (hF : IsEquiv W F) :
    ∃ t : ℂ, ∀ i, de v (x - mat r *ᵥ x) (F i) = t * (x - mat r *ᵥ x) i := by
  let y := fun i => de v x (F i)
  obtain ⟨t, ht⟩ := displacement hr hx y
  refine ⟨t, fun i => ?_⟩
  have H := de_action hrv x (F i)
  rw [(isEquiv_iff.mp hF) r i, NCL.de_sum] at H
  simp only [de_mul, de_C, zero_mul, zero_add, eval_C] at H
  change NCL.Dat.grad (F i) v ⬝ᵥ (x - mat r *ᵥ x) = _
  rw [dotProduct_sub]
  change y i - de v (mat r *ᵥ x) (F i) = _
  rw [← H]
  exact congrFun ht i

theorem field_scalars {r : W} {v : Vec n} (hv : Vertex W v) (hr : IsRefl r)
    (hrv : mat r *ᵥ v = v) {x : Vec n} (hx : mat r *ᵥ x ≠ x)
    {F : FieldMap n} (hF : IsEquiv W F) :
    ∃ s t, Scalars v (x - mat r *ᵥ x) F s t := by
  obtain ⟨s, hs⟩ := hv.2 (fun i => eval v (F i)) (fun w _ hw => by rw [← hF w v, hw])
  obtain ⟨t, ht⟩ := field_normal hr hrv hx hF
  exact ⟨s, t, fun i => congrFun hs i, ht⟩

end Lines

/-- The invariant needed from Step 1 for a unitary degree below h. -/
def InvariantValues (W : Subgroup (GL (Fin n) ℂ)) (d : Fin n → ℕ) (h : ℕ) : Prop :=
  ∀ v, Vertex W v → ∀ k, UnitaryDegree d h k → k < h →
    ∃ q : Poly n, q.IsHomogeneous k ∧ IsInv W q ∧ eval v q ≠ 0

/-- The separating field needed from Steps 1 and 2 for the correction. -/
def NormalSeparation (W : Subgroup (GL (Fin n) ℂ)) (d : Fin n → ℕ) (h : ℕ) : Prop :=
  ∀ v, Vertex W v → ∀ r : W, IsRefl r → mat r *ᵥ v = v →
    ∀ x, mat r *ᵥ x ≠ x → ∀ k, UnitaryDegree d h k → k < h →
      Column W h v (x - mat r *ᵥ x) k


theorem degree_pos (hW : IsCRG W) (hd : IsDegrees W d)
    (ha : UnitaryDegree d h a) : 0 < a := by
  obtain ⟨i, rfl⟩ := ha.1
  obtain ⟨f, hf⟩ := hd
  obtain ⟨g, e, θ, ds', hg, hθ⟩ := exists_basic hW.toIsFinIrr hW.gen
  obtain ⟨σ, hσ⟩ := degrees_perm hW ⟨g, hg⟩ ⟨f, hf⟩
  rw [hσ]
  exact ComplexParking.deg_pos hW.finite hg hθ _

/-- The perturbation argument for an explicit decomposition into lower degrees. -/
theorem of_proper_sum (hW : IsCRG W) (hh : 0 < h) (hd : IsDegrees W d)
    (hds : IsCodegrees W ds) (hD : ∃ σ : Equiv.Perm (Fin n), ∀ i, d i + ds (σ i) = h)
    (ha : UnitaryDegree d h a) (hm : 2 ≤ m) (hb : UnitaryDegree d h (m * a))
    (hlt : m * a < h) (hs : ProperSum d h)
    (hInv : InvariantValues W d h) (hSep : NormalSeparation W d h) :
    ∃ F, IsSystem W (h + 1) F ∧ ¬ PaperP.Reduced F := by
  have ha0 := degree_pos hW hd ha
  have hab : a < m * a := by nlinarith
  obtain ⟨i, hi⟩ := ha.1
  obtain ⟨j, hj⟩ := hb.1
  have hij : i ≠ j := by rintro rfl; omega
  obtain ⟨v, hv⟩ := vertex_exists hW i
  obtain ⟨r, hr, hrv⟩ := hv.mirror hij
  obtain ⟨x, hx⟩ : ∃ x, mat r *ᵥ x ≠ x := by
    by_contra! H
    have e := mat_ext H
    subst r
    change (1 - (1 : Matrix (Fin n) (Fin n) ℂ)).rank = 1 at hr
    rw [sub_self, Matrix.rank_zero] at hr
    contradiction
  have hu := sub_ne_zero.mpr (Ne.symm hx)
  have hseed (k : ℕ) (hk : UnitaryDegree d h k) (hlt : k < h) :
      Seed W v (x - mat r *ᵥ x) k := by
    obtain ⟨q, hq, hi, hn⟩ := hInv v hv k hk hlt
    exact ⟨q, hq, hi, invariant_normal hrv x hi, hn⟩
  have hcol := hSep v hv r hr hrv x hx
  obtain ⟨F, hF⟩ : (RedSys W (h + 1)).Nonempty := by
    exact (congrArg (fun k : ℕ => (RedSys W (k + 1)).Nonempty) (Nat.one_mul h)).mp
      (theorem_generic hW hh hd hds hD 0).2
  obtain ⟨s, t, he⟩ := field_scalars hv hr hrv hx F.2.2
  obtain ⟨l, hl, hmem⟩ := hs
  refine construct hF he hv.1 hu ha0 hm hlt (hseed a ha (hab.trans hlt))
    (hcol _ hb hlt) l hl ?_
  intro k hk
  obtain ⟨h1, h2⟩ := hmem k hk
  exact ⟨h2, hseed k h1 h2, hcol k h1 h2⟩


theorem of_list (hW : IsCRG W) (hd : IsDegrees W d) (hD : IsDuality W h)
    (ha : UnitaryDegree d h a) (hm : 2 ≤ m) (hb : UnitaryDegree d h (m * a))
    (hlt : m * a < h) (hs : ProperSum d h)
    (hInv : InvariantValues W d h) (hSep : NormalSeparation W d h) :
    ∃ F, IsSystem W (h + 1) F ∧ ¬ PaperP.Reduced F := by
  obtain ⟨ds, hds⟩ := (exists_degrees hW).2
  exact of_proper_sum hW (duality_pos hW.toIsFinIrr hD) hd hds
    ((duality_iff_lists hW hd hds).mp hD) ha hm hb hlt hs hInv hSep

def ValueAt (W : Subgroup (GL (Fin n) ℂ)) (v : Vec n) (k : ℕ) : Prop :=
  ∃ g : Poly n, g.IsHomogeneous k ∧ IsInv W g ∧ eval v g ≠ 0


/-! ### Expansion in basic fields and its weights -/

open NCL NCL.CRG
open NCL.Dat (grad grad_sub hom_eval euler_eval)
open ComplexParking.Printed (line_poly deriv_curve)
set_option maxHeartbeats 1200000
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def valF (F : FieldMap n) (x : Vec n) : Vec n := fun i => eval x (F i)
def diff (F : FieldMap n) (x u : Vec n) : Vec n := fun i => de x u (F i)

theorem chainDe (F : FieldMap n) (x u : Vec n) (f : Poly n) :
    de x u (aeval F f) = de (valF F x) (diff F x u) f := by
  simp only [de, NCBez.pderiv_aeval, map_sum, map_mul, eval_aeval, Finset.sum_mul,
    mul_assoc, diff, Finset.mul_sum]
  rw [Finset.sum_comm]
  rfl

theorem eulerD {f : Poly n} {b : ℕ} (hf : f.IsHomogeneous b) (x : Vec n) :
    de x x f = b * eval x f := by
  change grad f x ⬝ᵥ x = _
  rw [dotProduct_comm, euler_eval hf]

theorem diffEquiv {F : FieldMap n} (hF : IsEquiv W F) (w : W) (x u : Vec n) :
    diff F (mat w *ᵥ x) (mat w *ᵥ u) = mat w *ᵥ diff F x u := by
  funext i
  have e : de x u (sb w (F i)) = de (mat w *ᵥ x) (mat w *ᵥ u) (F i) := by
    change grad (NCL.sub (mat w) (F i)) x ⬝ᵥ u = grad (F i) _ ⬝ᵥ _
    rw [grad_sub, mulVec_transpose, dotProduct_mulVec]
  rw [(isEquiv_iff.mp hF) w i, de_sum] at e
  simp only [de_mul, de_C, zero_mul, zero_add, eval_C] at e
  exact e.symm

section Datum
variable [Fintype W] (D : CDat (Fin n) W) (R : ∀ w, D.R w = mat w)
def N (j : Fin n) := D.h + 1 - D.d j


theorem Td (x a : Vec n) (j : Fin n) :
    diff (D.q j) x a = (dv x a D.Tmp).col j := rfl

def pk (j s : Fin n) : Poly n := ∑ i, pderiv i (D.q j s) * D.Tp 1 i

theorem pkval (j : Fin n) (x : Vec n) :
    valF (pk D j) x = diff (D.q j) x (D.Th 1 x) := by
  funext s
  simp [valF, pk, diff, de, CDat.Th]

include R in
theorem qeq (j : Fin n) : IsEquiv W (D.q j) := by
  intro w x
  rw [← R]
  exact D.qinv w x j

include R in
theorem pkexp (j : Fin n) : ∃ a : FieldMap n, ∀ x,
    diff (D.q j) x (D.Th 1 x) = D.Tm x *ᵥ valF a (D.P x) := by
  obtain ⟨a, ha⟩ := D.qgen (pk D j) (by
    intro w x
    change valF _ (D.act w x) = D.act w (valF _ x)
    rw [pkval, pkval, D.Th_act, CRG.Rp.act_apply, CRG.Rp.act_apply, CRG.Rp.act_apply, R]
    exact diffEquiv (qeq D R j) w x (D.Th 1 x))
  refine ⟨a, fun x => ?_⟩
  rw [← pkval]
  funext s
  simp only [valF, ha, map_sum, map_mul, eval_aeval, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem Tcancel {a : FieldMap n} (ha : ∀ x, D.Tm x *ᵥ valF a x = 0) :
    ∀ x, valF a x = 0 := by
  have hd : D.Tmp.det ≠ 0 := by
    intro h
    have e := congrArg (eval D.v) h
    rw [RingHom.map_det, map_zero] at e
    exact D.det_Tm_ne _ D.v_reg e
  have e : D.Tmp *ᵥ a = 0 := by
    funext i
    refine pext fun x => ?_
    simpa [mulVec, dotProduct, CDat.Tmp, CDat.Tm, valF] using congrFun (ha x) i
  have e' := congrArg (fun v => D.Tmp.adjugate *ᵥ v) e
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero] at e'
  have e'' := (smul_eq_zero.mp e').resolve_left hd
  intro x
  funext i
  simp [valF, e'']

theorem pkweight {j : Fin n} {a : FieldMap n} (ha : ∀ x,
    diff (D.q j) x (D.Th 1 x) = D.Tm x *ᵥ valF a (D.P x)) (i : Fin n) (z : Vec n) :
    eval (D.sc 2 z) (a i) = 2 ^ (D.h + D.d i - D.d j) * eval z (a i) := by
  let b : FieldMap n := fun i => C (2 ^ N D i) * aeval (fun k => C (2 ^ D.d k) * D.p k) (a i)
    - C (2 ^ (D.h + N D j)) * aeval D.p (a i)
  have hb (x : Vec n) : D.Tm x *ᵥ valF b x = 0 := by
    have e : D.Tm ((2 : ℂ) • x) *ᵥ valF a (D.P ((2 : ℂ) • x)) =
        (2 : ℂ) ^ (D.h + N D j) • (D.Tm x *ᵥ valF a (D.P x)) := by
      rw [← ha, ← ha, D.Th_smul 1 x two_ne_zero, one_mul]
      funext s
      simp only [diff, de, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hom_eval ((D.qhom j s).pderiv)]
      have e : D.h + N D j = (D.h + 1 - D.d j - 1) + (D.h + 1) := by
        have := D.d_le j
        unfold N
        omega
      rw [e, pow_add]
      ring
    rw [D.P_smul] at e
    funext s
    have e' := congrFun e s
    simp only [mulVec, dotProduct, valF, D.Tm_smul, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, N] at e'
    simp only [mulVec, dotProduct, valF, b, map_sub, map_mul, eval_C, eval_aeval,
      mul_sub, Finset.sum_sub_distrib, Pi.zero_apply, sub_eq_zero, N]
    convert e' using 1 <;> apply Finset.sum_congr rfl <;> intros
    · rw [mul_left_comm, ← mul_assoc]; rfl
    · rw [mul_left_comm]; rfl
  obtain ⟨x, rfl⟩ := D.P_surj z
  have e := congrFun (Tcancel D hb x) i
  simp only [valF, b, map_sub, map_mul, eval_C, eval_aeval, Pi.zero_apply, sub_eq_zero] at e
  apply mul_left_cancel₀ (pow_ne_zero (N D i) (two_ne_zero : (2 : ℂ) ≠ 0))
  rw [← mul_assoc, ← pow_add, show N D i + (D.h + D.d i - D.d j) = D.h + N D j by
    have := D.d_le i
    have := D.d_le j
    unfold N
    omega]
  exact e


theorem affine_bound {D0 : ℕ} (hD : D0 < 2 * D.h) {f : Poly n}
    (hf : ∀ z, eval (D.sc 2 z) f = 2 ^ D0 * eval z f) :
    ∀ m ∈ f.support, m D.last ≤ 1 := by
  intro m hm
  let wt : ((Fin n) →₀ ℕ) → ℕ := fun m => ∑ k, D.d k * m k
  let g : MvPolynomial (Fin n) ℂ := ∑ m ∈ f.support, monomial m (f.coeff m * ((2 : ℂ) ^ wt m - 2 ^ D0))
  have hg : g = 0 := by
    refine pext fun z => ?_
    have h1 : eval (D.sc 2 z) f = 2 ^ D0 * eval z f := hf z
    rw [eval_eq', eval_eq', Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
    rw [map_zero, ← h1]
    simp only [g, map_sum, eval_monomial]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have : ∏ k, D.sc 2 z k ^ m k = 2 ^ wt m * ∏ k, z k ^ m k := by
      simp only [CDat.sc, mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum, wt]
    rw [this]; ring
  have h2 := congrArg (fun q : MvPolynomial (Fin n) ℂ => q.coeff m) hg
  simp [g, AddMonoidAlgebra.coeff_sum, coeff_monomial] at h2
  have h3 : (2 : ℂ) ^ wt m = 2 ^ D0 := by
    have h0 := mem_support_iff.mp hm
    exact sub_eq_zero.mp ((h2 h0).resolve_left h0)
  have h4 : wt m = D0 := Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h3)
  have h5 : D.d D.last * m D.last ≤ wt m := Finset.single_le_sum (f := fun k => D.d k * m k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  
  rw [D.d_last] at h5
  by_contra hc
  have : D.h * 2 ≤ D.h * m D.last := Nat.mul_le_mul_left _ (by omega)
  omega


structure Frame where
  K : Fin n → FieldMap n
  eq : ∀ j x, diff (D.q j) x (D.Th 1 x) = D.Tm x *ᵥ valF (K j) (D.P x)

def frame (R : ∀ w, D.R w = mat w) : Frame D where
  K j := (pkexp D R j).choose
  eq j := (pkexp D R j).choose_spec

variable {D} (F : Frame D)

def bvec (i : Fin n) : Vec n := Pi.single i 1
def diagN (D : CDat (Fin n) W) (j : Fin n) : Vec n := (N D j : ℂ) • bvec j
def Frame.slope (z : Vec n) (j : Fin n) :=
  valF (F.K j) (z + D.e) - valF (F.K j) z
def Frame.rem (z : Vec n) (j : Fin n) := F.slope z j - diagN D j
def Frame.A (z : Vec n) : Mat n := Matrix.of fun i j => (diagN D j - F.rem z j) i

theorem Frame.line (z : Vec n) (j : Fin n) (t : ℂ) :
    valF (F.K j) (z + t • D.e) = valF (F.K j) z + t • F.slope z j := by
  funext i
  exact D.affine _ (affine_bound D (by have := D.d_le i; have := D.d_ge j; have := D.h_pos; omega :
    D.h + D.d i - D.d j < 2 * D.h) (pkweight D (F.eq j) i)) z t

theorem Frame.zero (j : Fin n) : F.rem 0 j = 0 := by
  have h0 : valF (F.K j) 0 = 0 := by
    funext i
    have h := pkweight D (F.eq j) i 0
    rw [show D.sc 2 0 = 0 by funext l; simp [CDat.sc]] at h
    have h1 : (2 : ℂ) ^ (D.h + D.d i - D.d j) ≠ 1 := by
      intro he
      have h' : (2 : ℕ) ^ (D.h + D.d i - D.d j) = 2 ^ 0 := by simpa using
        (show (2 : ℕ) ^ (D.h + D.d i - D.d j) = 1 by exact_mod_cast he)
      have := Nat.pow_right_injective (le_refl 2) h'
      have := D.d_le j
      have := D.d_ge i
      omega
    exact (mul_eq_zero.mp (show ((2 : ℂ) ^ (D.h + D.d i - D.d j) - 1) * eval 0 (F.K j i) = 0 by
      linear_combination -h)).resolve_left (sub_ne_zero.mpr h1)
  obtain ⟨y, hy⟩ := D.P_surj D.e
  have hu : D.U D.e = 1 := by
    have e := D.U_line 0 1
    rw [one_smul, one_smul, zero_add, show D.U 0 = 0 by rw [CDat.U, D.B_zero, Matrix.mul_zero], zero_add] at e
    exact e
  have he : D.Th 1 y = y := by rw [D.Th_eq, hy, hu, pow_one, one_mulVec, D.Tm_e]
  have ht : IsUnit (D.Tm y).det := by
    have h := D.eta_U D.e
    rw [hu, Matrix.mul_one, ← hy, D.B_P] at h
    have hh := D.det_eta_unit (D.P y)
    rw [h, det_mul] at hh
    exact isUnit_of_mul_isUnit_right hh
  rw [rem, slope, h0, sub_zero, zero_add, sub_eq_zero]
  apply_fun (fun a => D.Tm y *ᵥ a)
  · beta_reduce
    rw [← hy, ← F.eq, he, diagN, mulVec_smul, bvec, mulVec_single_one]
    funext i
    exact eulerD (D.qhom j i) y
  · intro a b hab
    have := congrArg (fun x => (D.Tm y)⁻¹ *ᵥ x) hab
    simpa only [mulVec_mulVec, nonsing_inv_mul _ ht, one_mulVec] using this

theorem Frame.scale (z : Vec n) (i j : Fin n) :
    (2 : ℂ) ^ D.d j * F.rem (D.sc 2 z) j i = 2 ^ D.d i * F.rem z j i := by
  have h := congrFun (F.line (D.sc 2 z) j (2 ^ D.h * 1)) i
  rw [← D.sc_line, one_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one] at h
  change eval _ _ = eval _ _ + _ at h
  rw [pkweight D (F.eq j), pkweight D (F.eq j)] at h
  have hh : (2 : ℂ) ^ D.d j * 2 ^ (D.h + D.d i - D.d j) = 2 ^ D.h * 2 ^ D.d i := by
    rw [← pow_add, ← pow_add, Nat.add_sub_of_le (show D.d j ≤ D.h + D.d i by
      have := D.d_le j; omega)]
  have hs : (2 : ℂ) ^ D.d j * F.slope (D.sc 2 z) j i = 2 ^ D.d i * F.slope z j i := by
    apply mul_left_cancel₀ (pow_ne_zero D.h (two_ne_zero : (2 : ℂ) ≠ 0))
    rw [mul_left_comm, ← mul_assoc (2 ^ D.h) (2 ^ D.d i), ← hh, mul_assoc, ← sub_eq_iff_eq_add'.mpr h,
      ← mul_sub]
    rfl
  simp only [rem, Pi.sub_apply, mul_sub, hs]
  by_cases e : i = j
  · rw [e]
  · simp [diagN, bvec, Pi.single_eq_of_ne e]

/-- Degrees a and b are related when a nonvanishing invariant at v supplies the difference. -/
def Access (W : Subgroup (GL (Fin n) ℂ)) (v : Vec n) (a b : ℕ) :=
  a ≤ b ∧ ValueAt W v (b-a)

omit [Fintype W] in
theorem ac_refl (v : Vec n) (k : ℕ) : Access W v k k :=
  ⟨le_rfl, C 1, by rw [Nat.sub_self]; exact isHomogeneous_C _ _, IsInv.C _, by simp⟩

omit [Fintype W] in
theorem Access.trans {v : Vec n} {a b c : ℕ} (h : Access W v a b) (g : Access W v b c) :
    Access W v a c := by
  obtain ⟨h1, p, hp, hi, hn⟩ := h
  obtain ⟨h2, q, hq, hj, hm⟩ := g
  exact ⟨by omega, p*q, by rw [show c-a=b-a+(c-b) by omega]; exact hp.mul hq,
    hi.mul hj, by rw [map_mul]; exact mul_ne_zero hn hm⟩

omit [Fintype W] in
theorem gap {v : Vec n} {p : Poly n} {a b : ℕ} (hi : IsInv W p) (h0 : eval 0 p = 0)
    (h : ∀ x : Vec n, (2 : ℂ)^a * eval ((2 : ℂ) • x) p = 2^b * eval x p)
    (hn : eval v p ≠ 0) : a < b ∧ Access W v a b := by
  let g : MvPolynomial (Fin n) ℂ := ∑ m ∈ p.support, monomial m (p.coeff m * ((2 : ℂ) ^ (a + m.degree) - 2 ^ b))
  have hg : g = 0 := by
    refine pext fun z => ?_
    have h1 := h z
    rw [eval_eq', eval_eq', Finset.mul_sum, Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
    rw [map_zero, ← h1]
    simp only [g, map_sum, eval_monomial]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have : ∏ k, ((2 : ℂ) • z) k ^ m k = 2 ^ m.degree * ∏ k, z k ^ m k := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rw [Finsupp.degree_eq_sum]
    rw [this, pow_add]; ring
  have hd (m : Fin n →₀ ℕ) (hm : p.coeff m ≠ 0) : a + m.degree = b := by
    have h2 := congrArg (fun q : MvPolynomial (Fin n) ℂ => q.coeff m) hg
    simp [g, AddMonoidAlgebra.coeff_sum, coeff_monomial] at h2
    have h3 : (2 : ℂ) ^ (a + m.degree) = 2 ^ b := sub_eq_zero.mp ((h2 hm).resolve_left hm)
    exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h3)
  have hp : p.IsHomogeneous (b-a) := by
    intro m hm
    rw [show Finsupp.weight (1 : Fin n → ℕ) m = m.degree by rw [Finsupp.degree_eq_weight_one]; rfl]
    have := hd m hm
    omega
  have hlt : a < b := by
    by_contra! he
    rw [Nat.sub_eq_zero_of_le he] at hp
    have h' := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hp.totalDegree_le)
    rw [h', eval_C] at h0 hn
    exact hn h0
  exact ⟨hlt, hlt.le, p, hp, hi, hn⟩


/-- A supported eigenvector from a zero row after restriction and scalar shift. -/
theorem supported_eigen (A : Mat n) (P : Fin n → Prop) (j : Fin n) (b : ℂ)
    (hj : P j) (hrow : ∀ l, P l → A j l = (b • (1 : Mat n)) j l)
    (hstay : ∀ i l, P l → A i l ≠ 0 → P i) :
    ∃ a : Vec n, a ≠ 0 ∧ A *ᵥ a = b • a ∧ ∀ i, a i ≠ 0 → P i := by
  classical
  let B : Mat n := Matrix.of fun i l =>
    if P i then (if P l then (A - b • (1 : Mat n)) i l else 0) else (1 : Mat n) i l
  have hd : B.det = 0 := by
    refine det_eq_zero_of_row_eq_zero j fun l => ?_
    by_cases hl : P l
    · simp only [B, of_apply, hj, hl, ite_true, Matrix.sub_apply, hrow l hl, sub_self]
    · simp [B, hj, hl]
  obtain ⟨a, ha, h⟩ := exists_mulVec_eq_zero_iff.mpr hd
  have hs (i : Fin n) (hi : ¬ P i) : a i = 0 := by
    simpa [B, mulVec, dotProduct, hi, Matrix.one_apply] using congrFun h i
  refine ⟨a, ha, ?_, fun i hi => Classical.byContradiction fun hh => hi (hs i hh)⟩
  have e : (A - b • (1 : Mat n)) *ᵥ a = B *ᵥ a := by
    funext i
    simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : P l
    · by_cases hi : P i
      · simp [B, hi, hl]
      · have h0 : A i l = 0 := Classical.byContradiction fun h0 => hi (hstay i l hl h0)
        have hil : i ≠ l := by rintro rfl; contradiction
        simp [B, hi, h0, Matrix.one_apply, hil]
    · rw [hs l hl, mul_zero, mul_zero]
  rwa [sub_mulVec, smul_mulVec, one_mulVec, h, sub_eq_zero] at e

variable (D)
def phi (z : Vec n) : Vec n := D.U z *ᵥ D.e

theorem phi_eq (z : Vec n) (i : Fin n) : phi D z i = eval z (D.Up i D.last) := by
  rw [D.eval_Up, phi, CDat.e, mulVec_single_one]
  rfl

include R in
theorem invcomp (p : Poly n) : IsInv W (aeval D.p p) := by
  intro w x
  rw [eval_aeval, eval_aeval, ← R]
  exact congrArg (fun y => eval y p) (D.P_act w x)

include R in
theorem phi_value (v : Vec n) (i : Fin n) (hn : phi D (D.P v) i ≠ 0) :
    ValueAt W v (D.d i) := by
  refine ⟨aeval D.p (D.Up i D.last), hom_of_eval fun x => ?_, invcomp D R _, ?_⟩
  · rw [eval_aeval, eval_aeval]
    change eval (D.P ((2 : ℂ) • x)) _ = 2 ^ _ * eval (D.P x) _
    rw [D.P_smul, D.eval_Up, D.eval_Up]
    have e := congrFun (congrFun (D.U_sc (D.P x) (two_ne_zero : (2 : ℂ) ≠ 0)) i) D.last
    rw [diagonal_mul, Matrix.smul_apply, smul_eq_mul, mul_diagonal, D.d_last, Nat.sub_self,
      pow_zero, mul_one] at e
    apply mul_left_cancel₀ (pow_ne_zero (D.h - D.d i) (two_ne_zero : (2 : ℂ) ≠ 0))
    rw [e, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (D.d_le i)]
  · rw [eval_aeval]
    rw [phi_eq] at hn
    exact hn

variable {D}
include R in
theorem Frame.step (v : Vec n) (i j : Fin n) (hn : F.rem (D.P v) j i ≠ 0) :
    D.d j < D.d i ∧ Access W v (D.d j) (D.d i) := by
  let p := aeval D.p (NCL.tr D.e (F.K j i) - F.K j i - C (diagN D j i))
  have he (x : Vec n) : eval x p = F.rem (D.P x) j i := by
    simp only [p, eval_aeval, map_sub, eval_tr, eval_C]
    rfl
  refine gap (p := p) (invcomp D R _) (by rw [he, D.P_zero, F.zero]; rfl) ?_ (by rwa [he])
  intro x
  rw [he, he, D.P_smul, F.scale]

include R in
theorem Frame.edge (v : Vec n) (i j : Fin n) (hn : F.A (D.P v) i j ≠ 0) :
    Access W v (D.d j) (D.d i) := by
  by_cases e : i = j
  · rw [e]; exact ac_refl _ _
  apply (F.step R v i j ?_).2
  intro h
  exact hn (by simp [A, diagN, bvec, Pi.single_eq_of_ne e, h])

include R in
theorem Frame.entry (v : Vec n) (i j : Fin n) (hij : D.d i ≤ D.d j) :
    F.A (D.P v) i j = ((N D i : ℂ) • (1 : Mat n)) i j := by
  have he : F.rem (D.P v) j i = 0 := Classical.byContradiction fun e => hij.not_gt (F.step R v i j e).1
  by_cases h : i = j
  · subst j; simp [A, he, diagN, bvec]
  · simp [A, he, diagN, bvec, h]


theorem combineCols {A : Mat n} {v l : Vec n} (h : ∀ j, A.col j = l j • v)
    (a : Vec n) : A *ᵥ a = (l ⬝ᵥ a) • v := by
  funext s
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  change A.col j s * _ = _
  rw [h, Pi.smul_apply, smul_eq_mul]
  ring

/-! ### The quotient line through the vertex -/

structure VertexLine (D : CDat (Fin n) W) (v : Vec n) where
  nz : v ≠ 0
  l : Vec n
  acts : ∀ a, D.Tm v *ᵥ a = (l ⬝ᵥ a) • v

variable (D)
include R in
theorem mkLine {v : Vec n} (hv : Vertex W v) : Nonempty (VertexLine D v) := by
  have h (j : Fin n) : ∃ c : ℂ, (D.Tm v).col j = c • v :=
    hv.2 _ fun w _ hw => by
      have eq := qeq D R j w v
      rw [hw] at eq
      exact eq.symm
  choose l hl using h
  exact ⟨hv.1, l, combineCols hl⟩

namespace VertexLine
variable {D} {v : Vec n} (L : VertexLine D v)

def tau := L.l ⬝ᵥ phi D (D.P v)

theorem leq : L.l ⬝ᵥ D.e = 1 := by
  apply smul_left_injective ℂ L.nz
  beta_reduce
  rw [← L.acts, D.Tm_e, one_smul]

theorem Uact (a : Vec n) : D.U (D.P v) *ᵥ a = (L.l ⬝ᵥ a) • phi D (D.P v) := by
  have h : D.U (D.P v) *ᵥ a = D.U (D.P v) *ᵥ ((L.l ⬝ᵥ a) • D.e) := by
    rw [← sub_eq_zero, ← mulVec_sub]
    apply D.Bx
    rw [mulVec_sub, mulVec_smul, D.Tm_e, L.acts, sub_self]
  rw [h, mulVec_smul]
  rfl

theorem th : D.Th 1 v = L.tau • v := by
  rw [D.Th_eq, pow_one, L.acts]
  rfl

theorem tau_ne : L.tau ≠ 0 := by
  intro h
  apply L.nz
  exact D.Th_zero 1 v (by rw [L.th, h, zero_smul])

theorem other : ∃ y, D.P y = D.P v + (-L.tau) • D.e ∧ D.P y ∉ D.Q := by
  obtain ⟨y, hy⟩ := D.P_surj (D.P v + (-L.tau) • D.e)
  refine ⟨y, hy, fun h => ?_⟩
  have hk : D.B (D.P y) *ᵥ phi D (D.P v) = 0 := by
    rw [hy, neg_smul, ← sub_eq_add_neg, ← D.eigen_iff, L.Uact]
    rfl
  have hn : phi D (D.P v) ≠ 0 := by
    intro he
    exact L.tau_ne (by rw [tau, he, dotProduct_zero])
  exact h (exists_mulVec_eq_zero_iff.mp ⟨_, hn, hk⟩)

theorem unitT {t : ℂ} {x : Vec n} (hx : D.P x = D.P v + t • D.e)
    (ht : t ≠ 0) (ht' : t + L.tau ≠ 0) : IsUnit (D.Tm x).det := by
  apply isUnit_iff_ne_zero.mpr
  intro h
  obtain ⟨a, ha, he⟩ := exists_mulVec_eq_zero_iff.mpr h
  have hh := D.Bx _ _ he
  rw [hx, D.U_line, add_mulVec, smul_mulVec, one_mulVec, L.Uact] at hh
  have e := congrArg (fun b => L.l ⬝ᵥ b) hh
  simp only [dotProduct_add, dotProduct_smul, dotProduct_zero, smul_eq_mul] at e
  have h0 : L.l ⬝ᵥ a = 0 := (mul_eq_zero.mp (show (t + L.tau) * (L.l ⬝ᵥ a) = 0 by
    unfold tau
    linear_combination e)).resolve_left ht'
  rw [h0, zero_smul, zero_add] at hh
  exact ha ((smul_eq_zero.mp hh).resolve_left ht)

theorem diagAct (j : Fin n) (x : Vec n) :
    diff (D.q j) x x = D.Tm x *ᵥ diagN D j := by
  rw [diagN, mulVec_smul, bvec, mulVec_single_one]
  exact funext fun i => eulerD (D.qhom j i) x

theorem diff_scal (G : FieldMap n) (x u : Vec n) (c : ℂ) :
    diff G x (c • u) = c • diff G x u :=
  funext fun _ => Printed.de_smul' _ _ _ _

theorem intercept (j : Fin n) :
    valF (F.K j) (D.P v) = L.tau • F.rem (D.P v) j +
      (L.l ⬝ᵥ (F.A (D.P v)).col j) • phi D (D.P v) := by
  obtain ⟨y, hy, -⟩ := L.other
  have hφ : D.Tm y *ᵥ phi D (D.P v) = 0 := by
    rw [← D.ker_B, hy, neg_smul, ← sub_eq_add_neg, ← D.eigen_iff, L.Uact]
    rfl
  have hh : D.Th 1 y = (-L.tau) • y := by
    rw [D.Th_eq, pow_one, hy, D.U_line, add_mulVec, smul_mulVec, one_mulVec,
      mulVec_add, mulVec_smul, D.Tm_e, ← phi, hφ, zero_add]
  let b := valF (F.K j) (D.P v) - L.tau • F.rem (D.P v) j
  have hb : D.Tm y *ᵥ b = 0 := by
    have e := F.eq j y
    rw [hh, diff_scal, diagAct, hy, F.line, mulVec_add, mulVec_smul, neg_smul, neg_smul] at e
    simp only [b, Frame.rem, mulVec_sub, mulVec_smul, smul_sub]
    rw [← sub_eq_add_neg] at e
    rw [sub_sub_eq_add_sub, add_sub_right_comm, ← e, neg_add_cancel]
  have h1 := D.Bx _ _ hb
  rw [hy, D.U_line, add_mulVec, smul_mulVec, one_mulVec, L.Uact, neg_smul,
    ← sub_eq_add_neg, sub_eq_zero] at h1
  have h2 := F.eq j v
  rw [L.th, diff_scal, diagAct, L.acts, L.acts, smul_smul] at h2
  have h3 := smul_left_injective ℂ L.nz h2
  have h4 : L.l ⬝ᵥ b = L.tau * (L.l ⬝ᵥ (F.A (D.P v)).col j) := by
    change L.l ⬝ᵥ (_ - _ • _) = L.tau * (L.l ⬝ᵥ (diagN D j - F.rem (D.P v) j))
    rw [dotProduct_sub, dotProduct_sub, dotProduct_smul, smul_eq_mul, ← h3, mul_sub]
  rw [h4, mul_smul] at h1
  have h5 := smul_right_injective _ L.tau_ne h1
  exact (eq_add_of_sub_eq' h5.symm)

def dir (x : Vec n) (t : ℂ) := (t + (t + L.tau)) • x - D.Th 1 x

theorem Jdir (x : Vec n) (t : ℂ) (hx : D.P x = D.P v + t • D.e) :
    D.J x *ᵥ L.dir x t = ((D.h : ℂ) * t * (t + L.tau)) • D.e := by
  have h : L.dir x t = D.Tm x *ᵥ ((t + L.tau) • D.e - phi D (D.P v)) := by
    rw [dir, D.Th_eq, pow_one, hx, D.U_line, add_mulVec, smul_mulVec, one_mulVec,
      mulVec_add, mulVec_sub, mulVec_smul, mulVec_smul, D.Tm_e, ← phi, add_smul]
    abel
  rw [h, mulVec_mulVec, ← D.B_P, hx, ← D.eta_U, ← mulVec_mulVec, D.eta_line,
    D.U_line, add_mulVec, smul_mulVec, one_mulVec, L.Uact, dotProduct_sub,
    dotProduct_smul, L.leq, smul_eq_mul, mul_one, ← tau, add_sub_cancel_right,
    smul_sub, add_sub_cancel, mulVec_smul, mulVec_smul, D.eta_e, smul_smul, smul_smul]
  congr 1
  ring

theorem dcol (x : Vec n) (t : ℂ) (hx : D.P x = D.P v + t • D.e) (j : Fin n) :
    diff (D.q j) x (L.dir x t) =
      D.Tm x *ᵥ ((t + L.tau) • (F.A (D.P v)).col j -
        (L.l ⬝ᵥ (F.A (D.P v)).col j) • phi D (D.P v)) := by
  have e (G : FieldMap n) (u w : Vec n) :
      diff G x (u-w) = diff G x u - diff G x w := by
    funext i
    exact dotProduct_sub _ _ _
  rw [dir, e, diff_scal, diagAct, F.eq, hx, F.line, L.intercept F,
    ← mulVec_smul, ← mulVec_sub]
  congr 1
  change _ = (t + L.tau) • (diagN D j - F.rem (D.P v) j) - _
  rw [Frame.rem]
  module
end VertexLine


/-! ### Descent of the scalar differential equation to the quotient -/

section Scalar
theorem eulerSupport {p : Polynomial ℂ} {h b d : ℕ} {τ : ℂ}
    (he : ∀ t : ℂ, t ≠ 0 → t + τ ≠ 0 →
      (h : ℂ) * t * p.derivative.eval t = (b : ℂ) * d * p.eval t) :
    ∀ k, p.coeff k ≠ 0 → h*k = b*d := by
  have e : Polynomial.C (h : ℂ) * (p.derivative * Polynomial.X) =
      Polynomial.C ((b : ℂ) * d) * p := by
    apply mul_left_cancel₀ (show Polynomial.X * (Polynomial.X + Polynomial.C τ) ≠
        (0 : Polynomial ℂ) from mul_ne_zero Polynomial.X_ne_zero (by
          intro hh
          have := congrArg (fun q : Polynomial ℂ => q.coeff 1) hh
          simp at this))
    apply Polynomial.funext
    intro t
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_C]
    by_cases ht : t = 0
    · simp [ht]
    by_cases ht' : t + τ = 0
    · simp [ht']
    rw [← he t ht ht']
    ring
  have hcoeff (k : ℕ) (hk : p.coeff k ≠ 0) : h*k = b*d := by
    have hh := congrArg (fun q : Polynomial ℂ => q.coeff k) e
    simp only [Polynomial.coeff_C_mul] at hh
    have e' : (p.derivative * Polynomial.X).coeff k = (k : ℂ) * p.coeff k := by
      cases k with
      | zero => simp
      | succ m => rw [Polynomial.coeff_mul_X, Polynomial.coeff_derivative, mul_comm]; push_cast; rfl
    rw [e', ← mul_assoc] at hh
    exact_mod_cast mul_right_cancel₀ hk hh
  exact hcoeff

theorem polyEuler {p : Polynomial ℂ} {h b d : ℕ} {τ : ℂ}
    (h0 : 0 < h) (hd : 0 < d) (hc : Nat.Coprime h b)
    (he : ∀ t : ℂ, t ≠ 0 → t + τ ≠ 0 →
      (h : ℂ) * t * p.derivative.eval t = (b : ℂ) * d * p.eval t) :
    (d < h → p = 0) ∧ (d = h → ∀ t : ℂ, p.eval t = p.coeff b * t^b) := by
  have hcoeff := eulerSupport he
  constructor
  · intro hlt
    ext k
    rw [Polynomial.coeff_zero]
    by_contra hk
    have hdiv : h ∣ b*d := ⟨k, (hcoeff k hk).symm⟩
    exact hlt.not_ge (Nat.le_of_dvd hd (hc.dvd_of_dvd_mul_left hdiv))
  · rintro rfl t
    have ep : p = Polynomial.C (p.coeff b) * Polynomial.X ^ b := by
      ext k
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with hkb
      · subst k; rw [mul_one]
      · rw [mul_zero]
        by_contra hk
        have hh := hcoeff k hk
        rw [mul_comm b] at hh
        have := Nat.eq_of_mul_eq_mul_left (by omega) hh
        exact hkb (by omega)
    conv_lhs => rw [ep]
    simp
end Scalar

namespace VertexLine
variable {D} {v : Vec n} (L : VertexLine D v)
def Flow (G : FieldMap n) (b : ℕ) : Prop :=
  ∀ t : ℂ, t ≠ 0 → t + L.tau ≠ 0 → ∀ x, D.P x = D.P v + t • D.e →
    diff G x (L.dir x t) = ((t + L.tau) * b) • valF G x

theorem flowPoly {b : ℕ} {G : FieldMap n} (hg : L.Flow G b)
    (i : Fin n) {q : Poly n} (hq : q.IsHomogeneous (D.d i))
    (hi : ∀ (w : W) x, eval (valF G (D.act w x)) q = eval (valF G x) q) :
    ∃ p : Polynomial ℂ, (∀ t : ℂ, t ≠ 0 → t + L.tau ≠ 0 →
      (D.h : ℂ) * t * p.derivative.eval t = (b : ℂ) * D.d i * p.eval t) ∧
      ∀ (t : ℂ) x, D.P x = D.P v + t • D.e →
      eval (valF G x) q = p.eval t := by
  obtain ⟨f, hf⟩ := D.gen (aeval G q) (by
    intro w x
    rw [eval_aeval, eval_aeval]
    exact hi w x)
  obtain ⟨p, hp⟩ := line_poly f (D.P v) D.e
  have he (t : ℂ) (ht : t ≠ 0) (ht' : t + L.tau ≠ 0) :
      (D.h : ℂ) * t * p.derivative.eval t = (b : ℂ) * D.d i * p.eval t := by
    obtain ⟨x, hx⟩ := D.P_surj (D.P v + t • D.e)
    have hder : de (D.P x) D.e f = p.derivative.eval t := by
      rw [hx]
      have hline : HasDerivAt (fun a : ℂ => D.P v + a • D.e) D.e t := by
        simpa using ((hasDerivAt_id t).smul_const D.e).const_add (D.P v)
      have h1 := deriv_curve f hline
      simp only [← hp] at h1
      exact h1.unique (p.hasDerivAt t)
    have hval : eval (valF G x) q = p.eval t := by
      rw [hp, ← hx]
      change eval (fun j => eval x (G j)) q = eval (fun j => eval x (D.p j)) f
      rw [← eval_aeval, ← eval_aeval, hf]
    have e := congrArg (de x (L.dir x t)) hf
    rw [chainDe, chainDe, hg t ht ht' x hx, Printed.de_smul', eulerD hq, hval] at e
    change _ = de (D.P x) (D.J x *ᵥ L.dir x t) f at e
    rw [L.Jdir x t hx, Printed.de_smul', hder] at e
    apply mul_left_cancel₀ ht'
    linear_combination -e
  refine ⟨p, he, fun t x hx => ?_⟩
  rw [hp, ← hx]
  change eval (fun j => eval x (G j)) q = eval (fun j => eval x (D.p j)) f
  rw [← eval_aeval, ← eval_aeval, hf]

theorem descend {b : ℕ} {G : FieldMap n} (hg : L.Flow G b) (hc : Nat.Coprime D.h b)
    (i : Fin n) {q : Poly n} (hq : q.IsHomogeneous (D.d i))
    (hi : ∀ (w : W) x, eval (valF G (D.act w x)) q = eval (valF G x) q) :
    ∃ c : ℂ, ∀ (t : ℂ) x, D.P x = D.P v + t • D.e →
      eval (valF G x) q = if i = D.last then c * t^b else 0 := by
  obtain ⟨p, he, hp⟩ := L.flowPoly hg i hq hi
  obtain ⟨h1, h2⟩ := polyEuler D.h_pos (by have := D.d_ge i; omega) hc he
  refine ⟨p.coeff b, fun t x hx => ?_⟩
  rw [hp t x hx]
  split_ifs with h
  · exact h2 (h ▸ D.d_last) t
  · rw [h1 (D.d_lt i h), Polynomial.eval_zero]

theorem noFlow {b : ℕ} {G : FieldMap n} (hg : L.Flow G b) (hc : Nat.Coprime D.h b)
    (σ : ℂ ≃+* ℂ)
    (heq : ∀ (w : W) x, tv σ.symm (valF G (D.act w x)) = D.act w (tv σ.symm (valF G x)))
    (hn : ∀ x, IsUnit (D.Tm x).det → valF G x ≠ 0) : False := by
  classical
  have hq (i : Fin n) : (tp σ (D.p i)).IsHomogeneous (D.d i) := by
    apply hom_of_eval
    intro x
    rw [tp_eval', tp_eval', tv_smul, hom_eval (D.hom i), map_mul, map_pow, σ.apply_symm_apply]
  choose c h using fun i => L.descend hg hc i (hq i) (by
    intro w x
    rw [tp_eval', tp_eval', heq]
    exact congrArg σ (D.inv w _ i))
  obtain ⟨y, hy, hy'⟩ := L.other
  let Y := tv σ.symm (valF G y)
  have hY : D.P Y = (D.P Y D.last) • D.e := by
    funext i
    by_cases hi : i = D.last
    · subst i; simp [CDat.e]
    · have h1 := h i _ y hy
      rw [tp_eval'] at h1
      simp [hi] at h1
      simp [CDat.e, Pi.single_eq_of_ne hi, CDat.P, Y, h1]
  have hz : D.P Y D.last = 0 := by
    by_contra h0
    apply hy'
    rw [D.mem_Q]
    intro w hw
    apply (D.mem_Q Y).mp
    · change (D.B (D.P Y)).det ≠ 0
      rw [hY, ← zero_add ((D.P Y D.last) • D.e), D.B_line, D.B_zero, zero_add, det_smul]
      exact mul_ne_zero (pow_ne_zero _ h0) D.det_eta_ne.1
    · rw [← heq, hw]
  have hc0 := h D.last _ y hy
  simp only [tp_eval', ite_true, show eval (tv σ.symm (valF G y)) (D.p D.last) = 0 from hz,
    map_zero] at hc0
  have hcl := (mul_eq_zero.mp hc0.symm).resolve_right (pow_ne_zero _ (neg_ne_zero.mpr L.tau_ne))
  obtain ⟨x, hx⟩ := D.P_surj (D.P v + L.tau • D.e)
  have hu := L.unitT hx L.tau_ne (show L.tau + L.tau ≠ 0 by
    rw [← two_mul]; exact mul_ne_zero two_ne_zero L.tau_ne)
  apply hn x hu
  apply tv_inj σ.symm
  rw [tv_zero]
  apply D.P_eq_zero
  funext i
  have h1 := h i _ x hx
  rw [tp_eval'] at h1
  split_ifs at h1 with hi
  · rw [hi, hcl, zero_mul] at h1
    subst i
    exact σ.injective (h1.trans (map_zero σ).symm)
  · exact σ.injective (h1.trans (map_zero σ).symm)
end VertexLine


namespace VertexLine
variable {D} {v : Vec n} (L : VertexLine D v)

theorem extendCol {M B : Mat n} (h : ∀ i, M.col i = B.col i) (a : Vec n) :
    M *ᵥ a = B *ᵥ a := by
  rw [show M = B from Matrix.ext fun i j => congrFun (h j) i]

theorem dmat (x : Vec n) (t : ℂ) (hx : D.P x = D.P v + t • D.e) (a : Vec n) :
    dv x (L.dir x t) D.Tmp *ᵥ a =
      D.Tm x *ᵥ ((t + L.tau) • (F.A (D.P v) *ᵥ a) -
        (L.l ⬝ᵥ (F.A (D.P v) *ᵥ a)) • phi D (D.P v)) := by
  have h (j : Fin n) :
      (dv x (L.dir x t) D.Tmp).col j =
      (D.Tm x * ((t + L.tau) • (1 : Mat n) - D.U (D.P v)) * F.A (D.P v)).col j := by
    have col (A B : Mat n) : (A * B).col j = A *ᵥ B.col j := rfl
    rw [← Td, L.dcol F x t hx, Matrix.mul_assoc, col, col,
      sub_mulVec, smul_mulVec, one_mulVec, L.Uact]
  rw [extendCol h a, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, smul_mulVec,
    one_mulVec, L.Uact]

theorem eigenFlow (j : Fin n)
    {a : Vec n} (he : F.A (D.P v) *ᵥ a = (N D j : ℂ) • a) :
    L.l ⬝ᵥ a = 0 → ∃ G : FieldMap n, L.Flow G (N D j) ∧ ∀ x, valF G x = D.Tm x *ᵥ a := by
  intro h
  let G : FieldMap n := fun i => ∑ k, D.q k i * C (a k)
  have val (x : Vec n) : valF G x = D.Tm x *ᵥ a := by
    funext i
    simp [valF, G, CDat.Tm, mulVec, dotProduct]
  have hG : L.Flow G (N D j) := by
    intro t ht ht' x hx
    have hd : diff G x (L.dir x t) = dv x (L.dir x t) D.Tmp *ᵥ a := by
      funext i
      simp [diff, G, de_sum, de_mul, de_C, dv, CDat.Tmp, mulVec, dotProduct]
    rw [hd, val, L.dmat F x t hx, he, dotProduct_smul, h, smul_zero, zero_smul, sub_zero,
      smul_smul, mulVec_smul]
  exact ⟨G, hG, val⟩

theorem right_ne (j : Fin n) (hc : Nat.Coprime (D.d j - 1) D.h)
    {a : Vec n} (ha : a ≠ 0) (he : F.A (D.P v) *ᵥ a = (N D j : ℂ) • a) :
    L.l ⬝ᵥ a ≠ 0 := by
  intro h
  obtain ⟨G, hG, val⟩ := L.eigenFlow F j he h
  have hc' : Nat.Coprime D.h (N D j) := by
    rw [show N D j = D.h - (D.d j - 1) by have := D.d_ge j; unfold N; omega]
    exact (Nat.coprime_self_sub_right (by have := D.d_le j; omega)).mpr hc.symm
  refine L.noFlow hG hc' (RingEquiv.refl ℂ) ?_ ?_
  · intro w x
    rw [val, val, D.Tm_act, ← mulVec_mulVec]
    rfl
  · intro x hu he
    rw [val] at he
    exact hu.ne_zero (exists_mulVec_eq_zero_iff.mp ⟨_, ha, he⟩)

theorem right (j : Fin n) (hc : Nat.Coprime (D.d j - 1) D.h) (R : ∀ w, D.R w = mat w) :
    ∃ a : Vec n, L.l ⬝ᵥ a ≠ 0 ∧ F.A (D.P v) *ᵥ a = (N D j : ℂ) • a ∧
      ∀ i, a i ≠ 0 → Access W v (D.d j) (D.d i) := by
  obtain ⟨a, ha, he, hs⟩ := supported_eigen (F.A (D.P v))
    (fun i => Access W v (D.d j) (D.d i)) j (N D j) (ac_refl v _)
    (fun l hl => F.entry R v j l hl.1)
    (fun i l hl hn => hl.trans (F.edge R v i l hn))
  exact ⟨a, L.right_ne F j hc ha he, he, hs⟩
end VertexLine


/-! ### The dual equation and nonvanishing of invariants -/

section Transpose
def pairM : Mat n :=
  ∑ w : W, (D.R w).map (starRingEnd ℂ) * (D.R w)ᵀ

theorem pair_val (a : Vec n) :
    star (pairM D *ᵥ a) = ∑ w : W, D.R w *ᵥ star (a ᵥ* D.R w) := by
  rw [pairM, sum_mulVec, star_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← mulVec_mulVec, mulVec_transpose]
  funext i
  simp [mulVec, dotProduct, star_sum, mul_comm]

theorem pair_act (g : W) (a b : Vec n) (hab : b ᵥ* D.R g = a) :
    star (pairM D *ᵥ b) = D.act g (star (pairM D *ᵥ a)) := by
  rw [pair_val, pair_val, map_sum]
  symm
  refine Finset.sum_bij (fun w _ => g*w) (fun w _ => Finset.mem_univ _)
    (fun _ _ _ _ h => mul_left_cancel h) (fun w _ => ⟨g⁻¹*w, Finset.mem_univ _, by group⟩)
    (fun w _ => ?_)
  rw [Rp.act_apply, mulVec_mulVec, D.R_mul, ← vecMul_vecMul, hab]

open scoped ComplexOrder in
theorem pair_inj (a : Vec n) (ha : pairM D *ᵥ a = 0) : a = 0 := by
  have he := congrArg (fun v => a ⬝ᵥ v) (pair_val D a)
  simp only [ha, star_zero, dotProduct_zero, dotProduct_sum, dotProduct_mulVec] at he
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (f := fun w : W => (a ᵥ* D.R w) ⬝ᵥ star (a ᵥ* D.R w)) (fun w _ => by
      apply Finset.sum_nonneg
      exact fun i _ => mul_star_self_nonneg _)).mp he.symm 1 (Finset.mem_univ _)
  rw [D.R_one, vecMul_one] at h0
  exact dotProduct_self_star_eq_zero.mp h0

variable {D} {v : Vec n} (L : VertexLine D v)

def gradF (D : CDat (Fin n) W) (b : Vec n) : FieldMap n :=
  fun i => ∑ j, C (b j) * pderiv i (D.p j)

theorem gradVal (b x : Vec n) : valF (gradF D b) x = b ᵥ* D.J x := by
  funext i
  simp [gradF, valF, vecMul, dotProduct, CDat.J]

theorem gradTransform (b : Vec n) (w : W) (x : Vec n) :
    valF (gradF D b) (D.act w x) ᵥ* D.R w = valF (gradF D b) x := by
  rw [gradVal, gradVal, vecMul_vecMul, D.J_act]

def prodP (D : CDat (Fin n) W) (G : FieldMap n) (j : Fin n) : Poly n := ∑ i, G i * D.q j i

theorem prodD (G : FieldMap n) (j : Fin n) (x u : Vec n) :
    de x u (prodP (D := D) G j) =
      diff G x u ⬝ᵥ (D.Tm x).col j + valF G x ⬝ᵥ diff (D.q j) x u := by
  simp [prodP, de_sum, de_mul, Finset.sum_add_distrib, diff, valF, dotProduct, CDat.Tm]

theorem gradP (b : Vec n) (j : Fin n) :
    prodP (D := D) (gradF D b) j = ∑ i, C (b i) * aeval D.p (D.Bp i j) := by
  apply pext
  intro x
  have h : eval x (prodP (D := D) (gradF D b) j) =
      valF (gradF D b) x ⬝ᵥ (D.Tm x).col j := by
    simp [prodP, valF, dotProduct, CDat.Tm]
  rw [h, gradVal]
  change ((b ᵥ* D.J x) ᵥ* D.Tm x) j = _
  rw [vecMul_vecMul, ← D.B_P]
  simp only [vecMul, dotProduct, CDat.B, of_apply, map_sum, map_mul, eval_C, eval_aeval]
  rfl

theorem VertexLine.gradFlow {c : Vec n} {m : ℕ} (hm : m ≤ D.h)
    (hφ : c ⬝ᵥ phi D (D.P v) = 0)
    (he : c ᵥ* F.A (D.P v) = (m : ℂ) • c) :
    L.Flow (gradF D (c ᵥ* (D.eta (D.P v))⁻¹)) (D.h-m) := by
  intro t ht ht' x hx
  let b := c ᵥ* (D.eta (D.P v))⁻¹
  let G := gradF D b
  have hb : b ᵥ* D.eta (D.P v) = c := by
    rw [show b = c ᵥ* (D.eta (D.P v))⁻¹ from rfl, vecMul_vecMul, nonsing_inv_mul _ (D.det_eta_unit _), vecMul_one]
  have hv : valF G x ᵥ* D.Tm x = t • c := by
    rw [show G = gradF D b from rfl, gradVal, vecMul_vecMul, ← D.B_P, hx, ← D.eta_U,
      ← vecMul_vecMul, D.eta_line, hb, D.U_line, vecMul_add, vecMul_smul, vecMul_one]
    have h0 : c ᵥ* D.U (D.P v) = 0 := by
      funext j
      have e := congrArg (fun a => c ⬝ᵥ a) (L.Uact (bvec j))
      simp only [bvec, mulVec_single_one, dotProduct_smul, hφ, smul_zero] at e
      exact e
    rw [h0, zero_add]
  have hd (j : Fin n) : de x (L.dir x t) (prodP (D := D) G j) =
      (D.h : ℂ) * t * (t + L.tau) * c j := by
    rw [show G = gradF D b from rfl, gradP, de_sum]
    simp only [de_mul, de_C, zero_mul, zero_add, eval_C, D.de_cp, L.Jdir x t hx,
      dotProduct_smul, smul_eq_mul]
    have hh (i) : grad (D.Bp i j) (D.P x) ⬝ᵥ D.e = D.eta (D.P v) i j := by
      rw [CDat.e, dotProduct_single, mul_one, D.grad_last, hx, D.eta_line]
    conv_rhs => rw [← hb]
    change _ = _ * ∑ i, b i * D.eta (D.P v) i j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_

    rw [hh]
    ring
  have e : diff G x (L.dir x t) ᵥ* D.Tm x =
      (((t + L.tau) * ↑(D.h-m)) • valF G x) ᵥ* D.Tm x := by
    rw [smul_vecMul, hv]
    funext j
    have hh := hd j
    rw [prodD, L.dcol F x t hx, dotProduct_mulVec, hv, smul_dotProduct, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, hφ, smul_zero, sub_zero, smul_eq_mul, smul_eq_mul] at hh
    have hhe : c ⬝ᵥ (F.A (D.P v)).col j = (m : ℂ) * c j := congrFun he j
    rw [hhe] at hh
    simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_sub hm]
    change diff G x (L.dir x t) ⬝ᵥ (D.Tm x).col j = _
    linear_combination hh
  have e' := congrArg (fun a => a ᵥ* (D.Tm x)⁻¹) e
  simp only [vecMul_vecMul, mul_nonsing_inv _ (L.unitT hx ht ht'), vecMul_one] at e'
  exact e'
end Transpose


namespace VertexLine
variable {D} {v : Vec n} (L : VertexLine D v)

include L in
theorem left_ne (j : Fin n) (hc : Nat.Coprime (D.d j - 1) D.h)
    {c : Vec n} (ha : c ≠ 0) (he : c ᵥ* F.A (D.P v) = (N D j : ℂ) • c) :
    c ⬝ᵥ phi D (D.P v) ≠ 0 := by
  intro h
  let b := c ᵥ* (D.eta (D.P v))⁻¹
  let G := gradF D b
  let H : FieldMap n := fun i => ∑ k, C (pairM D i k) * G k
  have hv (x : Vec n) : valF H x = pairM D *ᵥ valF G x := by
    funext i
    simp [valF, H, mulVec, dotProduct]
  have hm : N D j ≤ D.h := by
    have := D.d_ge j
    unfold N
    omega
  have hG : L.Flow G (D.h - N D j) := L.gradFlow F hm h he
  have hH : L.Flow H (D.h - N D j) := by
    intro t ht ht' x hx
    have hd (u) : diff H x u = pairM D *ᵥ diff G x u := by
      funext i
      simp [diff, H, de_sum, de_mul, de_C, mulVec, dotProduct]
    rw [hd, hv, hG t ht ht' x hx, mulVec_smul]
  have hc' : Nat.Coprime D.h (D.h - N D j) := by
    rw [show D.h - N D j = D.d j - 1 by have := D.d_le j; unfold N; omega]
    exact hc.symm
  refine L.noFlow hH hc' starRingAut ?_ ?_
  · intro w x
    rw [hv, hv]
    exact pair_act D w _ _ (gradTransform b w x)
  · intro x hu hz
    rw [hv] at hz
    have h0 := pair_inj D _ hz
    rw [show G = gradF D b from rfl, gradVal] at h0
    have hj : IsUnit (D.J x).det := by
      apply isUnit_iff_ne_zero.mpr
      apply D.det_J_ne_zero
      intro w hw
      apply D.act_eq_all
      intro u
      have h := D.Tm_fixed x ((D.Tm x)⁻¹ *ᵥ u) w hw
      rwa [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec] at h
    have h1 := congrArg (fun a => a ᵥ* (D.J x)⁻¹) h0
    simp only [vecMul_vecMul, mul_nonsing_inv _ hj, vecMul_one, zero_vecMul] at h1
    have h2 := congrArg (fun a => a ᵥ* D.eta (D.P v)) h1
    simp only [b, vecMul_vecMul, nonsing_inv_mul _ (D.det_eta_unit _), vecMul_one,
      zero_vecMul] at h2
    exact ha h2

include L F in
theorem value (j : Fin n) (hc : Nat.Coprime (D.d j - 1) D.h) (R : ∀ w, D.R w = mat w) :
    ValueAt W v (D.d j) := by
  have hr (i : Fin n) (hi : Access W v (D.d i) (D.d j)) :
      (F.A (D.P v))ᵀ j i = ((N D j : ℂ) • (1 : Mat n)) j i := by
    rw [transpose_apply, F.entry R v i j hi.1]
    by_cases e : i = j
    · subst i; rfl
    · simp [e, Ne.symm e]
  obtain ⟨c, h0, he, hs⟩ := supported_eigen (F.A (D.P v))ᵀ
    (fun i => Access W v (D.d i) (D.d j)) j (N D j) (ac_refl v _) hr
    (fun i l hl hn => (F.edge R v l i hn).trans hl)
  rw [mulVec_transpose] at he
  have hn := L.left_ne F j hc h0 he
  by_contra no
  apply hn
  apply Finset.sum_eq_zero
  intro i _
  by_cases hci : c i = 0
  · rw [hci, zero_mul]
  by_cases hp : phi D (D.P v) i = 0
  · rw [hp, mul_zero]
  have hav : Access W v 0 (D.d i) := ⟨Nat.zero_le _, by
    rw [Nat.sub_zero]; exact phi_value D R v i hp⟩
  have hh := (hav.trans (hs i hci)).2
  rw [Nat.sub_zero] at hh
  exact (no hh).elim
end VertexLine


namespace VertexLine
variable {D} {v u : Vec n} (L : VertexLine D v)

/-! ### The normal derivative of the parking map -/

theorem eval_deriv {m : Vec n}
    (hm : ∀ j, diff (D.q j) v u = m j • u)
    (hin : ∀ p, IsInv W p → de v u p = 0)
    (R : ∀ w, D.R w = mat w)
    (G a : FieldMap n) (he : ∀ x, valF G x = D.Tm x *ᵥ valF a (D.P x)) :
    diff G v u = (m ⬝ᵥ valF a (D.P v)) • u := by
  funext i
  have h : G i = ∑ j, D.q j i * aeval D.p (a j) := by
    apply pext
    intro x
    change valF G x i = _
    rw [he]
    simp only [mulVec, dotProduct, map_sum, map_mul, eval_aeval]
    rfl
  change de v u (G i) = _
  rw [h, de_sum, Pi.smul_apply, smul_eq_mul, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [de_mul, hin _ (invcomp D R _), mul_zero, add_zero, eval_aeval,
    show de v u (D.q j i) = m j * u i from congrFun (hm j) i]
  rw [mul_right_comm]
  rfl

theorem dth {m : Vec n}
    (hm : ∀ j, diff (D.q j) v u = m j • u)
    (hin : ∀ p, IsInv W p → de v u p = 0)
    (R : ∀ w, D.R w = mat w) :
    diff (D.Tp 1) v u = (m ⬝ᵥ phi D (D.P v)) • u := by
  rw [show phi D (D.P v) = valF (fun i => D.Up i D.last) (D.P v) from
    funext (phi_eq D (D.P v))]
  apply eval_deriv hm hin R (D.Tp 1) (fun i => D.Up i D.last)
  intro x
  change D.Th 1 x = _
  rw [D.Th_eq, pow_one, CDat.e, mulVec_single_one]
  congr 1
  exact funext fun i => (D.eval_Up _ i D.last).symm

theorem simple {μ : ℂ} (hu : u ≠ 0) (hμ : diff (D.Tp 1) v u = μ • u) :
    μ ≠ L.tau := by
  intro eμ
  rw [eμ] at hμ
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq L.tau⁻¹ D.h_pos
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_pow D.h_pos.ne'] at ha
    exact inv_ne_zero L.tau_ne ha.symm
  have hfix : D.Th 1 (a • v) = a • v := by
    rw [D.Th_smul 1 v ha0, one_mul, pow_succ, ha, L.th, smul_smul, mul_right_comm,
      inv_mul_cancel₀ L.tau_ne, one_mul]
  apply hu
  refine D.Th_simple bgSplit 1 le_rfl _ hfix u fun i => ?_
  have e := congrFun hμ i
  change de v u (D.Tp 1 i) = L.tau * u i at e
  have h (j : Fin n) : eval (a • v) (pderiv j (D.Tp 1 i)) =
      L.tau⁻¹ * eval v (pderiv j (D.Tp 1 i)) := by
    rw [hom_eval ((D.Tp_hom 1 i).pderiv), one_mul, Nat.add_sub_cancel, ha]
  simp only [h, mul_assoc, ← Finset.mul_sum]
  change L.tau⁻¹ * de v u (D.Tp 1 i) = u i
  rw [e, inv_mul_cancel_left₀ L.tau_ne]

theorem dpk (j i : Fin n) {μ : ℂ} (hμ : diff (D.Tp 1) v u = μ • u) :
    de v u (pk D j i) = (L.tau * ((N D j : ℂ) - 1) + μ) * de v u (D.q j i) := by
  let f := D.q j i
  have he : ∑ k, pderiv k f * X k = C (N D j : ℂ) * f := by
    apply pext
    intro y
    simp only [map_sum, map_mul, eval_X, eval_C]
    exact eulerD (D.qhom j i) y
  have hde := congrArg (de v u) he
  rw [de_sum, de_mul, de_C, zero_mul, zero_add, eval_C] at hde
  have e (k : Fin n) : de v u (pderiv k f * D.Tp 1 k) =
      L.tau * de v u (pderiv k f * X k) +
        (μ - L.tau) * (eval v (pderiv k f) * u k) := by
    rw [de_mul, de_mul, de_X, eval_X,
      show eval v (D.Tp 1 k) = L.tau * v k from congrFun L.th k,
      show de v u (D.Tp 1 k) = μ * u k from congrFun hμ k]
    ring
  change de v u (∑ k, pderiv k f * D.Tp 1 k) = _ * de v u f
  rw [de_sum]
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hde]
  change _ + (μ - L.tau) * de v u f = _
  ring

theorem residue {m : Vec n}
    (hu : u ≠ 0) (hm : ∀ j, diff (D.q j) v u = m j • u)
    (hin : ∀ p, IsInv W p → de v u p = 0)
    (R : ∀ w, D.R w = mat w) (a : Vec n) :
    let μ := m ⬝ᵥ phi D (D.P v)
    (μ - L.tau) * (m ⬝ᵥ a) =
      μ * (L.l ⬝ᵥ (F.A (D.P v) *ᵥ a)) - L.tau * (m ⬝ᵥ (F.A (D.P v) *ᵥ a)) := by
  let μ := m ⬝ᵥ phi D (D.P v)
  have hμ : diff (D.Tp 1) v u = μ • u := dth hm hin R
  obtain ⟨s, hs⟩ : ∃ s, u s ≠ 0 := Function.ne_iff.mp hu
  have h (j : Fin n) : (μ - L.tau) * m j =
      μ * (L.l ᵥ* F.A (D.P v)) j - L.tau * (m ᵥ* F.A (D.P v)) j := by
    have hh := congrFun (eval_deriv hm hin R (pk D j) (F.K j)
      (fun x => (pkval D j x).trans (F.eq j x))) s
    change de v u (pk D j s) = (m ⬝ᵥ valF (F.K j) (D.P v)) * u s at hh
    rw [L.dpk j s hμ, show de v u (D.q j s) = m j * u s from congrFun (hm j) s,
      L.intercept F, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, ← show μ = m ⬝ᵥ phi D (D.P v) from rfl] at hh
    have e : (m ᵥ* F.A (D.P v)) j = (N D j : ℂ) * m j - m ⬝ᵥ F.rem (D.P v) j := by
      change m ⬝ᵥ (diagN D j - F.rem (D.P v) j) = _
      rw [dotProduct_sub, diagN, dotProduct_smul, bvec, dotProduct_single, mul_one, smul_eq_mul]
    rw [e]
    change _ = μ * (L.l ⬝ᵥ (F.A (D.P v)).col j) - _
    apply mul_right_cancel₀ hs
    linear_combination hh
  change (μ - L.tau) * _ = μ * _ - _
  rw [dotProduct_mulVec, dotProduct_mulVec]
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination a i * h i
end VertexLine

namespace VertexLine
variable {D} {v : Vec n} (L : VertexLine D v)

include L F in
/-- A supported eigenvector with nonzero line scalar gives a separating field. -/
theorem columnOfEigen (j : Fin n) (hj : D.d j < D.h)
    (R : ∀ w, D.R w = mat w)
    {r : W} (hr : IsRefl r) (hrv : mat r *ᵥ v = v)
    {x : Vec n} (hx : mat r *ᵥ x ≠ x) :
    ∀ a : Vec n, L.l ⬝ᵥ a ≠ 0 → F.A (D.P v) *ᵥ a = (N D j : ℂ) • a →
    (∀ i, a i ≠ 0 → Access W v (D.d j) (D.d i)) →
    Column W D.h v (x - mat r *ᵥ x) (D.d j) := by
  let u := x - mat r *ᵥ x
  have hu : u ≠ 0 := sub_ne_zero.mpr hx.symm
  have hin (p : Poly n) (hi : IsInv W p) : de v u p = 0 := invariant_normal hrv x hi
  obtain ⟨m, hm⟩ : ∃ m : Vec n, ∀ i, diff (D.q i) v u = m i • u := by
    choose m hm using fun i => field_normal hr hrv hx (qeq D R i)
    exact ⟨m, fun i => funext (hm i)⟩
  let μ := m ⬝ᵥ phi D (D.P v)
  have hμ : μ ≠ L.tau := L.simple hu (dth hm hin R)
  intro a ha he hs
  have hne : m ⬝ᵥ a ≠ L.l ⬝ᵥ a := by
    intro hh
    have e := L.residue F hu hm hin R a
    change (μ - L.tau) * _ = μ * _ - _ at e
    rw [he, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hh] at e
    have h1 : (N D j : ℂ) = 1 := by
      apply mul_right_cancel₀ (mul_ne_zero (sub_ne_zero.mpr hμ) ha)
      linear_combination -e
    have h2 : N D j = 1 := by exact_mod_cast h1
    unfold N at h2
    omega
  obtain ⟨i, hi, hmi⟩ : ∃ i, a i ≠ 0 ∧ L.l i ≠ m i := by
    by_contra! hn
    apply hne
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases e : a i = 0
    · rw [e, mul_zero, mul_zero]
    · rw [hn i e]
  obtain ⟨hle, p, hp, hi', hn⟩ := hs i hi
  have sc : Scalars v u (D.q i) (L.l i) (m i) := by
    have h1 := L.acts (bvec i)
    rw [bvec, mulVec_single_one, dotProduct_single, mul_one] at h1
    exact ⟨fun s => congrFun h1 s, fun s => congrFun (hm i) s⟩
  have hq : D.q i ∈ EqMaps W (D.h + 1 - D.d i) := ⟨D.qhom i, qeq D R i⟩
  have hmem := times_mem hp hi' hq
  rw [show D.d i - D.d j + (D.h + 1 - D.d i) = D.h + 1 - D.d j by
    have := D.d_le i; omega] at hmem
  exact ⟨_, hmem, _, _, sc.mul (hin p hi'), fun e => hmi (mul_left_cancel₀ hn e)⟩

include L F in
theorem column (j : Fin n) (hc : Nat.Coprime (D.d j - 1) D.h) (hj : D.d j < D.h)
    (R : ∀ w, D.R w = mat w)
    {r : W} (hr : IsRefl r) (hrv : mat r *ᵥ v = v)
    {x : Vec n} (hx : mat r *ᵥ x ≠ x) :
    Column W D.h v (x - mat r *ᵥ x) (D.d j) := by
  obtain ⟨a, ha, he, hs⟩ := L.right F j hc R
  exact L.columnOfEigen F j hj R hr hrv hx a ha he hs
end VertexLine

/-! ### Polynomial bounds on a ramified line -/

open Filter Bornology in
omit [Fintype W] in
theorem strip_powers {p : Polynomial ℂ} {b r : ℕ} {B : ℝ} (hb : b < h)
    (hp : ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ 1 →
      ‖s‖ ^ b * ‖p.eval (s^h)‖ ≤ (‖s‖ ^ h) ^ r * B) :
    ∃ q : Polynomial ℂ, p = Polynomial.X^r * q := by
  induction r generalizing p with
  | zero => exact ⟨p, by simp⟩
  | succ r ih =>
    have hp0 : p.eval 0 = 0 := by
      have lim : Tendsto (fun s : ℂ => ‖p.eval (s^h)‖) (𝓝[≠] 0) (𝓝 ‖p.eval 0‖) := by
        have hh : h ≠ 0 := by omega
        simpa [zero_pow hh] using
          (show Continuous (fun s : ℂ => ‖p.eval (s^h)‖) by fun_prop).continuousWithinAt
            (x := 0) (s := {0}ᶜ) |>.tendsto
      have hc : Tendsto (fun s : ℂ => ‖s‖ ^ (h-b) * ((‖s‖ ^ h)^r * B))
          (𝓝[≠] 0) (𝓝 0) := by
        have hh : h-b ≠ 0 := by omega
        simpa [zero_pow hh] using
          (show Continuous (fun s : ℂ => ‖s‖ ^ (h-b) * ((‖s‖ ^ h)^r * B)) by fun_prop).continuousWithinAt
            (x := 0) (s := {0}ᶜ) |>.tendsto
      apply norm_le_zero_iff.mp
      apply le_of_tendsto_of_tendsto lim hc
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with s hs hs'
      have hs0 : s ≠ 0 := hs
      rw [Metric.mem_ball, dist_zero_right] at hs'
      apply le_of_mul_le_mul_left _ (pow_pos (norm_pos_iff.mpr hs0) b)
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hb.le, ← mul_assoc, ← pow_succ']
      exact hp s hs0 hs'.le
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr ((Polynomial.coeff_zero_eq_eval_zero p).trans hp0)
    obtain ⟨f, hf⟩ := ih (p := q) (by
      intro s hs hs'
      have eq := hp s hs hs'
      rw [hq, Polynomial.eval_mul, Polynomial.eval_X, norm_mul, norm_pow, mul_left_comm,
        pow_succ' _ r, mul_assoc] at eq
      exact le_of_mul_le_mul_left eq (pow_pos (norm_pos_iff.mpr hs) h))
    exact ⟨f, by rw [hq, hf, pow_succ', mul_assoc]⟩

open Filter Bornology in
omit [Fintype W] in
theorem sublinear_poly {q : Polynomial ℂ} {k : ℕ} {B : ℝ} (hk : k < h)
    (hq : ∀ s : ℂ, 1 < ‖s‖ → ‖q.eval (s^h)‖ ≤ ‖s‖ ^ k * B) :
    ∀ t, q.eval t = q.coeff 0 := by
  let f := fun s : ℂ => q.divX.eval (s^h)
  have hd : Differentiable ℂ f := by unfold f; fun_prop
  have ht : Tendsto f (cobounded ℂ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have lim : Tendsto (fun s : ℂ => ‖s⁻¹‖ * (B + ‖q.coeff 0‖)) (cobounded ℂ) (𝓝 0) := by
      simpa using (tendsto_inv₀_cobounded (α := ℂ)).norm.mul_const (B + ‖q.coeff 0‖)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ lim
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 1] with s hs
    have hh := hq s hs
    have hb : 0 ≤ B := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hh)
      (pow_pos (zero_lt_one.trans hs) k)
    have eq : s^h * f s = q.eval (s^h) - q.coeff 0 := by
      unfold f
      conv_rhs => lhs; rw [← Polynomial.divX_mul_X_add q]
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
        add_sub_cancel_right, mul_comm]
    rw [norm_inv, le_inv_mul_iff₀ (zero_lt_one.trans hs)]
    apply le_of_mul_le_mul_left _ (pow_pos (zero_lt_one.trans hs) (h-1))
    rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ h), ← norm_pow, ← norm_mul,
      eq, mul_add]
    apply (norm_sub_le _ _).trans
    exact add_le_add (hh.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hs.le (by omega)) hb))
      (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hs.le))
  intro t
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq t (by omega : 0 < h)
  rw [Metric.cobounded_eq_cocompact] at ht
  have hz : q.divX.eval t = 0 := hs ▸ (show q.divX.eval (s^h) = 0 from hd.apply_eq_of_tendsto_cocompact s ht)
  conv_lhs => rw [← Polynomial.divX_mul_X_add q]
  simp [hz]

open Metric in
/-- The bounds at zero and infinity force the descended polynomial to be a single monomial. -/
theorem rowRigidity {D : CDat (Fin n) W} {p : Polynomial ℂ} {k b r : ℕ}
    (hb : b < D.h) (hk : k < D.h) (z y : Vec n)
    (u : Vec n → Vec n → ℂ) (hu : Continuous (fun a : Vec n × Vec n => u a.1 a.2))
    (hs : ∀ (Y x : Vec n) (s : ℂ), u Y (s • x) = s^k * u Y x)
    (hp : ∀ s : ℂ, s ≠ 0 → ∀ x, D.P x = z + s^D.h • D.e →
      ∃ Y, D.P Y = y ∧ s^b * p.eval (s^D.h) = (s^D.h)^r * u Y x) :
    ∃ c : ℂ, ∀ t, p.eval t = c * t^r := by
  let K := closedBall (0 : ℂ) 1
  have hK : IsCompact K := isCompact_closedBall _ _
  let f := fun s : ℂ => z + s^D.h • D.e
  let g := fun s : ℂ => D.sc s z + D.e
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by
    apply Continuous.add _ continuous_const
    exact continuous_pi fun i => by simp only [CDat.sc]; fun_prop
  have hX := D.isProperMap_P.isCompact_preimage ((hK.image hf).union (hK.image hg))
  have hY := D.isProperMap_P.isCompact_preimage (isCompact_singleton (x := y))
  obtain ⟨B, hB⟩ := (hY.prod hX).exists_bound_of_continuousOn hu.continuousOn
  have h1 (s : ℂ) (hs0 : s ≠ 0) : ∃ Y x, D.P Y = y ∧ D.P x = f s ∧
      ‖s‖^b * ‖p.eval (s^D.h)‖ = (‖s‖^D.h)^r * ‖u Y x‖ := by
    obtain ⟨x, hx⟩ := D.P_surj (f s)
    obtain ⟨Y, hY, he⟩ := hp s hs0 x hx
    refine ⟨Y, x, hY, hx, ?_⟩
    simpa only [norm_mul, norm_pow] using congrArg norm he
  obtain ⟨q, hq⟩ := strip_powers (p := p) (r := r) (B := B) hb (by
    intro s hs0 hle
    obtain ⟨Y, x, hy, hx, he⟩ := h1 s hs0
    rw [he]
    exact mul_le_mul_of_nonneg_left (hB (Y,x)
      ⟨hy, Or.inl ⟨s, mem_closedBall_zero_iff.mpr hle, hx.symm⟩⟩) (by positivity))
  have h2 : ∀ t, q.eval t = q.coeff 0 := by
    apply sublinear_poly (B := B) hk
    intro s hlt
    have hpos := zero_lt_one.trans hlt
    have hs0 := norm_pos_iff.mp hpos
    obtain ⟨Y, x, hy, hx, he⟩ := h1 s hs0
    have he' : ‖s‖^b * ‖q.eval (s^D.h)‖ = ‖u Y x‖ := by
      rw [hq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, norm_mul,
        norm_pow, norm_pow, mul_left_comm] at he
      exact mul_left_cancel₀ (by positivity : (‖s‖^D.h)^r ≠ 0) he
    have hx' : D.P (s⁻¹ • x) = g s⁻¹ := by
      rw [D.P_smul, hx, show f s = z + s^D.h • D.e from rfl, D.sc_line, inv_pow, inv_mul_cancel₀
        (pow_ne_zero _ hs0), one_smul]
    have he'' : u Y x = s^k * u Y (s⁻¹ • x) := by
      rw [← hs, smul_inv_smul₀ hs0]
    apply (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (n := b) hlt.le)).trans
    rw [he', he'', norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (hB (Y,s⁻¹ • x)
      ⟨hy, Or.inr ⟨s⁻¹, mem_closedBall_zero_iff.mpr (by
        rw [norm_inv]; exact inv_le_one_of_one_le₀ hlt.le), hx'.symm⟩⟩) (by positivity)
  refine ⟨q.coeff 0, fun t => ?_⟩
  rw [hq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, h2, mul_comm]

namespace VertexLine
variable {D} {v : Vec n} (L : VertexLine D v)
variable {G : FieldMap n} {b : ℕ}

theorem flowScale (hg : L.Flow G b)
    (he : ∀ (w : W) x, valF G (D.act w x) = D.act w (valF G x))
    (hn : ∀ x, IsUnit (D.Tm x).det → valF G x ≠ 0) :
    ∃ (y : Vec n) (i : Fin n) (r : ℕ), D.h*r = b*D.d i ∧
      (∀ (s : ℂ) x, D.P x = D.P v + s^D.h • D.e →
        D.P (valF G x) = D.sc (s^b) y) ∧
      (∀ (t : ℂ) x, D.P x = D.P v + t • D.e →
        D.P (valF G x) i = y i * t^r) ∧ y i ≠ 0 := by
  choose p heq hp using fun i => L.flowPoly hg i (D.hom i) (by
    intro w x
    rw [he]
    exact D.inv w _ i)
  have hw := fun i => eulerSupport (heq i)
  obtain ⟨x, hx⟩ := D.P_surj (D.P v + L.tau • D.e)
  have hu := L.unitT hx L.tau_ne (show L.tau + L.tau ≠ 0 by
    rw [← two_mul]; exact mul_ne_zero two_ne_zero L.tau_ne)
  obtain ⟨i, hi⟩ : ∃ i, (p i).eval L.tau ≠ 0 := by
    by_contra! h
    apply hn x hu
    apply D.P_eq_zero
    exact funext fun i => (hp i _ x hx).trans (h i)
  have hpi : p i ≠ 0 := by intro e; rw [e, Polynomial.eval_zero] at hi; contradiction
  obtain ⟨r, hr⟩ : ∃ r, (p i).coeff r ≠ 0 := by
    by_contra! h
    exact hpi (by ext k; rw [h, Polynomial.coeff_zero])
  have heval (t : ℂ) : (p i).eval t = (p i).eval 1 * t^r := by
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : (p i).coeff k = 0
    · simp [hk]
    have := Nat.eq_of_mul_eq_mul_left D.h_pos ((hw i k hk).trans (hw i r hr).symm)
    simp [this]
  refine ⟨fun j => (p j).eval 1, i, r, hw i r hr, ?_,
    fun t z hz => (hp i t z hz).trans (heval t), ?_⟩
  · intro s z hz
    funext j
    change eval (valF G z) _ = (s^b)^D.d j * (p j).eval 1
    rw [hp j _ z hz, Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : (p j).coeff k = 0
    · simp [hk]
    rw [← pow_mul, hw j k hk, pow_mul, one_pow, mul_one, mul_comm]
  · rw [heval] at hi
    exact left_ne_zero_of_mul hi

/-- A gradient of an invariant at the flowing vector supplies a covector. -/
def testRow (D : CDat (Fin n) W) (G : FieldMap n) (i : Fin n) : FieldMap n :=
  fun j => aeval G (pderiv j (D.p i))

theorem testVal (i : Fin n) (x : Vec n) :
    valF (testRow D G i) x = (D.J (valF G x)).row i := by
  funext j
  exact eval_aeval _ _ _

theorem testDiff (hg : L.Flow G b) (i : Fin n) (t : ℂ) (ht : t ≠ 0)
    (ht' : t + L.tau ≠ 0) (x : Vec n) (hx : D.P x = D.P v + t • D.e) :
    diff (testRow D G i) x (L.dir x t) =
      ((t + L.tau) * b * ((D.d i - 1 : ℕ) : ℂ)) • valF (testRow D G i) x := by
  funext j
  simp only [diff, testRow, chainDe, hg t ht ht' x hx, Printed.de_smul',
    eulerD (D.hom i).pderiv, Pi.smul_apply, smul_eq_mul, valF, eval_aeval, mul_assoc]
  rfl

theorem prodVal (H : FieldMap n) (j : Fin n) (x : Vec n) :
    eval x (prodP D H j) = (valF H x ᵥ* D.Tm x) j := by
  simp [prodP, valF, vecMul, dotProduct, CDat.Tm]

theorem lineTest (he : ∀ (w : W) x, valF G (D.act w x) = D.act w (valF G x))
    (i j : Fin n) :
    ∃ p : Polynomial ℂ, ∀ (t : ℂ) x, D.P x = D.P v + t • D.e →
      eval x (prodP D (testRow D G i) j) = p.eval t ∧
      de x (L.dir x t) (prodP D (testRow D G i) j) =
        D.h * t * (t + L.tau) * p.derivative.eval t := by
  obtain ⟨f, hf⟩ := D.gen (prodP D (testRow D G i) j) (by
    intro w x
    change eval (D.act w x) _ = _
    rw [prodVal, prodVal, testVal, testVal, he, D.Tm_act]
    change (D.J (D.act w (valF G x)) * (D.R w * D.Tm x)) i j =
      (D.J (valF G x) * D.Tm x) i j
    rw [← Matrix.mul_assoc, D.J_act])
  obtain ⟨p, hp⟩ := line_poly f (D.P v) D.e
  refine ⟨p, fun t x hx => ?_⟩
  rw [hf]
  constructor
  · rw [eval_aeval, hp, ← hx]; rfl
  · rw [D.de_cp, L.Jdir x t hx, dotProduct_smul, smul_eq_mul, hx]
    congr 1
    have hline : HasDerivAt (fun a : ℂ => D.P v + a • D.e) D.e t := by
      simpa using ((hasDerivAt_id t).smul_const D.e).const_add (D.P v)
    have h1 := deriv_curve f hline
    simp only [← hp] at h1
    exact h1.unique (p.hasDerivAt t)

theorem rigidTest (hb : b < D.h) (i : Fin n) {r : ℕ} {y : Vec n}
    (hr : D.h*r = b*D.d i)
    (hy : ∀ (s : ℂ) x, D.P x = D.P v + s^D.h • D.e →
        D.P (valF G x) = D.sc (s^b) y)
    (he : ∀ (w : W) x, valF G (D.act w x) = D.act w (valF G x))
    (j : Fin n) :
    ∃ c : ℂ, ∀ (t : ℂ) x, D.P x = D.P v + t • D.e →
      (valF (testRow D G i) x ᵥ* D.Tm x) j = c * t^r ∧
      de x (L.dir x t) (prodP D (testRow D G i) j) =
        (t + L.tau) * (b : ℂ) * D.d i * (c * t^r) := by
  obtain ⟨p, hp⟩ := L.lineTest he i j
  let u := fun Y x : Vec n => (D.J Y * D.Tm x) i j
  have hu : Continuous (fun a : Vec n × Vec n => u a.1 a.2) := by
    simp only [u, Matrix.mul_apply, CDat.J, CDat.Tm, of_apply]
    refine continuous_finsetSum _ fun l _ => ?_
    exact ((MvPolynomial.continuous_eval _).comp continuous_fst).mul
      ((MvPolynomial.continuous_eval _).comp continuous_snd)
  have hs (Y x : Vec n) (s : ℂ) : u Y (s • x) = s^N D j * u Y x := by
    simp only [u, Matrix.mul_apply, D.Tm_smul, Finset.mul_sum, N]
    exact Finset.sum_congr rfl fun l _ => mul_left_comm _ _ _
  obtain ⟨c, hc⟩ := rowRigidity (p := p) (r := r) hb
    (show N D j < D.h by have := D.d_ge j; unfold N; omega) (D.P v) y u hu hs (by
      intro s hs0 x hx
      let Y := (s^b)⁻¹ • valF G x
      have hY : D.P Y = y := by
        rw [show Y = (s^b)⁻¹ • valF G x from rfl, D.P_smul, hy s x hx, ← D.sc_mul,
          inv_mul_cancel₀ (pow_ne_zero _ hs0)]
        funext l; simp [CDat.sc]
      have h1 := (hp _ x hx).1
      rw [prodVal, testVal] at h1
      change u (valF G x) x = _ at h1
      have h2 : valF G x = s^b • Y := (smul_inv_smul₀ (pow_ne_zero _ hs0) _).symm
      refine ⟨Y, hY, ?_⟩
      rw [← h1, h2, ← pow_mul, hr, pow_mul]
      simp only [u, Matrix.mul_apply, D.J_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← mul_assoc, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by have := D.d_ge i; omega), mul_assoc])
  have ep : p = Polynomial.C c * Polynomial.X ^ r := by
    apply Polynomial.funext
    intro t
    simp [hc]
  refine ⟨c, fun t x hx => ?_⟩
  obtain ⟨hv, hd⟩ := hp t x hx
  rw [prodVal, hc] at hv
  refine ⟨hv, ?_⟩
  have hh : (D.h : ℂ) * r = (b : ℂ) * D.d i := by exact_mod_cast hr
  rw [hd, ep, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
  rw [mul_assoc (t + L.tau) (b : ℂ), ← hh]
  by_cases hz : r = 0
  · simp [hz]
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hpow : t^r = t * t^(r-1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r)]
    rw [hpow]
    ring

include R in
/-- The polynomial form of Step 3. A pure Euler solution has a left
eigenvector annihilating Φ which pairs nontrivially with its column. -/
theorem flowDual (hg : L.Flow G b) (hb : b < D.h)
    {a : Vec n} (ha : a ≠ 0) (hv : ∀ x, valF G x = D.Tm x *ᵥ a) :
    ∃ c : Vec n, c ᵥ* F.A (D.P v) = (b : ℂ) • c ∧
      c ⬝ᵥ phi D (D.P v) = 0 ∧ c ⬝ᵥ a ≠ 0 := by
  have he (w : W) (x : Vec n) : valF G (D.act w x) = D.act w (valF G x) := by
    rw [hv, hv, D.Tm_act, ← mulVec_mulVec]; rfl
  obtain ⟨y, i, r, hr, hy, hp, hn⟩ := L.flowScale hg he (by
    intro x hu hz
    rw [hv] at hz
    exact hu.ne_zero (exists_mulVec_eq_zero_iff.mp ⟨_, ha, hz⟩))
  choose c hc using L.rigidTest hb i hr hy he
  let H := testRow D G i
  have hc' (t : ℂ) (x : Vec n) (hx : D.P x = D.P v + t • D.e) :
      valF H x ᵥ* D.Tm x = t^r • c := by
    funext j
    exact (hc j t x hx).1.trans (mul_comm _ _)
  have hc0 : c ⬝ᵥ a ≠ 0 := by
    obtain ⟨x, hx⟩ := D.P_surj (D.P v + (1 : ℂ) • D.e)
    have hu := hc' 1 x hx
    rw [one_pow, one_smul] at hu
    have hz := hp 1 x hx
    rw [one_pow, mul_one] at hz
    have hi : (D.d i : ℂ) ≠ 0 := by exact_mod_cast (show D.d i ≠ 0 by have := D.d_ge i; omega)
    rw [← hu, ← dotProduct_mulVec, ← hv, show H = testRow D G i from rfl, testVal]
    change de (valF G x) (valF G x) (D.p i) ≠ 0
    rw [eulerD (D.hom i)]
    exact mul_ne_zero hi (show D.P (valF G x) i ≠ 0 by rwa [hz])
  let A := F.A (D.P v)
  have rel (j : Fin n) (t : ℂ) (ht : t ≠ 0) (ht' : t + L.tau ≠ 0) :
      (t + L.tau) * ((c ᵥ* A) j - b * c j) =
        (L.l ⬝ᵥ A.col j) * (c ⬝ᵥ phi D (D.P v)) := by
    obtain ⟨x, hx⟩ := D.P_surj (D.P v + t • D.e)
    have h1 := (hc j t x hx).2
    have h2 := hc' t x hx
    change valF (testRow D G i) x ᵥ* D.Tm x = _ at h2
    have h3 : valF (testRow D G i) x ⬝ᵥ (D.Tm x).col j = c j * t^r := (hc j t x hx).1
    rw [prodD, L.testDiff hg i t ht ht' x hx, L.dcol F x t hx, dotProduct_mulVec, h2,
      smul_dotProduct, h3, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      smul_dotProduct, smul_dotProduct, Nat.cast_sub (by have := D.d_ge i; omega : 1 ≤ D.d i),
      Nat.cast_one] at h1
    simp only [smul_eq_mul] at h1
    change (t + L.tau) * (c ⬝ᵥ (F.A (D.P v)).col j - b * c j) = _
    apply mul_left_cancel₀ (pow_ne_zero r ht)
    unfold A
    linear_combination h1
  have ce : c ᵥ* A = (b : ℂ) • c := by
    funext j
    have h1 := rel j L.tau L.tau_ne (by rw [← two_mul]; exact mul_ne_zero two_ne_zero L.tau_ne)
    have h2 := rel j (L.tau + L.tau) (by rw [← two_mul]; exact mul_ne_zero two_ne_zero L.tau_ne)
      (by rw [show L.tau + L.tau + L.tau = 3 * L.tau by ring]
          exact mul_ne_zero (by norm_num) L.tau_ne)
    change (c ᵥ* A) j = b * c j
    apply mul_left_cancel₀ L.tau_ne
    linear_combination h2 - h1
  refine ⟨c, ce, ?_, hc0⟩
  have hlast : A.col D.last = D.e := by
    funext j
    change F.A (D.P v) j D.last = _
    rw [F.entry R v j D.last (by rw [D.d_last]; exact D.d_le j)]
    by_cases hj : j = D.last
    · subst j; simp [CDat.e, N, D.d_last]
    · simp [CDat.e, hj]
  have h1 := rel D.last L.tau L.tau_ne (by rw [← two_mul]; exact mul_ne_zero two_ne_zero L.tau_ne)
  rw [ce, Pi.smul_apply, smul_eq_mul, sub_self, mul_zero, hlast, L.leq, one_mul] at h1
  exact h1.symm

end VertexLine

/-! ### Lifting the degree block through the triangular change of frame -/

/- Vanishing on rows with nonzero diagonal which depend only on earlier
rows in the same set. The order need only be strict off the diagonal. -/
omit [Fintype W] in
theorem triangularZero (M : Mat n) (w : Fin n → ℕ) (P : Fin n → Prop)
    (hd : ∀ i, P i → M i i ≠ 0)
    (he : ∀ i j, P i → j ≠ i → M i j ≠ 0 → P j ∧ w j < w i)
    (a : Vec n) (ha : ∀ i, P i → (M *ᵥ a) i = 0) :
    ∀ i, P i → a i = 0 := by
  classical
  intro i hi
  by_contra hne
  obtain ⟨l, hl, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun j => P j ∧ a j ≠ 0) w ⟨i, by simp [hi, hne]⟩
  obtain ⟨hlp, hla⟩ := (Finset.mem_filter.mp hl).2
  have hz := ha l hlp
  change ∑ j, M l j * a j = 0 at hz
  rw [Finset.sum_eq_single l] at hz
  · exact mul_ne_zero (hd l hlp) hla hz
  · intro j _ hj
    by_cases h : M l j = 0
    · rw [h, zero_mul]
    obtain ⟨hp, hlt⟩ := he l j hlp hj h
    by_cases h' : a j = 0
    · rw [h', mul_zero]
    exact (hlt.not_ge (hmin j (by simp [hp, h']))).elim
  · simp

/- Lift arbitrary data on the zero diagonal block to a null vector. -/
omit [Fintype W] in
theorem triangularLift (M : Mat n) (w : Fin n → ℕ) (k : ℕ)
    (hd : ∀ i, M i i = 0 ↔ w i = k)
    (he : ∀ i j, j ≠ i → M i j ≠ 0 → w j < w i)
    (z : Vec n) : ∃ a : Vec n, M *ᵥ a = 0 ∧ ∀ i, w i = k → a i = z i := by
  classical
  let B : Mat n := Matrix.of fun i j => if w i = k then (1 : Mat n) i j else M i j
  have hu : IsUnit B.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    obtain ⟨a, ha, h⟩ := exists_mulVec_eq_zero_iff.mpr hz
    apply ha
    have h0 := triangularZero B w (fun _ => True)
      (fun i _ => by by_cases hi : w i = k <;> simp [B, hi, hd])
      (by
        intro i j _ hj hn
        by_cases hi : w i = k
        · simp [B, hi, hj.symm] at hn
        · exact ⟨trivial, he i j hj (by simpa [B, hi] using hn)⟩)
      a (fun i _ => congrFun h i)
    exact funext fun i => h0 i trivial
  let y : Vec n := fun i => if w i = k then z i else 0
  let a := B⁻¹ *ᵥ y
  have hy : B *ᵥ a = y := by
    rw [show a = B⁻¹ *ᵥ y from rfl, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have h0 (i) (hi : w i ≠ k) : (M *ᵥ a) i = 0 := by
    simpa [B, mulVec, dotProduct, hi, y] using congrFun hy i
  have hlt := triangularZero M w (fun i => w i < k)
    (fun i hi => mt (hd i).mp (ne_of_lt hi))
    (fun i j hi hj hn => ⟨(he i j hj hn).trans hi, he i j hj hn⟩)
    a (fun i hi => h0 i (ne_of_lt hi))
  refine ⟨a, funext fun i => ?_, fun i hi => ?_⟩
  · by_cases hi : w i = k
    · change ∑ j, M i j * a j = 0
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hij : j = i
      · subst j; rw [(hd i).mpr hi, zero_mul]
      by_cases hm : M i j = 0
      · rw [hm, zero_mul]
      rw [hlt j ((he i j hij hm).trans_eq hi), mul_zero]
    · exact h0 i hi
  · simpa [B, mulVec, dotProduct, hi, y, Matrix.one_apply] using congrFun hy i

namespace Frame
variable {D} (F : Frame D) {v : Vec n}

def shift (v : Vec n) (j : Fin n) := F.A (D.P v) - (N D j : ℂ) • (1 : Mat n)

include R in
theorem diagonal_zero (v : Vec n) (j i : Fin n) :
    F.shift v j i i = 0 ↔ D.d i = D.d j := by
  simp only [shift, Matrix.sub_apply, F.entry R v i i le_rfl, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one, sub_eq_zero, Nat.cast_inj]
  have := D.d_le i
  have := D.d_le j
  unfold N
  omega

include R in
theorem lower (v : Vec n) (j i l : Fin n) (hne : l ≠ i) (hn : F.shift v j i l ≠ 0) :
    D.d l < D.d i ∧ Access W v (D.d l) (D.d i) := by
  apply F.step R v i l
  intro h0
  exact hn (by simp [shift, A, diagN, bvec, h0, hne.symm])

include R in
/-- Lift the degree block of Φ to a right eigenvector with supported degree differences. -/
theorem liftBlock (v : Vec n) (j : Fin n) :
    ∃ a : Vec n, F.A (D.P v) *ᵥ a = (N D j : ℂ) • a ∧
      (∀ i, D.d i = D.d j → a i = phi D (D.P v) i) ∧
      (∀ i, a i ≠ 0 → Access W v (D.d j) (D.d i)) := by
  classical
  obtain ⟨a, he, ha⟩ := triangularLift (F.shift v j) D.d (D.d j)
    (F.diagonal_zero R v j) (fun i l hl hn => (F.lower R v j i l hl hn).1) (phi D (D.P v))
  refine ⟨a, ?_, ha, ?_⟩
  · rwa [shift, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at he
  intro i hi
  by_contra hbad
  apply hi
  apply triangularZero (F.shift v j) D.d (fun l => ¬ Access W v (D.d j) (D.d l))
    _ _ a (fun l _ => congrFun he l) i hbad
  · intro l hl hz
    apply hl
    rw [(F.diagonal_zero R v j l).mp hz]
    exact ac_refl _ _
  · intro l s hl hsl hn
    obtain ⟨hlt, hacc⟩ := F.lower R v j l s hsl hn
    exact ⟨fun h => hl (h.trans hacc), hlt⟩

include R in
theorem leftSupport (j : Fin n) {c : Vec n} (he : c ᵥ* F.A (D.P v) = (N D j : ℂ) • c) :
    ∀ i, c i ≠ 0 → Access W v (D.d i) (D.d j) := by
  have hz : (F.shift v j)ᵀ *ᵥ c = 0 := by
    rw [mulVec_transpose, shift, vecMul_sub, vecMul_smul, vecMul_one, he, sub_self]
  intro i hi
  by_contra hbad
  apply hi
  apply triangularZero (F.shift v j)ᵀ (N D) (fun l => ¬ Access W v (D.d l) (D.d j))
    _ _ c (fun l _ => congrFun hz l) i hbad
  · intro l hl h
    apply hl
    rw [(F.diagonal_zero R v j l).mp h]
    exact ac_refl _ _
  · intro l s hl hsl hn
    obtain ⟨hlt, hacc⟩ := F.lower R v j s l hsl.symm hn
    refine ⟨fun h => hl (hacc.trans h), ?_⟩
    have := D.d_le s
    unfold N
    omega
end Frame

/-! ### Factoring supported weights into degrees with correcting fields -/

include R in
theorem basicFactor {v : Vec n} {k : ℕ} (hk : 0 < k) (hv : ValueAt W v k) :
    ∃ i, D.P v i ≠ 0 ∧ Access W v (D.d i) k := by
  obtain ⟨p, hp, hi, hn⟩ := hv
  obtain ⟨q, hq⟩ := D.gen p (by
    intro w x
    change eval (D.R w *ᵥ x) p = _
    rw [R]
    exact hi w x)
  have h : eval v (homogeneousComponent k (aeval D.p q)) ≠ 0 := by
    rw [← hq, comp_of_hom hp, ite_eq_left rfl]
    exact hn
  clear hq
  induction q using MvPolynomial.induction_on with
  | C c =>
    change eval v (homogeneousComponent k (aeval D.p (C c))) ≠ 0 at h
    rw [aeval_C] at h
    change eval v (homogeneousComponent k (C c)) ≠ 0 at h
    rw [comp_of_hom (isHomogeneous_C _ c), ite_eq_right hk.ne', map_zero] at h
    contradiction
  | add p q ih iq =>
    rw [map_add, map_add, map_add] at h
    by_cases ha : eval v (homogeneousComponent k (aeval D.p p)) = 0
    · rw [ha, zero_add] at h
      exact iq h
    · exact ih ha
  | mul_X p i _ =>
    rw [map_mul, aeval_X, mul_comm, comp_mul (D.hom i), map_mul] at h
    have h1 := right_ne_zero_of_mul h
    have hle : D.d i ≤ k := by
      by_contra hn
      simp [ComplexParking.hc, hn] at h1
    exact ⟨i, left_ne_zero_of_mul h, hle, _, hc_hom _ _ _, (invcomp D R p).hc _ _, h1⟩

include R in
theorem etaAccess (v : Vec n) (i j : Fin n) (hne : D.eta (D.P v) i j ≠ 0) :
    Access W v (D.d j) (D.d i) := by
  by_cases he : D.d j = D.d i
  · rw [he]; exact ac_refl _ _
  let p := aeval D.p (D.etap i j)
  have hv (x : Vec n) : eval x p = D.eta (D.P x) i j := by
    rw [show p = aeval D.p (D.etap i j) from rfl, eval_aeval, ← D.ev_etap]
    rfl
  have hs (x : Vec n) : (2 : ℂ)^D.d j * eval ((2 : ℂ) • x) p = 2^D.d i * eval x p := by
    rw [hv, hv, D.P_smul]
    have h := congrFun (congrFun (D.eta_sc 2 (D.P x)) i) j
    rw [Matrix.smul_apply, smul_eq_mul, mul_diagonal, diagonal_mul] at h
    apply mul_right_cancel₀ (pow_ne_zero (D.h - D.d j) (two_ne_zero : (2 : ℂ) ≠ 0))
    rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le (D.d_le j)]
    exact h
  have hz : eval 0 p = 0 := by
    by_contra h
    have eq := hs 0
    rw [smul_zero] at eq
    have hpow := mul_right_cancel₀ h eq
    exact he (Nat.pow_right_injective (le_refl 2) (by exact_mod_cast hpow))
  exact (gap (p := p) (invcomp D R _) hz hs (by rwa [hv])).2

include R in
theorem phiFactor {v : Vec n} {k : ℕ} (hk : 0 < k) (hv : ValueAt W v k) :
    ∃ i, phi D (D.P v) i ≠ 0 ∧ Access W v (D.d i) k := by
  obtain ⟨j, hj, hacc⟩ := basicFactor D R hk hv
  have hd : (D.d j : ℂ) ≠ 0 := by exact_mod_cast (show D.d j ≠ 0 by have := D.d_ge j; omega)
  have h : (D.eta (D.P v) *ᵥ phi D (D.P v)) j ≠ 0 := by
    rw [phi, mulVec_mulVec, D.eta_U, D.B_e]
    exact mul_ne_zero hd hj
  change ∑ i, D.eta (D.P v) j i * phi D (D.P v) i ≠ 0 at h
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨i, right_ne_zero_of_mul hi, (etaAccess D R v j i (left_ne_zero_of_mul hi)).trans hacc⟩

namespace VertexLine
variable {D} {v : Vec n} (L : VertexLine D v)

include R in
theorem block_nonzero (j : Fin n) (hj : phi D (D.P v) j ≠ 0)
    (hmin : ∀ i, phi D (D.P v) i ≠ 0 → Access W v (D.d i) (D.d j) → D.d i = D.d j)
    {a : Vec n} (he : F.A (D.P v) *ᵥ a = (N D j : ℂ) • a)
    (ha : ∀ i, D.d i = D.d j → a i = phi D (D.P v) i)
    (hs : ∀ i, a i ≠ 0 → Access W v (D.d j) (D.d i)) : L.l ⬝ᵥ a ≠ 0 := by
  intro h
  have hne : a ≠ 0 := by
    intro hz
    apply hj
    rw [← ha j rfl, hz]; rfl
  obtain ⟨G, hg, hv⟩ := L.eigenFlow F j he h
  have hb : N D j < D.h := by have := D.d_ge j; have := D.d_le j; unfold N; omega
  obtain ⟨c, hc, hc0, hca⟩ := L.flowDual R F hg hb hne hv
  apply hca
  rw [← hc0]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hci : c i = 0
  · rw [hci, zero_mul, zero_mul]
  have hac := F.leftSupport R j hc i hci
  by_cases hd : D.d i = D.d j
  · rw [ha i hd]
  have hp : phi D (D.P v) i = 0 := Classical.byContradiction fun h0 => hd (hmin i h0 hac)
  have hz : a i = 0 := by
    by_contra h0
    exact hd (le_antisymm hac.1 (hs i h0).1)
  rw [hp, hz]

include L F R in
/-- Decompose a supported weight below h into weights with both a seed and a separating field. -/
theorem factorList {r : W} (hr : IsRefl r) (hrv : mat r *ᵥ v = v)
    {x : Vec n} (hx : mat r *ᵥ x ≠ x)
    (k : ℕ) (hk : k < D.h) (hv : ValueAt W v k) :
    ∃ l : List ℕ, l.sum = k ∧ ∀ t ∈ l,
      t < D.h ∧ Seed W v (x - mat r *ᵥ x) t ∧ Column W D.h v (x - mat r *ᵥ x) t := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk0 : k = 0
    · exact ⟨[], by simp [hk0]⟩
    have hseed : Seed W v (x - mat r *ᵥ x) k := by
      obtain ⟨p, hp, hi, hn⟩ := hv
      exact ⟨p, hp, hi, invariant_normal hrv x hi, hn⟩
    by_cases split : ∃ i, phi D (D.P v) i ≠ 0 ∧ Access W v (D.d i) k ∧ D.d i < k
    · obtain ⟨i, hi, ha, hlt⟩ := split
      have hd := D.d_ge i
      obtain ⟨l, hl, hl'⟩ := ih (D.d i) hlt (hlt.trans hk) (phi_value D R v i hi)
      obtain ⟨l', hr', hr''⟩ := ih (k-D.d i) (by omega) (by omega) ha.2
      refine ⟨l ++ l', by rw [List.sum_append, hl, hr']; omega, fun t ht => ?_⟩
      exact (List.mem_append.mp ht).elim (hl' t) (hr'' t)
    have hmin (i) (hi : phi D (D.P v) i ≠ 0) (ha : Access W v (D.d i) k) : D.d i = k :=
      ha.1.eq_or_lt.resolve_right fun hlt => split ⟨i, hi, ha, hlt⟩
    obtain ⟨j, hj, ha⟩ := phiFactor D R (Nat.pos_of_ne_zero hk0) hv
    have hd := hmin j hj ha
    have hcol : Column W D.h v (x - mat r *ᵥ x) k := by
      rw [← hd]
      obtain ⟨a, he, ha', hs⟩ := F.liftBlock R v j
      have hl := L.block_nonzero R F j hj (by rw [hd]; exact hmin) he ha' hs
      exact L.columnOfEigen F j (by omega) R hr hrv hx a hl he hs
    exact ⟨[k], by simp, fun t ht => by
      have : t = k := by simpa using ht
      subst t
      exact ⟨hk, hseed, hcol⟩⟩
end VertexLine

omit [Fintype W] in
theorem ValueAt.add {v : Vec n} {a b : ℕ} (ha : ValueAt W v a) (hb : ValueAt W v b) :
    ValueAt W v (a + b) := by
  obtain ⟨p, hp, hi, hn⟩ := ha
  obtain ⟨q, hq, hj, hm⟩ := hb
  exact ⟨p * q, hp.mul hq, hi.mul hj, by rw [map_mul]; exact mul_ne_zero hn hm⟩

namespace VertexLine
variable {D} {v : Vec n} (L : VertexLine D v)

include R in
theorem pencilValue (i j : Fin n) (hi : D.P v i ≠ 0) (hj : L.l j ≠ 0) :
    ValueAt W v (D.d i + D.h - D.d j) := by
  have he : D.B (D.P v) *ᵥ bvec j = L.l j • (D.B (D.P v) *ᵥ D.e) := by
    rw [D.B_P, ← mulVec_mulVec, ← mulVec_mulVec, L.acts, D.Tm_e, mulVec_smul,
      bvec, dotProduct_single, mul_one]
  rw [bvec, mulVec_single_one, D.B_e] at he
  have hd : (D.d i : ℂ) ≠ 0 := by exact_mod_cast (show D.d i ≠ 0 by have := D.d_ge i; omega)
  refine ⟨aeval D.p (D.Bp i j), hom_of_eval fun x => ?_, invcomp D R _, ?_⟩
  · rw [eval_aeval, eval_aeval]
    change D.B (D.P ((2 : ℂ) • x)) i j = _ * D.B (D.P x) i j
    rw [D.P_smul, D.B_sc]
  · rw [eval_aeval]
    change (D.B (D.P v)).col j i ≠ 0
    rw [he, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero hj (mul_ne_zero hd hi)

include L F R in
/-- A nonzero entry of the pencil supplies the complementary weight. -/
theorem complementValue {a : ℕ} (ha : 0 < a) (hv : ValueAt W v a)
    (j : Fin n) (hc : Nat.Coprime (D.d j - 1) D.h) :
    ValueAt W v (a + D.h - D.d j) := by
  obtain ⟨i, hi, h1, h2⟩ := basicFactor D R ha hv
  obtain ⟨z, hz, -, hs⟩ := L.right F j hc R
  change ∑ l, L.l l * z l ≠ 0 at hz
  obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  obtain ⟨h3, h4⟩ := hs l (right_ne_zero_of_mul hl)
  have h := ((L.pencilValue R i l hi (left_ne_zero_of_mul hl)).add h2).add h4
  rwa [show D.d i + D.h - D.d l + (a - D.d i) + (D.d l - D.d j) = a + D.h - D.d j by
    have := D.d_le l; omega] at h

include L R F in
/-- The two unitary degrees supply the first correction and the factors of total degree h. -/
theorem pairData {r : W} (hr : IsRefl r) (hrv : mat r *ᵥ v = v)
    {x : Vec n} (hx : mat r *ᵥ x ≠ x) (ha : UnitaryDegree D.d D.h a)
    (hm : 2 ≤ m) (hb : UnitaryDegree D.d D.h (m * a)) (hlt : m * a < D.h) :
    Seed W v (x - mat r *ᵥ x) a ∧ Column W D.h v (x - mat r *ᵥ x) (m * a) ∧
    ∃ l : List ℕ, l.sum = D.h ∧ ∀ k ∈ l,
      k < D.h ∧ Seed W v (x - mat r *ᵥ x) k ∧ Column W D.h v (x - mat r *ᵥ x) k := by
  obtain ⟨⟨i, hi⟩, hca⟩ := ha
  obtain ⟨⟨j, hj⟩, hcb⟩ := hb
  have ha0 : 0 < a := by have := D.d_ge i; omega
  have hab : a < m*a := by nlinarith
  have hv : ValueAt W v a := by
    rw [← hi] at hca ⊢
    exact L.value F i hca R
  have hcomp := L.complementValue R F ha0 hv j (by rwa [hj])
  rw [hj] at hcomp
  obtain ⟨p, hp, hpi, hpn⟩ := hv
  have hpow : ValueAt W v ((m-1)*a) := by
    refine ⟨p^(m-1), by simpa [mul_comm] using hp.pow (m-1), ?_, by rw [map_pow]; exact pow_ne_zero _ hpn⟩
    intro w y
    rw [map_pow, map_pow, hpi w y]
  have hadd : (m-1)*a + (a + D.h - m*a) = D.h := by rw [Nat.sub_mul, one_mul]; omega
  obtain ⟨l, hl, h1⟩ := L.factorList R F hr hrv hx (a + D.h - m*a) (by omega) hcomp
  obtain ⟨l', hl', h2⟩ := L.factorList R F hr hrv hx ((m-1)*a) (by omega) hpow
  refine ⟨⟨p, hp, hpi, invariant_normal hrv x hpi, hpn⟩, ?_, l' ++ l, ?_, fun k hk => ?_⟩
  · rw [← hj]
    exact L.column F j (by rwa [hj]) (by rwa [hj]) R hr hrv hx
  · rw [List.sum_append, hl', hl, hadd]
  · exact (List.mem_append.mp hk).elim (h2 k) (h1 k)
end VertexLine

end Datum

/-! ### Transport to the prescribed degree list -/

theorem localFactsOfPos (hW : IsCRG W) (hh : 0 < h) (hd : IsDegrees W d) (hD : IsDuality W h) :
    InvariantValues W d h ∧ NormalSeparation W d h := by
  classical
  let := hW.finite
  let := Fintype.ofFinite W
  obtain ⟨c, hc⟩ := exists_regular hW.toIsFinIrr hD (Complex.isPrimitiveRoot_exp h hh.ne')
  obtain ⟨D, hDh, -, R⟩ := exists_datum hW.toIsFinIrr hD hc
  have hdeg : IsDegrees W D.d := by
    refine ⟨D.p, D.hom, fun i w x => ?_, fun p hp => D.gen p ?_⟩
    · rw [← R]; exact D.inv w x i
    · intro w x
      change eval (D.R w *ᵥ x) p = _
      rw [R]
      exact hp w x
  obtain ⟨σ, hσ⟩ := degrees_perm hW hdeg hd
  rw [← hDh]
  constructor
  · rintro v hv _ ⟨⟨i, rfl⟩, hi⟩ _
    obtain ⟨L⟩ := mkLine D R hv
    rw [hσ i] at hi ⊢
    exact L.value (frame D R) _ hi R
  · rintro v hv r hr hrv x hx _ ⟨⟨i, rfl⟩, hi⟩ hlt
    obtain ⟨L⟩ := mkLine D R hv
    rw [hσ i] at hi hlt ⊢
    exact L.column (frame D R) _ hi hlt R hr hrv hx

/-- The two facts at a vertex, with condition (D) in its existence form. -/
theorem localFacts (hW : IsCRG W) (hd : IsDegrees W d) (hD : IsDuality W h) :
    InvariantValues W d h ∧ NormalSeparation W d h :=
  localFactsOfPos hW (duality_pos hW.toIsFinIrr hD) hd hD

/-- At every vertex a homogeneous invariant of each lower unitary degree is nonzero. -/
theorem invariantValues (hW : IsCRG W) (hh : 0 < h) (hd : IsDegrees W d)
    (hds : IsCodegrees W ds) (hD : ∃ σ : Equiv.Perm (Fin n), ∀ i, d i + ds (σ i) = h) :
    InvariantValues W d h :=
  (localFactsOfPos hW hh hd ((duality_iff_lists hW hd hds).mpr hD)).1

/-- For each lower unitary degree and each nonzero reflection displacement, a field separates the two scalars. -/
theorem normalSeparation (hW : IsCRG W) (hh : 0 < h) (hd : IsDegrees W d)
    (hds : IsCodegrees W ds) (hD : ∃ σ : Equiv.Perm (Fin n), ∀ i, d i + ds (σ i) = h) :
    NormalSeparation W d h :=
  (localFactsOfPos hW hh hd ((duality_iff_lists hW hd hds).mpr hD)).2

/-- **Theorem 12.9.** Two unitary degrees `a` and `m * a < h` with `2 ≤ m` give
a system of degree `h + 1` that is not reduced. -/
theorem unitary_pair_general {n h a m : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {d : Fin n → ℕ}
    (hW : IsCRG W) (hd : IsDegrees W d) (hD : IsDuality W h)
    (ha : UnitaryDegree d h a) (hm : 2 ≤ m) (hb : UnitaryDegree d h (m * a)) (hlt : m * a < h) :
    ∃ F, IsSystem W (h + 1) F ∧ ¬ PaperP.Reduced F := by
  have hh := duality_pos hW.toIsFinIrr hD
  have ha0 := degree_pos hW hd ha
  have hab : a < m * a := by nlinarith
  obtain ⟨i, hi⟩ := ha.1
  obtain ⟨j, hj⟩ := hb.1
  have hij : i ≠ j := by rintro rfl; omega
  obtain ⟨v, hv⟩ := vertex_exists hW i
  obtain ⟨r, hr, hrv⟩ := hv.mirror hij
  obtain ⟨x, hx⟩ : ∃ x, mat r *ᵥ x ≠ x := by
    by_contra! H
    have e := mat_ext H
    subst r
    change (1 - (1 : Matrix (Fin n) (Fin n) ℂ)).rank = 1 at hr
    rw [sub_self, Matrix.rank_zero] at hr
    contradiction
  have hu := sub_ne_zero.mpr (Ne.symm hx)
  obtain ⟨ds, hds⟩ := (exists_degrees hW).2
  have hdual := (duality_iff_lists hW hd hds).mp hD
  obtain ⟨F, hF⟩ : (RedSys W (h + 1)).Nonempty := by
    exact (congrArg (fun k : ℕ => (RedSys W (k + 1)).Nonempty) (Nat.one_mul h)).mp
      (theorem_generic hW hh hd hds hdual 0).2
  obtain ⟨s, t, he⟩ := field_scalars hv hr hrv hx F.2.2
  classical
  let := hW.finite
  let := Fintype.ofFinite W
  obtain ⟨c, hc⟩ := exists_regular hW.toIsFinIrr hD (Complex.isPrimitiveRoot_exp h hh.ne')
  obtain ⟨D, hDh, -, R⟩ := exists_datum hW.toIsFinIrr hD hc
  have hdeg : IsDegrees W D.d := by
    refine ⟨D.p, D.hom, fun i w x => ?_, fun p hp => D.gen p ?_⟩
    · rw [← R]; exact D.inv w x i
    · intro w x
      change eval (D.R w *ᵥ x) p = _
      rw [R]
      exact hp w x
  obtain ⟨σ, hσ⟩ := degrees_perm hW hdeg hd
  subst h
  obtain ⟨L⟩ := mkLine D R hv
  have ha' : UnitaryDegree D.d D.h a := ⟨⟨σ i, (hσ i).symm.trans hi⟩, ha.2⟩
  have hb' : UnitaryDegree D.d D.h (m * a) := ⟨⟨σ j, (hσ j).symm.trans hj⟩, hb.2⟩
  obtain ⟨hs, hc', l, hl, hd'⟩ := L.pairData R (frame D R) hr hrv hx ha' hm hb' hlt
  exact construct hF he hv.1 hu ha0 hm hlt hs hc' l hl hd'

/-- **Corollary 12.10, G29.** A system of degree 21 that is not reduced. -/
theorem G29 {W : Subgroup (GL (Fin 4) ℂ)} (hW : IsCRG W)
    (hd : IsDegrees W ![4, 8, 12, 20]) (hD : IsDuality W 20) :
    ∃ F, IsSystem W 21 F ∧ ¬ PaperP.Reduced F := by
  exact unitary_pair_general (a := 4) (m := 2) hW hd hD
    ⟨⟨0, rfl⟩, by decide⟩ (by decide) ⟨⟨1, rfl⟩, by decide⟩ (by decide)

/-- **Corollary 12.10, G32.** A system of degree 31 that is not reduced. -/
theorem G32 {W : Subgroup (GL (Fin 4) ℂ)} (hW : IsCRG W)
    (hd : IsDegrees W ![12, 18, 24, 30]) (hD : IsDuality W 30) :
    ∃ F, IsSystem W 31 F ∧ ¬ PaperP.Reduced F := by
  exact unitary_pair_general (a := 12) (m := 2) hW hd hD
    ⟨⟨0, rfl⟩, by decide⟩ (by decide) ⟨⟨2, rfl⟩, by decide⟩ (by decide)

/-- **Corollary 12.10, G33.** A system of degree 19 that is not reduced. -/
theorem G33 {W : Subgroup (GL (Fin 5) ℂ)} (hW : IsCRG W)
    (hd : IsDegrees W ![4, 6, 10, 12, 18]) (hD : IsDuality W 18) :
    ∃ F, IsSystem W 19 F ∧ ¬ PaperP.Reduced F := by
  exact unitary_pair_general (a := 6) (m := 2) hW hd hD
    ⟨⟨1, rfl⟩, by decide⟩ (by decide) ⟨⟨3, rfl⟩, by decide⟩ (by decide)

/-- **Corollary 12.10, G34.** A system of degree 43 that is not reduced. -/
theorem G34 {W : Subgroup (GL (Fin 6) ℂ)} (hW : IsCRG W)
    (hd : IsDegrees W ![6, 12, 18, 24, 30, 42]) (hD : IsDuality W 42) :
    ∃ F, IsSystem W 43 F ∧ ¬ PaperP.Reduced F := by
  exact unitary_pair_general (a := 6) (m := 2) hW hd hD
    ⟨⟨0, rfl⟩, by decide⟩ (by decide) ⟨⟨1, rfl⟩, by decide⟩ (by decide)

end StrongParking.OpenCase
