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
# Examples 4.7, 4.10 and 5.10: the group S_3, its discriminant and the map Θ

* `example_U` : Example 4.7.
* `example_roots` : Example 4.10.
* `example_Theta` : Example 5.10, and the sentence of the figure caption on the three real points.

=== NOTATION
The numbers of statements and formulas are the numbers of the paper "The Strong Parking Conjecture for reflection groups".
W = S_3 is the group `Dih 3` of the matrices diag(a, b) and antidiag(b, a) with a b = 1 and a^3 = 1, on C^2 with the coordinates (z, w).
ζ = `ze 3` = e^(2πi/3), h = 3, f_1 = z w, f_2 = -(z^3 + w^3) (`fD 3`), ξ_1 = -(w^2, z^2), ξ_2 = (z, w)/3 (`θD 3`), π = (f_1, f_2) (`Pm`),
e_2 = `en 1`. c = `cD 3`, s_l = `sD 3 l`. In Lean the index of the last coordinate is 1, so s_1 and s_2 are `s 0` and `s 1`.

=== HAND PROOF (the computation of the example; completed from the Lean proof, after it)
Example 4.7. If a^3 = 1, then a = ζ^j. So the elements of W are the rotations (z, w) -> (ζ^j z, ζ^(-j) w) and the maps
s_l(z, w) = (ζ^(-l) w, ζ^l z). W permutes the three vectors (ζ^l, ζ^(-l)). They span C^2, so this gives an injection of W into the group of
the permutations of three letters, and both groups have 6 elements. A rotation that is not 1 has no eigenvalue 1; s_l has the determinant
-1 and the trace 0, so 1 - s_l has the rank 1. So the reflections are the s_l. The basic invariants, the basic fields and the degrees are
the case m = 3 of the dihedral groups. The form (x, y) = x_1 y_2 + x_2 y_1 is invariant, and for it (ξ_1, y) = -(w^2 y_2 + z^2 y_1) =
(1/3) df_2(y) and (ξ_2, y) = (z y_2 + w y_1)/3 = (1/3) df_1(y). The Jacobian matrix J has the rows (w, z) and -3 (z^2, w^2). So J (ξ_1 | ξ_2)
has the entries f_2, (2/3) f_1, 6 f_1^2, f_2. These are polynomials in f_1, f_2 without an f_2 off the diagonal, and the coefficient of f_2 is the
matrix 1. The pencil M_0 + s_2 M_1 is unique, since π is onto. So M_1 = 1, E = (ξ_1 | ξ_2) and U(s) has the printed form.

Example 4.10. det(U(s) + t) = (s_2 + t)^2 - (2/3) s_1 6 s_1^2 = (t + s_2)^2 - 4 s_1^3. A point s is in the discriminant if and only if det U(s) = 0
(Lemma 4.6), so the discriminant is s_2^2 = 4 s_1^3. If r^2 = s_1^3, the polynomial is (t + s_2 - 2r)(t + s_2 + 2r). So the roots are
-s_2 ± 2r. If s_1 ≠ 0, then r ≠ 0 and the roots are different, each of multiplicity 1. By Lemma 4.8 the monodromy w around a root has
the reflection length 1, so it is a reflection. If s_1 = 0, the polynomial is (t + s_2)^2. The only root is t = -s_2, and s + t e_2 = 0. So the
circle around t lies over a circle around 0 in the line C e_2, and there Lemma 4.8 gives the class of c^(-1).

Example 5.10. By definition Θ(x) = -3 E(x) U(π(x)) e_2, and U e_2 = ((2/3) f_1, f_2). So Θ = -2 f_1 ξ_1 - 3 f_2 ξ_2, and the first coordinate
is 2 z w w^2 + (z^3 + w^3) z = z^4 + 3 z w^3. All roots of s are in {0, 1} in three cases. Roots 0, 0: s_1 = 0 and s_2 = 0. Roots 1, 1: s_1 = 0
and s_2 = -1. Roots 0, 1: s_2 = -1/2 and 4 s_1^3 = s_2^2 = 1/4, so 16 s_1^3 = 1, which has three solutions. So there are 5 points, and
N_1 = (3+2)/2 · (3+3)/3 = 5. The fibre over (0, 0) is z w = 0, z^3 + w^3 = 0, so it is one point. The fibre over (0, -1) is z w = 0,
z^3 + w^3 = 1: 3 + 3 = 6 points. Over (s_1, -1/2) the numbers z^3 and w^3 have the sum 1/2 and the product s_1^3 = 1/16, so
z^3 = w^3 = 1/4: 3 numbers z, and w = s_1/z. By Proposition 5.7 Θ(x) = x if and only if the roots of π(x) are in {0, 1}. So
there are 1 + 6 + 9 = 16 fixed points. A real point with 16 s_1^3 = 1 has s_1 = 4^(-2/3).

=== FIDELITY
The printed text:
\begin{example}\label{spine:ex:U}
We follow one example through Sections~\ref{spine:sec:roots} to~\ref{spine:sec:rotation}. Let $W = S_3$ and $n = 2$. So $h = 3$ and $\zeta = e^{2\pi i/3}$. The degrees are $2, 3$ and the codegrees are $1, 0$. In suitable coordinates $(z,w)$ of $V$ the group consists of the rotations $(z,w) \mapsto (\zeta^jz, \zeta^{-j}w)$ and of the reflections $s_l(z,w) = (\zeta^{-l}w, \zeta^lz)$ with $j, l \in \Z/3$. Take
\[ f_1 = zw, \qquad f_2 = -(z^3+w^3), \qquad \xi_1 = -(w^2, z^2), \qquad \xi_2 = \tfrac13(z,w) . \]
The fields $\xi_1$ and $\xi_2$ are multiples of $\grad f_2$ and $\grad f_1$. By \eqref{spine:eq:M}, $M_1 = 1$. So $E(x) = (\xi_1(x) \mid \xi_2(x))$ and
\[ U(s) = \begin{pmatrix} s_2 & \frac23s_1 \\ 6s_1^2 & s_2 \end{pmatrix} . \]
\end{example}

\begin{example}\label{spine:ex:roots}
In Example~\ref{spine:ex:U}, $\det(U(s)+t) = (t+s_2)^2 - 4s_1^3$. So $\mathcal D$ is the curve $s_2^2 = 4s_1^3$, and the two roots of $s$ are $-s_2 \pm 2s_1^{3/2}$. If $s_1 \ne 0$, the roots are different, and their monodromies are reflections. If $s_1 = 0$, then $-s_2$ is a root of multiplicity $2$, and its monodromy is conjugate to $c^{-1}$.
\end{example}

\begin{example}\label{spine:ex:Theta}
Let $W = S_3$ as in Example~\ref{spine:ex:U}, and let $k = 1$. Then $\sys = -3E\,U(\pi)\,e_2 = -2f_1\xi_1 - 3f_2\xi_2$, that is,
\[ \sys(z,w) = (z^4 + 3zw^3,\ w^4 + 3z^3w) . \]
Here $\Sigma = \{0,1\}$. By Example~\ref{spine:ex:roots} both roots of $s$ are in $\Sigma$ for exactly $N_1 = 5$ points $s$. For $s = 0$ the roots are $0, 0$. For $s = (0,-1)$ they are $1, 1$. For the three points $s = (s_1, -\frac12)$ with $16s_1^3 = 1$ they are $0, 1$. The fibres of $\pi$ over these points have $1$, $6$ and $3$ points. So $\sys$ has $1 + 6 + 3 \cdot 3 = 16 = (h+1)^2$ fixed points. Figure~\ref{spine:fig:roots} shows the three real points $s$ among these five.
\end{example}
The last sentence of this example refers to a figure with the three real points s.

The Lean statements in words:
* example_U : the elements of W are the printed rotations and the printed maps s_l, j and l integers; W is isomorphic to the group of the
  permutations of 3 letters; its reflections are the s_l; f_1, f_2 are basic invariants of degrees 2, 3, ξ_1, ξ_2 basic fields with the codegrees
  1, 0, and h = 3; the printed formulas of f and ξ; for the W-invariant bilinear form x_1 y_2 + x_2 y_1, ξ_1 = (1/3) grad f_2 and
  ξ_2 = (1/3) grad f_1; there is a pencil M_0, M_1, and for each pencil M_1 = 1, E(x) = (ξ_1(x) | ξ_2(x)) and U(s) is the printed matrix.
* example_roots : for all s, t the printed formula of det(U(s) + t); the discriminant is the printed curve; if r^2 = s_1^3, the multiset of the
  roots of s is {-s_2 + 2r, -s_2 - 2r}; if s_1 ≠ 0, these are different, and for each root t and each small circle around t a lift exists, and
  for each lift the monodromy w exists, is unique and is a reflection; if s_1 = 0, the multiset of the roots is {-s_2, -s_2}, and for each c in W
  and v with c v = ζ^(-1) v and π(v) = e_2 the monodromy around -s_2 is conjugate to c^(-1).
* example_Theta : the two formulas for Θ and its printed coordinates; the set of the s with all roots in {0, 1} is
  {(0,0), (0,-1)} and the s with 16 s_1^3 = 1, s_2 = -1/2; it has 5 elements, and the product formula of N_1 is 5; the three multisets of
  roots; the numbers 1, 6, 3 of points in the fibres; Θ(x) = x if and only if the roots of π(x) are in {0, 1}; there are 16 fixed points,
  1 + 6 + 3·3 = 16 = (3+1)^2; the real points among the five are (0,0), (0,-1), (4^(-2/3), -1/2).

Differences between the Lean statements and the printed text:
- The indices j and l are integers, not residues modulo 3; ζ^3 = 1.
- "suitable coordinates": the group is given in these coordinates. That it is S_3 is the isomorphism with the permutations.
- "multiples of grad" is stated with the invariant form and with the factor 1/3.
- 2 s_1^(3/2) is 2r for each r with r^2 = s_1^3. A monodromy is stated with a lift of the circle, as in Lemma 4.8.
- The first sentence of Example 4.7 ("We follow one example") makes no claim. The figure itself is not a claim; the points in it are stated.

No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.

=== STATEMENTS
* example_U : Example 4.7.
  Reader verdict: SAME as the printed example
* example_roots : Example 4.10. The pencil M_0, M_1 of the hypothesis exists by `example_U`, and a pair (c, v) exists by `example_labels`.
  Reader verdict: SAME as the printed example
* example_Theta : Example 5.10, and the three real points of the figure.
  Reader verdict: SAME as the printed example
-/

open MvPolynomial Module Matrix

namespace StrongParking.ExampleS3

open ComplexParking ComplexParking.Printed ComplexParking.PLP8

theorem h3 : 3 ≤ 3 := le_rfl

theorem ze3 : ze 3 ^ 3 = 1 := ze_pow 3

theorem ze_sq : ze 3 ^ 2 + ze 3 + 1 = 0 := by
  have h1 : ze 3 ≠ 1 := ze_one h3
  have h2 : (ze 3 - 1) * (ze 3 ^ 2 + ze 3 + 1) = 0 := by linear_combination ze3
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr h1)

theorem ze_inv : (ze 3)⁻¹ = ze 3 ^ 2 := by
  rw [inv_eq_iff_eq_inv]; exact eq_inv_of_mul_eq_one_left (by linear_combination ze3)

/-- a cube root of unity is a power of `ζ` -/
theorem cube_cases {a : ℂ} (ha : a ^ 3 = 1) : a = 1 ∨ a = ze 3 ∨ a = ze 3 ^ 2 := by
  have h : (a - 1) * ((a - ze 3) * (a - ze 3 ^ 2)) = 0 := by
    linear_combination ha + (a ^ 2 * (-1) + a) * ze_sq + (a * (ze 3 - ze 3) + a - 1) * ze3
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · rcases mul_eq_zero.mp h with h | h
    · exact Or.inr (Or.inl (sub_eq_zero.mp h))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h))

/-- the three vectors `(ζ^l, ζ^(-l))`; the group permutes them -/
noncomputable def uv (l : Fin 3) : Fin 2 → ℂ := ![ze 3 ^ (l : ℕ), ze 3 ^ (2 * (l : ℕ))]

theorem uv_inj : Function.Injective uv := by
  intro i j h
  have h1 : ze 3 ^ (i : ℕ) = ze 3 ^ (j : ℕ) := congrFun h 0
  exact Fin.ext ((Complex.isPrimitiveRoot_exp 3 (by norm_num)).pow_inj i.2 j.2 h1)

theorem mem_uv {v : Fin 2 → ℂ} : v ∈ Set.range uv ↔ v 0 ^ 3 = 1 ∧ v 0 * v 1 = 1 := by
  constructor
  · rintro ⟨l, rfl⟩
    refine ⟨?_, ?_⟩
    · change (ze 3 ^ (l : ℕ)) ^ 3 = 1
      rw [← pow_mul, mul_comm, pow_mul, ze3, one_pow]
    · change ze 3 ^ (l : ℕ) * ze 3 ^ (2 * (l : ℕ)) = 1
      rw [← pow_add, show (l : ℕ) + 2 * l = 3 * l by ring, pow_mul, ze3, one_pow]
  · rintro ⟨h1, h2⟩
    have key : ∀ l : Fin 3, v 0 = ze 3 ^ (l : ℕ) → uv l = v := by
      intro l hl
      have h0 : v 0 ≠ 0 := fun h => by rw [h] at h2; simp at h2
      have h4 : v 1 = v 0 ^ 2 := by
        apply mul_left_cancel₀ h0; rw [h2]; linear_combination -h1
      funext i; fin_cases i
      · exact hl.symm
      · change ze 3 ^ (2 * (l : ℕ)) = v 1
        rw [h4, hl, ← pow_mul, mul_comm]
    rcases cube_cases h1 with h | h | h
    · exact ⟨0, key 0 (by simpa using h)⟩
    · exact ⟨1, key 1 (by simpa using h)⟩
    · exact ⟨2, key 2 (by simpa using h)⟩

theorem uv_stable (g : Dih 3) {v : Fin 2 → ℂ} (hv : v ∈ Set.range uv) : mat g *ᵥ v ∈ Set.range uv := by
  rw [mem_uv] at hv ⊢
  obtain ⟨h1, h2⟩ := hv
  obtain ⟨g, a, b, hab, ha, hg⟩ := g
  have hb : b ^ 3 = 1 := by have := congrArg (· ^ 3) hab; simpa [mul_pow, ha] using this
  have h3 : v 1 ^ 3 = 1 := by have := congrArg (· ^ 3) h2; simpa [mul_pow, h1] using this
  change ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v) 0 ^ 3 = 1 ∧ ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v) 0 * ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v) 1 = 1
  rcases hg with hg | hg
  · rw [hg, v2 v, mv2]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, zero_add, mul_pow, ha, h1, mul_one, true_and]
    linear_combination (v 0 * v 1) * hab + h2
  · rw [hg, v2 v, mv2]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, zero_add, mul_pow, hb, h3, mul_one, true_and]
    linear_combination (v 0 * v 1) * hab + h2

/-- the action of the group on the three vectors -/
@[instance_reducible] noncomputable def actU : MulAction (Dih 3) (Set.range uv) where
  smul g v := ⟨mat g *ᵥ v.1, uv_stable g v.2⟩
  one_smul v := Subtype.ext (by change mat (1 : Dih 3) *ᵥ v.1 = v.1; rw [ComplexParking.mat_one, one_mulVec])
  mul_smul a b v := Subtype.ext (mat_mulVec a b v.1)

theorem iso_S3 : Nonempty (Dih 3 ≃* Equiv.Perm (Fin 3)) := by
  classical
  let _ := actU
  let φ : Dih 3 →* Equiv.Perm (Set.range uv) := MulAction.toPermHom _ _
  have hφ : ∀ g v, (φ g v).1 = mat g *ᵥ v.1 := fun _ _ => rfl
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro g hg
    have h1 : ∀ l, mat g *ᵥ uv l = uv l := fun l => by rw [← hφ g ⟨uv l, l, rfl⟩, hg]; rfl
    refine mat_ext fun x => ?_
    have h0 := h1 0; have h2 := h1 1
    have e0 : uv 0 = ![1, 1] := by funext i; fin_cases i <;> simp [uv]
    have e1 : uv 1 = ![ze 3, ze 3 ^ 2] := by funext i; fin_cases i <;> simp [uv]
    have hne : ze 3 ^ 2 - ze 3 ≠ 0 := by
      intro h
      have : ze 3 * (ze 3 - 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h | h
      · exact ze_ne 3 h
      · exact ze_one h3 (sub_eq_zero.mp h)
    have hx : x = (ze 3 ^ 2 - ze 3)⁻¹ • ((ze 3 ^ 2 * x 0 - x 1 * ze 3) • uv 0 + (x 1 - x 0) • uv 1) := by
      rw [eq_inv_smul_iff₀ hne, e0, e1]; funext i; fin_cases i <;> simp <;> ring
    rw [hx, mulVec_smul, mulVec_add, mulVec_smul, mulVec_smul, h0, h2]
  let e : Set.range uv ≃ Fin 3 := (Equiv.ofInjective uv uv_inj).symm
  have : Finite (Set.range uv) := Set.finite_range uv
  let φ' : Dih 3 →* Equiv.Perm (Fin 3) := (Equiv.permCongrHom e).toMonoidHom.comp φ
  have hinj' : Function.Injective φ' := (Equiv.permCongrHom e).injective.comp hinj
  have hcard : Nat.card (Dih 3) = Nat.card (Equiv.Perm (Fin 3)) := by
    rw [dih_card h3, Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
  have : Finite (Dih 3) := (dih_crg h3).finite
  exact ⟨MulEquiv.ofBijective φ' ((Nat.bijective_iff_injective_and_card φ').mpr ⟨hinj', hcard⟩)⟩

/-- the matrix of the pencil -/
theorem pencil_eq {M0 M1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℂ)} (hM : IsPencil (fD 3) (θD 3) 1 M0 M1) :
    M0 = !![0, C (2 * ((3 : ℕ) : ℂ)⁻¹) * X 0; C (2 * ((3 : ℕ) : ℂ)) * X 0 ^ (3 - 1), 0] ∧ M1 = 1 := by
  obtain ⟨M, hMu, huniq⟩ := pencil_exists (dih_setting h3)
  exact Prod.mk.inj ((huniq (M0, M1) hM).trans (huniq (_, _) (dih_pencil h3)).symm)

theorem evm_one (s : Fin 2 → ℂ) : evm (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℂ)) s = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [evm]

theorem U_eq {M0 M1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℂ)} (hM : IsPencil (fD 3) (θD 3) 1 M0 M1) (s : Fin 2 → ℂ) :
    Um 1 M0 M1 s = !![s 1, 2 / 3 * s 0; 6 * s 0 ^ 2, s 1] := by
  obtain ⟨rfl, rfl⟩ := pencil_eq hM
  rw [Um, evm_one, inv_one, mul_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp [evm] <;> norm_num

theorem Pm_eq (z w : ℂ) : Pm (fD 3) ![z, w] = ![z * w, -(z ^ 3 + w ^ 3)] := by
  funext i; fin_cases i <;> simp [Pm, fD]

/-- **Example 4.7.** -/
theorem example_U :
    -- the group: the rotations and the reflections `s_l`; it is `S_3`
    (∀ g : GL (Fin 2) ℂ, g ∈ Dih 3 ↔ (∃ j : ℤ, ∀ z w : ℂ, (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![z, w] = ![ze 3 ^ j * z, ze 3 ^ (-j) * w]) ∨
      ∃ l : ℤ, ∀ z w : ℂ, (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![z, w] = ![ze 3 ^ (-l) * w, ze 3 ^ l * z]) ∧
    Nonempty (Dih 3 ≃* Equiv.Perm (Fin 3)) ∧
    (∀ g : Dih 3, IsRefl g ↔ ∃ l : ℤ, ∀ z w : ℂ, mat g *ᵥ ![z, w] = ![ze 3 ^ (-l) * w, ze 3 ^ l * z]) ∧
    -- the basic invariants, the basic fields, the degrees `2, 3`, the codegrees `1, 0`, `h = 3`
    Setting (Dih 3) (fD 3) ![2, 3] (θD 3) ![1, 0] 1 3 ∧
    (∀ z w : ℂ, eval ![z, w] (fD 3 0) = z * w ∧ eval ![z, w] (fD 3 1) = -(z ^ 3 + w ^ 3) ∧
      (fun i => eval ![z, w] (θD 3 0 i)) = -![w ^ 2, z ^ 2] ∧ (fun i => eval ![z, w] (θD 3 1 i)) = (1 / 3 : ℂ) • ![z, w]) ∧
    -- `ξ_1 = (1/3) grad f_2`, `ξ_2 = (1/3) grad f_1` for the invariant form `(x, y) = x_1 y_2 + x_2 y_1`
    (∀ (g : Dih 3) (x y : Fin 2 → ℂ), (mat g *ᵥ x) 0 * (mat g *ᵥ y) 1 + (mat g *ᵥ x) 1 * (mat g *ᵥ y) 0 = x 0 * y 1 + x 1 * y 0) ∧
    (∀ x y : Fin 2 → ℂ, eval x (θD 3 0 0) * y 1 + eval x (θD 3 0 1) * y 0 = 1 / 3 * (eval x (pderiv 0 (fD 3 1)) * y 0 + eval x (pderiv 1 (fD 3 1)) * y 1) ∧
      eval x (θD 3 1 0) * y 1 + eval x (θD 3 1 1) * y 0 = 1 / 3 * (eval x (pderiv 0 (fD 3 0)) * y 0 + eval x (pderiv 1 (fD 3 0)) * y 1)) ∧
    -- the matrices `M_1`, `E` and `U`
    (∃ M0 M1, IsPencil (fD 3) (θD 3) 1 M0 M1) ∧
    ∀ M0 M1, IsPencil (fD 3) (θD 3) 1 M0 M1 → M1 = 1 ∧ (∀ x, Em (fD 3) (θD 3) M1 x = Matrix.of fun i j => eval x (θD 3 j i)) ∧
      ∀ s, Um 1 M0 M1 s = !![s 1, 2 / 3 * s 0; 6 * s 0 ^ 2, s 1] := by
  have ext2 : ∀ (A B : Matrix (Fin 2) (Fin 2) ℂ), (∀ z w : ℂ, A *ᵥ ![z, w] = B *ᵥ ![z, w]) → A = B := fun A B h =>
    Matrix.mulVec_injective (funext fun x => by have := h (x 0) (x 1); rwa [← v2 x] at this)
  have rotv : ∀ (a b z w : ℂ), !![a, 0; 0, b] *ᵥ ![z, w] = ![a * z, b * w] := fun a b z w => by rw [mv2]; simp
  have refv : ∀ (a b z w : ℂ), !![0, b; a, 0] *ᵥ ![z, w] = ![b * w, a * z] := fun a b z w => by rw [mv2]; simp
  have zc : ∀ a : ℂ, a ^ 3 = 1 → ∃ j : ℤ, ze 3 ^ j = a := fun a ha => by
    obtain ⟨i, hi⟩ := ze_fin h3 ha; exact ⟨_, hi⟩
  refine ⟨fun g => ⟨?_, ?_⟩, iso_S3, fun g => ⟨fun hg => ?_, ?_⟩, dih_setting h3, fun z w => ⟨by simp [fD], by simp [fD], ?_, ?_⟩, ?_, ?_, ⟨_, _, dih_pencil h3⟩, ?_⟩
  · rintro ⟨a, b, hab, ha, hg⟩
    obtain ⟨j, rfl⟩ := zc a ha
    have hb : b = ze 3 ^ (-j) := by rw [_root_.zpow_neg]; exact eq_inv_of_mul_eq_one_right hab
    rcases hg with hg | hg
    · exact Or.inl ⟨j, fun z w => by rw [hg, rotv, hb]⟩
    · exact Or.inr ⟨j, fun z w => by rw [hg, refv, hb]⟩
  · rintro (⟨j, h⟩ | ⟨l, h⟩)
    · exact ⟨ze 3 ^ j, ze 3 ^ (-j), by rw [← zpow_add₀ (ze_ne 3)]; simp, ze_zpow 3 j, Or.inl (ext2 _ _ fun z w => by rw [h, rotv])⟩
    · exact ⟨ze 3 ^ l, ze 3 ^ (-l), by rw [← zpow_add₀ (ze_ne 3)]; simp, ze_zpow 3 l, Or.inr (ext2 _ _ fun z w => by rw [h, refv])⟩
  · rcases el_cases h3 g with ⟨a, b, hab, h⟩ | ⟨l, rfl⟩
    · exfalso
      by_cases h1 : g = 1
      · rw [IsRefl, h1, PLP8.rank_one] at hg; omega
      · rw [IsRefl, rank_rot hab h h1] at hg; omega
    · exact ⟨l, fun z w => by rw [sD_vec, _root_.zpow_neg]⟩
  · rintro ⟨l, h⟩
    have : g = sD 3 l := mat_inj (ext2 _ _ fun z w => by rw [h, sD_vec, _root_.zpow_neg])
    rw [this]; exact rank_s l
  · funext i; fin_cases i <;> simp [θD]
  · funext i; fin_cases i <;> simp [θD]
  · rintro ⟨g, a, b, hab, ha, hg⟩ x y
    change ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x) 0 * ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ y) 1 + ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x) 1 * ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ y) 0 = _
    rcases hg with hg | hg <;> rw [hg, v2 x, v2 y, mv2, mv2] <;> simp <;> linear_combination (x 0 * y 1 + x 1 * y 0) * hab
  · intro x y
    constructor <;> simp [θD, fD, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X] <;> ring
  · intro M0 M1 hM
    refine ⟨(pencil_eq hM).2, fun x => ?_, U_eq hM⟩
    rw [Em, (pencil_eq hM).2, evm_one, inv_one, mul_one]; rfl

theorem isRt_eq (s : Fin 2 → ℂ) (t : ℂ) : IsRt (Dih 3) (fD 3) 1 s t ↔ (s 1 + t) ^ 2 = 4 * s 0 ^ 3 := by
  rw [IsRt, disc_iff h3]; simp [en]

theorem isRt_two {s : Fin 2 → ℂ} {t1 t2 : ℂ} (h1 : t1 + t2 = -2 * s 1) (h2 : t1 * t2 = s 1 ^ 2 - 4 * s 0 ^ 3) (t : ℂ) : IsRt (Dih 3) (fD 3) 1 s t ↔ t = t1 ∨ t = t2 := by
  rw [isRt_eq, ← sub_eq_zero (a := t) (b := t1), ← sub_eq_zero (a := t) (b := t2), ← mul_eq_zero, ← sub_eq_zero,
    show (s 1 + t) ^ 2 - 4 * s 0 ^ 3 = (t - t1) * (t - t2) by linear_combination t * h1 - h2]

theorem Rm_two {M0 M1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℂ)} (hM : IsPencil (fD 3) (θD 3) 1 M0 M1) {s : Fin 2 → ℂ} {t1 t2 : ℂ}
    (h1 : t1 + t2 = -2 * s 1) (h2 : t1 * t2 = s 1 ^ 2 - 4 * s 0 ^ 3) : Rm 1 M0 M1 s = {t1, t2} := by
  have h : ((Um 1 M0 M1 s).map Polynomial.C + (Polynomial.X : Polynomial ℂ) • (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℂ))).det =
      (Polynomial.X - Polynomial.C t1) * (Polynomial.X - Polynomial.C t2) := by
    have e1 : Polynomial.C t1 + Polynomial.C t2 = -2 * Polynomial.C (s 1) := by rw [← map_add, h1, map_mul, map_neg, map_ofNat]
    have e2 : Polynomial.C t1 * Polynomial.C t2 = Polynomial.C (s 1) ^ 2 - 4 * Polynomial.C (s 0) ^ 3 := by rw [← map_mul, h2, map_sub, map_pow, map_mul, map_pow, map_ofNat]
    have e3 : (Polynomial.C (2 / 3 * s 0) : Polynomial ℂ) * Polynomial.C (6 * s 0 ^ 2) = 4 * Polynomial.C (s 0) ^ 3 := by
      rw [← map_mul, show 2 / 3 * s 0 * (6 * s 0 ^ 2) = 4 * s 0 ^ 3 by ring, map_mul, map_pow, map_ofNat]
    rw [U_eq hM, Matrix.det_fin_two]
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), mul_one, mul_zero, add_zero]
    linear_combination Polynomial.X * e1 - e2 - e3
  rw [Rm, h, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rfl

/-- the elements whose difference from 1 has rank 2 are the two rotations of order 3, and they are conjugate -/
theorem conj_of_rank {g g' : Dih 3} (h : (1 - mat g).rank = 2) (h' : (1 - mat g').rank = 2) : IsConj g g' := by
  have key : ∀ {g : Dih 3}, (1 - mat g).rank = 2 → ∃ a b : ℂ, a * b = 1 ∧ mat g = !![a, 0; 0, b] ∧ (a = ze 3 ∨ a = ze 3 ^ 2) := by
    intro g h
    rcases el_cases h3 g with ⟨a, b, hab, hg⟩ | ⟨l, rfl⟩
    · refine ⟨a, b, hab, hg, ?_⟩
      have ha : a ^ 3 = 1 := by
        obtain ⟨g, a', b', hab', ha', hg'⟩ := g
        rcases hg' with hg' | hg'
        · have h1 := congrFun (congrFun (hg'.symm.trans hg) 0) 0
          simp at h1; rwa [← h1]
        · have h1 := congrFun (congrFun (hg'.symm.trans hg) 0) 0
          simp at h1; rw [← h1] at hab; simp at hab
      rcases cube_cases ha with h1 | h1
      · exfalso
        have h2 : g = 1 := mat_inj (by rw [hg, ComplexParking.mat_one, Matrix.one_fin_two, ← h1, show b = a by rw [h1] at hab ⊢; simpa using hab])
        rw [h2, PLP8.rank_one] at h; omega
      · exact h1
    · rw [rank_s] at h; omega
  obtain ⟨a, b, hab, hg, ha⟩ := key h
  obtain ⟨a', b', hab', hg', ha'⟩ := key h'
  have hb : b = a⁻¹ := eq_inv_of_mul_eq_one_right hab
  have hb' : b' = a'⁻¹ := eq_inv_of_mul_eq_one_right hab'
  by_cases h1 : a = a'
  · rw [show g = g' from mat_inj (by rw [hg, hg', hb, hb', h1])]
  · have h2 : a' = b := by
      rw [hb, eq_comm, inv_eq_iff_eq_inv]; refine eq_inv_of_mul_eq_one_left ?_
      rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl
      · exact absurd rfl h1
      · linear_combination ze3
      · linear_combination ze3
      · exact absurd rfl h1
    have h4 : b' = a := by rw [hb', h2, hb, inv_inv]
    rw [isConj_iff]
    refine ⟨sD 3 0, mat_inj ?_⟩
    rw [ComplexParking.mat_mul, ComplexParking.mat_mul, sinv, sD_mat, hg, hg', h2, h4]
    simp

/-- **Example 4.10.** -/
theorem example_roots {M0 M1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℂ)} (hM : IsPencil (fD 3) (θD 3) 1 M0 M1) :
    (∀ (s : Fin 2 → ℂ) (t : ℂ), (Um 1 M0 M1 s + t • 1).det = (t + s 1) ^ 2 - 4 * s 0 ^ 3) ∧
    Disc (Dih 3) (fD 3) = {s | s 1 ^ 2 = 4 * s 0 ^ 3} ∧
    (∀ (s : Fin 2 → ℂ) (r : ℂ), r ^ 2 = s 0 ^ 3 → Rm 1 M0 M1 s = {-s 1 + 2 * r, -s 1 - 2 * r} ∧
      ∀ t, IsRt (Dih 3) (fD 3) 1 s t ↔ t = -s 1 + 2 * r ∨ t = -s 1 - 2 * r) ∧
    (∀ s : Fin 2 → ℂ, s 0 ≠ 0 → (∀ r : ℂ, r ^ 2 = s 0 ^ 3 → -s 1 + 2 * r ≠ -s 1 - 2 * r) ∧
      ∀ t, IsRt (Dih 3) (fD 3) 1 s t → ∀ ρ, SmallR (Dih 3) (fD 3) 1 s t ρ → (∃ γ, IsCirc (fD 3) 1 s t ρ γ) ∧
        ∀ γ, IsCirc (fD 3) 1 s t ρ γ → ∃ w : Dih 3, γ (2 * Real.pi) = mat w *ᵥ γ 0 ∧ (∀ w' : Dih 3, γ (2 * Real.pi) = mat w' *ᵥ γ 0 → w' = w) ∧ IsRefl w) ∧
    ∀ s : Fin 2 → ℂ, s 0 = 0 → Rm 1 M0 M1 s = {-s 1, -s 1} ∧
      ∀ (c : Dih 3) (v : Fin 2 → ℂ), mat c *ᵥ v = (ze 3)⁻¹ • v → Pm (fD 3) v = en 1 →
        ∀ ρ, SmallR (Dih 3) (fD 3) 1 s (-s 1) ρ → (∃ γ, IsCirc (fD 3) 1 s (-s 1) ρ γ) ∧
          ∀ γ, IsCirc (fD 3) 1 s (-s 1) ρ γ → ∃ w : Dih 3, γ (2 * Real.pi) = mat w *ᵥ γ 0 ∧ (∀ w' : Dih 3, γ (2 * Real.pi) = mat w' *ᵥ γ 0 → w' = w) ∧ IsConj w c⁻¹ := by
  classical
  have S := dih_setting h3
  have hne : ∀ s : Fin 2 → ℂ, s 0 ≠ 0 → ∀ r : ℂ, r ^ 2 = s 0 ^ 3 → -s 1 + 2 * r ≠ -s 1 - 2 * r := by
    intro s hs r hr h
    have : r = 0 := by linear_combination h / 4
    rw [this] at hr; exact hs (pow_eq_zero_iff (n := 3) (by norm_num) |>.mp (by rw [← hr]; ring))
  have hR : ∀ (s : Fin 2 → ℂ) (r : ℂ), r ^ 2 = s 0 ^ 3 → Rm 1 M0 M1 s = {-s 1 + 2 * r, -s 1 - 2 * r} := fun s r hr =>
    Rm_two hM (by ring) (by linear_combination -4 * hr)
  have hI : ∀ (s : Fin 2 → ℂ) (r : ℂ), r ^ 2 = s 0 ^ 3 → ∀ t, IsRt (Dih 3) (fD 3) 1 s t ↔ t = -s 1 + 2 * r ∨ t = -s 1 - 2 * r := fun s r hr =>
    isRt_two (by ring) (by linear_combination -4 * hr)
  refine ⟨fun s t => ?_, Set.ext fun s => disc_iff h3 s, fun s r hr => ⟨hR s r hr, hI s r hr⟩, fun s hs => ⟨hne s hs, fun t ht ρ hρ => ?_⟩, fun s hs => ?_⟩
  · rw [U_eq hM, Matrix.det_fin_two]; simp; ring
  · obtain ⟨xt, hxt⟩ := (inv_facts S).2.1 (s + t • en 1)
    obtain ⟨h1, h2⟩ := lemma_monodromy_two S hM s t xt hxt hρ
    refine ⟨h1, fun γ hγ => ?_⟩
    obtain ⟨⟨w, hw, hu⟩, h4⟩ := h2 γ hγ
    refine ⟨w, hw, hu, ?_⟩
    rw [IsRefl, (h4 w hw).2.1]
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (s 0 ^ 3) (n := 2) (by norm_num)
    rw [hR s r hr]
    rcases (hI s r hr t).mp ht with rfl | rfl
    · rw [Multiset.insert_eq_cons, Multiset.count_cons_self, Multiset.count_singleton, ite_eq_right (hne s hs r hr)]
    · rw [Multiset.insert_eq_cons, Multiset.count_cons_of_ne (hne s hs r hr).symm, Multiset.count_singleton_self]
  · have h0 : Rm 1 M0 M1 s = {-s 1, -s 1} := by
      have := hR s 0 (by rw [hs]; norm_num)
      simpa using this
    refine ⟨h0, fun c v hcv hv ρ hρ => ?_⟩
    obtain ⟨xt, hxt⟩ := (inv_facts S).2.1 (s + (-s 1) • en 1)
    obtain ⟨h1, h2⟩ := lemma_monodromy_two S hM s (-s 1) xt hxt hρ
    refine ⟨h1, fun γ hγ => ?_⟩
    obtain ⟨⟨w, hw, hu⟩, h4⟩ := h2 γ hγ
    refine ⟨w, hw, hu, conj_of_rank ?_ ?_⟩
    · rw [(h4 w hw).2.1, h0, Multiset.insert_eq_cons, Multiset.count_cons_self, Multiset.count_singleton_self]
    · have hc : (1 - mat c).rank = 2 := (lemma_monodromy_four S ⟨v, lemma_regular S v hv, hcv⟩).2
      rcases el_cases h3 c with ⟨a, b, hab, hg⟩ | ⟨l, rfl⟩
      · have hg' : mat c⁻¹ = !![b, 0; 0, a] := by
          obtain ⟨r, hr⟩ := rot_ex (m := 3) (a := b) (b := a) (by rw [mul_comm]; exact hab) (by
            obtain ⟨g, a', b', hab', ha', hg'⟩ := c
            have hb' : b' ^ 3 = 1 := by have := congrArg (· ^ 3) hab'; simpa [mul_pow, ha'] using this
            rcases hg' with hg' | hg'
            · have h1 := congrFun (congrFun (hg'.symm.trans hg) 1) 1
              simp at h1; rwa [← h1]
            · have h1 := congrFun (congrFun (hg'.symm.trans hg) 0) 0
              simp at h1; rw [← h1] at hab; simp at hab)
          have h5 : c * r = 1 := mat_inj (by rw [ComplexParking.mat_mul, hg, hr, ComplexParking.mat_one, Matrix.one_fin_two]; simp [hab, mul_comm b a])
          rw [inv_eq_of_mul_eq_one_right h5, hr]
        refine rank_rot (by rw [mul_comm]; exact hab) hg' fun h => ?_
        rw [inv_eq_one.mp h, PLP8.rank_one] at hc; omega
      · rw [rank_s] at hc; omega

/-! ## The five points of Example 5.10 -/
/-- the three numbers `a` with `16 a³ = 1` -/
noncomputable def a0 : ℂ := (((4 : ℝ) ^ (-2 / 3 : ℝ) : ℝ) : ℂ)

/-- the positive number `4^(-1/3)` -/
noncomputable def b0 : ℂ := (((4 : ℝ) ^ (-1 / 3 : ℝ) : ℝ) : ℂ)

theorem b0_cube : b0 ^ 3 = 1 / 4 := by
  rw [b0, ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num [Real.rpow_neg_one]

theorem b0_sq : b0 ^ 2 = a0 := by
  rw [b0, a0, ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

theorem a0_cube : 16 * a0 ^ 3 = 1 := by rw [← b0_sq]; linear_combination (16 * b0 ^ 3 + 4) * b0_cube

theorem a0_ne : a0 ≠ 0 := fun h => by have := a0_cube; rw [h] at this; norm_num at this

theorem sixteen {a : ℂ} : 16 * a ^ 3 = 1 ↔ ∃ l : Fin 3, a = a0 * ze 3 ^ (l : ℕ) := by
  constructor
  · intro h
    have h1 : (a / a0) ^ 3 = 1 := by
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ a0_ne)]; linear_combination (h - a0_cube) / 16
    have h2 : ∀ x, a / a0 = x → a = a0 * x := fun x hx => by rw [← hx, mul_div_cancel₀ _ a0_ne]
    rcases cube_cases h1 with h | h | h
    · exact ⟨0, by simpa using h2 _ h⟩
    · exact ⟨1, by simpa using h2 _ h⟩
    · exact ⟨2, by simpa using h2 _ h⟩
  · rintro ⟨l, rfl⟩
    rw [mul_pow, ← pow_mul, mul_comm (l : ℕ), pow_mul, ze3, one_pow, mul_one, a0_cube]

/-- the points `s` whose roots are all in `Σ = {0, 1}` -/
theorem five_iff (s : Fin 2 → ℂ) : (∀ t, IsRt (Dih 3) (fD 3) 1 s t → t = 0 ∨ t = 1) ↔ s = ![0, 0] ∨ s = ![0, -1] ∨ (16 * s 0 ^ 3 = 1 ∧ s 1 = -1 / 2) := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (s 0 ^ 3) (n := 2) (by norm_num)
  have h := isRt_two (s := s) (t1 := -s 1 + 2 * r) (t2 := -s 1 - 2 * r) (by ring) (by linear_combination -4 * hr)
  have hz : s 0 ^ 3 = 0 → s 0 = 0 := fun h => pow_eq_zero_iff (by norm_num) |>.mp h
  constructor
  · intro H
    have e1 := H _ ((h _).mpr (Or.inl rfl))
    have e2 := H _ ((h _).mpr (Or.inr rfl))
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
    · left
      have h1 : s 1 = 0 := by linear_combination -(e1 + e2) / 2
      have h2 : r = 0 := by linear_combination (e1 - e2) / 4
      rw [v2 s, h1, hz (by rw [← hr, h2]; ring)]
    · right; right
      have h1 : s 1 = -1 / 2 := by linear_combination -(e1 + e2) / 2
      have h2 : r = -1 / 4 := by linear_combination (e1 - e2) / 4
      exact ⟨by rw [← hr, h2]; norm_num, h1⟩
    · right; right
      have h1 : s 1 = -1 / 2 := by linear_combination -(e1 + e2) / 2
      have h2 : r = 1 / 4 := by linear_combination (e1 - e2) / 4
      exact ⟨by rw [← hr, h2]; norm_num, h1⟩
    · right; left
      have h1 : s 1 = -1 := by linear_combination -(e1 + e2) / 2
      have h2 : r = 0 := by linear_combination (e1 - e2) / 4
      rw [v2 s, h1, hz (by rw [← hr, h2]; ring)]
  · rintro (rfl | rfl | ⟨h1, h2⟩) t ht
    · rw [isRt_eq] at ht; left; simpa using ht
    · rw [isRt_eq] at ht; right
      have : (t - 1) ^ 2 = 0 := by simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ht; linear_combination ht
      exact sub_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp this)
    · rw [isRt_eq, h2] at ht
      have : t * (t - 1) = 0 := by linear_combination ht + h1 / 4
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)

theorem fibre_orbit {p s : Fin 2 → ℂ} (hp : Pm (fD 3) p = s) : {x | Pm (fD 3) x = s} = Set.range fun u : Dih 3 => mat u *ᵥ p := by
  have := (dih_crg h3).finite
  have := Fintype.ofFinite (Dih 3)
  obtain ⟨D, μ, -, h1, -, -, -, hR, -⟩ := (dih_setting h3).dat
  have hP : ∀ x, D.P x = Pm (fD 3) x := fun x => by rw [← h1]; rfl
  ext x
  constructor
  · intro hx
    have hx : Pm (fD 3) x = s := hx
    obtain ⟨w, hw⟩ := D.orbit (show D.P p = D.P x by rw [hP, hP, hx, hp])
    exact ⟨w, by change mat w *ᵥ p = x; rw [← hR]; exact hw⟩
  · rintro ⟨u, rfl⟩
    change Pm (fD 3) (mat u *ᵥ p) = s
    rw [← hp]; exact funext fun i => (dih_inv h3).inv i u p

theorem wr_one : wr 3 1 ((1 : ℕ) - (1 : ℕ)) = 1 := by simp [wr]

theorem row2 : Row 3 1 (one 1 1 (cD 3)) ![1, 0] := by
  have := Row.r2 (m := 3) (k := 1) 1 le_rfl le_rfl
  have e : wr 3 1 (((1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) = 1 := by simp [wr]
  rw [e, one_smul] at this; exact this

theorem row3 (l : ℤ) : Row 3 1 (two 1 0 1 (sD 3 l) (sD 3 (l - 1))) (b0 • ![1, ze 3 ^ l]) := by
  have := Row.r3 (m := 3) (k := 1) 1 l le_rfl le_rfl
  have e : wr 3 1 (((1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) = 1 := by simp [wr]
  rw [e, mul_one] at this; exact this

/-- the point `4^(-1/3) (1, ζ^l)` lies over `(4^(-2/3) ζ^l, -1/2)` -/
theorem Pm_row3 (l : ℤ) : Pm (fD 3) (b0 • ![1, ze 3 ^ l]) = ![a0 * ze 3 ^ l, -1 / 2] := by
  have : b0 • ![1, ze 3 ^ l] = ![b0, b0 * ze 3 ^ l] := by funext i; fin_cases i <;> simp
  rw [this, Pm_eq]
  funext i; fin_cases i
  · change b0 * (b0 * ze 3 ^ l) = a0 * ze 3 ^ l
    rw [← b0_sq]; ring
  · change -(b0 ^ 3 + (b0 * ze 3 ^ l) ^ 3) = -1 / 2
    rw [mul_pow, ze_zpow, b0_cube]; norm_num

/-- **Example 5.10**, with the last sentence of the caption of the figure. -/
theorem example_Theta {M0 M1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℂ)} (hM : IsPencil (fD 3) (θD 3) 1 M0 M1) :
    -- the system
    (∀ x : Fin 2 → ℂ, Theta (fD 3) (θD 3) 1 3 M0 M1 1 x = (-3 : ℂ) • (Em (fD 3) (θD 3) M1 x *ᵥ (Um 1 M0 M1 (Pm (fD 3) x) *ᵥ en 1)) ∧
      Theta (fD 3) (θD 3) 1 3 M0 M1 1 x = (-2 * eval x (fD 3 0)) • (fun i => eval x (θD 3 0 i)) - (3 * eval x (fD 3 1)) • fun i => eval x (θD 3 1 i)) ∧
    (∀ z w : ℂ, Theta (fD 3) (θD 3) 1 3 M0 M1 1 ![z, w] = ![z ^ 4 + 3 * z * w ^ 3, w ^ 4 + 3 * z ^ 3 * w]) ∧
    -- the five points `s` and their roots with multiplicity
    {s | ∀ t, IsRt (Dih 3) (fD 3) 1 s t → t = 0 ∨ t = 1} = {![0, 0], ![0, -1]} ∪ {s | 16 * s 0 ^ 3 = 1 ∧ s 1 = -1 / 2} ∧
    {s | ∀ t, IsRt (Dih 3) (fD 3) 1 s t → t = 0 ∨ t = 1}.ncard = 5 ∧ (∏ i, (((1 : ℕ) * (3 : ℕ) + (![2, 3] i : ℕ) : ℚ) / (![2, 3] i : ℕ))) = 5 ∧
    Rm 1 M0 M1 ![0, 0] = {0, 0} ∧ Rm 1 M0 M1 ![0, -1] = {1, 1} ∧
    {s : Fin 2 → ℂ | 16 * s 0 ^ 3 = 1 ∧ s 1 = -1 / 2}.ncard = 3 ∧ (∀ s : Fin 2 → ℂ, 16 * s 0 ^ 3 = 1 → s 1 = -1 / 2 → Rm 1 M0 M1 s = {0, 1}) ∧
    -- the fibres and the fixed points
    {x | Pm (fD 3) x = ![0, 0]}.ncard = 1 ∧ {x | Pm (fD 3) x = ![0, -1]}.ncard = 6 ∧
    (∀ s : Fin 2 → ℂ, 16 * s 0 ^ 3 = 1 → s 1 = -1 / 2 → {x | Pm (fD 3) x = s}.ncard = 3) ∧
    (∀ x, Theta (fD 3) (θD 3) 1 3 M0 M1 1 x = x ↔ ∀ t, IsRt (Dih 3) (fD 3) 1 (Pm (fD 3) x) t → t = 0 ∨ t = 1) ∧
    {x | Theta (fD 3) (θD 3) 1 3 M0 M1 1 x = x}.ncard = 16 ∧ 1 + 6 + 3 * 3 = 16 ∧ 16 = (3 + 1) ^ 2 ∧
    -- the three real points among the five
    {s | (∀ t, IsRt (Dih 3) (fD 3) 1 s t → t = 0 ∨ t = 1) ∧ ∀ i, (s i).im = 0} = {![0, 0], ![0, -1], ![(((4 : ℝ) ^ (-2 / 3 : ℝ) : ℝ) : ℂ), -1 / 2]} := by
  classical
  have S := dih_setting h3
  have hW := dih_crg h3
  have hset3 : {s : Fin 2 → ℂ | 16 * s 0 ^ 3 = 1 ∧ s 1 = -1 / 2} = Set.range fun l : Fin 3 => (![a0 * ze 3 ^ (l : ℕ), -1 / 2] : Fin 2 → ℂ) := by
    ext s; constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨l, hl⟩ := sixteen.mp h1
      exact ⟨l, by change ![_, _] = s; rw [v2 s, hl, h2]⟩
    · rintro ⟨l, rfl⟩; exact ⟨sixteen.mpr ⟨l, rfl⟩, rfl⟩
  have hinj3 : Function.Injective fun l : Fin 3 => (![a0 * ze 3 ^ (l : ℕ), -1 / 2] : Fin 2 → ℂ) := by
    intro i j h
    have h1 : a0 * ze 3 ^ (i : ℕ) = a0 * ze 3 ^ (j : ℕ) := congrFun h 0
    exact Fin.ext ((Complex.isPrimitiveRoot_exp 3 (by norm_num)).pow_inj i.2 j.2 (mul_left_cancel₀ a0_ne h1))
  have hn3 : {s : Fin 2 → ℂ | 16 * s 0 ^ 3 = 1 ∧ s 1 = -1 / 2}.ncard = 3 := by
    rw [hset3, ← Set.image_univ, Set.ncard_image_of_injective _ hinj3, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hfive : {s | ∀ t, IsRt (Dih 3) (fD 3) 1 s t → t = 0 ∨ t = 1} = {![0, 0], ![0, -1]} ∪ {s | 16 * s 0 ^ 3 = 1 ∧ s 1 = -1 / 2} := by
    ext s; rw [Set.mem_ofPred_eq, five_iff]
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, or_assoc]
  have hne : (![0, 0] : Fin 2 → ℂ) ≠ ![0, -1] := fun h => by have := congrFun h 1; simp at this
  have hn5 : {s | ∀ t, IsRt (Dih 3) (fD 3) 1 s t → t = 0 ∨ t = 1}.ncard = 5 := by
    rw [hfive, Set.ncard_union_eq _ (Set.toFinite _) (Set.finite_of_ncard_pos (by rw [hn3]; norm_num)), hn3, Set.ncard_pair hne]
    rw [Set.disjoint_left]
    rintro s hs ⟨h1, -⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl <;> norm_num at h1
  obtain ⟨T, hT, hsys, hfix, hred⟩ := proposition_map S hM (k := 1) le_rfl
  have hfix' : ∀ x, Theta (fD 3) (θD 3) 1 3 M0 M1 1 x = x ↔ ∀ t, IsRt (Dih 3) (fD 3) 1 (Pm (fD 3) x) t → t = 0 ∨ t = 1 := fun x => by
    rw [← hT]; have := hfix x; simp only [pow_one] at this; exact this
  have hTheta : ∀ z w : ℂ, Theta (fD 3) (θD 3) 1 3 M0 M1 1 ![z, w] = ![z ^ 4 + 3 * z * w ^ 3, w ^ 4 + 3 * z ^ 3 * w] := fun z w => by
    rw [proposition_dihedral h3 hM 1 z w]
    funext i; fin_cases i <;> simp [Finset.sum_range_succ, Nat.choose] <;> ring
  have h16 : {x | Theta (fD 3) (θD 3) 1 3 M0 M1 1 x = x}.ncard = 16 := by
    obtain ⟨hω, hreg⟩ := c_reg' h3 0
    have h1 := (theorem_main hW S.isDual 0 hω hreg).2.2.1 T hsys hred
    have h2 : {x | Theta (fD 3) (θD 3) 1 3 M0 M1 1 x = x} = FixT T := by ext x; change _ = x ↔ _ = x; rw [hT]
    rw [h2, h1.2.1]; norm_num
  refine ⟨fun x => ⟨?_, ?_⟩, hTheta, hfive, hn5, ?_, ?_, ?_, hn3, ?_, ?_, ?_, ?_, hfix', h16, by norm_num, by norm_num, ?_⟩
  · rw [Theta, pow_one, pow_one, ← mulVec_mulVec]; norm_num
  · rw [v2 x, hTheta]
    funext i; fin_cases i <;> simp [fD, θD] <;> ring
  · rw [Fin.prod_univ_two]; norm_num
  · exact Rm_two hM (by simp) (by simp)
  · exact Rm_two hM (by norm_num) (by norm_num)
  · intro s h1 h2
    exact Rm_two hM (by rw [h2]; norm_num) (by rw [h2]; linear_combination h1 / 4)
  · rw [fibre_orbit (p := ![0, 0]) (by rw [Pm_eq]; norm_num), table_sizes h3 one_ne_zero (Row.r1 (m := 3) (k := 1)), show one 1 0 (cD 3) 0 = cD 3 from one_at (k := 1) 0 rfl, ite_eq_left rfl]
  · have h := table_sizes h3 one_ne_zero row2
    rw [fibre_orbit (p := ![1, 0]) (by rw [Pm_eq]; norm_num), h, show one 1 1 (cD 3) 0 = 1 from one_off (k := 1) 0 (by norm_num), ite_eq_right (fun h => c_ne_one h3 h.symm), ite_eq_left rfl]
  · intro s h1 h2
    obtain ⟨l, hl⟩ := sixteen.mp h1
    have h := table_sizes h3 one_ne_zero (row3 l)
    rw [fibre_orbit (p := b0 • ![1, ze 3 ^ (l : ℤ)]) (by rw [Pm_row3, v2 s, hl, h2, zpow_natCast]), h, show two 1 0 1 (sD 3 (l : ℤ)) (sD 3 ((l : ℤ) - 1)) 0 = sD 3 (l : ℤ) from two_fst (k := 1) 0 rfl, ite_eq_right (s_ne_c _), ite_eq_right (s_ne_one _)]
  · ext s
    simp only [Set.mem_ofPred_eq, five_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h | h | ⟨h1, h2⟩, h4⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · right; right
        obtain ⟨x, hx⟩ : ∃ x : ℝ, s 0 = x := ⟨(s 0).re, Complex.ext rfl (h4 0)⟩
        have h5 : 16 * x ^ 3 = 1 := by rw [hx] at h1; exact_mod_cast h1
        have h6 : 16 * ((4 : ℝ) ^ (-2 / 3 : ℝ)) ^ 3 = 1 := by have := a0_cube; rw [a0] at this; exact_mod_cast this
        have h7 : x = (4 : ℝ) ^ (-2 / 3 : ℝ) := (Odd.strictMono_pow (by decide : Odd 3)).injective (by linarith)
        rw [v2 s, hx, h2, h7]
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, fun i => by fin_cases i <;> simp⟩
      · exact ⟨Or.inr (Or.inl rfl), fun i => by fin_cases i <;> simp⟩
      · refine ⟨Or.inr (Or.inr ⟨a0_cube, rfl⟩), fun i => ?_⟩
        fin_cases i
        · exact Complex.ofReal_im _
        · change (-1 / 2 : ℂ).im = 0
          rw [show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring]; exact Complex.ofReal_im _

end StrongParking.ExampleS3
