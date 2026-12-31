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
# Example 2.1: the system on C^3 with 77 fixed points

* `example_rank_three` : the sentences of Example 2.1 on the group, the system, the fixed points, the differentials, the multiplicities and the plane x = y.
* `example_coefficient` : the sentence after Example 2.1 on the coefficient 2.

The sentences on the four parking functions over (s, s, s) are the theorems `mult_four`, `example_four`, `stab_S3`, `example_marks` and `example_triple` of the file
`Statements.lean`.

=== NOTATION
The numbers of statements and formulas are the numbers of the paper "The Strong Parking Conjecture for reflection groups".
W = `W4`, a group of isometries of R^3, is the image of the group of the permutations of 4 letters in its reflection representation. `C86.cM W4 w` is the complex matrix of w.
T = `Tex`, V^T = `VT Tex`, dT(x) = `J Tex x`, and `mult Tex x` is the multiplicity of the fixed point x, the dimension of the local ring of the equations T(x) = x.
(X, Y, Z) = (x^2, y^2, z^2).

=== HAND PROOF (the computation of the example; completed from the Lean proof, after it)
The group. Each w in W acts as x -> (ε_i x_σ(i)) with signs ε_i of product 1: this is true for the three simple reflections and stays true for products. Conversely W has the maps with two
signs -1 and an element over each permutation σ, so it has each such map. The matrix determines w. So W is the group of the example.
T commutes with these maps, as each coordinate of T has the variables of the other coordinates only in even powers. T has the degree 5, and 0 is its only zero, as printed.
Fixed points with x y z ≠ 0. Then X^2 + 2YZ = Y^2 + 2XZ = Z^2 + 2XY = 1, and as printed X = Y = Z and 3X^2 = 1. There are 4 numbers s with 3s^4 = 1, and x = s, y = ±s, z = ±s, so 16 points.
Fixed points with a zero coordinate. If x = 0, then T(0, y, z) = (0, y^5, z^5). So y and z are 0 or fourth roots of unity, and each such point is a fixed point. So these points are the points with a
zero coordinate and with all coordinates in the set of 5 numbers {0, 1, i, -1, -i}. Exactly one coordinate is 0 for 3·16 = 48, exactly two for 3·4 = 12, all for 1. The sum is 77.
By Theorem 3.1 Park_c(1) has 5^3 = 125 elements.
Differentials. dT(x) has the diagonal entries 5x^4 + 2y^2z^2, ... and the other entries 4xyz^2, ... At a point with x y z = 0 all entries off the diagonal are 0. The diagonal entry for a
coordinate x that is not 0 is 5 x^4 = 5, since one of y, z is 0. The entry for x = 0 is 2 y^2 z^2, and this is 0 or ±2. So 1 is not an eigenvalue, and the 61 points are simple. At (s, s, s) the
entries are 7s^4 = 7/3 and 4s^4 = 4/3. So the vector (s, s, s) has the eigenvalue 5, and a vector with the coordinate sum 0 has the eigenvalue 1.
Transitivity. Let x, y be two of the 16 points. y_1/x_1 is a fourth root of unity i^j. Then y_i = ± i^j x_i. If the product of the three signs is -1, take j + 2 for j and the opposite signs. The product is then 1, so y = i^j w x
with w in W. The group W × C_4 maps V^T to itself, so the 16 points have one multiplicity m. The sum of all multiplicities is 5^3 = 125 (Bezout), so 16 m = 125 - 61 and m = 4.
Rank one and two: Proposition 12.2 with k = 1.
The plane x = y. For a, b ≠ 0 (a, a, b) is a fixed point if and only if X^2 + 2XZ = 1 and Z^2 + 2X^2 = 1 for X = a^2, Z = b^2. The difference is (X - Z)^2. At X = Z = s^2 the curve X^2 + 2XZ = 1 has the
gradient (4s^2, 2s^2) ≠ 0, and the derivative in the direction (1, 1) of the line X = Z is 6s^2 ≠ 0. So the curve is smooth and transverse to the line, and the multiplicity in the plane is 2. On the line x = y = z the
equation is 3x^5 = x, and its zero s is simple.
The coefficient. For T with the coefficient a, (s, s, s) is a fixed point if and only if (1 + a) s^4 = 1. The differential has the diagonal entries (5 + a) s^4 and the other entries 2a s^4. So its eigenvalue on the plane
orthogonal to (1, 1, 1) is (5 - a) s^4. It is 1 if and only if 5 - a = 1 + a, that is, a = 2.

=== FIDELITY
The printed text (the sentences on the four parking functions over v are included, see above):
\begin{example}\label{strong:ex:s4}
Let $W$ be the group of the permutations and the even sign changes of the coordinates of $\C^3$. It is isomorphic to $S_4$, and $h = 4$. Let $k = 1$, so $\omega = \sqrt{-1}$ and the degree is $5$. Put
\[ T(x,y,z) = \bigl(x^5 + 2xy^2z^2,\ y^5 + 2yx^2z^2,\ z^5 + 2zx^2y^2\bigr) . \]
This map commutes with the permutations and with all sign changes.

\emph{It is a system.} Let $T(x,y,z) = 0$ and $X = x^2$, $Y = y^2$, $Z = z^2$. If $xyz \ne 0$, then $X^2 = -2YZ$, $Y^2 = -2XZ$ and $Z^2 = -2XY$. The product of the three equations is $(XYZ)^2 = -8(XYZ)^2$, a contradiction. If $x = 0$, then $y^5 = z^5 = 0$. By symmetry $0$ is the only zero.

\emph{The fixed points.} Let $xyz \ne 0$. Then $X^2 + 2YZ = Y^2 + 2XZ = Z^2 + 2XY = 1$. The differences of these equations are $(X-Y)(X+Y-2Z) = 0$ and $(Y-Z)(Y+Z-2X) = 0$. If $X = Y$, then the first and the third equation give $(X-Z)^2 = 0$. If $Y = Z$, then in the same way $X = Y$. If $X + Y = 2Z$ and $Y + Z = 2X$, then $X - Z = 2(Z-X)$. So $X = Y = Z$ in all cases, and $3X^2 = 1$. This gives $16$ points. If exactly one coordinate is $0$, the other two are fourth roots of unity; this gives $48$ points. If exactly two coordinates are $0$, there are $12$ points. With the origin we have $16 + 48 + 12 + 1 = 77$ fixed points, and not $5^3 = 125$.

\emph{The multiplicities.} At $0$ the differential is $0$. At $(0,0,z)$ with $z^4 = 1$ it has the eigenvalues $0, 0, 5$. At $(0,y,z)$ with $y^4 = z^4 = 1$ it is the diagonal matrix with the entries $2y^2z^2 = \pm 2$, $5$, $5$. So these $61$ points are simple. At $v = (s,s,s)$ with $3s^4 = 1$ the diagonal entries of $dT(v)$ are $7s^4 = 7/3$ and the other entries are $4s^4 = 4/3$. So $dT(v)$ has the eigenvalue $5$ on $\C v$ and the eigenvalue $7/3 - 4/3 = 1$ on the plane orthogonal to $v$, and $v$ is not simple. The group $W$ and the multiplication by $\omega$ permute the $16$ points $(\pm s, \pm s, \pm s)$, $3s^4 = 1$, transitively. So they have the same multiplicity, and it is $(125 - 61)/16 = 4$. In Theorem~\ref{strong:thm:every} each of them is the image of four parking functions. By Proposition~\ref{strong:prop:ranktwo} there is no such example with $k = 1$ in rank one or two.

\emph{The four parking functions over $v$.} Let $v = (s,s,s)$. An element of $W \times C_4$ acts by $x \mapsto \omega^j(\epsilon_i x_{\sigma(i)})_i$ with a permutation $\sigma$ and signs $\epsilon_i$ of product $1$. If it fixes $v$, then $\omega^j \epsilon_i = 1$ for all $i$. So $\omega^j = \pm1$ and $\omega^{3j} = 1$, hence $\omega^j = 1$ and all $\epsilon_i$ are $1$. So the stabilizer of $v$ is the group $S_3$ of the permutations. A transposition fixes a plane, for example $x = y$. With $X = x^2$ and $Z = z^2$ the equations in this plane are $X^2 + 2XZ = 1$ and $Z^2 + 2X^2 = 1$ near $v$. Their difference is $(X-Z)^2 = 0$, and the curve $X^2 + 2XZ = 1$ is smooth at $v$ and transverse to the line $X = Z$. So $v$ has multiplicity $2$ in this plane. On the line $x = y = z$ it is simple. By Corollary~\ref{strong:cor:fibre} the subgroups of order $1$, $2$, $3$ and $6$ fix $4$, $2$, $1$ and $1$ of the four parking functions. So $S_3$ fixes one of them and permutes the other three transitively.
\end{example}

In Example~\ref{strong:ex:s4} the coefficient $2$ of the mixed terms is chosen for the points $(s,s,s)$: it is the only coefficient for which the differential at such fixed points has the eigenvalue $1$ on the plane orthogonal to $(1,1,1)$.

The Lean statements in words:
* example_rank_three : each w in W acts as x -> (ε_i x_σ(i)) with a permutation σ and signs of product 1, and each such pair comes from exactly one w; W is isomorphic to the group of the permutations of 4 letters; Coxeter elements exist
  and have the order 4; e^(2πi/4) = i; the values of T are the printed ones, T is homogeneous of degree 5, commutes with all permutations and all sign changes, and has the only zero 0. A point with no coordinate 0 is a fixed
  point if and only if 3x^4 = 1, y^2 = x^2, z^2 = x^2; a point with a coordinate 0 is a fixed point if and only if each coordinate is 0 or a fourth root of 1; the numbers 16, 48, 12, the point 0, the total 77 ≠ 5^3;
  Park_c(1) has 5^3 elements for each Coxeter element c; 61 + 16·4 = 5^3. dT(0) = 0; dT(0,0,z) = diag(0,0,5) for z^4 = 1; dT(0,y,z) = diag(2y^2z^2, 5, 5) for y^4 = z^4 = 1, and 2y^2z^2 is 2 or -2; there are 61 fixed points
  with a coordinate 0, at these dT(x) has no eigenvalue 1, and the multiplicity is 1. For 3s^4 = 1 the entries of dT(s,s,s) are 7/3 and 4/3, (s,s,s) is an eigenvector for 5, and each v orthogonal to (s,s,s) is
  fixed. W and i map the set of the fixed points with no coordinate 0 to itself, and they are transitive on it; each of these points has the multiplicity 4 = (125 - 61)/16. If n is 1 or 2, W a finite
  irreducible real reflection group in dimension n and c a Coxeter element of order h, then each system of degree h + 1 is reduced. The equations in the plane x = y, their difference, the gradient of the first one at X = Z = s^2 and its
  derivative along X = Z; the multiplicity is 2 in this plane and 1 on the line x = y = z.
* example_coefficient : as printed, for each complex a and each s ≠ 0: the condition for a fixed point, the eigenvalue (5 - a) s^4 on the plane, and at a fixed point it is 1 if and only if a = 2.

Differences between the Lean statements and the printed text:
- The sentences at (0,0,z) and (0,y,z) are stated at these points; for the points with the coordinates in another order the statement is that dT has no eigenvalue 1 and that the multiplicity is 1.
- "So these 61 points are simple" is stated in two forms: dT(x) has no eigenvalue 1, and the multiplicity is 1.
- The steps inside the proof (the product of the three equations, the differences of the equations for the fixed points) are not stated separately; they are in the hand proof.
- "smooth at v and transverse" is stated with the two partial derivatives in the coordinates X, Z.
- "In rank one and two" is stated for each system of degree h + 1: it is reduced. So no system in these ranks has a fixed point of multiplicity larger than 1.

No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.

=== STATEMENTS
* example_rank_three : Example 2.1 without the sentences on the parking functions over the 16 points.
  Reader verdict: the sentences on the group, the system, the 77 fixed points, the multiplicities, the plane and the line are the SAME; alone the theorem is WEAKER than the whole example,
  because the sentences on the parking functions are the theorems `example_points`, `example_four`, `stab_S3`, `example_marks` and `example_triple`
* example_coefficient : the sentence after Example 2.1.
  Reader verdict: SAME as the printed sentence
-/

open MvPolynomial Module Matrix

namespace StrongParking.ExampleS4

open PARKDEGEN ComplexParking PARKSTRONG PLF1

/-- the matrix of the differential of `T` at `x` -/
noncomputable def J (T : Fin 3 → MvPolynomial (Fin 3) ℂ) (x : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => eval x (pderiv j (T i))

theorem J_eq (x : Fin 3 → ℂ) : J Tex x = !![5 * x 0 ^ 4 + 2 * x 1 ^ 2 * x 2 ^ 2, 4 * x 0 * x 1 * x 2 ^ 2, 4 * x 0 * x 1 ^ 2 * x 2;
    4 * x 0 * x 1 * x 2 ^ 2, 5 * x 1 ^ 4 + 2 * x 0 ^ 2 * x 2 ^ 2, 4 * x 0 ^ 2 * x 1 * x 2;
    4 * x 0 * x 1 ^ 2 * x 2, 4 * x 0 ^ 2 * x 1 * x 2, 5 * x 2 ^ 4 + 2 * x 0 ^ 2 * x 1 ^ 2] := by
  have two : (2 : MvPolynomial (Fin 3) ℂ) = C 2 := (map_ofNat C 2).symm
  have d : ∀ i j : Fin 3, pderiv i (X j : MvPolynomial (Fin 3) ℂ) = if i = j then 1 else 0 := fun i j => by rw [pderiv_X, Pi.single_apply]; simp only [eq_comm]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J, Tex, two, Derivation.leibniz, Derivation.leibniz_pow, d] <;> ring

/-! ## The group -/
theorem sign_perm {σ : Equiv.Perm (Fin 3)} {ε : Fin 3 → ℂ} (h1 : ∀ i, ε i = 1 ∨ ε i = -1) (h2 : ∏ i, ε i = 1) : ∃ w : W4, ∀ x i, (C86.cM W4 w *ᵥ x) i = ε i * x (σ i) := by
  obtain ⟨u, -, hu⟩ := lift σ
  have key : ∃ w : W4, ∀ x : Fin 3 → ℂ, C86.cM W4 w *ᵥ x = ![ε 0 * x 0, ε 1 * x 1, ε 2 * x 2] := by
    rw [Fin.prod_univ_three] at h2
    have b1 : ∀ x : Fin 3 → ℂ, C86.cM W4 (s 0 * s 2) *ᵥ x = ![x 0, -x 1, -x 2] := fun x => by rw [vec3 x, cM_mul, ← mulVec_mulVec, a2, a0]; rfl
    have b2 : ∀ x : Fin 3 → ℂ, C86.cM W4 (s 1 * (s 0 * s 2) * s 1) *ᵥ x = ![-x 0, x 1, -x 2] := fun x => by
      rw [cM_mul, ← mulVec_mulVec, cM_mul, ← mulVec_mulVec, vec3 x, a1, b1]
      exact a1 _ _ _
    rcases h1 0 with e0 | e0 <;> rcases h1 1 with e1 | e1 <;> rcases h1 2 with e2 | e2 <;> rw [e0, e1, e2] at h2 ⊢ <;> try (exfalso; norm_num at h2; done)
    · exact ⟨s 1 * s 1, fun x => by rw [cM_mul, ← mulVec_mulVec, vec3 x, a1, a1]; simp⟩
    · exact ⟨s 0 * s 2, fun x => by rw [b1]; simp⟩
    · exact ⟨s 1 * (s 0 * s 2) * s 1, fun x => by rw [b2]; simp⟩
    · refine ⟨(s 0 * s 2) * (s 1 * (s 0 * s 2) * s 1), fun x => ?_⟩
      rw [cM_mul, ← mulVec_mulVec, b2, b1]; simp
  obtain ⟨w, hw⟩ := key
  refine ⟨w * u, fun x i => ?_⟩
  rw [cM_mul, ← mulVec_mulVec, hw, ← hu x i]
  fin_cases i <;> rfl

/-- `T` commutes with the permutations and all sign changes -/
theorem T_comm (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℂ) (h : ∀ i, ε i = 1 ∨ ε i = -1) (x : Fin 3 → ℂ) (i : Fin 3) :
    eval (fun i => ε i * x (σ i)) (Tex i) = ε i * eval x (Tex (σ i)) := by
  have hs : ∀ i, ε i ^ 2 = 1 := fun i => by rcases h i with h | h <;> rw [h] <;> norm_num
  have hf : ∀ i, ε i ^ 5 = ε i := fun i => by linear_combination (ε i ^ 3 + ε i) * hs i
  have key : ∀ σ : Equiv.Perm (Fin 3), (∀ x : Fin 3 → ℂ, ∀ i, eval (fun i => x (σ i)) (Tex i) = eval x (Tex (σ i))) := by
    have h : ∀ σ : Equiv.Perm (Fin 3), ∃ a b c : Fin 3, σ 0 = a ∧ σ 1 = b ∧ σ 2 = c ∧ ((a, b, c) = (0, 1, 2) ∨ (a, b, c) = (0, 2, 1) ∨ (a, b, c) = (1, 0, 2) ∨ (a, b, c) = (1, 2, 0) ∨ (a, b, c) = (2, 0, 1) ∨ (a, b, c) = (2, 1, 0)) := by decide
    intro σ x
    obtain ⟨a, b, c, e0, e1, e2, h⟩ := h σ
    refine all3 ?_ ?_ ?_
    · rw [e0, (evT _).1, e0, e1, e2]
      rcases h with h | h | h | h | h | h <;> cases h <;> simp only [(evT x).1, (evT x).2.1, (evT x).2.2] <;> ring
    · rw [e1, (evT _).2.1, e0, e1, e2]
      rcases h with h | h | h | h | h | h <;> cases h <;> simp only [(evT x).1, (evT x).2.1, (evT x).2.2] <;> ring
    · rw [e2, (evT _).2.2, e0, e1, e2]
      rcases h with h | h | h | h | h | h <;> cases h <;> simp only [(evT x).1, (evT x).2.1, (evT x).2.2] <;> ring
  rw [← key σ x i]
  revert i
  refine all3 ?_ ?_ ?_
  · rw [(evT _).1, (evT _).1]; simp only [mul_pow, hs, hf]; ring
  · rw [(evT _).2.1, (evT _).2.1]; simp only [mul_pow, hs, hf]; ring
  · rw [(evT _).2.2, (evT _).2.2]; simp only [mul_pow, hs, hf]; ring

/-! ## The fixed points -/
/-- the fixed points with no coordinate 0 -/
theorem fixed_ne {x : Fin 3 → ℂ} (h : ∀ i, x i ≠ 0) : x ∈ VT Tex ↔ 3 * x 0 ^ 4 = 1 ∧ x 1 ^ 2 = x 0 ^ 2 ∧ x 2 ^ 2 = x 0 ^ 2 := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  constructor
  · intro hx
    have e0 : eval x (Tex 0) = x 0 := hx 0
    have e1 : eval x (Tex 1) = x 1 := hx 1
    have e2 : eval x (Tex 2) = x 2 := hx 2
    rw [(evT x).1] at e0; rw [(evT x).2.1] at e1; rw [(evT x).2.2] at e2
    have q0 : (x 0 ^ 2) ^ 2 + 2 * x 1 ^ 2 * x 2 ^ 2 = 1 := mul_left_cancel₀ h0 (by linear_combination e0)
    have q1 : (x 1 ^ 2) ^ 2 + 2 * x 0 ^ 2 * x 2 ^ 2 = 1 := mul_left_cancel₀ h1 (by linear_combination e1)
    have q2 : (x 2 ^ 2) ^ 2 + 2 * x 0 ^ 2 * x 1 ^ 2 = 1 := mul_left_cancel₀ h2 (by linear_combination e2)
    have hn1 : x 0 ^ 2 ≠ 0 := pow_ne_zero 2 h0
    generalize hA : x 0 ^ 2 = A at *
    generalize x 1 ^ 2 = B at *
    generalize x 2 ^ 2 = D at *
    have d1 : (A - B) * (A + B - 2 * D) = 0 := by linear_combination q0 - q1
    have d2 : (B - D) * (B + D - 2 * A) = 0 := by linear_combination q1 - q2
    have fin : B = A ∧ D = A := by
      rcases mul_eq_zero.mp d1 with g1 | g1
      · have g : (A - D) ^ 2 = 0 := by linear_combination q2 - q0 + 2 * (A - D) * g1
        have g : A - D = 0 := pow_eq_zero_iff two_ne_zero |>.mp g
        exact ⟨by linear_combination -g1, by linear_combination -g⟩
      · rcases mul_eq_zero.mp d2 with g2 | g2
        · have g : (A - B) ^ 2 = 0 := by linear_combination q0 - q1 - (2 * A - 2 * B) * g2
          have g : A - B = 0 := pow_eq_zero_iff two_ne_zero |>.mp g
          exact ⟨by linear_combination -g, by linear_combination -g - g2⟩
        · have g : A - D = 0 := by linear_combination (g1 - g2) / 3
          exact ⟨by linear_combination g2 + g, by linear_combination -g⟩
    exact ⟨by linear_combination q0 + 3 * (x 0 ^ 2 + A) * hA - 2 * D * fin.1 - 2 * A * fin.2, fin.1, fin.2⟩
  · rintro ⟨a, b, c⟩
    refine all3 ?_ ?_ ?_
    · rw [(evT _).1, b, c]; linear_combination x 0 * a
    · rw [(evT _).2.1, c]; linear_combination x 1 * a + x 1 * (x 1 ^ 2 + x 0 ^ 2) * b
    · rw [(evT _).2.2, b]; linear_combination x 2 * a + x 2 * (x 2 ^ 2 + x 0 ^ 2) * c

/-- the fixed points with a coordinate 0 -/
theorem fixed_zero {x : Fin 3 → ℂ} (h : ∃ i, x i = 0) : x ∈ VT Tex ↔ ∀ i, x i = 0 ∨ x i ^ 4 = 1 := by
  have q : x 0 * x 1 * x 2 = 0 := by
    obtain ⟨i, hi⟩ := h
    revert i; refine all3 ?_ ?_ ?_ <;> intro hi <;> rw [hi] <;> ring
  have e : ∀ i, eval x (Tex i) = x i ^ 5 := by
    refine all3 ?_ ?_ ?_
    · rw [(evT _).1]; linear_combination 2 * x 1 * x 2 * q
    · rw [(evT _).2.1]; linear_combination 2 * x 0 * x 2 * q
    · rw [(evT _).2.2]; linear_combination 2 * x 0 * x 1 * q
  refine forall_congr' fun i => ?_
  rw [e]
  constructor
  · intro h
    by_cases h0 : x i = 0
    · exact Or.inl h0
    · exact Or.inr (mul_left_cancel₀ h0 (by linear_combination h))
  · rintro (h | h)
    · rw [h]; norm_num
    · linear_combination x i * h

theorem mem_VT_F1 (x : Fin 3 → ℂ) : x ∈ F1 ↔ x ∈ VT Tex ∧ ∃ i, x i = 0 := by
  rw [mem_F1]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨(fixed_zero h1).mpr h2, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, (fixed_zero h2).mp h1⟩

/-- counting fixed points by a property of the zero coordinates -/
theorem count (P : (Fin 3 → Prop) → Prop) (G : Finset (Fin 3 → Fin 5)) (hG : ∀ p, p ∈ G ↔ P fun i => p i = 0) (hP : ∀ x : Fin 3 → ℂ, P (fun i => x i = 0) → ∃ i, x i = 0) :
    {x | x ∈ VT Tex ∧ P fun i => x i = 0}.ncard = G.card := by
  have e : {x | x ∈ VT Tex ∧ P fun i => x i = 0} = (fun (p : Fin 3 → Fin 5) i => val (p i)) '' (G : Set (Fin 3 → Fin 5)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, hG]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := (fixed_zero (hP x h2)).mp h1
      choose p hp using fun j => (val_iff _).mp (h3 j)
      refine ⟨p, ?_, funext hp⟩
      have : (fun i => p i = 0) = fun i => x i = 0 := funext fun i => propext (by rw [← hp i, val_ne])
      rw [this]; exact h2
    · rintro ⟨p, h1, rfl⟩
      have h2 : (fun i => val (p i) = 0) = fun i => p i = 0 := funext fun i => propext (val_ne _)
      have h3 : P fun i => val (p i) = 0 := by rw [h2]; exact h1
      exact ⟨(fixed_zero (hP (fun i => val (p i)) h3)).mpr fun i => (val_iff _).mpr ⟨_, rfl⟩, h3⟩
  rw [e, Set.ncard_image_of_injective _ fun p q h => funext fun i => val_inj (congrFun h i), Set.ncard_coe_finset]

theorem count48 : {x | x ∈ VT Tex ∧ ∃! i, x i = 0}.ncard = 48 :=
  (count (fun P => ∃! i, P i) (Finset.univ.filter fun p => ∃ i, p i = 0 ∧ ∀ j, p j = 0 → j = i) (fun p => by simp [ExistsUnique]) fun _ ⟨i, hi, _⟩ => ⟨i, hi⟩).trans (by decide +kernel)

theorem count12 : {x | x ∈ VT Tex ∧ ∃! i, ¬ x i = 0}.ncard = 12 :=
  (count (fun P => ∃! i, ¬ P i) (Finset.univ.filter fun p => ∃ i, ¬ p i = 0 ∧ ∀ j, ¬ p j = 0 → j = i) (fun p => by simp [ExistsUnique]) fun x ⟨i, _, h⟩ => by
    by_contra h0
    have h0 := not_exists.mp h0
    exact absurd ((h 0 (h0 0)).trans (h 1 (h0 1)).symm) (by decide)).trans (by decide +kernel)

theorem Tex_smul (r : ℂ) (y : Fin 3 → ℂ) : ∀ i, eval (r • y) (Tex i) = r ^ 5 * eval y (Tex i) := by
  refine all3 ?_ ?_ ?_
  · rw [(evT _).1, (evT _).1]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  · rw [(evT _).2.1, (evT _).2.1]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  · rw [(evT _).2.2, (evT _).2.2]; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem exists_D : ∃ D : Finset (Fin 3 → ℂ), D.card = 16 ∧ ∀ x, x ∈ D ↔ x ∈ VT Tex ∧ ∀ i, x i ≠ 0 := by
  obtain ⟨F2, c2, m2⟩ := exists_F2
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (2 / 3 : ℂ) (n := 4) (by norm_num)
  have r0 : r ≠ 0 := by rintro rfl; norm_num at hr
  refine ⟨F2.map ⟨fun x => r • x, smul_right_injective _ r0⟩, by rw [Finset.card_map, c2], fun x => ?_⟩
  have h : x ∈ F2.map ⟨fun x => r • x, smul_right_injective _ r0⟩ ↔ 3 * x 0 ^ 4 = 1 ∧ x 1 ^ 2 = x 0 ^ 2 ∧ x 2 ^ 2 = x 0 ^ 2 := by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨a, b, c⟩ := (m2 y).mp hy
      refine ⟨?_, ?_, ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
      · rw [a, hr]; norm_num
      · rw [b]
      · rw [c]
    · rintro ⟨a, b, c⟩
      refine ⟨r⁻¹ • x, (m2 _).mpr ⟨?_, ?_, ?_⟩, smul_inv_smul₀ r0 x⟩ <;> simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
      · rw [inv_pow, hr]; linear_combination (1 / 2 : ℂ) * a
      · rw [b]
      · rw [c]
  rw [h]
  constructor
  · rintro ⟨a, b, c⟩
    have h0 : x 0 ≠ 0 := fun h => by rw [h] at a; norm_num at a
    have h1 : ∀ i, x i ≠ 0 := all3 h0 (fun h => h0 (by rw [h] at b; exact pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination -b)))
      (fun h => h0 (by rw [h] at c; exact pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination -c)))
    exact ⟨(fixed_ne h1).mpr ⟨a, b, c⟩, h1⟩
  · rintro ⟨h1, h2⟩; exact (fixed_ne h2).mp h1

theorem mults {x : Fin 3 → ℂ} (hx : x ∈ VT Tex) : ((∃ i, x i = 0) → mult Tex x = 1) ∧ ((∀ i, x i ≠ 0) → mult Tex x = 4) := by
  classical
  obtain ⟨hfin, hdim⟩ := quot_finrank (by norm_num) Tex_hom Tex_zero
  obtain ⟨D, cD, mD⟩ := exists_D
  have g1 : ∀ x ∈ D, 4 ≤ mult Tex x := fun x hx => by
    obtain ⟨h1, h2⟩ := (mD x).mp hx
    obtain ⟨a, b, c⟩ := (fixed_ne h2).mp h1; exact four_le_all a b c
  have g0 : ∀ x ∈ F1, 1 ≤ mult Tex x := fun x hx => mult_pos ((mem_VT_F1 x).mp hx).1
  have hdis : Disjoint F1 D := by
    rw [Finset.disjoint_left]; intro x h1 h2
    obtain ⟨-, i, hi⟩ := (mem_VT_F1 x).mp h1
    exact ((mD x).mp h2).2 i hi
  have hsum := sum_mult_le Tex (F1 ∪ D) (fun x hx => (Finset.mem_union.mp hx).elim (fun h => ((mem_VT_F1 x).mp h).1) (fun h => ((mD x).mp h).1))
  rw [hdim, Finset.sum_union hdis] at hsum
  have c1 : F1.card = 61 := by rw [F1, Finset.card_map, card_I1]
  have s1 : ∑ x ∈ F1, 1 = 61 := by rw [← Finset.card_eq_sum_ones, c1]
  have s4 : ∑ x ∈ D, 4 = 64 := by rw [Finset.sum_const, cD]; rfl
  have t1 := Finset.sum_le_sum g0
  have t4 := Finset.sum_le_sum g1
  rw [s1] at t1; rw [s4] at t4
  constructor
  · intro h
    exact ((Finset.sum_eq_sum_iff_of_le g0).mp (by rw [s1]; omega) x ((mem_VT_F1 x).mpr ⟨hx, h⟩)).symm
  · intro h
    exact ((Finset.sum_eq_sum_iff_of_le g1).mp (by rw [s4]; omega) x ((mD x).mpr ⟨hx, h⟩)).symm

/-- `W` and the multiplication by `i` are transitive on the points without coordinate 0 -/
theorem trans16 {x y : Fin 3 → ℂ} (hx : x ∈ VT Tex) (hx0 : ∀ i, x i ≠ 0) (hy : y ∈ VT Tex) (hy0 : ∀ i, y i ≠ 0) : ∃ (w : W4) (j : ℕ), y = Complex.I ^ j • (C86.cM W4 w *ᵥ x) := by
  obtain ⟨a, b, c⟩ := (fixed_ne hx0).mp hx
  obtain ⟨a', b', c'⟩ := (fixed_ne hy0).mp hy
  have h0 := hx0 0
  have hj : ∃ j : ℕ, y 0 = Complex.I ^ j * x 0 := by
    have h1 : (y 0 / x 0) ^ 4 = 1 := by rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 4 h0)]; linear_combination (a' - a) / 3
    obtain ⟨k, hk⟩ := (val_iff _).mp (Or.inr h1)
    have h2 : ∀ t, val k = t → y 0 = t * x 0 := fun t ht => by rw [← ht, hk, div_mul_cancel₀ _ h0]
    fin_cases k
    · exact absurd (h2 0 rfl) (by rw [zero_mul]; exact hy0 0)
    · exact ⟨0, by simpa using h2 1 rfl⟩
    · exact ⟨1, by rw [pow_one]; exact h2 _ rfl⟩
    · exact ⟨2, by rw [Complex.I_sq]; exact h2 _ rfl⟩
    · exact ⟨3, by rw [Complex.I_pow_three]; exact h2 _ rfl⟩
  obtain ⟨j, hj⟩ := hj
  have hI : Complex.I ^ j ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have key : ∀ i : Fin 3, x i ^ 2 = x 0 ^ 2 → y i ^ 2 = y 0 ^ 2 → ∃ e : ℂ, (e = 1 ∨ e = -1) ∧ y i = Complex.I ^ j * (e * x i) := fun i h1 h2 => by
    have h3 : y i ^ 2 = (Complex.I ^ j * x i) ^ 2 := by rw [h2, hj, mul_pow, mul_pow, h1]
    rcases sq_cases h3 with h | h
    · exact ⟨1, Or.inl rfl, by rw [h, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
  obtain ⟨e1, p1, q1⟩ := key 1 b b'
  obtain ⟨e2, p2, q2⟩ := key 2 c c'
  by_cases hp : e1 * e2 = 1
  · obtain ⟨w, hw⟩ := sign_perm (σ := 1) (ε := ![1, e1, e2]) (all3 (Or.inl rfl) p1 p2) (by rw [Fin.prod_univ_three]; change 1 * e1 * e2 = 1; rw [one_mul, hp])
    refine ⟨w, j, funext fun i => ?_⟩
    rw [Pi.smul_apply, hw, smul_eq_mul]
    revert i; refine all3 ?_ q1 q2
    change y 0 = Complex.I ^ j * (1 * x 0); rw [one_mul, hj]
  · have hp : e1 * e2 = -1 := by rcases p1 with rfl | rfl <;> rcases p2 with rfl | rfl <;> first | (norm_num; done) | exact absurd (by norm_num) hp
    have neg : ∀ {e : ℂ}, e = 1 ∨ e = -1 → -e = 1 ∨ -e = -1 := fun h => by rcases h with rfl | rfl <;> norm_num
    obtain ⟨w, hw⟩ := sign_perm (σ := 1) (ε := ![-1, -e1, -e2]) (all3 (Or.inr rfl) (neg p1) (neg p2)) (by rw [Fin.prod_univ_three]; change -1 * -e1 * -e2 = 1; linear_combination -hp)
    refine ⟨w, j + 2, funext fun i => ?_⟩
    rw [Pi.smul_apply, hw, smul_eq_mul, pow_add, Complex.I_sq]
    revert i; refine all3 ?_ ?_ ?_
    · change y 0 = Complex.I ^ j * -1 * (-1 * x 0); rw [hj]; ring
    · change y 1 = Complex.I ^ j * -1 * (-e1 * x 1); rw [q1]; ring
    · change y 2 = Complex.I ^ j * -1 * (-e2 * x 2); rw [q2]; ring

/-! ## The differentials -/
theorem simple {x : Fin 3 → ℂ} (hx : x ∈ VT Tex) (h : ∃ i, x i = 0) (v : Fin 3 → ℂ) (hv : J Tex x *ᵥ v = v) : v = 0 := by
  have h4 := (fixed_zero h).mp hx
  have q : x 0 * x 1 * x 2 = 0 := by
    obtain ⟨i, hi⟩ := h
    revert i; refine all3 ?_ ?_ ?_ <;> intro hi <;> rw [hi] <;> ring
  have key : ∀ a b c : ℂ, (a = 0 ∨ a ^ 4 = 1) → (b = 0 ∨ b ^ 4 = 1) → (c = 0 ∨ c ^ 4 = 1) → a * b * c = 0 → 5 * a ^ 4 + 2 * b ^ 2 * c ^ 2 - 1 ≠ 0 := by
    intro a b c ha hb hc h0 h1
    rcases ha with ha | ha
    · have h2 : 2 * (b ^ 2 * c ^ 2) = 1 := by rw [ha] at h1; linear_combination h1
      have h3 : 4 * (b ^ 4 * c ^ 4) = 1 := by linear_combination (2 * (b ^ 2 * c ^ 2) + 1) * h2
      rcases hb with hb | hb
      · rw [hb] at h2; norm_num at h2
      · rcases hc with hc | hc
        · rw [hc] at h2; norm_num at h2
        · rw [hb, hc] at h3; norm_num at h3
    · have ha0 : a ≠ 0 := fun h => by rw [h] at ha; norm_num at ha
      have h2 : b * c = 0 := (mul_eq_zero.mp (by linear_combination h0 : a * (b * c) = 0)).resolve_left ha0
      have h3 : (4 : ℂ) = 0 := by linear_combination h1 - 5 * ha - 2 * (b * c) * h2
      norm_num at h3
  have e : ∀ i, (J Tex x *ᵥ v) i = v i := fun i => congrFun hv i
  have e0 := e 0; have e1 := e 1; have e2 := e 2
  rw [mv3, J_eq] at e0 e1 e2
  simp at e0 e1 e2
  refine funext (all3 ?_ ?_ ?_)
  · exact (mul_eq_zero.mp (by linear_combination e0 - 4 * x 2 * q * v 1 - 4 * x 1 * q * v 2 : (5 * x 0 ^ 4 + 2 * x 1 ^ 2 * x 2 ^ 2 - 1) * v 0 = 0)).resolve_left (key _ _ _ (h4 0) (h4 1) (h4 2) q)
  · exact (mul_eq_zero.mp (by linear_combination e1 - 4 * x 2 * q * v 0 - 4 * x 0 * q * v 2 : (5 * x 1 ^ 4 + 2 * x 0 ^ 2 * x 2 ^ 2 - 1) * v 1 = 0)).resolve_left (key _ _ _ (h4 1) (h4 0) (h4 2) (by linear_combination q))
  · exact (mul_eq_zero.mp (by linear_combination e2 - 4 * x 1 * q * v 0 - 4 * x 0 * q * v 1 : (5 * x 2 ^ 4 + 2 * x 0 ^ 2 * x 1 ^ 2 - 1) * v 2 = 0)).resolve_left (key _ _ _ (h4 2) (h4 0) (h4 1) (by linear_combination q))

theorem park_count {c : W4} (hc : NCCount.IsCoxeterElt W4 c) : (LPark (HXP6R95Aux.e W4 c) 1).ncard = 5 ^ 3 := by
  have ho := ord_cox hc
  have hC := HXP6R95Aux.crg finIrr hc
  have hD := HXP6R95Aux.dual finIrr hc
  have hr := HXP6R95Aux.regular finIrr hc
  rw [ho] at hD hr
  have hr : ComplexParking.WellGen.IsRegEl (HXP6R95Aux.e W4 c) (Galois.ze 4)⁻¹ := hr
  have hω : IsPrimitiveRoot (om 1 4) ((0 + 1) * 4) := Galois.om_prim (by norm_num) 0
  have hq : om 1 4 ^ (0 + 1) = Galois.ze 4 := Galois.om_pow_eq (by norm_num) 0
  have h := (StrongParking.theorem_main hC hD 0 hω (c := HXP6R95Aux.e W4 c) (by rw [hq]; exact hr)).2.2.2.2.2 1 0
  have h0 : LinearMap.ker (mat (1 : P6R95.cx W4) - om 1 4 ^ (-(0 : ℤ)) • (1 : Matrix (Fin 3) (Fin 3) ℂ)).mulVecLin = ⊤ := by
    rw [ComplexParking.mat_one, neg_zero, _root_.zpow_zero, one_smul, sub_self]; ext x; simp
  rw [h0, finrank_top, finrank_fin_fun] at h
  rw [show (5 : ℕ) = (0 + 1) * 4 + 1 by norm_num, ← h]
  congr 1
  ext a
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
  rw [show (((0 : ℤ) : ZMod ((0 + 1) * 4))).val = 0 from rfl, Function.iterate_zero, id_eq]
  exact Prod.ext (Set.ext fun g => ⟨fun ⟨t, ht, e⟩ => by rwa [e, one_mul], fun hg => ⟨g, hg, (one_mul g).symm⟩⟩) rfl

/-- `X² + 2XZ - 1` as a polynomial in the two coordinates `X`, `Z` -/
noncomputable def curve : MvPolynomial (Fin 2) ℂ := X 0 ^ 2 + 2 * X 0 * X 1 - 1

/-- **Example 2.1**, the sentences on the group, the system, the fixed points and their multiplicities, and the plane `x = y`. -/
theorem example_rank_three :
    -- the group
    (∀ w : W4, ∃ (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℂ), (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∏ i, ε i = 1 ∧ ∀ x i, (C86.cM W4 w *ᵥ x) i = ε i * x (σ i)) ∧
    (∀ (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℂ), (∀ i, ε i = 1 ∨ ε i = -1) → ∏ i, ε i = 1 → ∃! w : W4, ∀ x i, (C86.cM W4 w *ᵥ x) i = ε i * x (σ i)) ∧
    Nonempty (W4 ≃* Equiv.Perm (Fin 4)) ∧ (∃ c : W4, NCCount.IsCoxeterElt W4 c) ∧ (∀ c : W4, NCCount.IsCoxeterElt W4 c → orderOf c = 4) ∧
    Complex.exp (2 * Real.pi * Complex.I / 4) = Complex.I ∧
    -- the map
    (∀ x y z : ℂ, (fun i => eval ![x, y, z] (Tex i)) = ![x ^ 5 + 2 * x * y ^ 2 * z ^ 2, y ^ 5 + 2 * y * x ^ 2 * z ^ 2, z ^ 5 + 2 * z * x ^ 2 * y ^ 2]) ∧
    (∀ i, (Tex i).IsHomogeneous 5) ∧
    (∀ (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℂ), (∀ i, ε i = 1 ∨ ε i = -1) → ∀ x i, eval (fun i => ε i * x (σ i)) (Tex i) = ε i * eval x (Tex (σ i))) ∧
    (∀ x, (∀ i, eval x (Tex i) = 0) → x = 0) ∧
    -- the fixed points
    (∀ x : Fin 3 → ℂ, (∀ i, x i ≠ 0) → (x ∈ VT Tex ↔ 3 * x 0 ^ 4 = 1 ∧ x 1 ^ 2 = x 0 ^ 2 ∧ x 2 ^ 2 = x 0 ^ 2)) ∧
    (∀ x : Fin 3 → ℂ, (∃ i, x i = 0) → (x ∈ VT Tex ↔ ∀ i, x i = 0 ∨ x i ^ 4 = 1)) ∧
    {x | x ∈ VT Tex ∧ ∀ i, x i ≠ 0}.ncard = 16 ∧ {x | x ∈ VT Tex ∧ ∃! i, x i = 0}.ncard = 48 ∧ {x | x ∈ VT Tex ∧ ∃! i, ¬ x i = 0}.ncard = 12 ∧ (0 : Fin 3 → ℂ) ∈ VT Tex ∧
    (VT Tex).ncard = 77 ∧ 16 + 48 + 12 + 1 = 77 ∧ 77 ≠ 5 ^ 3 ∧ (∀ c : W4, NCCount.IsCoxeterElt W4 c → (LPark (HXP6R95Aux.e W4 c) 1).ncard = 5 ^ 3) ∧ 61 + 16 * 4 = 5 ^ 3 ∧
    -- the differentials
    J Tex 0 = 0 ∧ (∀ z : ℂ, z ^ 4 = 1 → J Tex ![0, 0, z] = diagonal ![0, 0, 5]) ∧
    (∀ y z : ℂ, y ^ 4 = 1 → z ^ 4 = 1 → J Tex ![0, y, z] = diagonal ![2 * y ^ 2 * z ^ 2, 5, 5] ∧ (2 * y ^ 2 * z ^ 2 = 2 ∨ 2 * y ^ 2 * z ^ 2 = -2)) ∧
    {x | x ∈ VT Tex ∧ ∃ i, x i = 0}.ncard = 61 ∧ (∀ x ∈ VT Tex, (∃ i, x i = 0) → (∀ v, J Tex x *ᵥ v = v → v = 0) ∧ mult Tex x = 1) ∧
    (∀ s : ℂ, 3 * s ^ 4 = 1 → (∀ i j, J Tex ![s, s, s] i j = if i = j then 7 / 3 else 4 / 3) ∧ J Tex ![s, s, s] *ᵥ ![s, s, s] = (5 : ℂ) • ![s, s, s] ∧
      ∀ v : Fin 3 → ℂ, v ⬝ᵥ ![s, s, s] = 0 → J Tex ![s, s, s] *ᵥ v = v) ∧
    -- the 16 points
    (∀ x ∈ VT Tex, (∀ i, x i ≠ 0) → ∀ (w : W4) (j : ℕ), Complex.I ^ j • (C86.cM W4 w *ᵥ x) ∈ VT Tex ∧ ∀ i, (Complex.I ^ j • (C86.cM W4 w *ᵥ x)) i ≠ 0) ∧
    (∀ x ∈ VT Tex, (∀ i, x i ≠ 0) → ∀ y ∈ VT Tex, (∀ i, y i ≠ 0) → ∃ (w : W4) (j : ℕ), y = Complex.I ^ j • (C86.cM W4 w *ᵥ x)) ∧
    (∀ x ∈ VT Tex, (∀ i, x i ≠ 0) → mult Tex x = 4) ∧ (125 - 61) / 16 = 4 ∧
    -- rank one and two
    (∀ (n : ℕ) (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (c : W), NCCount.IsFinIrrRefl W → NCCount.IsCoxeterElt W c → n = 1 ∨ n = 2 →
      ∀ T, PaperP.IsSys W (orderOf c + 1) T → PaperP.Reduced T) ∧
    -- the plane `x = y` and the line `x = y = z`
    (∀ a b : ℂ, a ≠ 0 → b ≠ 0 → (![a, a, b] ∈ VT Tex ↔ (a ^ 2) ^ 2 + 2 * a ^ 2 * b ^ 2 = 1 ∧ (b ^ 2) ^ 2 + 2 * (a ^ 2) ^ 2 = 1)) ∧
    (∀ X Z : ℂ, (Z ^ 2 + 2 * X ^ 2) - (X ^ 2 + 2 * X * Z) = (X - Z) ^ 2) ∧
    (∀ s : ℂ, 3 * s ^ 4 = 1 → eval ![s ^ 2, s ^ 2] curve = 0 ∧ eval ![s ^ 2, s ^ 2] (pderiv 0 curve) = 4 * s ^ 2 ∧ eval ![s ^ 2, s ^ 2] (pderiv 1 curve) = 2 * s ^ 2 ∧ s ^ 2 ≠ 0 ∧
      eval ![s ^ 2, s ^ 2] (pderiv 0 curve) + eval ![s ^ 2, s ^ 2] (pderiv 1 curve) ≠ 0) ∧
    ∀ s : ℂ, 3 * s ^ 4 = 1 → mult (resT B2 A2 Tex) (A2 *ᵥ ![s, s, s]) = 2 ∧ mult (resT B1 A1 Tex) (A1 *ᵥ ![s, s, s]) = 1 := by
  classical
  obtain ⟨D, cD, mD⟩ := exists_D
  have n16 : {x | x ∈ VT Tex ∧ ∀ i, x i ≠ 0}.ncard = 16 := by
    rw [show {x | x ∈ VT Tex ∧ ∀ i, x i ≠ 0} = (D : Set (Fin 3 → ℂ)) from Set.ext fun x => (mD x).symm, Set.ncard_coe_finset, cD]
  have n61 : {x | x ∈ VT Tex ∧ ∃ i, x i = 0}.ncard = 61 := by
    rw [show {x | x ∈ VT Tex ∧ ∃ i, x i = 0} = (F1 : Set (Fin 3 → ℂ)) from Set.ext fun x => (mem_VT_F1 x).symm, Set.ncard_coe_finset, F1, Finset.card_map, card_I1]
  have n77 : (VT Tex).ncard = 77 := by
    have e : VT Tex = {x | x ∈ VT Tex ∧ ∀ i, x i ≠ 0} ∪ {x | x ∈ VT Tex ∧ ∃ i, x i = 0} := by
      ext x
      simp only [Set.mem_union, Set.mem_ofPred_eq, ← and_or_left]
      refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
      by_cases h0 : ∃ i, x i = 0
      · exact Or.inr h0
      · exact Or.inl fun i hi => h0 ⟨i, hi⟩
    rw [e, Set.ncard_union_eq _ (Set.finite_of_ncard_pos (by rw [n16]; norm_num)) (Set.finite_of_ncard_pos (by rw [n61]; norm_num)), n16, n61]
    rw [Set.disjoint_left]; rintro x ⟨-, h1⟩ ⟨-, i, hi⟩; exact h1 i hi
  have hI : ∀ j : ℕ, (Complex.I ^ j) ^ 5 = Complex.I ^ j := fun j => by rw [← pow_mul, mul_comm, pow_mul, show Complex.I ^ 5 = Complex.I by rw [pow_succ, Complex.I_pow_four, one_mul]]
  refine ⟨shape, fun σ ε h1 h2 => ?_, ⟨e4.symm⟩, ⟨_, isCox⟩, fun c hc => ord_cox hc, ?_, fun x y z => ?_, Tex_hom, fun σ ε h x i => T_comm σ ε h x i, Tex_zero, fun x h => fixed_ne h, fun x h => fixed_zero h,
    n16, count48, count12, ?_, n77, by norm_num, by norm_num, fun c hc => park_count hc, by norm_num, ?_, fun z hz => ?_, fun y z hy hz => ⟨?_, ?_⟩, n61, fun x hx h => ⟨simple hx h, (mults hx).1 h⟩, fun s hs => ⟨?_, ?_, fun v hv => ?_⟩,
    fun x hx h w j => ⟨?_, ?_⟩, fun x hx hx0 y hy hy0 => trans16 hx hx0 hy hy0, fun x hx h => (mults hx).2 h, by norm_num, fun n W c hW hc hn T hT => ?_, fun a b ha hb => ?_, fun X Z => by ring, fun s hs => ?_, fun s hs => ⟨test_C2 hs, test_C3 hs⟩⟩
  · obtain ⟨w, hw⟩ := sign_perm h1 h2
    exact ⟨w, hw, fun w' hw' => cM_faithful fun x => funext fun i => (hw' x i).trans (hw x i).symm⟩
  · rw [show (2 * Real.pi * Complex.I / 4 : ℂ) = Real.pi / 2 * Complex.I by ring, Complex.exp_pi_div_two_mul_I]
  · exact funext (all3 (evT _).1 (evT _).2.1 (evT _).2.2)
  · exact (fixed_zero ⟨0, rfl⟩).mpr fun i => Or.inl rfl
  · rw [J_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp
  · rw [J_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [hz]
  · rw [J_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [hy, hz]
  · have : (2 * y ^ 2 * z ^ 2 - 2) * (2 * y ^ 2 * z ^ 2 + 2) = 0 := by linear_combination 4 * z ^ 4 * hy + 4 * hz
    rcases mul_eq_zero.mp this with h | h
    · left; linear_combination h
    · right; linear_combination h
  · intro i j; rw [J_eq]; fin_cases i <;> fin_cases j <;> simp <;> first | linear_combination (7 / 3 : ℂ) * hs | linear_combination (4 / 3 : ℂ) * hs
  · rw [J_eq]; refine funext (all3 ?_ ?_ ?_) <;> rw [mv3] <;> simp <;> linear_combination 5 * s * hs
  · have hs0 : s ≠ 0 := fun h => by rw [h] at hs; norm_num at hs
    have hv : v 0 + v 1 + v 2 = 0 := by
      rw [dotProduct, Fin.sum_univ_three] at hv
      exact (mul_eq_zero.mp (by simp at hv; linear_combination hv : s * (v 0 + v 1 + v 2) = 0)).resolve_left hs0
    rw [J_eq]; refine funext (all3 ?_ ?_ ?_) <;> rw [mv3] <;> simp
    · linear_combination 4 * s ^ 4 * hv + v 0 * hs
    · linear_combination 4 * s ^ 4 * hv + v 1 * hs
    · linear_combination 4 * s ^ 4 * hv + v 2 * hs
  · intro i
    have h1 := congrFun (eqvT w x) i
    rw [show (fun j => eval x (Tex j)) = x from funext hx] at h1
    have h1 : eval (C86.cM W4 w *ᵥ x) (Tex i) = (C86.cM W4 w *ᵥ x) i := h1
    rw [Tex_smul, h1, hI]; rfl
  · intro i
    obtain ⟨σ, ε, h1, -, h3⟩ := shape w
    rw [Pi.smul_apply, h3, smul_eq_mul]
    exact mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (mul_ne_zero (by rcases h1 i with h | h <;> rw [h] <;> norm_num) (h _))
  · have H := strong_ranktwo (n := n) hW hc 0
    have hT : PaperP.IsSys W ((0 + 1) * orderOf c + 1) T := by rwa [zero_add, one_mul]
    rcases hn with hn | hn
    · exact H.1 hn T hT
    · exact (H.2 hn).mpr (Or.inl rfl) T hT
  · constructor
    · intro h
      have h0 : eval ![a, a, b] (Tex 0) = a := h 0
      have h2 : eval ![a, a, b] (Tex 2) = b := h 2
      rw [(evT _).1] at h0; rw [(evT _).2.2] at h2
      simp at h0 h2
      exact ⟨mul_left_cancel₀ ha (by linear_combination h0), mul_left_cancel₀ hb (by linear_combination h2)⟩
    · rintro ⟨h0, h2⟩
      refine all3 ?_ ?_ ?_
      · rw [(evT _).1]; simp; linear_combination a * h0
      · rw [(evT _).2.1]; simp; linear_combination a * h0
      · rw [(evT _).2.2]; simp; linear_combination b * h2
  · have two : (2 : MvPolynomial (Fin 2) ℂ) = C 2 := (map_ofNat C 2).symm
    have hs0 : s ≠ 0 := fun h => by rw [h] at hs; norm_num at hs
    have p0 : eval ![s ^ 2, s ^ 2] (pderiv 0 curve) = 4 * s ^ 2 := by simp [curve, two, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]; ring
    have p1 : eval ![s ^ 2, s ^ 2] (pderiv 1 curve) = 2 * s ^ 2 := by simp [curve, two, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]
    refine ⟨by simp [curve]; linear_combination hs, p0, p1, pow_ne_zero 2 hs0, ?_⟩
    rw [p0, p1, show 4 * s ^ 2 + 2 * s ^ 2 = 6 * s ^ 2 by ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hs0)

/-- The sentence after Example 2.1: with the coefficient `a` in the place of 2, the eigenvalue on the plane orthogonal to `(1, 1, 1)` at a fixed point `(s, s, s)`, `s ≠ 0`, is 1 only for `a = 2`. -/
theorem example_coefficient (a s : ℂ) (hs : s ≠ 0) :
    let T : Fin 3 → MvPolynomial (Fin 3) ℂ := ![X 0 ^ 5 + C a * X 0 * X 1 ^ 2 * X 2 ^ 2, X 1 ^ 5 + C a * X 1 * X 0 ^ 2 * X 2 ^ 2, X 2 ^ 5 + C a * X 2 * X 0 ^ 2 * X 1 ^ 2]
    (![s, s, s] ∈ VT T ↔ (1 + a) * s ^ 4 = 1) ∧ (∀ v : Fin 3 → ℂ, v 0 + v 1 + v 2 = 0 → J T ![s, s, s] *ᵥ v = ((5 - a) * s ^ 4) • v) ∧
    (![s, s, s] ∈ VT T → ((5 - a) * s ^ 4 = 1 ↔ a = 2)) := by
  intro T
  have h1 : ![s, s, s] ∈ VT T ↔ (1 + a) * s ^ 4 = 1 := by
    constructor
    · intro h
      have h0 : eval ![s, s, s] (T 0) = s := h 0
      simp [T] at h0
      exact mul_left_cancel₀ hs (by linear_combination h0)
    · intro h
      refine all3 ?_ ?_ ?_ <;> simp [T] <;> linear_combination s * h
  refine ⟨h1, fun v hv => ?_, fun h => ?_⟩
  · refine funext (all3 ?_ ?_ ?_) <;> rw [mv3] <;> simp [J, T, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]
    · linear_combination 2 * a * s ^ 4 * hv
    · linear_combination 2 * a * s ^ 4 * hv
    · linear_combination 2 * a * s ^ 4 * hv
  · have h := h1.mp h
    have hs4 : s ^ 4 ≠ 0 := pow_ne_zero 4 hs
    constructor
    · intro h2
      have : s ^ 4 * (a - 2) = 0 := by linear_combination (h - h2) / 2
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hs4)
    · rintro rfl; linear_combination h

end StrongParking.ExampleS4
