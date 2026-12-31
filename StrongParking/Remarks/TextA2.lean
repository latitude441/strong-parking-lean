/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.TextPsi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Paper: "The Strong Parking Conjecture for reflection groups".

=== PRINTED TEXT
* Section 13.2 (A2_formulas) :
Let $W = S_3$ act on $V = \{x \in \C^3 : x_1+x_2+x_3 = 0\}$, where $\sigma \in W$ maps the basis vector $e_i$ of $\C^3$ to $e_{\sigma(i)}$. Here $h = 3$ and $\zeta = e^{2\pi i/3}$. Let $z = x_1+\zeta x_2+\zeta^2x_3$ and $w = x_1+\zeta^2x_2+\zeta x_3$. This is the case $m = 3$. Let $k = 1$, so $\omega_0 = \zeta$. With $p_2 = x_1^2+x_2^2+x_3^2$ and $p_3 = x_1x_2x_3$ we have $zw = \frac32p_2$ and $z^3+w^3 = 27p_3$ on $V$, and the map $(z^4+3zw^3,\ w^4+3wz^3)$ is
\[ \sys(x)_i = 27p_3\,x_i + 9p_2\,x_i^2 - 3p_2^2 \qquad (i = 1,2,3) . \]
Here $s_0 = (2\,3)$, $s_1 = (1\,3)$, $s_2 = (1\,2)$ and $c = s_ls_{l-1} = (1\,3\,2)$.
* Section 13.2, the table (A2_table) :
The five orbits of fixed points and their labels $(v_0;v_1)$ of Example 6.7 are as follows, with $\lambda = 4^{-1/3}/3$.
\begin{center}
\begin{tabular}{lll}
\toprule
$(v_0;v_1)$ & $p$ & size of the orbit \\
\midrule
$(c;1)$ & $(0,0,0)$ & $1$ \\
$(1;c)$ & $\frac13(1,\zeta^2,\zeta)$ & $6$ \\
$((2\,3);(1\,2))$ & $\lambda\,(2,-1,-1)$ & $3$ \\
$((1\,3);(2\,3))$ & $\zeta^2\lambda\,(-1,2,-1)$ & $3$ \\
$((1\,2);(1\,3))$ & $\zeta\lambda\,(-1,-1,2)$ & $3$ \\
\bottomrule
\end{tabular}
\end{center}
These are $16 = (3+1)^2$ points. The last three orbits together are the $9$ points $\zeta^j\lambda\,y$, where $y$ is a permutation of $(2,-1,-1)$. The multiplication by $\zeta$ permutes these three orbits cyclically.

=== HAND PROOF
A2_formulas. On V put x_3 = -x_1 - x_2. The identities zw = (3/2) p_2, z^3 + w^3 = 27 p_3, sum_i Theta(x)_i = 0 and the two coordinates z^4 + 3 z w^3, w^4 + 3 w z^3 of Theta(x) are polynomial identities in x_1, x_2, zeta modulo zeta^2 + zeta + 1; the cofactors are in the proof. The inverse of x -> (z,w) on V is x = ((z+w)/3, (zeta^2 z + zeta w)/3, (zeta z + zeta^2 w)/3). The transpositions (2 3), (1 3), (1 2) act on (z,w) as s_0, s_1, s_2, by the same rule. They generate both groups.
A2_table. By the first theorem x -> (z,w) carries the fixed points of Theta on V to the fixed points for I_2(3), and the orbits of S_3 to the orbits of I_2(3). The five points have the (z,w) coordinates (0,0), (1,0) and 4^(-1/3)(1, zeta^l), l = 0, 1, 2. So Proposition 13.2 gives the fixed points and the orbit sizes, and Example 6.7 gives the labels. There are 16 fixed points and the three last orbits have at most 9 points, so they have exactly 9. zeta Q_0 is a permutation of Q_2, zeta Q_2 of Q_1 and zeta Q_1 of Q_0.

=== STATEMENTS
* A2_formulas: x -> (z,w) is a bijection from V onto C^2; for x in V the four printed identities hold, Theta(x) is in V, and its (z,w) coordinates are the map Theta of Proposition 13.1 for m = 3, k = 1; (2 3), (1 3), (1 2) and the cycle 1 -> 3 -> 2 -> 1 act as s_0, s_1, s_2, c; the permutations of the coordinates act as the elements of I_2(3), and each element occurs. Coordinates are numbered 0, 1, 2 in Lean.
* A2_table: the set of the fixed points on V is the union of the five orbits, it has 16 = (3+1)^2 elements, the sizes are 1, 6, 3, 3, 3, the label at each of the five points is the printed pair ((2 3) = s_0, (1 2) = s_2, (1 3) = s_1), the last three orbits are the set of the points zeta^j lambda y with y a permutation of (2,-1,-1), this set has 9 elements, and the multiplication by zeta maps the third orbit onto the fifth, the fifth onto the fourth and the fourth onto the third.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed sentence.
* A2_formulas : SAME.
* A2_table : SAME.
-/

set_option autoImplicit false
set_option linter.all false

namespace StrongParking.TextClaims

open MvPolynomial Module Matrix
open ComplexParking ComplexParking.Printed ComplexParking.PLP8
open NCL NCL.CRG NCL.CRG.Rp ComplexParking.WellGen
open StrongParking.ExampleS3

/-- the coordinates `z = x_1 + ζ x_2 + ζ² x_3` and `w = x_1 + ζ² x_2 + ζ x_3` -/
noncomputable def zw (x : Fin 3 → ℂ) : Fin 2 → ℂ := ![x 0 + ze 3 * x 1 + ze 3 ^ 2 * x 2, x 0 + ze 3 ^ 2 * x 1 + ze 3 * x 2]

/-- the printed map: `27 p_3 x_i + 9 p_2 x_i² - 3 p_2²` with `p_2 = x_1² + x_2² + x_3²`, `p_3 = x_1 x_2 x_3` -/
def TA (x : Fin 3 → ℂ) : Fin 3 → ℂ := fun i => 27 * (x 0 * x 1 * x 2) * x i + 9 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * x i ^ 2 - 3 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 2

/-- the space `x_1 + x_2 + x_3 = 0` -/
def V3 : Set (Fin 3 → ℂ) := {x | x 0 + x 1 + x 2 = 0}

/-- the action of a permutation: `e_i ↦ e_(σ i)` -/
def pact (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℂ) : Fin 3 → ℂ := fun i => x (σ⁻¹ i)

theorem v3 (x : Fin 3 → ℂ) (hx : x ∈ V3) : x 2 = -x 0 - x 1 := by
  have : x 0 + x 1 + x 2 = 0 := hx
  linear_combination this

theorem alg (t a b : ℂ) (h : t ^ 2 + t + 1 = 0) :
    (a + t * b + t ^ 2 * (-a - b)) * (a + t ^ 2 * b + t * (-a - b)) = 3 / 2 * (a ^ 2 + b ^ 2 + (-a - b) ^ 2) ∧
    (a + t * b + t ^ 2 * (-a - b)) ^ 3 + (a + t ^ 2 * b + t * (-a - b)) ^ 3 = 27 * (a * b * (-a - b)) := by
  constructor
  · linear_combination ((-3)*b^2 + (-3)*a^1*b^1 + (-2)*a^2 + (3)*t^1*b^2 + (3)*t^1*a^1*b^1 + (1)*t^1*a^2 + (-1)*t^2*b^2 + (-1)*t^2*a^1*b^1) * h
  · linear_combination ((27)*a^1*b^2 + (27)*a^2*b^1 + (2)*a^3 + (-27)*t^1*a^1*b^2 + (-27)*t^1*a^2*b^1 + (-5)*t^1*a^3 + (6)*t^2*a^1*b^2 + (6)*t^2*a^2*b^1 + (3)*t^2*a^3 + (6)*t^3*a^1*b^2 + (6)*t^3*a^2*b^1 + (1)*t^3*a^3 + (-3)*t^4*a^1*b^2 + (-3)*t^4*a^2*b^1 + (-1)*t^4*a^3) * h

theorem algT (t a b p2 p3 : ℂ) (h : t ^ 2 + t + 1 = 0) (h2 : p2 = a ^ 2 + b ^ 2 + (-a - b) ^ 2) (h3 : p3 = a * b * (-a - b)) :
    (27 * p3 * a + 9 * p2 * a ^ 2 - 3 * p2 ^ 2) + t * (27 * p3 * b + 9 * p2 * b ^ 2 - 3 * p2 ^ 2) + t ^ 2 * (27 * p3 * (-a - b) + 9 * p2 * (-a - b) ^ 2 - 3 * p2 ^ 2) =
      (a + t * b + t ^ 2 * (-a - b)) ^ 4 + 3 * (a + t * b + t ^ 2 * (-a - b)) * (a + t ^ 2 * b + t * (-a - b)) ^ 3 ∧
    (27 * p3 * a + 9 * p2 * a ^ 2 - 3 * p2 ^ 2) + t ^ 2 * (27 * p3 * b + 9 * p2 * b ^ 2 - 3 * p2 ^ 2) + t * (27 * p3 * (-a - b) + 9 * p2 * (-a - b) ^ 2 - 3 * p2 ^ 2) =
      (a + t ^ 2 * b + t * (-a - b)) ^ 4 + 3 * (a + t * b + t ^ 2 * (-a - b)) ^ 3 * (a + t ^ 2 * b + t * (-a - b)) ∧
    (27 * p3 * a + 9 * p2 * a ^ 2 - 3 * p2 ^ 2) + (27 * p3 * b + 9 * p2 * b ^ 2 - 3 * p2 ^ 2) + (27 * p3 * (-a - b) + 9 * p2 * (-a - b) ^ 2 - 3 * p2 ^ 2) = 0 := by
  subst h2 h3
  refine ⟨?_, ?_, by ring⟩
  · linear_combination ((-12)*b^4 + (-24)*a^1*b^3 + (-45)*a^2*b^2 + (-33)*a^3*b^1 + (2)*a^4 + (18)*t^1*b^4 + (-9)*t^1*a^1*b^3 + (11)*t^1*a^3*b^1 + (-5)*t^1*a^4 + (90)*t^2*a^1*b^3 + (129)*t^2*a^2*b^2 + (68)*t^2*a^3*b^1 + (7)*t^2*a^4 + (-18)*t^3*b^4 + (-91)*t^3*a^1*b^3 + (-126)*t^3*a^2*b^2 + (-67)*t^3*a^3*b^1 + (-8)*t^3*a^4 + (20)*t^4*b^4 + (40)*t^4*a^1*b^3 + (39)*t^4*a^2*b^2 + (17)*t^4*a^3*b^1 + (4)*t^4*a^4 + (-10)*t^5*b^4 + (-5)*t^5*a^1*b^3 + (9)*t^5*a^2*b^2 + (8)*t^5*a^3*b^1 + (1)*t^5*a^4 + (2)*t^6*b^4 + (-1)*t^6*a^1*b^3 + (-6)*t^6*a^2*b^2 + (-4)*t^6*a^3*b^1 + (-1)*t^6*a^4) * h
  · linear_combination ((-12)*b^4 + (-24)*a^1*b^3 + (-45)*a^2*b^2 + (-33)*a^3*b^1 + (2)*a^4 + (18)*t^1*b^4 + (81)*t^1*a^1*b^3 + (135)*t^1*a^2*b^2 + (88)*t^1*a^3*b^1 + (11)*t^1*a^4 + (-90)*t^2*a^1*b^3 + (-141)*t^2*a^2*b^2 + (-80)*t^2*a^3*b^1 + (-22)*t^2*a^4 + (-18)*t^3*b^4 + (19)*t^3*a^1*b^3 + (39)*t^3*a^2*b^2 + (16)*t^3*a^3*b^1 + (6)*t^3*a^4 + (20)*t^4*b^4 + (40)*t^4*a^1*b^3 + (39)*t^4*a^2*b^2 + (21)*t^4*a^3*b^1 + (6)*t^4*a^4 + (-10)*t^5*b^4 + (-35)*t^5*a^1*b^3 + (-36)*t^5*a^2*b^2 + (-15)*t^5*a^3*b^1 + (-3)*t^5*a^4 + (2)*t^6*b^4 + (9)*t^6*a^1*b^3 + (9)*t^6*a^2*b^2 + (3)*t^6*a^3*b^1) * h

theorem algInv (t a b : ℂ) (h : t ^ 2 + t + 1 = 0) :
    ((a + t * b + t ^ 2 * (-a - b)) + (a + t ^ 2 * b + t * (-a - b))) / 3 = a ∧
    (t ^ 2 * (a + t * b + t ^ 2 * (-a - b)) + t * (a + t ^ 2 * b + t * (-a - b))) / 3 = b ∧
    (t * (a + t * b + t ^ 2 * (-a - b)) + t ^ 2 * (a + t ^ 2 * b + t * (-a - b))) / 3 = -a - b := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination ((-1/3)*a^1) * h
  · linear_combination ((-1)*b^1 + (1)*t^1*b^1 + (1/3)*t^1*a^1 + (-1/3)*t^2*b^1 + (-1/3)*t^2*a^1) * h
  · linear_combination ((1)*b^1 + (1)*a^1 + (-1)*t^1*b^1 + (-2/3)*t^1*a^1 + (1/3)*t^2*b^1) * h

theorem algInv' (t a b : ℂ) (h : t ^ 2 + t + 1 = 0) :
    (a + b) / 3 + t * ((t ^ 2 * a + t * b) / 3) + t ^ 2 * ((t * a + t ^ 2 * b) / 3) = a ∧
    (a + b) / 3 + t ^ 2 * ((t ^ 2 * a + t * b) / 3) + t * ((t * a + t ^ 2 * b) / 3) = b ∧
    (a + b) / 3 + (t ^ 2 * a + t * b) / 3 + (t * a + t ^ 2 * b) / 3 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination ((1/3)*b^1 + (-2/3)*a^1 + (-1/3)*t^1*b^1 + (2/3)*t^1*a^1 + (1/3)*t^2*b^1) * h
  · linear_combination ((-2/3)*b^1 + (1/3)*a^1 + (2/3)*t^1*b^1 + (-1/3)*t^1*a^1 + (1/3)*t^2*a^1) * h
  · linear_combination ((1/3)*b^1 + (1/3)*a^1) * h

noncomputable def xc (v : Fin 2 → ℂ) : Fin 3 → ℂ := ![(v 0 + v 1) / 3, (ze 3 ^ 2 * v 0 + ze 3 * v 1) / 3, (ze 3 * v 0 + ze 3 ^ 2 * v 1) / 3]

theorem xc_zw {x : Fin 3 → ℂ} (hx : x ∈ V3) : xc (zw x) = x := by
  have h := algInv (ze 3) (x 0) (x 1) ze_sq
  have h2 := v3 x hx
  have e : zw x = ![x 0 + ze 3 * x 1 + ze 3 ^ 2 * (-x 0 - x 1), x 0 + ze 3 ^ 2 * x 1 + ze 3 * (-x 0 - x 1)] := by rw [zw, h2]
  rw [e]
  funext i; fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2.trans h2.symm

theorem zw_xc (v : Fin 2 → ℂ) : zw (xc v) = v ∧ xc v ∈ V3 := by
  have h := algInv' (ze 3) (v 0) (v 1) ze_sq
  refine ⟨?_, h.2.2⟩
  funext i; fin_cases i
  · exact h.1
  · exact h.2.1

theorem zw_inj : Set.InjOn zw V3 := fun x hx y hy hxy => by rw [← xc_zw hx, ← xc_zw hy, hxy]

theorem pact_mul (σ τ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℂ) : pact (σ * τ) x = pact σ (pact τ x) := by
  funext i; simp [pact, _root_.mul_inv_rev]

theorem pact_V3 (σ : Equiv.Perm (Fin 3)) {x : Fin 3 → ℂ} (hx : x ∈ V3) : pact σ x ∈ V3 := by
  have h : ∑ i, x (σ⁻¹ i) = ∑ i, x i := Equiv.sum_comp σ⁻¹ x
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at h
  exact h.trans hx

theorem act_s0 (x : Fin 3 → ℂ) : zw (pact (Equiv.swap 1 2) x) = mat (sD 3 0) *ᵥ zw x := by
  have e : pact (Equiv.swap 1 2) x = ![x 0, x 2, x 1] := by funext i; fin_cases i <;> simp [pact, Equiv.swap_apply_of_ne_of_ne]
  rw [e, zw, zw, sD_vec]; funext i; fin_cases i <;> simp <;> ring

theorem act_s1 (x : Fin 3 → ℂ) : zw (pact (Equiv.swap 0 2) x) = mat (sD 3 1) *ᵥ zw x := by
  have e : pact (Equiv.swap 0 2) x = ![x 2, x 1, x 0] := by funext i; fin_cases i <;> simp [pact, Equiv.swap_apply_of_ne_of_ne]
  rw [e, zw, zw, sD_vec, zpow_one, ze_inv]
  have h := ze3
  funext i; fin_cases i
  · change x 2 + ze 3 * x 1 + ze 3 ^ 2 * x 0 = ze 3 ^ 2 * (x 0 + ze 3 ^ 2 * x 1 + ze 3 * x 2)
    linear_combination (-(ze 3 * x 1) - x 2) * h
  · change x 2 + ze 3 ^ 2 * x 1 + ze 3 * x 0 = ze 3 * (x 0 + ze 3 * x 1 + ze 3 ^ 2 * x 2)
    linear_combination (-x 2) * h

theorem act_s2 (x : Fin 3 → ℂ) : zw (pact (Equiv.swap 0 1) x) = mat (sD 3 2) *ᵥ zw x := by
  have e : pact (Equiv.swap 0 1) x = ![x 1, x 0, x 2] := by funext i; fin_cases i <;> simp [pact, Equiv.swap_apply_of_ne_of_ne]
  have h := ze3
  have e2 : (ze 3 ^ (2 : ℤ))⁻¹ = ze 3 := inv_eq_of_mul_eq_one_left (by rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, ← pow_succ']; exact h)
  rw [e, zw, zw, sD_vec, e2, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
  funext i; fin_cases i
  · change x 1 + ze 3 * x 0 + ze 3 ^ 2 * x 2 = ze 3 * (x 0 + ze 3 ^ 2 * x 1 + ze 3 * x 2)
    linear_combination (-x 1) * h
  · change x 1 + ze 3 ^ 2 * x 0 + ze 3 * x 2 = ze 3 ^ 2 * (x 0 + ze 3 * x 1 + ze 3 ^ 2 * x 2)
    linear_combination (-x 1 - ze 3 * x 2) * h

theorem sD_mod (l : ℤ) : sD 3 l = sD 3 0 ∨ sD 3 l = sD 3 1 ∨ sD 3 l = sD 3 2 := by
  have h : ∀ r : ℤ, l = 3 * (l / 3) + r → sD 3 l = sD 3 r := fun r hr => by
    rw [sD_eq_iff, hr, zpow_add₀ (ze_ne 3), _root_.zpow_mul, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, ze3, _root_.one_zpow, one_mul]
  have h1 := Int.emod_add_mul_ediv l 3
  have h2 : l % 3 = 0 ∨ l % 3 = 1 ∨ l % 3 = 2 := by omega
  rcases h2 with h2 | h2 | h2
  · exact Or.inl (h 0 (by omega))
  · exact Or.inr (Or.inl (h 1 (by omega)))
  · exact Or.inr (Or.inr (h 2 (by omega)))

theorem perm_of (g : Dih 3) : ∃ σ : Equiv.Perm (Fin 3), ∀ x, zw (pact σ x) = mat g *ᵥ zw x := by
  have mul : ∀ g g' : Dih 3, (∃ σ : Equiv.Perm (Fin 3), ∀ x, zw (pact σ x) = mat g *ᵥ zw x) → (∃ σ : Equiv.Perm (Fin 3), ∀ x, zw (pact σ x) = mat g' *ᵥ zw x) →
      ∃ σ : Equiv.Perm (Fin 3), ∀ x, zw (pact σ x) = mat (g * g') *ᵥ zw x := by
    rintro g g' ⟨σ, h⟩ ⟨τ, h'⟩
    exact ⟨σ * τ, fun x => by rw [pact_mul, h, h', ← ComplexParking.mat_mulVec]⟩
  have hs : ∀ l : ℤ, ∃ σ : Equiv.Perm (Fin 3), ∀ x, zw (pact σ x) = mat (sD 3 l) *ᵥ zw x := fun l => by
    rcases sD_mod l with h | h | h <;> rw [h]
    exacts [⟨_, act_s0⟩, ⟨_, act_s1⟩, ⟨_, act_s2⟩]
  have hc : ∃ σ : Equiv.Perm (Fin 3), ∀ x, zw (pact σ x) = mat (cD 3) *ᵥ zw x := by rw [← ss 1]; exact mul _ _ (hs _) (hs _)
  rcases el_cases h3 g with ⟨a, b, hab, hg⟩ | ⟨l, rfl⟩
  · have ha : a ^ 3 = 1 := by
      obtain ⟨a', b', hab', ha', h | h⟩ := g.2
      · have := congrFun (congrFun (hg.symm.trans h) 0) 0
        simp at this; rw [this]; exact ha'
      · have e1 := congrFun (congrFun (hg.symm.trans h) 0) 0
        simp at e1; rw [e1, zero_mul] at hab; exact absurd hab zero_ne_one
    have hb : b = a ^ 2 := by linear_combination (-b) * ha + a ^ 2 * hab
    have hz2 : (ze 3)⁻¹ = ze 3 ^ 2 := ze_inv
    rcases cube_cases ha with rfl | rfl | rfl
    · refine ⟨1, fun x => ?_⟩
      rw [hg, hb, show pact 1 x = x from rfl, v2 (zw x), mv2]; simp
    · have : g = cD 3 * cD 3 := mat_inj (by
        change mat g = mat (cD 3) * mat (cD 3)
        rw [hg, cD_mat, hb, hz2, Matrix.mul_fin_two]
        congr 1
        funext i j; fin_cases i <;> fin_cases j <;> simp
        · linear_combination (-ze 3) * ze3
        · ring)
      rw [this]; exact mul _ _ hc hc
    · have : g = cD 3 := mat_inj (by
        rw [hg, cD_mat, hb, hz2]
        congr 1
        funext i j; fin_cases i <;> fin_cases j <;> simp
        linear_combination (ze 3) * ze3)
      rw [this]; exact hc
  · exact hs l

theorem dih_of (σ : Equiv.Perm (Fin 3)) : ∃ g : Dih 3, ∀ x, zw (pact σ x) = mat g *ᵥ zw x := by
  have hσ : ∀ σ : Equiv.Perm (Fin 3), σ = 1 ∨ σ = Equiv.swap 1 2 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 * Equiv.swap 1 2 ∨ σ = Equiv.swap 1 2 * Equiv.swap 0 2 := by decide
  rcases hσ σ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, fun x => by rw [ComplexParking.mat_one, one_mulVec]; rfl⟩
  · exact ⟨_, act_s0⟩
  · exact ⟨_, act_s1⟩
  · exact ⟨_, act_s2⟩
  · exact ⟨sD 3 1 * sD 3 0, fun x => by rw [pact_mul, act_s1, act_s0, ← ComplexParking.mat_mulVec]⟩
  · exact ⟨sD 3 0 * sD 3 1, fun x => by rw [pact_mul, act_s0, act_s1, ← ComplexParking.mat_mulVec]⟩

/-- the orbit of a point under the permutations of the coordinates -/
def orb (p : Fin 3 → ℂ) : Set (Fin 3 → ℂ) := Set.range fun σ : Equiv.Perm (Fin 3) => pact σ p

theorem orb_image (p : Fin 3 → ℂ) : zw '' orb p = Set.range fun u : Dih 3 => mat u *ᵥ zw p := by
  ext v; constructor
  · rintro ⟨_, ⟨σ, rfl⟩, rfl⟩
    obtain ⟨g, hg⟩ := dih_of σ; exact ⟨g, (hg p).symm⟩
  · rintro ⟨g, rfl⟩
    obtain ⟨σ, hσ⟩ := perm_of g; exact ⟨_, ⟨σ, rfl⟩, hσ p⟩

theorem orb_V3 {p : Fin 3 → ℂ} (hp : p ∈ V3) : orb p ⊆ V3 := by rintro _ ⟨σ, rfl⟩; exact pact_V3 σ hp

theorem orb_card {p : Fin 3 → ℂ} (hp : p ∈ V3) : (orb p).ncard = (Set.range fun u : Dih 3 => mat u *ᵥ zw p).ncard := by
  rw [← orb_image, Set.InjOn.ncard_image (zw_inj.mono (orb_V3 hp))]

theorem orb_pact (τ : Equiv.Perm (Fin 3)) (p : Fin 3 → ℂ) : orb (pact τ p) = orb p := by
  ext x; constructor
  · rintro ⟨σ, rfl⟩; exact ⟨σ * τ, pact_mul _ _ _⟩
  · rintro ⟨σ, rfl⟩
    refine ⟨σ * τ⁻¹, ?_⟩
    change pact (σ * τ⁻¹) (pact τ p) = pact σ p
    rw [← pact_mul, inv_mul_cancel_right]

theorem orb_smul (a : ℂ) (p : Fin 3 → ℂ) : (fun x => a • x) '' orb p = orb (a • p) := by
  ext x; constructor
  · rintro ⟨_, ⟨σ, rfl⟩, rfl⟩; exact ⟨σ, rfl⟩
  · rintro ⟨σ, rfl⟩; exact ⟨_, ⟨σ, rfl⟩, rfl⟩

/-- the points of the table -/
noncomputable def lam : ℂ := (((4 : ℝ) ^ (-1 / 3 : ℝ) : ℝ) : ℂ) / 3
noncomputable def P1 : Fin 3 → ℂ := (1 / 3 : ℂ) • ![1, ze 3 ^ 2, ze 3]
noncomputable def Q0 : Fin 3 → ℂ := lam • ![2, -1, -1]
noncomputable def Q1 : Fin 3 → ℂ := (ze 3 ^ 2 * lam) • ![-1, 2, -1]
noncomputable def Q2 : Fin 3 → ℂ := (ze 3 * lam) • ![-1, -1, 2]

theorem zw_0 : zw 0 = 0 := by funext i; fin_cases i <;> simp [zw]

theorem zw_P1 : zw P1 = ![1, 0] := by
  have h := ze3; have h' := ze_sq
  funext i; fin_cases i
  · change 1 / 3 * 1 + ze 3 * (1 / 3 * ze 3 ^ 2) + ze 3 ^ 2 * (1 / 3 * ze 3) = 1
    linear_combination (2 / 3 : ℂ) * h
  · change 1 / 3 * 1 + ze 3 ^ 2 * (1 / 3 * ze 3 ^ 2) + ze 3 * (1 / 3 * ze 3) = 0
    linear_combination (1 / 3 * ze 3) * h + (1 / 3 : ℂ) * h'

theorem lam3 : 3 * lam = b0 := by rw [lam, b0]; ring

theorem zw_Q0 : zw Q0 = b0 • ![1, ze 3 ^ (0 : ℤ)] := by
  have h := ze_sq; rw [← lam3, zpow_zero]
  funext i; fin_cases i
  · change lam * 2 + ze 3 * (lam * -1) + ze 3 ^ 2 * (lam * -1) = 3 * lam * 1
    linear_combination (-lam) * h
  · change lam * 2 + ze 3 ^ 2 * (lam * -1) + ze 3 * (lam * -1) = 3 * lam * 1
    linear_combination (-lam) * h

theorem zw_Q1 : zw Q1 = b0 • ![1, ze 3 ^ (1 : ℤ)] := by
  have h := ze_sq; have h' := ze3; rw [← lam3, zpow_one]
  funext i; fin_cases i
  · change ze 3 ^ 2 * lam * -1 + ze 3 * (ze 3 ^ 2 * lam * 2) + ze 3 ^ 2 * (ze 3 ^ 2 * lam * -1) = 3 * lam * 1
    linear_combination (-lam) * h + (2 * lam - ze 3 * lam) * h'
  · change ze 3 ^ 2 * lam * -1 + ze 3 ^ 2 * (ze 3 ^ 2 * lam * 2) + ze 3 * (ze 3 ^ 2 * lam * -1) = 3 * lam * ze 3
    linear_combination (-lam) * h + (2 * ze 3 * lam - lam) * h'

theorem zw_Q2 : zw Q2 = b0 • ![1, ze 3 ^ (2 : ℤ)] := by
  have h := ze_sq; have h' := ze3
  rw [← lam3, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
  funext i; fin_cases i
  · change ze 3 * lam * -1 + ze 3 * (ze 3 * lam * -1) + ze 3 ^ 2 * (ze 3 * lam * 2) = 3 * lam * 1
    linear_combination (-lam) * h + (2 * lam) * h'
  · change ze 3 * lam * -1 + ze 3 ^ 2 * (ze 3 * lam * -1) + ze 3 * (ze 3 * lam * 2) = 3 * lam * ze 3 ^ 2
    linear_combination (-lam) * h + (-lam) * h'

/-- **Section 13.2**, the formulas. -/
theorem A2_formulas {M0 M1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℂ)} (hM : IsPencil (fD 3) (θD 3) 1 M0 M1) :
    (∀ v, ∃! x, x ∈ V3 ∧ zw x = v) ∧
    (∀ x ∈ V3, zw x 0 * zw x 1 = 3 / 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ∧ zw x 0 ^ 3 + zw x 1 ^ 3 = 27 * (x 0 * x 1 * x 2) ∧ TA x ∈ V3 ∧
      zw (TA x) = ![zw x 0 ^ 4 + 3 * zw x 0 * zw x 1 ^ 3, zw x 1 ^ 4 + 3 * zw x 1 * zw x 0 ^ 3] ∧ zw (TA x) = Theta (fD 3) (θD 3) 1 3 M0 M1 1 (zw x)) ∧
    -- the reflections and the Coxeter element as permutations of the coordinates
    (∀ x, zw (pact (Equiv.swap 1 2) x) = mat (sD 3 0) *ᵥ zw x ∧ zw (pact (Equiv.swap 0 2) x) = mat (sD 3 1) *ᵥ zw x ∧ zw (pact (Equiv.swap 0 1) x) = mat (sD 3 2) *ᵥ zw x) ∧
    (∃ c : Equiv.Perm (Fin 3), c 0 = 2 ∧ c 2 = 1 ∧ c 1 = 0 ∧ ∀ x, zw (pact c x) = mat (cD 3) *ᵥ zw x) ∧
    (∀ σ : Equiv.Perm (Fin 3), ∃ g : Dih 3, ∀ x, zw (pact σ x) = mat g *ᵥ zw x) ∧ ∀ g : Dih 3, ∃ σ : Equiv.Perm (Fin 3), ∀ x, zw (pact σ x) = mat g *ᵥ zw x := by
  have hT : ∀ x ∈ V3, TA x ∈ V3 ∧ zw (TA x) = ![zw x 0 ^ 4 + 3 * zw x 0 * zw x 1 ^ 3, zw x 1 ^ 4 + 3 * zw x 1 * zw x 0 ^ 3] := fun x hx => by
    have h2 := v3 x hx
    obtain ⟨h4, h5, h6⟩ := algT (ze 3) (x 0) (x 1) (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) (x 0 * x 1 * x 2) ze_sq (by rw [h2]) (by rw [h2])
    rw [← h2] at h4 h5 h6
    refine ⟨h6, ?_⟩
    funext i; fin_cases i
    · exact h4
    · refine h5.trans ?_
      change _ = (x 0 + ze 3 ^ 2 * x 1 + ze 3 * x 2) ^ 4 + 3 * (x 0 + ze 3 ^ 2 * x 1 + ze 3 * x 2) * (x 0 + ze 3 * x 1 + ze 3 ^ 2 * x 2) ^ 3
      ring
  refine ⟨fun v => ⟨xc v, ⟨(zw_xc v).2, (zw_xc v).1⟩, fun y hy => by rw [← hy.2, xc_zw hy.1]⟩, fun x hx => ?_, fun x => ⟨act_s0 x, act_s1 x, act_s2 x⟩,
    ⟨Equiv.swap 0 2 * Equiv.swap 1 2, by decide, by decide, by decide, fun x => ?_⟩, dih_of, perm_of⟩
  · have h2 := v3 x hx
    have h1 := alg (ze 3) (x 0) (x 1) ze_sq
    rw [← h2] at h1
    refine ⟨h1.1, h1.2, (hT x hx).1, (hT x hx).2, ?_⟩
    rw [(hT x hx).2, v2 (zw x), (example_Theta hM).2.1]
    funext i; fin_cases i <;> simp <;> ring
  · rw [pact_mul, act_s1, act_s0, ← ComplexParking.mat_mulVec, ← ss 1]; rfl

/-- **Section 13.2**, the table and the sentences after it. -/
theorem A2_table {M0 M1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℂ)} (hM : IsPencil (fD 3) (θD 3) 1 M0 M1) :
    {x | x ∈ V3 ∧ TA x = x} = orb 0 ∪ orb P1 ∪ (orb Q0 ∪ orb Q1 ∪ orb Q2) ∧ {x | x ∈ V3 ∧ TA x = x}.ncard = 16 ∧ (16 : ℕ) = (3 + 1) ^ 2 ∧
    (orb 0).ncard = 1 ∧ (orb P1).ncard = 6 ∧ (orb Q0).ncard = 3 ∧ (orb Q1).ncard = 3 ∧ (orb Q2).ncard = 3 ∧
    -- the labels of Example 6.7 at the points
    LabAt (fD 3) 1 3 (cD 3) vv 0 (Pm (fD 3) (zw 0)) ![cD 3, 1] (zw 0) ∧ LabAt (fD 3) 1 3 (cD 3) vv 0 (Pm (fD 3) (zw P1)) ![1, cD 3] (zw P1) ∧
    LabAt (fD 3) 1 3 (cD 3) vv 0 (Pm (fD 3) (zw Q0)) ![sD 3 0, sD 3 2] (zw Q0) ∧ LabAt (fD 3) 1 3 (cD 3) vv 0 (Pm (fD 3) (zw Q1)) ![sD 3 1, sD 3 0] (zw Q1) ∧
    LabAt (fD 3) 1 3 (cD 3) vv 0 (Pm (fD 3) (zw Q2)) ![sD 3 2, sD 3 1] (zw Q2) ∧
    -- the last three orbits
    orb Q0 ∪ orb Q1 ∪ orb Q2 = {x | ∃ (j : Fin 3) (σ : Equiv.Perm (Fin 3)), x = (ze 3 ^ (j : ℕ) * lam) • pact σ ![2, -1, -1]} ∧ (orb Q0 ∪ orb Q1 ∪ orb Q2).ncard = 9 ∧
    (fun x => ze 3 • x) '' orb Q0 = orb Q2 ∧ (fun x => ze 3 • x) '' orb Q2 = orb Q1 ∧ (fun x => ze 3 • x) '' orb Q1 = orb Q0 := by
  have h0V : (0 : Fin 3 → ℂ) ∈ V3 := by simp [V3]
  have hPV : P1 ∈ V3 := by change (1 / 3 : ℂ) * 1 + 1 / 3 * ze 3 ^ 2 + 1 / 3 * ze 3 = 0; linear_combination (1 / 3 : ℂ) * ze_sq
  have hQ0V : Q0 ∈ V3 := by change lam * 2 + lam * -1 + lam * -1 = 0; ring
  have hQ1V : Q1 ∈ V3 := by change ze 3 ^ 2 * lam * -1 + ze 3 ^ 2 * lam * 2 + ze 3 ^ 2 * lam * -1 = 0; ring
  have hQ2V : Q2 ∈ V3 := by change ze 3 * lam * -1 + ze 3 * lam * -1 + ze 3 * lam * 2 = 0; ring
  have hfix : ∀ x ∈ V3, (TA x = x ↔ Theta (fD 3) (θD 3) 1 3 M0 M1 1 (zw x) = zw x) := fun x hx => by
    have h := ((A2_formulas hM).2.1 x hx).2.2
    rw [← h.2.2]
    exact ⟨fun e => by rw [e], fun e => zw_inj h.1 hx e⟩
  have hpts := (StrongParking.proposition_points (K := 0) h3 hM).2.2.1
  have hz0 : (![0, 0] : Fin 2 → ℂ) = 0 := by funext i; fin_cases i <;> rfl
  have R0 : Row 3 1 (PLP8.one 1 0 (cD 3)) (zw 0) := by rw [zw_0, ← hz0]; exact Row.r1
  have R1 : Row 3 1 (PLP8.one 1 1 (cD 3)) (zw P1) := by rw [zw_P1]; exact row2
  have R2 : Row 3 1 (PLP8.two 1 0 1 (sD 3 0) (sD 3 (0 - 1))) (zw Q0) := by rw [zw_Q0]; exact row3 0
  have R3 : Row 3 1 (PLP8.two 1 0 1 (sD 3 1) (sD 3 (1 - 1))) (zw Q1) := by rw [zw_Q1]; exact row3 1
  have R4 : Row 3 1 (PLP8.two 1 0 1 (sD 3 2) (sD 3 (2 - 1))) (zw Q2) := by rw [zw_Q2]; exact row3 2
  have back : ∀ {p : Fin 3 → ℂ} {v}, p ∈ V3 → Row 3 1 v (zw p) → ∀ x ∈ orb p, x ∈ V3 ∧ TA x = x := by
    rintro p v hp hv x hx
    have hxV := orb_V3 hp hx
    refine ⟨hxV, (hfix x hxV).mpr ?_⟩
    have h1 : zw x ∈ zw '' orb p := ⟨x, hx, rfl⟩
    rw [orb_image] at h1
    obtain ⟨u, hu⟩ := h1
    have h2 : zw x ∈ {x | ∃ (v : _) (p : _) (u : Dih 3), Row 3 (0 + 1) v p ∧ x = mat u *ᵥ p} := ⟨v, zw p, u, hv, hu.symm⟩
    rw [← hpts] at h2; exact h2
  have forth : ∀ {p x : Fin 3 → ℂ} {u : Dih 3}, p ∈ V3 → x ∈ V3 → zw x = mat u *ᵥ zw p → x ∈ orb p := by
    intro p x u hp hx h
    have h1 : zw x ∈ zw '' orb p := by rw [orb_image]; exact ⟨u, h.symm⟩
    obtain ⟨y, hy, hyx⟩ := h1
    rw [← zw_inj (orb_V3 hp hy) hx hyx]; exact hy
  have hset : {x | x ∈ V3 ∧ TA x = x} = orb 0 ∪ orb P1 ∪ (orb Q0 ∪ orb Q1 ∪ orb Q2) := by
    ext x; constructor
    · rintro ⟨hx, hTx⟩
      have h1 : zw x ∈ {x | Theta (fD 3) (θD 3) 1 3 M0 M1 (0 + 1) x = x} := (hfix x hx).mp hTx
      rw [hpts] at h1
      obtain ⟨v, p, u, hv, hxp⟩ := h1
      have hv' := hv
      cases hv' with
      | r1 => exact Or.inl (Or.inl (forth h0V hx (by rw [hxp, zw_0, hz0])))
      | r2 j h1 h2 =>
        obtain rfl : j = 1 := le_antisymm h2 h1
        rw [Row.uniq h3 hv R1 rfl] at hxp
        exact Or.inl (Or.inr (forth hPV hx hxp))
      | r3 j l h1 h2 =>
        obtain rfl : j = 1 := le_antisymm h2 h1
        rw [Row.uniq h3 hv (row3 l) rfl] at hxp
        rcases sD_mod l with h | h | h <;> rw [sD_eq_iff] at h <;> rw [h] at hxp
        · rw [← zw_Q0] at hxp; exact Or.inr (Or.inl (Or.inl (forth hQ0V hx hxp)))
        · rw [← zw_Q1] at hxp; exact Or.inr (Or.inl (Or.inr (forth hQ1V hx hxp)))
        · rw [← zw_Q2] at hxp; exact Or.inr (Or.inr (forth hQ2V hx hxp))
      | r4 i j l h1 h2 h3 => omega
    · rintro ((h | h) | ((h | h) | h))
      exacts [back h0V R0 x h, back hPV R1 x h, back hQ0V R2 x h, back hQ1V R3 x h, back hQ2V R4 x h]
  have h16 : {x | x ∈ V3 ∧ TA x = x}.ncard = 16 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h16, -⟩ := example_Theta hM
    rw [← h16, ← Set.InjOn.ncard_image (s := {x | x ∈ V3 ∧ TA x = x}) (f := zw) (zw_inj.mono fun x hx => hx.1)]
    congr 1; ext v; constructor
    · rintro ⟨x, ⟨hx, hTx⟩, rfl⟩; exact (hfix x hx).mp hTx
    · intro hv
      refine ⟨xc v, ⟨(zw_xc v).2, (hfix _ (zw_xc v).2).mpr ?_⟩, (zw_xc v).1⟩
      rw [(zw_xc v).1]; exact hv
  have c0 : (orb 0).ncard = 1 := by
    rw [orb_card h0V, table_sizes h3 one_ne_zero R0, show PLP8.one 1 0 (cD 3) 0 = cD 3 from one_at (k := 1) 0 rfl, ite_eq_left rfl]
  have c1 : (orb P1).ncard = 6 := by
    rw [orb_card hPV, table_sizes h3 one_ne_zero R1, show PLP8.one 1 1 (cD 3) 0 = 1 from one_off (k := 1) 0 (by norm_num), ite_eq_right (fun h => c_ne_one h3 h.symm), ite_eq_left rfl]
  have cs : ∀ {p : Fin 3 → ℂ} (l : ℤ), p ∈ V3 → Row 3 1 (PLP8.two 1 0 1 (sD 3 l) (sD 3 (l - 1))) (zw p) → (orb p).ncard = 3 := fun l hp H => by
    rw [orb_card hp, table_sizes h3 one_ne_zero H, show PLP8.two 1 0 1 (sD 3 l) (sD 3 (l - 1)) 0 = sD 3 l from two_fst (k := 1) 0 rfl, ite_eq_right (s_ne_c _), ite_eq_right (s_ne_one _)]
  have c2 := cs 0 hQ0V R2
  have c3 := cs 1 hQ1V R3
  have c4 := cs 2 hQ2V R4
  have h9 : (orb Q0 ∪ orb Q1 ∪ orb Q2).ncard = 9 := by
    have e1 := Set.ncard_union_le (orb Q0 ∪ orb Q1) (orb Q2)
    have e2 := Set.ncard_union_le (orb Q0) (orb Q1)
    have e3 := Set.ncard_union_le (orb 0 ∪ orb P1) (orb Q0 ∪ orb Q1 ∪ orb Q2)
    have e4 := Set.ncard_union_le (orb 0) (orb P1)
    rw [← hset, h16] at e3
    omega
  have s1 : pact (Equiv.swap 0 1) ![2, -1, -1] = ![-1, 2, -1] := by funext i; fin_cases i <;> simp [pact, Equiv.swap_apply_of_ne_of_ne]
  have s2 : pact (Equiv.swap 0 2) ![2, -1, -1] = ![-1, -1, 2] := by funext i; fin_cases i <;> simp [pact, Equiv.swap_apply_of_ne_of_ne]
  have o1 : ∀ a : ℂ, orb (a • ![-1, 2, -1]) = orb (a • ![2, -1, -1]) := fun a => by rw [← s1]; exact orb_pact _ (a • ![2, -1, -1])
  have o2 : ∀ a : ℂ, orb (a • ![-1, -1, 2]) = orb (a • ![2, -1, -1]) := fun a => by rw [← s2]; exact orb_pact _ (a • ![2, -1, -1])
  have hz := ze3
  have sm : (sD 3 (0 - 1) : Dih 3) = sD 3 2 := by
    rw [sD_eq_iff, show (2 : ℤ) = (0 - 1) + ((3 : ℕ) : ℤ) by norm_num, zpow_add₀ (ze_ne 3), zpow_natCast, hz, mul_one]
  refine ⟨hset, h16, by norm_num, c0, c1, c2, c3, c4, ?_, ?_, ?_, ?_, ?_, ?_, h9, ?_, ?_, ?_⟩
  · have : Pm (fD 3) (zw 0) = ![0, 0] := by rw [zw_0, ← hz0, Pm_eq]; simp
    rw [this, zw_0]; exact lab0
  · have : Pm (fD 3) (zw P1) = ![0, -1] := by rw [zw_P1, Pm_eq]; simp
    rw [this, zw_P1]; exact lab1
  · rw [zw_Q0, Pm_row3, ← sm]; exact lab2 0
  · rw [zw_Q1, Pm_row3]; exact lab2 1
  · rw [zw_Q2, Pm_row3]; exact lab2 2
  · ext x; constructor
    · rintro ((⟨σ, rfl⟩ | h) | h)
      · exact ⟨0, σ, congrArg (fun a : ℂ => a • pact σ ![2, -1, -1]) (show lam = ze 3 ^ 0 * lam by rw [pow_zero, one_mul])⟩
      · rw [Q1, o1] at h; obtain ⟨σ, rfl⟩ := h; exact ⟨2, σ, rfl⟩
      · rw [Q2, o2] at h; obtain ⟨σ, rfl⟩ := h; exact ⟨1, σ, congrArg (fun a : ℂ => a • pact σ ![2, -1, -1]) (show ze 3 * lam = ze 3 ^ 1 * lam by rw [pow_one])⟩
    · rintro ⟨j, σ, rfl⟩
      fin_cases j
      · exact Or.inl (Or.inl ⟨σ, congrArg (fun a : ℂ => a • pact σ ![2, -1, -1]) (show lam = ze 3 ^ 0 * lam by rw [pow_zero, one_mul])⟩)
      · refine Or.inr ?_; rw [Q2, o2]; exact ⟨σ, congrArg (fun a : ℂ => a • pact σ ![2, -1, -1]) (show ze 3 * lam = ze 3 ^ 1 * lam by rw [pow_one])⟩
      · refine Or.inl (Or.inr ?_); rw [Q1, o1]; exact ⟨σ, rfl⟩
  · rw [orb_smul, Q0, Q2, o2, smul_smul]
  · rw [orb_smul, Q2, Q1, o1, smul_smul, o2]; congr 2; ring
  · rw [orb_smul, Q1, Q0, smul_smul, o1]; congr 2; linear_combination lam * hz

end StrongParking.TextClaims
