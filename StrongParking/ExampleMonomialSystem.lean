/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Strong.MonomialGroups

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Example 12.7: the printed map is a system that is not reduced

* `example_monomial` : all sentences of Example 12.7 on the map T together, for G(d,1,n) and for G(d,d,n).
* `monomial_map` : the same for one group of monomial matrices and each N, q with N ≥ 2, 2 ≤ q ≤ n and N not a divisor of q.

=== NOTATION
The numbers of statements are the numbers of the paper "The Strong Parking Conjecture for reflection groups". `Mon d e n` is the group of the monomial n x n matrices whose entries that are not 0 are d-th roots of unity with a product t, t^e = 1.
So `Mon d d n` = G(d,1,n) and `Mon d 1 n` = G(d,d,n). `famT n d N q` is the printed map T.

=== HAND PROOF
Homogeneous: each coordinate is a product of a form of degree (N-1)d + 1 and a form of degree d (`famT_hom`). Equivariant: a matrix of the group takes x to the vector with the coordinates a_j x_σ(j), a_j^d = 1. The sum of the x_i^d does not change, x_j^d becomes x_σ(j)^d,
and a_j^((N-1)d+1) = a_j. So T_j(gx) = a_j T_σ(j)(x) (`famT_equiv`).
Only the zero 0: let m > 0 coordinates of a zero be different from 0. The sum over these coordinates of q(N-1)x_j^d = N S, S = Σ x_i^d, gives q(N-1) = mN, and N would divide q (`famT_zero`). N does not divide q: if N > 2, then N > q = 2; if N = 2, then q = 3.
Not reduced: for q s^(Nd) = 1 the point with q coordinates s and the others 0 is fixed, and dT(x)u = u for u = (1, -1, 0, ..., 0), as printed (`famT_mult`). q ≤ n, because n ≥ 3.
The degree: kh = Nd for h = nd, N = kn, and for h = (n-1)d, N = k(n-1).

=== FIDELITY
Fidelity (verdict of a reader who did not write the file): `example_monomial` STRONGER than the claim of the example: both families, both values of q, and d = 1 too. One sentence of the printed proof is not in the statement: the explicit fixed
point s(1, ..., 1, 0, ..., 0) and the vector (1, -1, 0, ..., 0) are not named; the theorem says only that such a point and such a vector exist.

The printed text:
\begin{example}\label{strong:nr:monomial}
Let $n \ge 3$ and $k \ge 1$. Let $W = G(d,1,n)$ with $d \ge 2$ and $N = kn$, or $W = G(d,d,n)$ with $d \ge 2$ and $N = k(n-1)$. Then $kh = Nd$. Let $q = 2$, or $q = 3$ if $N = 2$. The map $T$ with the coordinates
\[ T_j(x) = x_j^{(N-1)d+1}\Bigl(N\sum_{i=1}^n x_i^d - q(N-1)x_j^d\Bigr) \]
is a system of degree $kh+1$ that is not reduced. Indeed, $T$ is equivariant. Let $T(x) = 0$, and let $m$ of the coordinates be different from $0$. For these, $q(N-1)x_j^d = N\sum_i x_i^d$. If $m > 0$, then the sum over them gives $q(N-1) = mN$ (the sum $\sum_i x_i^d$ is not $0$, because some $x_j$ is not $0$). This is impossible, because $N$ does not divide $q$. Now let $qs^{Nd} = 1$. The point $x = s(1, \ldots, 1, 0, \ldots, 0)$ with $q$ coordinates $s$ is fixed, and $dT(x)$ has the eigenvalue $1$ on $u = (1,-1,0,\ldots,0)$: the derivative of $\sum_i x_i^d$ in the direction $u$ is $0$, and the first coordinate of $dT(x)u$ is $s^{Nd}\bigl(((N-1)d+1)q - dq(N-1)\bigr) = qs^{Nd} = 1$. For $d = 2$ these are the groups of the types $B_n$ and $D_n$. For $G(d,d,3)$ and $k = 1$ we have $N = 2$, $q = 3$ and $T_j = x_j^{d+1}(2\sum_i x_i^d - 3x_j^d)$.
\end{example}

The Lean statement in words:
* example_monomial : let n ≥ 3, k ≥ 1, d ≥ 1. Let W = G(d,1,n), h = nd, N = kn, or W = G(d,d,n), h = (n-1)d, N = k(n-1). Let q = 2 if N ≠ 2, and q = 3 if N = 2. Then kh = Nd; T has the printed values; each T_j is homogeneous of degree kh + 1; T(gx) = gT(x) for each g in W;
  0 is the only zero of T; so T is a system of degree kh + 1; T has a fixed point x and a vector u ≠ 0 with dT(x)u = u; T is not a reduced system.
Differences: d = 1 is allowed; that h is the Coxeter number of W is not stated, h is the printed value; the fixed point and u are stated to exist, their printed form is in the hand proof and in the proof of `famT_mult`; the names B_n and D_n (d = 2) and the
formula for G(d,d,3) with k = 1 are special cases and are not stated separately.
No published theorem is a hypothesis.
-/

open MvPolynomial Matrix NONREAL

namespace StrongParking.ExampleMonomial

open ComplexParking (mat VT)

open PARKDEGEN (IsSystem RedSys EqMaps)

variable {n : ℕ}

/-- the sentences of Example 12.7 on the map `T`, for one group -/
theorem monomial_map (d e : ℕ) [NeZero d] {N q : ℕ} (hN : 2 ≤ N) (hq : 2 ≤ q) (hqn : q ≤ n) (hNq : ¬ N ∣ q) :
    (∀ x j, eval x (famT n d N q j) = x j ^ ((N - 1) * d + 1) * ((N : ℂ) * ∑ i, x i ^ d - (q : ℂ) * ((N : ℂ) - 1) * x j ^ d)) ∧
    (∀ j, (famT n d N q j).IsHomogeneous (N * d + 1)) ∧
    (∀ (g : Mon d e n) (x : Fin n → ℂ), (fun j => eval (mat g *ᵥ x) (famT n d N q j)) = mat g *ᵥ fun j => eval x (famT n d N q j)) ∧
    (∀ x : Fin n → ℂ, (∀ j, eval x (famT n d N q j) = 0) → x = 0) ∧
    IsSystem (Mon d e n) (N * d + 1) (famT n d N q) ∧
    (∃ x ∈ VT (famT n d N q), ∃ u : Fin n → ℂ, u ≠ 0 ∧ (Matrix.of fun i j => eval x (pderiv j (famT n d N q i))) *ᵥ u = u) ∧
    ∀ T : EqMaps (Mon d e n) (N * d + 1), T.1 = famT n d N q → T ∉ RedSys (Mon d e n) (N * d + 1) := by
  have h1 : ∀ j, (famT n d N q j).IsHomogeneous (N * d + 1) := famT_hom (by omega) q
  have h2 := famT_equiv (n := n) (d := d) (e := e) N q
  have h3 := famT_zero (n := n) (NeZero.ne d) hN hNq
  have h4 := famT_mult (n := n) (NeZero.ne d) hN hq hqn
  refine ⟨fun x j => famT_eval d N q j x, h1, h2, h3, ⟨⟨h1, h2⟩, h3⟩, h4, fun T hT h => ?_⟩
  obtain ⟨x, hx, u, hu, hu1⟩ := h4
  exact hu (h.2 x (by rw [hT]; exact hx) u (by rw [hT]; exact hu1))

/-- **Example 12.7**: the printed map `T` is a system of degree `kh + 1` that is not reduced, for `G(d,1,n)` with `h = nd`, `N = kn`, and for `G(d,d,n)` with `h = (n-1)d`, `N = k(n-1)`. -/
theorem example_monomial (n k d : ℕ) [NeZero d] (hn : 3 ≤ n) (hk : 1 ≤ k) (e h N q : ℕ) (hW : e = d ∧ h = n * d ∧ N = k * n ∨ e = 1 ∧ h = (n - 1) * d ∧ N = k * (n - 1))
    (hq : N ≠ 2 ∧ q = 2 ∨ N = 2 ∧ q = 3) :
    k * h = N * d ∧
    (∀ x j, eval x (famT n d N q j) = x j ^ ((N - 1) * d + 1) * ((N : ℂ) * ∑ i, x i ^ d - (q : ℂ) * ((N : ℂ) - 1) * x j ^ d)) ∧
    (∀ j, (famT n d N q j).IsHomogeneous (k * h + 1)) ∧
    (∀ (g : Mon d e n) (x : Fin n → ℂ), (fun j => eval (mat g *ᵥ x) (famT n d N q j)) = mat g *ᵥ fun j => eval x (famT n d N q j)) ∧
    (∀ x : Fin n → ℂ, (∀ j, eval x (famT n d N q j) = 0) → x = 0) ∧
    IsSystem (Mon d e n) (k * h + 1) (famT n d N q) ∧
    (∃ x ∈ VT (famT n d N q), ∃ u : Fin n → ℂ, u ≠ 0 ∧ (Matrix.of fun i j => eval x (pderiv j (famT n d N q i))) *ᵥ u = u) ∧
    ∀ T : EqMaps (Mon d e n) (k * h + 1), T.1 = famT n d N q → T ∉ RedSys (Mon d e n) (k * h + 1) := by
  have hN : 2 ≤ N := by
    rcases hW with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact (by omega : 2 ≤ n).trans (Nat.le_mul_of_pos_left _ hk)
    · exact (by omega : 2 ≤ n - 1).trans (Nat.le_mul_of_pos_left _ hk)
  have e1 : k * h = N * d := by rcases hW with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> rw [mul_assoc]
  have q2 : 2 ≤ q := by omega
  have qn : q ≤ n := by omega
  have nd : ¬ N ∣ q := by
    rcases hq with ⟨h, rfl⟩ | ⟨rfl, rfl⟩
    · intro h'; have := Nat.le_of_dvd (by norm_num) h'; omega
    · decide
  rw [e1]
  exact ⟨rfl, monomial_map d e hN q2 qn nd⟩

end StrongParking.ExampleMonomial
