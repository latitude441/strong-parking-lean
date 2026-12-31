/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.ExampleS3Sheets

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Examples 6.7 and 8.2: the labels of the five points of S_3 and the rotation

* `example_labels` : Example 6.7.
* `example_rotation` : Example 8.2.

=== NOTATION
The numbers of statements and formulas are the numbers of the paper "The Strong Parking Conjecture for reflection groups".
W = S_3 is the group `Dih 3` of the matrices diag(a, b) and antidiag(b, a) with a b = 1 and a^3 = 1, on C^2 with the coordinates (z, w).
ζ = `ze 3` = e^(2πi/3), h = 3, f_1 = z w, f_2 = -(z^3 + w^3) (`fD 3`), ξ_1 = -(w^2, z^2), ξ_2 = (z, w)/3 (`θD 3`), π = (f_1, f_2) (`Pm`),
e_2 = `en 1`. c = `cD 3`, s_l = `sD 3 l`. In Lean the index of the last coordinate is 1, so s_1 and s_2 are `s 0` and `s 1`.
v = `vv` = (e^(-πi/3), 0). A label (v_0; v_1) for k = 1 is a function on `Fin 2`. The variable w of a sheet stands for t = e^w, and Δ_0 is the
strip 0 < Im w < 2π. `rr w` is the principal square root of 1 - e^(-w), and `sm w` = e^(w/2) + `rr w` e^(w/2) is √t + √(t-1).

=== HAND PROOF (the computation of the example; completed from the Lean proof, after it)
Example 6.7. c v = ζ^(-1) v, and π(v) = (0, -e^(-πi)) = e_2. s_l s_(l-1)(z, w) = s_l(ζ^(1-l) w, ζ^(l-1) z) = (ζ^(-1) z, ζ w), so c = s_l s_(l-1).
By Lemma 6.1 the function x_s is determined by the lift condition and by the growth t^(1/3) v for t -> ∞. So it is sufficient to give one function with these properties for each s.
(a) s = 0. x_0 = t^(1/3) v = e^(w/3) v lies over (0, t). It has no jump on the cut 0 < R < 1. So v_1 = 1, v_0 = c, and x_0 -> 0 for t -> 0.
(b) s = (0, -1). x_s = (t - 1)^(1/3) v lies over (0, t - 1), with the argument of t - 1 in (0, 2π) on Δ_0. In Lean x_s = e^(w/3) (1 - e^(-w))^(1/3) v
with the principal power, and λ(w) = w + log(1 - e^(-w)) is the logarithm of t - 1 with 0 < Im λ < 2π. On the cut the
principal argument of 1 - e^(-w) jumps by 2π, so x_s jumps by a cube root of unity, and this is the operation of c. So v_1 = c and v_0 = 1. For t -> 0 in Δ_0 the
argument of t - 1 tends to π. So x_s -> e^(πi/3) v = (1, 0).
(c) s = (4^(-2/3) ζ^l, -1/2). Let p = √t and q = √(t-1) be in the upper half plane, m = (p + q)/2 and m' = (p - q)/2. Then m m' = 1/4 and
m^2 + m'^2 = (2t - 1)/2 = t - 1/2. Let z = e^(-πi/3) m^(2/3) and w = 4^(-2/3) ζ^l / z. Then z^3 = -m^2, w^3 = (1/16)/z^3 = -m'^2, so
-(z^3 + w^3) = t - 1/2, and (z, w) lies over s + t e_2. For t -> ∞ m/√t -> 1, so x_s is asymptotic to t^(1/3) v. On the cut √(t-1) goes to
its negative, that is, m and m' change places. So z goes to 4^(-2/3)/z, and the two limits are (z_+, ζ^l z_-) and (z_-, ζ^l z_+) = s_l(z_+, ζ^l z_-).
At R = cos^2 a the limits of √t + √(t-1) are cos a + i sin a = e^(ia) for φ -> 0 and -cos a + i sin a = e^(i(π-a)) for φ -> 2π. With z_± = e^(-πi/3) (e^(ia)/2)^(2/3)
and the same with π - a, z_+ z_- = e^(-2πi/3) (e^(iπ)/4)^(2/3) = 4^(-2/3). So v_0^(-1) = s_l and v_1 = s_l c = s_(l-1). For t -> 0 p + q -> i, so
z -> e^(-πi/3) (i/2)^(2/3) = 4^(-1/3), and P_s = 4^(-1/3) (1, ζ^l). s_l fixes this point.

Example 8.2. ω_0 = e^(2πi/3) = ζ, and ζ * (a_1, a_2) = (ζ^2 a_1, ζ^3 a_2). So 0 and (0, -1) stay fixed, and 4^(-2/3) ζ^l goes to 4^(-2/3) ζ^(l+2). By Example 6.7
the label (s_l; s_(l-1)) goes to (s_(l+2); s_(l+1)). From s_a s_b = c^(a-b) and c s_l c^(-1) = s_(l+2) (modulo 3) b = c s_(l-1) c^(-1) = s_(l+1), and
b s_l b^(-1) = s_(l+2). So g has the same value. s_(l+1)(1, ζ^l) = (ζ^(-l-1) ζ^l, ζ^(l+1)) = (ζ^(-1), ζ^(l+1)), and ζ times it is (1, ζ^(l+2)).

=== FIDELITY
The printed text:
\begin{example}\label{spine:ex:labels}
Let $W = S_3$ and $k = 1$ as in Example~\ref{spine:ex:Theta}. Take $c(z,w) = (\zeta^{-1}z, \zeta w)$ and $v = (e^{-\pi i/3}, 0)$. Then \eqref{spine:eq:c} holds, and $c = s_ls_{l-1}$ for every $l$. The five points $s$ have the following labels.

For $s = 0$ the only root is $0$. So $\lab(s) = (c;1)$, $x_0 = t^{1/3}v$ and $P_0 = 0$.

For $s = (0,-1)$ the only root is $1$. So $\lab(s) = (1;c)$ and $x_s = (t-1)^{1/3}v$. In $\Delta_0$ the argument of $t-1$ tends to $\pi$ for $t \to 0$. So $P_s = e^{\pi i/3}v = (1,0)$.

Let $s = (4^{-2/3}\zeta^l, -\frac12)$ with $l \in \Z/3$. For $t \in \Delta_0$ take the square roots $\sqrt t$ and $\sqrt{t-1}$ in the upper half plane. Then their sum is in the upper half plane, and with the argument of the sum in $(0,\pi)$
\[ x_s = (z,\ 4^{-2/3}\zeta^l/z), \qquad z = e^{-\pi i/3}\Bigl(\frac{\sqrt t + \sqrt{t-1}}2\Bigr)^{2/3} . \]
For $R < 1$ write $\sqrt R = \cos a$ with $0 < a < \frac\pi2$. Then $\sqrt t + \sqrt{t-1}$ tends to $e^{ia}$ for $\varphi \to 0$ and to $e^{i(\pi-a)}$ for $\varphi \to 2\pi$. So $z$ tends to two numbers $z_+$ and $z_-$ with $z_+z_- = 4^{-2/3}$, and $x_s$ tends to $(z_+, \zeta^lz_-)$ and to $(z_-, \zeta^lz_+) = s_l(z_+, \zeta^lz_-)$. By \eqref{spine:eq:labcirc} the second limit is $v_0^{-1}$ times the first one. So $v_0 = s_l$ and $\lab(s) = (s_l; s_{l-1})$. For $t \to 0$ we get $a \to \frac\pi2$ and $P_s = 4^{-1/3}(1,\zeta^l)$, a point on the mirror of $s_l$.
\end{example}

\begin{example}\label{spine:ex:rotation}
Let $W = S_3$ and $k = 1$ as in Example~\ref{spine:ex:labels}. So $\omega_0 = \zeta$ and $\omega_0 * (a_1,a_2) = (\zeta^2a_1, a_2)$ for $(a_1,a_2) \in \C^2$. The points $0$ and $(0,-1)$ stay fixed, and the label $(s_l;s_{l-1})$ goes to $(s_{l+2};s_{l+1})$. This is $g$: from $cs_lc^{-1} = s_{l+2}$ we get $b = cs_{l-1}c^{-1} = s_{l+1}$ and $bs_lb^{-1} = s_{l+2}$. On the points, $\omega_0bP_s = \zeta\,s_{l+1}\bigl(4^{-1/3}(1,\zeta^l)\bigr) = 4^{-1/3}(1,\zeta^{l+2}) = P_{\omega_0 * s}$.
\end{example}

The Lean statements in words:
* example_labels : the formula of c, v = (e^(-πi/3), 0), c v = ζ^(-1) v, π(v) = e_2, c = s_l s_(l-1) for each integer l. For s = 0: 0 is the only root;
  e^(w/3) v is the function x_0; (L, P) is the label and the point P_s if and only if L = (c; 1) and P = 0. For s = (0, -1): 1 is the only root; the
  function x_s is e^(λ/3) v on Δ_0, where e^λ = t - 1, 0 < Im λ < 2π, and Im λ -> π for t -> 0; e^(πi/3) v = (1, 0); the label is (1; c) and P_s = (1, 0). For each
  integer l and s = (4^(-2/3) ζ^l, -1/2): there is a function x_s; at each point of Δ_0 there are square roots p of t and q of t - 1 in the upper half plane, for each such
  pair p + q is in the upper half plane and x_s = (z, 4^(-2/3) ζ^l / z) with z = e^(-πi/3) ((p+q)/2)^(2/3); for 0 < a < π/2 the limits of √t + √(t-1) at
  R = cos^2 a are e^(ia) and e^(i(π-a)); there are z_+, z_- with z_+ z_- = 4^(-2/3), and x_s tends to (z_+, ζ^l z_-) and to (z_-, ζ^l z_+), and the second limit is
  s_l and s_l^(-1) times the first; the label is (s_l; s_(l-1)), P_s = 4^(-1/3) (1, ζ^l), and s_l fixes P_s.
* example_rotation : ω_0 = ζ; the formula of ω_0 * (a_1, a_2); 0 and (0, -1) stay fixed; for each of the five points s, if L is the label of s, g(L) is
  the label of ω_0 * s; for each integer l the point with the label (s_l; s_(l-1)) goes to the point with the label (s_(l+2); s_(l+1)); this is g(s_l; s_(l-1));
  c s_l c^(-1) = s_(l+2), c s_(l-1) c^(-1) = s_(l+1), s_(l+1) s_l s_(l+1)^(-1) = s_(l+2); ω_0 s_(l+1) 4^(-1/3) (1, ζ^l) = 4^(-1/3) (1, ζ^(l+2)), and this is P of ω_0 * s.

Differences between the Lean statements and the printed text:
- A function on Δ_0 is a function of w with t = e^w, and Δ_0 is the strip 0 < Im w < 2π. R -> 0, φ in (0, 2π) is Re w -> -∞ in this strip.
- (p+q)/2 to the power 2/3 is the principal power. In the upper half plane this is the power with the argument in (0, π).
- The index l is an integer, not a residue modulo 3.
- "the only root is 0" is stated as: t is a root if and only if t = 0.

No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.

=== STATEMENTS
* example_labels : Example 6.7. The pencil M_0, M_1 of the hypothesis exists by `example_U`.
  Reader verdict: SAME as the printed example
* example_rotation : Example 8.2. The point P of the rotated point exists by `example_labels`.
  Reader verdict: SAME as the printed example
-/

open MvPolynomial Module Matrix Topology Filter

namespace StrongParking.ExampleS3

open ComplexParking ComplexParking.Printed ComplexParking.PLP8 NCL.Dat

/-! ## The printed form of the lift for `s = (4^(-2/3) ζ^l, -1/2)` -/
/-- `√t + √(t-1)` for `t = e^w` -/
noncomputable def sm (w : ℂ) : ℂ := Complex.exp (w / 2) + rr w * Complex.exp (w / 2)

theorem half_sq (w : ℂ) : Complex.exp (w / 2) ^ 2 = Complex.exp w := by rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem q_sq (w : ℂ) : (rr w * Complex.exp (w / 2)) ^ 2 = Complex.exp w - 1 := by
  have h2 : Complex.exp w * Complex.exp (-w) = 1 := by rw [← Complex.exp_add]; simp
  rw [mul_pow, rr_sq, half_sq]; linear_combination -h2

theorem p_im {w : ℂ} (h1 : 0 < w.im) (h2 : w.im < 2 * Real.pi) : 0 < (Complex.exp (w / 2)).im := by
  have : (w / 2).im = w.im / 2 := by rw [show w / 2 = ((1 / 2 : ℝ) : ℂ) * w by push_cast; ring, Complex.im_ofReal_mul]; ring
  rw [Complex.exp_im, this]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

/-- both the second square root and the sum are in the upper half plane -/
theorem q_im {w : ℂ} (h1 : 0 < w.im) (h2 : w.im < 2 * Real.pi) : 0 < (rr w * Complex.exp (w / 2)).im ∧ 0 < (sm w).im := by
  set E := Complex.exp (w / 2) with hE
  have hEi : 0 < E.im := p_im h1 h2
  have hr : 0 ≤ (rr w).re := half_re _
  set S := sm w with hS
  have hSd : S = E * (1 + rr w) := by rw [hS, sm]; ring
  have hT : S * (E * (1 - rr w)) = 1 := by
    rw [hSd]; have := q_sq w; have h3 := half_sq w; linear_combination h3 - this
  have hS0 : S ≠ 0 := fun h => by rw [h, zero_mul] at hT; exact zero_ne_one hT
  have hn : 0 < Complex.normSq S := Complex.normSq_pos.mpr hS0
  have hi : E * (1 - rr w) = S⁻¹ := eq_inv_of_mul_eq_one_right hT
  have e1 : 2 * E.im = S.im - S.im / Complex.normSq S := by
    have : 2 * E = S + S⁻¹ := by rw [← hi, hSd]; ring
    have := congrArg Complex.im this
    rw [Complex.add_im, Complex.inv_im] at this
    simp at this; rw [this]; ring
  have e2 : 2 * (rr w * E).im = S.im + S.im / Complex.normSq S := by
    have : 2 * (rr w * E) = S - S⁻¹ := by rw [← hi, hSd]; ring
    have := congrArg Complex.im this
    rw [Complex.sub_im, Complex.inv_im] at this
    simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero] at this ⊢; rw [this]; ring
  have h3 : 1 ≤ Complex.normSq S := by
    have h4 : Complex.normSq S * Complex.normSq (E * (1 - rr w)) = 1 := by rw [← Complex.normSq_mul, hT, map_one]
    have h5 : Complex.normSq (E * (1 - rr w)) ≤ Complex.normSq S := by
      rw [hSd, Complex.normSq_mul, Complex.normSq_mul]
      refine mul_le_mul_of_nonneg_left ?_ (Complex.normSq_nonneg _)
      rw [Complex.normSq_apply, Complex.normSq_apply]; simp; nlinarith
    nlinarith [Complex.normSq_nonneg (E * (1 - rr w))]
  have hSi : 0 < S.im := by
    by_contra h
    have h : S.im ≤ 0 := not_lt.mp h
    have h6 : S.im ≤ S.im / Complex.normSq S := by rw [le_div_iff₀ hn]; nlinarith
    linarith
  refine ⟨?_, hSi⟩
  have := div_pos hSi hn
  linarith

theorem sq_up {p q : ℂ} (h : p ^ 2 = q ^ 2) (hp : 0 < p.im) (hq : 0 < q.im) : p = q := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · exact h
  · rw [h, Complex.neg_im] at hp; linarith

theorem zf_sm {w : ℂ} (h1 : 0 < w.im) (h2 : w.im < 2 * Real.pi) : zf w (rr w) = cc * (sm w / 2) ^ (2 / 3 : ℂ) := by
  have hr : 0 < (1 + rr w).re := by linarith [one_rr_re w]
  have hX := half_ne hr
  have hSi : 0 < (sm w / 2).im := by
    rw [show sm w / 2 = ((1 / 2 : ℝ) : ℂ) * sm w by push_cast; ring, Complex.im_ofReal_mul]; linarith [(q_im h1 h2).2]
  have hS : sm w / 2 ≠ 0 := fun h => by rw [h] at hSi; simp at hSi
  have him : (w / 2).im = w.im / 2 := by rw [show w / 2 = ((1 / 2 : ℝ) : ℂ) * w by push_cast; ring, Complex.im_ofReal_mul]; ring
  have hex : Complex.exp (Complex.log (sm w / 2)) = Complex.exp (w / 2 + Complex.log ((1 + rr w) / 2)) := by
    rw [Complex.exp_log hS, Complex.exp_add, Complex.exp_log hX, sm]; ring
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hex
  have h3 := congrArg Complex.im hn
  rw [Complex.log_im, Complex.add_im, Complex.add_im, him, Complex.log_im, show (n * (2 * Real.pi * Complex.I) : ℂ) = ((n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.im_ofReal_mul, Complex.I_im] at h3
  have b1 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by
    rw [show (1 + rr w) / 2 = ((1 / 2 : ℝ) : ℂ) * (1 + rr w) by push_cast; ring, Complex.re_ofReal_mul]; linarith : 0 < ((1 + rr w) / 2).re)))
  have b2 : 0 ≤ Complex.arg (sm w / 2) := Complex.arg_nonneg_iff.mpr hSi.le
  have b3 := Complex.arg_le_pi (sm w / 2)
  have hn0 : n = 0 := by
    have hp := Real.pi_pos
    have l1 : (n : ℝ) < 1 := by by_contra h; have h := not_lt.mp h; nlinarith
    have l2 : (-1 : ℝ) < n := by by_contra h; have h := not_lt.mp h; nlinarith
    have l1' : n < 1 := by exact_mod_cast l1
    have l2' : -1 < n := by exact_mod_cast l2
    omega
  rw [hn0] at hn
  rw [zf, Complex.cpow_def_of_ne_zero hX, Complex.cpow_def_of_ne_zero hS, hn, mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-! ## The limits on the two sides of the cut -/
/-- the point `R = cos² a` on the cut -/
noncomputable def wa (a : ℝ) : ℂ := (Real.log (Real.cos a ^ 2) : ℝ)

section side
variable {a : ℝ} (h0 : 0 < a) (h1 : a < Real.pi / 2)
include h0 h1

theorem cos_a : 0 < Real.cos a ∧ 0 < Real.sin a ∧ Real.cos a < 1 := by
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  exact ⟨hc, hs, by nlinarith [Real.sin_sq_add_cos_sq a]⟩

theorem wa_re : (wa a).re < 0 := by
  obtain ⟨hc, -, hc1⟩ := cos_a h0 h1
  rw [wa, Complex.ofReal_re]; exact Real.log_neg (by positivity) (by nlinarith)

theorem wa_exp : Complex.exp (wa a) = (Real.cos a : ℂ) ^ 2 := by
  obtain ⟨hc, -, -⟩ := cos_a h0 h1
  rw [wa, ← Complex.ofReal_exp, Real.exp_log (by positivity)]; push_cast; ring

theorem wa_half : Complex.exp (wa a / 2) = Real.cos a := by
  obtain ⟨hc, -, -⟩ := cos_a h0 h1
  rw [wa, Real.log_pow, show (((2 : ℕ) * Real.log (Real.cos a) : ℝ) : ℂ) / 2 = (Real.log (Real.cos a) : ℂ) by push_cast; ring, ← Complex.ofReal_exp, Real.exp_log hc]

theorem wa_rho : (Complex.exp (-wa a) - 1) ^ (1 / 2 : ℂ) * Real.cos a = Real.sin a := by
  obtain ⟨hc, hs, -⟩ := cos_a h0 h1
  have hcc : (Real.cos a : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have h : ((Complex.exp (-wa a) - 1) ^ (1 / 2 : ℂ) * Real.cos a) ^ 2 = (Real.sin a : ℂ) ^ 2 := by
    rw [mul_pow, cpow_half_sq, Complex.exp_neg, wa_exp h0 h1, sub_mul, inv_mul_cancel₀ (pow_ne_zero 2 hcc)]
    have : (Real.sin a : ℂ) ^ 2 + (Real.cos a : ℂ) ^ 2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq a
    linear_combination -this
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · exact h
  · exfalso
    have h3 := congrArg Complex.re h
    rw [mul_comm, Complex.re_ofReal_mul, Complex.neg_re, Complex.ofReal_re] at h3
    have := mul_nonneg hc.le (half_re (Complex.exp (-wa a) - 1)); linarith

theorem c_rho {w : ℂ} (hw : Complex.exp (-w) = Complex.exp (-wa a)) : ContinuousAt (fun u : ℂ => (Complex.exp (-u) - 1) ^ (1 / 2 : ℂ)) w := by
  have c1 : ContinuousAt (fun u : ℂ => Complex.exp (-u) - 1) w := by fun_prop
  refine c1.cpow continuousAt_const ?_
  rw [hw]
  have hn := (cut_near (w := wa a) (j := 0) (by rw [wa, Complex.ofReal_im]; simp) (wa_re h0 h1)).self_of_nhds
  exact Or.inl hn.1

/-- the limit of `√t + √(t-1)` for `φ → 0` -/
theorem sm_low : Tendsto sm (𝓝[{u : ℂ | 0 < u.im ∧ u.im < 2 * Real.pi}] wa a) (𝓝 (Complex.exp (a * Complex.I))) := by
  have hc : ContinuousAt (fun u : ℂ => Complex.exp (u / 2) + Complex.I * (Complex.exp (-u) - 1) ^ (1 / 2 : ℂ) * Complex.exp (u / 2)) (wa a) := by
    have h3 : ContinuousAt (fun u : ℂ => Complex.exp (u / 2)) (wa a) := by fun_prop
    exact h3.add ((continuousAt_const.mul (c_rho h0 h1 rfl)).mul h3)
  have e : Complex.exp (wa a / 2) + Complex.I * (Complex.exp (-wa a) - 1) ^ (1 / 2 : ℂ) * Complex.exp (wa a / 2) = Complex.exp (a * Complex.I) := by
    rw [mul_assoc, wa_half h0 h1, wa_rho h0 h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have h := hc.tendsto; rw [e] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  have hn := cut_near (w := wa a) (j := 0) (by rw [wa, Complex.ofReal_im]; simp) (wa_re h0 h1)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hn, self_mem_nhdsWithin] with u hu hs
  have hs : 0 < u.im ∧ u.im < 2 * Real.pi := hs
  rw [sm, rr_above (hu.2.2.1 (by push_cast; linarith [hs.1])) hu.1]

/-- the limit of `√t + √(t-1)` for `φ → 2π` -/
theorem sm_high : Tendsto sm (𝓝[{u : ℂ | 0 < u.im ∧ u.im < 2 * Real.pi}] (wa a + 2 * Real.pi * Complex.I)) (𝓝 (Complex.exp ((Real.pi - a : ℝ) * Complex.I))) := by
  have hc : ContinuousAt (fun u : ℂ => Complex.exp (u / 2) + -(Complex.I * (Complex.exp (-u) - 1) ^ (1 / 2 : ℂ)) * Complex.exp (u / 2)) (wa a + 2 * Real.pi * Complex.I) := by
    have h3 : ContinuousAt (fun u : ℂ => Complex.exp (u / 2)) (wa a + 2 * Real.pi * Complex.I) := by fun_prop
    exact h3.add ((continuousAt_const.mul (c_rho h0 h1 (exp_neg_per _))).neg.mul h3)
  have e3 : Complex.exp ((wa a + 2 * Real.pi * Complex.I) / 2) = -Complex.exp (wa a / 2) := by
    rw [show (wa a + 2 * Real.pi * Complex.I) / 2 = wa a / 2 + Real.pi * Complex.I by ring, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have e : Complex.exp ((wa a + 2 * Real.pi * Complex.I) / 2) + -(Complex.I * (Complex.exp (-(wa a + 2 * Real.pi * Complex.I)) - 1) ^ (1 / 2 : ℂ)) * Complex.exp ((wa a + 2 * Real.pi * Complex.I) / 2) =
      Complex.exp ((Real.pi - a : ℝ) * Complex.I) := by
    rw [e3, exp_neg_per, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_sub, Real.sin_pi_sub, wa_half h0 h1]
    rw [Complex.ofReal_neg]
    have := wa_rho h0 h1
    linear_combination Complex.I * this
  have h := hc.tendsto; rw [e] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  have hn := cut_near (w := wa a + 2 * Real.pi * Complex.I) (j := 1) (by simp [wa]) (by have := wa_re h0 h1; simpa using this)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hn, self_mem_nhdsWithin] with u hu hs
  have hs : 0 < u.im ∧ u.im < 2 * Real.pi := hs
  rw [sm, rr_below (hu.2.1 (by push_cast; linarith [hs.2]))]

end side

/-- the value of `z` for `√t + √(t-1) = e^(ib)` -/
noncomputable def zb (b : ℝ) : ℂ := cc * (Complex.exp (b * Complex.I) / 2) ^ (2 / 3 : ℂ)

theorem zb_eq {b : ℝ} (h0 : 0 < b) (h1 : b < Real.pi) : zb b = cc * Complex.exp ((b * Complex.I - Real.log 2) * (2 / 3)) := by
  have e : Complex.exp (b * Complex.I) / 2 = Complex.exp (b * Complex.I - Real.log 2) := by
    rw [Complex.exp_sub, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]; push_cast; rfl
  have him : (b * Complex.I - Real.log 2 : ℂ).im = b := by rw [Complex.sub_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im]; ring
  rw [zb, e, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp (by rw [him]; linarith) (by rw [him]; exact h1.le)]

theorem zb_mul {a : ℝ} (h0 : 0 < a) (h1 : a < Real.pi / 2) : zb a * zb (Real.pi - a) = a0 := by
  rw [zb_eq h0 (by linarith), zb_eq (by linarith) (by linarith), ← b0_sq, b0_exp, cc]
  simp only [← Complex.exp_add, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

theorem zb_lim {F : Filter ℂ} (hF : F ≤ 𝓟 {u : ℂ | 0 < u.im ∧ u.im < 2 * Real.pi}) {b : ℝ} (h0 : 0 < b) (h1 : b < Real.pi) (h : Tendsto sm F (𝓝 (Complex.exp (b * Complex.I)))) (l : ℤ) :
    Tendsto (x2 l) F (𝓝 ![zb b, a0 * ze 3 ^ l / zb b]) := by
  have hs : Complex.exp (b * Complex.I) / 2 ∈ Complex.slitPlane := by
    right
    have : (Complex.exp (b * Complex.I) / 2).im = 1 / 2 * Real.sin b := by
      rw [show Complex.exp (b * Complex.I) / 2 = ((1 / 2 : ℝ) : ℂ) * Complex.exp (b * Complex.I) by push_cast; ring, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    rw [this]; have := Real.sin_pos_of_pos_of_lt_pi h0 h1; positivity
  have hc : ContinuousAt (fun y : ℂ => cc * (y / 2) ^ (2 / 3 : ℂ)) (Complex.exp (b * Complex.I)) :=
    continuousAt_const.mul ((continuousAt_id.div_const 2).cpow continuousAt_const hs)
  have h2 : Tendsto (fun w => zf w (rr w)) F (𝓝 (zb b)) := by
    refine (hc.tendsto.comp h).congr' ?_
    filter_upwards [hF (mem_principal_self _)] with w hw using (zf_sm hw.1 hw.2).symm
  have hz : zb b ≠ 0 := by rw [zb_eq h0 h1]; exact mul_ne_zero cc_ne (Complex.exp_ne_zero _)
  have h3 : Tendsto (fun w => a0 * ze 3 ^ l / zf w (rr w)) F (𝓝 (a0 * ze 3 ^ l / zb b)) := tendsto_const_nhds.div h2 hz
  rw [tendsto_pi_nhds]
  intro i; fin_cases i
  · simpa [x2] using h2
  · simpa [x2] using h3

/-! ## The branch of `(t - 1)^(1/3)` -/
/-- the logarithm of `t - 1` on `Δ_0` -/
noncomputable def lm (w : ℂ) : ℂ := w + Complex.log (1 - Complex.exp (-w))

theorem lm_im {w : ℂ} (h1 : 0 < w.im) (h2 : w.im < 2 * Real.pi) : 0 < (lm w).im ∧ (lm w).im < 2 * Real.pi := by
  have him : (1 - Complex.exp (-w)).im = Real.exp (-w.re) * Real.sin w.im := by rw [Complex.sub_im, Complex.one_im, Complex.exp_im, Complex.neg_im, Real.sin_neg, Complex.neg_re]; ring
  have hE := Real.exp_pos (-w.re)
  have a1 := Complex.neg_pi_lt_arg (1 - Complex.exp (-w))
  have a2 := Complex.arg_le_pi (1 - Complex.exp (-w))
  rw [lm, Complex.add_im, Complex.log_im]
  rcases lt_trichotomy w.im Real.pi with h | h | h
  · have := Complex.arg_nonneg_iff.mpr (show 0 ≤ (1 - Complex.exp (-w)).im by rw [him]; exact (mul_pos hE (Real.sin_pos_of_pos_of_lt_pi h1 h)).le)
    constructor <;> linarith
  · have h3 : Complex.arg (1 - Complex.exp (-w)) = 0 := Complex.arg_eq_zero_iff.mpr ⟨by
      rw [Complex.sub_re, Complex.one_re, Complex.exp_re, Complex.neg_im, Real.cos_neg, h, Real.cos_pi]; have := Real.exp_pos (-w).re; linarith, by rw [him, h, Real.sin_pi, mul_zero]⟩
    rw [h3]; constructor <;> linarith [Real.pi_pos]
  · have h5 : 0 < Real.sin (w.im - Real.pi) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at h5
    have := Complex.arg_neg_iff.mpr (show (1 - Complex.exp (-w)).im < 0 by rw [him]; nlinarith)
    constructor <;> linarith

theorem lm_exp {w : ℂ} (h : 1 - Complex.exp (-w) ≠ 0) : Complex.exp (lm w) = Complex.exp w - 1 := by
  have h2 : Complex.exp w * Complex.exp (-w) = 1 := by rw [← Complex.exp_add]; simp
  rw [lm, Complex.exp_add, Complex.exp_log h]; linear_combination -h2

theorem x1_lm {w : ℂ} (h : 1 - Complex.exp (-w) ≠ 0) : x1 w = Complex.exp (lm w / 3) • vv := by
  rw [x1, Complex.cpow_def_of_ne_zero h, ← Complex.exp_add, lm]; congr 2; ring

theorem ne_strip {w : ℂ} (h1 : 0 < w.im) (h2 : w.im < 2 * Real.pi) : 1 - Complex.exp (-w) ≠ 0 := by
  have := slit_of (w := w) (Or.inr fun j h => by
    have hp := Real.pi_pos
    have l1 : (j : ℝ) < 1 := by by_contra h'; have h' := not_lt.mp h'; nlinarith
    have l2 : (0 : ℝ) < j := by by_contra h'; have h' := not_lt.mp h'; nlinarith
    have l1' : j < 1 := by exact_mod_cast l1
    have l2' : 0 < j := by exact_mod_cast l2
    omega)
  exact Complex.slitPlane_ne_zero this

theorem lm_lim : Tendsto (fun w => (lm w).im) (le (st 1 0) (st 1 (0 + 1))) (𝓝 Real.pi) := by
  have hc : ContinuousAt (fun q : ℂ => Real.pi + (Complex.log (1 - q)).im) 0 := by
    have : ContinuousAt (fun q : ℂ => Complex.log (1 - q)) 0 := (continuousAt_const.sub continuousAt_id).clog (by simp)
    exact continuousAt_const.add (Complex.continuous_im.continuousAt.comp this)
  have h := hc.tendsto.comp exp_le1
  have e : Real.pi + (Complex.log (1 - 0)).im = Real.pi := by simp
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [ev_le] with w hw
  change Real.pi + (Complex.log (1 - Complex.exp w)).im = _
  rw [lm, log_low hw.1 hw.2.1 hw.2.2, show w + (Real.pi * Complex.I - w + Complex.log (1 - Complex.exp w)) = Real.pi * Complex.I + Complex.log (1 - Complex.exp w) by ring, Complex.add_im]
  simp

/-! ## The labels -/
theorem hcvv : mat (cD 3) *ᵥ vv = (Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ)))⁻¹ • vv := vv_eig

theorem lab0 : LabAt (fD 3) 1 3 (cD 3) vv 0 ![0, 0] ![cD 3, 1] 0 :=
  ⟨_, _, x0_sheet, by funext i; fin_cases i <;> simp [labOf], x0_lim⟩

theorem lab1 : LabAt (fD 3) 1 3 (cD 3) vv 0 ![0, -1] ![1, cD 3] ![1, 0] :=
  ⟨_, _, x1_sheet, by funext i; fin_cases i <;> simp [labOf], x1_lim⟩

theorem lab2 (l : ℤ) : LabAt (fD 3) 1 3 (cD 3) vv 0 ![a0 * ze 3 ^ l, -1 / 2] ![sD 3 l, sD 3 (l - 1)] (b0 • ![1, ze 3 ^ l]) := by
  refine ⟨_, _, x2_sheet l, ?_, x2_lim l⟩
  have h : cD 3 * (sD 3 (l - 1))⁻¹ = sD 3 l := by rw [← ss l]; group
  have e : l + 1 - 2 = l - 1 := by ring
  funext i; fin_cases i
  · simp [labOf, e, h]
  · simp [labOf, e]

/-- a label determines the label and the limit point -/
theorem lab_only {M0 M1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℂ)} (hM : IsPencil (fD 3) (θD 3) 1 M0 M1) {s : Fin 2 → ℂ} {L L' : Fin 2 → Dih 3} {P P' : Fin 2 → ℂ}
    (hs : ∀ t, IsRt (Dih 3) (fD 3) 1 s t → t = 0 ∨ t = 1) (h : LabAt (fD 3) 1 3 (cD 3) vv 0 s L P) (h' : LabAt (fD 3) 1 3 (cD 3) vv 0 s L' P') : L' = L ∧ P' = P := by
  have S := dih_setting h3
  obtain ⟨lab, hl, -⟩ := proposition_tuples_label S hM hcvv Pm_vv 0
  obtain ⟨Ψ, -, hΨ, -⟩ := proposition_Psi S hM hcvv Pm_vv 0
  have hs' : Apsi 1 M0 M1 (Polynomial.X ^ (0 + 2) - Polynomial.X) s = 0 := ((proposition_zeros_one S hM).1 _ _).mpr fun t ht => by
    rcases hs t ht with rfl | rfl <;> simp
  have lift : ∀ {L P}, LabAt (fD 3) 1 3 (cD 3) vv 0 s L P → IsLab (fD 3) 1 3 (cD 3) vv 0 s L := fun ⟨a, x, H, e, _⟩ => ⟨a, x, H, e⟩
  have e : L' = L := ((hl s hs' _).mp (lift h')).trans ((hl s hs' _).mp (lift h)).symm
  refine ⟨e, ?_⟩
  subst e
  have h1 := (hΨ s P _ h 1).2
  have h2 := (hΨ s P' _ h' 1).2
  rw [ComplexParking.mat_one, one_mulVec] at h1 h2
  rw [← h1, ← h2]

theorem lab_iff {M0 M1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℂ)} (hM : IsPencil (fD 3) (θD 3) 1 M0 M1) {s : Fin 2 → ℂ} {L : Fin 2 → Dih 3} {P : Fin 2 → ℂ}
    (hs : ∀ t, IsRt (Dih 3) (fD 3) 1 s t → t = 0 ∨ t = 1) (h : LabAt (fD 3) 1 3 (cD 3) vv 0 s L P) (L' : Fin 2 → Dih 3) (P' : Fin 2 → ℂ) :
    LabAt (fD 3) 1 3 (cD 3) vv 0 s L' P' ↔ L' = L ∧ P' = P := by
  constructor
  · exact lab_only hM hs h
  · rintro ⟨rfl, rfl⟩; exact h

/-- **Example 6.7.** Here `t = e^w`; the sector `Δ_0` is the strip `0 < Im w < 2π`, and `R < 1` is `Re w < 0`. -/
theorem example_labels {M0 M1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℂ)} (hM : IsPencil (fD 3) (θD 3) 1 M0 M1) :
    -- `c` and `v`
    (∀ z w : ℂ, mat (cD 3) *ᵥ ![z, w] = ![(ze 3)⁻¹ * z, ze 3 * w]) ∧ vv = ![Complex.exp (-(Real.pi * Complex.I / 3)), 0] ∧
    mat (cD 3) *ᵥ vv = (ze 3)⁻¹ • vv ∧ Pm (fD 3) vv = en 1 ∧ (∀ l : ℤ, cD 3 = sD 3 l * sD 3 (l - 1)) ∧
    -- `s = 0`
    (∀ t, IsRt (Dih 3) (fD 3) 1 ![0, 0] t ↔ t = 0) ∧
    IsSheet (fD 3) 1 3 (cD 3) vv 1 (fun _ => 1) ![0, 0] (fun w => Complex.exp (w / 3) • vv) ∧
    (∀ L P, LabAt (fD 3) 1 3 (cD 3) vv 0 ![0, 0] L P ↔ L = ![cD 3, 1] ∧ P = 0) ∧
    -- `s = (0, -1)`
    (∀ t, IsRt (Dih 3) (fD 3) 1 ![0, -1] t ↔ t = 1) ∧
    (∃ x : ℂ → Fin 2 → ℂ, IsSheet (fD 3) 1 3 (cD 3) vv 1 (fun _ => cD 3) ![0, -1] x ∧ ∃ lam : ℂ → ℂ,
      (∀ w : ℂ, 0 < w.im → w.im < 2 * Real.pi → Complex.exp (lam w) = Complex.exp w - 1 ∧ 0 < (lam w).im ∧ (lam w).im < 2 * Real.pi ∧ x w = Complex.exp (lam w / 3) • vv) ∧
      Tendsto (fun w => (lam w).im) (le (st 1 0) (st 1 (0 + 1))) (𝓝 Real.pi)) ∧
    Complex.exp (Real.pi * Complex.I / 3) • vv = ![1, 0] ∧
    (∀ L P, LabAt (fD 3) 1 3 (cD 3) vv 0 ![0, -1] L P ↔ L = ![1, cD 3] ∧ P = ![1, 0]) ∧
    -- `s = (4^(-2/3) ζ^l, -1/2)`
    ∀ l : ℤ, (∃ x : ℂ → Fin 2 → ℂ, IsSheet (fD 3) 1 3 (cD 3) vv 1 (fun j => sD 3 (l + 1 - 2 * j)) ![(((4 : ℝ) ^ (-2 / 3 : ℝ) : ℝ) : ℂ) * ze 3 ^ l, -1 / 2] x ∧
        (∀ w : ℂ, 0 < w.im → w.im < 2 * Real.pi →
          (∃ p q : ℂ, p ^ 2 = Complex.exp w ∧ 0 < p.im ∧ q ^ 2 = Complex.exp w - 1 ∧ 0 < q.im) ∧
          ∀ p q : ℂ, p ^ 2 = Complex.exp w → 0 < p.im → q ^ 2 = Complex.exp w - 1 → 0 < q.im → p + q = sm w ∧ 0 < (p + q).im ∧
            x w = ![Complex.exp (-(Real.pi * Complex.I / 3)) * ((p + q) / 2) ^ (2 / 3 : ℂ), (((4 : ℝ) ^ (-2 / 3 : ℝ) : ℝ) : ℂ) * ze 3 ^ l / (Complex.exp (-(Real.pi * Complex.I / 3)) * ((p + q) / 2) ^ (2 / 3 : ℂ))]) ∧
        -- the two sides of the cut at the point `R = cos² a`
        ∀ a : ℝ, 0 < a → a < Real.pi / 2 →
          Tendsto sm (𝓝[{u : ℂ | 0 < u.im ∧ u.im < 2 * Real.pi}] (Real.log (Real.cos a ^ 2) : ℝ)) (𝓝 (Complex.exp (a * Complex.I))) ∧
          Tendsto sm (𝓝[{u : ℂ | 0 < u.im ∧ u.im < 2 * Real.pi}] ((Real.log (Real.cos a ^ 2) : ℝ) + 2 * Real.pi * Complex.I)) (𝓝 (Complex.exp ((Real.pi - a : ℝ) * Complex.I))) ∧
          ∃ zp zm : ℂ, zp * zm = (((4 : ℝ) ^ (-2 / 3 : ℝ) : ℝ) : ℂ) ∧
            Tendsto x (𝓝[{u : ℂ | 0 < u.im ∧ u.im < 2 * Real.pi}] (Real.log (Real.cos a ^ 2) : ℝ)) (𝓝 ![zp, ze 3 ^ l * zm]) ∧
            Tendsto x (𝓝[{u : ℂ | 0 < u.im ∧ u.im < 2 * Real.pi}] ((Real.log (Real.cos a ^ 2) : ℝ) + 2 * Real.pi * Complex.I)) (𝓝 ![zm, ze 3 ^ l * zp]) ∧
            ![zm, ze 3 ^ l * zp] = mat (sD 3 l) *ᵥ ![zp, ze 3 ^ l * zm] ∧ ![zm, ze 3 ^ l * zp] = mat (sD 3 l)⁻¹ *ᵥ ![zp, ze 3 ^ l * zm]) ∧
      (∀ L P, LabAt (fD 3) 1 3 (cD 3) vv 0 ![(((4 : ℝ) ^ (-2 / 3 : ℝ) : ℝ) : ℂ) * ze 3 ^ l, -1 / 2] L P ↔
        L = ![sD 3 l, sD 3 (l - 1)] ∧ P = (((4 : ℝ) ^ (-1 / 3 : ℝ) : ℝ) : ℂ) • ![1, ze 3 ^ l]) ∧
      mat (sD 3 l) *ᵥ ((((4 : ℝ) ^ (-1 / 3 : ℝ) : ℝ) : ℂ) • ![1, ze 3 ^ l]) = (((4 : ℝ) ^ (-1 / 3 : ℝ) : ℝ) : ℂ) • ![1, ze 3 ^ l] := by
  have r0 : ∀ t, IsRt (Dih 3) (fD 3) 1 ![0, 0] t ↔ t = 0 := fun t => by rw [isRt_eq]; simp
  have r1 : ∀ t, IsRt (Dih 3) (fD 3) 1 ![0, -1] t ↔ t = 1 := fun t => by
    rw [isRt_eq, ← sub_eq_zero (a := t)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (-1 + t) ^ 2 = 4 * (0 : ℂ) ^ 3 ↔ (t - 1) ^ 2 = 0 by constructor <;> intro h <;> linear_combination h]
    exact pow_eq_zero_iff two_ne_zero
  have r2 : ∀ (l : ℤ) t, IsRt (Dih 3) (fD 3) 1 ![a0 * ze 3 ^ l, -1 / 2] t → t = 0 ∨ t = 1 := fun l =>
    (five_iff _).mpr (Or.inr (Or.inr ⟨by change 16 * (a0 * ze 3 ^ l) ^ 3 = 1; rw [a0_zl]; norm_num, rfl⟩))
  refine ⟨cD_vec, rfl, vv_eig, Pm_vv, fun l => (ss l).symm, r0, x0_sheet, fun L P => lab_iff hM (fun t h => Or.inl ((r0 t).mp h)) lab0 L P, r1,
    ⟨x1, x1_sheet, lm, fun w h1 h2 => ⟨lm_exp (ne_strip h1 h2), (lm_im h1 h2).1, (lm_im h1 h2).2, x1_lm (ne_strip h1 h2)⟩, lm_lim⟩, ?_,
    fun L P => lab_iff hM (fun t h => Or.inr ((r1 t).mp h)) lab1 L P, fun l => ⟨⟨x2 l, x2_sheet l, fun w h1 h2 => ⟨?_, fun p q hp hpi hq hqi => ?_⟩, fun a h0 h1 => ?_⟩, fun L P => lab_iff hM (r2 l) (lab2 l) L P, ?_⟩⟩
  · funext i; fin_cases i
    · simpa [vv] using cc_inv
    · simp [vv]
  · exact ⟨_, _, half_sq w, p_im h1 h2, q_sq w, (q_im h1 h2).1⟩
  · have e1 : p = Complex.exp (w / 2) := sq_up (by rw [hp, half_sq]) hpi (p_im h1 h2)
    have e2 : q = rr w * Complex.exp (w / 2) := sq_up (by rw [hq, q_sq]) hqi (q_im h1 h2).1
    have e3 : p + q = sm w := by rw [e1, e2, sm]
    refine ⟨e3, by rw [e3]; exact (q_im h1 h2).2, ?_⟩
    rw [e3, x2, zf_sm h1 h2]; rfl
  · have b1 := zb_lim (b := a) inf_le_right h0 (by linarith) (sm_low h0 h1) l
    have b2 := zb_lim (b := Real.pi - a) inf_le_right (by linarith) (by linarith) (sm_high h0 h1) l
    have hm := zb_mul h0 h1
    have n1 : zb a ≠ 0 := fun h => by rw [h, zero_mul] at hm; exact a0_ne hm.symm
    have n2 : zb (Real.pi - a) ≠ 0 := fun h => by rw [h, mul_zero] at hm; exact a0_ne hm.symm
    have e1 : a0 * ze 3 ^ l / zb a = ze 3 ^ l * zb (Real.pi - a) := by rw [div_eq_iff n1, ← hm]; ring
    have e2 : a0 * ze 3 ^ l / zb (Real.pi - a) = ze 3 ^ l * zb a := by rw [div_eq_iff n2, ← hm]; ring
    rw [e1] at b1; rw [e2] at b2
    have hz := zpow_ne_zero l (ze_ne 3)
    have e3 : ![zb (Real.pi - a), ze 3 ^ l * zb a] = mat (sD 3 l) *ᵥ ![zb a, ze 3 ^ l * zb (Real.pi - a)] := by rw [sD_vec, inv_mul_cancel_left₀ hz]
    exact ⟨sm_low h0 h1, sm_high h0 h1, _, _, hm, b1, b2, e3, by rw [sinv]; exact e3⟩
  · have hz := zpow_ne_zero l (ze_ne 3)
    rw [mulVec_smul, sD_vec, inv_mul_cancel₀ hz, mul_one]

/-- **Example 8.2.** -/
theorem example_rotation {M0 M1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℂ)} (hM : IsPencil (fD 3) (θD 3) 1 M0 M1) :
    Complex.exp (2 * Real.pi * Complex.I / ((1 : ℕ) * (3 : ℕ))) = ze 3 ∧
    (∀ a1 a2 : ℂ, wsc ![2, 3] (ze 3) ![a1, a2] = ![ze 3 ^ 2 * a1, a2]) ∧
    wsc ![2, 3] (ze 3) ![0, 0] = ![0, 0] ∧ wsc ![2, 3] (ze 3) ![0, -1] = ![0, -1] ∧
    -- the operation on the five points and on their labels
    (∀ s : Fin 2 → ℂ, (∀ t, IsRt (Dih 3) (fD 3) 1 s t → t = 0 ∨ t = 1) → ∀ L, IsLab (fD 3) 1 3 (cD 3) vv 0 s L →
      IsLab (fD 3) 1 3 (cD 3) vv 0 (wsc ![2, 3] (ze 3) s) (Sieve.rotG (cD 3) (m := 0) L)) ∧
    (∀ l : ℤ, wsc ![2, 3] (ze 3) ![(((4 : ℝ) ^ (-2 / 3 : ℝ) : ℝ) : ℂ) * ze 3 ^ l, -1 / 2] = ![(((4 : ℝ) ^ (-2 / 3 : ℝ) : ℝ) : ℂ) * ze 3 ^ (l + 2), -1 / 2] ∧
      (∀ L, IsLab (fD 3) 1 3 (cD 3) vv 0 ![(((4 : ℝ) ^ (-2 / 3 : ℝ) : ℝ) : ℂ) * ze 3 ^ l, -1 / 2] L ↔ L = ![sD 3 l, sD 3 (l - 1)]) ∧
      (∀ L, IsLab (fD 3) 1 3 (cD 3) vv 0 (wsc ![2, 3] (ze 3) ![(((4 : ℝ) ^ (-2 / 3 : ℝ) : ℝ) : ℂ) * ze 3 ^ l, -1 / 2]) L ↔ L = ![sD 3 (l + 2), sD 3 (l + 1)]) ∧
      Sieve.rotG (cD 3) (m := 0) ![sD 3 l, sD 3 (l - 1)] = ![sD 3 (l + 2), sD 3 (l + 1)] ∧
      cD 3 * sD 3 l * (cD 3)⁻¹ = sD 3 (l + 2) ∧ cD 3 * sD 3 (l - 1) * (cD 3)⁻¹ = sD 3 (l + 1) ∧ sD 3 (l + 1) * sD 3 l * (sD 3 (l + 1))⁻¹ = sD 3 (l + 2) ∧
      -- the points
      ze 3 • (mat (sD 3 (l + 1)) *ᵥ ((((4 : ℝ) ^ (-1 / 3 : ℝ) : ℝ) : ℂ) • ![1, ze 3 ^ l])) = (((4 : ℝ) ^ (-1 / 3 : ℝ) : ℝ) : ℂ) • ![1, ze 3 ^ (l + 2)] ∧
      (∀ L P, LabAt (fD 3) 1 3 (cD 3) vv 0 (wsc ![2, 3] (ze 3) ![(((4 : ℝ) ^ (-2 / 3 : ℝ) : ℝ) : ℂ) * ze 3 ^ l, -1 / 2]) L P → P = (((4 : ℝ) ^ (-1 / 3 : ℝ) : ℝ) : ℂ) • ![1, ze 3 ^ (l + 2)])) := by
  have S := dih_setting h3
  have hw : ∀ a1 a2 : ℂ, wsc ![2, 3] (ze 3) ![a1, a2] = ![ze 3 ^ 2 * a1, a2] := fun a1 a2 => by
    funext i; fin_cases i
    · rfl
    · change ze 3 ^ 3 * a2 = a2; rw [ze3, one_mul]
  have hom : Complex.exp (2 * Real.pi * Complex.I / ((1 : ℕ) * (3 : ℕ))) = ze 3 := by rw [PLP8.ze]; congr 1; push_cast; ring
  have lift : ∀ {s L P}, LabAt (fD 3) 1 3 (cD 3) vv 0 s L P → IsLab (fD 3) 1 3 (cD 3) vv 0 s L := fun ⟨a, x, H, e, _⟩ => ⟨a, x, H, e⟩
  obtain ⟨lab, hl, hb, hg⟩ := proposition_tuples_label S hM hcvv Pm_vv 0
  have hz : ∀ s : Fin 2 → ℂ, (∀ t, IsRt (Dih 3) (fD 3) 1 s t → t = 0 ∨ t = 1) → Apsi 1 M0 M1 (Polynomial.X ^ (0 + 2) - Polynomial.X) s = 0 := fun s hs =>
    ((proposition_zeros_one S hM).1 _ _).mpr fun t ht => by rcases hs t ht with rfl | rfl <;> simp
  have r2 : ∀ (l : ℤ) t, IsRt (Dih 3) (fD 3) 1 ![a0 * ze 3 ^ l, -1 / 2] t → t = 0 ∨ t = 1 := fun l =>
    (five_iff _).mpr (Or.inr (Or.inr ⟨by change 16 * (a0 * ze 3 ^ l) ^ 3 = 1; rw [a0_zl]; norm_num, rfl⟩))
  have hr : ∀ s : Fin 2 → ℂ, (∀ t, IsRt (Dih 3) (fD 3) 1 s t → t = 0 ∨ t = 1) → ∀ t, IsRt (Dih 3) (fD 3) 1 (wsc ![2, 3] (ze 3) s) t → t = 0 ∨ t = 1 := fun s hs => by
    rw [five_iff] at hs ⊢
    rw [v2 s, hw]
    rcases hs with h | h | ⟨h1, h2⟩
    · left; rw [h]; simp
    · right; left; rw [h]; simp
    · right; right
      refine ⟨?_, h2⟩
      change 16 * (ze 3 ^ 2 * s 0) ^ 3 = 1
      rw [mul_pow, ← pow_mul, show 2 * 3 = 3 * 2 by norm_num, pow_mul, ze3]; linear_combination h1
  have hs2 : ∀ l : ℤ, wsc ![2, 3] (ze 3) ![a0 * ze 3 ^ l, -1 / 2] = ![a0 * ze 3 ^ (l + 2), -1 / 2] := fun l => by
    rw [hw]; congr 1
    rw [zpow_add₀ (ze_ne 3)]; norm_cast; ring
  have hL : ∀ (l : ℤ) L, IsLab (fD 3) 1 3 (cD 3) vv 0 ![a0 * ze 3 ^ l, -1 / 2] L ↔ L = ![sD 3 l, sD 3 (l - 1)] := fun l L => by
    rw [hl _ (hz _ (r2 l)), ← (hl _ (hz _ (r2 l)) _).mp (lift (lab2 l))]
  have c2 : ∀ l : ℤ, cD 3 * sD 3 (l - 1) * (cD 3)⁻¹ = sD 3 (l + 1) := fun l => by rw [cs]; congr 1; ring
  have e2 : ∀ l : ℤ, l + 2 - 1 = l + 1 := fun l => by ring
  refine ⟨hom, hw, by rw [hw]; simp, by rw [hw]; simp, fun s hs L h => ?_, fun l => ⟨hs2 l, hL l, fun L => ?_, ?_, cs l, c2 l, sss l, ?_, fun L P h => ?_⟩⟩
  · rw [hl _ (hz _ (hr s hs)), (hl _ (hz s hs) L).mp h, ← hg s (hz s hs), ← hom]
  · change IsLab _ _ _ _ _ _ (wsc _ _ ![a0 * ze 3 ^ l, -1 / 2]) L ↔ _
    rw [hs2, hL, e2]
  · funext i; fin_cases i
    · change cD 3 * sD 3 (l - 1) * (cD 3)⁻¹ * sD 3 l * (cD 3 * sD 3 (l - 1) * (cD 3)⁻¹)⁻¹ = sD 3 (l + 2)
      rw [c2, sss]
    · exact c2 l
  · have hz1 := zpow_ne_zero l (ze_ne 3)
    have hz2 := ze_ne 3
    rw [mulVec_smul, sD_vec, smul_comm]; congr 1
    rw [zpow_add_one₀ hz2, zpow_add₀ hz2]
    funext i; fin_cases i
    · change ze 3 * ((ze 3 ^ l * ze 3)⁻¹ * ze 3 ^ l) = 1
      field_simp
    · change ze 3 * (ze 3 ^ l * ze 3 * 1) = ze 3 ^ l * ze 3 ^ (2 : ℤ)
      norm_cast; ring
  · have h' : LabAt (fD 3) 1 3 (cD 3) vv 0 ![a0 * ze 3 ^ (l + 2), -1 / 2] L P := by rw [← hs2]; exact h
    exact (lab_only hM (r2 (l + 2)) (lab2 (l + 2)) h').2

end StrongParking.ExampleS3
