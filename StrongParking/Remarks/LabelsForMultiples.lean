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
# Hand proof and fidelity statement

Place: Section 6.5, the text after the proof of Lemma 6.6.

=== PRINTED TEXT
"Let k divide l. Then V^{Theta_k} is contained in V^{Theta_l}. In the label of a point of V^{Theta_k} for the parameter l, the entries at the l-th roots of unity that are not k-th roots of unity are 1, by Lemma 4.8(2)."

=== HAND PROOF
A point x is fixed by Theta_m if and only if each root t of pi(x) is 0 or satisfies t^m = 1. If k divides l, then t^k = 1 gives t^l = 1. This is the inclusion. Let x be fixed by Theta_k. All roots of s = pi(x) are then 0 or l-th roots of unity, so the label of s for the parameter l is defined. The entry v_i of the label at the root of unity z = e^(2 pi i i/l) satisfies l(v_i) = rk(1 - v_i) = the multiplicity of the root z of s. If z^k is not 1, then z is not a root of s, so rk(1 - v_i) = 0 and v_i = 1.

=== STATEMENTS
* identity_entries : in a Setting with a pencil, let k >= 1 divide l = m + 1.
(1) {x : Theta_k(x) = x} is a subset of {x : Theta_l(x) = x}.
(2) Let Theta_k(x) = x. Then all roots of pi(x) are in Sig(l), the set of 0 and the l-th roots of unity. Take the data that define the label for the parameter l: the universal covering p of C minus Sig(l), the end j, the sections L_i and the elements nu_i, and for s = pi(x) the function x_s with its homomorphism rho into W. Then the label labR has the length vector of the roots, and for each i with (sgp m i)^k not 1 and sgp m i not 0 the entry labR i is 1. Here sgp m i is the number of the i-th place: 0 for i = 0 and e^(2 pi i i/l) for i = 1, ..., l.

The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed text.
* identity_entries : SAME.
-/

set_option autoImplicit false

open Matrix MvPolynomial ComplexParking ComplexParking.Printed ComplexParking.Printed.LabelCov

namespace StrongParking.GapLabels

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}

/-- a point is fixed by `Θ_m` if and only if each root of `π(x)` is `0` or an `m`-th root of unity -/
theorem fixed_iff (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {k : ℕ} (hk : 1 ≤ k) (x : Fin n → ℂ) :
    Theta f θ last h M0 M1 k x = x ↔ ∀ t, IsRt W f last (Pm f x) t → t = 0 ∨ t ^ k = 1 := by
  obtain ⟨T, h1, -, h2, -⟩ := proposition_map S hM hk
  rw [← h2 x, ← h1 x]; rfl

/-- **for `k ∣ l` the set `V^(Θ_k)` is in `V^(Θ_l)`, and in the label for `l` the entries at the `l`-th roots of unity that are not `k`-th roots of unity are `1`.** -/
theorem identity_entries (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) {k m : ℕ} (hk : 1 ≤ k) (hkl : k ∣ m + 1) :
    {x | Theta f θ last h M0 M1 k x = x} ⊆ {x | Theta f θ last h M0 M1 (m + 1) x = x} ∧
    ∀ x, Theta f θ last h M0 M1 k x = x → RtsIn W f last (Sig (m + 1)) (Pm f x) ∧
      ∀ {c : W} {v : Fin n → ℂ}, mat c *ᵥ v = (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ • v → Pm f v = en last →
      ∀ {Y : Type} [TopologicalSpace Y] {p : Y → Bs (Sig (m + 1))} {j : ℂ → Y}, IsUCov (Sig (m + 1)) p → IsEnd p j →
      ∀ {L : ℤ → ℂ → Y}, (∀ i, IsDel p j i (L i)) → ∀ {ν : ℤ → deck p}, (∀ i, IsNu p L i (ν i)) →
      ∀ {N : Set Y}, IsN0 p L N → ∀ {xs : Y → Fin n → ℂ}, IsXs f last h v p j (Pm f x) xs →
      ∀ {ρ : deck p →* W}, (∀ (δ : deck p) y, xs (δ • y) = mat (ρ δ) *ᵥ xs y) →
      ∀ i : Fin (m + 2), sgp m i ≠ 0 → sgp m i ^ k ≠ 1 → labR c m ν ρ i = 1 := by
  have key : ∀ x, Theta f θ last h M0 M1 k x = x → ∀ t, IsRt W f last (Pm f x) t → t = 0 ∨ t ^ (m + 1) = 1 := fun x hx t ht => by
    rcases (fixed_iff S hM hk x).mp hx t ht with h1 | h1
    · exact Or.inl h1
    · obtain ⟨q, hq⟩ := hkl
      exact Or.inr (by rw [hq, pow_mul, h1, one_pow])
  refine ⟨fun x hx => (fixed_iff S hM (Nat.succ_pos m) x).mpr (key x hx), fun x hx => ?_⟩
  have hs : RtsIn W f last (Sig (m + 1)) (Pm f x) := fun t ht => (mem_Sig (Nat.succ_pos m) t).mpr (key x hx t ht)
  refine ⟨hs, ?_⟩
  intro c v hcv hv Y _ p j H hj L hL ν hν N hN xs hxs ρ hρ i h0 h1
  obtain ⟨h2, -⟩ := lemma_limit_cov S hM hcv hv H hj hL hν hN hs hxs hρ
  obtain ⟨h3, -, h4⟩ := h2 i
  have h5 : ¬ IsRt W f last (Pm f x) (sgp m i) := fun h6 => by
    rcases (fixed_iff S hM hk x).mp hx _ h6 with h7 | h7
    · exact h0 h7
    · exact h1 h7
  rw [h4 h5] at h3
  have h6 : (1 - mat (labR c m ν ρ i)).rank = 0 := by exact_mod_cast h3.symm
  have h7 : (1 - mat (labR c m ν ρ i)).mulVecLin = 0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h6)
  refine mat_ext fun y => ?_
  have h8 : (1 - mat (labR c m ν ρ i)) *ᵥ y = 0 := LinearMap.congr_fun h7 y
  rw [sub_mulVec, one_mulVec] at h8
  exact (sub_eq_zero.mp h8).symm

end StrongParking.GapLabels
