/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Bundle.Homomorphism

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Lemma 6.5, The Strong Parking Conjecture for reflection groups.

Objects. k >= 1 is an integer. Sig is the finite set with the elements 0 and e^(2 pi i m/k), 0 <= m < k. p : Y -> C minus Sig is a universal covering: Y is simply connected and p is a covering map. deck p is the group of its deck transformations; it acts on Y from the left. A lift of a function q on a set Omega is a continuous g : Omega -> Y with p(g(u)) = q(u). We write w = log R + i*phi for the pair (R, phi).
j is a lift of exp on the half plane e^(Re w) > 1; this is the fixed component at infinity. d (written delta_infinity in the paper) is the deck transformation with d*j(w) = j(w + 2 pi i) on this half plane.
The sector S_i (i an integer) is the set of the w with 2 pi i/k < Im w < 2 pi (i+1)/k. A lift L_i of exp on S_i is called the i-th sheet if L_i(w) = j(w) for all w in S_i with Re w > 0.
A deck transformation nu is called a crossing element of i if there is a lift g of exp on the strip Re w < 0, 2 pi (i-1)/k < Im w < 2 pi (i+1)/k, that is L_(i-1) below the line Im w = 2 pi i/k and nu*L_i above it.
A deck transformation belongs to the point z if a lift of some positive circle around z, whose closed disc contains no other point of Sig, goes from a point y to the image of y.

free_basis. Let F be the free group on the symbols none and m, 0 <= m < k. Let T : F -> deck p send none to d and m to nu_(m+1). By hom_exists (the universal property, proved in Library.Bundle.Homomorphism) there is a homomorphism f : deck p -> F with f(d) = none and f(nu_(m+1)) = m. The composition f after T fixes the generators of F, so it is the identity, and T is injective. By gen_closure the elements d, nu_1, ..., nu_k generate deck p, so T is surjective. Hence T is an isomorphism, and the images of the generators are a free basis.

lemma_sectors.
Existence of the sheets is del_exists. Fix sheets L_i for all integers i.
The shift L_(i+k)(w + 2 pi i) = d*L_i(w) is del_shift.
L_i is injective: if L_i(w) = L_i(w'), then exp w = exp w', so w = w' + 2 pi i m with an integer m. Then w' is in S_i and in the sector S_(i - m*k). A point lies in only one sector, so m*k = 0 and m = 0.
The image of S_i is open: S_i is open, and exp has local holomorphic inverses. So the image of L_i contains a neighbourhood of each of its points (par_exp, par_nhds).
For each i there is exactly one crossing element (nu_exists). Fix crossing elements nu_i. The rule nu_(i+k) = d*nu_i*d^-1 is nu_shift. The free basis is free_basis.
The circle around 0 with radius less than 1 that starts in the sheet of S_0 is circ_zero. The small circles around e^(2 pi i m/k) for the index m, and the statement that nu_m^-1 belongs to this point, are circ_ray.
It is left to show that D = nu_1*...*nu_k*d belongs to 0. By disc_zero there is a lift g of exp on the half plane Re w < 0 with g(w) = nu_1*...*nu_m*L_m(w) for all m >= 0 and all w in S_m with Re w < 0. Take the point w0 = -1 + i*pi/k in S_0. Then w0 + 2 pi i is in S_k, and g(w0 + 2 pi i) = nu_1*...*nu_k*L_k(w0 + 2 pi i) = nu_1*...*nu_k*d*L_0(w0) = D*g(w0). So the two maps w -> g(w + 2 pi i) and w -> D*g(w) are lifts of the same function on a connected set, and they agree at one point. Hence they are equal. The path phi -> g(-1 + i*phi) is a lift of the circle around 0 with radius 1/e. Every point of Sig other than 0 has the absolute value 1 > 1/e. The path ends at g(-1 + 2 pi i) = D*g(-1), so D belongs to 0.

=== STATEMENTS
* lemma_sectors : Here i is the imaginary unit and the index of a sector or ray is an integer m. Let k >= 1, let Y be a topological space, let p : Y -> C minus Sig be a covering map with Y simply connected, where Sig consists of 0 and the k-th roots of unity, let j be a continuous lift of exp on the set of the w with e^(Re w) > R, where R is the maximum of |z| for z in Sig, and let d be a deck transformation with d*j(w) = j(w + 2 pi i) for all w in this set. Then the following holds. (I) For every m there is a sheet L for m: a continuous function on the open sector S_m = {w : 2 pi m/k < Im w < 2 pi (m+1)/k} with p(L(w)) = exp w there and with L(w) = j(w) if w is in S_m and Re w > 0. (II) For every family (L_m), m in Z, of sheets: L_(m+k)(w + 2 pi i) = d*L_m(w) for all m and all w in S_m; each L_m is injective on S_m and the image L_m(S_m) is open; for every m there is exactly one deck transformation nu that is a crossing element for m, that is, some continuous lift of exp on {w : Re w < 0, 2 pi (m-1)/k < Im w < 2 pi (m+1)/k} equals L_(m-1) where Im w < 2 pi m/k and equals nu*L_m where Im w > 2 pi m/k. (III) For every family (L_m) of sheets and every family (nu_m), m in Z, of crossing elements for it: (a) nu_(m+k) = d*nu_m*d^-1 for all m. (b) The deck group has a free group basis, indexed by one symbol and the numbers 0, ..., k-1, that consists of d and nu_1, ..., nu_k. (c) For every w0 in S_0 with Re w0 < 0 there is a continuous l : R -> Y with p(l(phi)) = e^(w0)*e^(i phi) for all real phi, l(0) = L_0(w0) and l(2 pi) = nu_1*...*nu_k*d*L_0(w0). (d) For every m with 1 <= m <= k there is r0 > 0 such that for every w0 in S_(m-1) with Re w0 < 0 and |w0 - 2 pi i m/k| < r0 there is a continuous l : R -> Y with p(l(phi)) = z + (e^(w0) - z)*e^(i phi) for all real phi, where z = e^(2 pi i m/k), with l(0) = L_(m-1)(w0) and l(2 pi) = nu_m^-1*L_(m-1)(w0). (e) The element nu_1*...*nu_k*d belongs to 0, and for 1 <= m <= k the element nu_m^-1 belongs to e^(2 pi i m/k). Here a deck transformation e belongs to z if for some r > 0 that is less than |z' - z| for all z' in Sig with z' different from z there is a continuous l : R -> Y with p(l(phi)) = z + r*e^(i phi) for all real phi and l(2 pi) = e*l(0). Products of deck transformations are compositions, with the left action on Y.
  Reader verdict: FAITHFUL
-/

/-! # The free basis of the sectors

-/

set_option linter.unusedSectionVars false

set_option linter.style.haveILetI false

set_option linter.deprecated false

set_option autoImplicit false

open Topology Filter

namespace ComplexParking

namespace Printed

variable {k : ℕ} {Y : Type} [TopologicalSpace Y] {p : Y → Bs (Sig k)} {j : ℂ → Y}

/-- the images of the basis: `none ↦ δ_∞`, `m ↦ ν_(m+1)` -/
def bas (δi : deck p) (ν : ℤ → deck p) : Option (Fin k) → deck p
  | none => δi
  | some m => ν ((m : ℕ) + 1)

/-- **Lemma 6.5 (1)**: `Π_Σ` is free with the basis `δ_∞, ν_1, ..., ν_k` -/
theorem free_basis (hk : 1 ≤ k) (H : IsUCov (Sig k) p) (hj : IsEnd p j) {δi : deck p} (hδi : IsDinf p j δi) {L : ℤ → ℂ → Y} (hL : ∀ i, IsDel p j i (L i)) {ν : ℤ → deck p} (hν : ∀ i, IsNu p L i (ν i)) :
    ∃ B : FreeGroupBasis (Option (Fin k)) (deck p), B none = δi ∧ ∀ m : Fin k, B (some m) = ν ((m : ℕ) + 1) := by
  let T : FreeGroup (Option (Fin k)) →* deck p := FreeGroup.lift (bas δi ν)
  have hT : ∀ x, T (FreeGroup.of x) = bas δi ν x := fun x => FreeGroup.lift_apply_of
  obtain ⟨φ, h1, h2⟩ := hom_exists hk H hj hδi hL hν (FreeGroup.of (none : Option (Fin k))) fun m => FreeGroup.of (some m)
  have h3 : φ.comp T = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun x => by
    rw [MonoidHom.comp_apply, hT]
    match x with
    | none => exact h1
    | some m => exact h2 m
  have inj : Function.Injective T := Function.LeftInverse.injective (g := φ) fun x => DFunLike.congr_fun h3 x
  have sur : Function.Surjective T := MonoidHom.range_eq_top.mp
    (gen_closure hk H hj hδi hL hν T.range ⟨_, hT none⟩ fun m => ⟨_, hT (some m)⟩)
  refine ⟨FreeGroupBasis.ofRepr (MulEquiv.ofBijective T ⟨inj, sur⟩).symm, ?_, fun m => ?_⟩
  · exact hT none
  · exact hT (some m)

/-- **Lemma 6.5** (`spine:lem:sectors`), with the text of Section 6.4 before it. `k ≥ 1`; `Σ = {0} ∪ {e^(2πi i/k)}`; `p : 𝒴_Σ → ℂ ∖ Σ` is any universal covering, `j` the fixed component at infinity, `δ_∞` its translation. Then:
the lifts `Δ_i` exist for all `i ∈ ℤ`; for each family `L` of these lifts `δ_∞ Δ_i = Δ_(i+k)`, there is exactly one `ν_i` with the property (nu) for each `i`, and `ν_(i+k) = δ_∞ ν_i δ_∞⁻¹`;
(1) `Π_Σ` is free with the basis `δ_∞, ν_1, ..., ν_k`;
(2) the circle around `0` with `R < 1` from `y ∈ Δ_0` lifts to a path from `y` to `ν_1 ⋯ ν_k δ_∞ y`; for `1 ≤ i ≤ k` each small circle around `e^(2πi i/k)` from `y ∈ Δ_(i-1)`, `R < 1`, close to the ray, lifts to a path from `y` to `ν_i⁻¹ y`;
and `ν_1 ⋯ ν_k δ_∞` belongs to `0`, `ν_i⁻¹` belongs to `e^(2πi i/k)`. -/
theorem lemma_sectors (hk : 1 ≤ k) (H : IsUCov (Sig k) p) (hj : IsEnd p j) {δi : deck p} (hδi : IsDinf p j δi) :
    (∀ i, ∃ L, IsDel p j i L) ∧ ∀ L : ℤ → ℂ → Y, (∀ i, IsDel p j i (L i)) →
      (∀ i, ∀ w ∈ Sct k i, L (i + k) (w + 2 * Real.pi * Complex.I) = δi • L i w) ∧
      (∀ i, Set.InjOn (L i) (Sct k i) ∧ IsOpen (L i '' Sct k i)) ∧
      (∀ i, ∃! ν : deck p, IsNu p L i ν) ∧
      ∀ ν : ℤ → deck p, (∀ i, IsNu p L i (ν i)) →
        (∀ i, ν (i + k) = δi * ν i * δi⁻¹) ∧
        (∃ B : FreeGroupBasis (Option (Fin k)) (deck p), B none = δi ∧ ∀ m : Fin k, B (some m) = ν ((m : ℕ) + 1)) ∧
        (∀ w0 ∈ Sct k 0, w0.re < 0 → ∃ l : ℝ → Y, Continuous l ∧ (∀ φ : ℝ, (p (l φ) : ℂ) = Complex.exp w0 * Complex.exp (φ * Complex.I)) ∧ l 0 = L 0 w0 ∧
          l (2 * Real.pi) = ((List.ofFn fun i : Fin k => ν (i + 1)).prod * δi) • L 0 w0) ∧
        (∀ i : ℤ, 1 ≤ i → i ≤ k → ∃ r0 : ℝ, 0 < r0 ∧ ∀ w0 ∈ Sct k (i - 1), w0.re < 0 → ‖w0 - sa k i * Complex.I‖ < r0 →
          ∃ l : ℝ → Y, Continuous l ∧ (∀ φ : ℝ, (p (l φ) : ℂ) = zr k i + (Complex.exp w0 - zr k i) * Complex.exp (φ * Complex.I)) ∧ l 0 = L (i - 1) w0 ∧ l (2 * Real.pi) = (ν i)⁻¹ • L (i - 1) w0) ∧
        IsLoop p 0 ((List.ofFn fun i : Fin k => ν (i + 1)).prod * δi) ∧ ∀ i : ℤ, 1 ≤ i → i ≤ k → IsLoop p (zr k i) (ν i)⁻¹ := by
  refine ⟨del_exists hk H hj, fun L hL => ⟨del_shift hk H hδi hL, fun i => ⟨fun w hw w' hw' he => ?_, ?_⟩, nu_exists hk H hL, fun ν hν => ⟨nu_shift hk H hδi hL hν, free_basis hk H hj hδi hL hν,
    fun w0 h0 h1 => circ_zero hk H hδi hL hν h0 h1, fun i _ _ => (circ_ray hk H hj hL (hν i)).1, ?_, fun i _ _ => (circ_ray hk H hj hL (hν i)).2⟩⟩⟩
  · obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp (((hL i).1.2 w hw).symm.trans ((congrArg (fun y => (p y : ℂ)) he).trans ((hL i).1.2 w' hw')))
    rw [hm] at hw
    have h1 := sct_uniq hk hw ((sct_shiftm hk m).mpr hw')
    have hk0 : (k : ℤ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hk)
    have h2 : m = 0 := by
      rcases mul_eq_zero.mp (show m * (k : ℤ) = 0 by linarith) with h | h
      · exact h
      · exact absurd h hk0
    rw [hm, h2]; simp
  · refine isOpen_iff_mem_nhds.mpr ?_
    rintro - ⟨u, hu, rfl⟩
    have h1 := par_nhds H (par_exp (sct_open i) (hL i).1) 1 hu
    rw [one_smul] at h1
    exact h1.mono fun y' ⟨u', hu', e⟩ => ⟨u', hu', by rw [e, one_smul]⟩
  · obtain ⟨m1, m2⟩ := sa_mid hk 0
    have h0 : (⟨-1, sa k 0 + Real.pi / k⟩ : ℂ) ∈ Sct k 0 := ⟨m1, m2⟩
    have h1 : (⟨-1, sa k 0 + Real.pi / k⟩ : ℂ).re < 0 := by change (-1 : ℝ) < 0; norm_num
    obtain ⟨g, g1, g2⟩ := disc_zero hk H hL hν
    -- the circle that starts at the angle `0`
    obtain ⟨l, l1, l2, l3, l4⟩ := circ_zero hk H hδi hL hν h0 h1
    have hz : ∀ z' ∈ Sig k, z' ≠ 0 → Real.exp (-1) < ‖z' - 0‖ := fun z' hz' hne => by
      rw [Sig, Finset.mem_insert, or_iff_right hne] at hz'
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hz'
      have h5 : ‖z'‖ = 1 := by
        rw [← hi, show (2 * Real.pi * Complex.I * (i : ℕ) / k : ℂ) = ((2 * Real.pi * (i : ℕ) / k : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [sub_zero, h5, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
    set Δ := (List.ofFn fun i : Fin k => ν (i + 1)).prod * δi with hΔ
    -- the lift over the punctured disc is multiplied by `Δ` when the angle grows by `2π`
    have hre : ∀ w : ℂ, (w + 2 * Real.pi * Complex.I).re = w.re := fun w => (im_shift' w).2
    have hsh : ∀ w ∈ {w : ℂ | w.re < 0}, g (w + 2 * Real.pi * Complex.I) = Δ • g w := by
      refine Lft.eq H ⟨g1.1.comp (by fun_prop) fun w hw => (hre w).trans_lt hw, fun w hw => (g1.2 _ ((hre w).trans_lt hw)).trans (exp_shift w)⟩ (g1.smul Δ) (convex_halfSpace_re_lt 0).isPreconnected h1 ?_
      have h2 := (sct_shift hk).mpr h0
      beta_reduce
      rw [g2 0 _ h0 h1, g2 k _ (by rwa [zero_add] at h2) (by rw [hre]; exact h1), hΔ, mul_smul]
      have h3 := del_shift hk H hδi hL 0 _ h0
      rw [zero_add] at h3
      rw [h3]; simp
    refine ⟨Real.exp (-1), Real.exp_pos _, hz, fun φ => g ((-1 : ℝ) + φ * Complex.I), g1.1.comp_continuous (by fun_prop) fun φ => ?_, fun φ => ?_, ?_⟩
    · change (((-1 : ℝ) : ℂ) + φ * Complex.I).re < 0; simp
    · rw [g1.2 _ (by change (((-1 : ℝ) : ℂ) + φ * Complex.I).re < 0; simp), Complex.exp_add, zero_add, Complex.ofReal_exp]
    · beta_reduce
      have h3 := hsh ((-1 : ℝ) + (0 : ℝ) * Complex.I) (by change (((-1 : ℝ) : ℂ) + (0 : ℝ) * Complex.I).re < 0; simp)
      rw [← h3]; congr 1; push_cast; ring

end Printed

end ComplexParking
