/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.GramCriterion
public import StrongParking.Remarks.EisensteinRing
public import StrongParking.Remarks.RegularFromField
public import Mathlib.Algebra.QuadraticAlgebra.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The checks of a Gram matrix over the Eisenstein integers, done with pairs of integers

## Hand proof

Q is the ring of the pairs a + b o of integers with o^2 = -1 - o. For a primitive third root of unity w the map emb, a + b o -> a + b w, is an injective homomorphism to C, and |a + b w|^2 = a^2 - a b + b^2 = nm(a + b o).

1. The form. Good G q b rows contains an equation q G = L^* D L, L upper triangular with positive integers on the diagonal, D diagonal with positive integers p_i. So G is positive definite (good_posDef).

2. The minimum (good_min). For y in Q^n we have q G(y, y) = sum p_i nm(l_i(y)), where l_i(y) = c_i y_i + (a combination of the y_j with j > i). Let G(y, y) <= b, so the sum is at most q b. The function chk goes from the last coordinate to the first. If p nm(t) <= R, then 3 p a^2 <= 4 R and 3 p b^2 <= 4 R for t = a + b o, so the two integers of y_i are in two explicit intervals.
chk goes through these intervals with the remaining bound R - p nm(t), and accepts only if each full choice is 0. So y = 0. The number G(y, y) is an integer, so G(y, y) >= b + 1 for y not 0.

3. The characteristic polynomial. The columns of K are e_1, C e_1, .., C^(n-1) e_1, K' K is a number not 0 times 1, and C K = K P, P the companion matrix. An eigenvector x of P gives the eigenvector K x of C, not 0 (eig). A matrix of size n with n different eigenvalues l_i has the characteristic polynomial prod (X - l_i) (charpoly_eq).

4. The numbers of absolute value one. If (1 - u) G_ij / N0 is in the ring for each j, and G_ij c = N0 for one j, then u is in the ring. So u is one of the six units, and the structure Checks tests each of them.

5. of_checks. Steps 1 to 4 and the finite conditions of Checks give each hypothesis of duality_of_gram (module GramCriterion), but one: the eigenvector v is on no mirror. By the root theorem of the module MirrorBound a mirror is the orthogonal space of a vector a of the lattice with G(a, a) = N0. So it is enough that v is orthogonal to no such a; this is the hypothesis hv.

## Fidelity statement

* Checks : finite conditions on matrices of size n over Q, and on the vectors of size n over the field with three elements. No element of a group is listed.
* chk is a function to Bool; chk_sound proves what the value true means.
* of_checks : from Checks, Good with the bound N0 - 1, a primitive h-th root of unity r, eigenvectors of P for the r^(1 - e_i) and for r, and hv: the group that the maps x -> x - (A_i x) e_i generate is a finite irreducible reflection group, it satisfies (D) for h, and its degrees are the e_i. The statement names no group. No published theorem is a hypothesis.
-/

set_option autoImplicit false

namespace StrongParking.GramCheck

open Matrix Polynomial
open scoped ComplexOrder

/-- pairs `a + b o` of integers with `o^2 = -1 - o` -/
abbrev Q := QuadraticAlgebra ℤ (-1) (-1)

/-- the conjugate `(a - b) - b o` -/
def cj (z : Q) : Q := ⟨z.re - z.im, -z.im⟩

/-- the norm `a^2 - a b + b^2` -/
def nm (z : Q) : ℤ := z.re ^ 2 - z.re * z.im + z.im ^ 2

section emb
variable {ω : ℂ} (hs : 1 + ω + ω ^ 2 = 0)

/-- the complex number `a + b ω` -/
def emb (hs : 1 + ω + ω ^ 2 = 0) : Q →+* ℂ where
  toFun z := z.re + z.im * ω
  map_one' := by change ((1 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * ω = 1; simp
  map_zero' := by change ((0 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * ω = 0; simp
  map_add' x y := by simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]; push_cast; ring
  map_mul' x y := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]; push_cast; linear_combination (-(x.im : ℂ) * y.im) * hs

theorem emb_apply (z : Q) : emb hs z = z.re + z.im * ω := rfl

include hs in
theorem star_om (hω : IsPrimitiveRoot ω 3) : star ω = -1 - ω := by
  have a1 : ω * star ω = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω.norm'_eq_one (by norm_num)]; norm_num
  exact mul_left_cancel₀ (hω.ne_zero (by norm_num)) (by rw [a1]; linear_combination hs)

theorem emb_cj (hω : IsPrimitiveRoot ω 3) (z : Q) : star (emb hs z) = emb hs (cj z) := by
  have h1 : ∀ m : ℤ, star (m : ℂ) = m := fun m => map_intCast (starRingEnd ℂ) m
  rw [emb_apply, emb_apply, star_add, star_mul', h1, h1, star_om hs hω, cj]; push_cast; ring

theorem emb_nm (hω : IsPrimitiveRoot ω 3) (z : Q) : star (emb hs z) * emb hs z = ((nm z : ℤ) : ℂ) := by
  rw [emb_cj hs hω, emb_apply, emb_apply, cj, nm]; push_cast; linear_combination (-(z.im : ℂ) ^ 2) * hs

end emb

theorem nm_nonneg (z : Q) : 0 ≤ nm z := by rw [nm]; nlinarith [sq_nonneg (z.re - z.im), sq_nonneg z.re, sq_nonneg z.im]

/-! ### the search -/

/-- a row of the triangular decomposition: the weight, the diagonal entry, the entries to the right -/
abbrev Row := ℕ × ℕ × List Q

def dot : List Q → List Q → Q
  | a :: l, x :: m => a * x + dot l m
  | _, _ => 0

/-- a number r with n < (r+1)^2, found by a search with fuel; the search is checked again in `chk` -/
def rt (n : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | f + 1, r => if n < (r + 1) ^ 2 then r else rt n f (r + 1)

/-- the integers a with |c a + s| <= r -/
def rng (c : ℕ) (s : ℤ) (r : ℕ) : List ℤ :=
  (List.range (((r - s) / c + (r + s) / c + 1).toNat)).map fun i : ℕ => (i : ℤ) - (r + s) / c

theorem mem_rng {c : ℕ} (hc : 0 < c) {s : ℤ} {r : ℕ} {a : ℤ} (h : |c * a + s| ≤ r) : a ∈ rng c s r := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have hc' : (0 : ℤ) < c := by exact_mod_cast hc
  have h3 : a ≤ (r - s) / c := (Int.le_ediv_iff_mul_le hc').mpr (by linarith [mul_comm (c : ℤ) a])
  have h4 : -a ≤ (r + s) / c := (Int.le_ediv_iff_mul_le hc').mpr (by linarith [mul_comm (c : ℤ) a])
  rw [rng, List.mem_map]
  exact ⟨(a + (r + s) / c).toNat, List.mem_range.mpr (by omega), by omega⟩

/-- the rows are given from the last to the first; `xs` are the coordinates that are chosen already -/
def chk : List Row → List Q → ℕ → Bool
  | [], xs, _ => xs.all fun x => decide (x = 0)
  | (p, c, l) :: rows, xs, R =>
    let s := dot l xs
    let r := rt (4 * R / (3 * p)) (4 * R + 1) 0
    decide (0 < p) && decide (0 < c) && decide (4 * R / (3 * p) < (r + 1) ^ 2) &&
      (rng c s.re r).all fun a => (rng c s.im r).all fun b =>
        let m := p * (nm ⟨c * a + s.re, c * b + s.im⟩).toNat
        if m ≤ R then chk rows (⟨a, b⟩ :: xs) (R - m) else true

/-- the value of the form on the coordinates `ys` (last first), given `xs` -/
def val : List Row → List Q → List Q → ℤ
  | (p, c, l) :: rows, y :: ys, xs => p * nm ((c : Q) * y + dot l xs) + val rows ys (y :: xs)
  | _, _, _ => 0

theorem val_nonneg : ∀ (rows : List Row) (ys xs : List Q), 0 ≤ val rows ys xs
  | [], _, _ => by simp [val]
  | (p, c, l) :: rows, [], xs => by simp [val]
  | (p, c, l) :: rows, y :: ys, xs => by
    rw [val]; exact add_nonneg (mul_nonneg (by positivity) (nm_nonneg _)) (val_nonneg rows ys _)

theorem chk_sound : ∀ (rows : List Row) (ys xs : List Q) (R : ℕ), ys.length = rows.length → chk rows xs R = true → val rows ys xs ≤ R →
    (∀ x ∈ xs, x = 0) ∧ ∀ y ∈ ys, y = 0
  | [], [], xs, R, _, h, _ => by
    rw [chk, List.all_eq_true] at h
    exact ⟨fun x hx => of_decide_eq_true (h x hx), by simp⟩
  | (p, c, l) :: rows, y :: ys, xs, R, hl, h, hv => by
    rw [chk] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨hp, hc⟩, hr⟩, h⟩ := h
    set r := rt (4 * R / (3 * p)) (4 * R + 1) 0 with hrdef
    set s := dot l xs with hsdef
    rw [val] at hv
    have e1 : ((c : Q) * y + s) = ⟨c * y.re + s.re, c * y.im + s.im⟩ := by
      ext <;> simp
    rw [← hsdef, e1] at hv
    set t : Q := ⟨c * y.re + s.re, c * y.im + s.im⟩ with ht
    have hn := nm_nonneg t
    have hrest := val_nonneg rows ys (y :: xs)
    have hm : (p : ℤ) * nm t ≤ R := by linarith
    have h5 : 4 * R < 3 * p * (r + 1) ^ 2 := by
      have := (Nat.div_lt_iff_lt_mul (by positivity)).mp hr; linarith [mul_comm ((r + 1) ^ 2) (3 * p)]
    have h5' : (4 * R : ℤ) < 3 * p * (r + 1) ^ 2 := by exact_mod_cast h5
    have hp' : (0 : ℤ) < p := by exact_mod_cast hp
    have bd : ∀ u : ℤ, 3 * u ^ 2 ≤ 4 * nm t → |u| ≤ r := fun u hu => by
      have h6 : 3 * (p : ℤ) * u ^ 2 < 3 * p * (r + 1) ^ 2 := by nlinarith
      have h7 : u ^ 2 < ((r : ℤ) + 1) ^ 2 := lt_of_mul_lt_mul_left h6 (by positivity)
      have h8 := abs_lt_of_sq_lt_sq h7 (by positivity)
      omega
    have ha := bd t.re (by rw [nm]; nlinarith [sq_nonneg (t.re - 2 * t.im)])
    have hb := bd t.im (by rw [nm]; nlinarith [sq_nonneg (t.im - 2 * t.re)])
    have h9 := h y.re (mem_rng hc ha) y.im (mem_rng hc hb)
    change (if p * (nm t).toNat ≤ R then chk rows (⟨y.re, y.im⟩ :: xs) (R - p * (nm t).toNat) else true) = true at h9
    have h10 : ((nm t).toNat : ℤ) = nm t := Int.toNat_of_nonneg hn
    have h11 : p * (nm t).toNat ≤ R := by
      have : ((p * (nm t).toNat : ℕ) : ℤ) ≤ R := by push_cast; rw [h10]; exact hm
      exact_mod_cast this
    rw [ite_eq_left h11] at h9
    have h12 := chk_sound rows ys (y :: xs) _ (by simpa using hl) h9 (by
      rw [Nat.cast_sub h11]; push_cast; rw [h10]; linarith)
    exact ⟨fun x hx => h12.1 x (List.mem_cons_of_mem _ hx), fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h12.1 _ List.mem_cons_self
      · exact h12.2 x hx⟩

/-- the entries of the triangular matrix: row i of `rows` (last row first) belongs to the index n - 1 - i -/
def dg {n : ℕ} (rows : Fin n → Row) (i : Fin n) : ℕ := (rows i).1
def tri {n : ℕ} (rows : Fin n → Row) : Matrix (Fin n) (Fin n) Q :=
  .of fun i j => if j < i then 0 else if j = i then ((rows i).2.1 : Q) else (rows i).2.2.getD (j - i - 1) 0

def cjT {n m : ℕ} (M : Matrix (Fin n) (Fin m) Q) : Matrix (Fin m) (Fin n) Q := .of fun i j => cj (M j i)

/-- the checks on a Gram matrix `G` over `Q` and the bound `b`: `q G = L^* diag(p) L`, and no vector other than `0` has a norm at most `b` -/
def Good {n : ℕ} (G : Matrix (Fin n) (Fin n) Q) (q b : ℕ) (rows : Fin n → Row) : Prop :=
  0 < q ∧ (∀ i, 0 < dg rows i ∧ 0 < (rows i).2.1) ∧ (q : Q) • G = cjT (tri rows) * Matrix.diagonal (fun i => (dg rows i : Q)) * tri rows ∧
    (∀ x : Fin n → Q, ∑ i, (dg rows i : ℤ) * nm ((tri rows *ᵥ x) i) = val (List.ofFn rows).reverse (List.ofFn x).reverse []) ∧
    chk (List.ofFn rows).reverse [] (q * b) = true

section main
variable {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (hs : 1 + ω + ω ^ 2 = 0) {n : ℕ}

/-- the complex matrix of a matrix over `Q` -/
noncomputable def cm (hs : 1 + ω + ω ^ 2 = 0) {m : ℕ} (M : Matrix (Fin n) (Fin m) Q) : Matrix (Fin n) (Fin m) ℂ := M.map (emb hs)

theorem cm_mul {k m : ℕ} (M : Matrix (Fin n) (Fin k) Q) (N : Matrix (Fin k) (Fin m) Q) : cm hs (M * N) = cm hs M * cm hs N := Matrix.map_mul

include hω in
theorem cm_cjT {m : ℕ} (M : Matrix (Fin n) (Fin m) Q) : cm hs (cjT M) = (cm hs M)ᴴ := by
  ext i j; rw [conjTranspose_apply]; exact (emb_cj hs hω (M j i)).symm

theorem cm_vec {m : ℕ} (M : Matrix (Fin n) (Fin m) Q) (y : Fin m → Q) : (cm hs M) *ᵥ (fun i => emb hs (y i)) = fun i => emb hs ((M *ᵥ y) i) := by
  funext i; simp only [mulVec, dotProduct, map_sum, map_mul]; rfl

include hω in
theorem emb_inj {z : Q} (h : emb hs z = 0) : z = 0 := by
  have h1 := emb_nm hs hω z
  rw [h, mul_zero] at h1
  have h2 : nm z = 0 := by exact_mod_cast h1.symm
  rw [nm] at h2
  have h3 : z.re ^ 2 = 0 := by nlinarith [sq_nonneg (z.re - z.im), sq_nonneg z.re, sq_nonneg z.im]
  have h4 : z.im ^ 2 = 0 := by nlinarith [sq_nonneg (z.re - z.im), sq_nonneg z.re, sq_nonneg z.im]
  ext
  · exact pow_eq_zero_iff two_ne_zero |>.mp h3
  · exact pow_eq_zero_iff two_ne_zero |>.mp h4

include hω in
theorem good_eq {G : Matrix (Fin n) (Fin n) Q} {q b : ℕ} {rows : Fin n → Row} (h : Good G q b rows) :
    (q : ℂ) • cm hs G = (cm hs (tri rows))ᴴ * Matrix.diagonal (fun i => (dg rows i : ℂ)) * cm hs (tri rows) := by
  have h1 := congrArg (cm hs) h.2.2.1
  rw [cm_mul, cm_mul, cm_cjT hω hs] at h1
  have h2 : cm hs (Matrix.diagonal fun i => (dg rows i : Q)) = Matrix.diagonal (fun i => (dg rows i : ℂ)) := by
    rw [cm, Matrix.diagonal_map (map_zero _)]; congr 1; funext i; exact map_natCast (emb hs) _
  have h3 : cm hs ((q : Q) • G) = (q : ℂ) • cm hs G := by
    ext i j; simp only [cm, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_natCast]
  rw [← h2, ← h3]; exact h1

include hω in
theorem good_posDef {G : Matrix (Fin n) (Fin n) Q} {q b : ℕ} {rows : Fin n → Row} (h : Good G q b rows) : (cm hs G).PosDef := by
  have h1 := good_eq hω hs h
  have hq : (0 : ℂ) < (q : ℂ)⁻¹ := by
    have : (0 : ℂ) < (q : ℂ) := by exact_mod_cast h.1
    exact inv_pos.mpr this
  have hdet : (cm hs (tri rows)).det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular (fun i j hij => by
      have : j < i := hij
      simp [cm, tri, this])]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    have := (h.2.1 i).2
    simp only [cm, tri, Matrix.map_apply, Matrix.of_apply, lt_irrefl, ite_false, ite_true, map_natCast]
    exact_mod_cast this.ne'
  have h2 : (Matrix.diagonal (fun i => (dg rows i : ℂ))).PosDef := Matrix.PosDef.diagonal fun i => by exact_mod_cast (h.2.1 i).1
  have h3 := h2.conjTranspose_mul_mul_same (B := cm hs (tri rows)) (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)))
  rw [← h1] at h3
  have h4 := h3.smul hq
  rwa [smul_smul, inv_mul_cancel₀ (by exact_mod_cast h.1.ne'), one_smul] at h4

include hω in
/-- **The minimum of the form.** -/
theorem good_min {G : Matrix (Fin n) (Fin n) Q} {q b : ℕ} {rows : Fin n → Row} (h : Good G q b rows) (y : Fin n → Q) (hy : y ≠ 0) :
    ((b : ℝ) + 1) ≤ (star (fun i => emb hs (y i)) ⬝ᵥ (cm hs G *ᵥ fun i => emb hs (y i))).re := by
  set x : Fin n → ℂ := fun i => emb hs (y i) with hx
  let z : Q := ∑ i, cj (y i) * (G *ᵥ y) i
  let N : ℤ := ∑ i, (dg rows i : ℤ) * nm ((tri rows *ᵥ y) i)
  have h1 : star x ⬝ᵥ (cm hs G *ᵥ x) = emb hs z := by
    rw [hx, cm_vec, dotProduct, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, ← emb_cj hs hω]; rfl
  have h2 : (q : ℂ) * (star x ⬝ᵥ (cm hs G *ᵥ x)) = (N : ℂ) := by
    have h3 : (q : ℂ) * (star x ⬝ᵥ (cm hs G *ᵥ x)) = star x ⬝ᵥ (((q : ℂ) • cm hs G) *ᵥ x) := by
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [h3, good_eq hω hs h, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, hx, cm_vec, dotProduct]
    simp only [N]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_diagonal, ← emb_nm hs hω]
    change star (emb hs _) * _ = _; ring
  have h4 : emb hs ((q : Q) * z - (N : Q)) = 0 := by
    rw [map_sub, map_mul, map_natCast, map_intCast, ← h1, h2, sub_self]
  have h5 : (q : Q) * z = (N : Q) := sub_eq_zero.mp (emb_inj hω hs h4)
  have hre : (q : ℤ) * z.re = N := by have := congrArg QuadraticAlgebra.re h5; simpa using this
  have him : (q : ℤ) * z.im = 0 := by have := congrArg QuadraticAlgebra.im h5; simpa using this
  have hq : (0 : ℤ) < q := by exact_mod_cast h.1
  have him' : z.im = 0 := (mul_eq_zero.mp him).resolve_left hq.ne'
  have h6 : (b : ℤ) + 1 ≤ z.re := by
    by_contra hcon
    have h7 : N ≤ ((q * b : ℕ) : ℤ) := by rw [← hre]; push_cast; exact mul_le_mul_of_nonneg_left (by omega) hq.le
    have h8 : N = val (List.ofFn rows).reverse (List.ofFn y).reverse [] := h.2.2.2.1 y
    rw [h8] at h7
    have h9 := (chk_sound _ _ _ _ (by simp) h.2.2.2.2 h7).2
    exact hy (funext fun i => h9 (y i) (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)))
  rw [h1, emb_apply, him']
  simp only [Int.cast_zero, zero_mul, add_zero, Complex.intCast_re]
  exact_mod_cast h6

/-- **An eigenvector from a cyclic vector.** The columns of `K` are `u, C u, .., C^(n-1) u`, and `C K = K P`. -/
theorem eig {C K K' P : Matrix (Fin n) (Fin n) ℂ} {δ : ℂ} (hδ : δ ≠ 0) (hK : K' * K = δ • 1) (hC : C * K = K * P) {w : Fin n → ℂ} (hw : w ≠ 0) {l : ℂ} (hP : P *ᵥ w = l • w) :
    C *ᵥ (K *ᵥ w) = l • (K *ᵥ w) ∧ K *ᵥ w ≠ 0 := by
  refine ⟨by rw [mulVec_mulVec, hC, ← mulVec_mulVec, hP, mulVec_smul], fun h => hw ?_⟩
  have h1 := congrArg (K' *ᵥ ·) h
  simp only [mulVec_mulVec, hK, smul_mulVec, one_mulVec, mulVec_zero] at h1
  exact (smul_eq_zero.mp h1).resolve_left hδ

/-- **The characteristic polynomial from `n` different eigenvalues.** -/
theorem charpoly_eq {C : Matrix (Fin n) (Fin n) ℂ} {l : Fin n → ℂ} (hl : Function.Injective l) (h : ∀ i, ∃ v : Fin n → ℂ, v ≠ 0 ∧ C *ᵥ v = l i • v) :
    C.charpoly = ∏ i, (X - Polynomial.C (l i)) := by
  have h1 : (∏ i, (X - Polynomial.C (l i))) ∣ C.charpoly := by
    refine Finset.prod_dvd_of_coprime (fun i _ j _ hij => Polynomial.pairwise_coprime_X_sub_C hl hij) fun i _ => ?_
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Matrix.eval_charpoly]
    obtain ⟨v, hv, hc⟩ := h i
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, ?_⟩
    rw [sub_mulVec, hc, sub_eq_zero]
    funext j; simp [Matrix.scalar_apply, mulVec_diagonal]
  have h2 : (∏ i, (X - Polynomial.C (l i))).Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  refine (Polynomial.eq_of_monic_of_associated h2 (Matrix.charpoly_monic C) (Polynomial.associated_of_dvd_of_natDegree_le h1 (Matrix.charpoly_monic C).ne_zero ?_)).symm
  rw [Matrix.charpoly_natDegree_eq_dim, Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
  simp

/-- the six numbers of norm one -/
theorem unit_mem {z : Q} (h : nm z = 1) : z ∈ ([⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨-1, -1⟩] : List Q) := by
  obtain ⟨a, b⟩ := z
  simp only [nm] at h
  have h1 : -1 ≤ a := by nlinarith [sq_nonneg (a - 2 * b)]
  have h2 : a ≤ 1 := by nlinarith [sq_nonneg (a - 2 * b)]
  have h3 : -1 ≤ b := by nlinarith [sq_nonneg (b - 2 * a)]
  have h4 : b ≤ 1 := by nlinarith [sq_nonneg (b - 2 * a)]
  interval_cases a <;> interval_cases b <;> first | (exfalso; revert h; norm_num; done) | decide

/-- the reduced value of `a + b o` -/
def rd (z : Q) : ZMod 3 := (z.re : ZMod 3) + (z.im : ZMod 3)

/-- the finite checks on the matrices over `Q` -/
structure Checks (n : ℕ) (G A : Matrix (Fin n) (Fin n) Q) (N0 : ℕ) (z : Q) (m h : ℕ) (e : Fin n → ℕ) (K K' P : Matrix (Fin n) (Fin n) Q) (δ : Q) : Prop where
  hN0 : 0 < N0
  diag : ∀ i, G i i = (N0 : Q)
  hz : nm z = 1
  hz1 : z ≠ 1
  hA : ∀ i j, A i j * (N0 : Q) = (1 - z) * G i j
  conn : ∀ s : Finset (Fin n), s.Nonempty → (∀ i ∈ s, ∀ j, G j i ≠ 0 → j ∈ s) → s = Finset.univ
  units : ∃ (S : Finset Q) (c : Fin n → Q) (jj : Fin n → Fin n), S.card ≤ m ∧ ∀ i, G i (jj i) * c i = (N0 : Q) ∧
    ∀ u ∈ ([⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨-1, -1⟩] : List Q), u ≠ 1 → (∀ j, (N0 : ℤ) ∣ ((1 - u) * G i j).re ∧ (N0 : ℤ) ∣ ((1 - u) * G i j).im) → u ∈ S
  count : m * (Finset.univ.filter fun u : Fin n → ZMod 3 => u ≠ 0 ∧ ∑ i, ∑ j, u i * rd (G i j) * u j = (N0 : ZMod 3)).card < 2 * (h + ∑ i, (e i - 1))
  hh : 0 < h
  he : ∀ i, 1 ≤ e i ∧ e i ≤ h
  einj : Function.Injective e
  hδ : δ ≠ 0
  hK : K' * K = δ • (1 : Matrix (Fin n) (Fin n) Q)
  hC : (List.ofFn fun i => (1 : Matrix (Fin n) (Fin n) Q) - vecMulVec (Pi.single i 1) (A i)).prod * K = K * P

theorem cm_sr (A : Matrix (Fin n) (Fin n) Q) (i : Fin n) : cm hs ((1 : Matrix (Fin n) (Fin n) Q) - vecMulVec (Pi.single i 1) (A i)) = GramGroup.sr (cm hs A) i := by
  ext j k
  rw [GramGroup.sr_apply, cm, Matrix.map_apply, Matrix.sub_apply, vecMulVec_apply, Pi.single_apply, map_sub, map_mul, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp [cm]

theorem cm_prod (A : Matrix (Fin n) (Fin n) Q) : cm hs (List.ofFn fun i => (1 : Matrix (Fin n) (Fin n) Q) - vecMulVec (Pi.single i 1) (A i)).prod = (List.ofFn fun i => GramGroup.sr (cm hs A) i).prod := by
  have h1 := map_list_prod (RingHom.mapMatrix (m := Fin n) (emb hs)) (List.ofFn fun i => (1 : Matrix (Fin n) (Fin n) Q) - vecMulVec (Pi.single i 1) (A i))
  rw [List.map_ofFn] at h1
  exact h1.trans (congrArg (fun l => (List.ofFn l).prod) (funext fun i => cm_sr hs A i))

open MirrorBound (ip) in
include hω in
/-- **The criterion from checks over the integers.** -/
theorem of_checks [NeZero n] {G A K K' P : Matrix (Fin n) (Fin n) Q} {N0 m h : ℕ} {z δ : Q} {e : Fin n → ℕ} (H : Checks n G A N0 z m h e K K' P δ)
    {q : ℕ} {rows : Fin n → Row} (hG : Good G q (N0 - 1) rows) {ρ : ℂ} (hρ : IsPrimitiveRoot ρ h) {w : ℂ → Fin n → ℂ} (hw0 : ∀ l, w l ≠ 0)
    (hw : ∀ i, cm hs P *ᵥ w (ρ⁻¹ ^ (e i - 1)) = ρ⁻¹ ^ (e i - 1) • w (ρ⁻¹ ^ (e i - 1))) (hwρ : cm hs P *ᵥ w ρ = ρ • w ρ)
    (hv : cm hs K *ᵥ w ρ ≠ 0 → cm hs (List.ofFn fun i => (1 : Matrix (Fin n) (Fin n) Q) - vecMulVec (Pi.single i 1) (A i)).prod *ᵥ (cm hs K *ᵥ w ρ) = ρ • (cm hs K *ᵥ w ρ) →
      ∀ a : Fin n → Q, a ≠ 0 → ip (cm hs G) (fun i => emb hs (a i)) (fun i => emb hs (a i)) = N0 → ip (cm hs G) (fun i => emb hs (a i)) (cm hs K *ᵥ w ρ) ≠ 0) :
    ComplexParking.IsCRG (GramGroup.grp (cm hs A)) ∧ ComplexParking.IsDuality (GramGroup.grp (cm hs A)) h ∧ ComplexParking.IsDegrees (GramGroup.grp (cm hs A)) e := by
  classical
  obtain ⟨O, hcO, red, hO, hωO, hker, hred, hOm⟩ := EisensteinRing.eisenstein hω
  have hmem : ∀ x : Q, emb hs x ∈ O := fun x => (hOm _).mpr ⟨x.re, x.im, rfl⟩
  have hlift : ∀ x ∈ O, ∃ y : Q, emb hs y = x := fun x hx => by
    obtain ⟨a, b, h⟩ := (hOm x).mp hx; exact ⟨⟨a, b⟩, h.symm⟩
  have hH := good_posDef hω hs hG
  have hN0 := H.hN0
  have hHd : ∀ i, cm hs G i i = (N0 : ℂ) := fun i => by rw [cm, Matrix.map_apply, H.diag, map_natCast]
  have hN0c : (N0 : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
  have hmin : ∀ x : Fin n → ℂ, (∀ i, x i ∈ O) → x ≠ 0 → (N0 : ℝ) ≤ (star x ⬝ᵥ (cm hs G *ᵥ x)).re := fun x hx hx0 => by
    choose y hy using fun i => hlift (x i) (hx i)
    obtain rfl : (fun i => emb hs (y i)) = x := funext hy
    have h1 := good_min hω hs hG y (fun h => hx0 (by rw [h]; funext i; simp))
    have h2 : (((N0 - 1 : ℕ) : ℝ) + 1) = N0 := by rw [Nat.cast_sub hN0]; simp
    rwa [h2] at h1
  have hconn : ∀ s : Set (Fin n), s.Nonempty → (∀ i ∈ s, ∀ j, cm hs G j i ≠ 0 → j ∈ s) → s = Set.univ := fun s hs1 hs2 => by
    have h1 := H.conn s.toFinset (by simpa using hs1) fun i hi j hj => by
      rw [Set.mem_toFinset] at hi ⊢
      exact hs2 i hi j fun h => hj (emb_inj hω hs h)
    have h2 := congrArg (fun t : Finset (Fin n) => (t : Set (Fin n))) h1
    simpa using h2
  have hzc : star (emb hs z) * emb hs z = 1 := by rw [emb_nm hs hω, H.hz]; simp
  have hzn : ‖emb hs z‖ = 1 := by
    have h1 := congrArg norm hzc
    rw [norm_mul, norm_star, norm_one] at h1; nlinarith [norm_nonneg (emb hs z)]
  have hz1 : emb hs z ≠ 1 := fun h => H.hz1 (sub_eq_zero.mp (emb_inj hω hs (by rw [map_sub, h, map_one, sub_self])))
  have hzi : (emb hs z)⁻¹ ∈ O := by
    rw [← eq_inv_of_mul_eq_one_left hzc, emb_cj hs hω]; exact hmem _
  have hA : ∀ i j, cm hs A i j * cm hs G i i = (1 - emb hs z) * cm hs G i j := fun i j => by
    have h1 := congrArg (emb hs) (H.hA i j)
    rw [map_mul, map_mul, map_sub, map_one, map_natCast] at h1
    rw [hHd]; exact h1
  have hred1 : ∀ x : Q, red ⟨emb hs x, hmem x⟩ = rd x := fun x => by
    have h1 : red ⟨ω, hωO⟩ = 1 := by
      have h2 : (1 : ZMod 3) + red ⟨ω, hωO⟩ + red ⟨ω, hωO⟩ ^ 2 = 0 := by
        rw [← map_one red, ← map_pow, ← map_add, ← map_add, ← map_zero red]; exact congrArg red (Subtype.ext hs)
      generalize red ⟨ω, hωO⟩ = t at h2
      revert t; decide
    have h3 : (⟨emb hs x, hmem x⟩ : O) = (x.re : O) + (x.im : O) * ⟨ω, hωO⟩ := Subtype.ext (by push_cast; rfl)
    rw [h3, map_add, map_mul, h1, map_intCast, map_intCast, mul_one, rd]
  obtain ⟨S, c, jj, hS, hU⟩ := H.units
  have hm : ∀ i, {u : ℂ | u ≠ 1 ∧ ‖u‖ = 1 ∧ ∀ j, (1 - u) * cm hs G i j / cm hs G i i ∈ O} ⊆ ((S.image (emb hs) : Finset ℂ) : Set ℂ) := by
    rintro i u ⟨hu1, hun, hu⟩
    obtain ⟨y, hy⟩ := hlift _ (hu (jj i))
    have hu2 : u = emb hs (1 - y * c i) := by
      have h1 := congrArg (emb hs) (hU i).1
      rw [map_mul, map_natCast] at h1
      rw [map_sub, map_one, map_mul, hy, hHd]
      have h2 : (1 - u) * cm hs G i (jj i) / N0 * emb hs (c i) = (1 - u) * (emb hs (G i (jj i)) * emb hs (c i)) / N0 := by
        rw [cm, Matrix.map_apply]; ring
      rw [h2, h1, mul_div_assoc, div_self hN0c]; ring
    set y' := 1 - y * c i
    have hn1 : nm y' = 1 := by
      have h1 := emb_nm hs hω y'
      rw [← hu2, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hun] at h1
      have h2 : ((nm y' : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by rw [← h1]; simp
      exact_mod_cast h2
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨y', (hU i).2 y' (unit_mem hn1) (fun h => hu1 (by rw [hu2, h, map_one])) fun j => ?_, hu2.symm⟩)
    obtain ⟨t, ht⟩ := hlift _ (hu j)
    have h1 : (1 - y') * G i j = (N0 : Q) * t := by
      refine sub_eq_zero.mp (emb_inj hω hs ?_)
      rw [map_sub, map_mul, map_mul, map_sub, map_one, map_natCast, ht, ← hu2, hHd, mul_div_cancel₀ _ hN0c]
      exact sub_self _
    rw [h1]
    exact ⟨⟨t.re, by simp⟩, ⟨t.im, by simp⟩⟩
  have hprod := cm_prod hs A
  have hKc : cm hs K' * cm hs K = emb hs δ • 1 := by
    rw [← cm_mul, H.hK]; ext i j
    simp only [cm, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, Matrix.one_apply]; split_ifs <;> simp
  have hCc : (List.ofFn fun i => GramGroup.sr (cm hs A) i).prod * cm hs K = cm hs K * cm hs P := by
    rw [← hprod, ← cm_mul, H.hC, cm_mul]
  have hδ : emb hs δ ≠ 0 := fun h => H.hδ (emb_inj hω hs h)
  have hAO : ∀ i j, cm hs A i j ∈ O := fun i j => hmem _
  obtain ⟨hW, hint, hform, r, hrm, hrefl, hgen⟩ := GramGroup.gram_facts (ζ := fun _ => emb hs z) hO hH (fun _ => hzn) (fun _ => hz1) hA hAO (fun _ => hzi) hconn
  have hr : ∀ i x, cm hs G i ⬝ᵥ x = 0 → ComplexParking.mat (r i) *ᵥ x = x := fun i x hx => by
    have h1 : cm hs A i ⬝ᵥ x = 0 := by
      have h2 : (cm hs A i ⬝ᵥ x) * cm hs G i i = (1 - emb hs z) * (cm hs G i ⬝ᵥ x) := by
        rw [dotProduct, dotProduct, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by linear_combination x j * hA i j
      rw [hx, mul_zero, hHd] at h2
      exact (mul_eq_zero.mp h2).resolve_right hN0c
    rw [hrm, GramGroup.sr_mulVec, h1, zero_smul, sub_zero]
  refine GramCriterion.duality_of_gram hO hω hωO hcO red hker hred hH hN0 hHd (fun i j => hmem _) hmin hconn (ζ := fun _ => emb hs z) (fun _ => hzn) (fun _ => hz1) hA hAO (fun _ => hzi)
    (m := m) (fun i => ⟨(Finset.finite_toSet _).subset (hm i), (Set.ncard_le_ncard (hm i) (Finset.finite_toSet _)).trans (by rw [Set.ncard_coe_finset]; exact Finset.card_image_le.trans hS)⟩)
    H.hh hρ (fun i => (H.he i).1) (fun i => (H.he i).2) (v := cm hs K *ᵥ w ρ) ?_ (eig hδ hKc hCc (hw0 ρ) hwρ).1 ?_ ?_
  · intro t ht hfix
    obtain ⟨i, g, hg⟩ := MirrorBound.exists_root_of_mirror hH hW.finite hform hgen hr ht
    have h1 := (hg _).mp (MirrorCount.mem_fx.mpr hfix)
    choose a ha using fun j => hlift ((ComplexParking.mat g *ᵥ Pi.single i 1) j) (by rw [mulVec_single_one]; exact hint g j i)
    have ha' : (fun j => emb hs (a j)) = ComplexParking.mat g *ᵥ Pi.single i 1 := funext ha
    have h2 : ip (cm hs G) (fun j => emb hs (a j)) (fun j => emb hs (a j)) = N0 := by
      rw [ha', MirrorBound.ip_inv (hform g), MirrorBound.ip_single, dotProduct_single, mul_one, hHd]
    refine hv (eig hδ hKc hCc (hw0 ρ) hwρ).2 (by rw [hprod]; exact (eig hδ hKc hCc (hw0 ρ) hwρ).1) a (fun h0 => ?_) h2 (by rw [ha']; exact h1)
    rw [h0] at h2
    apply hN0c; rw [← h2]; simp [ip, dotProduct]
  · refine charpoly_eq (fun i j hij => ?_) fun i => ⟨_, (eig hδ hKc hCc (hw0 _) (hw i)).2, (eig hδ hKc hCc (hw0 _) (hw i)).1⟩
    have h1 := hρ.inv.pow_inj (by have := H.he i; omega) (by have := H.he j; omega) hij
    exact H.einj (by have := H.he i; have := H.he j; omega)
  · have h1 : {u : Fin n → ZMod 3 | u ≠ 0 ∧ ∑ i, ∑ j, u i * red ⟨cm hs G i j, hmem _⟩ * u j = N0} =
        ((Finset.univ.filter fun u : Fin n → ZMod 3 => u ≠ 0 ∧ ∑ i, ∑ j, u i * rd (G i j) * u j = (N0 : ZMod 3) : Finset (Fin n → ZMod 3)) : Set (Fin n → ZMod 3)) := by
      ext u; simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and]
      have h2 : ∀ i j, red ⟨cm hs G i j, hmem _⟩ = rd (G i j) := fun i j => hred1 _
      simp only [h2]
    rw [h1, Set.ncard_coe_finset]; exact H.count

end main

end StrongParking.GramCheck
