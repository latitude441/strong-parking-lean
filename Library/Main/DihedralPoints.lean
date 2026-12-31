/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.ParkingSpace.Dihedral
public import Library.ParkingSpace.RootSpeed

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Proposition 13.2 of "The Strong Parking Conjecture for reflection groups", with Table 1.

Objects. m >= 3, zeta = e^(2 pi i/m), and W = I_2(m) is the group of the 2 x 2 matrices diag(a, b) and antidiag(b, a) with a b = 1, a^m = 1, on C^2 with the coordinates (z, w). The invariants are f_1 = zw and f_2 = -(z^m + w^m). For k >= 1 and real x put omega_0^x = e^(2 pi i x/(km)) and eps_x = e^(2 pi i x/k), so (omega_0^x)^m = eps_x. c(z, w) = (zeta^(-1) z, zeta w), and s_l(z, w) = (zeta^(-l) w, zeta^l z) for an integer l. Theta is the special system of degree km + 1 for this k. Park_c(k) is the set of the pairs (C; v_0, ..., v_k) with v_0 ... v_k = c, sum of the lengths 2, and C a left coset of the subgroup that fixes each point of Fix(v_0).
The table (Row) has four kinds of rows. The factors that are not named are 1.
Row 1: v_0 = c, p = (0, 0).
Row 2: v_j = c, 1 <= j <= k, p = omega_0^(j-k) (1, 0).
Row 3: v_0 = s_l, v_j = s_(l-1), 1 <= j <= k, p = 4^(-1/m) omega_0^(j-k) (1, zeta^l).
Row 4: v_i = s_l, v_j = s_(l-1), 1 <= i < j <= k, delta = pi (j-i)/(2k), p = (omega_0^((i+j)/2-k) (cos delta)^(2/m), zeta^l omega_0^((i+j-k)/2) (sin delta)^(2/m)).

The elements. ze_ne and ze_pow are properties of the exponential function. ss and cs are products of 2 x 2 matrices. rank_one: 1 - 1 is the zero matrix. Each element of W is a rotation diag(a, b) or one of the s_l. The rank of 1 - g is 2 for a rotation g != 1, and 1 for s_l.
prod_single. In a product with only one factor that is not 1, all other factors can be left out.

The tuples (row_of, Row.tuple, mem_park). The sum of the ranks of 1 - v_i is 2, and this is the sum of the lengths for the tuples with the product c. So a tuple has one factor that is not 1, and this factor is c; or it has two factors that are not 1, both of rank 1, and they are s_l and s_l^(-1) c = s_(l-1) by ss. These are the rows of the table. Conversely each row has the product c and the sum 2.
Row.uniq. If two rows have the same tuple, then they are of the same kind with the same places j or i, j and with the same number zeta^l. The point p depends only on these data.

Row.fixed. Let r^2 = z^m and q^2 = w^m. By the formula for Theta (Proposition 13.1) and 2 r S(r^2, q^2) = (r+q)^(2k+1) + (r-q)^(2k+1), the point (z, w) is fixed if (r+q)^(2k+1) = r+q and (r-q)^(2k+1) = r-q (fixed_of). So it is enough that r+q and r-q are 0 or 2k-th roots of unity. In row 1 both are 0. In row 2, r = eps_(j/2) and q = 0. In row 3, r = q = eps_(j/2)/2, so the two numbers are eps_(j/2) and 0. In row 4, z^m = eps_((i+j)/2) cos^2 delta and w^m = -eps_((i+j)/2) sin^2 delta, so one can take r = eps_((i+j)/4) cos delta and q = sqrt(-1) eps_((i+j)/4) sin delta, and r+q = eps_(j/2), r-q = eps_(i/2).

Row.inj. The numbers N = zw and P = z^m + w^m are invariants of W. The roots t_1, t_2 have the sum 2P and the product P^2 - 4 N^m. They are 0, 0 in row 1; eps_j, eps_j in row 2; 0, eps_j in row 3; eps_i, eps_j in row 4. N = 0 in the rows 1 and 2, and N != 0 in the rows 3 and 4. So N and P determine the kind of the row and the places, because eps_1, ..., eps_k are different. In the rows 3 and 4, N is zeta^l times a number that depends only on the places and is not 0. So N determines zeta^l, thus s_l and s_(l-1).

Row.stab. In row 1, p = 0 and Fix(c) = 0, so both groups are W. In the rows 2 and 4, v_0 = 1. The first coordinate of p is not 0, so no rotation g != 1 fixes p; and z^m != w^m, so no s_l fixes p. So only 1 fixes p. In row 3 the elements that fix p are 1 and s_l, and these are the elements that fix each point of the line Fix(s_l).

Row.gen. Let b = c v_k c^(-1), and let p' be the point of the new tuple (b v_0 b^(-1), b, v_1, ..., v_(k-1)). If v_k = 1, then b = 1, each place j >= 1 moves to j + 1, and p' = omega_0 p. If v_k = c, then b = c and p' = omega_0^(1-k) (1, 0), and b^(-1) p' = zeta omega_0^(1-k) (1, 0) = omega_0 (1, 0) = omega_0 p, because zeta = omega_0^k. In the rows 3 and 4 with j = k, v_k = s_(l-1) and b = s_(l+1) by cs. For row 3 the new tuple is s_(l+2), s_(l+1) at the places 0 and 1. For row 4 it is s_(l+1), s_l at the places 1 and i + 1, and delta is replaced by pi/2 - delta, which exchanges the cosine and the sine. In both cases a direct computation gives b^(-1) p' = omega_0 p.

proposition_points. The map Phi(u W_(Fix v_0); v) = u p is defined by Row.uniq and Row.stab. Its values are fixed points by Row.fixed, because Theta commutes with W. It is injective: if u p = u' p', then the invariants are equal, so v = v' by Row.inj and p = p' by Row.uniq, and u'^(-1) u fixes p, so the cosets are equal by Row.stab. Both sets have (km+1)^2 elements: for Park_c(k) this is part of Theorem 3.1, and for the fixed points it follows because Theta is a reduced system (Proposition 5.9 and Lemma 8.4). So Phi is a bijection. It commutes with W by its definition. By Row.gen the new tuple with the coset u W_(Fix v_0) b^(-1) goes to u b^(-1) p' = omega_0 u p, so g goes to the multiplication by omega_0.

table_roots. The discriminant is s_2^2 = 4 s_1^m (disc_iff). So t is a root at p if and only if (t - P)^2 = 4 N^m, that is, t^2 - 2P t + P^2 - 4 N^m = 0. The values of P and N in the four rows give the listed roots.
table_sizes. The size of the orbit times the order of the stabilizer is 2m. By Row.stab the stabilizer is W in row 1, has order 1 in the rows 2 and 4, and has order 2 in row 3.
table_numbers. The tuples of row 2 are given by j; those of row 3 by j and l modulo m; those of row 4 by i < j and l modulo m. Different data give different tuples (one_inj, two_inj).

=== STATEMENTS
* ze_ne : For each natural number m, zeta = exp(2 pi i/m) is not 0.
  Reader verdict: FAITHFUL
* ze_pow : For each natural number m, zeta^m = 1. (For m = 0 the number zeta is 1 by the convention x/0 = 0.)
  Reader verdict: FAITHFUL
* ss : For each m and each integer l: s_l s_(l-1) = c in I_2(m). (The statement has no condition m >= 3.)
  Reader verdict: FAITHFUL
* cs : For each m and each integer l: c s_l c^(-1) = s_(l+2) in I_2(m). (The statement has no condition m >= 3.)
  Reader verdict: FAITHFUL
* rank_one : For the identity of I_2(m), the rank of 1 - g with g = 1 is 0.
  Reader verdict: FAITHFUL
* prod_single : Let v = (v_1, ..., v_k) be a finite family in a group and i an index such that v_x = 1 for all x != i. Then the product v_1 v_2 ... v_k is v_i.
  Reader verdict: FAITHFUL
* Row.fixed : Let m >= 3, k != 0, and let M_0, M_1 be a pencil for the invariants (zw, -(z^m + w^m)) and the basic fields of I_2(m). If the tuple v and the point p are in one row of the table, then Theta(p) = p.
  Reader verdict: FAITHFUL
* Row.inj : Let m >= 3 and k != 0. Let v, p be in one row of the table and v', p' in one row (maybe another one). If zw has the same value at p and p', and z^m + w^m has the same value at p and p', then v = v'.
  Reader verdict: FAITHFUL
* Row.stab : Let m >= 3 and k != 0, and let v, p be in one row of the table. For each g in I_2(m): g p = p if and only if g y = y for all y in C^2 with v_0 y = y.
  Reader verdict: FAITHFUL
* Row.uniq : Let m >= 3. Let v, p be in one row of the table and v', p' in one row. If v = v', then p = p'.
  Reader verdict: FAITHFUL
* Row.gen : Let k = K + 1 with K >= 0, and let v, p be in one row of the table for m and k. Put b = c v_k c^(-1). Then there is a point p' such that the tuple (b v_0 b^(-1), b, v_1, ..., v_(k-1)) and p' are in one row of the table, and b^(-1) p' = omega_0 p, with omega_0 = exp(2 pi i/(km)). (The statement has no condition m >= 3.)
  Reader verdict: FAITHFUL
* mem_park : Let m >= 3 and let k be a natural number (0 is allowed). A pair (C, v) of a subset C of I_2(m) and a tuple v = (v_0, ..., v_k) is in Park_c(k) if and only if C = u W_(Fix v_0) for some u in I_2(m) and v is in some row of the table (with some point p).
  Reader verdict: FAITHFUL
* proposition_points : Let m >= 3, k = K + 1 with K >= 0, and let M_0, M_1 be a pencil for the invariants (zw, -(z^m + w^m)) and the basic fields of I_2(m). Then: (a) for each tuple v there is a set C with (C, v) in Park_c(k) if and only if v is in some row of the table; (b) if v is in rows with the points p and p', then p = p'; (c) the set of the fixed points of Theta is the set of the points u p with u in I_2(m) and p a point of the table; (d) there is a map Phi with Phi(u W_(Fix v_0), v) = u p for each u and each row v, p of the table, which is a bijection from Park_c(k) to the set of the fixed points of Theta; and for each a in Park_c(k): w a is in Park_c(k) with Phi(w a) = w Phi(a) for each w in I_2(m), and g a is in Park_c(k) with Phi(g a) = omega_0 Phi(a), where omega_0 = exp(2 pi i/(km)).
  Reader verdict: FAITHFUL
* table_roots : Let m >= 3 and k != 0, and let v, p be in one row of the table. Then there are t_1, t_2 that are the listed roots of a row with the tuple v (0, 0 in row 1; eps_j, eps_j in row 2; 0, eps_j in row 3; eps_i, eps_j in row 4, with eps_x = exp(2 pi i x/k)), and a number t is a root at p (pi(p) + t e_2 is in the image of the mirrors) if and only if t = t_1 or t = t_2.
  Reader verdict: FAITHFUL
* table_sizes : Let m >= 3 and k != 0, and let v, p be in one row of the table. The orbit of p under I_2(m) has 1 element if v_0 = c, 2m elements if v_0 = 1, and m elements in the other case.
  Reader verdict: FAITHFUL
* table_numbers : Let m >= 3 and let k be a natural number (0 is allowed). The number of the tuples with v_j = c for one j with 1 <= j <= k and all other entries 1 is k. The number of the tuples with v_0 = s_l and v_j = s_(l-1) for some j with 1 <= j <= k and some integer l, all other entries 1, is k m. The number of the tuples with v_i = s_l and v_j = s_(l-1) for some 1 <= i < j <= k and some integer l, all other entries 1, is (k choose 2) m.
  Reader verdict: FAITHFUL
-/

/-! # The points of the dihedral examples

-/

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

namespace ComplexParking

namespace PLP8

open NCL NCL.CRG NCL.CRG.Rp ComplexParking.WellGen ComplexParking.Printed

/-! ## Notation of Section 13 -/
/-- `ζ = exp(2πi/m)`; here `h = m` -/
noncomputable def ze (m : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)

/-- `ω_0^x = exp(2πi x/(k m))` for real `x` -/
noncomputable def wr (m k : ℕ) (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x / ((k : ℂ) * m))

/-- `ε_x = exp(2πi x/k)` for real `x` -/
noncomputable def ep (k : ℕ) (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x / k)

theorem ze_ne (m : ℕ) : ze m ≠ 0 := Complex.exp_ne_zero _

theorem ze_pow (m : ℕ) : ze m ^ m = 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact pow_zero _
  · exact (Complex.isPrimitiveRoot_exp m hm.ne').pow_eq_one

theorem ze_zpow (m : ℕ) (l : ℤ) : (ze m ^ l) ^ m = 1 := by
  rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, ze_pow, _root_.one_zpow]

theorem wr_ne (m k : ℕ) (x : ℝ) : wr m k x ≠ 0 := Complex.exp_ne_zero _

theorem ep_ne (k : ℕ) (x : ℝ) : ep k x ≠ 0 := Complex.exp_ne_zero _

theorem wr_add (m k : ℕ) (x y : ℝ) : wr m k (x + y) = wr m k x * wr m k y := by
  rw [wr, wr, wr, ← Complex.exp_add]; congr 1; push_cast; ring

theorem ep_add (k : ℕ) (x y : ℝ) : ep k (x + y) = ep k x * ep k y := by
  rw [ep, ep, ep, ← Complex.exp_add]; congr 1; push_cast; ring

theorem ep_pow (k : ℕ) (x : ℝ) (N : ℕ) : ep k x ^ N = ep k (N * x) := by
  rw [ep, ep, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem wr_pow {m k : ℕ} (hm : m ≠ 0) (x : ℝ) : wr m k x ^ m = ep k x := by
  have h : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  rw [wr, ep, ← Complex.exp_nat_mul]; congr 1; field_simp

theorem ep_k {k : ℕ} (hk : k ≠ 0) (z : ℤ) : ep k (z * k) = 1 := by
  have h : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  rw [ep, ← Complex.exp_int_mul_two_pi_mul_I z]; congr 1; push_cast; field_simp

theorem ep_half {k : ℕ} (hk : k ≠ 0) : ep k (-(k / 2)) = -1 := by
  have h : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have e : Complex.exp (-(Real.pi * Complex.I)) = -1 := by rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  rw [ep, ← e]; congr 1; push_cast; field_simp

theorem ze_eq {m k : ℕ} (hk : k ≠ 0) : ze m = wr m k k := by
  have h : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  rw [ze, wr]; congr 1; push_cast
  rcases eq_or_ne (m : ℂ) 0 with h0 | h0
  · rw [h0]; simp
  · field_simp

theorem om_eq (m k : ℕ) : om k m = wr m k 1 := by rw [om, wr]; congr 1; push_cast; ring

/-! ## The elements `c` and `s_l` -/
/-- the Coxeter element `c(z,w) = (ζ⁻¹ z, ζ w)` -/
noncomputable def cD (m : ℕ) : Dih m := (rot_ex (m := m) (a := (ze m)⁻¹) (b := ze m) (inv_mul_cancel₀ (ze_ne m)) (by rw [inv_pow, ze_pow, inv_one])).choose

theorem cD_mat (m : ℕ) : mat (cD m) = !![(ze m)⁻¹, 0; 0, ze m] := (rot_ex (m := m) (a := (ze m)⁻¹) (b := ze m) (inv_mul_cancel₀ (ze_ne m)) (by rw [inv_pow, ze_pow, inv_one])).choose_spec

/-- the reflection `s_l(z,w) = (ζ^(-l) w, ζ^l z)`; it depends only on `l` modulo `m` (`sD_eq_iff`) -/
noncomputable def sD (m : ℕ) (l : ℤ) : Dih m := (ref_ex (m := m) (a := ze m ^ l) (b := (ze m ^ l)⁻¹) (mul_inv_cancel₀ (zpow_ne_zero _ (ze_ne m))) (ze_zpow m l)).choose

theorem sD_mat (m : ℕ) (l : ℤ) : mat (sD m l) = !![0, (ze m ^ l)⁻¹; ze m ^ l, 0] := (ref_ex (m := m) (a := ze m ^ l) (b := (ze m ^ l)⁻¹) (mul_inv_cancel₀ (zpow_ne_zero _ (ze_ne m))) (ze_zpow m l)).choose_spec

section elements

variable {m : ℕ}

theorem cD_vec (z w : ℂ) : mat (cD m) *ᵥ ![z, w] = ![(ze m)⁻¹ * z, ze m * w] := by rw [cD_mat, mv2]; simp

theorem sD_vec (l : ℤ) (z w : ℂ) : mat (sD m l) *ᵥ ![z, w] = ![(ze m ^ l)⁻¹ * w, ze m ^ l * z] := by rw [sD_mat, mv2]; simp

theorem sD_eq_iff (l l' : ℤ) : sD m l = sD m l' ↔ ze m ^ l = ze m ^ l' := by
  constructor
  · intro h
    have := congrArg (fun g : Dih m => mat g 1 0) h
    simpa [sD_mat] using this
  · intro h; exact mat_inj (by rw [sD_mat, sD_mat, h])

theorem ss (l : ℤ) : sD m l * sD m (l - 1) = cD m := mat_inj (by
  have h1 := ze_ne m
  have h2 := zpow_ne_zero l h1
  rw [ComplexParking.mat_mul, sD_mat, sD_mat, cD_mat, zpow_sub_one₀ h1, Matrix.mul_fin_two]
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp)

theorem sinv (l : ℤ) : (sD m l)⁻¹ = sD m l := by
  have h2 := zpow_ne_zero l (ze_ne m)
  refine inv_eq_of_mul_eq_one_right (mat_inj ?_)
  rw [ComplexParking.mat_mul, sD_mat, Matrix.mul_fin_two, ComplexParking.mat_one, Matrix.one_fin_two]
  simp [h2]

theorem cs (l : ℤ) : cD m * sD m l * (cD m)⁻¹ = sD m (l + 2) := by
  rw [mul_inv_eq_iff_eq_mul]
  refine mat_inj ?_
  have h1 := ze_ne m
  have h2 := zpow_ne_zero l h1
  rw [ComplexParking.mat_mul, ComplexParking.mat_mul, sD_mat, sD_mat, cD_mat, zpow_add₀ h1, Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp

theorem sss (l : ℤ) : sD m (l + 1) * sD m l * (sD m (l + 1))⁻¹ = sD m (l + 2) := by
  have h1 := ss (m := m) (l + 1)
  rw [add_sub_cancel_right] at h1
  have h2 := ss (m := m) (l + 2)
  rw [show l + 2 - 1 = l + 1 by ring] at h2
  rw [h1, ← h2]; group

theorem ze_one (hm : 3 ≤ m) : ze m ≠ 1 := (Complex.isPrimitiveRoot_exp m (by omega)).ne_one (by omega)

theorem c_ne_one (hm : 3 ≤ m) : cD m ≠ 1 := fun h => by
  have := congrArg (fun g : Dih m => mat g 1 1) h
  simp only [cD_mat, ComplexParking.mat_one] at this
  exact ze_one hm (by simpa using this)

theorem s_ne_one (l : ℤ) : sD m l ≠ 1 := fun h => by
  have := congrArg (fun g : Dih m => mat g 0 0) h
  simp [sD_mat, ComplexParking.mat_one] at this

theorem s_ne_c (l : ℤ) : sD m l ≠ cD m := fun h => by
  have := congrArg (fun g : Dih m => mat g 1 1) h
  simp only [sD_mat, cD_mat] at this
  exact ze_ne m (by simpa using this.symm)

/-- each element is a rotation or one of the `s_l` -/
theorem el_cases (hm : 3 ≤ m) (g : Dih m) : (∃ a b : ℂ, a * b = 1 ∧ mat g = !![a, 0; 0, b]) ∨ ∃ l : ℤ, g = sD m l := by
  obtain ⟨g, a, b, hab, ha, hg⟩ := g
  rcases hg with hg | hg
  · exact Or.inl ⟨a, b, hab, hg⟩
  · right
    have : NeZero m := ⟨by omega⟩
    obtain ⟨i, -, hi⟩ := (Complex.isPrimitiveRoot_exp m (by omega)).eq_pow_of_pow_eq_one ha
    refine ⟨i, mat_inj ?_⟩
    have h1 : ze m ^ (i : ℤ) = a := by rw [zpow_natCast]; exact hi
    have h2 : a⁻¹ = b := inv_eq_of_mul_eq_one_right hab
    rw [sD_mat, h1, h2]; exact hg

/-- the ranks of `1 - g` -/
theorem rank_one : (1 - mat (1 : Dih m)).rank = 0 := by rw [ComplexParking.mat_one, sub_self, Matrix.rank_zero]

theorem rank_zero_imp {g : Dih m} (h : (1 - mat g).rank = 0) : g = 1 := by
  have h2 : LinearMap.range (1 - mat g).mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h
  refine mat_ext fun x => ?_
  have h3 : (1 - mat g) *ᵥ x = 0 := (Submodule.mem_bot ℂ).mp (h2 ▸ ⟨_, rfl⟩)
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at h3; exact h3.symm

theorem det_rot {g : Dih m} {a b : ℂ} (hab : a * b = 1) (hg : mat g = !![a, 0; 0, b]) (h : g ≠ 1) : (1 - mat g).det ≠ 0 := by
  have ha : a ≠ 1 := by
    rintro rfl
    rw [one_mul] at hab
    exact h (mat_inj (by rw [hg, hab, ComplexParking.mat_one, Matrix.one_fin_two]))
  have hb : b ≠ 1 := by rintro rfl; rw [mul_one] at hab; exact ha hab
  rw [hg, Matrix.one_fin_two, Matrix.det_fin_two]; simp
  exact ⟨sub_ne_zero.mpr ha.symm, sub_ne_zero.mpr hb.symm⟩

theorem rank_rot {g : Dih m} {a b : ℂ} (hab : a * b = 1) (hg : mat g = !![a, 0; 0, b]) (h : g ≠ 1) : (1 - mat g).rank = 2 := by
  have hd := det_rot hab hg h
  rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))]; simp

theorem rank_s (l : ℤ) : (1 - mat (sD m l)).rank = 1 := by
  have h2 := zpow_ne_zero l (ze_ne m)
  refine le_antisymm ?_ (Nat.one_le_iff_ne_zero.mpr fun h => s_ne_one l (rank_zero_imp h))
  have h1 : 1 - mat (sD m l) = vecMulVec ![1, -(ze m ^ l)] ![1, -(ze m ^ l)⁻¹] := by
    rw [sD_mat]; ext i j; fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply, h2]
  rw [h1]; exact rank_vecMulVec_le _ _

theorem rank_c (hm : 3 ≤ m) : (1 - mat (cD m)).rank = 2 := rank_rot (inv_mul_cancel₀ (ze_ne m)) (cD_mat m) (c_ne_one hm)

end elements

/-! ## The tuples of the table -/
/-- the tuple with `v_j = g` and all other entries 1 -/
def one {G : Type} [One G] (k : ℕ) (j : ℕ) (g : G) : Fin (k + 1) → G := fun x => if (x : ℕ) = j then g else 1

/-- the tuple with `v_i = g`, `v_j = g'` and all other entries 1 -/
def two {G : Type} [One G] (k : ℕ) (i j : ℕ) (g g' : G) : Fin (k + 1) → G := fun x => if (x : ℕ) = i then g else if (x : ℕ) = j then g' else 1

theorem one_at {k : ℕ} {G : Type} [One G] {j : ℕ} {g : G} (x : Fin (k + 1)) (h : (x : ℕ) = j) : one k j g x = g := ite_eq_left h

theorem one_off {k : ℕ} {G : Type} [One G] {j : ℕ} {g : G} (x : Fin (k + 1)) (h : (x : ℕ) ≠ j) : one k j g x = 1 := ite_eq_right h

theorem two_fst {k : ℕ} {G : Type} [One G] {i j : ℕ} {g g' : G} (x : Fin (k + 1)) (h : (x : ℕ) = i) : two k i j g g' x = g := ite_eq_left h

theorem two_snd {k : ℕ} {G : Type} [One G] {i j : ℕ} {g g' : G} (hij : i < j) (x : Fin (k + 1)) (h : (x : ℕ) = j) : two k i j g g' x = g' := by
  rw [two, ite_eq_right (by omega), ite_eq_left h]

theorem two_off {k : ℕ} {G : Type} [One G] {i j : ℕ} {g g' : G} (x : Fin (k + 1)) (h : (x : ℕ) ≠ i) (h' : (x : ℕ) ≠ j) : two k i j g g' x = 1 := by
  rw [two, ite_eq_right h, ite_eq_right h']

theorem prod_ones {G : Type} [Group G] : ∀ {k : ℕ} (v : Fin k → G), (∀ x, v x = 1) → (List.ofFn v).prod = 1 := by
  intro k v h; rw [show v = fun _ => 1 from funext h]; simp

theorem prod_single {G : Type} [Group G] : ∀ {k : ℕ} (v : Fin k → G) (i : Fin k), (∀ x, x ≠ i → v x = 1) → (List.ofFn v).prod = v i := by
  intro k
  induction k with
  | zero => intro v i; exact i.elim0
  | succ k ih =>
    intro v i h
    rw [List.ofFn_succ, List.prod_cons]
    refine Fin.cases (fun h => ?_) (fun i h => ?_) i h
    · rw [prod_ones _ fun x => h _ (Fin.succ_ne_zero x), mul_one]
    · rw [h 0 (Fin.succ_ne_zero i).symm, one_mul]
      exact ih (fun x => v x.succ) i fun x hx => h _ fun h' => hx (Fin.succ_injective _ h')

theorem prod_pair {G : Type} [Group G] : ∀ {k : ℕ} (v : Fin k → G) (i j : Fin k), i < j → (∀ x, x ≠ i → x ≠ j → v x = 1) → (List.ofFn v).prod = v i * v j := by
  intro k
  induction k with
  | zero => intro v i; exact i.elim0
  | succ k ih =>
    intro v i j hij h
    rw [List.ofFn_succ, List.prod_cons]
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_zero_of_lt hij)
    refine Fin.cases (fun hij h => ?_) (fun i hij h => ?_) i hij h
    · rw [prod_single (fun x => v x.succ) j fun x hx => h _ (Fin.succ_ne_zero x) fun h' => hx (Fin.succ_injective _ h')]
    · rw [h 0 (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm, one_mul]
      exact ih (fun x => v x.succ) i j (Fin.succ_lt_succ_iff.mp hij) fun x hx hx' => h _ (fun h' => hx (Fin.succ_injective _ h')) fun h' => hx' (Fin.succ_injective _ h')

/-- **Table 1.** `Row k v p`: the tuple `v = (v_0, ..., v_k)` and the point `p` stand in one row of the table for `I_2(m)`. `k ≥ 1` is the printed `k`; `c = cD m`, `s_l = sD m l`, `wr m k x = ω_0^x`,
`ζ = ze m`. In the last row `δ = π(j-i)/(2k)`. The powers `4^(-1/m)`, `(cos δ)^(2/m)`, `(sin δ)^(2/m)` are real powers of positive numbers -/
inductive Row (m k : ℕ) : (Fin (k + 1) → Dih m) → (Fin 2 → ℂ) → Prop
  | r1 : Row m k (one k 0 (cD m)) ![0, 0]
  | r2 (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ k) : Row m k (one k j (cD m)) (wr m k (j - k) • ![1, 0])
  | r3 (j : ℕ) (l : ℤ) (h1 : 1 ≤ j) (h2 : j ≤ k) :
      Row m k (two k 0 j (sD m l) (sD m (l - 1))) ((((4 : ℝ) ^ (-1 / (m : ℝ)) : ℝ) * wr m k (j - k)) • ![1, ze m ^ l])
  | r4 (i j : ℕ) (l : ℤ) (h1 : 1 ≤ i) (h2 : i < j) (h3 : j ≤ k) :
      Row m k (two k i j (sD m l) (sD m (l - 1)))
        ![wr m k ((i + j) / 2 - k) * ((Real.cos (Real.pi * (j - i) / (2 * k)) ^ (2 / (m : ℝ)) : ℝ) : ℂ),
          ze m ^ l * wr m k ((i + j - k) / 2) * ((Real.sin (Real.pi * (j - i) / (2 * k)) ^ (2 / (m : ℝ)) : ℝ) : ℂ)]

section facts

variable {m k : ℕ}

/-- the numbers of one row: `z^m = E cos²δ`, `w^m = -E sin²δ` -/
theorem ze_zpow_ne (l : ℤ) : ze m ^ l ≠ 0 := zpow_ne_zero _ (ze_ne m)

theorem four_pow (hm : m ≠ 0) : (((4 : ℝ) ^ (-1 / (m : ℝ)) : ℝ) : ℂ) ^ m = 1 / 4 := by
  have h : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ h, Real.rpow_neg_one]; norm_num

theorem two_pow (hm : m ≠ 0) {a : ℝ} (ha : 0 ≤ a) : ((a ^ (2 / (m : ℝ)) : ℝ) : ℂ) ^ m = (a : ℂ) ^ 2 := by
  have h : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul ha, div_mul_cancel₀ _ h, ← Complex.ofReal_pow]; norm_cast

theorem ep_shift (hk : k ≠ 0) (x : ℝ) : ep k (x - k) = ep k x := by
  have := ep_k hk (-1)
  rw [sub_eq_add_neg, ep_add, show -(k : ℝ) = ((-1 : ℤ) : ℝ) * k by push_cast; ring, this, mul_one]

/-- the angle `δ` of the last row -/
noncomputable def dl' (k i j : ℕ) : ℝ := Real.pi * (j - i) / (2 * k)

theorem dl_pos {i j : ℕ} (hk : k ≠ 0) (h2 : i < j) : 0 < dl' k i j := by
  have h : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have h' : (i : ℝ) < j := by exact_mod_cast h2
  exact div_pos (mul_pos Real.pi_pos (by linarith)) (by linarith)

theorem dl_lt {i j : ℕ} (hk : k ≠ 0) (h1 : 1 ≤ i) (h3 : j ≤ k) : dl' k i j < Real.pi / 2 := by
  have h : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have h' : (1 : ℝ) ≤ i := by exact_mod_cast h1
  have h'' : (j : ℝ) ≤ k := by exact_mod_cast h3
  rw [dl', div_lt_div_iff₀ (by linarith) (by norm_num)]
  nlinarith [Real.pi_pos]

/-- the values at the last row -/
theorem r4_zw (hm : m ≠ 0) (hk : k ≠ 0) {i j : ℕ} (l : ℤ) (h1 : 1 ≤ i) (h2 : i < j) (h3 : j ≤ k) :
    (wr m k ((i + j) / 2 - k) * ((Real.cos (dl' k i j) ^ (2 / (m : ℝ)) : ℝ) : ℂ)) ^ m = ep k ((i + j) / 2) * Real.cos (dl' k i j) ^ 2 ∧
    (ze m ^ l * wr m k ((i + j - k) / 2) * ((Real.sin (dl' k i j) ^ (2 / (m : ℝ)) : ℝ) : ℂ)) ^ m = -(ep k ((i + j) / 2) * Real.sin (dl' k i j) ^ 2) := by
  have hp := dl_pos (k := k) hk h2
  have hq := dl_lt (k := k) hk h1 h3
  have hc := (Real.cos_pos_of_mem_Ioo ⟨by linarith, hq⟩).le
  have hs := (Real.sin_pos_of_pos_of_lt_pi hp (by linarith)).le
  constructor
  · rw [mul_pow, wr_pow hm, ep_shift hk, two_pow hm hc]
  · rw [mul_pow, mul_pow, ze_zpow, one_mul, wr_pow hm, two_pow hm hs, show ((i : ℝ) + j - k) / 2 = (i + j) / 2 + -(k / 2) by ring, ep_add, ep_half hk]; ring

theorem r4_ne (hk : k ≠ 0) {i j : ℕ} (h1 : 1 ≤ i) (h2 : i < j) (h3 : j ≤ k) :
    wr m k ((i + j) / 2 - k) * ((Real.cos (dl' k i j) ^ (2 / (m : ℝ)) : ℝ) : ℂ) ≠ 0 ∧
    wr m k ((i + j - k) / 2) * ((Real.sin (dl' k i j) ^ (2 / (m : ℝ)) : ℝ) : ℂ) ≠ 0 := by
  have hp := dl_pos (k := k) hk h2
  have hq := dl_lt (k := k) hk h1 h3
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith, hq⟩
  have hs := Real.sin_pos_of_pos_of_lt_pi hp (by linarith)
  exact ⟨mul_ne_zero (wr_ne _ _ _) (by exact_mod_cast (Real.rpow_pos_of_pos hc _).ne'), mul_ne_zero (wr_ne _ _ _) (by exact_mod_cast (Real.rpow_pos_of_pos hs _).ne')⟩

/-- a point is fixed if the two numbers `r + q` and `r - q`, `r² = z^m`, `q² = w^m`, are 0 or `2k`-th roots of 1 -/
theorem fixed_of (hm : 3 ≤ m) {M0 M1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℂ)} (hM : IsPencil (fD m) (θD m) 1 M0 M1) {z w r q : ℂ} (hr : r ^ 2 = z ^ m) (hq : q ^ 2 = w ^ m)
    (h1 : (r + q) ^ (2 * k + 1) = r + q) (h2 : (r - q) ^ (2 * k + 1) = r - q) : Theta (fD m) (θD m) 1 m M0 M1 k ![z, w] = ![z, w] := by
  have hS : ∀ z w : ℂ, ∑ j ∈ Finset.range (k + 1), ((2 * k + 1).choose (2 * j) : ℂ) * z ^ (m * (k - j) + 1) * w ^ (m * j) = z * Sk k (z ^ m) (w ^ m) := fun z w => by
    rw [Sk, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [pow_succ, pow_mul, pow_mul]; ring
  have key : ∀ z w r q : ℂ, r ^ 2 = z ^ m → q ^ 2 = w ^ m → (r + q) ^ (2 * k + 1) = r + q → (r - q) ^ (2 * k + 1) = r - q → z * Sk k (z ^ m) (w ^ m) = z := by
    intro z w r q hr hq h1 h2
    rcases eq_or_ne r 0 with h0 | h0
    · have : z = 0 := by rw [h0] at hr; exact pow_eq_zero_iff (by omega : m ≠ 0) |>.mp (by rw [← hr]; ring)
      rw [this, zero_mul]
    · have h3 := Sk_rq k r q
      rw [h1, h2, hr, hq] at h3
      have : Sk k (z ^ m) (w ^ m) = 1 := mul_left_cancel₀ (mul_ne_zero two_ne_zero h0) (by rw [h3]; ring)
      rw [this, mul_one]
  rw [proposition_dihedral hm hM, hS, hS, key z w r q hr hq h1 h2, key w z q r hq hr (by rw [add_comm]; exact h1) (by rw [← neg_sub r q, Odd.neg_pow ⟨k, rfl⟩, h2])]

/-- `ε_x^(k) ...`: `ep k (j/2)` is a `2k`-th root of 1 -/
theorem ep_root (hk : k ≠ 0) (j : ℕ) : ep k ((j : ℝ) / 2) ^ (2 * k + 1) = ep k ((j : ℝ) / 2) := by
  rw [pow_succ, ep_pow, show ((2 * k : ℕ) : ℝ) * ((j : ℝ) / 2) = ((j : ℤ) : ℝ) * k by push_cast; ring, ep_k hk, one_mul]

/-- **the points of the table are fixed points** -/
theorem Row.fixed (hm : 3 ≤ m) (hk : k ≠ 0) {M0 M1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℂ)} (hM : IsPencil (fD m) (θD m) 1 M0 M1) {v : Fin (k + 1) → Dih m} {p : Fin 2 → ℂ} (H : Row m k v p) :
    Theta (fD m) (θD m) 1 m M0 M1 k p = p := by
  have hm0 : m ≠ 0 := by omega
  cases H with
  | r1 => exact fixed_of hm hM (r := 0) (q := 0) (by simp [hm0]) (by simp [hm0]) (by simp) (by simp)
  | r2 j h1 h2 =>
    rw [show wr m k (j - k) • (![1, 0] : Fin 2 → ℂ) = ![wr m k (j - k), 0] by simp]
    refine fixed_of hm hM (r := ep k ((j : ℝ) / 2)) (q := 0) ?_ (by simp [hm0]) (by rw [add_zero]; exact ep_root hk j) (by rw [sub_zero]; exact ep_root hk j)
    rw [wr_pow hm0, ep_shift hk, ep_pow]; congr 1; push_cast; ring
  | r3 j l h1 h2 =>
    have e : ∀ K : ℂ, K • (![1, ze m ^ l] : Fin 2 → ℂ) = ![K, K * ze m ^ l] := fun K => by simp
    rw [e]
    have h3 : (((4 : ℝ) ^ (-1 / (m : ℝ)) : ℝ) * wr m k (j - k) : ℂ) ^ m = (ep k ((j : ℝ) / 2) / 2) ^ 2 := by
      rw [mul_pow, four_pow hm0, wr_pow hm0, ep_shift hk, div_pow, ep_pow, show ((2 : ℕ) : ℝ) * ((j : ℝ) / 2) = j by push_cast; ring]; ring
    refine fixed_of hm hM (r := ep k ((j : ℝ) / 2) / 2) (q := ep k ((j : ℝ) / 2) / 2) h3.symm ?_ (by rw [add_halves]; exact ep_root hk j) (by rw [sub_self]; simp)
    rw [mul_pow, h3, ze_zpow, mul_one]
  | r4 i j l h1 h2 h3 =>
    obtain ⟨e1, e2⟩ := r4_zw (m := m) hm0 hk l h1 h2 h3
    have hR : ep k (((i : ℝ) + j) / 4) ^ 2 = ep k ((i + j) / 2) := by rw [ep_pow]; congr 1; push_cast; ring
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    have a1 : ep k (((i : ℝ) + j) / 4) * Real.cos (dl' k i j) + ep k (((i : ℝ) + j) / 4) * (Complex.I * Real.sin (dl' k i j)) = ep k ((j : ℝ) / 2) := by
      rw [← mul_add, mul_comm Complex.I, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, ep, ep, ← Complex.exp_add, dl']
      congr 1; push_cast; field_simp; ring
    have a2 : ep k (((i : ℝ) + j) / 4) * Real.cos (dl' k i j) - ep k (((i : ℝ) + j) / 4) * (Complex.I * Real.sin (dl' k i j)) = ep k ((i : ℝ) / 2) := by
      have : (Real.cos (dl' k i j) : ℂ) - Complex.I * Real.sin (dl' k i j) = Complex.exp ((-(dl' k i j : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]; ring
      rw [← mul_sub, this, ep, ep, ← Complex.exp_add, dl']
      congr 1; push_cast; field_simp; ring
    refine fixed_of hm hM (r := ep k (((i : ℝ) + j) / 4) * Real.cos (dl' k i j)) (q := ep k (((i : ℝ) + j) / 4) * (Complex.I * Real.sin (dl' k i j))) ?_ ?_
      (by rw [a1]; exact ep_root hk j) (by rw [a2]; exact ep_root hk i)
    · rw [mul_pow, hR]; exact e1.symm
    · rw [mul_pow, mul_pow, hR, Complex.I_sq]; refine Eq.trans ?_ e2.symm; ring

/-- the two invariants `zw` and `z^m + w^m` of a point -/
noncomputable def Nn (p : Fin 2 → ℂ) : ℂ := p 0 * p 1

noncomputable def Pp (m : ℕ) (p : Fin 2 → ℂ) : ℂ := p 0 ^ m + p 1 ^ m

theorem inv_NP (u : Dih m) (p : Fin 2 → ℂ) : Nn (mat u *ᵥ p) = Nn p ∧ Pp m (mat u *ᵥ p) = Pp m p := by
  obtain ⟨g, a, b, hab, ha, hg⟩ := u
  have hb : b ^ m = 1 := by have := congrArg (· ^ m) hab; simpa [mul_pow, ha] using this
  change Nn ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ p) = _ ∧ Pp m ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ p) = _
  rw [v2 p]
  rcases hg with hg | hg <;> rw [hg, mv2] <;> constructor
  · simp [Nn]; linear_combination (p 0 * p 1) * hab
  · simp [Pp, mul_pow, ha, hb]
  · simp [Nn]; linear_combination (p 0 * p 1) * hab
  · simp [Pp, mul_pow, ha, hb]; ring

/-- the values of the invariants in the four rows -/
theorem r2_NP (hm : m ≠ 0) (hk : k ≠ 0) (j : ℕ) : Nn (wr m k (j - k) • ![1, 0]) = 0 ∧ Pp m (wr m k (j - k) • ![1, 0]) = ep k j := by
  constructor
  · simp [Nn]
  · simp [Pp, hm]; rw [wr_pow hm, ep_shift hk]

theorem r3_NP (hm : m ≠ 0) (hk : k ≠ 0) (j : ℕ) (l : ℤ) : Nn ((((4 : ℝ) ^ (-1 / (m : ℝ)) : ℝ) * wr m k (j - k)) • ![1, ze m ^ l]) = (((4 : ℝ) ^ (-1 / (m : ℝ)) : ℝ) * wr m k (j - k)) ^ 2 * ze m ^ l ∧
    Pp m ((((4 : ℝ) ^ (-1 / (m : ℝ)) : ℝ) * wr m k (j - k)) • ![1, ze m ^ l]) = ep k j / 2 ∧
    Nn ((((4 : ℝ) ^ (-1 / (m : ℝ)) : ℝ) * wr m k (j - k)) • ![1, ze m ^ l]) ^ m = (ep k j / 4) ^ 2 := by
  have h3 : (((4 : ℝ) ^ (-1 / (m : ℝ)) : ℝ) * wr m k (j - k) : ℂ) ^ m = ep k j / 4 := by
    rw [mul_pow, four_pow hm, wr_pow hm, ep_shift hk]; ring
  have h1 : Nn ((((4 : ℝ) ^ (-1 / (m : ℝ)) : ℝ) * wr m k (j - k)) • ![1, ze m ^ l]) = (((4 : ℝ) ^ (-1 / (m : ℝ)) : ℝ) * wr m k (j - k)) ^ 2 * ze m ^ l := by
    simp only [Nn, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  refine ⟨h1, ?_, ?_⟩
  · simp only [Pp, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    rw [mul_pow _ (ze m ^ l), h3, ze_zpow]; ring
  · rw [h1, mul_pow, ze_zpow, mul_one, ← pow_mul, mul_comm 2 m, pow_mul, h3]

theorem r4_NP (hm : m ≠ 0) (hk : k ≠ 0) {i j : ℕ} (l : ℤ) (h1 : 1 ≤ i) (h2 : i < j) (h3 : j ≤ k) (p : Fin 2 → ℂ)
    (hp : p = ![wr m k ((i + j) / 2 - k) * ((Real.cos (dl' k i j) ^ (2 / (m : ℝ)) : ℝ) : ℂ), ze m ^ l * wr m k ((i + j - k) / 2) * ((Real.sin (dl' k i j) ^ (2 / (m : ℝ)) : ℝ) : ℂ)]) :
    Pp m p = (ep k i + ep k j) / 2 ∧ Pp m p ^ 2 - 4 * Nn p ^ m = ep k i * ep k j := by
  obtain ⟨e1, e2⟩ := r4_zw (m := m) hm hk l h1 h2 h3
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have a0 : p 0 ^ m = ep k ((i + j) / 2) * Real.cos (dl' k i j) ^ 2 := by rw [hp]; exact e1
  have a1 : p 1 ^ m = -(ep k ((i + j) / 2) * Real.sin (dl' k i j) ^ 2) := by rw [hp]; exact e2
  have hcs : (Real.cos (dl' k i j) : ℂ) ^ 2 + (Real.sin (dl' k i j) : ℂ) ^ 2 = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq (dl' k i j)
  have hc2 : (Real.cos (dl' k i j) : ℂ) ^ 2 - (Real.sin (dl' k i j) : ℂ) ^ 2 = Complex.cos (2 * dl' k i j) := by
    rw [Complex.cos_two_mul', Complex.ofReal_cos, Complex.ofReal_sin]
  constructor
  · rw [Pp, a0, a1, show ep k ((i + j) / 2) * (Real.cos (dl' k i j) : ℂ) ^ 2 + -(ep k ((i + j) / 2) * (Real.sin (dl' k i j) : ℂ) ^ 2) = ep k ((i + j) / 2) * ((Real.cos (dl' k i j) : ℂ) ^ 2 - (Real.sin (dl' k i j) : ℂ) ^ 2) by ring,
      hc2, Complex.cos, mul_div_assoc', mul_add]
    congr 1
    rw [add_comm]
    congr 1
    · rw [ep, ep, ← Complex.exp_add, dl']; congr 1; push_cast; field_simp; ring
    · rw [ep, ep, ← Complex.exp_add, dl']; congr 1; push_cast; field_simp; ring
  · rw [Pp, Nn, mul_pow, show (p 0 ^ m + p 1 ^ m) ^ 2 - 4 * (p 0 ^ m * p 1 ^ m) = (p 0 ^ m - p 1 ^ m) ^ 2 by ring, a0, a1,
      show ep k ((i + j) / 2) * (Real.cos (dl' k i j) : ℂ) ^ 2 - -(ep k ((i + j) / 2) * (Real.sin (dl' k i j) : ℂ) ^ 2) = ep k ((i + j) / 2) * ((Real.cos (dl' k i j) : ℂ) ^ 2 + (Real.sin (dl' k i j) : ℂ) ^ 2) by ring,
      hcs, mul_one, ep_pow, ← ep_add]
    congr 1; push_cast; ring

/-- the numbers `ε_j`, `1 ≤ j ≤ k`, are different -/
theorem ep_inj (hk : k ≠ 0) {i j : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ k) (h3 : 1 ≤ j) (h4 : j ≤ k) (h : ep k i = ep k j) : i = j := by
  have h0 := Complex.isPrimitiveRoot_exp k hk
  have e : ∀ i : ℕ, ep k i = Complex.exp (2 * Real.pi * Complex.I / k) ^ i := fun i => by rw [ep, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [e, e] at h
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h1
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h3
  rw [pow_succ, pow_succ] at h
  rw [h0.pow_inj (by omega) (by omega) (mul_right_cancel₀ (Complex.exp_ne_zero _) h)]

/-- **different tuples give different orbits**: the invariants of the point determine the tuple -/
theorem Row.inj (hm : 3 ≤ m) (hk : k ≠ 0) {v v' : Fin (k + 1) → Dih m} {p p' : Fin 2 → ℂ} (H : Row m k v p) (H' : Row m k v' p') (hN : Nn p = Nn p') (hP : Pp m p = Pp m p') : v = v' := by
  have hm0 : m ≠ 0 := by omega
  have N1 : Nn ![0, 0] = 0 := by simp [Nn]
  have P1 : Pp m ![0, 0] = 0 := by simp [Pp, hm0]
  have N3 : ∀ (j : ℕ) (l : ℤ), Nn ((((4 : ℝ) ^ (-1 / (m : ℝ)) : ℝ) * wr m k (j - k)) • ![1, ze m ^ l]) ≠ 0 := fun j l h => by
    have := (r3_NP (m := m) hm0 hk j l).2.2
    rw [h, zero_pow hm0] at this
    exact pow_ne_zero 2 (div_ne_zero (ep_ne k j) (by norm_num)) this.symm
  have N4 : ∀ (i j : ℕ) (l : ℤ), 1 ≤ i → i < j → j ≤ k → Nn ![wr m k ((i + j) / 2 - k) * ((Real.cos (Real.pi * (j - i) / (2 * k)) ^ (2 / (m : ℝ)) : ℝ) : ℂ),
          ze m ^ l * wr m k ((i + j - k) / 2) * ((Real.sin (Real.pi * (j - i) / (2 * k)) ^ (2 / (m : ℝ)) : ℝ) : ℂ)] ≠ 0 := fun i j l h1 h2 h3 => by
    have := r4_ne (m := m) hk h1 h2 h3
    refine mul_ne_zero this.1 ?_
    change ze m ^ l * wr m k ((i + j - k) / 2) * _ ≠ 0
    rw [mul_assoc]; exact mul_ne_zero (ze_zpow_ne l) this.2
  have D34 : ∀ (j : ℕ) (l : ℤ) (i' j' : ℕ) (l' : ℤ), 1 ≤ i' → i' < j' → j' ≤ k → ∀ p p' : Fin 2 → ℂ, p = (((4 : ℝ) ^ (-1 / (m : ℝ)) : ℝ) * wr m k (j - k) : ℂ) • ![1, ze m ^ l] →
      p' = ![wr m k ((i' + j') / 2 - k) * ((Real.cos (dl' k i' j') ^ (2 / (m : ℝ)) : ℝ) : ℂ), ze m ^ l' * wr m k ((i' + j' - k) / 2) * ((Real.sin (dl' k i' j') ^ (2 / (m : ℝ)) : ℝ) : ℂ)] →
      Nn p = Nn p' → Pp m p = Pp m p' → False := by
    intro j l i' j' l' h1 h2 h3 p p' hp hp' hN hP
    have a := r3_NP (m := m) hm0 hk j l
    have b := (r4_NP hm0 hk l' h1 h2 h3 p' hp').2
    rw [← hp] at a
    rw [← hN, ← hP, a.2.1, a.2.2] at b
    refine mul_ne_zero (ep_ne k i') (ep_ne k j') (b.symm.trans ?_); ring
  cases H with
  | r1 => cases H' with
    | r1 => rfl
    | r2 j h1 h2 => rw [P1, (r2_NP hm0 hk j).2] at hP; exact absurd hP.symm (ep_ne _ _)
    | r3 j l h1 h2 => rw [N1] at hN; exact absurd hN.symm (N3 j l)
    | r4 i j l h1 h2 h3 => rw [N1] at hN; exact absurd hN.symm (N4 i j l h1 h2 h3)
  | r2 j h1 h2 => cases H' with
    | r1 => rw [P1, (r2_NP hm0 hk j).2] at hP; exact absurd hP (ep_ne _ _)
    | r2 j' h1' h2' => rw [(r2_NP hm0 hk j).2, (r2_NP hm0 hk j').2] at hP; rw [ep_inj hk h1 h2 h1' h2' hP]
    | r3 j' l h1' h2' => rw [(r2_NP hm0 hk j).1] at hN; exact absurd hN.symm (N3 j' l)
    | r4 i j' l h1' h2' h3' => rw [(r2_NP hm0 hk j).1] at hN; exact absurd hN.symm (N4 i j' l h1' h2' h3')
  | r3 j l h1 h2 => cases H' with
    | r1 => rw [N1] at hN; exact absurd hN (N3 j l)
    | r2 j' h1' h2' => rw [(r2_NP hm0 hk j').1] at hN; exact absurd hN (N3 j l)
    | r3 j' l' h1' h2' =>
      have a := r3_NP (m := m) hm0 hk j l
      have b := r3_NP (m := m) hm0 hk j' l'
      have h3 := N3 j l
      rw [a.2.1, b.2.1] at hP
      obtain rfl := ep_inj hk h1 h2 h1' h2' (by linear_combination 2 * hP)
      rw [a.1] at h3
      rw [a.1, b.1] at hN
      have h4 := mul_left_cancel₀ (left_ne_zero_of_mul h3) hN
      have h5 : ze m ^ (l - 1) = ze m ^ (l' - 1) := by rw [zpow_sub_one₀ (ze_ne m), zpow_sub_one₀ (ze_ne m), h4]
      rw [(sD_eq_iff _ _).mpr h4, (sD_eq_iff _ _).mpr h5]
    | r4 i' j' l' h1' h2' h3' => exact (D34 j l i' j' l' h1' h2' h3' _ _ rfl rfl hN hP).elim
  | r4 i j l h1 h2 h3 => cases H' with
    | r1 => rw [N1] at hN; exact absurd hN (N4 i j l h1 h2 h3)
    | r2 j' h1' h2' => rw [(r2_NP hm0 hk j').1] at hN; exact absurd hN (N4 i j l h1 h2 h3)
    | r3 j' l' h1' h2' => exact (D34 j' l' i j l h1 h2 h3 _ _ rfl rfl hN.symm hP.symm).elim
    | r4 i' j' l' h1' h2' h3' =>
      have a := r4_NP (m := m) hm0 hk l h1 h2 h3 _ rfl
      have b := r4_NP (m := m) hm0 hk l' h1' h2' h3' _ rfl
      have e1 : ep k i + ep k j = ep k i' + ep k j' := by linear_combination 2 * (a.1.symm.trans (hP.trans b.1))
      have e2 : ep k i * ep k j = ep k i' * ep k j' := by
        exact a.2.symm.trans (Eq.trans (congrArg₂ (fun P N : ℂ => P ^ 2 - 4 * N ^ m) hP hN) b.2)
      have e3 : (ep k i - ep k i') * (ep k i - ep k j') = 0 := by linear_combination (ep k i) * e1 - e2
      have hij : i = i' ∧ j = j' := by
        rcases mul_eq_zero.mp e3 with h | h
        · have h4 := sub_eq_zero.mp h
          exact ⟨ep_inj hk h1 (by omega) h1' (by omega) h4, ep_inj hk (by omega) h3 (by omega) h3' (by rw [h4] at e1; exact add_left_cancel e1)⟩
        · have h4 := sub_eq_zero.mp h
          have h5 := ep_inj hk h1 (by omega) (by omega) h3' h4
          have h6 := ep_inj hk (by omega) h3 h1' (by omega) (by rw [h4, add_comm] at e1; exact add_right_cancel e1)
          omega
      obtain ⟨rfl, rfl⟩ := hij
      have h7 := r4_ne (m := m) hk h1 h2 h3
      have h8 := mul_left_cancel₀ h7.1 (show wr m k ((i + j) / 2 - k) * ((Real.cos (dl' k i j) ^ (2 / (m : ℝ)) : ℝ) : ℂ) * (ze m ^ l * wr m k ((i + j - k) / 2) * ((Real.sin (dl' k i j) ^ (2 / (m : ℝ)) : ℝ) : ℂ)) = _ * _ from hN)
      rw [mul_assoc, mul_assoc] at h8
      have h4 := mul_right_cancel₀ h7.2 h8
      have h5 : ze m ^ (l - 1) = ze m ^ (l' - 1) := by rw [zpow_sub_one₀ (ze_ne m), zpow_sub_one₀ (ze_ne m), h4]
      rw [(sD_eq_iff _ _).mpr h4, (sD_eq_iff _ _).mpr h5]

/-- the stabilizer of the point is `W_(Fix v_0)` -/
theorem Row.stab (hm : 3 ≤ m) (hk : k ≠ 0) {v : Fin (k + 1) → Dih m} {p : Fin 2 → ℂ} (H : Row m k v p) (g : Dih m) :
    mat g *ᵥ p = p ↔ ∀ y : Fin 2 → ℂ, mat (v 0) *ᵥ y = y → mat g *ᵥ y = y := by
  have hm0 : m ≠ 0 := by omega
  have rot1 : ∀ {g : Dih m} {a b z w : ℂ}, a * b = 1 → mat g = !![a, 0; 0, b] → z ≠ 0 → mat g *ᵥ ![z, w] = ![z, w] → g = 1 := by
    intro g a b z w hab hg hz h
    rw [hg, mv2] at h
    have h1 := congrFun h 0
    simp only [Matrix.cons_val_zero, zero_mul, add_zero] at h1
    have ha : a = 1 := mul_right_cancel₀ hz (by rw [h1, one_mul])
    rw [ha, one_mul] at hab
    exact mat_inj (by rw [hg, ha, hab, ComplexParking.mat_one, Matrix.one_fin_two])
  have free : ∀ {z w : ℂ}, v 0 = 1 → z ≠ 0 → z ^ m ≠ w ^ m → p = ![z, w] → (mat g *ᵥ p = p ↔ ∀ y : Fin 2 → ℂ, mat (v 0) *ᵥ y = y → mat g *ᵥ y = y) := by
    intro z w hv hz hzw hp
    rw [hv, hp]
    constructor
    · intro h
      have : g = 1 := by
        rcases el_cases hm g with ⟨a, b, hab, hg⟩ | ⟨l, rfl⟩
        · exact rot1 hab hg hz h
        · rw [sD_vec] at h
          have h1 := congrFun h 0
          simp only [Matrix.cons_val_zero] at h1
          exact absurd (by rw [← h1, mul_pow, inv_pow, ze_zpow, inv_one, one_mul]) hzw
      rw [this]; exact fun _ h => h
    · intro h; exact h _ (by rw [ComplexParking.mat_one, one_mulVec])
  cases H with
  | r1 =>
    have e : (![0, 0] : Fin 2 → ℂ) = 0 := by funext i; fin_cases i <;> rfl
    rw [e, mulVec_zero]
    refine ⟨fun _ y hy => ?_, fun _ => rfl⟩
    have hy : mat (cD m) *ᵥ y = y := by simpa [one] using hy
    rw [v2 y, cD_vec] at hy
    have h0 := congrFun hy 0
    have h1 := congrFun hy 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have h3 : ze m - 1 ≠ 0 := sub_ne_zero.mpr (ze_one hm)
    have y1 : y 1 = 0 := (mul_eq_zero.mp (show (ze m - 1) * y 1 = 0 by linear_combination h1)).resolve_left h3
    have y0 : y 0 = 0 := (mul_eq_zero.mp (show (ze m - 1) * y 0 = 0 by
      have h4 := ze_ne m
      field_simp at h0; linear_combination -h0)).resolve_left h3
    have : y = 0 := by rw [v2 y, y0, y1]; exact e
    rw [this, mulVec_zero]
  | r2 j h1 h2 =>
    refine free (z := wr m k (j - k)) (w := 0) ?_ (wr_ne _ _ _) (by rw [zero_pow hm0]; exact pow_ne_zero _ (wr_ne _ _ _)) (by simp)
    exact one_off _ (by rw [Fin.val_zero]; omega)
  | r3 j l h1 h2 =>
    have hv : two k 0 j (sD m l) (sD m (l - 1)) 0 = sD m l := by simp [two]
    rw [hv]
    set K : ℂ := (((4 : ℝ) ^ (-1 / (m : ℝ)) : ℝ) * wr m k (j - k) : ℂ) with hK
    have hK0 : K ≠ 0 := mul_ne_zero (by exact_mod_cast (Real.rpow_pos_of_pos (by norm_num) _).ne') (wr_ne _ _ _)
    have e : K • (![1, ze m ^ l] : Fin 2 → ℂ) = ![K, K * ze m ^ l] := by simp
    rw [e]
    constructor
    · intro h
      rcases el_cases hm g with ⟨a, b, hab, hg⟩ | ⟨l', rfl⟩
      · rw [rot1 hab hg hK0 h]; intro y _; rw [ComplexParking.mat_one, one_mulVec]
      · rw [sD_vec] at h
        have h1 := congrFun h 1
        simp only [Matrix.cons_val_one] at h1
        rw [mul_comm] at h1
        rw [(sD_eq_iff _ _).mpr (mul_left_cancel₀ hK0 h1)]; exact fun _ h => h
    · intro h
      refine h _ ?_
      rw [sD_vec, mul_comm K, inv_mul_cancel_left₀ (ze_zpow_ne l)]
  | r4 i j l h1 h2 h3 =>
    obtain ⟨e1, e2⟩ := r4_zw (m := m) hm0 hk l h1 h2 h3
    refine free ?_ (r4_ne (m := m) hk h1 h2 h3).1 (fun h => ?_) rfl
    · exact two_off _ (by rw [Fin.val_zero]; omega) (by rw [Fin.val_zero]; omega)
    · have h' := e1.symm.trans (h.trans e2)
      have hcs : (Real.cos (dl' k i j) : ℂ) ^ 2 + (Real.sin (dl' k i j) : ℂ) ^ 2 = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq (dl' k i j)
      exact ep_ne k ((i + j) / 2) (by linear_combination h' - ep k ((i + j) / 2) * hcs)

/-! ### The tuples -/
/-- a tuple with the product `c` and the length sum 2 stands in the table -/
theorem row_of (hm : 3 ≤ m) {v : Fin (k + 1) → Dih m} (h1 : (List.ofFn v).prod = cD m) (h2 : ∑ i, (1 - mat (v i)).rank = 2) : ∃ p, Row m k v p := by
  have h0 : ∃ i, v i ≠ 1 := by
    by_contra h; push Not at h
    exact c_ne_one hm (by rw [← h1, prod_ones v h])
  have hr : ∀ i, v i ≠ 1 → 1 ≤ (1 - mat (v i)).rank := fun i hi => Nat.one_le_iff_ne_zero.mpr fun h => hi (rank_zero_imp h)
  by_cases h3 : ∃ i j : Fin (k + 1), i < j ∧ v i ≠ 1 ∧ v j ≠ 1
  · obtain ⟨i, j, hij, hi, hj⟩ := h3
    have h4 : ∀ x, x ≠ i → x ≠ j → v x = 1 := by
      intro x hx hx'
      by_contra h
      have h5 : ∑ y ∈ ({x, i, j} : Finset (Fin (k + 1))), (1 - mat (v y)).rank ≤ ∑ y, (1 - mat (v y)).rank := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      rw [Finset.sum_insert (by simp [hx, hx']), Finset.sum_pair hij.ne, h2] at h5
      have := hr x h; have := hr i hi; have := hr j hj; omega
    have h5 : (1 - mat (v i)).rank = 1 ∧ (1 - mat (v j)).rank = 1 := by
      have h5 : ∑ y ∈ ({i, j} : Finset (Fin (k + 1))), (1 - mat (v y)).rank ≤ ∑ y, (1 - mat (v y)).rank := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      rw [Finset.sum_pair hij.ne, h2] at h5
      have := hr i hi; have := hr j hj; omega
    have h6 := h1
    rw [prod_pair v i j hij h4] at h6
    obtain ⟨l, hl⟩ : ∃ l, v i = sD m l := by
      rcases el_cases hm (v i) with ⟨a, b, hab, hg⟩ | h
      · have := rank_rot hab hg hi; omega
      · exact h
    have h7 : v j = sD m (l - 1) := by
      rw [hl, ← ss l] at h6; exact mul_left_cancel h6
    have h8 : v = two k i j (sD m l) (sD m (l - 1)) := by
      funext x
      by_cases hx : x = i
      · rw [two_fst _ (by rw [hx]), hx, hl]
      · by_cases hx' : x = j
        · rw [two_snd hij _ (by rw [hx']), hx', h7]
        · rw [two_off _ (fun h => hx (Fin.ext h)) (fun h => hx' (Fin.ext h)), h4 x hx hx']
    have hij' : (i : ℕ) < j := hij
    rcases Nat.eq_zero_or_pos (i : ℕ) with h9 | h9
    · rw [h8, h9]; exact ⟨_, Row.r3 j l (by omega) (by omega)⟩
    · rw [h8]; exact ⟨_, Row.r4 i j l h9 hij (by omega)⟩
  · push Not at h3
    obtain ⟨i, hi⟩ := h0
    have h4 : ∀ x, x ≠ i → v x = 1 := by
      intro x hx
      rcases lt_or_gt_of_ne hx with h | h
      · by_contra h5; exact hi (h3 x i h h5)
      · exact h3 i x h hi
    have h5 : v i = cD m := by rw [← h1, prod_single v i h4]
    have h8 : v = one k i (cD m) := by
      funext x
      by_cases hx : x = i
      · rw [one_at _ (by rw [hx]), hx, h5]
      · rw [one_off _ (fun h => hx (Fin.ext h)), h4 x hx]
    rcases Nat.eq_zero_or_pos (i : ℕ) with h9 | h9
    · rw [h8, h9]; exact ⟨_, Row.r1⟩
    · rw [h8]; exact ⟨_, Row.r2 i h9 (by omega)⟩

theorem one_prod (hm : 3 ≤ m) {j : ℕ} (hj : j ≤ k) : (List.ofFn (one k j (cD m))).prod = cD m ∧ ∑ i, (1 - mat (one k j (cD m) i)).rank = 2 := by
  constructor
  · rw [prod_single _ ⟨j, by omega⟩ fun x hx => one_off _ fun h => hx (Fin.ext h), one_at ⟨j, _⟩ rfl]
  · rw [Finset.sum_eq_single (⟨j, by omega⟩ : Fin (k + 1)) (fun x _ hx => by rw [one_off _ fun h => hx (Fin.ext h), rank_one]) (fun h => absurd (Finset.mem_univ _) h), one_at ⟨j, _⟩ rfl, rank_c hm]

theorem two_prod {i j : ℕ} (hij : i < j) (hj : j ≤ k) (l : ℤ) : (List.ofFn (two k i j (sD m l) (sD m (l - 1)))).prod = cD m ∧ ∑ x, (1 - mat (two k i j (sD m l) (sD m (l - 1)) x)).rank = 2 := by
  constructor
  · rw [prod_pair _ ⟨i, by omega⟩ ⟨j, by omega⟩ hij fun x hx hx' => two_off _ (fun h => hx (Fin.ext h)) fun h => hx' (Fin.ext h), two_fst ⟨i, _⟩ rfl, two_snd hij ⟨j, _⟩ rfl, ss]
  · rw [Finset.sum_eq_add (⟨i, by omega⟩ : Fin (k + 1)) ⟨j, by omega⟩ (fun h => hij.ne (congrArg Fin.val h))
      (fun x _ hx => by rw [two_off _ (fun h => hx.1 (Fin.ext h)) fun h => hx.2 (Fin.ext h), rank_one]) (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h),
      two_fst ⟨i, _⟩ rfl, two_snd hij ⟨j, _⟩ rfl, rank_s, rank_s]

theorem Row.tuple (hm : 3 ≤ m) {v : Fin (k + 1) → Dih m} {p : Fin 2 → ℂ} (H : Row m k v p) : (List.ofFn v).prod = cD m ∧ ∑ i, (1 - mat (v i)).rank = 2 := by
  cases H with
  | r1 => exact one_prod hm (Nat.zero_le _)
  | r2 j h1 h2 => exact one_prod hm h2
  | r3 j l h1 h2 => exact two_prod (by omega) h2 l
  | r4 i j l h1 h2 h3 => exact two_prod h2 h3 l

/-- **each tuple has one point** -/
theorem Row.uniq (hm : 3 ≤ m) {v v' : Fin (k + 1) → Dih m} {p p' : Fin 2 → ℂ} (H : Row m k v p) (H' : Row m k v' p') (hv : v = v') : p = p' := by
  have oo : ∀ {j j' : ℕ}, j ≤ k → one k j (cD m) = one k j' (cD m) → j = j' := by
    intro j j' hj h
    by_contra hne
    have := congrFun h ⟨j, by omega⟩
    rw [one_at ⟨j, _⟩ rfl, one_off ⟨j, _⟩ hne] at this; exact c_ne_one hm this
  have ot : ∀ {j a b : ℕ} {l : ℤ}, a ≤ k → one k j (cD m) = two k a b (sD m l) (sD m (l - 1)) → False := by
    intro j a b l ha h
    have := congrFun h ⟨a, by omega⟩
    rw [two_fst ⟨a, _⟩ rfl] at this
    by_cases hj : a = j
    · rw [one_at ⟨a, _⟩ hj] at this; exact s_ne_c l this.symm
    · rw [one_off ⟨a, _⟩ hj] at this; exact s_ne_one l this.symm
  have tt : ∀ {a b a' b' : ℕ} {l l' : ℤ}, a < b → b ≤ k → a' < b' → b' ≤ k → two k a b (sD m l) (sD m (l - 1)) = two k a' b' (sD m l') (sD m (l' - 1)) → a = a' ∧ b = b' ∧ ze m ^ l = ze m ^ l' := by
    intro a b a' b' l l' h1 h2 h3 h4 h
    have m1 : ∀ x : ℕ, x ≤ k → (x = a ∨ x = b) → x = a' ∨ x = b' := by
      intro x hx h5
      by_contra h6; push Not at h6
      have := congrFun h ⟨x, by omega⟩
      rw [two_off ⟨x, by omega⟩ h6.1 h6.2] at this
      rcases h5 with h5 | h5
      · rw [two_fst ⟨x, _⟩ h5] at this; exact s_ne_one _ this
      · rw [two_snd h1 ⟨x, _⟩ h5] at this; exact s_ne_one _ this
    have e1 := m1 a (by omega) (Or.inl rfl)
    have e2 := m1 b h2 (Or.inr rfl)
    have e3 : a = a' ∧ b = b' := by omega
    refine ⟨e3.1, e3.2, (sD_eq_iff _ _).mp ?_⟩
    have := congrFun h ⟨a, by omega⟩
    rwa [two_fst ⟨a, _⟩ rfl, two_fst ⟨a, _⟩ e3.1] at this
  cases H with
  | r1 => cases H' with
    | r1 => rfl
    | r2 j h1 h2 => have := oo (Nat.zero_le _) hv; omega
    | r3 j l h1 h2 => exact (ot (Nat.zero_le _) hv).elim
    | r4 i j l h1 h2 h3 => exact (ot (by omega) hv).elim
  | r2 j h1 h2 => cases H' with
    | r1 => have := oo h2 hv; omega
    | r2 j' h1' h2' => rw [oo h2 hv]
    | r3 j' l h1' h2' => exact (ot (Nat.zero_le _) hv).elim
    | r4 i j' l h1' h2' h3' => exact (ot (by omega) hv).elim
  | r3 j l h1 h2 => cases H' with
    | r1 => exact (ot (Nat.zero_le _) hv.symm).elim
    | r2 j' h1' h2' => exact (ot (Nat.zero_le _) hv.symm).elim
    | r3 j' l' h1' h2' => obtain ⟨-, rfl, h⟩ := tt (by omega) h2 (by omega) h2' hv; rw [h]
    | r4 i' j' l' h1' h2' h3' => have := (tt (by omega) h2 h2' h3' hv).1; omega
  | r4 i j l h1 h2 h3 => cases H' with
    | r1 => exact (ot (by omega) hv.symm).elim
    | r2 j' h1' h2' => exact (ot (by omega) hv.symm).elim
    | r3 j' l' h1' h2' => have := (tt h2 h3 (by omega) h2' hv).1; omega
    | r4 i' j' l' h1' h2' h3' => obtain ⟨rfl, rfl, h⟩ := tt h2 h3 h2' h3' hv; rw [h]

end facts

section rot

variable {m K : ℕ}

theorem cos_eq {u u' x : Dih m} (h : ∀ y : Fin 2 → ℂ, mat x *ᵥ y = y → mat (u'⁻¹ * u) *ᵥ y = y) : cosetFix u x = cosetFix u' x := by
  ext g; constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨u'⁻¹ * u * t, fun y hy => by rw [mat_mulVec, ht y hy, h y hy], by group⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨(u'⁻¹ * u)⁻¹ * t, fun y hy => by rw [mat_mulVec, ht y hy, mat_inv_mulVec (h y hy)], by group⟩

theorem cos_imp {u u' x x' : Dih m} (h : cosetFix u x = cosetFix u' x') : ∀ y : Fin 2 → ℂ, mat x' *ᵥ y = y → mat (u'⁻¹ * u) *ᵥ y = y := by
  intro y hy
  obtain ⟨t, ht, h1⟩ := h ▸ mem_cosetFix_self u x
  rw [h1, inv_mul_cancel_left]; exact ht y hy

theorem cos_act (w u x : Dih m) : {g | ∃ t ∈ cosetFix u x, g = w * t} = cosetFix (w * u) x := by
  ext g; constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, by group⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨u * t, ⟨t, ht, rfl⟩, by group⟩

theorem cos_gen (u x b : Dih m) : {g | ∃ t ∈ cosetFix u x, g = t * b⁻¹} = cosetFix (u * b⁻¹) (b * x * b⁻¹) := by
  have key : ∀ t : Dih m, (∀ y : Fin 2 → ℂ, mat x *ᵥ y = y → mat t *ᵥ y = y) → ∀ y : Fin 2 → ℂ, mat (b * x * b⁻¹) *ᵥ y = y → mat (b * t * b⁻¹) *ᵥ y = y := by
    intro t ht y hy
    have h1 : mat x *ᵥ (mat b⁻¹ *ᵥ y) = mat b⁻¹ *ᵥ y := by
      conv_rhs => rw [← hy]
      rw [← mat_mulVec, ← mat_mulVec]; congr 2; group
    rw [mat_mulVec, mat_mulVec, ht _ h1, ← mat_mulVec, mul_inv_cancel, ComplexParking.mat_one, one_mulVec]
  ext g; constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨b * t * b⁻¹, key t ht, by group⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨u * (b⁻¹ * t * b), ⟨_, fun y hy => ?_, rfl⟩, by group⟩
    have h1 : mat (b * x * b⁻¹) *ᵥ (mat b *ᵥ y) = mat b *ᵥ y := by
      rw [← mat_mulVec, show b * x * b⁻¹ * b = b * x by group, mat_mulVec, hy]
    rw [mat_mulVec, mat_mulVec, ht _ h1, ← mat_mulVec, inv_mul_cancel, ComplexParking.mat_one, one_mulVec]

/-- the new tuple `(b v_0 b⁻¹, b, v_1, ..., v_(k-1))` -/
def nt (b : Dih m) (v : Fin (K + 2) → Dih m) : Fin (K + 2) → Dih m := Fin.cons (b * v 0 * b⁻¹) (Fin.cons b fun i : Fin K => v i.succ.castSucc)

theorem nt_eq {b : Dih m} {v v' : Fin (K + 2) → Dih m} (h0 : b * v 0 * b⁻¹ = v' 0) (h1 : v' 1 = b) (h2 : ∀ t : Fin K, v t.succ.castSucc = v' t.succ.succ) : nt b v = v' := by
  funext x
  refine Fin.cases h0 (fun x => ?_) x
  refine Fin.cases ?_ (fun t => ?_) x
  · exact h1.symm
  · exact h2 t

/-- **the rotation in the table**: `b⁻¹ p' = ω_0 p` for the point `p'` of the new tuple -/
theorem Row.gen {v : Fin (K + 1 + 1) → Dih m} {p : Fin 2 → ℂ} (H : Row m (K + 1) v p) :
    ∃ p', Row m (K + 1) (nt (cD m * v (Fin.last _) * (cD m)⁻¹) v) p' ∧ mat (cD m * v (Fin.last _) * (cD m)⁻¹)⁻¹ *ᵥ p' = om (K + 1) m • p := by
  have hk : K + 1 ≠ 0 := by omega
  have b1 : ∀ {v : Fin (K + 1 + 1) → Dih m}, v (Fin.last _) = 1 → cD m * v (Fin.last _) * (cD m)⁻¹ = 1 := fun h => by rw [h]; group
  have v0 : ((0 : Fin (K + 1 + 1)) : ℕ) = 0 := rfl
  have v1 : ((1 : Fin (K + 1 + 1)) : ℕ) = 1 := by simp
  have vl : ((Fin.last (K + 1) : Fin (K + 1 + 1)) : ℕ) = K + 1 := rfl
  have va : ∀ t : Fin K, ((t.succ.castSucc : Fin (K + 1 + 1)) : ℕ) = t + 1 := fun t => rfl
  have vb : ∀ t : Fin K, ((t.succ.succ : Fin (K + 1 + 1)) : ℕ) = t + 2 := fun t => rfl
  cases H with
  | r1 =>
    rw [b1 (one_off _ (by rw [vl]; omega))]
    refine ⟨![0, 0], ?_, ?_⟩
    · rw [nt_eq (v' := one (K + 1) 0 (cD m)) (by rw [one_at _ v0]; group) (one_off _ (by rw [v1]; omega))
        (fun t => by rw [one_off _ (by rw [va]; omega), one_off _ (by rw [vb]; omega)])]
      exact Row.r1
    · rw [inv_one, ComplexParking.mat_one, one_mulVec]; simp
  | r2 j h1 h2 =>
    rcases Nat.lt_or_ge j (K + 1) with h | h
    · rw [b1 (one_off _ (by rw [vl]; omega))]
      refine ⟨wr m (K + 1) (((j + 1 : ℕ) : ℝ) - ((K + 1 : ℕ) : ℝ)) • ![1, 0], ?_, ?_⟩
      · rw [nt_eq (v' := one (K + 1) (j + 1) (cD m)) (by rw [one_off _ (by rw [v0]; omega), one_off _ (by rw [v0]; omega)]; group) (one_off _ (by rw [v1]; omega))
          (fun t => by
            by_cases ht : (t : ℕ) + 1 = j
            · rw [one_at _ (by rw [va]; exact ht), one_at _ (by rw [vb]; omega)]
            · rw [one_off _ (by rw [va]; exact ht), one_off _ (by rw [vb]; omega)])]
        exact Row.r2 (j + 1) (by omega) (by omega)
      · rw [inv_one, ComplexParking.mat_one, one_mulVec, om_eq, smul_smul, ← wr_add]; congr 2; push_cast; ring
    · obtain rfl : j = K + 1 := by omega
      rw [one_at _ vl, mul_inv_cancel_right]
      refine ⟨wr m (K + 1) (((1 : ℕ) : ℝ) - ((K + 1 : ℕ) : ℝ)) • ![1, 0], ?_, ?_⟩
      · rw [nt_eq (v' := one (K + 1) 1 (cD m)) (by rw [one_off _ (by rw [v0]; omega), one_off _ (by rw [v0]; omega)]; group) (one_at _ v1)
          (fun t => by rw [one_off _ (by rw [va]; have := t.2; omega), one_off _ (by rw [vb]; omega)])]
        exact Row.r2 1 le_rfl (by omega)
      · have h3 : mat (cD m) *ᵥ (om (K + 1) m • wr m (K + 1) (((K + 1 : ℕ) : ℝ) - ((K + 1 : ℕ) : ℝ)) • (![1, 0] : Fin 2 → ℂ)) = wr m (K + 1) (((1 : ℕ) : ℝ) - ((K + 1 : ℕ) : ℝ)) • ![1, 0] := by
          rw [om_eq, smul_smul, ← wr_add]
          have e : ∀ L : ℂ, L • (![1, 0] : Fin 2 → ℂ) = ![L, 0] := fun L => by simp
          rw [e, e, cD_vec, mul_zero]
          congr 1
          rw [inv_mul_eq_iff_eq_mul₀ (ze_ne m), ze_eq hk, ← wr_add]; congr 1; push_cast; ring
        rw [← h3, ← mat_mulVec, inv_mul_cancel, ComplexParking.mat_one, one_mulVec]
  | r3 j l h1 h2 =>
    rcases Nat.lt_or_ge j (K + 1) with h | h
    · rw [b1 (two_off _ (by rw [vl]; omega) (by rw [vl]; omega))]
      refine ⟨((((4 : ℝ) ^ (-1 / (m : ℝ)) : ℝ) * wr m (K + 1) (((j + 1 : ℕ) : ℝ) - ((K + 1 : ℕ) : ℝ))) • ![1, ze m ^ l]), ?_, ?_⟩
      · rw [nt_eq (v' := two (K + 1) 0 (j + 1) (sD m l) (sD m (l - 1))) (by rw [two_fst _ v0, two_fst _ v0]; group) (two_off _ (by rw [v1]; omega) (by rw [v1]; omega))
          (fun t => by
            by_cases ht : (t : ℕ) + 1 = j
            · rw [two_snd (by omega) _ (by rw [va]; exact ht), two_snd (by omega) _ (by rw [vb]; omega)]
            · rw [two_off _ (by rw [va]; omega) (by rw [va]; exact ht), two_off _ (by rw [vb]; omega) (by rw [vb]; omega)])]
        exact Row.r3 (j + 1) l (by omega) (by omega)
      · rw [inv_one, ComplexParking.mat_one, one_mulVec, om_eq, smul_smul, mul_left_comm, ← wr_add]; congr 3; push_cast; ring
    · obtain rfl : j = K + 1 := by omega
      rw [two_snd (by omega) _ vl, cs, show l - 1 + 2 = l + 1 by ring, sinv]
      refine ⟨((((4 : ℝ) ^ (-1 / (m : ℝ)) : ℝ) * wr m (K + 1) (((1 : ℕ) : ℝ) - ((K + 1 : ℕ) : ℝ))) • ![1, ze m ^ (l + 2)]), ?_, ?_⟩
      · rw [nt_eq (v' := two (K + 1) 0 1 (sD m (l + 2)) (sD m (l + 2 - 1))) (by rw [two_fst _ v0, two_fst _ v0, sss]) (by rw [two_snd (by omega) _ v1]; congr 1; ring)
          (fun t => by rw [two_off _ (by rw [va]; omega) (by rw [va]; have := t.2; omega), two_off _ (by rw [vb]; omega) (by rw [vb]; omega)])]
        exact Row.r3 1 (l + 2) le_rfl (by omega)
      · have h0 := ze_ne m
        have h3 := ze_zpow_ne (m := m) l
        have e : ∀ (L a : ℂ), L • (![1, a] : Fin 2 → ℂ) = ![L, L * a] := fun L a => by simp
        have h4 : wr m (K + 1) (((1 : ℕ) : ℝ) - ((K + 1 : ℕ) : ℝ)) * ze m = wr m (K + 1) 1 * wr m (K + 1) (((K + 1 : ℕ) : ℝ) - ((K + 1 : ℕ) : ℝ)) := by
          rw [ze_eq hk, ← wr_add, ← wr_add]; congr 1; push_cast; ring
        rw [smul_smul, om_eq, e, e, sD_vec, mul_left_comm (wr m (K + 1) 1), ← h4, zpow_add₀ h0, zpow_add₀ h0]
        funext i; fin_cases i
        · simp only [Fin.zero_eta, Matrix.cons_val_zero, zpow_one]; field_simp
        · simp only [Fin.mk_one, Matrix.cons_val_one, zpow_one]; ring
  | r4 i j l h1 h2 h3 =>
    rcases Nat.lt_or_ge j (K + 1) with h | h
    · rw [b1 (two_off _ (by rw [vl]; omega) (by rw [vl]; omega))]
      refine ⟨![wr m (K + 1) ((((i + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ)) / 2 - ((K + 1 : ℕ) : ℝ)) * ((Real.cos (Real.pi * (((j + 1 : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ)) / (2 * ((K + 1 : ℕ) : ℝ))) ^ (2 / (m : ℝ)) : ℝ) : ℂ),
          ze m ^ l * wr m (K + 1) ((((i + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) - ((K + 1 : ℕ) : ℝ)) / 2) * ((Real.sin (Real.pi * (((j + 1 : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ)) / (2 * ((K + 1 : ℕ) : ℝ))) ^ (2 / (m : ℝ)) : ℝ) : ℂ)], ?_, ?_⟩
      · rw [nt_eq (v' := two (K + 1) (i + 1) (j + 1) (sD m l) (sD m (l - 1))) (by rw [two_off _ (by rw [v0]; omega) (by rw [v0]; omega), two_off _ (by rw [v0]; omega) (by rw [v0]; omega)]; group)
          (two_off _ (by rw [v1]; omega) (by rw [v1]; omega))
          (fun t => by
            by_cases ht : (t : ℕ) + 1 = i
            · rw [two_fst _ (by rw [va]; exact ht), two_fst _ (by rw [vb]; omega)]
            · by_cases ht' : (t : ℕ) + 1 = j
              · rw [two_snd h2 _ (by rw [va]; exact ht'), two_snd (by omega) _ (by rw [vb]; omega)]
              · rw [two_off _ (by rw [va]; exact ht) (by rw [va]; exact ht'), two_off _ (by rw [vb]; omega) (by rw [vb]; omega)])]
        exact Row.r4 (i + 1) (j + 1) l (by omega) (by omega) (by omega)
      · rw [inv_one, ComplexParking.mat_one, one_mulVec, om_eq]
        have a1 : ((i + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) = (i : ℝ) + j + 2 := by push_cast; ring
        have a2 : ((j + 1 : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ) = (j : ℝ) - i := by push_cast; ring
        rw [a1, a2, show ((i : ℝ) + j + 2) / 2 - ((K + 1 : ℕ) : ℝ) = 1 + ((i + j) / 2 - ((K + 1 : ℕ) : ℝ)) by ring, show ((i : ℝ) + j + 2 - ((K + 1 : ℕ) : ℝ)) / 2 = 1 + (i + j - ((K + 1 : ℕ) : ℝ)) / 2 by ring, wr_add, wr_add]
        have sv : ∀ L a b : ℂ, L • (![a, b] : Fin 2 → ℂ) = ![L * a, L * b] := fun L a b => by simp
        rw [sv]; congr 1
        · ring
        · congr 1; ring
    · obtain rfl : j = K + 1 := by omega
      rw [two_snd h2 _ vl, cs, show l - 1 + 2 = l + 1 by ring, sinv]
      refine ⟨![wr m (K + 1) ((((1 : ℕ) : ℝ) + ((i + 1 : ℕ) : ℝ)) / 2 - ((K + 1 : ℕ) : ℝ)) * ((Real.cos (Real.pi * (((i + 1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / (2 * ((K + 1 : ℕ) : ℝ))) ^ (2 / (m : ℝ)) : ℝ) : ℂ),
          ze m ^ (l + 1) * wr m (K + 1) ((((1 : ℕ) : ℝ) + ((i + 1 : ℕ) : ℝ) - ((K + 1 : ℕ) : ℝ)) / 2) * ((Real.sin (Real.pi * (((i + 1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / (2 * ((K + 1 : ℕ) : ℝ))) ^ (2 / (m : ℝ)) : ℝ) : ℂ)], ?_, ?_⟩
      · rw [nt_eq (v' := two (K + 1) 1 (i + 1) (sD m (l + 1)) (sD m (l + 1 - 1))) (by rw [two_off _ (by rw [v0]; omega) (by rw [v0]; omega), two_off _ (by rw [v0]; omega) (by rw [v0]; omega)]; group)
          (two_fst _ v1)
          (fun t => by
            by_cases ht : (t : ℕ) + 1 = i
            · rw [two_fst _ (by rw [va]; exact ht), two_snd (by omega) _ (by rw [vb]; omega)]; congr 1; ring
            · rw [two_off _ (by rw [va]; exact ht) (by rw [va]; have := t.2; omega), two_off _ (by rw [vb]; omega) (by rw [vb]; omega)])]
        exact Row.r4 1 (i + 1) (l + 1) le_rfl (by omega) (by omega)
      · have h0 := ze_ne m
        have h4 := ze_zpow_ne (m := m) l
        have hK : ((K + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hk
        have a2 : Real.pi * (((i + 1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / (2 * ((K + 1 : ℕ) : ℝ)) = Real.pi / 2 - Real.pi * (((K + 1 : ℕ) : ℝ) - i) / (2 * ((K + 1 : ℕ) : ℝ)) := by
          rw [show ((i + 1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) = i by push_cast; ring]; field_simp; ring
        have a3 : wr m (K + 1) ((((1 : ℕ) : ℝ) + ((i + 1 : ℕ) : ℝ) - ((K + 1 : ℕ) : ℝ)) / 2) = wr m (K + 1) 1 * wr m (K + 1) ((i + ((K + 1 : ℕ) : ℝ)) / 2 - ((K + 1 : ℕ) : ℝ)) := by
          rw [← wr_add]; congr 1; push_cast; ring
        have a4 : ze m * wr m (K + 1) ((((1 : ℕ) : ℝ) + ((i + 1 : ℕ) : ℝ)) / 2 - ((K + 1 : ℕ) : ℝ)) = wr m (K + 1) 1 * wr m (K + 1) ((i + ((K + 1 : ℕ) : ℝ) - ((K + 1 : ℕ) : ℝ)) / 2) := by
          rw [ze_eq hk, ← wr_add, ← wr_add]; congr 1; push_cast; ring
        rw [a2, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, sD_vec, om_eq]
        have h5 : ze m ^ (l + 1) ≠ 0 := ze_zpow_ne _
        have sv : ∀ L a b : ℂ, L • (![a, b] : Fin 2 → ℂ) = ![L * a, L * b] := fun L a b => by simp
        rw [sv]; congr 1
        · rw [mul_assoc (ze m ^ (l + 1)), inv_mul_cancel_left₀ h5, a3, mul_assoc]
        · congr 1
          rw [zpow_add_one₀ h0]
          linear_combination (ze m ^ l * ((Real.sin (Real.pi * (((K + 1 : ℕ) : ℝ) - i) / (2 * ((K + 1 : ℕ) : ℝ))) ^ (2 / (m : ℝ)) : ℝ) : ℂ)) * a4

end rot

section main

variable {m : ℕ}

theorem zinv_prim (hm : 3 ≤ m) : IsPrimitiveRoot (ze m)⁻¹ m := (Complex.isPrimitiveRoot_exp m (by omega)).inv

/-- `c` is the Coxeter element of the section: `(1, 0)` lies on no mirror and `c (1,0) = ζ⁻¹ (1,0)` -/
theorem c_reg (hm : 3 ≤ m) : IsRegEl (cD m) (ze m)⁻¹ := by
  refine ⟨![1, 0], fun r hr h => ?_, by rw [cD_vec]; simp⟩
  rcases el_cases hm r with ⟨a, b, hab, hg⟩ | ⟨l, rfl⟩
  · by_cases h1 : r = 1
    · rw [IsRefl, h1, rank_one] at hr; omega
    · rw [IsRefl, rank_rot hab hg h1] at hr; omega
  · rw [sD_vec] at h
    have := congrFun h 1
    simp at this
    exact ze_zpow_ne l this

theorem c_reg' (hm : 3 ≤ m) (K : ℕ) : IsPrimitiveRoot (om (K + 1) m) ((K + 1) * m) ∧ IsRegEl (cD m) (om (K + 1) m ^ (K + 1))⁻¹ := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hK : ((K + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : K + 1 ≠ 0)
  constructor
  · have := Complex.isPrimitiveRoot_exp ((K + 1) * m) (Nat.mul_ne_zero (by omega) (by omega))
    rw [om]; convert this using 2; push_cast; ring
  · have : om (K + 1) m ^ (K + 1) = ze m := by rw [om, ze, ← Complex.exp_nat_mul]; congr 1; field_simp
    rw [this]; exact c_reg hm

/-- the elements of `Park_c(k)` are the cosets with the tuples of the table -/
theorem mem_park (hm : 3 ≤ m) {k : ℕ} (a : Set (Dih m) × (Fin (k + 1) → Dih m)) : a ∈ LPark (cD m) k ↔ (∃ u, a.1 = cosetFix u (a.2 0)) ∧ ∃ p, Row m k a.2 p := by
  have hW := dih_crg hm
  have hD := (dih_setting hm).isDual
  have H := (isCox_of_regEl hW hD (zinv_prim hm) (c_reg hm)).toCoxC hW
  refine and_congr_right fun _ => ⟨fun h => row_of hm h.1 ((H.add_iff hW.toIsFinIrr (by omega) h.1).mp h.2), ?_⟩
  rintro ⟨p, hp⟩
  have h := hp.tuple hm
  exact ⟨h.1, (H.add_iff hW.toIsFinIrr (by omega) h.1).mpr h.2⟩

/-- **Proposition 13.2 (ex:points), with Table 1.** Source: Let `m ≥ 3`, `k ≥ 1`, `W = I_2(m)`, `c(z,w) = (ζ⁻¹z, ζw)`,
`s_l(z,w) = (ζ^(-l)w, ζ^l z)`. The fixed points of `Θ` are the points of the `W`-orbits of the points `p` of the table. The map `(u W_(Fix v_0); v_0, ..., v_k) ↦ u p` is a bijection from `Park_c(k)` onto
`V^Θ`. It commutes with `W` and carries `g` to the multiplication by `ω_0 = exp(2πi/(km))`.
HAND PROOF. (1) Tuples. `1 - g` has rank 2 for a rotation `g ≠ 1` and rank 1 for `s_l`. So a tuple of `Park_c(k)` has one factor `c`, or two
factors `s_l` and `s_l c = s_(l-1)`, and all others 1 (`row_of`, `Row.tuple`); each tuple has one row and one point (`Row.uniq`). (2) Fixed points. Let `r² = z^m`, `q² = w^m`. By the formula of
Proposition ex:theta and `2 r S_k(r²,q²) = (r+q)^(2k+1) + (r-q)^(2k+1)`, the point `(z,w)` is fixed if `(r+q)^(2k+1) = r+q` and `(r-q)^(2k+1) = r-q` (`fixed_of`). In the rows, `r+q` and `r-q` are 0 or
`2k`-th roots of 1: row 4 has `r = ε_((i+j)/4) cos δ`, `q = √-1 ε_((i+j)/4) sin δ`, `r ± q = ε_(j/2), ε_(i/2)`. (3) The stabilizer of `p` is `W_(Fix v_0)` (`Row.stab`), so the map is defined. (4) The invariants
`z^m + w^m` and `zw` of `p` give the unordered pair of the roots and, if it has two elements, `ζ^l`; so different tuples have different orbits (`Row.inj`), and with (3) the map is injective. `parkingSpaces_of_duality`, field `card`; `proposition_map` with `lemma_bezout`), so the map is a bijection. (6) The rotation. If `v_k = 1`, all places `j ≥ 1` move to `j+1` and
`p` to `ω_0 p`. If `v_k ≠ 1`, `b = c v_k c⁻¹` is `c` or `s_(l+1)`, and `b⁻¹ p' = ω_0 p` for the point `p'` of the new tuple, because `ζ = ω_0^k` and `cos(π/2 - δ) = sin δ` (`Row.gen`).
FIDELITY. `Dih m` is the printed matrix group, `fD m = (zw, -(z^m+w^m))` the printed invariants, `θD m` the basic fields of the printed proof of ex:theta, `M0, M1` any matrices with the defining property
(3.3) of the pencil for these data, `Theta ... (K+1)` the map `Θ` with the printed `k = K + 1`. `LPark c k` is `Park_c(k)` with the reflection length, `cosetFix u v_0 = u W_(Fix v_0)`, `Ract` the action of `W`,
`Rgen c` the printed generator `g`, `om k m = ω_0`. `Row m k v p` is the table (first two columns); in Lean `l` is an integer, `s_l` depends only on `l` modulo `m` (`sD_eq_iff`). The column "roots" is `table_roots`.
The column "orbits" is `table_sizes` (the sizes) and `table_numbers` (the numbers). No difference in the statement. `c` is regular for `ζ⁻¹` (`c_reg`). No cited theorem. -/
theorem proposition_points (hm : 3 ≤ m) {K : ℕ} {M0 M1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℂ)} (hM : IsPencil (fD m) (θD m) 1 M0 M1) :
    (∀ v : Fin (K + 1 + 1) → Dih m, (∃ C, (C, v) ∈ LPark (cD m) (K + 1)) ↔ ∃ p, Row m (K + 1) v p) ∧
    (∀ v p p', Row m (K + 1) v p → Row m (K + 1) v p' → p = p') ∧
    {x | Theta (fD m) (θD m) 1 m M0 M1 (K + 1) x = x} = {x | ∃ (v : _) (p : _) (u : Dih m), Row m (K + 1) v p ∧ x = mat u *ᵥ p} ∧
    ∃ Φ : Set (Dih m) × (Fin (K + 1 + 1) → Dih m) → (Fin 2 → ℂ),
      (∀ u v p, Row m (K + 1) v p → Φ (cosetFix u (v 0), v) = mat u *ᵥ p) ∧
      Set.BijOn Φ (LPark (cD m) (K + 1)) {x | Theta (fD m) (θD m) 1 m M0 M1 (K + 1) x = x} ∧
      (∀ w, ∀ a ∈ LPark (cD m) (K + 1), Ract w a ∈ LPark (cD m) (K + 1) ∧ Φ (Ract w a) = mat w *ᵥ Φ a) ∧
      ∀ a ∈ LPark (cD m) (K + 1), Rgen (cD m) a ∈ LPark (cD m) (K + 1) ∧ Φ (Rgen (cD m) a) = om (K + 1) m • Φ a := by
  classical
  have hk : K + 1 ≠ 0 := by omega
  have S := dih_setting hm
  obtain ⟨T, hT, hsys, -, hred⟩ := proposition_map S hM (k := K + 1) (by omega)
  obtain ⟨hω, hreg⟩ := c_reg' hm K
  have hset : {x | Theta (fD m) (θD m) 1 m M0 M1 (K + 1) x = x} = FixT T := by
    ext x; change _ = x ↔ _ = x; rw [hT]
  have heq : ∀ (u : Dih m) x, Theta (fD m) (θD m) 1 m M0 M1 (K + 1) x = x → Theta (fD m) (θD m) 1 m M0 M1 (K + 1) (mat u *ᵥ x) = mat u *ᵥ x := fun u x hx => by
    rw [← hT, hsys.1 u x, hT, hx]
  have hcard : Set.ncard {x | Theta (fD m) (θD m) 1 m M0 M1 (K + 1) x = x} = ((K + 1) * m + 1) ^ 2 := by
    have h1 := (lemma_bezout (W := Dih m) (k := K + 1) (h := m) (by omega) (by omega) hsys hred hω.pow_eq_one).2.2.2 ⊥
    have h2 : VL (W := Dih m) (N := (K + 1) * m) (om (K + 1) m) ⊥ = ⊤ := by
      refine top_le_iff.mp fun x _ g hg => ?_
      rw [Subgroup.mem_bot.mp hg]
      exact (lemma_bezout (W := Dih m) (k := K + 1) (h := m) (by omega) (by omega) hsys hred hω.pow_eq_one).1 x
    rw [h2, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
    rw [hset, ← h1]; congr 1; ext x
    refine ⟨fun hx => ⟨hx, fun g hg => ?_⟩, fun hx => hx.1⟩
    exact (h2 ▸ Submodule.mem_top : x ∈ VL (W := Dih m) (N := (K + 1) * m) (om (K + 1) m) ⊥) g hg
  have hcard' : Set.ncard (LPark (cD m) (K + 1)) = ((K + 1) * m + 1) ^ 2 := (parkingSpaces_of_duality (dih_crg hm) S.isDual).card K _ hω _ hreg
  -- the map
  let R : Set (Dih m) × (Fin (K + 1 + 1) → Dih m) → (Fin 2 → ℂ) → Prop := fun a x => ∃ u p, a.1 = cosetFix u (a.2 0) ∧ Row m (K + 1) a.2 p ∧ x = mat u *ᵥ p
  have hex : ∀ a ∈ LPark (cD m) (K + 1), ∃ x, R a x := fun a ha => by
    obtain ⟨⟨u, hu⟩, p, hp⟩ := (mem_park hm a).mp ha
    exact ⟨_, u, p, hu, hp, rfl⟩
  have huq : ∀ a x x', R a x → R a x' → x = x' := by
    rintro a _ _ ⟨u, p, hu, hp, rfl⟩ ⟨u', p', hu', hp', rfl⟩
    obtain rfl := hp.uniq hm hp' rfl
    have h1 := (hp.stab hm hk (u'⁻¹ * u)).mpr (cos_imp (hu.symm.trans hu'))
    rw [mat_mulVec] at h1
    have h2 := congrArg (fun y => mat u' *ᵥ y) h1
    simp only [← mat_mulVec, mul_inv_cancel_left] at h2
    exact h2
  let Φ : Set (Dih m) × (Fin (K + 1 + 1) → Dih m) → (Fin 2 → ℂ) := fun a => if h : ∃ x, R a x then h.choose else 0
  have hΦ : ∀ a x, R a x → Φ a = x := fun a x h => by
    have h1 : ∃ x, R a x := ⟨x, h⟩
    have h2 : Φ a = h1.choose := dite_eq_left h1
    rw [h2]; exact huq a _ _ h1.choose_spec h
  have hmaps : Set.MapsTo Φ (LPark (cD m) (K + 1)) {x | Theta (fD m) (θD m) 1 m M0 M1 (K + 1) x = x} := by
    intro a ha
    obtain ⟨x, hx⟩ := hex a ha
    rw [hΦ a x hx]
    obtain ⟨u, p, -, hp, rfl⟩ := hx
    exact heq u p (hp.fixed hm hk hM)
  have hinj : Set.InjOn Φ (LPark (cD m) (K + 1)) := by
    intro a ha a' ha' h
    obtain ⟨x, hx⟩ := hex a ha
    obtain ⟨x', hx'⟩ := hex a' ha'
    rw [hΦ a x hx, hΦ a' x' hx'] at h
    obtain ⟨u, p, hu, hp, rfl⟩ := hx
    obtain ⟨u', p', hu', hp', rfl⟩ := hx'
    have hv := hp.inj hm hk hp' (by rw [← (inv_NP u p).1, h, (inv_NP u' p').1]) (by rw [← (inv_NP u p).2, h, (inv_NP u' p').2])
    obtain rfl := hp.uniq hm hp' hv
    have h1 : mat (u'⁻¹ * u) *ᵥ p = p := by rw [mat_mulVec, h, ← mat_mulVec, inv_mul_cancel, ComplexParking.mat_one, one_mulVec]
    refine Prod.ext ?_ hv
    rw [hu, hu', ← hv]
    exact cos_eq ((hp.stab hm hk _).mp h1)
  have hfin : Set.Finite {x | Theta (fD m) (θD m) 1 m M0 M1 (K + 1) x = x} := Set.finite_of_ncard_pos (by rw [hcard]; positivity)
  have himg : Φ '' (LPark (cD m) (K + 1)) = {x | Theta (fD m) (θD m) 1 m M0 M1 (K + 1) x = x} :=
    Set.eq_of_subset_of_ncard_le (Set.image_subset_iff.mpr hmaps) (by rw [hinj.ncard_image, hcard, hcard']) hfin
  refine ⟨fun v => ⟨fun ⟨C, hC⟩ => ((mem_park hm _).mp hC).2, fun hp => ⟨cosetFix 1 (v 0), (mem_park hm _).mpr ⟨⟨1, rfl⟩, hp⟩⟩⟩, fun v p p' h h' => h.uniq hm h' rfl, ?_, Φ, ?_, ⟨hmaps, hinj, himg.symm.subset⟩, ?_, ?_⟩
  · refine Set.Subset.antisymm (fun x hx => ?_) ?_
    · rw [← himg] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨x, hx⟩ := hex a ha
      rw [hΦ a x hx]
      obtain ⟨u, p, -, hp, rfl⟩ := hx
      exact ⟨_, p, u, hp, rfl⟩
    · rintro _ ⟨v, p, u, hp, rfl⟩
      exact heq u p (hp.fixed hm hk hM)
  · intro u v p hp; exact hΦ _ _ ⟨u, p, rfl, hp, rfl⟩
  · intro w a ha
    obtain ⟨x, hx⟩ := hex a ha
    rw [hΦ a x hx]
    obtain ⟨u, p, hu, hp, rfl⟩ := hx
    have h1 : (Ract w a).1 = cosetFix (w * u) (a.2 0) := by rw [← cos_act, ← hu]; rfl
    exact ⟨(mem_park hm _).mpr ⟨⟨_, h1⟩, p, hp⟩, hΦ _ _ ⟨w * u, p, h1, hp, by rw [mat_mulVec]⟩⟩
  · intro a ha
    have hprod := ha.2.1
    obtain ⟨x, hx⟩ := hex a ha
    rw [hΦ a x hx]
    obtain ⟨u, p, hu, hp, rfl⟩ := hx
    obtain ⟨p', hp', hb⟩ := hp.gen
    have h0 : (List.ofFn (Fin.init a.2)).prod * (cD m)⁻¹ = (cD m * a.2 (Fin.last _) * (cD m)⁻¹)⁻¹ := by
      have h2 : (List.ofFn (Fin.init a.2)).prod * a.2 (Fin.last _) = cD m := by
        rw [← hprod, List.ofFn_succ' a.2, List.concat_eq_append, List.prod_append, List.prod_singleton]; rfl
      rw [← eq_mul_inv_iff_mul_eq] at h2
      rw [h2]; group
    have h1 : (Rgen (cD m) a).1 = cosetFix (u * (cD m * a.2 (Fin.last _) * (cD m)⁻¹)⁻¹) ((Rgen (cD m) a).2 0) := by
      refine Eq.trans ?_ (cos_gen u (a.2 0) (cD m * a.2 (Fin.last _) * (cD m)⁻¹))
      rw [← hu, ← h0]; rfl
    refine ⟨(mem_park hm _).mpr ⟨⟨_, h1⟩, p', hp'⟩, hΦ _ _ ⟨_, p', h1, hp', ?_⟩⟩
    rw [mat_mulVec, hb, mulVec_smul]

/-- the four rows with the third column of the table: `Roots k v t1 t2` says that the row of `v` has the roots `t1`, `t2` -/
inductive Roots (m k : ℕ) : (Fin (k + 1) → Dih m) → ℂ → ℂ → Prop
  | r1 : Roots m k (one k 0 (cD m)) 0 0
  | r2 (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ k) : Roots m k (one k j (cD m)) (ep k j) (ep k j)
  | r3 (j : ℕ) (l : ℤ) (h1 : 1 ≤ j) (h2 : j ≤ k) : Roots m k (two k 0 j (sD m l) (sD m (l - 1))) 0 (ep k j)
  | r4 (i j : ℕ) (l : ℤ) (h1 : 1 ≤ i) (h2 : i < j) (h3 : j ≤ k) : Roots m k (two k i j (sD m l) (sD m (l - 1))) (ep k i) (ep k j)

/-- the discriminant of `I_2(m)`: `s` is the image of a point of a mirror iff `s_2² = 4 s_1^m` -/
theorem disc_iff (hm : 3 ≤ m) (s : Fin 2 → ℂ) : s ∈ Disc (Dih m) (fD m) ↔ s 1 ^ 2 = 4 * s 0 ^ m := by
  have hm0 : m ≠ 0 := by omega
  have hP : ∀ z w : ℂ, Pm (fD m) ![z, w] = ![z * w, -(z ^ m + w ^ m)] := fun z w => by
    funext i; fin_cases i <;> simp [Pm, fD]
  constructor
  · rintro ⟨x, ⟨r, hr, hx⟩, rfl⟩
    rcases el_cases hm r with ⟨a, b, hab, hg⟩ | ⟨l, rfl⟩
    · have h2 : x = 0 := by
        have h3 := det_rot hab hg hr
        exact Matrix.eq_zero_of_mulVec_eq_zero h3 (by rw [sub_mulVec, one_mulVec, hx, sub_self])
      rw [h2]; simp [Pm, fD, hm0]
    · rw [v2 x, sD_vec] at hx
      have h0 : ze m ^ l * x 0 = x 1 := congrFun hx 1
      rw [v2 x, hP]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← h0, mul_pow, mul_pow, mul_pow, ze_zpow]; ring
  · intro h
    obtain ⟨x, hx⟩ := (inv_facts (dih_setting hm)).2.1 s
    rw [v2 x, hP] at hx
    have h0 : s 0 = x 0 * x 1 := by rw [← hx]; rfl
    have h1 : s 1 = -(x 0 ^ m + x 1 ^ m) := by rw [← hx]; rfl
    have h2 : x 1 ^ m = x 0 ^ m := by
      rw [h0, h1, mul_pow] at h
      have : (x 1 ^ m - x 0 ^ m) ^ 2 = 0 := by linear_combination h
      exact sub_eq_zero.mp (pow_eq_zero_iff (two_ne_zero)|>.mp this)
    have h3 : ∃ l : ℤ, x 1 = ze m ^ l * x 0 := by
      by_cases hz : x 0 = 0
      · exact ⟨0, by rw [hz, zero_pow hm0] at h2; rw [hz, mul_zero]; exact pow_eq_zero_iff hm0 |>.mp h2⟩
      · have : NeZero m := ⟨hm0⟩
        obtain ⟨i, -, hi⟩ := (Complex.isPrimitiveRoot_exp m hm0).eq_pow_of_pow_eq_one (ξ := x 1 / x 0) (by rw [div_pow, h2, div_self (pow_ne_zero _ hz)])
        refine ⟨i, ?_⟩
        have h1 : ze m ^ (i : ℤ) = x 1 / x 0 := by rw [zpow_natCast]; exact hi
        rw [h1, div_mul_cancel₀ _ hz]
    obtain ⟨l, hl⟩ := h3
    refine ⟨x, ⟨sD m l, s_ne_one l, ?_⟩, by rw [v2 x, hP]; exact hx⟩
    rw [v2 x, sD_vec, hl, inv_mul_cancel_left₀ (ze_zpow_ne l)]

/-- **the column "roots" of the table**: the roots at `p` (the numbers `t` with `π(p) + t e_n` in the image of the mirrors) are the listed numbers -/
theorem table_roots (hm : 3 ≤ m) {k : ℕ} (hk : k ≠ 0) {v : Fin (k + 1) → Dih m} {p : Fin 2 → ℂ} (H : Row m k v p) :
    ∃ t1 t2, Roots m k v t1 t2 ∧ ∀ t, IsRt (Dih m) (fD m) 1 (Pm (fD m) p) t ↔ t = t1 ∨ t = t2 := by
  have hm0 : m ≠ 0 := by omega
  have key : ∀ t1 t2 : ℂ, t1 + t2 = 2 * Pp m p → t1 * t2 = Pp m p ^ 2 - 4 * Nn p ^ m → ∀ t, IsRt (Dih m) (fD m) 1 (Pm (fD m) p) t ↔ t = t1 ∨ t = t2 := by
    intro t1 t2 h1 h2 t
    rw [IsRt, disc_iff hm]
    have e0 : (Pm (fD m) p + t • (en 1 : Fin 2 → ℂ)) 0 = Nn p := by simp [Pm, fD, en, Nn]
    have e1 : (Pm (fD m) p + t • (en 1 : Fin 2 → ℂ)) 1 = -Pp m p + t := by simp [Pm, fD, en, Pp]
    rw [e0, e1, ← sub_eq_zero (a := t) (b := t1), ← sub_eq_zero (a := t) (b := t2), ← mul_eq_zero, ← sub_eq_zero]
    rw [show (-Pp m p + t) ^ 2 - 4 * Nn p ^ m = (t - t1) * (t - t2) by linear_combination t * h1 - h2]
  cases H with
  | r1 => exact ⟨0, 0, .r1, key _ _ (by simp [Pp, hm0]) (by simp [Pp, Nn, hm0])⟩
  | r2 j h1 h2 =>
    have h := r2_NP (m := m) hm0 hk j
    exact ⟨_, _, .r2 j h1 h2, key _ _ (by rw [h.2]; ring) (by rw [h.1, h.2, zero_pow hm0]; ring)⟩
  | r3 j l h1 h2 =>
    have h := r3_NP (m := m) hm0 hk j l
    exact ⟨_, _, .r3 j l h1 h2, key _ _ (by rw [h.2.1]; ring) (by rw [h.2.1, h.2.2]; ring)⟩
  | r4 i j l h1 h2 h3 =>
    have h := r4_NP (m := m) hm0 hk l h1 h2 h3 _ rfl
    exact ⟨_, _, .r4 i j l h1 h2 h3, key _ _ (by have := h.1; unfold dl' at this; rw [this]; ring) h.2.symm⟩

/-- the rotation `diag(ζ^(-l), ζ^l)` -/
noncomputable def rD (m : ℕ) (l : ℤ) : Dih m := (rot_ex (m := m) (a := (ze m ^ l)⁻¹) (b := ze m ^ l) (inv_mul_cancel₀ (ze_zpow_ne l)) (by rw [inv_pow, ze_zpow, inv_one])).choose

theorem rD_mat (l : ℤ) : mat (rD m l) = !![(ze m ^ l)⁻¹, 0; 0, ze m ^ l] := (rot_ex (m := m) (a := (ze m ^ l)⁻¹) (b := ze m ^ l) (inv_mul_cancel₀ (ze_zpow_ne l)) (by rw [inv_pow, ze_zpow, inv_one])).choose_spec

theorem ze_fin_inj (hm : 3 ≤ m) {i j : Fin m} (h : ze m ^ (i : ℤ) = ze m ^ (j : ℤ)) : i = j := by
  rw [zpow_natCast, zpow_natCast] at h
  exact Fin.ext ((Complex.isPrimitiveRoot_exp m (by omega)).pow_inj i.2 j.2 h)

theorem ze_fin (hm : 3 ≤ m) {a : ℂ} (ha : a ^ m = 1) : ∃ i : Fin m, ze m ^ (i : ℤ) = a := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨i, hi, h⟩ := (Complex.isPrimitiveRoot_exp m (by omega)).eq_pow_of_pow_eq_one ha
  exact ⟨⟨i, hi⟩, by rw [zpow_natCast]; exact h⟩

/-- the group has `2m` elements -/
theorem dih_card (hm : 3 ≤ m) : Nat.card (Dih m) = 2 * m := by
  let F : Fin m ⊕ Fin m → Dih m := Sum.elim (fun i => rD m i) fun i => sD m i
  have hF : Function.Bijective F := by
    constructor
    · rintro (i | i) (j | j) h
      · have := congrArg (fun g : Dih m => mat g 1 1) h
        simp only [F, Sum.elim_inl, rD_mat] at this
        exact congrArg _ (ze_fin_inj hm (by simpa using this))
      · have := congrArg (fun g : Dih m => mat g 1 1) h
        simp only [F, Sum.elim_inl, Sum.elim_inr, rD_mat, sD_mat] at this
        exact absurd (by simpa using this) (ze_zpow_ne (m := m) (i : ℤ))
      · have := congrArg (fun g : Dih m => mat g 1 1) h
        simp only [F, Sum.elim_inl, Sum.elim_inr, rD_mat, sD_mat] at this
        exact absurd (by simpa using this.symm) (ze_zpow_ne (m := m) (j : ℤ))
      · have := congrArg (fun g : Dih m => mat g 1 0) h
        simp only [F, Sum.elim_inr, sD_mat] at this
        exact congrArg _ (ze_fin_inj hm (by simpa using this))
    · intro g
      obtain ⟨g, a, b, hab, ha, hg⟩ := g
      have hb : b ^ m = 1 := by have := congrArg (· ^ m) hab; simpa [mul_pow, ha] using this
      rcases hg with hg | hg
      · obtain ⟨i, hi⟩ := ze_fin hm hb
        refine ⟨Sum.inl i, mat_inj ?_⟩
        change mat (rD m i) = (g : Matrix (Fin 2) (Fin 2) ℂ)
        rw [rD_mat, hi, hg, inv_eq_of_mul_eq_one_left hab]
      · obtain ⟨i, hi⟩ := ze_fin hm ha
        refine ⟨Sum.inr i, mat_inj ?_⟩
        change mat (sD m i) = (g : Matrix (Fin 2) (Fin 2) ℂ)
        rw [sD_mat, hi, hg, inv_eq_of_mul_eq_one_right hab]
  rw [← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_sum, Nat.card_fin]; ring

/-- orbit and stabilizer -/
theorem orb_stab (p : Fin 2 → ℂ) : Set.ncard (Set.range fun u : Dih m => mat u *ᵥ p) * Set.ncard {g : Dih m | mat g *ᵥ p = p} = Nat.card (Dih m) := by
  let A : MulAction (Dih m) (Fin 2 → ℂ) := { smul := fun u x => mat u *ᵥ x, one_smul := fun x => by change mat 1 *ᵥ x = x; rw [ComplexParking.mat_one, one_mulVec], mul_smul := fun u v x => mat_mulVec u v x }
  have h := Nat.card_congr (@MulAction.orbitProdStabilizerEquivGroup (Dih m) _ _ A p)
  rw [Nat.card_prod] at h
  exact h

/-- **the column "orbits" of the table**, sizes: the orbit of `p` has 1, `2m`, `m`, `2m` points in the four rows -/
theorem table_sizes (hm : 3 ≤ m) {k : ℕ} (hk : k ≠ 0) {v : Fin (k + 1) → Dih m} {p : Fin 2 → ℂ} (H : Row m k v p) :
    Set.ncard (Set.range fun u : Dih m => mat u *ᵥ p) = if v 0 = cD m then 1 else if v 0 = 1 then 2 * m else m := by
  have h1 := orb_stab (m := m) p
  rw [dih_card hm, show {g : Dih m | mat g *ᵥ p = p} = {g | ∀ y : Fin 2 → ℂ, mat (v 0) *ᵥ y = y → mat g *ᵥ y = y} from Set.ext fun g => H.stab hm hk g] at h1
  have free : v 0 = 1 → Set.ncard (Set.range fun u : Dih m => mat u *ᵥ p) = 2 * m := by
    intro h0
    have : {g : Dih m | ∀ y : Fin 2 → ℂ, mat (v 0) *ᵥ y = y → mat g *ᵥ y = y} = {1} := by
      ext g
      refine ⟨fun h => mat_ext fun y => h y (by rw [h0, ComplexParking.mat_one, one_mulVec]), ?_⟩
      rintro rfl y _; rw [ComplexParking.mat_one, one_mulVec]
    rwa [this, Set.ncard_singleton, mul_one] at h1
  by_cases hc : v 0 = cD m
  · rw [ite_eq_left hc]
    have h2 : p = 0 := by
      have h3 := (H.stab hm hk (cD m)).mpr (by rw [hc]; exact fun _ h => h)
      rw [v2 p, cD_vec] at h3
      have e0 := congrFun h3 0
      have e1 := congrFun h3 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
      have h4 : ze m - 1 ≠ 0 := sub_ne_zero.mpr (ze_one hm)
      have h5 := ze_ne m
      have y1 : p 1 = 0 := (mul_eq_zero.mp (show (ze m - 1) * p 1 = 0 by linear_combination e1)).resolve_left h4
      have y0 : p 0 = 0 := (mul_eq_zero.mp (show (ze m - 1) * p 0 = 0 by field_simp at e0; linear_combination -e0)).resolve_left h4
      rw [v2 p, y0, y1]; funext i; fin_cases i <;> rfl
    rw [h2]; simp
  · rw [ite_eq_right hc]
    by_cases h0 : v 0 = 1
    · rw [ite_eq_left h0]; exact free h0
    · rw [ite_eq_right h0]
      obtain ⟨l, hl⟩ : ∃ l, v 0 = sD m l := by
        cases H with
        | r1 => exact absurd (one_at _ rfl) hc
        | r2 j h1 h2 => exact absurd (one_off _ (by rw [Fin.val_zero]; omega)) h0
        | r3 j l h1 h2 => exact ⟨l, two_fst _ rfl⟩
        | r4 i j l h1 h2 h3 => exact absurd (two_off _ (by rw [Fin.val_zero]; omega) (by rw [Fin.val_zero]; omega)) h0
      have : {g : Dih m | ∀ y : Fin 2 → ℂ, mat (v 0) *ᵥ y = y → mat g *ᵥ y = y} = {1, sD m l} := by
        ext g
        rw [hl]
        constructor
        · intro h
          have h3 := h ![1, ze m ^ l] (by rw [sD_vec, inv_mul_cancel₀ (ze_zpow_ne l), mul_one])
          rcases el_cases hm g with ⟨a, b, hab, hg⟩ | ⟨l', rfl⟩
          · left
            rw [hg, mv2] at h3
            have h4 := congrFun h3 0
            simp only [Matrix.cons_val_zero, zero_mul, add_zero, mul_one] at h4
            rw [h4, one_mul] at hab
            exact mat_inj (by rw [hg, h4, hab, ComplexParking.mat_one, Matrix.one_fin_two])
          · right
            rw [sD_vec] at h3
            have h4 := congrFun h3 1
            simp only [Matrix.cons_val_one, mul_one] at h4
            exact (sD_eq_iff _ _).mpr h4
        · rintro (rfl | rfl)
          · intro y _; rw [ComplexParking.mat_one, one_mulVec]
          · exact fun _ h => h
      rw [this, Set.ncard_pair (s_ne_one l).symm] at h1
      omega

theorem one_inj (hm : 3 ≤ m) {k j j' : ℕ} (hj : j ≤ k) (h : one k j (cD m) = one k j' (cD m)) : j = j' := by
  by_contra hne
  have := congrFun h ⟨j, by omega⟩
  rw [one_at ⟨j, _⟩ rfl, one_off ⟨j, _⟩ hne] at this; exact c_ne_one hm this

theorem two_inj {k a b a' b' : ℕ} {l l' : ℤ} (h1 : a < b) (h2 : b ≤ k) (h3 : a' < b') (h : two k a b (sD m l) (sD m (l - 1)) = two k a' b' (sD m l') (sD m (l' - 1))) : a = a' ∧ b = b' ∧ ze m ^ l = ze m ^ l' := by
  have m1 : ∀ x : ℕ, x ≤ k → (x = a ∨ x = b) → x = a' ∨ x = b' := by
    intro x hx h5
    by_contra h6; push Not at h6
    have := congrFun h ⟨x, by omega⟩
    rw [two_off ⟨x, by omega⟩ h6.1 h6.2] at this
    rcases h5 with h5 | h5
    · rw [two_fst ⟨x, _⟩ h5] at this; exact s_ne_one _ this
    · rw [two_snd h1 ⟨x, _⟩ h5] at this; exact s_ne_one _ this
  have e1 := m1 a (by omega) (Or.inl rfl)
  have e2 := m1 b h2 (Or.inr rfl)
  have e3 : a = a' ∧ b = b' := by omega
  refine ⟨e3.1, e3.2, (sD_eq_iff _ _).mp ?_⟩
  have := congrFun h ⟨a, by omega⟩
  rwa [two_fst ⟨a, _⟩ rfl, two_fst ⟨a, _⟩ e3.1] at this

/-- **the column "orbits" of the table**, numbers: the rows 2, 3, 4 have `k`, `k m`, `(k choose 2) m` tuples; by `proposition_points` different tuples have different orbits -/
theorem table_numbers (hm : 3 ≤ m) (k : ℕ) :
    Set.ncard {v : Fin (k + 1) → Dih m | ∃ j, 1 ≤ j ∧ j ≤ k ∧ v = one k j (cD m)} = k ∧
    Set.ncard {v : Fin (k + 1) → Dih m | ∃ (j : ℕ) (l : ℤ), 1 ≤ j ∧ j ≤ k ∧ v = two k 0 j (sD m l) (sD m (l - 1))} = k * m ∧
    Set.ncard {v : Fin (k + 1) → Dih m | ∃ (i j : ℕ) (l : ℤ), 1 ≤ i ∧ i < j ∧ j ≤ k ∧ v = two k i j (sD m l) (sD m (l - 1))} = k.choose 2 * m := by
  have hl : ∀ l : ℤ, ∃ i : Fin m, sD m l = sD m i ∧ sD m (l - 1) = sD m ((i : ℤ) - 1) := fun l => by
    obtain ⟨i, hi⟩ := ze_fin hm (ze_zpow m l)
    exact ⟨i, (sD_eq_iff _ _).mpr hi.symm, (sD_eq_iff _ _).mpr (by rw [zpow_sub_one₀ (ze_ne m), zpow_sub_one₀ (ze_ne m), hi])⟩
  refine ⟨?_, ?_, ?_⟩
  · have h1 : {v : Fin (k + 1) → Dih m | ∃ j, 1 ≤ j ∧ j ≤ k ∧ v = one k j (cD m)} = (fun j => one k j (cD m)) '' (Finset.Icc 1 k : Finset ℕ) := by
      ext v; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_Icc]
      exact ⟨fun ⟨j, a, b, c⟩ => ⟨j, ⟨a, b⟩, c.symm⟩, fun ⟨j, ⟨a, b⟩, c⟩ => ⟨j, a, b, c.symm⟩⟩
    have hi : Set.InjOn (fun j => one k j (cD m)) (Finset.Icc 1 k : Finset ℕ) := fun j hj j' _ h => one_inj hm (Finset.mem_Icc.mp hj).2 h
    rw [h1, hi.ncard_image, Set.ncard_coe_finset]; simp
  · have h1 : {v : Fin (k + 1) → Dih m | ∃ (j : ℕ) (l : ℤ), 1 ≤ j ∧ j ≤ k ∧ v = two k 0 j (sD m l) (sD m (l - 1))} =
        (fun a : ℕ × Fin m => two k 0 a.1 (sD m a.2) (sD m ((a.2 : ℤ) - 1))) '' ((Finset.Icc 1 k ×ˢ Finset.univ : Finset (ℕ × Fin m)) : Set (ℕ × Fin m)) := by
      ext v; constructor
      · rintro ⟨j, l, a, b, rfl⟩
        obtain ⟨i, e1, e2⟩ := hl l
        exact ⟨(j, i), by simp [a, b], by simp only; rw [e1, e2]⟩
      · rintro ⟨⟨j, i⟩, h, rfl⟩
        have h := (Finset.mem_product.mp h).1
        exact ⟨j, i, (Finset.mem_Icc.mp h).1, (Finset.mem_Icc.mp h).2, rfl⟩
    have hi : Set.InjOn (fun a : ℕ × Fin m => two k 0 a.1 (sD m a.2) (sD m ((a.2 : ℤ) - 1))) ((Finset.Icc 1 k ×ˢ Finset.univ : Finset (ℕ × Fin m)) : Set (ℕ × Fin m)) := by
      rintro ⟨j, i⟩ hj ⟨j', i'⟩ hj' h
      have a := Finset.mem_Icc.mp (Finset.mem_product.mp hj).1
      have b := Finset.mem_Icc.mp (Finset.mem_product.mp hj').1
      simp only at a b
      obtain ⟨-, e1, e2⟩ := two_inj (by omega) a.2 (by omega) h
      exact Prod.ext e1 (ze_fin_inj hm e2)
    rw [h1, hi.ncard_image, Set.ncard_coe_finset]; simp
  · let P : Finset (ℕ × ℕ) := (Finset.Icc 1 k ×ˢ Finset.Icc 1 k).filter fun a => a.1 < a.2
    have hP : P.card = k.choose 2 := by
      have h2 : P = ((Finset.Icc 1 k).powersetCard 2).image fun s => (s.min.untopD 0, s.max.unbotD 0) := by
        ext ⟨i, j⟩
        simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨{i, j}, ⟨by intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx; exacts [h1, (Finset.mem_singleton.mp hx) ▸ h2], Finset.card_pair h3.ne⟩, ?_⟩
          simp [Finset.min_insert, Finset.max_insert, h3.le]
          rfl
        · rintro ⟨s, ⟨hs, hc⟩, h⟩
          obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc
          have hx := hs (Finset.mem_insert_self x _)
          have hy := hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
          simp only [Finset.min_insert, Finset.max_insert, Finset.min_singleton, Finset.max_singleton, Prod.mk.injEq] at h
          rcases lt_or_gt_of_ne hxy with h4 | h4
          · simp [h4.le] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨⟨hx, hy⟩, h4⟩
          · simp [h4.le] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨⟨hy, hx⟩, h4⟩
      rw [h2, Finset.card_image_of_injOn, Finset.card_powersetCard]; · simp
      intro s hs s' hs' h
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
      obtain ⟨x', y', hxy', rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs').2
      simp only [Finset.min_insert, Finset.max_insert, Finset.min_singleton, Finset.max_singleton, Prod.mk.injEq] at h
      rcases lt_or_gt_of_ne hxy with h4 | h4 <;> rcases lt_or_gt_of_ne hxy' with h5 | h5 <;> simp [h4.le, h5.le] at h <;> obtain ⟨rfl, rfl⟩ := h <;> first | rfl | exact Finset.pair_comm _ _
    have h1 : {v : Fin (k + 1) → Dih m | ∃ (i j : ℕ) (l : ℤ), 1 ≤ i ∧ i < j ∧ j ≤ k ∧ v = two k i j (sD m l) (sD m (l - 1))} =
        (fun a : (ℕ × ℕ) × Fin m => two k a.1.1 a.1.2 (sD m a.2) (sD m ((a.2 : ℤ) - 1))) '' ((P ×ˢ Finset.univ : Finset ((ℕ × ℕ) × Fin m)) : Set ((ℕ × ℕ) × Fin m)) := by
      ext v; constructor
      · rintro ⟨i, j, l, a, b, c, rfl⟩
        obtain ⟨r, e1, e2⟩ := hl l
        exact ⟨((i, j), r), by simp [P]; omega, by simp only; rw [e1, e2]⟩
      · rintro ⟨⟨⟨i, j⟩, r⟩, h, rfl⟩
        have h := (Finset.mem_product.mp h).1
        simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h
        exact ⟨i, j, r, by omega, by omega, by omega, rfl⟩
    have hi : Set.InjOn (fun a : (ℕ × ℕ) × Fin m => two k a.1.1 a.1.2 (sD m a.2) (sD m ((a.2 : ℤ) - 1))) ((P ×ˢ Finset.univ : Finset ((ℕ × ℕ) × Fin m)) : Set ((ℕ × ℕ) × Fin m)) := by
      rintro ⟨⟨i, j⟩, r⟩ hj ⟨⟨i', j'⟩, r'⟩ hj' h
      have a := (Finset.mem_product.mp hj).1
      have b := (Finset.mem_product.mp hj').1
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at a b
      obtain ⟨e0, e1, e2⟩ := two_inj a.2 (by omega) b.2 h
      exact Prod.ext (Prod.ext e0 e1) (ze_fin_inj hm e2)
    rw [h1, hi.ncard_image, Set.ncard_coe_finset, Finset.card_product, hP]; simp

end main

end PLP8

end ComplexParking
