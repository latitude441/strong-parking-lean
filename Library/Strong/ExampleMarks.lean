/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Strong.EverySystem
public import Library.ComplexReflection.ParkingOrbit
public import Library.Strong.Fibres
public import Library.Strong.ExamplePlanes

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Example 2.1, the statements on the four parking functions over the point (s,s,s), The Strong Parking Conjecture for reflection groups.

Objects. W4 is the group S_4 as a reflection group on R^3. Its simple reflections are s_0: (x,y,z) -> (x,-z,-y), s_1: (x,y,z) -> (y,x,z) and s_2: (x,y,z) -> (x,z,y). So W4 consists of the permutations and the even sign changes. T = (x^5 + 2xy^2z^2, y^5 + 2yx^2z^2, z^5 + 2zx^2y^2) (Tex). cx(W) is W as a group of complex matrices, and e(w) is the element of cx(W) for w. LPark(c,1) is the set of the noncrossing parking functions for k = 1, and Ract is the action of W on them. A deformation map Phi (IsDeformMap) for T and a reduced system T' is a limit, for t -> 0, of bijections from the parking functions to the fixed points of T + t(T' - T) that commute with W and carry the generator of the cyclic action to the multiplication by omega = exp(2 pi i/h).

real_setup. The complex group of a finite irreducible real reflection group is finite and irreducible, its degrees and codegrees satisfy d_i + d*_i = h with h the order of c, exp(2 pi i/(kh)) is a primitive root of unity of order kh, and its k-th power is exp(2 pi i/h). The Coxeter element c has an eigenvector with trivial stabilizer for the eigenvalue exp(-2 pi i/h). These facts are proved in imported files.

T is a system. evT: the values of T. eqvT: the equation T(wx) = w T(x) is checked for s_0, s_1, s_2 with their matrices; it holds for products and inverses, and the three reflections generate W4. Tex_hom: each coordinate is homogeneous of degree 5. Tex_zero: let T(x,y,z) = 0. The product of the equations x^5 = -2xy^2z^2, y^5 = -2yx^2z^2, z^5 = -2zx^2y^2 is (xyz)^5 = -8 (xyz)^5, so xyz = 0. If one coordinate is 0, the equations of the other two give that their fifth powers are 0. Tex_sys collects these facts; mat_eq identifies the matrices of the two forms of the group. mv3, hd0, hd1, hd2 are notation for vectors with three coordinates.

example_marks. Let 3 s^4 = 1 and v = (s,s,s). Then s^5 + 2 s^5 = 3 s^4 s = s, so v is a fixed point of T. A reduced system of degree 5 exists, and with it a deformation map (good_exists, deform_exists). Let Phi be any deformation map. The imported theorem fibre_marks says: for a set S of elements that fix v, the number of the elements of the fibre of Phi over v that are fixed by S is the multiplicity of v as a fixed point of the restriction of T to the space V^S. The proof there compares the two sides for the fixed points of T + t(T' - T) in V^S that go to v.
For S = {s_1} the space is the plane x = y. For S = {s_1 s_2}, an element of order three, and for S = {s_1, s_2} it is the line x = y = z (fix1, fix2, fix12). In the plane with the coordinates (a, z) the restriction is (a^5 + 2a^3 z^2, z^5 + 2 z a^4). The fixed point (s,s) has the multiplicity 2 (test_C2): with A = a^2 and Z = z^2 the equations near v are A^2 + 2AZ = 1 and Z^2 + 2A^2 = 1, and their difference is (A - Z)^2 = 0. On the line the restriction is 3a^5, whose derivative at s is 15 s^4 = 5, not 1; so the multiplicity is 1 (test_C3). This gives the numbers 2, 1 and 1.

=== STATEMENTS
* real_setup : Let W be a finite irreducible real reflection group on R^n, c a Coxeter element of W, h its order, and m >= 0. Then the group cx(W) of the complex matrices of W is finite, irreducible and not trivial; h >= 1; the degrees d_i and codegrees d*_i of cx(W), for some basic invariants and basic equivariant fields, satisfy d_i + d*_i = h for all i; omega = exp(2 pi i/((m+1)h)) is a primitive root of unity of order (m+1)h; and c has in C^n an eigenvector with trivial stabilizer for the eigenvalue (omega^(m+1))^(-1).
  Reader verdict: FAITHFUL
* evT : For each x in C^3 the three coordinates of T have the values x_0^5 + 2 x_0 x_1^2 x_2^2, x_1^5 + 2 x_1 x_0^2 x_2^2 and x_2^5 + 2 x_2 x_0^2 x_1^2.
  Reader verdict: FAITHFUL
* mv3 : For a complex 3 by 3 matrix M, a vector y and i in {0,1,2}, the coordinate i of My is M_(i0) y_0 + M_(i1) y_1 + M_(i2) y_2.
  Reader verdict: FAITHFUL
* hd0 : The first entry (the head) of a vector x of C^3 is x_0.
  Reader verdict: FAITHFUL
* hd1 : The head of the tail of a vector x of C^3 is x_1.
  Reader verdict: FAITHFUL
* hd2 : The head of the tail of the tail of a vector x of C^3 is x_2.
  Reader verdict: FAITHFUL
* eqvT : For each w in W4 and each x in C^3, T(wx) = w T(x), where w acts by its matrix in the standard basis.
  Reader verdict: FAITHFUL
* Tex_hom : Each of the three coordinates of T is a homogeneous polynomial of degree 5.
  Reader verdict: FAITHFUL
* Tex_zero : If x in C^3 satisfies T(x) = 0, then x = 0.
  Reader verdict: FAITHFUL
* mat_eq : For each w in W4 the matrix of the element e(w) of the complex group cx(W4) is the matrix of w in the standard basis with entries in C.
  Reader verdict: FAITHFUL
* Tex_sys : T is a system of degree 5 for the group cx(W4): its coordinates are homogeneous of degree 5, T(wx) = w T(x) for all w and x, and 0 is its only zero. (Reducedness is not part of the word "system".)
  Reader verdict: FAITHFUL
* example_marks : Let c be a Coxeter element of W4 and s a complex number with 3 s^4 = 1. First, there are a good map T' of degree 5 (a system for cx(W4) with simple fixed points) and a deformation map Phi for c, k = 1, omega = exp(2 pi i/4), T and T'. Second, for each good map T' of degree 5 and each deformation map Phi for these data, among the parking functions a in LPark(c,1) with Phi(a) = (s,s,s): exactly 2 are fixed by the reflection s_1, exactly 1 is fixed by the element s_1 s_2, and exactly 1 is fixed by both s_1 and s_2. (The number 4 of all elements of this fibre is not part of this statement.)
  Reader verdict: FAITHFUL
-/

/-! # The example in rank three: the fibre over a fixed point

-/

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

namespace PLF1

open PARKDEGEN ComplexParking

variable {n : ℕ}

section real

variable {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}

theorem real_setup (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (m : ℕ) :
    IsFinIrr (P6R95.cx W) ∧ 1 ≤ orderOf c ∧ IsDuality (P6R95.cx W) (orderOf c) ∧ IsPrimitiveRoot (om (m + 1) (orderOf c)) ((m + 1) * orderOf c) ∧
      IsRegFor (P6R95.cx W) (HXP6R95Aux.e W c) (om (m + 1) (orderOf c) ^ (m + 1))⁻¹ := by
  have ho := HXP6R95Aux.order_pos hW c
  have hN : (m + 1) * orderOf c ≠ 0 := by positivity
  refine ⟨(HXP6R95Aux.crg hW hc).toIsFinIrr, ho, HXP6R95Aux.dual hW hc, ?_, ?_⟩
  · have := Complex.isPrimitiveRoot_exp _ hN
    rw [om]; push_cast at this ⊢; exact this
  · have e : om (m + 1) (orderOf c) ^ (m + 1) = Complex.exp (2 * Real.pi * Complex.I / orderOf c) := by
      rw [om, ← Complex.exp_nat_mul]
      congr 1
      have h1 : (orderOf c : ℂ) ≠ 0 := by exact_mod_cast ho.ne'
      have h2 : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
      field_simp
    rw [e]; exact (WellGen.regFor (HXP6R95Aux.crg hW hc) _ _).mpr (HXP6R95Aux.regular hW hc)

end real

section example3

open PARKSTRONG

theorem evT (x : Fin 3 → ℂ) : eval x (Tex 0) = x 0 ^ 5 + 2 * x 0 * x 1 ^ 2 * x 2 ^ 2 ∧ eval x (Tex 1) = x 1 ^ 5 + 2 * x 1 * x 0 ^ 2 * x 2 ^ 2 ∧
    eval x (Tex 2) = x 2 ^ 5 + 2 * x 2 * x 0 ^ 2 * x 1 ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Tex, map_ofNat]

theorem mv3 (M : Matrix (Fin 3) (Fin 3) ℂ) (y : Fin 3 → ℂ) (i : Fin 3) : (M *ᵥ y) i = M i 0 * y 0 + M i 1 * y 1 + M i 2 * y 2 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem hd0 (x : Fin 3 → ℂ) : vecHead x = x 0 := rfl

theorem hd1 (x : Fin 3 → ℂ) : vecHead (vecTail x) = x 1 := rfl

theorem hd2 (x : Fin 3 → ℂ) : vecHead (vecTail (vecTail x)) = x 2 := rfl

def EqvT (w : W4) : Prop := ∀ x : Fin 3 → ℂ, (fun i => eval (C86.cM W4 w *ᵥ x) (Tex i)) = C86.cM W4 w *ᵥ fun j => eval x (Tex j)

theorem eqvT_s (i : Fin 3) : EqvT (s i) := by
  intro x
  revert i
  refine all3 ?_ ?_ ?_
  · rw [cM_s0]; refine funext (all3 ?_ ?_ ?_) <;> simp [evT, mv3, hd0, hd1, hd2] <;> ring
  · rw [cM_s1]; refine funext (all3 ?_ ?_ ?_) <;> simp [evT, mv3, hd0, hd1, hd2] <;> ring
  · rw [cM_s2]; refine funext (all3 ?_ ?_ ?_) <;> simp [evT, mv3, hd0, hd1, hd2] <;> ring

theorem eqvT_mul {w w' : W4} (h : EqvT w) (h' : EqvT w') : EqvT (w * w') := by
  intro x
  rw [cM_mul, ← mulVec_mulVec, h, h', mulVec_mulVec]

theorem eqvT (w : W4) : EqvT w := by
  have hs : ∀ i, s i * s i = 1 := fun i => by rw [s, ← map_mul, Equiv.swap_mul_self, map_one]
  have h1 : EqvT 1 := by
    have := eqvT_mul (eqvT_s 0) (eqvT_s 0); rwa [hs] at this
  have hw : w ∈ Subgroup.closure (Set.range s) := by rw [s_gen]; trivial
  induction hw using Subgroup.closure_induction'' with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact eqvT_s i
  | inv_mem x hx => obtain ⟨i, rfl⟩ := hx; rw [inv_eq_of_mul_eq_one_left (hs i)]; exact eqvT_s i
  | one => exact h1
  | mul x y _ _ hx hy => exact eqvT_mul hx hy

theorem Tex_hom : ∀ i, (Tex i).IsHomogeneous 5 := by
  have x : ∀ i : Fin 3, ∀ k : ℕ, ((X i : MvPolynomial (Fin 3) ℂ) ^ k).IsHomogeneous k := fun i k => by simpa using (isHomogeneous_X ℂ i).pow k
  have two : (2 : MvPolynomial (Fin 3) ℂ) = C 2 := (map_ofNat C 2).symm
  have key : ∀ i j k : Fin 3, (X i ^ 5 + 2 * X i * X j ^ 2 * X k ^ 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 5 := fun i j k => by
    rw [two]; exact (x i 5).add (by simpa using (((isHomogeneous_C (Fin 3) (2 : ℂ)).mul (x i 1)).mul (x j 2)).mul (x k 2))
  exact all3 (key 0 1 2) (key 1 0 2) (key 2 0 1)

theorem Tex_zero (x : Fin 3 → ℂ) (h : ∀ i, eval x (Tex i) = 0) : x = 0 := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  rw [(evT x).1] at h0; rw [(evT x).2.1] at h1; rw [(evT x).2.2] at h2
  have p5 : ∀ {z : ℂ}, z ^ 5 = 0 → z = 0 := fun h => pow_eq_zero_iff (n := 5) (by norm_num) |>.mp h
  have hp : (x 0 * x 1 * x 2) ^ 5 = 0 := by
    have e0 : x 0 ^ 5 = -(2 * x 0 * x 1 ^ 2 * x 2 ^ 2) := by linear_combination h0
    have e1 : x 1 ^ 5 = -(2 * x 1 * x 0 ^ 2 * x 2 ^ 2) := by linear_combination h1
    have e2 : x 2 ^ 5 = -(2 * x 2 * x 0 ^ 2 * x 1 ^ 2) := by linear_combination h2
    have e3 : (x 0 * x 1 * x 2) ^ 5 = -8 * (x 0 * x 1 * x 2) ^ 5 := by
      calc (x 0 * x 1 * x 2) ^ 5 = x 0 ^ 5 * x 1 ^ 5 * x 2 ^ 5 := by ring
        _ = _ := by rw [e0, e1, e2]; ring
    linear_combination (1 / 9 : ℂ) * e3
  have hall : x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
    rcases mul_eq_zero.mp (p5 hp) with h3 | h3
    · rcases mul_eq_zero.mp h3 with h4 | h4
      · rw [h4] at h1 h2; exact ⟨h4, p5 (by linear_combination h1), p5 (by linear_combination h2)⟩
      · rw [h4] at h0 h2; exact ⟨p5 (by linear_combination h0), h4, p5 (by linear_combination h2)⟩
    · rw [h3] at h0 h1; exact ⟨p5 (by linear_combination h0), p5 (by linear_combination h1), h3⟩
  exact funext (all3 hall.1 hall.2.1 hall.2.2)

theorem mat_eq (w : W4) : mat (HXP6R95Aux.e W4 w) = C86.cM W4 w := by rw [HXP6R95Aux.mat_e, C86.cM_eq]

theorem Tex_sys : IsSystem (P6R95.cx W4) 5 Tex := by
  refine ⟨⟨Tex_hom, fun w x => ?_⟩, Tex_zero⟩
  obtain ⟨w, rfl⟩ := HXP6R95Aux.e_surj w
  rw [mat_eq]; exact eqvT w x

theorem fix1 (ω : ℂ) (x : Fin 3 → ℂ) : pmat ω (HXP6R95Aux.e W4 (s 1), 0) *ᵥ x = x ↔ x 0 = x 1 := by
  rw [pmat_mulVec, pow_zero, one_smul, mat_eq, cM_s1]
  constructor
  · intro h; have := congrFun h 1; simpa [mv3] using this
  · intro h; refine funext (all3 ?_ ?_ ?_) <;> simp [mv3, h]

theorem fix2 (ω : ℂ) (x : Fin 3 → ℂ) : pmat ω (HXP6R95Aux.e W4 (s 2), 0) *ᵥ x = x ↔ x 1 = x 2 := by
  rw [pmat_mulVec, pow_zero, one_smul, mat_eq, cM_s2]
  constructor
  · intro h; have := congrFun h 2; simpa [mv3] using this
  · intro h; refine funext (all3 ?_ ?_ ?_) <;> simp [mv3, h]

theorem fix12 (ω : ℂ) (x : Fin 3 → ℂ) : pmat ω (HXP6R95Aux.e W4 (s 1 * s 2), 0) *ᵥ x = x ↔ x 0 = x 1 ∧ x 1 = x 2 := by
  rw [pmat_mulVec, pow_zero, one_smul, mat_eq, cM_mul, ← mulVec_mulVec, cM_s1, cM_s2]
  constructor
  · intro h
    have h1 := congrFun h 0; have h2 := congrFun h 1; have h3 := congrFun h 2
    simp [mv3] at h1 h2 h3
    exact ⟨h2, h3⟩
  · rintro ⟨h1, h2⟩; refine funext (all3 ?_ ?_ ?_) <;> simp [mv3, hd0, hd1, hd2, h1, h2]

/-- **THE EXAMPLE.** `W = S_4`, `k = 1`, `h = 4`, `T = Tex`, `v = (s, s, s)` with `3 s⁴ = 1`. A deformation map exists. For each one the fibre over `v` has 2 points that are fixed by the transposition `s_1`,
1 point that is fixed by the element `s_1 s_2` of order three, and 1 point that is fixed by `s_1` and `s_2`, so by `S_3`. -/
theorem example_marks {c : W4} (hc : NCCount.IsCoxeterElt W4 c) {s0 : ℂ} (hs : 3 * s0 ^ 4 = 1) :
    (∃ T' Φ, IsGoodMap (P6R95.cx W4) 5 T' ∧ IsDeformMap (HXP6R95Aux.e W4 c) 0 (om 1 4) Tex T' Φ) ∧
    ∀ T' Φ, IsGoodMap (P6R95.cx W4) 5 T' → IsDeformMap (HXP6R95Aux.e W4 c) 0 (om 1 4) Tex T' Φ →
      {a | a ∈ LPark (HXP6R95Aux.e W4 c) 1 ∧ Φ a = ![s0, s0, s0] ∧ Ract (HXP6R95Aux.e W4 (s 1)) a = a}.ncard = 2 ∧
      {a | a ∈ LPark (HXP6R95Aux.e W4 c) 1 ∧ Φ a = ![s0, s0, s0] ∧ Ract (HXP6R95Aux.e W4 (s 1 * s 2)) a = a}.ncard = 1 ∧
      {a | a ∈ LPark (HXP6R95Aux.e W4 c) 1 ∧ Φ a = ![s0, s0, s0] ∧ Ract (HXP6R95Aux.e W4 (s 1)) a = a ∧ Ract (HXP6R95Aux.e W4 (s 2)) a = a}.ncard = 1 := by
  have hfin : NCCount.IsFinIrrRefl W4 := finIrr
  have ho := ord_cox hc
  obtain ⟨h1, h2, h3, h4, h5⟩ := real_setup hfin hc 0
  rw [ho] at h2 h3 h4 h5
  have hT : IsSystem (P6R95.cx W4) ((0 + 1) * 4 + 1) Tex := Tex_sys
  have hv : (![s0, s0, s0] : Fin 3 → ℂ) ∈ VT Tex := by
    refine all3 ?_ ?_ ?_
    · rw [(evT _).1]; simp; linear_combination s0 * hs
    · rw [(evT _).2.1]; simp; linear_combination s0 * hs
    · rw [(evT _).2.2]; simp; linear_combination s0 * hs
  refine ⟨?_, fun T' Φ hT' hΦ => ?_⟩
  · obtain ⟨T', hT'⟩ := good_exists h1 h2 h3 0 h4 h5
    obtain ⟨Φ, hΦ⟩ := deform_exists h1 h2 h3 h4 h5 hT hT'
    exact ⟨T', Φ, hT', hΦ⟩
  · have E1 : FixS {(HXP6R95Aux.e W4 (s 1), 0)} (om (0 + 1) 4) = plane := by
      ext x; rw [mem_FixS, Set.forall_mem_singleton, fix1]; rfl
    have E2 : FixS {(HXP6R95Aux.e W4 (s 1 * s 2), 0)} (om (0 + 1) 4) = diag := by
      ext x; rw [mem_FixS, Set.forall_mem_singleton, fix12]; rfl
    have E3 : FixS {(HXP6R95Aux.e W4 (s 1), 0), (HXP6R95Aux.e W4 (s 2), 0)} (om (0 + 1) 4) = diag := by
      ext x; rw [mem_FixS, Set.forall_mem_insert, Set.forall_mem_singleton, fix1, fix2]; rfl
    have m1 := fibre_marks h1 h2 h3 h4 h5 hT hT' hΦ hv {(HXP6R95Aux.e W4 (s 1), 0)} (by rw [Set.forall_mem_singleton, fix1]; rfl) (E1 ▸ coord2)
    have m2 := fibre_marks h1 h2 h3 h4 h5 hT hT' hΦ hv {(HXP6R95Aux.e W4 (s 1 * s 2), 0)} (by rw [Set.forall_mem_singleton, fix12]; exact ⟨rfl, rfl⟩) (E2 ▸ coord1)
    have m3 := fibre_marks h1 h2 h3 h4 h5 hT hT' hΦ hv {(HXP6R95Aux.e W4 (s 1), 0), (HXP6R95Aux.e W4 (s 2), 0)}
      (by rw [Set.forall_mem_insert, Set.forall_mem_singleton, fix1, fix2]; exact ⟨rfl, rfl⟩) (E3 ▸ coord1)
    rw [test_C2 hs] at m1; rw [test_C3 hs] at m2 m3
    simp only [Set.forall_mem_singleton] at m1 m2
    simp only [Set.forall_mem_insert, Set.forall_mem_singleton] at m3
    exact ⟨m1, m2, m3⟩

end example3

end PLF1
