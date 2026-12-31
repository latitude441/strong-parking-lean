/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.GramDegree

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The integer matrices for the groups with the names G_32, G_33 and G_34, and their checks

## Hand proof

Each check is an equation or an inequality between integers, and the kernel of Lean computes it (decide +kernel; no compiled code is trusted). For each of the three cases:
G is the Gram matrix, A the matrix of the generators, K the matrix of the vectors C^k e_1, L with L K = d 1, P the companion matrix, R the rows (p_i, c_i, entries to the right) of 6 G = U^* D U (first case) and 12 G = U^* D U (the two others).
The search for short vectors goes through 116, 65 and 158 pairs of integers. The count of the vectors over the field with three elements goes through 3^4, 3^5 and 3^6 vectors.
For the second case G33' = G33 + S33 S33^*, S33 = G33 K33 T33; its search has the bound 2 and goes through 111 pairs.
The vector w(l) = (l^(n-1) + .., .., 1) of the Horner values satisfies P w(l) = l w(l) if l is a zero of the polynomial of P.

## Fidelity statement

* checks32, checks33, checks34, good32, good33, good34, good33' : the finite conditions of the module GramCheck for these matrices. Not one of them lists an element or a root of a group.
* w32_eig, w33_eig, w34_eig : the eigenvector of the companion matrix for each zero l of its polynomial.
-/

set_option autoImplicit false

namespace StrongParking.GramGroups

open Matrix
open StrongParking.GramCheck StrongParking.GramDegree
open ComplexParking (IsCRG IsDuality IsDegrees)

/-! ### G32 -/

def G32 : Matrix (Fin 4) (Fin 4) Q := !![⟨3, 0⟩, ⟨-1, -2⟩, ⟨0, 0⟩, ⟨0, 0⟩; ⟨1, 2⟩, ⟨3, 0⟩, ⟨1, 2⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, -2⟩, ⟨3, 0⟩, ⟨-1, -2⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 2⟩, ⟨3, 0⟩]
def A32 : Matrix (Fin 4) (Fin 4) Q := !![⟨1, -1⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩; ⟨1, 1⟩, ⟨1, -1⟩, ⟨1, 1⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, -1⟩, ⟨-1, -1⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, -1⟩]
def K32 : Matrix (Fin 4) (Fin 4) Q := !![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩]
def L32 : Matrix (Fin 4) (Fin 4) Q := !![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩]
def P32 : Matrix (Fin 4) (Fin 4) Q := !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩; ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩; ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩]
def R32 : Fin 4 → Row := ![(2, 3, [⟨-1, -2⟩, ⟨0, 0⟩, ⟨0, 0⟩]), (3, 2, [⟨1, 2⟩, ⟨0, 0⟩]), (1, 3, [⟨-2, -4⟩]), (6, 1, [])]
def U32 : Matrix (Fin 4) (Fin 4) Q := !![⟨3, 0⟩, ⟨-1, -2⟩, ⟨0, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 2⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨-2, -4⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]

theorem checks32 : Checks 4 G32 A32 3 ⟨0, 1⟩ 2 30 ![12, 18, 24, 30] K32 L32 P32 ⟨1, 0⟩ where
  hN0 := by decide
  diag := by decide +kernel
  hz := by decide +kernel
  hz1 := by decide +kernel
  hA := by decide +kernel
  conn := by decide +kernel
  units := ⟨{⟨0, 1⟩, ⟨-1, -1⟩}, ![⟨1, 2⟩, ⟨-1, -2⟩, ⟨1, 2⟩, ⟨-1, -2⟩], ![1, 0, 1, 2], by decide +kernel, by decide +kernel⟩
  count := by decide +kernel
  hh := by decide
  he := by decide +kernel
  einj := by decide +kernel
  hδ := by decide +kernel
  hK := by decide +kernel
  hC := by decide +kernel

theorem good32 : Good G32 6 (3 - 1) R32 :=
  ⟨by decide, by decide +kernel, by decide +kernel, fun x => by
    rw [show tri R32 = U32 by decide +kernel]
    have h0 : (⟨0, 0⟩ : Q) = 0 := rfl
    simp [R32, U32, dg, val, dot, mulVec, dotProduct, Fin.sum_univ_succ, List.ofFn_succ, h0, add_assoc]
    try ring, by decide +kernel⟩

/-- the polynomial of the companion matrix and its eigenvector -/
def w32 (ω l : ℂ) : Fin 4 → ℂ := ![l ^ 3 - ω * l ^ 2 - (1 + ω) * l - 1, l ^ 2 - ω * l - (1 + ω), l - ω, 1]

theorem w32_eig {ω : ℂ} (hs : 1 + ω + ω ^ 2 = 0) {l : ℂ} (hl : l ^ 4 - ω * l ^ 3 - (1 + ω) * l ^ 2 - l + ω = 0) : cm hs P32 *ᵥ w32 ω l = l • w32 ω l := by
  funext i
  fin_cases i <;> simp [cm, P32, w32, mulVec, dotProduct, Fin.sum_univ_succ, emb_apply, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] <;> first | ring1 | linear_combination -hl | linear_combination hl

theorem w32_ne (ω l : ℂ) : w32 ω l ≠ 0 := fun h => one_ne_zero (congrFun h 3)

/-! ### G33 -/

def G33 : Matrix (Fin 5) (Fin 5) Q := !![⟨2, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩; ⟨-1, 0⟩, ⟨2, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩, ⟨2, 0⟩, ⟨1, 1⟩, ⟨-1, -1⟩; ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨2, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩]
def A33 : Matrix (Fin 5) (Fin 5) Q := !![⟨2, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩; ⟨-1, 0⟩, ⟨2, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩, ⟨2, 0⟩, ⟨1, 1⟩, ⟨-1, -1⟩; ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨2, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩]
def K33 : Matrix (Fin 5) (Fin 5) Q := !![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨-1, -1⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩]
def L33 : Matrix (Fin 5) (Fin 5) Q := !![⟨1, 1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, -1⟩, ⟨1, 1⟩; ⟨0, 0⟩, ⟨1, 1⟩, ⟨-1, 0⟩, ⟨-1, -1⟩, ⟨1, 0⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, -1⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 0⟩, ⟨0, 1⟩]
def P33 : Matrix (Fin 5) (Fin 5) Q := !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩; ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩; ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, -1⟩]
def R33 : Fin 5 → Row := ![(6, 2, [⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]), (2, 3, [⟨-2, 0⟩, ⟨-2, 0⟩, ⟨0, 0⟩]), (1, 4, [⟨1, 3⟩, ⟨-3, -3⟩]), (1, 3, [⟨1, -2⟩]), (8, 1, [])]
def U33 : Matrix (Fin 5) (Fin 5) Q := !![⟨2, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨3, 0⟩, ⟨-2, 0⟩, ⟨-2, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨1, 3⟩, ⟨-3, -3⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨1, -2⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]

theorem checks33 : Checks 5 G33 A33 2 ⟨-1, 0⟩ 1 18 ![4, 6, 10, 12, 18] K33 L33 P33 ⟨1, 1⟩ where
  hN0 := by decide
  diag := by decide +kernel
  hz := by decide +kernel
  hz1 := by decide +kernel
  hA := by decide +kernel
  conn := by decide +kernel
  units := ⟨{⟨-1, 0⟩}, ![⟨-2, 0⟩, ⟨-2, 0⟩, ⟨-2, 0⟩, ⟨-2, 0⟩, ⟨-2, -2⟩], ![1, 0, 1, 1, 2], by decide +kernel, by decide +kernel⟩
  count := by decide +kernel
  hh := by decide
  he := by decide +kernel
  einj := by decide +kernel
  hδ := by decide +kernel
  hK := by decide +kernel
  hC := by decide +kernel

theorem good33 : Good G33 12 (2 - 1) R33 :=
  ⟨by decide, by decide +kernel, by decide +kernel, fun x => by
    rw [show tri R33 = U33 by decide +kernel]
    have h0 : (⟨0, 0⟩ : Q) = 0 := rfl
    simp [R33, U33, dg, val, dot, mulVec, dotProduct, Fin.sum_univ_succ, List.ofFn_succ, h0, add_assoc]
    try ring, by decide +kernel⟩

/-- the polynomial of the companion matrix and its eigenvector -/
def w33 (ω l : ℂ) : Fin 5 → ℂ := ![l ^ 4 + (1 + ω) * l ^ 3 + ω * l ^ 2 - (1 + ω) * l - ω, l ^ 3 + (1 + ω) * l ^ 2 + ω * l - (1 + ω), l ^ 2 + (1 + ω) * l + ω, l + (1 + ω), 1]

theorem w33_eig {ω : ℂ} (hs : 1 + ω + ω ^ 2 = 0) {l : ℂ} (hl : l ^ 5 + (1 + ω) * l ^ 4 + ω * l ^ 3 - (1 + ω) * l ^ 2 - ω * l + 1 = 0) : cm hs P33 *ᵥ w33 ω l = l • w33 ω l := by
  funext i
  fin_cases i <;> simp [cm, P33, w33, mulVec, dotProduct, Fin.sum_univ_succ, emb_apply, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] <;> first | ring1 | linear_combination -hl | linear_combination hl

theorem w33_ne (ω l : ℂ) : w33 ω l ≠ 0 := fun h => one_ne_zero (congrFun h 4)

def T33 : Matrix (Fin 5) (Fin 3) Q := !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩; ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩; ⟨0, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩; ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩; ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]
def S33 : Matrix (Fin 5) (Fin 3) Q := !![⟨0, 1⟩, ⟨1, 0⟩, ⟨-1, 0⟩; ⟨1, 0⟩, ⟨-1, 0⟩, ⟨1, 1⟩; ⟨-1, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩; ⟨0, -1⟩, ⟨-1, 0⟩, ⟨1, 1⟩]
def G33' : Matrix (Fin 5) (Fin 5) Q := !![⟨5, 0⟩, ⟨-2, 2⟩, ⟨0, -2⟩, ⟨-1, -1⟩, ⟨-2, 1⟩; ⟨-4, -2⟩, ⟨5, 0⟩, ⟨-3, 1⟩, ⟨-1, 1⟩, ⟨3, 1⟩; ⟨2, 2⟩, ⟨-4, -1⟩, ⟨5, 0⟩, ⟨2, 1⟩, ⟨-4, -3⟩; ⟨0, 1⟩, ⟨-2, -1⟩, ⟨1, -1⟩, ⟨3, 0⟩, ⟨-1, -1⟩; ⟨-3, -1⟩, ⟨2, -1⟩, ⟨-1, 3⟩, ⟨0, 1⟩, ⟨5, 0⟩]
def R33' : Fin 5 → Row := ![(12012, 5, [⟨-2, 2⟩, ⟨0, -2⟩, ⟨-1, -1⟩, ⟨-2, 1⟩]), (924, 13, [⟨-11, 1⟩, ⟨-7, 1⟩, ⟨5, 3⟩]), (165, 28, [⟨9, 19⟩, ⟨-25, -21⟩]), (65, 33, [⟨5, -22⟩]), (69160, 1, [])]
def U33' : Matrix (Fin 5) (Fin 5) Q := !![⟨5, 0⟩, ⟨-2, 2⟩, ⟨0, -2⟩, ⟨-1, -1⟩, ⟨-2, 1⟩; ⟨0, 0⟩, ⟨13, 0⟩, ⟨-11, 1⟩, ⟨-7, 1⟩, ⟨5, 3⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨28, 0⟩, ⟨9, 19⟩, ⟨-25, -21⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨33, 0⟩, ⟨5, -22⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]

theorem good33' : Good G33' 60060 2 R33' :=
  ⟨by decide, by decide +kernel, by decide +kernel, fun x => by
    rw [show tri R33' = U33' by decide +kernel]
    have h0 : (⟨0, 0⟩ : Q) = 0 := rfl
    simp [R33', U33', dg, val, dot, mulVec, dotProduct, Fin.sum_univ_succ, List.ofFn_succ, h0, add_assoc]
    try ring, by decide +kernel⟩

/-! ### G34 -/

def G34 : Matrix (Fin 6) (Fin 6) Q := !![⟨2, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩; ⟨-1, 0⟩, ⟨2, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩, ⟨2, 0⟩, ⟨1, 1⟩, ⟨-1, -1⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 1⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨2, 0⟩]
def A34 : Matrix (Fin 6) (Fin 6) Q := !![⟨2, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩; ⟨-1, 0⟩, ⟨2, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩, ⟨2, 0⟩, ⟨1, 1⟩, ⟨-1, -1⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 1⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨2, 0⟩]
def K34 : Matrix (Fin 6) (Fin 6) Q := !![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, -1⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨-1, -2⟩, ⟨-1, -1⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, ⟨-1, 0⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩]
def L34 : Matrix (Fin 6) (Fin 6) Q := !![⟨-1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, 0⟩; ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨1, 1⟩]
def P34 : Matrix (Fin 6) (Fin 6) Q := !![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩; ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩; ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, -1⟩]
def R34 : Fin 6 → Row := ![(6, 2, [⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]), (2, 3, [⟨-2, 0⟩, ⟨-2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]), (1, 4, [⟨1, 3⟩, ⟨-3, -3⟩, ⟨0, 0⟩]), (1, 3, [⟨1, -2⟩, ⟨0, 0⟩]), (2, 2, [⟨3, 3⟩]), (6, 1, [])]
def U34 : Matrix (Fin 6) (Fin 6) Q := !![⟨2, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨3, 0⟩, ⟨-2, 0⟩, ⟨-2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨1, 3⟩, ⟨-3, -3⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨1, -2⟩, ⟨0, 0⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨3, 3⟩; ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]

theorem checks34 : Checks 6 G34 A34 2 ⟨-1, 0⟩ 1 42 ![6, 12, 18, 24, 30, 42] K34 L34 P34 ⟨-1, 0⟩ where
  hN0 := by decide
  diag := by decide +kernel
  hz := by decide +kernel
  hz1 := by decide +kernel
  hA := by decide +kernel
  conn := by decide +kernel
  units := ⟨{⟨-1, 0⟩}, ![⟨-2, 0⟩, ⟨-2, 0⟩, ⟨-2, 0⟩, ⟨-2, 0⟩, ⟨-2, -2⟩, ⟨2, 2⟩], ![1, 0, 1, 1, 2, 4], by decide +kernel, by decide +kernel⟩
  count := by decide +kernel
  hh := by decide
  he := by decide +kernel
  einj := by decide +kernel
  hδ := by decide +kernel
  hK := by decide +kernel
  hC := by decide +kernel

theorem good34 : Good G34 12 (2 - 1) R34 :=
  ⟨by decide, by decide +kernel, by decide +kernel, fun x => by
    rw [show tri R34 = U34 by decide +kernel]
    have h0 : (⟨0, 0⟩ : Q) = 0 := rfl
    simp [R34, U34, dg, val, dot, mulVec, dotProduct, Fin.sum_univ_succ, List.ofFn_succ, h0, add_assoc]
    try ring, by decide +kernel⟩

/-- the polynomial of the companion matrix and its eigenvector -/
def w34 (ω l : ℂ) : Fin 6 → ℂ := ![l ^ 5 + (1 + ω) * l ^ 4 + ω * l ^ 3 - l ^ 2 - (1 + ω) * l - ω, l ^ 4 + (1 + ω) * l ^ 3 + ω * l ^ 2 - l - (1 + ω), l ^ 3 + (1 + ω) * l ^ 2 + ω * l - 1, l ^ 2 + (1 + ω) * l + ω, l + (1 + ω), 1]

theorem w34_eig {ω : ℂ} (hs : 1 + ω + ω ^ 2 = 0) {l : ℂ} (hl : l ^ 6 + (1 + ω) * l ^ 5 + ω * l ^ 4 - l ^ 3 - (1 + ω) * l ^ 2 - ω * l + 1 = 0) : cm hs P34 *ᵥ w34 ω l = l • w34 ω l := by
  funext i
  fin_cases i <;> simp [cm, P34, w34, mulVec, dotProduct, Fin.sum_univ_succ, emb_apply, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] <;> first | ring1 | linear_combination -hl | linear_combination hl

theorem w34_ne (ω l : ℂ) : w34 ω l ≠ 0 := fun h => one_ne_zero (congrFun h 5)

end StrongParking.GramGroups
