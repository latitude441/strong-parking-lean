/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.S12_7b

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The four values of lambda in the table of Section B.7

Place: "The Strong Parking Conjecture for reflection groups", Section B.7, "The check", the last column of the table.

=== PRINTED TEXT
The last column of the table gives the number $\lambda$ with $T(v) = \lambda v$ at the stated vector $v$, for $T$ as printed above, before this multiplication.
The entries of this column: $G_{25}$: $12$; $G_{26}$: $-763$; $G_{24}$: $361 + 180\alpha$; $G_{27}$: $3907685673$.

=== PROOF IN WORDS
Substitution. `T25_den`, `T26_den`, `T24_den`, `T27_den` write each printed map as a list of monomials, up to one constant. The lists at the stated vector are `ck25k`, `ck26k`, `ck24k`, `ck27k`.
For G_24 the constant is 1/(c^2 e) with c = -864 - 432 alpha and e = -5184 - 2592 alpha, and c^2 e (361 + 180 alpha) = 1219965566976 - 263632527360 alpha, because alpha^2 = -alpha - 2. For G_27 it is a quotient of integers.

=== WHAT THE THEOREM SAYS
`line_values`: T(v) = lambda v for the printed maps `T25`, `T26`, `T24`, `T27` of Remark 12.8 and the vectors (1,-1,0), (1,0,0), (1,0,0), (0,0,1), with the four printed numbers. `al` is alpha = (-1 + sqrt(-7))/2.

=== WHAT IT DOES NOT SAY
It does not state the ranks 741, 1596, 990, 4278 of the same table; `four_ranks` in `FourRanks.lean` states them over the complex numbers. The equality dT(v) u = lambda u is in `remark_12_7_systems`, in the form of the eigenvalue 1 at a fixed point on the line.
That f_2 and f_3 have the leading coefficient 1, as printed, is `leading_one` in `TextLeadingOne.lean`; the values for G_24 and G_27 depend on it.
These are four explicit maps, so a computation is the proof that the paper gives also.

=== READER
A separate AI reader read the Lean statements and their definitions, not the proofs, and compared them with the printed sentences. This is not a check by a person.
Reader verdict, `line_values`: FAITHFUL ON A SMALLER SCOPE than the table: the column lambda only. The ranks of the table are not in the theorem. The reader computed the four values again from the Lean definitions in exact arithmetic. The reader did not compare the maps and the vectors with the print; for the maps this comparison is in `S12_7b.lean` (`remark_12_7_printed_maps`).
-/

namespace StrongParking.TextLineValues

open MvPolynomial Matrix
open StrongParking.Remark127

theorem line_values :
    (fun i => eval ![1, -1, 0] (T25 i)) = (12 : ℂ) • ![(1 : ℂ), -1, 0] ∧
    (fun i => eval ![1, 0, 0] (T26 i)) = (-763 : ℂ) • ![(1 : ℂ), 0, 0] ∧
    (fun i => eval ![1, 0, 0] (T24 i)) = (361 + 180 * al) • ![(1 : ℂ), 0, 0] ∧
    (fun i => eval ![0, 0, 1] (T27 i)) = (3907685673 : ℂ) • ![(0 : ℂ), 0, 1] := by
  have p25 : ![(1 : ℂ), -1, 0] = ![((1 : ℤ) : ℂ), ((-1 : ℤ) : ℂ), ((0 : ℤ) : ℂ)] := by simp
  have p1 : ![(1 : ℂ), 0, 0] = ![((1 : ℤ) : ℂ), ((0 : ℤ) : ℂ), ((0 : ℤ) : ℂ)] := by simp
  have p3 : ![(0 : ℂ), 0, 1] = ![((0 : ℤ) : ℂ), ((0 : ℤ) : ℂ), ((1 : ℤ) : ℂ)] := by simp
  have h24 : c24⁻¹ * c24⁻¹ * e24⁻¹ * (1219965566976 + -263632527360 * al) = 361 + 180 * al := by
    have h1 : c24 * c24 * e24 * (361 + 180 * al) = 1219965566976 + -263632527360 * al := by
      have h := al_sq
      push_cast at h
      rw [c24, e24]
      linear_combination (-1308488048640 - 609982783488 * al - 87071293440 * al ^ 2) * h
    rw [← h1]
    have h2 := c24_ne
    have h3 := e24_ne
    field_simp
  have h27 : r27 * (-233629242946289212500000) = 3907685673 := by rw [r27]; norm_num
  refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun i => ?_, funext fun i => ?_⟩
  · rw [T25_den, p25, evZ_den, ck25k.1 i]
    fin_cases i <;> simp [cv]
  · rw [T26_den, p1, evZ_den, ck26k.1 i]
    fin_cases i <;> simp [cv]
  · rw [T24_den, map_mul, eval_C, p1, evZ_den, ck24k.1 i, ← h24]
    fin_cases i <;> simp [cv]
  · rw [T27_den, map_mul, eval_C, p3, evZ_den, ck27k.1 i, ← h27]
    fin_cases i <;> simp [cv]

end StrongParking.TextLineValues
