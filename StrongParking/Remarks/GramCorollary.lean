/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.GramDuality
public import StrongParking.OpenCase

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Corollary 12.10 for three groups that are given by one matrix each

## Hand proof

The theorems duality32, duality33, duality34 (module GramDuality) give the three premises of the theorems G32, G33, G34 of the module OpenCase, which are Theorem 12.9 for the unitary degrees 12 and 24, 6 and 12, 6 and 12.

## Fidelity statement

* corollary32 : for each primitive third root of unity w, the group grp (M32 w) of the explicit matrix M32 w has a system of degree 31 = h + 1 that is not reduced. corollary33 : the same for M33 w and the degree 19. corollary34 : the same for M34 w and the degree 43.
* A system of degree D (IsSystem) is an element of the space of the equivariant tuples F of n homogeneous polynomials of degree D that has 0 as its only common zero. Reduced: 1 is not an eigenvalue of the differential of F at a fixed point of F.
* There is no other hypothesis. The print says "Let W be G_32, G_33 or G_34"; this file says it for the groups of the matrices. What would identify the two is in the fidelity statement of the module GramDuality.
-/

set_option autoImplicit false

namespace StrongParking.GramCorollary

open StrongParking.GramGroup (grp)
open StrongParking.GramDuality

/-- **Corollary 12.10, the case G_32.** -/
theorem corollary32 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) : ∃ F, PARKDEGEN.IsSystem (grp (M32 ω)) 31 F ∧ ¬ PaperP.Reduced F :=
  OpenCase.G32 (duality32 hω).1 (duality32 hω).2.2 (duality32 hω).2.1

/-- **Corollary 12.10, the case G_33.** -/
theorem corollary33 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) : ∃ F, PARKDEGEN.IsSystem (grp (M33 ω)) 19 F ∧ ¬ PaperP.Reduced F :=
  OpenCase.G33 (duality33 hω).1 (duality33 hω).2.2 (duality33 hω).2.1

/-- **Corollary 12.10, the case G_34.** -/
theorem corollary34 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) : ∃ F, PARKDEGEN.IsSystem (grp (M34 ω)) 43 F ∧ ¬ PaperP.Reduced F :=
  OpenCase.G34 (duality34 hω).1 (duality34 hω).2.2 (duality34 hω).2.1

end StrongParking.GramCorollary
