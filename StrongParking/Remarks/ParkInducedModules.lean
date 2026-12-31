/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.S11_6

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The permutation module of `Park_c(k)` as a sum of induced modules

The module form of `parkEquiv` and `parkEquiv_smul` of `Remarks/S11_6.lean`, for the sentence of the text on the Narayana and Kirkman numbers (Remark 11.8):
"The permutation module ℂ[Park_c(k)] is the sum, over the elements of NC^(k), of the modules induced from the trivial module of W_X, X = Fix(v_0)."

* `parkModuleEquiv` : the isomorphism of the representations of `W`; `parkModule_iso` : it exists.
* `indTrivialEquiv` : the module induced from the trivial module of a subgroup `H` of `G` is `k[G/H]`. A step; the sentence itself is in `parkModuleEquiv`.

No published theorem is a hypothesis.
-/

set_option autoImplicit false

namespace StrongParking.Remark116

section Induced

variable (k : Type) [CommRing k] {G : Type} [Group G] (H : Subgroup G)

/-- The `k`-linear map `Ind_H^G(k) → k[G/H]` with `[x ⊗ a] ↦ a · (x⁻¹ H)`. -/
noncomputable def indTrivialToPerm :
    Representation.IndV H.subtype (Representation.trivial k H k) →ₗ[k] MonoidAlgebra k (G ⧸ H) :=
  Representation.Coinvariants.lift _ (TensorProduct.lift
    ((Finsupp.lift (k →ₗ[k] MonoidAlgebra k (G ⧸ H)) k G
        fun x => LinearMap.toSpanSingleton k _ (MonoidAlgebra.single (QuotientGroup.mk x⁻¹) 1)) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap))
    fun h => by
      ext x
      have e : (QuotientGroup.mk (x⁻¹ * (h : G)⁻¹) : G ⧸ H) = QuotientGroup.mk x⁻¹ :=
        QuotientGroup.mk_mul_of_mem _ (inv_mem h.2)
      simp [e]

theorem indTrivialToPerm_mk (x : G) (a : k) :
    indTrivialToPerm k H (Representation.IndV.mk H.subtype (Representation.trivial k H k) x a)
      = a • MonoidAlgebra.single (QuotientGroup.mk x⁻¹ : G ⧸ H) 1 := by
  simp [indTrivialToPerm, Representation.IndV.mk]

theorem indV_mk_mul (h : H) (x : G) (a : k) :
    Representation.IndV.mk H.subtype (Representation.trivial k H k) ((h : G) * x) a
      = Representation.IndV.mk H.subtype (Representation.trivial k H k) x a := by
  refine (Representation.Coinvariants.mk_eq_iff _).2 (Representation.Coinvariants.mem_ker_of_eq h
    (TensorProduct.tmul k (MonoidAlgebra.single x 1) a) _ ?_)
  simp

/-- The `k`-linear map `k[G/H] → Ind_H^G(k)` with `x H ↦ [x⁻¹ ⊗ 1]`. -/
noncomputable def permToIndTrivial :
    MonoidAlgebra k (G ⧸ H) →ₗ[k] Representation.IndV H.subtype (Representation.trivial k H k) :=
  (Finsupp.linearCombination k fun q : G ⧸ H =>
      Quotient.liftOn' q (fun x => Representation.IndV.mk H.subtype (Representation.trivial k H k) x⁻¹ 1)
        fun x y hxy => by
          have h1 : x⁻¹ * y ∈ H := QuotientGroup.leftRel_apply.1 hxy
          have h2 := indV_mk_mul k H ⟨x⁻¹ * y, h1⟩ y⁻¹ 1
          have h3 : x⁻¹ * y * y⁻¹ = x⁻¹ := by group
          simpa only [h3] using h2) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

theorem permToIndTrivial_single (x : G) (a : k) :
    permToIndTrivial k H (MonoidAlgebra.single (QuotientGroup.mk x) a)
      = a • Representation.IndV.mk H.subtype (Representation.trivial k H k) x⁻¹ 1 := by
  simp [permToIndTrivial]

/-- **The module induced from the trivial module of a subgroup `H` of `G` is the permutation module `k[G/H]`.**

Printed words (the identification used by Remark 11.8): "the modules induced from the trivial module of W_X".
Here the induced module is Mathlib's `Representation.ind`, the coinvariants `(k[G] ⊗ k)_H`.
Hand proof: `[x ⊗ a] ↦ a · x⁻¹H` is well defined because `[h x ⊗ a] = [x ⊗ a]` for `h` in `H`; the map
`x H ↦ [x⁻¹ ⊗ 1]` is well defined for the same reason; the two are inverse to each other; `g` sends `[x ⊗ a]`
to `[x g⁻¹ ⊗ a]`, which goes to `a · g x⁻¹ H`.
Fidelity: stated for every commutative ring `k`, every group and every subgroup. It is not the whole printed sentence: `ℂ[Park_c(k)]` and the sum over
`NC^(k)` are in `parkModuleEquiv`. -/
noncomputable def indTrivialEquiv :
    Representation.Equiv (Representation.ind H.subtype (Representation.trivial k H k))
      (Representation.ofMulAction k G (G ⧸ H)) :=
  Representation.Equiv.mk
    (LinearEquiv.ofLinearMap (indTrivialToPerm k H) (permToIndTrivial k H)
      (by
        refine MonoidAlgebra.lhom_ext' fun q => LinearMap.ext_ring ?_
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        change indTrivialToPerm k H (permToIndTrivial k H (MonoidAlgebra.single (QuotientGroup.mk x : G ⧸ H) 1))
          = MonoidAlgebra.single (QuotientGroup.mk x : G ⧸ H) 1
        rw [permToIndTrivial_single, one_smul, indTrivialToPerm_mk, one_smul, inv_inv])
      (by
        refine Representation.IndV.hom_ext _ _ fun x => LinearMap.ext_ring ?_
        change permToIndTrivial k H (indTrivialToPerm k H (Representation.IndV.mk _ _ x 1))
          = Representation.IndV.mk H.subtype (Representation.trivial k H k) x 1
        rw [indTrivialToPerm_mk, one_smul, permToIndTrivial_single, one_smul, inv_inv]))
    fun g => by
      refine Representation.IndV.hom_ext _ _ fun x => LinearMap.ext_ring ?_
      change indTrivialToPerm k H (Representation.ind H.subtype (Representation.trivial k H k) g
          (Representation.IndV.mk _ _ x 1))
        = Representation.ofMulAction k G (G ⧸ H) g (indTrivialToPerm k H (Representation.IndV.mk _ _ x 1))
      rw [Representation.ind_mk, indTrivialToPerm_mk, indTrivialToPerm_mk, one_smul, one_smul,
        Representation.ofMulAction_single, mul_inv_rev, inv_inv]
      rfl

theorem indTrivialEquiv_symm_single (x : G) :
    (indTrivialEquiv k H).toLinearEquiv.symm (MonoidAlgebra.single (QuotientGroup.mk x) 1)
      = Representation.IndV.mk H.subtype (Representation.trivial k H k) x⁻¹ 1 :=
  (permToIndTrivial_single k H x 1).trans (one_smul _ _)

end Induced

section Parking

open ComplexParking.Types (fixSp ptStab)
open ComplexParking.Sieve (NC)
open ComplexParking
open scoped DirectSum

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

/-- The subgroup `W_X` of `W` with `X = Fix(v_0)`. -/
abbrev parkStab {c : W} {k : ℕ} (v : NC c k) : Subgroup W := ptStab W (fixSp (v.1 0))

/-- The module induced to `W` from the trivial module `ℂ` of `W_X`, `X = Fix(v_0)`. -/
noncomputable abbrev parkInd {c : W} {k : ℕ} (v : NC c k) :=
  Representation.ind (parkStab v).subtype (Representation.trivial ℂ (parkStab v) ℂ)

open Classical in
/-- The underlying linear isomorphism of `parkModuleEquiv`. -/
noncomputable def parkModuleLinearEquiv (c : W) (k : ℕ) :
    MonoidAlgebra ℂ (LPark c k) ≃ₗ[ℂ]
      ⨁ v : NC c k, Representation.IndV (parkStab v).subtype (Representation.trivial ℂ (parkStab v) ℂ) :=
  (MonoidAlgebra.coeffLinearEquiv ℂ) ≪≫ₗ Finsupp.domLCongr (parkEquiv c k) ≪≫ₗ
    sigmaFinsuppLequivDFinsupp ℂ ≪≫ₗ
    DFinsupp.mapRange.linearEquiv fun v =>
      (MonoidAlgebra.coeffLinearEquiv ℂ).symm ≪≫ₗ (indTrivialEquiv ℂ (parkStab v)).toLinearEquiv.symm

open Classical in
/-- The element `(u W_X; v_0, .., v_k)` goes to `[u⁻¹ ⊗ 1]` in the summand of `(v_0, .., v_k)`. An auxiliary formula; that the map commutes with `W` is in `parkModuleEquiv`. -/
theorem parkModuleLinearEquiv_single {c : W} {k : ℕ} (u : W) (v : NC c k) :
    parkModuleLinearEquiv c k (MonoidAlgebra.single (mk u v) 1)
      = DirectSum.lof ℂ (NC c k)
          (fun v => Representation.IndV (parkStab v).subtype (Representation.trivial ℂ (parkStab v) ℂ)) v
          (Representation.IndV.mk (parkStab v).subtype (Representation.trivial ℂ (parkStab v) ℂ) u⁻¹ 1) := by
  have h1 : parkEquiv c k (mk u v) = ⟨v, QuotientGroup.mk u⟩ := by
    rw [← Equiv.eq_symm_apply, parkEquiv_symm]
  unfold parkModuleLinearEquiv
  simp only [LinearEquiv.trans_apply, MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single,
    Finsupp.domLCongr_single, h1]
  have h2 : sigmaFinsuppLequivDFinsupp ℂ
      (Finsupp.single (⟨v, QuotientGroup.mk u⟩ : Σ v : NC c k, W ⧸ parkStab v) (1 : ℂ))
        = DFinsupp.single v (Finsupp.single (QuotientGroup.mk u) 1) := by
    rw [sigmaFinsuppLequivDFinsupp_apply]
    exact sigmaFinsuppEquivDFinsupp_single _ _
  erw [h2, DFinsupp.mapRange.linearEquiv_apply, DFinsupp.mapRange_single]
  refine congrArg (DFinsupp.single v) ?_
  exact indTrivialEquiv_symm_single ℂ (parkStab v) u

open Classical in
/-- **Remark 11.8, modules: `ℂ[Park_c(k)]` is the direct sum over `NC^(k)` of the induced modules.**

Printed words: "The permutation module ℂ[Park_c(k)] is the sum, over the elements of NC^(k), of the modules induced
from the trivial module of W_X, X = Fix(v_0)."
Statement: a `W`-linear isomorphism from the permutation representation of `W` on `Park_c(k)` to the direct sum
over the tuples `v = (v_0, .., v_k)` of `NC^(k)(c)` of `Ind_{W_X}^W ℂ`, `X = Fix(v_0)`. The induced module is
Mathlib's `Representation.ind`; `indTrivialEquiv` identifies it with `ℂ[W/W_X]`.
Hand proof: by `parkEquiv` the set `Park_c(k)` is the disjoint union of the sets `W/W_X`, and `W` acts on each by
left multiplication (`parkEquiv_smul`). The permutation module of a disjoint union of `W`-sets is the direct sum of
the permutation modules, and `ℂ[W/W_X]` is `Ind_{W_X}^W ℂ` (`indTrivialEquiv`). On the basis,
`(u W_X; v)` goes to `[u⁻¹ ⊗ 1]` in the summand `v`; `w` sends both sides to the image of `(w u W_X; v)`.
Fidelity: the statement holds here for every subgroup `W` of `GL_n(ℂ)`, every `c` in `W` and every `k`; the
hypotheses of the paper (W a finite irreducible reflection group, c regular, k at least 1) are not needed and not
assumed. `NC c k` is the set of the tuples with `k + 1` entries, product `c` and additive lengths. The field is `ℂ`. No published theorem is a hypothesis. -/
noncomputable def parkModuleEquiv (c : W) (k : ℕ) :
    Representation.Equiv (Representation.ofMulAction ℂ W (LPark c k))
      (Representation.directSum fun v : NC c k => parkInd v) :=
  Representation.Equiv.mk (parkModuleLinearEquiv c k) fun w => by
    refine MonoidAlgebra.lhom_ext' fun a => LinearMap.ext_ring ?_
    obtain ⟨u, v, rfl⟩ := LPark_cases a
    change parkModuleLinearEquiv c k (Representation.ofMulAction ℂ W (LPark c k) w (MonoidAlgebra.single (mk u v) 1))
      = Representation.directSum (fun v : NC c k => parkInd v) w
          (parkModuleLinearEquiv c k (MonoidAlgebra.single (mk u v) 1))
    rw [Representation.ofMulAction_single, smul_mk, parkModuleLinearEquiv_single, parkModuleLinearEquiv_single,
      Representation.directSum_apply, DirectSum.lmap_lof, Representation.ind_mk, mul_inv_rev]

/-- **Remark 11.8, the existence statement**: `ℂ[Park_c(k)]` is isomorphic, as a `W`-module, to the direct sum of
the modules induced from the trivial modules of the `W_X`.

Printed words: "The permutation module ℂ[Park_c(k)] is the sum, over the elements of NC^(k), of the modules induced
from the trivial module of W_X, X = Fix(v_0)."
Hand proof: `parkModuleEquiv` is such an isomorphism.
Fidelity: the sentence, stated as the existence of an isomorphism of representations; the notes on `W`, `c` and `k` at
`parkModuleEquiv` hold here too. No published theorem is a hypothesis. -/
theorem parkModule_iso (c : W) (k : ℕ) :
    Nonempty (Representation.Equiv (Representation.ofMulAction ℂ W (LPark c k))
      (Representation.directSum fun v : NC c k => parkInd v)) :=
  ⟨parkModuleEquiv c k⟩

end Parking

end StrongParking.Remark116
