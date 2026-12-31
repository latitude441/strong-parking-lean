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
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Remark 11.8 of "The Strong Parking Conjecture for reflection groups".

Let W be a finite irreducible complex reflection group with (D) for h, and let X be a flat, that is, an intersection of mirrors. W_X is the group of the elements of W that fix each vector of X.

good_point. There is a point x in X whose stabilizer in W is W_X, and this stabilizer is conjugate to the pointwise stabilizer of Fix(p) for an element p below c. Proof. Let m = |W| and q = (m + 1)h + 1. So q > |W|. The library gives (exists_mod) an equivariant map T of degree q with a finite set P of fixed points such that each subspace L with T(L) in L contains q^(dim L) points of P, and such that for x in P the stabilizer of x is the pointwise stabilizer of u Fix(p) for some u in W and some p below c. T commutes with W. So T maps X to itself (X is the space of the vectors that W_X fixes, flat_fix), and it maps the intersection of X and Fix(r) to itself for each r in W. If r is not in W_X, this intersection is smaller than X and has at most q^(dim X - 1) points of P. Suppose that each point of P in X is fixed by some r that is not in W_X. Then q^(dim X) <= |W| q^(dim X - 1) < q^(dim X), a contradiction. So P has a point x in X that only the elements of W_X fix.

(1), ptStab_generated. Take x, p and u from good_point. For p below c the reflections t below p generate the pointwise stabilizer of Fix(p) (CoxC.parabolic in the library). If w is in W_X, then w fixes x. So u^(-1) w u fixes Fix(p) pointwise, and it is a product of reflections t below p and of their inverses. Each u t u^(-1) is a reflection that fixes u Fix(p) pointwise. So it fixes x and is in W_X. So w is a product of reflections in W_X and of their inverses. The other inclusion is clear.

(2), flat_eq_iInf. X is contained in the mirror of each reflection of W_X. In the other direction X is an intersection of mirrors, and the reflection of each of these mirrors fixes X pointwise, so it is in W_X.

(3) This is ext_fix_refl of the module on Remark 11.8. 

(4), iInf_ext. As X is contained in H, wedge^i X is contained in wedge^i H. In the other direction let x be in all spaces wedge^i H. By (3) each reflection of W_X fixes x. By (2) X is the space of the vectors that all these reflections fix. So x is in wedge^i X by mem_range_of_inv of the module on Remark 11.8: choose a basis of V whose first part is a basis of X; a coordinate of x that belongs to a basis vector outside of X is the value of a product of functionals of which one vanishes on X; such a functional is a sum of multiples of the functionals alpha_r with r = 1 - alpha_r(.) a_r, and for these the value is multiplied by 1 - alpha_r(a_r) != 1 under r, so it is 0.

(5) This is ext_inv of the module on Remark 11.8. It follows from (1), (3) and (4).

remark_11_6_steps. For (v_0, .., v_k) in NC^(k) the space Fix(v_0) is a flat (part (2) of remark_11_6). Apply remark_11_6_flats.

=== STATEMENTS
* remark_11_6_flats : Let W be a finite irreducible complex reflection group with (D) for h, let X be a flat of W, and let W_X be the subgroup of the elements that fix X pointwise. (1) The reflections in W_X generate W_X. (2) X is the intersection of the spaces H = Fix(r), r a reflection in W_X. (3) For each i and each reflection r in W_X with the mirror H the vectors of wedge^i V that r fixes are those of the image of wedge^i H. (4) The intersection of the images of the spaces wedge^i H is the image of wedge^i X. (5) The space of the vectors of wedge^i V that W_X fixes is the image of wedge^i X.
  Reader verdict: WEAKER than the whole remark, STRONGER than its own steps (each flat X, and the fixed vectors too). Missing: the formula for Nar_i, the permutation module and the two displayed equations. These parts are in S11_6.
* remark_11_6_steps : Let W be as before, let c be a regular element for a primitive root of unity of order h, let k = m + 1, let (v_0, .., v_k) be in NC^(k)(c), and let X = Fix(v_0). Then (1), (2) and (4) hold for X.
  Reader verdict: WEAKER than the whole remark, SAME on its own steps for X = Fix(v_0). Missing: the parts named above.

No published theorem enters as a hypothesis.

=== PRINTED TEXT (verbatim)
\begin{remark}\label{ncp:rem:kirkman}
Let $k \ge 1$, and let $\mathrm{Nar}_i$ be the number of elements of $\mathrm{NC}^{(k)}$ with $\dim\Fix(v_0) = i$. By Theorem~\ref{ncp:thm:types} it is the sum of the numbers $\chi_X(X, kh+1)/|\Gamma_X|$ over the $W$-orbits of flats $X$ of dimension $i$. The permutation module $\C[\Park_c(k)]$ is the sum, over the elements of $\mathrm{NC}^{(k)}$, of the modules induced from the trivial module of $W_X$, $X = \Fix(v_0)$. A reflection with the mirror $H$ has in $\wedge^iV$ the space $\wedge^iH$ of fixed vectors. The group $W_X$ is generated by reflections, $X$ is the intersection of their mirrors $H$, and the intersection of the spaces $\wedge^iH$ is $\wedge^iX$. So $(\wedge^iV)^{W_X} = \wedge^iX$. Therefore by Theorem~\ref{spine:thm:main}(3)
\[ \begin{split} \sum_i \dim\Hom_W\bigl(\wedge^iV,\, \C[\Park_c(k)]\bigr)\,u^i &= \sum_i \mathrm{Nar}_i\,(1+u)^i \\ &= \frac1{|W|} \sum_{w \in W} \det(1+uw)\,(kh+1)^{\dim V^w} . \end{split} \]
For real $W$ and $k = 1$ the first equation is \cite[Corollary 3.3]{ArmstrongReinerRhoades2015}.
\end{remark}

=== FIDELITY
What Lean states: see STATEMENTS above. Differences from the printed text. (1) This module adds the two steps "W_X is generated by reflections" and "the intersection of the spaces wedge^i H is wedge^i X" to the module on Remark 11.8. (2) wedge^i H and wedge^i X are given as the images of the exterior powers of the inclusions in wedge^i V; the inclusions are injective. (3) If W_X has no reflection, then X = V, and the intersection of the empty family is V in (2) and wedge^i V in (4). (4) W has (D), as in Section 11 of the paper. The theorem of Steinberg for all finite complex reflection groups is not stated and not used.
Fidelity: the reader verdicts above. The reader compared each of the two modules on Remark 11.8 with the print, not both together.
-/

set_option autoImplicit false

namespace StrongParking.Remark116

open Module Matrix
open ComplexParking.Types (fixSp IsMirror IsFlat ptStab mem_fixSp flat_fix flat_of_NC NC_zero)
open ComplexParking.Sieve (NC)
open ComplexParking.WellGen (IsRegEl)
open ComplexParking

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

/-- For a flat `X` there is a point of `X` whose stabilizer in `W` is `W_X`, and this stabilizer is `u W_Y u⁻¹` with `Y = Fix p` for an element `p` below `c`. -/
theorem good_point (hW : IsFinIrr W) {h : ℕ} (hD : IsDuality W h) {X : Submodule ℂ (Fin n → ℂ)} (hX : IsFlat W X) :
    ∃ x : Fin n → ℂ, (∀ w : W, mat w *ᵥ x = x ↔ w ∈ ptStab W X) ∧ ∃ (c : W) (ρ : ℂ) (p u : W), CoxC W h ρ c ∧ p ∈ NCpart c ∧
      ∀ w : W, mat w *ᵥ x = x ↔ ∀ y ∈ fixSp p, mat w *ᵥ (mat u *ᵥ y) = mat u *ᵥ y := by
  classical
  have hfin := hW.finite
  have := Fintype.ofFinite W
  have hh := duality_pos hW hD
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℂ, IsPrimitiveRoot ρ h := ⟨_, Complex.isPrimitiveRoot_exp h hh.ne'⟩
  obtain ⟨c, hc⟩ := exists_regular hW hD hρ
  have H := coxC_of_duality hW hD hρ hc
  set m := Fintype.card W with hm
  obtain ⟨ω, hω, h1⟩ := Types.exists_fit hh m hρ
  obtain ⟨P, T, π, M⟩ := Types.exists_mod hW hh hD m hω (c := c) (by rw [h1]; exact hc)
  set q := (m + 1) * h + 1 with hq
  have hmq : m < q := by rw [hq]; nlinarith
  have hTX : ∀ x ∈ X, T x ∈ X := fun x hx => (flat_fix hX _).2 fun w hw => by rw [← M.eqv, hw x hx]
  -- the points of `P` in `X` that an element outside of `W_X` fixes
  let B : W → Set (Fin n → ℂ) := fun r => {x | x ∈ P ∧ x ∈ X ⊓ fixSp r}
  have hB : ∀ r, (B r).ncard = q ^ finrank ℂ (X ⊓ fixSp r : Submodule ℂ (Fin n → ℂ)) := fun r => M.count _ fun x hx =>
    ⟨hTX x hx.1, mem_fixSp.2 (by rw [← M.eqv, mem_fixSp.1 hx.2])⟩
  have key : ∃ x ∈ P, x ∈ X ∧ ∀ r : W, mat r *ᵥ x = x → r ∈ ptStab W X := by
    by_contra hcon
    push Not at hcon
    have h2 : {x | x ∈ P ∧ x ∈ X} ⊆ ⋃ r ∈ (Finset.univ.filter fun r : W => r ∉ ptStab W X), B r := by
      rintro x ⟨hx, hxX⟩
      obtain ⟨r, hr, hr2⟩ := hcon x hx hxX
      simp only [Set.mem_iUnion]
      exact ⟨r, by simpa using hr2, hx, hxX, mem_fixSp.2 hr⟩
    have hBf : ∀ r, (B r).Finite := fun r => M.fin.subset fun x hx => hx.1
    have h3 := Set.ncard_le_ncard h2 ((Finset.finite_toSet _).biUnion fun r _ => hBf r)
    rw [M.count X hTX] at h3
    have h4 : ∀ r ∈ (Finset.univ.filter fun r : W => r ∉ ptStab W X), (B r).ncard * q ≤ q ^ finrank ℂ X := fun r hr => by
      rw [hB, ← pow_succ]
      refine Nat.pow_le_pow_right (by omega) (Nat.succ_le_of_lt (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun h => ?_)))
      refine (Finset.mem_filter.1 hr).2 fun y hy => ?_
      rw [← h] at hy; exact mem_fixSp.1 hy.2
    have h5 : q ^ finrank ℂ X * q ≤ m * q ^ finrank ℂ X := by
      calc q ^ finrank ℂ X * q ≤ (∑ r ∈ (Finset.univ.filter fun r : W => r ∉ ptStab W X), (B r).ncard) * q :=
            Nat.mul_le_mul_right _ (h3.trans (Finset.set_ncard_biUnion_le _ _))
        _ = ∑ r ∈ (Finset.univ.filter fun r : W => r ∉ ptStab W X), (B r).ncard * q := Finset.sum_mul _ _ _
        _ ≤ (Finset.univ.filter fun r : W => r ∉ ptStab W X).card • q ^ finrank ℂ X := Finset.sum_le_card_nsmul _ _ _ h4
        _ ≤ m * q ^ finrank ℂ X := by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (Finset.card_le_univ _)
    have h6 : 0 < q ^ finrank ℂ X := by positivity
    nlinarith
  obtain ⟨x, hx, hxX, h2⟩ := key
  obtain ⟨u, hu⟩ := M.stab x hx
  exact ⟨x, fun w => ⟨h2 w, fun hw => hw x hxX⟩, c, ρ, π x 0, u, H, NC_zero H hW hh (M.maps x hx), hu⟩

/-- The reflections in `W_X`. -/
def reflIn (W : Subgroup (GL (Fin n) ℂ)) (X : Submodule ℂ (Fin n → ℂ)) : Set W := {r | IsRefl r ∧ r ∈ ptStab W X}

/-- **`W_X` is generated by reflections**, for each flat `X`. -/
theorem ptStab_generated (hW : IsFinIrr W) {h : ℕ} (hD : IsDuality W h) {X : Submodule ℂ (Fin n → ℂ)} (hX : IsFlat W X) :
    Subgroup.closure (reflIn W X) = ptStab W X := by
  have hh := duality_pos hW hD
  obtain ⟨x, h1, c, ρ, p, u, H, hp, h2⟩ := good_point hW hD hX
  refine le_antisymm ((Subgroup.closure_le _).2 fun r hr => hr.2) fun w hw => ?_
  have h3 := (H.parabolic hW hh hp).1
  -- the conjugate of `w` fixes `Fix p`
  have h4 : u⁻¹ * w * u ∈ Subgroup.closure {t : W | IsRefl t ∧ absLe t p} := (h3 _).2 fun y hy => by
    rw [mat_mulVec, mat_mulVec, (h2 w).1 ((h1 w).2 hw) y (mem_fixSp.2 hy), Types.inv_act]
  have h5 : ∀ g ∈ Subgroup.closure {t : W | IsRefl t ∧ absLe t p}, u * g * u⁻¹ ∈ Subgroup.closure (reflIn W X) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem t ht =>
      refine Subgroup.subset_closure ⟨CoxC.isRefl_conj ht.1 u, (h1 _).1 ((h2 _).2 fun y hy => ?_)⟩
      rw [mat_mulVec, mat_mulVec, Types.inv_act, (h3 t).1 (Subgroup.subset_closure ht) y (mem_fixSp.1 hy)]
    | one => rw [mul_one, mul_inv_cancel]; exact one_mem _
    | mul a b _ _ ha hb => have := mul_mem ha hb; rwa [show u * a * u⁻¹ * (u * b * u⁻¹) = u * (a * b) * u⁻¹ by group] at this
    | inv a _ ha => have := inv_mem ha; rwa [show (u * a * u⁻¹)⁻¹ = u * a⁻¹ * u⁻¹ by group] at this
  have := h5 _ h4
  rwa [show u * (u⁻¹ * w * u) * u⁻¹ = w by group] at this

theorem mem_iInf_mem {A V : Type} [AddCommGroup V] [Module ℂ V] {S : Set A} {f : A → Submodule ℂ V} {x : V} : x ∈ ⨅ r ∈ S, f r ↔ ∀ r ∈ S, x ∈ f r := by
  simp only [Submodule.mem_iInf]

/-- `X` is the intersection of the mirrors of the reflections in `W_X`. -/
theorem flat_eq_iInf {X : Submodule ℂ (Fin n → ℂ)} (hX : IsFlat W X) : X = ⨅ r ∈ reflIn W X, fixSp r := by
  refine le_antisymm (le_iInf₂ fun r hr x hx => mem_fixSp.2 (hr.2 x hx)) fun x hx => ?_
  obtain ⟨l, H, h1, h2⟩ := hX
  rw [h2, Submodule.mem_iInf]
  intro j
  obtain ⟨r, hr, h3⟩ := h1 j
  rw [h3]
  refine (mem_iInf_mem.1 hx) r ⟨hr, fun y hy => ?_⟩
  rw [h2] at hy
  exact mem_fixSp.1 (h3 ▸ (Submodule.mem_iInf _).1 hy j)

/-- **The intersection of the spaces `∧^i H` is `∧^i X`**, `H` the mirrors of the reflections in `W_X`. -/
theorem iInf_ext [Finite W] {X : Submodule ℂ (Fin n → ℂ)} (hX : IsFlat W X) (i : ℕ) :
    ⨅ r ∈ reflIn W X, LinearMap.range (exteriorPower.map i (fixSp r).subtype) = LinearMap.range (exteriorPower.map i X.subtype) := by
  apply le_antisymm
  · intro x hx
    rw [mem_iInf_mem] at hx
    refine mem_range_of_inv (R := {f | ∃ r ∈ reflIn W X, f = (mat r).mulVecLin}) ?_ ?_ x ?_
    · rintro _ ⟨r, hr, rfl⟩; exact refl_form hr.1
    · intro v
      constructor
      · rintro hv _ ⟨r, hr, rfl⟩; exact hr.2 v hv
      · intro h
        rw [flat_eq_iInf hX, mem_iInf_mem]
        exact fun r hr => mem_fixSp.2 (h _ ⟨r, hr, rfl⟩)
    · rintro _ ⟨r, hr, rfl⟩; exact (ext_fix_refl hr.1 i x).2 (hx r hr)
  · refine le_iInf₂ fun r hr => ?_
    rintro _ ⟨y, rfl⟩
    have h1 : X ≤ fixSp r := fun x hx => mem_fixSp.2 (hr.2 x hx)
    refine ⟨exteriorPower.map i (Submodule.inclusion h1) y, ?_⟩
    rw [← LinearMap.comp_apply, ← exteriorPower.map_comp]; rfl

/-- **Remark 11.8, the two steps of the argument**, for each flat `X` of a finite irreducible reflection group `W` with (D).
(1) `W_X` is generated by reflections. (2) `X` is the intersection of their mirrors `H`. (3) The space of the fixed vectors in `∧^i V` of a reflection of `W_X` with the mirror `H` is `∧^i H`.
(4) The intersection of the spaces `∧^i H` is `∧^i X`. (5) So `(∧^i V)^(W_X) = ∧^i X`. -/
theorem remark_11_6_flats (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {X : Submodule ℂ (Fin n → ℂ)} (hX : IsFlat W X) :
    Subgroup.closure {r : W | IsRefl r ∧ r ∈ ptStab W X} = ptStab W X ∧
    X = ⨅ r ∈ {r : W | IsRefl r ∧ r ∈ ptStab W X}, fixSp r ∧
    ∀ i : ℕ,
      (∀ r ∈ {r : W | IsRefl r ∧ r ∈ ptStab W X}, ∀ x : ⋀[ℂ]^i (Fin n → ℂ), ext W i r x = x ↔ x ∈ LinearMap.range (exteriorPower.map i (fixSp r).subtype)) ∧
      ⨅ r ∈ {r : W | IsRefl r ∧ r ∈ ptStab W X}, LinearMap.range (exteriorPower.map i (fixSp r).subtype) = LinearMap.range (exteriorPower.map i X.subtype) ∧
      Representation.invariants ((ext W i).comp (ptStab W X).subtype) = LinearMap.range (exteriorPower.map i X.subtype) := by
  have := hW.finite
  exact ⟨ptStab_generated hW.toIsFinIrr hD hX, flat_eq_iInf hX, fun i => ⟨fun r hr x => ext_fix_refl hr.1 i x, iInf_ext hX i, ext_inv hX i⟩⟩

/-- **The same for `X = Fix(v_0)`**, `(v_0, .., v_k)` in `NC^(k)`, `k = m + 1`, as the remark uses it. -/
theorem remark_11_6_steps (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {c : W} (hc : ∃ ρ, IsPrimitiveRoot ρ h ∧ IsRegEl c ρ) (m : ℕ) {v : Fin (m + 2) → W} (hv : v ∈ NC c (m + 1)) :
    Subgroup.closure {r : W | IsRefl r ∧ r ∈ ptStab W (fixSp (v 0))} = ptStab W (fixSp (v 0)) ∧
    fixSp (v 0) = ⨅ r ∈ {r : W | IsRefl r ∧ r ∈ ptStab W (fixSp (v 0))}, fixSp r ∧
    ∀ i : ℕ, ⨅ r ∈ {r : W | IsRefl r ∧ r ∈ ptStab W (fixSp (v 0))}, LinearMap.range (exteriorPower.map i (fixSp r).subtype) =
      LinearMap.range (exteriorPower.map i (fixSp (v 0)).subtype) := by
  have := hW.finite
  have := Fintype.ofFinite W
  have h1 := remark_11_6_flats hW hD ((remark_11_6 hW hD hc m).2.1 v hv).1
  exact ⟨h1.1, h1.2.1, fun i => (h1.2.2 i).2.1⟩

end StrongParking.Remark116
