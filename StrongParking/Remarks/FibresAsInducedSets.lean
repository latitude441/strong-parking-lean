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

Place: Section 8.3, the last two sentences of the text after Corollary 8.9, and the sentence there on the group of all elements that fix V^H pointwise.

=== PRINTED TEXT
(a) "As Phi commutes with G = W x C_{kh}, the class of Park_c(k) in the Burnside ring of G is sum_v Ind_{G_v}^G [Phi^{-1}(v)], where v runs through representatives of the G-orbits in V^T."
(b) "For any other subgroup H of W_v we replace H by the group of all elements of W that fix V^H pointwise. This is an isotropy group with the same fixed space, so it fixes the same elements of the fibre."

=== HAND PROOF
(a) Let Phi : A -> B be a map of G-sets and let R be a set of representatives of the orbits of B. For v in R send the class of (g, a) in G x_{G_v} Phi^{-1}(v) to g a. This is well defined, since (g h^{-1}, h a) goes to the same point. Every a in A has Phi(a) = g v for one v in R, so a = g (g^{-1} a) with g^{-1} a in the fibre of v. If g a = g' a' with a over v and a' over v', then g v = g' v', so v = v', and h = g'^{-1} g fixes v and carries a to a'. So the map from the disjoint union of the induced sets to A is a bijection, and it commutes with G. The class of a finite G-set in the Burnside ring depends only on the isomorphism class, the sum is the disjoint union, and Ind is G x_{G_v} -. For Park_c(k): the rotation g has g^{kh} = 1 on Park_c(k), because there is an equivariant bijection from the fixed points of a reduced system, on which it is the multiplication by omega. So W x C_{kh} operates.
(b) Let H be contained in H' and let both fix v and have the same fixed space E. The elements of the fibre that H' fixes are fixed by H. Both numbers are the multiplicity of v in E, by Corollary 8.9. So the two finite sets are equal.

=== STATEMENTS
* induced : the general statement (a), for each group G, each G-map Phi : A -> B and each set R of representatives of the orbits: an equivariant bijection F from the disjoint union over v in R of Ind(G_v, Phi^{-1}(v)) onto A, with F(v, [g, a]) = g a. Here Ind(H, X) is the quotient of G x X by (g, x) ~ (g h^{-1}, h x), with G on the left.
* park_induced : hypotheses of Corollary 8.9. There are an action of W x C_{kh} on Park_c(k), in which (w, j) is w g^j, and an action on V^T, in which (w, j) is omega^j w; the map Phi is equivariant for them; and for each set R of representatives of the orbits in V^T the disjoint union of the induced sets of the fibres is isomorphic to Park_c(k) as a W x C_{kh}-set. C_{kh} is Z/kh, written multiplicatively.
* same_fixed : (b), for subsets S in S' of the pairs (w, j) that fix v and have the same fixed space; the printed case is H in W_v and S' = the elements of W that fix V^H pointwise.

The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed text.
* induced : STRONGER.
* park_induced : SAME, as an isomorphism of sets with the action; the Burnside ring is not defined here.
* same_fixed : WEAKER: that the larger group is an isotropy group is not in it.
-/

set_option autoImplicit false

open MvPolynomial Module Matrix
open PLF1 ComplexParking PARKDEGEN

namespace StrongParking.GapBurnside

section general

variable {G A B : Type*} [Group G] [MulAction G A] [MulAction G B]

/-- the induced set `G ×_H X`: pairs `(g, x)` up to `(g, x) ~ (g h⁻¹, h x)` -/
def indSetoid (H : Subgroup G) (X : Type*) [MulAction H X] : Setoid (G × X) where
  r p q := ∃ h : H, q.1 = p.1 * (h : G)⁻¹ ∧ q.2 = h • p.2
  iseqv := ⟨fun p => ⟨1, by simp, by simp⟩, fun {p q} ⟨h, h1, h2⟩ => ⟨h⁻¹, by simp [h1], by simp [h2]⟩,
    fun {p q r} ⟨h, h1, h2⟩ ⟨k, k1, k2⟩ => ⟨k * h, by simp [h1, k1, mul_assoc], by rw [k2, h2, mul_smul]⟩⟩

/-- the induced set `Ind_H^G X = G ×_H X` -/
def Ind (H : Subgroup G) (X : Type*) [MulAction H X] : Type _ := Quotient (indSetoid H X)

/-- the class of `(g, x)` -/
def Ind.mk {H : Subgroup G} {X : Type*} [MulAction H X] (g : G) (x : X) : Ind H X := Quotient.mk (indSetoid H X) (g, x)

instance (H : Subgroup G) (X : Type*) [MulAction H X] : MulAction G (Ind H X) where
  smul g := Quotient.map (fun p => (g * p.1, p.2)) fun _ _ ⟨h, h1, h2⟩ => ⟨h, by simp [h1, mul_assoc], h2⟩
  one_smul p := by
    refine Quotient.inductionOn p fun p => ?_
    exact congrArg (Quotient.mk _) (Prod.ext (one_mul _) rfl)
  mul_smul g g' p := by
    refine Quotient.inductionOn p fun p => ?_
    exact congrArg (Quotient.mk _) (Prod.ext (mul_assoc _ _ _) rfl)

theorem smul_mk {H : Subgroup G} {X : Type*} [MulAction H X] (g g' : G) (x : X) : g • (Ind.mk g' x : Ind H X) = Ind.mk (g * g') x := rfl

/-- the fibre `Φ⁻¹(v)` -/
def Fib (Φ : A →[G] B) (v : B) : Type _ := {a : A // Φ a = v}

/-- the stabilizer of `v` operates on the fibre -/
instance (Φ : A →[G] B) (v : B) : MulAction (MulAction.stabilizer G v) (Fib Φ v) where
  smul h a := ⟨(h : G) • a.1, by rw [map_smul, a.2]; exact h.2⟩
  one_smul a := Subtype.ext (one_smul G a.1)
  mul_smul h h' a := Subtype.ext (mul_smul (h : G) (h' : G) a.1)

/-- **a `G`-set over `B` is the disjoint union of the sets that are induced from the fibres over representatives of the orbits.** -/
theorem induced (Φ : A →[G] B) (R : Set B) (hR : ∀ b : B, ∃! v, v ∈ R ∧ b ∈ MulAction.orbit G v) :
    ∃ F : (Σ v : R, Ind (MulAction.stabilizer G v.1) (Fib Φ v.1)) ≃ A,
      (∀ (g : G) p, F (g • p) = g • F p) ∧ ∀ (v : R) (g : G) (a : Fib Φ v.1), F ⟨v, Ind.mk g a⟩ = g • a.1 := by
  let F : (Σ v : R, Ind (MulAction.stabilizer G v.1) (Fib Φ v.1)) → A := fun p =>
    Quotient.lift (fun q : G × Fib Φ p.1.1 => q.1 • q.2.1) (by
      rintro ⟨g, a⟩ ⟨g', a'⟩ ⟨h, h1, h2⟩
      change g' = g * (h : G)⁻¹ at h1
      change a' = h • a at h2
      subst h1 h2
      change g • a.1 = (g * (h : G)⁻¹) • ((h : G) • a.1)
      rw [smul_smul, inv_mul_cancel_right]) p.2
  have hF : ∀ (v : R) (g : G) (a : Fib Φ v.1), F ⟨v, Ind.mk g a⟩ = g • a.1 := fun _ _ _ => rfl
  have hinj : Function.Injective F := by
    rintro ⟨v, p⟩ ⟨v', p'⟩ h
    induction p using Quotient.inductionOn with | _ q => ?_
    induction p' using Quotient.inductionOn with | _ q' => ?_
    obtain ⟨g, a⟩ := q
    obtain ⟨g', a'⟩ := q'
    change g • a.1 = g' • a'.1 at h
    have h1 : g • v.1 = g' • v'.1 := by
      have := congrArg Φ h
      rwa [map_smul, map_smul, a.2, a'.2] at this
    have h2 : v = v' := Subtype.ext ((hR (g • v.1)).unique ⟨v.2, g, rfl⟩ ⟨v'.2, g', h1.symm⟩)
    subst h2
    have h3 : g'⁻¹ * g ∈ MulAction.stabilizer G v.1 := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, h1, inv_smul_smul]
    refine congrArg (Sigma.mk v) (Quotient.sound ⟨⟨g'⁻¹ * g, h3⟩, ?_, Subtype.ext ?_⟩)
    · change g' = g * (g'⁻¹ * g)⁻¹
      group
    · change a'.1 = (g'⁻¹ * g) • a.1
      rw [mul_smul, h, inv_smul_smul]
  have hsurj : Function.Surjective F := fun a => by
    obtain ⟨v, ⟨hv, g, hg⟩, -⟩ := hR (Φ a)
    have hg' : g • v = Φ a := hg
    exact ⟨⟨⟨v, hv⟩, Ind.mk g ⟨g⁻¹ • a, by rw [map_smul, ← hg', inv_smul_smul]⟩⟩, smul_inv_smul g a⟩
  refine ⟨Equiv.ofBijective F ⟨hinj, hsurj⟩, ?_, hF⟩
  rintro g ⟨v, p⟩
  induction p using Quotient.inductionOn with | _ q => ?_
  exact mul_smul g q.1 q.2.1

/-- an action of a group `W` and a permutation of the order dividing `N` that commutes with it give an action of `W × C_N` -/
theorem act_of {W X : Type*} [Group W] {N : ℕ} [NeZero N] (α : W → X → X) (β : X → X) (h1 : ∀ x, α 1 x = x) (h2 : ∀ w w' x, α (w * w') x = α w (α w' x))
    (h3 : ∀ w x, α w (β x) = β (α w x)) (h4 : ∀ x, β^[N] x = x) :
    ∃ _ : MulAction (W × Multiplicative (ZMod N)) X, ∀ (w : W) (j : ℕ) x, (w, Multiplicative.ofAdd (j : ZMod N)) • x = α w (β^[j] x) := by
  have h5 : ∀ (j : ℕ) x, β^[j % N] x = β^[j] x := fun j x => by
    have h6 : ∀ q x, β^[N * q] x = x := fun q x => by
      rw [Function.iterate_mul]
      induction q with
      | zero => rfl
      | succ q ih => rw [Function.iterate_succ_apply, h4, ih]
    conv_rhs => rw [← Nat.mod_add_div j N, Function.iterate_add_apply, h6]
  have h7 : ∀ (w : W) (j : ℕ) x, α w (β^[j] x) = β^[j] (α w x) := fun w j x => by
    induction j generalizing x with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, h3]
  let act : MulAction (W × Multiplicative (ZMod N)) X :=
    { smul := fun p x => α p.1 (β^[(Multiplicative.toAdd p.2).val] x)
      one_smul := fun x => by
        change α 1 (β^[(0 : ZMod N).val] x) = x
        rw [ZMod.val_zero, h1]; rfl
      mul_smul := fun p q x => by
        change α (p.1 * q.1) (β^[(Multiplicative.toAdd p.2 + Multiplicative.toAdd q.2).val] x) =
          α p.1 (β^[(Multiplicative.toAdd p.2).val] (α q.1 (β^[(Multiplicative.toAdd q.2).val] x)))
        rw [ZMod.val_add, h5, h2, ← h7, Function.iterate_add_apply] }
  refine ⟨act, fun w j x => ?_⟩
  change α w (β^[(j : ZMod N).val] x) = _
  rw [ZMod.val_natCast, h5]

end general

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

/-- **the class of `Park_c(k)` in the Burnside ring of `W × C_(kh)`: `Park_c(k)` is the disjoint union of the sets that are induced from the fibres of `Φ` over representatives of the orbits in `V^T`.** -/
theorem park_induced (hW : IsCRG W) {h : ℕ} (hh : 0 < h) {d ds : Fin n → ℕ} (hd : IsDegrees W d) (hds : IsCodegrees W ds)
    (hD : ∃ σ : Equiv.Perm (Fin n), ∀ i, d i + ds (σ i) = h) (m : ℕ) {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * h)) {c : W}
    (hc : ∃ v : Fin n → ℂ, (∀ r : W, IsRefl r → mat r *ᵥ v ≠ v) ∧ mat c *ᵥ v = (ω ^ (m + 1))⁻¹ • v)
    {T T' : Fin n → MvPolynomial (Fin n) ℂ} (hT : IsSystem W ((m + 1) * h + 1) T) (hT' : IsGoodMap W ((m + 1) * h + 1) T')
    {Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ} (hΦ : IsDeformMap c m ω T T' Φ) :
    ∃ (_ : MulAction (W × Multiplicative (ZMod ((m + 1) * h))) (LPark c (m + 1))) (_ : MulAction (W × Multiplicative (ZMod ((m + 1) * h))) (VT T)),
      (∀ (w : W) (j : ℕ) (a : LPark c (m + 1)), ((w, Multiplicative.ofAdd (j : ZMod ((m + 1) * h))) • a).1 = Ract w ((Rgen c)^[j] a.1)) ∧
      (∀ (w : W) (j : ℕ) (x : VT T), ((w, Multiplicative.ofAdd (j : ZMod ((m + 1) * h))) • x).1 = ω ^ j • (mat w *ᵥ x.1)) ∧
      ∃ Ψ : LPark c (m + 1) →[W × Multiplicative (ZMod ((m + 1) * h))] VT T, (∀ a, (Ψ a).1 = Φ a.1) ∧
        ∀ R : Set (VT T), (∀ b : VT T, ∃! v, v ∈ R ∧ b ∈ MulAction.orbit (W × Multiplicative (ZMod ((m + 1) * h))) v) →
          ∃ F : (Σ v : R, Ind (MulAction.stabilizer (W × Multiplicative (ZMod ((m + 1) * h))) v.1) (Fib Ψ v.1)) ≃ LPark c (m + 1),
            (∀ (g : W × Multiplicative (ZMod ((m + 1) * h))) p, F (g • p) = g • F p) ∧
              ∀ (v : R) (g : W × Multiplicative (ZMod ((m + 1) * h))) (a : Fib Ψ v.1), F ⟨v, Ind.mk g a⟩ = g • a.1 := by
  have : NeZero ((m + 1) * h) := ⟨by positivity⟩
  obtain ⟨f, d', θ, ds', hf, hθ⟩ := ComplexParking.exists_basic hW.toIsFinIrr hW.gen
  have hD' := (ComplexParking.duality_iff_lists hW hd hds).mpr hD
  have hc' := (ComplexParking.regFor_iff_mirror hW.finite ⟨f, d', θ, ds', hf, hθ⟩ c _).mpr hc
  obtain ⟨-, -, h1, -⟩ := collision_printed hW hh hd hds hD m hω hc hT
  obtain ⟨⟨p1, -, p2, p3, -⟩, -⟩ := h1 T' Φ hT' hΦ
  obtain ⟨Ψ, e1, e2, e3⟩ := parking_prim hW.toIsFinIrr hh hD' m hω hc' hT'
  have s1 : ∀ w : W, ∀ a ∈ LPark c (m + 1), Ract w a ∈ LPark c (m + 1) := fun w a ha => by
    obtain ⟨x, hx, rfl⟩ := e1.2.2 ha
    rw [← (e2 w x hx).2]; exact e1.1 (e2 w x hx).1
  have s2 : ∀ a ∈ LPark c (m + 1), Rgen c a ∈ LPark c (m + 1) := fun a ha => by
    obtain ⟨x, hx, rfl⟩ := e1.2.2 ha
    rw [← (e3 x hx).2]; exact e1.1 (e3 x hx).1
  have s3 : ∀ j : ℕ, ∀ x ∈ VT T', ω ^ j • x ∈ VT T' ∧ (Rgen c)^[j] (Ψ x) = Ψ (ω ^ j • x) := fun j => by
    induction j with
    | zero => intro x hx; simpa using hx
    | succ j ih =>
      intro x hx
      obtain ⟨i1, i2⟩ := ih x hx
      rw [Function.iterate_succ_apply', i2, ← (e3 _ i1).2, pow_succ', mul_smul]
      exact ⟨(e3 _ i1).1, rfl⟩
  have s4 : ∀ a ∈ LPark c (m + 1), (Rgen c)^[(m + 1) * h] a = a := fun a ha => by
    obtain ⟨x, hx, rfl⟩ := e1.2.2 ha
    rw [(s3 _ x hx).2, hω.pow_eq_one, one_smul]
  have v1 : ∀ w : W, ∀ x ∈ VT T, mat w *ᵥ x ∈ VT T := fun w x hx => by
    have h2 := sys_equiv hω.pow_eq_one hT (w, 0) x
    have h3 : (fun s => eval x (T s)) = x := funext hx
    rw [h3] at h2
    intro s
    have h4 := congrFun h2 s
    simpa [pmat] using h4
  have v2 : ∀ x ∈ VT T, ω • x ∈ VT T := fun x hx => by
    have h2 := sys_equiv hω.pow_eq_one hT ((1 : W), 1) x
    have h3 : (fun s => eval x (T s)) = x := funext hx
    rw [h3] at h2
    intro s
    have h4 := congrFun h2 s
    simpa [pmat, smul_mulVec, mat_one] using h4
  obtain ⟨a1, ha1⟩ := act_of (N := (m + 1) * h) (fun (w : W) (a : LPark c (m + 1)) => (⟨Ract w a.1, s1 w a.1 a.2⟩ : LPark c (m + 1))) (fun a => ⟨Rgen c a.1, s2 a.1 a.2⟩)
    (fun a => Subtype.ext (Ract_one a.1)) (fun w w' a => Subtype.ext (Ract_comp w w' a.1).symm)
    (fun w a => Subtype.ext (by
      refine Prod.ext (Set.ext fun g => ?_) rfl
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨w * t, ⟨t, ht, rfl⟩, (mul_assoc _ _ _).symm⟩
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨_, ⟨t, ht, rfl⟩, mul_assoc _ _ _⟩))
    (fun a => by
      have h2 : ∀ (j : ℕ) (a : LPark c (m + 1)), ((fun a : LPark c (m + 1) => (⟨Rgen c a.1, s2 a.1 a.2⟩ : LPark c (m + 1)))^[j] a).1 = (Rgen c)^[j] a.1 := fun j => by
        induction j with
        | zero => intro a; rfl
        | succ j ih => intro a; rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply]
      exact Subtype.ext ((h2 _ a).trans (s4 a.1 a.2)))
  have t1 : ∀ (j : ℕ) (a : LPark c (m + 1)), ((fun a : LPark c (m + 1) => (⟨Rgen c a.1, s2 a.1 a.2⟩ : LPark c (m + 1)))^[j] a).1 = (Rgen c)^[j] a.1 := fun j => by
    induction j with
    | zero => intro a; rfl
    | succ j ih => intro a; rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply]
  have t2 : ∀ (j : ℕ) (x : VT T), ((fun x : VT T => (⟨ω • x.1, v2 x.1 x.2⟩ : VT T))^[j] x).1 = ω ^ j • x.1 := fun j => by
    induction j with
    | zero => intro x; simp
    | succ j ih => intro x; rw [Function.iterate_succ_apply, ih, smul_smul, pow_succ]
  obtain ⟨a2, ha2⟩ := act_of (N := (m + 1) * h) (fun (w : W) (x : VT T) => (⟨mat w *ᵥ x.1, v1 w x.1 x.2⟩ : VT T)) (fun x => ⟨ω • x.1, v2 x.1 x.2⟩)
    (fun x => Subtype.ext (by change mat (1 : W) *ᵥ x.1 = x.1; rw [mat_one, one_mulVec])) (fun w w' x => Subtype.ext (mat_mulVec w w' x.1))
    (fun w x => Subtype.ext (mulVec_smul (mat w) ω x.1)) (fun x => Subtype.ext (by rw [t2, hω.pow_eq_one, one_smul]))
  have b1 : ∀ (w : W) (j : ℕ) (a : LPark c (m + 1)), ((w, Multiplicative.ofAdd (j : ZMod ((m + 1) * h))) • a).1 = Ract w ((Rgen c)^[j] a.1) := fun w j a => by
    rw [ha1]; change Ract w _ = _; rw [t1]
  have b2 : ∀ (w : W) (j : ℕ) (x : VT T), ((w, Multiplicative.ofAdd (j : ZMod ((m + 1) * h))) • x).1 = ω ^ j • (mat w *ᵥ x.1) := fun w j x => by
    rw [ha2]; change mat w *ᵥ _ = _; rw [t2, mulVec_smul]
  have b3 : ∀ (j : ℕ), ∀ a ∈ LPark c (m + 1), (Rgen c)^[j] a ∈ LPark c (m + 1) ∧ Φ ((Rgen c)^[j] a) = ω ^ j • Φ a := fun j => by
    induction j with
    | zero => intro a ha; exact ⟨ha, by simp⟩
    | succ j ih =>
      intro a ha
      obtain ⟨i1, i2⟩ := ih a ha
      rw [Function.iterate_succ_apply', p3 _ i1, i2, smul_smul, pow_succ']
      exact ⟨s2 _ i1, rfl⟩
  refine ⟨a1, a2, b1, b2, ⟨fun a => ⟨Φ a.1, p1 a.2⟩, ?_⟩, fun a => rfl, fun R hR => induced _ R hR⟩
  rintro ⟨w, z⟩ a
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, z = Multiplicative.ofAdd (j : ZMod ((m + 1) * h)) :=
    ⟨(Multiplicative.toAdd z).val, by rw [ZMod.natCast_zmod_val]; rfl⟩
  refine Subtype.ext ?_
  rw [id, b2]
  change Φ ((w, Multiplicative.ofAdd (j : ZMod ((m + 1) * h))) • a).1 = _
  rw [b1, p2 w _ (b3 j a.1 a.2).1, (b3 j a.1 a.2).2, mulVec_smul]

/-- **two sets of group elements with the same fixed space in `V`, one in the other, that fix `v`, fix the same elements of the fibre `Φ⁻¹(v)`.** -/
theorem same_fixed (hW : IsCRG W) {h : ℕ} (hh : 0 < h) {d ds : Fin n → ℕ} (hd : IsDegrees W d) (hds : IsCodegrees W ds)
    (hD : ∃ σ : Equiv.Perm (Fin n), ∀ i, d i + ds (σ i) = h) (m : ℕ) {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * h)) {c : W}
    (hc : ∃ v : Fin n → ℂ, (∀ r : W, IsRefl r → mat r *ᵥ v ≠ v) ∧ mat c *ᵥ v = (ω ^ (m + 1))⁻¹ • v)
    {T T' : Fin n → MvPolynomial (Fin n) ℂ} (hT : IsSystem W ((m + 1) * h + 1) T) (hT' : IsGoodMap W ((m + 1) * h + 1) T')
    {Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ} (hΦ : IsDeformMap c m ω T T' Φ) {v : Fin n → ℂ} (hv : v ∈ VT T)
    {S S' : Set (W × ℕ)} (hS : ∀ g ∈ S, pmat ω g *ᵥ v = v) (hSS : S ⊆ S')
    (hfix : ∀ x : Fin n → ℂ, (∀ g ∈ S, pmat ω g *ᵥ x = x) → ∀ g ∈ S', pmat ω g *ᵥ x = x) :
    ∀ a ∈ LPark c (m + 1), Φ a = v → ((∀ g ∈ S, pact c m g a = a) ↔ ∀ g ∈ S', pact c m g a = a) := by
  have hE : FixS S ω = FixS S' ω := le_antisymm (fun x hx => hfix x hx) (fun x hx g hg => hx g (hSS hg))
  obtain ⟨r, B, A, hBA⟩ := exists_coord (FixS S ω)
  obtain ⟨-, -, h1, -⟩ := collision_printed hW hh hd hds hD m hω hc hT
  obtain ⟨⟨-, -, -, -, h2⟩, h3⟩ := h1 T' Φ hT' hΦ
  have h4 := h3 v hv S hS r B A hBA
  have h5 := h3 v hv S' (hfix v hS) r B A (hE ▸ hBA)
  have h6 : {a | a ∈ LPark c (m + 1) ∧ Φ a = v}.Finite := by
    have := hW.finite
    exact ((Set.toFinite (Set.univ : Set (Set W × (Fin (m + 2) → W)))).subset (Set.subset_univ _))
  have h7 : {a | a ∈ LPark c (m + 1) ∧ Φ a = v ∧ ∀ g ∈ S', pact c m g a = a} = {a | a ∈ LPark c (m + 1) ∧ Φ a = v ∧ ∀ g ∈ S, pact c m g a = a} :=
    Set.eq_of_subset_of_ncard_le (fun a ha => ⟨ha.1, ha.2.1, fun g hg => ha.2.2 g (hSS hg)⟩) (by rw [h4, h5]) (h6.subset fun a ha => ⟨ha.1, ha.2.1⟩)
  intro a ha hav
  exact ⟨fun h8 => (h7.symm ▸ (⟨ha, hav, h8⟩ : a ∈ {a | a ∈ LPark c (m + 1) ∧ Φ a = v ∧ ∀ g ∈ S, pact c m g a = a}) : a ∈ {a | a ∈ LPark c (m + 1) ∧ Φ a = v ∧ ∀ g ∈ S', pact c m g a = a}).2.2,
    fun h8 g hg => h8 g (hSS hg)⟩

end StrongParking.GapBurnside
