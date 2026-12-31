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

Place: the paper "The Strong Parking Conjecture for reflection groups".

=== PRINTED TEXT (Section 1.6, after Theorem 1.7)
"For $H = 1$ this is the statement on the multiplicities in Theorem 1.2(2). The theorem determines the set over $v$ up to isomorphism. For $v \ne 0$ it does not determine which parking functions these are: another choice of the isomorphism gives a different set over the same point, as the text after Corollary 8.9 shows."

=== HAND PROOF
not_determined. Let Phi be a map as in Theorem 1.2(2) for T. g is a bijection of Park_c(k) onto itself that commutes with W and with g. So Phi' = Phi g is again onto V^T, commutes with W and carries g to the multiplication by omega. The elements of Park_c(k) over v for Phi' are the g^(-1) a, where a is over v for Phi. So g is a bijection between the two sets over v; it commutes with W and g, and so for each set H of pairs (w, j) the two sets have equally many elements that all w g^j with (w, j) in H fix. In particular Phi' has the right numbers of elements over the points. Let v be not 0. If a is over v for both maps, then v = Phi(g a) = omega Phi(a) = omega v, so omega = 1 and kh = 1. But h > 1, because a Coxeter element is not 1. So the two sets over v have no common element, and none of them is empty, because both maps are onto. The multiplicities depend only on T, v and the subgroup, and T and v are the same for both maps. A reduced system has (kh+1)^n > 1 fixed points, so points v not 0 exist.

=== STATEMENTS
W is a finite irreducible real reflection group, c a Coxeter element, h its order, k = m + 1, rot c the map g on the pairs, lact w the action of w, omR c m = omega. IsMap c m T Phi: Phi has the properties of the map in Theorem 1.2(2) for T. Fib c m Phi v is the set of the elements of Park_c(k) that Phi maps to v.
* not_determined : (1) For each system T of degree kh + 1 there is a map Phi with IsMap. (2) For each T and each Phi with IsMap, the map Phi g has IsMap also, and for each v in V^T: g is a bijection from the set over v for Phi g onto the set over v for Phi; for each set H of pairs (w, j) the elements that are fixed by all w g^j with (w, j) in H are equally many in both sets; if v is not 0, then both sets are not empty and have no common element. (3) There are a system T of degree kh + 1 and a point v of V^T that is not 0.

Differences. (1) The sentence is a negative statement without an object. It is read so: the same T and v, and so the same multiplicities, belong to two maps as in Theorem 1.2(2) whose sets over v are different. (2) This is stronger than one example: it holds for all (W, k), all systems T, all points v not 0, and the two sets are even disjoint. For v = 0 nothing is stated. (3) The multiplicities in the fixed spaces are not named in the statement. They are functions of T, v and the subgroup only.

No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the printed sentence, in an earlier wording: "They do not determine which parking functions these are."
* not_determined : SAME, for the sentence read as "in general they do not determine". It is not true for each v: v = 0 is a fixed point of multiplicity 1, W fixes the one parking function over it, and this one has v_0 = c and all other v_i = 1. The theorem has the claim for each v other than 0. It uses the set of the tuples whose lengths have the sum l(c); the paper has the sum n, and l(c) = n by Theorem 3.1.
-/

set_option autoImplicit false

namespace StrongParking.TextWhichParking

open MvPolynomial Module Matrix
open ComplexParking
open PaperP (rot lact omR)

variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}

/-- the properties of the map in Theorem 1.2(2): `Φ` maps `Park_c(k)`, `k = m + 1`, onto `V^T`, it commutes with `W`, it carries `g` to the multiplication by `ω`, and the number of the elements over a point is its multiplicity -/
structure IsMap (c : W) (m : ℕ) (T : Fin n → MvPolynomial (Fin n) ℂ) (Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ) : Prop where
  maps : Set.MapsTo Φ (C86.RPark W c (m + 1)) (VT T)
  onto : Set.SurjOn Φ (C86.RPark W c (m + 1)) (VT T)
  act : ∀ w : W, ∀ a ∈ C86.RPark W c (m + 1), Φ (lact w a) = C86.cM W w *ᵥ Φ a
  turn : ∀ a ∈ C86.RPark W c (m + 1), Φ (rot c a) = omR c m • Φ a
  mult : ∀ v ∈ VT T, {a | a ∈ C86.RPark W c (m + 1) ∧ Φ a = v}.ncard = PARKDEGEN.mult T v

/-- the parking functions over `v` -/
def Fib (c : W) (m : ℕ) (Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ) (v : Fin n → ℂ) : Set (Set W × (Fin (m + 2) → W)) := {a | a ∈ C86.RPark W c (m + 1) ∧ Φ a = v}

/-- `g` maps `Park_c(k)` onto itself -/
theorem rot_bij (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (m : ℕ) : Set.BijOn (rot c) (C86.RPark W c (m + 1)) (C86.RPark W c (m + 1)) := by
  obtain ⟨-, ⟨T, h1, h2⟩, h3, -⟩ := StrongParking.intro_main hW hc m
  obtain ⟨Φ, b, -, h4⟩ := h3 T h1 h2
  have hm : Set.MapsTo (rot c) (C86.RPark W c (m + 1)) (C86.RPark W c (m + 1)) := fun a ha => by
    obtain ⟨x, hx, rfl⟩ := b.surjOn ha
    rw [← (h4 x hx).2]; exact b.mapsTo (h4 x hx).1
  have := hW.fin
  have hf : (C86.RPark W c (m + 1)).Finite := Set.toFinite _
  exact (hf.injOn_iff_bijOn_of_mapsTo hm).mp (rot c).injective.injOn

/-- **Section 1.6, after Theorem 1.7**: the multiplicities do not determine which parking functions lie over a point `v ≠ 0`. -/
theorem not_determined (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (m : ℕ) :
    (∀ T, PaperP.IsSys W ((m + 1) * orderOf c + 1) T → ∃ Φ, IsMap c m T Φ) ∧
    (∀ T Φ, IsMap c m T Φ → IsMap c m T (Φ ∘ rot c) ∧ ∀ v ∈ VT T,
      Set.BijOn (rot c) (Fib c m (Φ ∘ rot c) v) (Fib c m Φ v) ∧
      (∀ H : Set (W × ℤ), {a | a ∈ Fib c m (Φ ∘ rot c) v ∧ ∀ p ∈ H, lact p.1 ((rot c ^ p.2) a) = a}.ncard = {a | a ∈ Fib c m Φ v ∧ ∀ p ∈ H, lact p.1 ((rot c ^ p.2) a) = a}.ncard) ∧
      (v ≠ 0 → (Fib c m Φ v).Nonempty ∧ (Fib c m (Φ ∘ rot c) v).Nonempty ∧ Disjoint (Fib c m Φ v) (Fib c m (Φ ∘ rot c) v))) ∧
    ∃ T, PaperP.IsSys W ((m + 1) * orderOf c + 1) T ∧ ∃ v ∈ VT T, v ≠ 0 := by
  have hr := rot_bij hW hc m
  have hh := HXP6R95Aux.order_pos hW c
  have hn := HXP6R95Aux.n_pos hW
  refine ⟨fun T hT => ?_, fun T Φ h => ?_, ?_⟩
  · obtain ⟨Φ, h1, h2, h3, h4, h5⟩ := (StrongParking.intro_all hW hc m).2.1 T hT
    exact ⟨Φ, h1, h2, h3, h4, h5⟩
  · have hF : ∀ v, Set.BijOn (rot c) (Fib c m (Φ ∘ rot c) v) (Fib c m Φ v) := fun v =>
      ⟨fun a ha => ⟨hr.mapsTo ha.1, ha.2⟩, (rot c).injective.injOn, fun b hb => by
        obtain ⟨a, ha, rfl⟩ := hr.surjOn hb.1
        exact ⟨a, ⟨ha, hb.2⟩, rfl⟩⟩
    have hlact : ∀ (w : W) (a : Set W × (Fin (m + 2) → W)), rot c (lact w a) = lact w (rot c a) := fun w a =>
      (congrArg (fun e : Equiv.Perm (Set W × (Fin (m + 2) → W)) => e a) (PaperP.lact_rot w c).eq).symm
    have hM : IsMap c m T (Φ ∘ rot c) := by
      refine ⟨fun a ha => h.maps (hr.mapsTo ha), fun v hv => ?_, fun w a ha => ?_, fun a ha => h.turn _ (hr.mapsTo ha), fun v hv => ?_⟩
      · obtain ⟨b, hb, rfl⟩ := h.onto hv
        obtain ⟨a, ha, rfl⟩ := hr.surjOn hb
        exact ⟨a, ha, rfl⟩
      · change Φ (rot c (lact w a)) = _
        rw [hlact, h.act w _ (hr.mapsTo ha)]; rfl
      · rw [← h.mult v hv]
        change (Fib c m (Φ ∘ rot c) v).ncard = (Fib c m Φ v).ncard
        rw [← (hF v).image_eq, (hF v).injOn.ncard_image]
    refine ⟨hM, fun v hv => ⟨hF v, fun H => ?_, fun h0 => ⟨?_, ?_, ?_⟩⟩⟩
    · have hfix : ∀ (p : W × ℤ) (a : Set W × (Fin (m + 2) → W)), lact p.1 ((rot c ^ p.2) (rot c a)) = rot c a ↔ lact p.1 ((rot c ^ p.2) a) = a := fun p a => by
        have h1 : (rot c ^ p.2) (rot c a) = rot c ((rot c ^ p.2) a) := by
          rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, (Commute.zpow_self (rot c) p.2).eq]
        rw [h1, ← hlact]; exact (rot c).injective.eq_iff
      refine Set.ncard_congr (fun a _ => rot c a) (fun a ha => ⟨(hF v).mapsTo ha.1, fun p hp => (hfix p a).mpr (ha.2 p hp)⟩) (fun a b _ _ e => (rot c).injective e) fun b hb => ?_
      obtain ⟨a, ha, rfl⟩ := (hF v).surjOn hb.1
      exact ⟨a, ⟨ha, fun p hp => (hfix p a).mp (hb.2 p hp)⟩, rfl⟩
    · obtain ⟨a, ha, e⟩ := h.onto hv; exact ⟨a, ha, e⟩
    · obtain ⟨a, ha, e⟩ := hM.onto hv; exact ⟨a, ha, e⟩
    · rw [Set.disjoint_left]
      rintro a ⟨ha, e1⟩ ⟨-, e2⟩
      have e3 : omR c m • v = v := by rw [← e1, ← h.turn a ha, e1]; exact e2
      have e4 : omR c m = 1 := by
        by_contra h1
        have h2 : (omR c m - 1) • v = 0 := by rw [sub_smul, one_smul, e3, sub_self]
        exact h0 ((smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr h1))
      have hω : IsPrimitiveRoot (omR c m) ((m + 1) * orderOf c) := by
        have := Complex.isPrimitiveRoot_exp ((m + 1) * orderOf c) (Nat.mul_pos (Nat.succ_pos m) hh).ne'
        rw [Nat.cast_mul] at this; exact this
      have e5 : (m + 1) * orderOf c = 1 := by rw [e4] at hω; exact hω.unique IsPrimitiveRoot.one
      have e6 : orderOf c = 1 := Nat.eq_one_of_mul_eq_one_left e5
      have e7 : c = 1 := orderOf_eq_one_iff.mp e6
      have h2 := NCL.cox_fixC hc (fun _ => 1) (by rw [e7, NCL.cmat_one, one_mulVec])
      exact one_ne_zero (congrFun h2 ⟨0, hn⟩)
  · obtain ⟨T, a, z, -, e, hcard, -⟩ := C86.unit_RHOINT _ W c m hW hc
    refine ⟨T, ⟨⟨a, e⟩, z⟩, ?_⟩
    rw [GSTRONG.VT_eq] at hcard
    by_contra h1
    push Not at h1
    have h2 : (VT T).ncard ≤ 1 := by
      refine (Set.ncard_le_ncard (fun v hv => h1 v hv) (Set.finite_singleton (0 : Fin n → ℂ))).trans (Set.ncard_singleton _).le
    have h3 : 1 < ((m + 1) * orderOf c + 1) ^ n := Nat.one_lt_pow hn.ne' (Nat.succ_lt_succ (Nat.mul_pos (Nat.succ_pos m) hh))
    omega

end StrongParking.TextWhichParking
