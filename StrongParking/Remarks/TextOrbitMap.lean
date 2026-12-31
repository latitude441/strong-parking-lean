/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.TextRotationMaps

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Place: the paper "The Strong Parking Conjecture for reflection groups".

=== PRINTED TEXT (Section 11 and Section 11.1)
(a) "For $k \ge 1$ this is the set of the $W$-orbits in $\Park_c(k)$."
(b) "The first map is the action of (3.2) on the $W$-orbits."
(c) "For $k = 1$ and in terms of the entry $v_1$, $g$ is conjugation by $c$, and $\hat g$ is the map $v_1 \mapsto v_0 = cv_1^{-1}$, the inverse of a Kreweras complement."

=== HAND PROOF
orbit_map. An element of Park_c(k) is a pair (C; v) with v in NC^(k) and C = u W_X, X = Fix(v_0). W acts on C by multiplication from the left and does not change v. If (u W_X; v) and (u' W_X; v) are two elements with the same tuple, then u' u^(-1) carries the first to the second. So the orbits are the sets of the elements with a fixed tuple, and each v in NC^(k) occurs, with C = W_X. Let b = c v_k c^(-1). If t fixes X pointwise, then b t b^(-1) fixes bX = Fix(b v_0 b^(-1)) pointwise, and conversely. So u W_X b^(-1) = u b^(-1) W_(bX), and g(C; v) = (C b^(-1); g(v)) is in Park_c(k), as g maps NC^(k) to itself. The tuple of g(C; v) is g(v). As g commutes with W, it maps the orbit of a onto the orbit of g a, that is, the orbit of the tuple v onto the orbit of the tuple g(v).
kreweras. For v = (v_0, v_1) with v_0 v_1 = c we have v_0 = c v_1^(-1). The formulas for g and ghat give the entries with the number 1: c v_1 c^(-1) and v_0. Conjugate elements have the same length, and l(c) = n. v_1^(-1) c = v_1^(-1) v_0 v_1 has the length of v_0, so l(v_0) + l(v_1) = n says v_1 <= c. So v -> v_1 is a bijection from NC^(1) onto [1,c], with the inverse p -> (c p^(-1), p). Let K(p) = p^(-1) c. Then K(p)^(-1) c = c^(-1) p c has the length of p, so K maps [1,c] to itself; p -> c p^(-1) is the inverse map. Let p, q <= c. (q^(-1) c)^(-1) p^(-1) c = c^(-1) q p^(-1) c has the length of p^(-1) q. l(q^(-1) c) = n - l(q) and l(p^(-1) c) = n - l(p). So l(p) + l(p^(-1) q) = l(q) if and only if K(q) <= K(p).

=== STATEMENTS
W is a subgroup of GL_n(C), c an element of W, NC c k the set NC^(k), LPark c k the set Park_c(k), Over c k v the set of the elements (C; v') of Park_c(k) with v' = v, Orbit a the set of all w a with w in W, Printed.rotG c the map g of (3.2) on the pairs (C; v), rotG c and rotH c the maps g and ghat on the tuples. k = m + 1 for g.
* orbit_map : for each W and c. (1) For a = (C; v) in Park_c(k), v is in NC^(k), and the elements of Park_c(k) with the tuple v are the W-orbit of a. (2) v -> Over c k v is a bijection from NC^(k) onto the set of the W-orbits in Park_c(k). (3) For a in Park_c(k), k >= 1: g a is in Park_c(k), its tuple is g(v), and g maps the orbit of a onto the orbit of g a. (4) For v in NC^(k), k >= 1: g maps the orbit of the tuple v onto the orbit of the tuple g(v).
* kreweras : W is a finite irreducible complex reflection group with (D), and c has an eigenvector on no mirror for a primitive root of unity of order h. (1) For v = (v_0, v_1) in NC^(1): v_0 = c v_1^(-1); the entry number 1 of g(v) is c v_1 c^(-1), and the entry number 1 of ghat(v) is v_0. (2) v -> v_1 is a bijection from NC^(1) onto [1,c]. (3) K(p) = p^(-1) c is a bijection from [1,c] onto itself. (4) p -> c p^(-1) is the inverse of K on [1,c]. (5) For p, q in [1,c]: p <= q if and only if K(q) <= K(p).

Differences. (1) orbit_map holds without the conditions of the paper on W and c, and also (a) for k = 0. (2) The paper does not define "a Kreweras complement". Here it is the map p -> p^(-1) c of [1,c], with the property that it reverses the absolute order. (3) p <= q is absLe p q: l(p) + l(p^(-1) q) = l(q).

No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the printed sentence.
* orbit_map : STRONGER: a bijection of NC^(k) with the orbits, for all k >= 0, and no condition on W or c.
* kreweras : SAME.
-/

set_option autoImplicit false

namespace StrongParking.TextClaims

open Module Matrix
open ComplexParking ComplexParking.Sieve
open NCL NCL.CRG
open WellGen (IsRegEl)

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {h : ℕ} {c : W}

/-! ## The orbits -/

/-- the parking functions with the tuple `v` -/
def Over (c : W) (k : ℕ) (v : Fin (k + 1) → W) : Set (Set W × (Fin (k + 1) → W)) := {a | a ∈ LPark c k ∧ a.2 = v}

/-- the `W`-orbit of `a` -/
def Orbit {k : ℕ} (a : Set W × (Fin k → W)) : Set (Set W × (Fin k → W)) := Set.range fun w : W => Ract w a

theorem coset_left (w u x : W) : {g | ∃ t ∈ cosetFix u x, g = w * t} = cosetFix (w * u) x := by
  ext g
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, (mul_assoc _ _ _).symm⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨u * t, ⟨t, ht, rfl⟩, mul_assoc _ _ _⟩

theorem fix_conj (b : W) {x t : W} (H : ∀ y : Fin n → ℂ, mat x *ᵥ y = y → mat t *ᵥ y = y) (y : Fin n → ℂ) (hy : mat (b * x * b⁻¹) *ᵥ y = y) :
    mat (b * t * b⁻¹) *ᵥ y = y := by
  have h1 : mat x *ᵥ (mat b⁻¹ *ᵥ y) = mat b⁻¹ *ᵥ y := by
    conv_rhs => rw [← hy]
    rw [mulVec_mulVec, mulVec_mulVec, ← ComplexParking.mat_mul, ← ComplexParking.mat_mul]
    congr 2; group
  have h2 := H _ h1
  have h3 : mat (b * t * b⁻¹) *ᵥ y = mat b *ᵥ (mat t *ᵥ (mat b⁻¹ *ᵥ y)) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← ComplexParking.mat_mul, ← ComplexParking.mat_mul, mul_assoc]
  rw [h3, h2, mulVec_mulVec, ← ComplexParking.mat_mul, mul_inv_cancel]
  have h4 : mat (1 : W) = 1 := rfl
  rw [h4, one_mulVec]

theorem coset_right (b u x : W) : {g | ∃ t ∈ cosetFix u x, g = t * b⁻¹} = cosetFix (u * b⁻¹) (b * x * b⁻¹) := by
  ext g
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨b * t * b⁻¹, fix_conj b ht, by group⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨u * (b⁻¹ * t * b), ⟨b⁻¹ * t * b, fun y hy => ?_, rfl⟩, by group⟩
    have := fix_conj b⁻¹ ht y (by rwa [show b⁻¹ * (b * x * b⁻¹) * b⁻¹⁻¹ = x by group])
    rwa [inv_inv] at this

theorem mem_NC_iff {k : ℕ} (a : Set W × (Fin (k + 1) → W)) : a ∈ LPark c k ↔ (∃ u, a.1 = cosetFix u (a.2 0)) ∧ a.2 ∈ NC c k := Iff.rfl

theorem over_eq_orbit {k : ℕ} {a : Set W × (Fin (k + 1) → W)} (ha : a ∈ LPark c k) : Over c k a.2 = Orbit a := by
  obtain ⟨⟨u, hu⟩, hv⟩ := ha
  ext b
  constructor
  · rintro ⟨⟨⟨u', hu'⟩, -⟩, h2⟩
    refine ⟨u' * u⁻¹, Prod.ext ?_ h2.symm⟩
    change {g | ∃ t ∈ a.1, g = u' * u⁻¹ * t} = b.1
    rw [hu, coset_left, hu', h2, inv_mul_cancel_right]
  · rintro ⟨w, rfl⟩
    refine ⟨⟨⟨w * u, ?_⟩, hv⟩, rfl⟩
    change {g | ∃ t ∈ a.1, g = w * t} = _
    rw [hu, coset_left]; rfl

/-- **Section 11.1**: `NC^(k)` is the set of the `W`-orbits in `Park_c(k)`, and the map `g` on the tuples is the action of `g` of (3.2) on the `W`-orbits (`k = m + 1`). -/
theorem orbit_map (c : W) :
    (∀ k : ℕ, ∀ a ∈ LPark c k, a.2 ∈ NC c k ∧ Over c k a.2 = Orbit a) ∧
    (∀ k : ℕ, Set.BijOn (Over c k) (NC c k) {O | ∃ a ∈ LPark c k, O = Orbit a}) ∧
    (∀ (m : ℕ), ∀ a ∈ LPark c (m + 1), Printed.rotG c a ∈ LPark c (m + 1) ∧ (Printed.rotG c a).2 = rotG c a.2 ∧ Printed.rotG c '' Orbit a = Orbit (Printed.rotG c a)) ∧
    ∀ (m : ℕ), ∀ v ∈ NC c (m + 1), Printed.rotG c '' Over c (m + 1) v = Over c (m + 1) (rotG c v) := by
  have hg : ∀ (m : ℕ), ∀ a ∈ LPark c (m + 1), Printed.rotG c a ∈ LPark c (m + 1) := by
    rintro m a ⟨⟨u, hu⟩, hv⟩
    refine ⟨⟨u * (c * a.2 (Fin.last _) * c⁻¹)⁻¹, ?_⟩, ((rotations_maps c).2.2.1 m).mapsTo hv⟩
    change {g | ∃ t ∈ a.1, g = t * (c * a.2 (Fin.last _) * c⁻¹)⁻¹} = _
    rw [hu, coset_right]; rfl
  have ho : ∀ (m : ℕ) (a : Set W × (Fin (m + 2) → W)), Printed.rotG c '' Orbit a = Orbit (Printed.rotG c a) := fun m a => by
    unfold Orbit
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun w => Printed.rotG_Ract c w a)
  have hex : ∀ (k : ℕ), ∀ v ∈ NC c k, ((cosetFix 1 (v 0), v) : Set W × (Fin (k + 1) → W)) ∈ LPark c k := fun k v hv => ⟨⟨1, rfl⟩, hv⟩
  refine ⟨fun k a ha => ⟨ha.2, over_eq_orbit ha⟩, fun k => ⟨fun v hv => ⟨_, hex k v hv, over_eq_orbit (hex k v hv)⟩, fun v hv v' _ H => ?_, ?_⟩,
    fun m a ha => ⟨hg m a ha, rfl, ho m a⟩, fun m v hv => ?_⟩
  · have h1 : ((cosetFix 1 (v 0), v) : Set W × (Fin (k + 1) → W)) ∈ Over c k v := ⟨hex k v hv, rfl⟩
    rw [H] at h1; exact h1.2
  · rintro _ ⟨a, ha, rfl⟩; exact ⟨a.2, ha.2, over_eq_orbit ha⟩
  · have h1 := hex _ v hv
    have h2 := over_eq_orbit h1
    have h3 := over_eq_orbit (hg m _ h1)
    change Over c (m + 1) v = _ at h2
    change Over c (m + 1) (rotG c v) = _ at h3
    rw [h2, h3, ho]

/-! ## The case `k = 1` -/

/-- **Section 11.1, `k = 1`**: in terms of the entry `v_1`, `g` is the conjugation by `c`, and `ĝ` is `v_1 ↦ v_0 = c v_1⁻¹`, the inverse of the Kreweras complement `p ↦ p⁻¹ c` of `[1, c]`. -/
theorem kreweras (hW : IsCRG W) (hD : IsDuality W h) (hc : ∃ ρ, IsPrimitiveRoot ρ h ∧ IsRegEl c ρ) :
    (∀ v ∈ NC c 1, v 0 = c * (v 1)⁻¹ ∧ rotG c v 1 = c * v 1 * c⁻¹ ∧ rotH c v 1 = v 0) ∧
    Set.BijOn (fun v : Fin 2 → W => v 1) (NC c 1) {p | absLe p c} ∧
    Set.BijOn (fun p : W => p⁻¹ * c) {p | absLe p c} {p | absLe p c} ∧
    Set.InvOn (fun p : W => c * p⁻¹) (fun p : W => p⁻¹ * c) {p | absLe p c} {p | absLe p c} ∧
    ∀ p q : W, absLe p c → absLe q c → (absLe p q ↔ absLe (q⁻¹ * c) (p⁻¹ * c)) := by
  obtain ⟨ρ, hρ, hr⟩ := hc
  have hlc : rlen c = n := ((WellGen.isCox_of_regEl hW hD hρ hr).toCoxC hW).rlen_c hW.toIsFinIrr (duality_pos hW.toIsFinIrr hD)
  have hv0 : ∀ v ∈ NC c 1, v 0 * v 1 = c := fun v hv => by have := hv.1; simpa [List.ofFn_succ] using this
  have hK : Set.MapsTo (fun p : W => p⁻¹ * c) {p | absLe p c} {p | absLe p c} := fun p hp => by
    change rlen (p⁻¹ * c) + rlen ((p⁻¹ * c)⁻¹ * c) = rlen c
    have h1 : rlen ((p⁻¹ * c)⁻¹ * c) = rlen p := by
      rw [← rlen_conj_eq p c⁻¹, inv_inv, _root_.mul_inv_rev, inv_inv]
    rw [h1, add_comm]; exact hp
  have hK' : Set.MapsTo (fun p : W => c * p⁻¹) {p | absLe p c} {p | absLe p c} := fun p hp => by
    change rlen (c * p⁻¹) + rlen ((c * p⁻¹)⁻¹ * c) = rlen c
    have h1 : rlen ((c * p⁻¹)⁻¹ * c) = rlen p := by congr 1; group
    have h2 : rlen (c * p⁻¹) = rlen (p⁻¹ * c) := by rw [← rlen_conj_eq (p⁻¹ * c) p]; congr 1; group
    rw [h1, h2, add_comm]; exact hp
  have hinv : Set.InvOn (fun p : W => c * p⁻¹) (fun p : W => p⁻¹ * c) {p | absLe p c} {p | absLe p c} :=
    ⟨fun p _ => by change c * (p⁻¹ * c)⁻¹ = p; group, fun p _ => by change (c * p⁻¹)⁻¹ * c = p; group⟩
  refine ⟨fun v hv => ⟨eq_mul_inv_of_mul_eq (hv0 v hv), rfl, rfl⟩, ⟨fun v hv => ?_, fun v hv u hu H => ?_, fun p hp => ?_⟩, hinv.bijOn hK hK', hinv, fun p q hp hq => ?_⟩
  · have h1 := hv0 v hv
    have h2 := hv.2
    rw [Fin.sum_univ_two] at h2
    change rlen (v 1) + rlen ((v 1)⁻¹ * c) = rlen c
    have h3 : rlen ((v 1)⁻¹ * c) = rlen (v 0) := by rw [← rlen_conj_eq (v 0) (v 1)⁻¹, ← h1]; congr 1; group
    rw [h3, hlc, add_comm]; exact h2
  · have h1 : v 1 = u 1 := H
    have h2 : v 0 = u 0 := by rw [eq_mul_inv_of_mul_eq (hv0 v hv), eq_mul_inv_of_mul_eq (hv0 u hu), h1]
    funext i; fin_cases i
    · exact h2
    · exact h1
  · refine ⟨![c * p⁻¹, p], ⟨by simp [List.ofFn_succ], ?_⟩, rfl⟩
    rw [Fin.sum_univ_two]
    change rlen (c * p⁻¹) + rlen p = n
    have h2 : rlen (c * p⁻¹) = rlen (p⁻¹ * c) := by rw [← rlen_conj_eq (p⁻¹ * c) p]; congr 1; group
    rw [h2, ← hlc, add_comm]; exact hp
  · have h1 : rlen ((q⁻¹ * c)⁻¹ * (p⁻¹ * c)) = rlen (p⁻¹ * q) := by
      rw [← rlen_conj_eq (p⁻¹ * q) (c⁻¹ * p)]; congr 1; group
    have hl : ∀ w : W, ∃ l : ℕ, rlen w = l := fun w => ⟨(rlen w).toNat, (ENat.natCast_toNat (rlen_fin hW w)).symm⟩
    unfold absLe at hp hq ⊢
    rw [h1]
    obtain ⟨a, ha⟩ := hl p
    obtain ⟨b, hb⟩ := hl q
    obtain ⟨x, hx⟩ := hl (p⁻¹ * q)
    obtain ⟨y, hy⟩ := hl (p⁻¹ * c)
    obtain ⟨z, hz⟩ := hl (q⁻¹ * c)
    obtain ⟨l, hl⟩ := hl c
    rw [ha, hy, hl] at hp
    rw [hb, hz, hl] at hq
    rw [ha, hb, hx, hy, hz]
    norm_cast at hp hq ⊢
    omega

end StrongParking.TextClaims
