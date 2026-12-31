/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.MultiplicityBound

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Place: the paper "The Strong Parking Conjecture for reflection groups".

=== PRINTED TEXT
Proposition B.3:
Let $n \ge 3$ and $k \ge 1$.
(1) The linear form $\Upsilon$ is not $0$ on $\mathcal A$, so $\mathcal H_v$ is a hyperplane of $\mathcal A$.
(2) $\mathcal H_v$ contains a system.
(3) Every system $T \in \mathcal H_v$ has a fixed point $y = sv$ with $s \ne 0$. There are at least $nkh$ different points $\omega^jwy$ with $w \in W$ and $j \in \mathbb Z$, each of them is a fixed point of $T$ of multiplicity at least $2^{n-1}$, and
$$|V^T| \le (kh+1)^n - (2^{n-1}-1)\,nkh .$$

=== HAND PROOF
(2) This is the proof of Proposition B.1, which treats the given end node.
(3) T(v) = lambda v and dT(v) = lambda on the orthogonal space of v, and lambda is not 0. For s^{kh} = 1/lambda the point y = sv is fixed, and dT(y) is the identity on the orthogonal space of v. The rest is NewMultiplicity.line_points.
(1) By (3) a system in H_v has a multiple fixed point. By Theorem 3.1(1) there is a reduced system in A.

=== STATEMENTS
* system_at : the proof of Proposition B.1 for a given end node a with the neighbour t, a given vector oc alpha a (orthogonal to the simple roots other than alpha_a) and a given k = m+1: a system with Line, that is, with Upsilon = 0.
* hyperplane : W is a finite irreducible real reflection group of rank n >= 3 with a Coxeter element c, alpha a system of simple roots with the simple reflections s (Sys), a a node whose only neighbour is t. Put x = oc alpha a. Then x is not 0, x is orthogonal to the simple roots alpha_j with j not a, and there is a linear form Upsilon on all polynomial maps such that: for each homogeneous equivariant T of degree kh+1 (Eqv) there is l with T(x) = l x and dT(x) u = (l + Upsilon(T)) u for all u orthogonal to x; some reduced system has Upsilon not 0; some system has Upsilon = 0; and each system T with Upsilon(T) = 0 has a fixed point r x, r not 0, for which the points omega^j w (r x) are fixed points with multiplicity at least 2^{n-1}, at least n k h in number, and |V^T| + n k h (2^{n-1} - 1) <= (kh+1)^n.

The number b of the lines. The paper prints (3) with the number b of the lines C wv, w in W: b >= n, there are exactly bkh different points omega^j w y, and |V^T| <= (kh+1)^n - (2^{n-1}-1) bkh. The text above has nkh in the place of bkh; the paper prints this bound after the proof. The theorem LineBound.line_bound (module LineCountBound) has the three clauses with b, for each system T and each vector x with T(x) = l x and dT(x) u = l u for u orthogonal to x. For the vector x of the end node and a system T with Upsilon(T) = 0, `hyperplane` gives these two properties. So `hyperplane` and `line_bound` together have all of (3); no single theorem has it.

Differences. (1) The bound with the number N of the points is NewMultiplicity.line_points. (2) The vector x is not normalized. (3) Reduced means here that each fixed point has the multiplicity 1.

No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed statement.
* hyperplane : SAME as the text above, with nkh, for every end node. For the printed (3), with bkh, it is WEAKER: b >= n, exactly bkh points and the bound with bkh are not in it. LineBound.line_bound (module LineCountBound) has them; the two theorems together have the whole proposition.
-/

set_option autoImplicit false

namespace StrongParking.NewHyperplane

open Module Matrix NCCount NCL MvPolynomial NRK2 PARKRANGE AppendixB
open scoped RealInnerProductSpace

variable {n : ℕ} {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} {c : W} {m : ℕ}

/-- for each end node `a`, with its neighbour `t`, and the vector `x = oc α a` orthogonal to the simple roots of the other nodes: a system in the hyperplane `Υ = 0` -/
theorem system_at [Fintype W] (hn : 3 ≤ n) (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) (m : ℕ) {D : Dat (Fin n) W} (hDc : D.c = c) (hρ : D.ρ = matH W)
    {α : Basis (Fin n) ℝ (EV n)} {s : Fin n → W} (hs : Sys W α s) {a t : Fin n} (hat : a ≠ t) (hleaf : ∀ j, j ≠ a → j ≠ t → ⟪α a, α j⟫ = 0) :
    ∃ T : Fields n, (∀ j, (T j).IsHomogeneous ((m+1)*D.h+1)) ∧ Equi D T ∧ IsSys T ∧ Line (oc α a) T 0 := by
  classical
  set x := oc α a with hxd
  set u := ac α t with hud
  have hx : Vert D x := vert_oc (D := D) hs hρ a
  have hu : x ⬝ᵥ u = 0 := by rw [oc_ac, ite_eq_right hat.symm]
  have huu : u ⬝ᵥ u ≠ 0 := by rw [ac_self hs t]; exact one_ne_zero
  have hu0 : u ≠ 0 := fun h0 => huu (by rw [h0, zero_dotProduct])
  have hl : ∀ {k} {f : Pol n}, f ∈ Inv D.p k → ∃ e, Line x (gr f) e := fun hf => line_exists hs hW hρ hat hleaf (equi_grad hf)
  have hM : 1 ≤ m + 1 := by omega
  obtain ⟨o, ho, hmin, hd3⟩ := exists_second D (by omega)
  have h2d := two_second hn hmin
  have hMh := Nat.le_mul_of_pos_left D.h hM
  obtain ⟨F, hF, hFl, hF0, hFr⟩ := exists_real_harmonic D (by omega) ho hmin
  obtain ⟨j, hj1, hjd, ⟨e, he, hΓe⟩, hjF⟩ := exists_norm hn hs hW hρ hat hleaf hF hd3 hFl hF0 hFr
  have hΓ := N_mem hF hFl j
  have fin : ∀ {k r : ℕ} {ψ : Pol n}, ψ ∈ Inv D.p k → k + r = (m+1)*D.h+2 → 0 < r → (∃ T ∈ spaceH D ((m+1)*D.h+2) r ψ x u, IsSys T) →
      ∃ T : Fields n, (∀ j, (T j).IsHomogeneous ((m+1)*D.h+1)) ∧ Equi D T ∧ IsSys T ∧ Line x T 0 := by
    rintro k r ψ hψ hk hr ⟨T, ⟨hT, hΥ⟩, hsys⟩
    have hE : Equi D T := bequiv hψ hT
    obtain ⟨e, he⟩ := line_exists hs hW hρ hat hleaf hE
    have h0 : e = 0 := (ups_line hx.1 hu huu he).symm.trans hΥ
    exact ⟨T, bhom hψ hk hr hT, hE, hsys, h0 ▸ he⟩
  rcases Nat.even_or_odd ((m+1)*D.h) with ⟨v, hv⟩ | hodd
  · have hone : (1 : Pol n) ∈ Inv D.p 0 := by simpa using qp D 0
    refine fin hone (Nat.zero_add _) (by omega) (even_case hx hu huu hM (a := v + 1) (d := D.d o) (j := j) (by omega) (by omega) hj1 hjd hF hΓ he hΓe
      fun h1 => ?_)
    have hA := hjF h1
    obtain ⟨e', he'⟩ := hl hF
    obtain ⟨e1, he1⟩ := hl (N_mem hF hFl 1)
    exact ⟨hA, e', (eps_iff hn hx hF (by omega) hFl hu hu0 he' he1).1.mpr hA, he'⟩
  · have hh : Odd D.h := (Nat.odd_mul.mp hodd).2
    have hdo : D.d o = 3 := second_degree_three hn hW hc hDc hρ hh hmin hd3
    rw [hdo] at hF hjd hΓ
    obtain rfl : j = 1 := by omega
    obtain ⟨hFx, e1, he1, hFe⟩ := cubic_ne hn hs hW hρ hat hleaf hF hFl hF0 hFr
    obtain ⟨v, hv⟩ := hodd
    exact fin hF (r := 2 * v) (by omega) (by omega) (odd_case hx hu huu hM (a := v) (c := 3 - 1) (by omega) (by omega) hh hF he1 hFe hFx hΓ (by omega) he hΓe)

/-- `T` is a homogeneous map of degree `D` that commutes with `W`: an element of the space `𝒜` for `D = kh + 1` -/
def Eqv (W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)) (D : ℕ) (T : Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  (∀ i, (T i).IsHomogeneous D) ∧ ∀ (w : W) (x : Fin n → ℂ) (i : Fin n), eval (C86.cM W w *ᵥ x) (T i) = ∑ j, C86.cM W w i j * eval x (T j)

/-- **the hyperplane of an end node**: let `n ≥ 3`, `a` an end node of the Coxeter diagram, `x ≠ 0` orthogonal to the simple roots of the other nodes. There is a linear form `Υ` such that for each `T` of `𝒜`, `T(x) = λ x` and `dT(x) u = (λ + Υ(T)) u`
for all `u` orthogonal to `x`. The form `Υ` is not zero on `𝒜`: some reduced system has `Υ(T) ≠ 0`. The hyperplane `Υ = 0` contains a system. Each system `T` in it has a fixed point `y = s x`, `s ≠ 0`; the points `ω^j w y`, at least `n k h`
in number, are fixed points of multiplicity at least `2^(n-1)`; and `T` has at most `(kh+1)^n - n k h (2^(n-1) - 1)` fixed points -/
theorem hyperplane (hn : 3 ≤ n) (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) (m : ℕ)
    {α : Basis (Fin n) ℝ (EV n)} {s : Fin n → W} (hs : Sys W α s) {a t : Fin n} (hat : a ≠ t) (hleaf : ∀ j, j ≠ a → j ≠ t → ⟪α a, α j⟫ = 0) :
    oc α a ≠ 0 ∧ (∀ j, j ≠ a → oc α a ⬝ᵥ ac α j = 0) ∧ ∃ Υ : (Fin n → MvPolynomial (Fin n) ℂ) →ₗ[ℂ] ℂ,
      (∀ T, Eqv W ((m + 1) * orderOf c + 1) T → ∃ l : ℂ, (∀ i, eval (oc α a) (T i) = l * oc α a i) ∧ ∀ u, oc α a ⬝ᵥ u = 0 → ∀ i, de (oc α a) u (T i) = (l + Υ T) * u i) ∧
      (∃ T, PARKSTRONG.Choice W c m T ∧ (∀ v ∈ ComplexParking.VT T, PARKDEGEN.mult T v = 1) ∧ Υ T ≠ 0) ∧
      (∃ T, PARKSTRONG.Choice W c m T ∧ Υ T = 0) ∧
      ∀ T, PARKSTRONG.Choice W c m T → Υ T = 0 → ∃ r : ℂ, r ≠ 0 ∧ r • oc α a ∈ ComplexParking.VT T ∧
        (∀ ω : ℂ, IsPrimitiveRoot ω ((m + 1) * orderOf c) → (∀ y ∈ NewMultiplicity.orb W ω (r • oc α a), y ∈ ComplexParking.VT T ∧ 2 ^ (n - 1) ≤ PARKDEGEN.mult T y) ∧
          n * ((m + 1) * orderOf c) ≤ (NewMultiplicity.orb W ω (r • oc α a)).ncard) ∧
        (ComplexParking.VT T).ncard + n * ((m + 1) * orderOf c) * (2 ^ (n - 1) - 1) ≤ ((m + 1) * orderOf c + 1) ^ n := by
  classical
  have := hW.fin
  have := Fintype.ofFinite W
  obtain ⟨D, hDc, hρ, hh⟩ := PARKRANGE.get_dat hW hc
  set x := oc α a with hxd
  set u := ac α t with hud
  have hx : Vert D x := vert_oc (D := D) hs hρ a
  have hu : x ⬝ᵥ u = 0 := by rw [oc_ac, ite_eq_right hat.symm]
  have huu : u ⬝ᵥ u ≠ 0 := by rw [ac_self hs t]; exact one_ne_zero
  have hu0 : u ≠ 0 := fun h0 => huu (by rw [h0, zero_dotProduct])
  have hx0 : x ≠ 0 := fun h0 => hx.1 (by rw [h0, zero_dotProduct])
  have hm : ∀ w, C86.cM W w = D.R w := fun w => by rw [C86.cM_eq, Dat.R, hρ]; rfl
  have hE : ∀ {T : Fin n → MvPolynomial (Fin n) ℂ}, (∀ (w : W) (x : Fin n → ℂ) (i : Fin n), eval (C86.cM W w *ᵥ x) (T i) = ∑ j, C86.cM W w i j * eval x (T j)) → Equi D T := fun h w z => funext fun i => by
    have h1 := h w z i
    rw [hm w] at h1; exact h1
  have hline : ∀ {T : Fin n → MvPolynomial (Fin n) ℂ}, (∀ (w : W) (x : Fin n → ℂ) (i : Fin n), eval (C86.cM W w *ᵥ x) (T i) = ∑ j, C86.cM W w i j * eval x (T j)) → Line x T (ups x u T) := fun h => by
    obtain ⟨e, he⟩ := line_exists hs hW hρ hat hleaf (hE h)
    rw [ups_line hx.1 hu huu he]; exact he
  have hh0 : 0 < orderOf c := HXP6R95Aux.order_pos hW c
  set q := (m + 1) * orderOf c with hq
  have hq0 : 0 < q := Nat.mul_pos (Nat.succ_pos m) hh0
  -- the points on the line
  have hpts : ∀ T, PARKSTRONG.Choice W c m T → ups x u T = 0 → ∃ r : ℂ, r ≠ 0 ∧ r • x ∈ ComplexParking.VT T ∧ ∀ v, (r • x) ⬝ᵥ v = 0 → ∀ i, de (r • x) v (T i) = v i := fun T hT h0 => by
    obtain ⟨b, hb1, hb2⟩ := h0 ▸ hline hT.equiv
    have hb0 : b ≠ 0 := fun h => hx0 (hT.zero x fun j => by rw [hb1, h, zero_mul])
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq b⁻¹ hq0
    have hr0 : r ≠ 0 := fun h => by rw [h, zero_pow hq0.ne'] at hr; exact inv_ne_zero hb0 hr.symm
    refine ⟨r, hr0, fun i => ?_, fun v hv i => ?_⟩
    · rw [NCL.Dat.hom_eval (hT.hom i), hb1, pow_succ, hr, Pi.smul_apply, smul_eq_mul]; field_simp
    · have hv' : x ⬝ᵥ (r⁻¹ • v) = 0 := by
        rw [smul_dotProduct, smul_eq_mul] at hv
        rw [dotProduct_smul, (mul_eq_zero.mp hv).resolve_left hr0, smul_zero]
      have h1 := NewMultiplicity.de_map (M := r • 1) (M' := r ^ (q + 1) • 1) (T := T) (fun y i => by
        rw [smul_mulVec, one_mulVec, NCL.Dat.hom_eval (hT.hom i)]; simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; rfl) x (r⁻¹ • v) i
      rw [smul_mulVec, smul_mulVec, one_mulVec, one_mulVec, smul_smul, mul_inv_cancel₀ hr0, one_smul] at h1
      rw [h1, Finset.sum_congr rfl fun j _ => by rw [hb2 _ hv' j]]
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [Matrix.smul_apply, Matrix.one_apply, Ne.symm hj]) (fun hi => absurd (Finset.mem_univ i) hi)]
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, zero_add, Pi.smul_apply, pow_succ, hr]
      field_simp
  refine ⟨hx0, fun j hj => by rw [oc_ac, ite_eq_right hj], ups x u, fun T hT => ?_, ?_, ?_, fun T hT h0 => ?_⟩
  · obtain ⟨b, hb1, hb2⟩ := hline hT.2
    exact ⟨b, hb1, fun v hv i => by rw [hb2 v hv i, add_comm b]⟩
  · -- a reduced system is not in the hyperplane
    obtain ⟨T, hT⟩ := (ComplexParking.WellGen.parkingSpaces_of_duality (HXP6R95Aux.crg hW hc) (HXP6R95Aux.dual hW hc)).good m
    have hC : PARKSTRONG.Choice W c m T := {
      hom := hT.hom
      zero := hT.zero
      fin := C86.finite_quot hT.zero
      equiv := fun w z i => by
        have h1 := congrFun (hT.equiv (HXP6R95Aux.e W w) z) i
        rw [show ComplexParking.mat (HXP6R95Aux.e W w) = C86.cM W w from (HXP6R95Aux.mat_e w).trans (C86.cM_eq w).symm] at h1
        exact h1 }
    haveI := (PARKDEGEN.quot_finrank (by omega : 2 ≤ q + 1) hC.hom hC.zero).1
    have h1 : ∀ v ∈ ComplexParking.VT T, PARKDEGEN.mult T v = 1 := fun v hv => (PARKDEGEN.mult_eq_one_iff hv).mpr ((PARKDEGEN.det_iff T v).mpr (hT.simple v hv))
    refine ⟨T, hC, h1, fun h0 => ?_⟩
    obtain ⟨r, hr0, hr1, hr2⟩ := hpts T hC h0
    have h2 := (NewMultiplicity.line_points hW hc hC (smul_ne_zero hr0 hx0) hr1 hr2 (Complex.isPrimitiveRoot_exp q hq0.ne')).1 (r • x) ⟨0, 1, by rw [NewMultiplicity.cM_one, one_mulVec, pow_zero, one_smul]⟩
    rw [h1 _ hr1] at h2
    have h3 : 1 < 2 ^ (n - 1) := Nat.one_lt_two_pow (by omega)
    exact absurd h2.2 (not_le.mpr h3)
  · obtain ⟨T, hom, hE', hsys, hl⟩ := system_at hn hW hc m hDc hρ hs hat hleaf
    refine ⟨T, ?_, ups_line hx.1 hu huu hl⟩
    exact {
      hom := fun j => by rw [← hh]; exact hom j
      zero := hsys
      fin := C86.finite_quot hsys
      equiv := fun w z i => by rw [hm]; exact congrFun (hE' w z) i }
  · obtain ⟨r, hr0, hr1, hr2⟩ := hpts T hT h0
    refine ⟨r, hr0, hr1, fun ω hω => ?_, ?_⟩
    · have h1 := NewMultiplicity.line_points hW hc hT (smul_ne_zero hr0 hx0) hr1 hr2 hω
      exact ⟨h1.1, h1.2.1⟩
    · have h1 := NewMultiplicity.line_points hW hc hT (smul_ne_zero hr0 hx0) hr1 hr2 (Complex.isPrimitiveRoot_exp q hq0.ne')
      exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h1.2.1) _) h1.2.2

end StrongParking.NewHyperplane
