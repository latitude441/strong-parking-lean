/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.S11_5
public import StrongParking.Remarks.FixedPointQuotient
public import StrongParking.Remarks.HilbertSeriesCounts
public import StrongParking.Remarks.CountsForAllRoots

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Place: Remark 11.6 of "The Strong Parking Conjecture for reflection groups", its last sentence: "For K = W we have P_W(q) = Cat^(k)(q) by a formula of Solomon [Solomon 1963, (5)], and this gives another proof of Theorem 11.1(3)."
This file proves the formula, for the groups of the paper, those with the condition (D). In `S11_5.lean` it is a hypothesis.

=== HAND PROOF
W is a finite irreducible complex reflection group with (D) for h, f_1, .., f_n are basic invariants of the degrees d_1, .., d_n, S = C[V], and A is the ring of the invariants. T is a system of degree D >= 1: a W-equivariant map whose coordinates T_1, .., T_n are forms of degree D with the only common zero 0. Put g_i = T(f_i) = sum_s T_s df_i/dx_s.

hsop_con. g_i is a form of degree D + d_i - 1. It is invariant, because J(wx) w = J(x) for the matrix J of the df_i/dx_s and T(wx) = w T(x). Let all g_i be 0 at z. Then J(z) T(z) = 0. The vector T(z) is fixed by the stabilizer of z, and J(z) is injective on the vectors that this stabilizer fixes (Lemma 4.1). So T(z) = 0 and z = 0.

inv_ideal. The invariants in the ideal (T_1, .., T_n) of S are the ideal (g_1, .., g_n) of A. The g_i are in the first ideal. Conversely let q = sum a_s T_s be invariant. As T is equivariant, we can replace the row (a_s) by its average over W, and then sum a_s dx_s is an invariant one-form. So it is sum c_i df_i with invariants c_i (one_forms in FixedPointQuotient.lean, proved there for the groups with (D)), and q = sum c_i g_i.

count, PK_top. The invariants of S/(T) are the classes of invariants, by averaging. So the invariants of S/(T) are A/(g_1, .., g_n), degree by degree. The g_i are a homogeneous system of parameters in A, so the Hilbert series of this ring is prod(1 - q^(D + d_i - 1)) times that of A, and the latter is prod(1 - q^(d_i))^(-1): apply the same to the f_i, for which the quotient is C. On the other side the Hilbert series of the invariants of S/(T) is the average over W of the graded traces det(1 - q^D w)/det(1 - q w) (PK_poly in S11_5.lean). This is Solomon's formula at t = -q^D.

solomon_formula. For a given W both sides of the formula are polynomials in t with coefficients in the field C(q). By Theorem 3.1(1) there is a system of degree D = (m + 1) h + 1 for every m >= 0. So the two polynomials agree at the infinitely many elements t = -q^D, and they are equal.

remark_11_6_top. Put the formula into remark_11_5_solomon.

=== STATEMENTS
* solomon_formula : Let W be a finite irreducible complex reflection group on C^n with (D) for h, and let d_1, .., d_n be its degrees. Then for every t in C(q) the average over w in W of det(1 + t w)/det(1 - q w) is the product of the (1 + t q^(d_i - 1))/(1 - q^(d_i)).
* remark_11_6_top : Let W, h, d_i be as before, zeta a primitive root of unity of order h, c an element of W with a regular eigenvector for zeta^(-1), and k = m + 1. Then there is a polynomial P with natural numbers as coefficients that is equal to P_W(q) and to Cat^(k)(q), and for each primitive root of unity omega of order kh and each natural number j the number of the elements of NC^(k)(c) that the j-th power of the rotation fixes is P(omega^j). No published theorem is a hypothesis.
* PK_top : Solomon's formula at t = -q^D for each system T of degree D.
* inv_ideal : an invariant is in the ideal of the T_s if and only if it is in the ideal that the T(f_i) generate in the ring of the invariants.

Differences from the source and the print. (1) Solomon proves the formula for every finite reflection group; here W is irreducible with (D). This is the scope of the remark. (2) The proof is not Solomon's. He shows that the invariant p-forms are free over A with the products of the df_i as a basis, for every p; here only one-forms are used, together with the systems of the paper. (3) t is an element of the field C(q); two independent variables follow, because both sides are polynomials in t over an infinite field.

No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`. Reader verdict: MATCH for solomon_formula, remark_11_6_top (`READERS.md`, Section 6).
-/

set_option autoImplicit false

namespace StrongParking.Solomon

open MvPolynomial Module Matrix
open ComplexParking ComplexParking.Printed
open HS (Bn H Rey Hsop J)
open FCKOSZ (piece act mem_piece)
open NCL NCL.CRG NCL.CRG.Rp
open StrongParking.Remark115
open StrongParking.NewQuotient (jac_act cmp eval_cmp one_forms mats_mul)

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}

/-- the space of the invariant polynomials -/
def InvS (W : Subgroup (GL (Fin n) ℂ)) : Submodule ℂ (Bn n) where
  carrier := {p | IsInv W p}
  add_mem' := fun ha hb => IsInv.add ha hb
  zero_mem' := IsInv.zero
  smul_mem' := fun c p hp => by rw [Set.mem_ofPred_eq, smul_eq_C_mul]; exact IsInv.mul (IsInv.C c) hp

/-- the average over the group is a projection onto the invariants -/
theorem rey [Fintype W] : Rey (InvS W) (avg (W := W)) where
  one := by have := IsInv.C (W := W) (n := n) 1; rwa [C_1] at this
  mul := fun ha hb => IsInv.mul ha hb
  comp := fun hf d => IsInv.comp hf d
  rA := fun f => avg_isInv f
  rid := fun hf => avg_of hf
  rmul := fun ha b => avg_mul ha b

/-- the basic invariants are a homogeneous system of parameters -/
theorem hsop_f (S : Setting W f d θ ds last h) : Hsop (InvS W) f d where
  hom i := S.inv.hom i
  pos i := (inv_facts S).2.2.2 i
  mem i := fun w x => S.inv.inv i w x
  zero z hz := StrongParking.GapHilbert.pm_zero S z (funext hz)

/-- the invariants of positive degree are in the ideal of the basic invariants -/
theorem inv_pos [Fintype W] (S : Setting W f d θ ds last h) (e : ℕ) (he : 0 < e) : InvS W ⊓ H n e ≤ J (InvS W) f n := by
  rintro p ⟨hp, hpd⟩
  obtain ⟨g, hg⟩ := S.inv.gen p hp
  refine HS.I_to_J rey (hsop_f S) n ?_ hp
  have h2 : constantCoeff g = 0 := by
    have h3 : eval 0 p = 0 := by
      have h4 := NCL.Dat.hom_eval hpd 0 (0 : Fin n → ℂ)
      rwa [zero_smul, zero_pow he.ne', zero_mul] at h4
    rw [hg, eval_aeval] at h3
    have h5 : (fun i => eval (0 : Fin n → ℂ) (f i)) = 0 := (inv_facts S).2.2.1
    rw [h5] at h3
    rw [← h3, constantCoeff_eq]; simp [constantCoeff_eq]
  rw [hg]
  have h6 : g ∈ HS.m0 n := HS.mem_m0.mpr h2
  have h7 : HS.m0 n ≤ (HS.I f n).comap (aeval f : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom := by
    have hprime : HS.m0 n ≤ Ideal.span (Set.range fun j : Fin n => (X j : Bn n)) := by
      intro f hf
      have h8 : f ∈ Ideal.span (X '' (Set.univ : Set (Fin n)) : Set (Bn n)) := by
        rw [mem_ideal_span_X_image]
        intro v hv
        by_contra h2
        push Not at h2
        have h3 : v = 0 := Finsupp.ext fun i => h2 i trivial
        rw [MvPolynomial.mem_support_iff, h3] at hv
        exact hv (by rw [← constantCoeff_eq]; exact HS.mem_m0.mp hf)
      rwa [Set.image_univ] at h8
    refine hprime.trans (Ideal.span_le.mpr ?_)
    rintro _ ⟨j, rfl⟩
    change aeval f (X j) ∈ HS.I f n
    rw [aeval_X]; exact Ideal.subset_span ⟨j, j.2, rfl⟩
  exact h7 h6

/-- the series of the quotient by all invariants of positive degree is `1` -/
theorem HH_f [Fintype W] (S : Setting W f d θ ds last h) : HS.HH (InvS W) f n = 1 := by
  have hA : Rey (InvS W) (avg (W := W)) := rey
  have hε := hsop_f S
  ext e
  rw [HS.HH, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  split_ifs with he
  · subst he
    have h2 : J (InvS W) f n ⊓ H n 0 = ⊥ := by
      rw [eq_bot_iff]
      rintro g ⟨hf1, hf2⟩
      have h3 := HS.cc0 hA hε n (HS.J_le_I hA hε n hf1)
      have h4 := HS.comp_H (d := 0) hf2
      rw [ite_eq_left rfl, homogeneousComponent_zero, ← constantCoeff_eq, h3, C_0] at h4
      rw [← h4]; exact Submodule.zero_mem _
    have h3 : InvS W ⊓ H n 0 = Submodule.span ℂ {(1 : Bn n)} := by
      apply le_antisymm
      · rintro g ⟨_, hf2⟩
        have h4 := HS.comp_H (d := 0) hf2
        rw [ite_eq_left rfl, homogeneousComponent_zero] at h4
        rw [Submodule.mem_span_singleton]
        exact ⟨g.coeff 0, by rw [← C_mul', mul_one, h4]⟩
      · rw [Submodule.span_singleton_le_iff_mem]; exact ⟨hA.one, isHomogeneous_one _ _⟩
    rw [h2, h3, finrank_bot, finrank_span_singleton one_ne_zero]; simp
  · have h2 : J (InvS W) f n ⊓ H n e = InvS W ⊓ H n e :=
      le_antisymm (inf_le_inf_right _ (HS.J_le_A hA hε n)) (le_inf (inv_pos S e (Nat.pos_of_ne_zero he)) inf_le_right)
    rw [h2, sub_self]

/-- the Hilbert series of the invariants modulo a homogeneous system of parameters -/
theorem HH_hsop [Fintype W] (S : Setting W f d θ ds last h) {ϑ : Fin n → Bn n} {E : Fin n → ℕ} (hϑ : Hsop (InvS W) ϑ E) :
    HS.HH (InvS W) ϑ n * ∏ i, (1 - PowerSeries.X ^ d i) = ∏ i, (1 - PowerSeries.X ^ E i) := by
  have k2 := HS.HH_all (rey (W := W)) (hsop_f S)
  rw [HH_f S] at k2
  rw [HS.HH_all (rey (W := W)) hϑ, mul_assoc, mul_comm (PowerSeries.mk _), ← k2, mul_one]

/-! ## The contraction of the forms `df_i` with a system -/
variable {D : ℕ} {T : Fin n → MvPolynomial (Fin n) ℂ}

/-- `T(f_i) = ∑_s T_s ∂f_i/∂x_s` -/
noncomputable def con (f T : Fin n → MvPolynomial (Fin n) ℂ) (i : Fin n) : MvPolynomial (Fin n) ℂ := ∑ s, T s * pderiv s (f i)

theorem eval_con (x : Fin n → ℂ) : (fun i => eval x (con f T i)) = Jac f x *ᵥ Pm T x := funext fun i => by
  rw [con, map_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [map_mul, mul_comm]; rfl

theorem sys_act (hT : IsSys W D T) (w : W) (x : Fin n → ℂ) : Pm T (mat w *ᵥ x) = mat w *ᵥ Pm T x := hT.1 w x

theorem hsop_con (S : Setting W f d θ ds last h) (hD : 1 ≤ D) (hT : IsSys W D T) : Hsop (InvS W) (con f T) (fun i => D + (d i - 1)) where
  hom i := IsHomogeneous.sum _ _ _ fun s _ => (hT.2.1 s).mul (S.inv.hom i).pderiv
  pos i := by omega
  mem i := fun w x => by
    refine (congrFun (eval_con (mat w *ᵥ x)) i).trans (Eq.trans ?_ (congrFun (eval_con x) i).symm)
    rw [sys_act hT, mulVec_mulVec, jac_act S]
  zero z hz := by
    refine hT.2.2 z fun s => ?_
    have h1 : Jac f z *ᵥ Pm T z = 0 := by rw [← eval_con]; exact funext hz
    have h2 : Pm T z ∈ VW W z := fun w hw => by rw [← sys_act hT, hw]
    exact congrFun ((lemma_average S.fin.finite S.inv S.fields z).2.1 _ h2 h1) s

theorem con_mem (i : Fin n) : con f T i ∈ idl T := Ideal.sum_mem _ fun s _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨s, rfl⟩)

/-- **the ideal of a system and the invariants**: an invariant in the ideal of the coordinates of `T` is in the ideal of the `T(f_i)` in the ring of the invariants -/
theorem inv_ideal [Fintype W] (S : Setting W f d θ ds last h) (hD : 1 ≤ D) (hT : IsSys W D T) {q : MvPolynomial (Fin n) ℂ} (hq : IsInv W q) :
    q ∈ idl T ↔ q ∈ J (InvS W) (con f T) n := by
  classical
  have hN : (Fintype.card W : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  constructor
  · intro h0
    refine HS.I_to_J rey (hsop_con S hD hT) n ?_ hq
    obtain ⟨a, ha⟩ := (Ideal.mem_span_range_iff_exists_fun).mp h0
    obtain ⟨M, hM, -⟩ := pencil_exists S
    let α : Fin n → MvPolynomial (Fin n) ℂ := fun j => C ((Fintype.card W : ℂ)⁻¹) * ∑ w : W, ∑ i, C (mat w i j) * cmp w (a i)
    have hαe : ∀ x, Pm α x = (Fintype.card W : ℂ)⁻¹ • ∑ w : W, Pm a (mat w *ᵥ x) ᵥ* mat w := fun x => funext fun j => by
      change eval x (C _ * _) = _
      rw [map_mul, eval_C, map_sum, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, eval_C, eval_cmp, mul_comm]; rfl
    have hαi : ∀ (w : W) x, Pm α (mat w *ᵥ x) ᵥ* mat w = Pm α x := fun v x => by
      rw [hαe, hαe, smul_vecMul, sum_vecMul]
      congr 1
      refine Fintype.sum_equiv (Equiv.mulRight v) _ _ fun w => ?_
      rw [vecMul_vecMul, mulVec_mulVec, ← mats_mul]; rfl
    obtain ⟨c, hc⟩ := one_forms S hM hαi
    have h1 : ∀ y, eval y q = Pm a y ⬝ᵥ Pm T y := fun y => by
      have h2 := congrArg (eval y) ha
      rw [map_sum] at h2
      exact h2.symm.trans (Finset.sum_congr rfl fun i _ => by rw [map_mul]; rfl)
    have h3 : q = ∑ i, aeval f (c i) * con f T i := MvPolynomial.funext fun x => by
      have h2 : ∀ w : W, eval x q = (Pm a (mat w *ᵥ x) ᵥ* mat w) ⬝ᵥ Pm T x := fun w => by
        rw [← hq w x, h1, sys_act hT, dotProduct_mulVec]
      have h3 : eval x q = Pm α x ⬝ᵥ Pm T x := by
        rw [hαe, smul_dotProduct, sum_dotProduct, Finset.sum_congr rfl fun w _ => (h2 w).symm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul, inv_mul_cancel_left₀ hN]
      rw [h3, hc, ← dotProduct_mulVec, ← eval_con, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, eval_aeval]; rfl
    rw [h3]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, i.2, rfl⟩)
  · intro h0
    have h1 : HS.I (con f T) n ≤ idl T := Ideal.span_le.mpr (by rintro _ ⟨i, -, rfl⟩; exact con_mem i)
    exact h1 (HS.J_le_I rey (hsop_con S hD hT) n h0)

theorem sb_phi (w : W) (p : MvPolynomial (Fin n) ℂ) : sb w p = phi w p := MvPolynomial.funext fun x => by rw [eval_sb, eval_phi]

/-- the invariants of `W` in the part of degree `e` of `ℂ[V]/(θ)` -/
theorem count [Fintype W] (S : Setting W f d θ ds last h) (hD : 1 ≤ D) (hT : IsSys W D T) (e : ℕ) :
    finrank ℂ ↥(InvS W ⊓ H n e) = invDim hT ⊤ e + finrank ℂ ↥(J (InvS W) (con f T) n ⊓ H n e) := by
  classical
  have hN : (Fintype.card W : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let mkL : Bn n →ₗ[ℂ] (Bn n ⧸ idl T) := (Ideal.Quotient.mkₐ ℂ (idl T)).toLinearMap
  have hmk : ∀ p, mkL p = Ideal.Quotient.mk (idl T) p := fun _ => rfl
  let L : ↥(InvS W ⊓ H n e) →ₗ[ℂ] (Bn n ⧸ idl T) := mkL.comp (InvS W ⊓ H n e).subtype
  have r1 : LinearMap.range L = (Representation.invariants ((pieceRep hT e).comp (⊤ : Subgroup W).subtype)).map (piece (idl T) e).subtype := by
    ext y
    constructor
    · rintro ⟨⟨p, hp, hpH⟩, rfl⟩
      refine ⟨⟨mkL p, mem_piece.2 ⟨p, hpH, rfl⟩⟩, ?_, rfl⟩
      intro w
      refine Subtype.ext ?_
      change act (phi w.1⁻¹) (idl T) (stable hT w.1⁻¹) (Ideal.Quotient.mk (idl T) p) = Ideal.Quotient.mk (idl T) p
      rw [act_mk, ← sb_phi, isInv_iff.mp hp]
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨p, hp, hpx⟩ := mem_piece.1 x.2
      have h1 : ∀ w : W, mkL (sb w p) = mkL p := fun w => by
        have h2 := congrArg Subtype.val (hx ⟨w⁻¹, trivial⟩)
        have h3 : ((pieceRep hT e) w⁻¹ x : MvPolynomial (Fin n) ℂ ⧸ idl T) = act (phi w⁻¹⁻¹) (idl T) (stable hT w⁻¹⁻¹) x.1 := rfl
        have h4 : act (phi w⁻¹⁻¹) (idl T) (stable hT w⁻¹⁻¹) x.1 = x.1 := h3.symm.trans h2
        rw [← hpx, act_mk, inv_inv, ← sb_phi] at h4
        exact h4
      refine ⟨⟨avg (W := W) p, avg_isInv p, avg_hom hp⟩, ?_⟩
      change mkL (avg (W := W) p) = x.1
      have h2 : avg (W := W) p = (Fintype.card W : ℂ)⁻¹ • ∑ w : W, sb w p := by rw [avg_apply, smul_eq_C_mul]
      rw [h2, map_smul, map_sum, Finset.sum_congr rfl fun w _ => h1 w, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hN, one_smul]
      exact hpx
  have r2 : finrank ℂ (LinearMap.range L) = invDim hT ⊤ e := by
    rw [r1]; exact Submodule.finrank_map_subtype_eq _ _
  have r3 : finrank ℂ (LinearMap.ker L) = finrank ℂ ↥(J (InvS W) (con f T) n ⊓ H n e) := by
    have h1 : LinearMap.ker L = (J (InvS W) (con f T) n ⊓ H n e).comap (InvS W ⊓ H n e).subtype := by
      ext a
      rw [LinearMap.mem_ker, Submodule.mem_comap]
      change Ideal.Quotient.mk (idl T) a.1 = 0 ↔ _
      rw [Ideal.Quotient.eq_zero_iff_mem, inv_ideal S hD hT a.2.1]
      exact ⟨fun h => ⟨h, a.2.2⟩, fun h => h.1⟩
    rw [h1]
    exact (Submodule.comapSubtypeEquivOfLe (inf_le_inf_right _ (HS.J_le_A rey (hsop_con S hD hT) n))).finrank_eq
  have r4 := LinearMap.finrank_range_add_finrank_ker L
  omega

/-- **Solomon's formula at `t = -q^D`**, for a system of degree `D`: `(1/|W|) ∑_w det(1 - q^D w)/det(1 - q w) = ∏_i (1 - q^(D + d_i - 1))/(1 - q^(d_i))` -/
theorem PK_top [Fintype W] [Fintype (⊤ : Subgroup W)] (S : Setting W f d θ ds last h) (hD : 1 ≤ D) (hT : IsSys W D T) :
    PK (⊤ : Subgroup W) D * ∏ i, (1 - RatFunc.X ^ d i) = ∏ i, (1 - RatFunc.X ^ (D + (d i - 1))) := by
  have h1 := (PK_poly (⊤ : Subgroup W) hD hT).2
  set Q : Polynomial ℕ := ∑ e ∈ Finset.range (n * (D - 1) + 1), (invDim hT ⊤ e : Polynomial ℕ) * Polynomial.X ^ e with hQ
  have hc : ∀ e, Q.coeff e = invDim hT ⊤ e := fun e => by
    rw [hQ, Polynomial.finsetSum_coeff]
    have h2 : ∀ a, ((invDim hT ⊤ a : Polynomial ℕ) * Polynomial.X ^ a).coeff e = if e = a then invDim hT ⊤ a else 0 := fun a => by
      rw [← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]; rfl
    rw [Finset.sum_congr rfl fun a _ => h2 a, Finset.sum_ite_eq]
    split_ifs with h3
    · rfl
    · have h4 := piece_zero hD hT (e := e) (by simpa using h3)
      have h5 : Subsingleton (piece (idl T) e) := by rw [h4]; infer_instance
      rw [invDim]; exact finrank_zero_of_subsingleton.symm
  have hP : ((Q.map (Nat.castRingHom ℤ) : Polynomial ℤ) : PowerSeries ℤ) = HS.HH (InvS W) (con f T) n := by
    ext e
    rw [Polynomial.coeff_coe, HS.HH, PowerSeries.coeff_mk, count S hD hT e, Polynomial.coeff_map, hc]
    push_cast; simp
  have hE : ∀ u : Fin n → ℕ, ((∏ i, (1 - Polynomial.X ^ u i) : Polynomial ℤ) : PowerSeries ℤ) = ∏ i, (1 - PowerSeries.X ^ u i) := fun u => by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_sub, map_one, map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  have h2 : Q.map (Nat.castRingHom ℤ) * ∏ i, (1 - Polynomial.X ^ d i) = ∏ i, (1 - Polynomial.X ^ (D + (d i - 1))) := by
    refine Polynomial.coe_injective ℤ ?_
    rw [Polynomial.coe_mul, hP, hE, hE]
    exact HH_hsop S (hsop_con S hD hT)
  have h3 := congrArg (fun p : Polynomial ℤ => algebraMap (Polynomial ℂ) (RatFunc ℂ) (p.map (Int.castRingHom ℂ))) h2
  simp only [Polynomial.map_mul, Polynomial.map_map, map_mul, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X, map_prod, map_sub, map_one, map_pow, RatFunc.algebraMap_X] at h3
  rw [show (Int.castRingHom ℂ).comp (Nat.castRingHom ℤ) = Nat.castRingHom ℂ from Subsingleton.elim _ _, h1] at h3
  exact h3

/-! ## All values of the second variable -/
theorem X_pow_ne {e : ℕ} (he : 1 ≤ e) : (1 : RatFunc ℂ) - RatFunc.X ^ e ≠ 0 := fun h0 => by
  have h3 : algebraMap (Polynomial ℂ) (RatFunc ℂ) (1 - Polynomial.X ^ e) = 0 := by rw [map_sub, map_one, map_pow, RatFunc.algebraMap_X, h0]
  have h4 := (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ))).1 h3
  have := congrArg (Polynomial.eval 0) h4
  simp [show e ≠ 0 by omega] at this

theorem X_pow_inj {a b : ℕ} (hab : (RatFunc.X : RatFunc ℂ) ^ a = RatFunc.X ^ b) : a = b := by
  rw [← RatFunc.algebraMap_X, ← map_pow, ← map_pow] at hab
  have h1 := congrArg Polynomial.natDegree (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ) hab)
  rwa [Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow] at h1

theorem eval_det {K : Type} [Field K] (A : Matrix (Fin n) (Fin n) K) (t : K) :
    (det (1 + (Polynomial.X : Polynomial K) • A.map Polynomial.C)).eval t = det (1 + t • A) := by
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp; exact mul_comm _ _
  · simp [hij]; exact mul_comm _ _

/-- **Solomon's formula** [Solomon 1963, (5)] for a finite irreducible complex reflection group with the condition (D): for the degrees `d_1, .., d_n` of `W` and every `t`,
`(1/|W|) ∑_w det(1 + t w)/det(1 - q w) = ∏_i (1 + t q^(d_i - 1))/(1 - q^(d_i))`. -/
theorem solomon_formula [Fintype W] (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {d : Fin n → ℕ} (hd : IsDegrees W d) : SolomonFormula W d := by
  classical
  obtain ⟨f, d0, θ, ds, last, S⟩ := StrongParking.GapSieve.setting_ex hW hD
  obtain ⟨σ, hσ⟩ := degrees_perm hW ⟨f, S.inv⟩ hd
  have hd0 : ∀ i, 1 ≤ d0 i := (inv_facts S).2.2.2
  have hh := S.h_pos
  -- the systems of the degrees `(m + 1) h + 1`
  have hsys : ∀ m : ℕ, ∃ T, IsSys W ((m + 1) * h + 1) T := fun m => by
    have h1 := Complex.isPrimitiveRoot_exp ((m + 1) * h) (by positivity)
    have h2 : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / ((m + 1) * h : ℕ)) ^ (m + 1))⁻¹ h := (h1.pow (by positivity) rfl).inv
    obtain ⟨c, hc⟩ := exists_regular hW.toIsFinIrr hD h2
    obtain ⟨-, ⟨T, hT, -⟩, -⟩ := theorem_main hW hD m h1 ((hasReg_iff S _ c).2 hc)
    exact ⟨T, hT⟩
  let M : W → Matrix (Fin n) (Fin n) (RatFunc ℂ) := fun w => (mat w).map (algebraMap ℂ (RatFunc ℂ))
  let P : Polynomial (RatFunc ℂ) := Polynomial.C (1 / (Nat.card W : RatFunc ℂ)) *
    ∑ w : W, det (1 + (Polynomial.X : Polynomial (RatFunc ℂ)) • (M w).map Polynomial.C) * Polynomial.C (det (1 - (RatFunc.X : RatFunc ℂ) • M w))⁻¹
  let R : Polynomial (RatFunc ℂ) := ∏ i, (1 + Polynomial.X * Polynomial.C (RatFunc.X ^ (d0 i - 1))) * Polynomial.C (1 - RatFunc.X ^ d0 i)⁻¹
  have hP : ∀ t, P.eval t = 1 / (Nat.card W : RatFunc ℂ) * ∑ w : W, det (1 + t • M w) / det (1 - (RatFunc.X : RatFunc ℂ) • M w) := fun t => by
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
    congr 1
    exact Finset.sum_congr rfl fun w _ => by rw [Polynomial.eval_mul, Polynomial.eval_C, eval_det, div_eq_mul_inv]
  have hR : ∀ t, R.eval t = ∏ i, (1 + t * RatFunc.X ^ (d0 i - 1)) / (1 - RatFunc.X ^ d0 i) := fun t => by
    rw [Polynomial.eval_prod]
    exact Finset.prod_congr rfl fun i _ => by simp [div_eq_mul_inv]
  have hPR : P = R := by
    refine Polynomial.eq_of_infinite_eval_eq P R (Set.infinite_of_injective_forall_mem (f := fun m : ℕ => -(RatFunc.X : RatFunc ℂ) ^ ((m + 1) * h + 1)) (fun a b hab => ?_) fun m => ?_)
    · have h1 := X_pow_inj (neg_injective hab)
      have h2 : (a + 1) * h = (b + 1) * h := by omega
      have := Nat.eq_of_mul_eq_mul_right hh h2
      omega
    · obtain ⟨T, hT⟩ := hsys m
      have h1 := PK_top S (by omega) hT
      rw [Set.mem_setOf_eq, hP, hR]
      have h2 : ∏ i, (1 - (RatFunc.X : RatFunc ℂ) ^ d0 i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => X_pow_ne (hd0 i)
      rw [Finset.prod_div_distrib, eq_div_iff h2]
      refine Eq.trans ?_ (h1.trans (Finset.prod_congr rfl fun i _ => ?_))
      · rw [PK, Subgroup.card_top, ← (Subgroup.topEquiv (G := W)).symm.sum_comp]
        congr 2
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [dt_ratFunc, dt_ratFunc, pow_one, neg_smul, ← sub_eq_add_neg]; rfl
      · rw [neg_mul, ← sub_eq_add_neg, ← pow_add]
  intro t
  have h1 := congrArg (Polynomial.eval t) hPR
  rw [hP, hR] at h1
  refine h1.trans ?_
  simp only [hσ]
  exact (Equiv.prod_comp σ fun i => (1 + t * (RatFunc.X : RatFunc ℂ) ^ (d0 i - 1)) / (1 - RatFunc.X ^ d0 i)).symm

/-- **Remark 11.6, the case `K = W`, without a hypothesis.** `𝒫_W(q) = Cat^(k)(q)`, and then (2) of `remark_11_5` gives the count of the fixed points of the rotation on `NC^(k)(c)`. -/
theorem remark_11_6_top [Fintype W] [Fintype (⊤ : Subgroup W)] (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {d : Fin n → ℕ} (hd : IsDegrees W d)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ h) {c : W} (hc : Printed.HasReg W ζ⁻¹ c) (m : ℕ) :
    ∃ P : Polynomial ℕ, algebraMap (Polynomial ℂ) (RatFunc ℂ) (P.map (Nat.castRingHom ℂ)) = PK (⊤ : Subgroup W) ((m + 1) * h + 1) ∧ ComplexParking.Sieve.IsCat d h (m + 1) P ∧
      ∀ (ω : ℂ), IsPrimitiveRoot ω ((m + 1) * h) → ∀ j : ℕ,
        ({v | v ∈ ComplexParking.Sieve.NC c (m + 1) ∧ (ComplexParking.Sieve.rotG c ^ j) v = v}.ncard : ℂ) = P.eval₂ (Nat.castRingHom ℂ) (ω ^ j) :=
  remark_11_5_solomon hW hD hd (solomon_formula hW hD hd) hζ hc m

end StrongParking.Solomon
