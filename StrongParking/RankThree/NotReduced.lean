/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.RankThree.Assembly
public import StrongParking.Remarks.S12_7

/-! # Every irreducible reflection group of rank three with duality has a system of degree `h + 1` that is not reduced -/

@[expose] public section

namespace StrongParking.RankThree

open MvPolynomial Matrix Module NCL NCL.CRG

section datum

variable {W : Type} [Group W] [Fintype W] (D : CDat (Fin 3) W)

theorem zeros {i j : Fin 3} (hij : i ≠ j) (hi : i ≠ D.last) (hj : j ≠ D.last) {y : V3} (hy : finrank ℂ (D.Fx y) = 2) :
    (∃ x ∈ D.Fx y, eval x (D.p i) = 0 ∧ eval x (D.p j) ≠ 0) := by
  obtain ⟨p, hp, hp0, h⟩ := plane_zero' hy (by have := D.d_ge i; omega) (D.hom i)
  refine ⟨p, hp, h, fun h' => ?_⟩
  have e3 := Fx_le D hp
  rw [cz D hij hi hj hp0 h h', top_le_iff] at e3
  rw [e3, finrank_top, fin3] at hy; omega

theorem ne_zero_of (hirr : ∀ U : Submodule ℂ V3, (∀ r, Ref D r → ∀ x ∈ U, D.act r x ∈ U) → U = ⊥ ∨ U = ⊤) {y : V3} (hy : finrank ℂ (D.Fx y) = 2) : y ≠ 0 := fun h => by
  have h1 : ∀ r, Ref D r → ∀ x ∈ D.Fx y, D.act r x ∈ D.Fx y := fun r _ x hx => by
    rw [(mem_Fx D).mp hx r (by rw [h, map_zero])]; exact hx
  rcases hirr _ h1 with h2 | h2
  · rw [h2, finrank_bot] at hy; omega
  · rw [h2, finrank_top, fin3] at hy; omega

/-- the field `k` is radial at the points `≠ 0` of `V` -/
def radF (k : Fin 3) (V : Submodule ℂ V3) : Prop := ∀ x ∈ V, x ≠ 0 → ∃ s : ℂ, D.Tm x *ᵥ Pi.single k 1 = s • x

theorem radF_of {k : Fin 3} {V : Submodule ℂ V3} (hV : finrank ℂ V = 2) {Q : S3} {x0 : V3} (hx0 : x0 ∈ V) (hQ : eval x0 Q ≠ 0)
    (h : ∀ x ∈ V, ∃ s : ℂ, eval x Q • (D.Tm x *ᵥ Pi.single k 1) = s • x) : radF D k V := by
  have e : ∀ x, D.Tm x *ᵥ Pi.single k 1 = fun s => eval x (D.q k s) := fun x => by rw [mulVec_single_one]; rfl
  intro x hx hx1
  simp only [e] at h ⊢
  exact rad_div hV hx0 hQ h x hx hx1

theorem exists_T (hirr : ∀ U : Submodule ℂ V3, (∀ r, Ref D r → ∀ x ∈ U, D.act r x ∈ U) → U = ⊥ ∨ U = ⊤) :
    ∃ T : Fin 3 → S3, (∀ k, (T k).IsHomogeneous (D.h + 1)) ∧ (∀ w x, (fun s => eval (D.act w x) (T s)) = D.act w fun s => eval x (T s)) ∧
      (∀ x, (fun k => eval x (T k)) = 0 → x = 0) ∧ ∃ p : V3, p ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ (∀ k, eval p (T k) = s * p k) ∧
        ∃ u : V3, u ≠ 0 ∧ (Matrix.of fun i j => eval p (pderiv j (T i))) *ᵥ u = s • u := by
  classical
  obtain ⟨i, j, hij, hi, hj, hle⟩ : ∃ i j, i ≠ j ∧ i ≠ D.last ∧ j ≠ D.last ∧ D.d i ≤ D.d j := by
    obtain ⟨a, b, h1, h2, h3⟩ : ∃ a b : Fin 3, a ≠ b ∧ a ≠ D.last ∧ b ≠ D.last := (by decide : ∀ l : Fin 3, ∃ a b : Fin 3, a ≠ b ∧ a ≠ l ∧ b ≠ l) D.last
    rcases le_total (D.d a) (D.d b) with h | h
    · exact ⟨a, b, h1, h2, h3, h⟩
    · exact ⟨b, a, h1.symm, h3, h2, h⟩
  obtain ⟨y, hy, hyi, hyj⟩ := good_mirror D hij hi hj
  have hy0 := ne_zero_of D hirr hy
  have nF : ∀ k, (∀ c : ℂ, D.Tm y *ᵥ (Pi.single k 1 - c • D.e) ≠ 0) → ¬ radF D k (D.Fx y) := fun k hk h => by
    obtain ⟨s, hs⟩ := h y (self_Fx D y) hy0
    exact hk s (by rw [mulVec_sub, mulVec_smul, D.Tm_e, hs, sub_self])
  have nFi := nF i hyi
  have nFj := nF j hyj
  have e01 : ∀ w0 m x, qv D i j w0 m 0 1 x = eval x (D.p j) • Pi.single j 1 := fun w0 m x => by simp [qv]
  have h01 : ∀ w0 m, ¬ ∀ x ∈ D.Fx y, ∃ s : ℂ, D.Tm x *ᵥ qv D i j w0 m 0 1 x = s • x := fun w0 m h => by
    obtain ⟨p, hp, -, hpj⟩ := zeros D hij hi hj hy
    exact nFj (radF_of D hy hp hpj fun x hx => by have := h x hx; rwa [e01, mulVec_smul] at this)
  by_cases hdvd : D.d i ∣ D.d j
  · obtain ⟨m, hm⟩ := hdvd
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h => by have := D.d_ge j; rw [h] at hm; omega
    let bad : Submodule ℂ V3 → Set ℂ := fun V => {w0 | finrank ℂ V = 2 ∧ ¬ radF D j V ∧ ∃ v : ℂ, ∀ x ∈ V, ∃ s : ℂ, D.Tm x *ᵥ qv D i j w0 m 1 v x = s • x}
    have hbad : ∀ V ∈ Set.range D.Fx, (bad V).Finite := by
      rintro _ ⟨y', rfl⟩
      refine Set.Subsingleton.finite fun w hw w' hw' => ?_
      obtain ⟨hV, hnr, v, hv⟩ := hw
      obtain ⟨-, -, v', hv'⟩ := hw'
      by_contra hne
      obtain ⟨p, hp, hpj, hpi⟩ := zeros D hij.symm hj hi hV
      refine hnr (radF_of D hV (Q := C (v - v') * D.p j + C (w - w') * D.p i ^ m) hp ?_ fun x hx => ?_)
      · rw [map_add, map_mul, map_mul, map_pow, hpj, mul_zero, zero_add, eval_C]
        exact mul_ne_zero (sub_ne_zero.mpr hne) (pow_ne_zero _ hpi)
      · obtain ⟨s, hs⟩ := hv x hx
        obtain ⟨s', hs'⟩ := hv' x hx
        refine ⟨s - s', ?_⟩
        rw [sub_smul, ← hs, ← hs', ← mulVec_sub, ← mulVec_smul]
        congr 1; funext k
        simp only [qv, map_add, map_mul, map_pow, eval_C, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hfin : (Set.range D.Fx).Finite := by
      refine Set.Finite.subset (Set.finite_range fun S : Set W => (⨅ w ∈ S, fx D w : Submodule ℂ V3)) ?_
      rintro _ ⟨y, rfl⟩
      refine ⟨{w | D.act w y = y}, ?_⟩
      ext u; simp only [Submodule.mem_iInf, mem_fx, mem_Fx]; rfl
    obtain ⟨w0, hw0⟩ := (hfin.biUnion hbad).infinite_compl.nonempty
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hw0
    refine pencil_system D hirr hij hi hj (w0 := w0) (m := m) hm1 (Or.inr hm.symm) ?_ hy (fun h => hw0 _ ⟨y, rfl⟩ ⟨hy, nFj, 0, h⟩) (h01 _ _)
    intro u v hu hv y' hy' hrad
    have h1 : ∀ x ∈ D.Fx y', ∃ s : ℂ, D.Tm x *ᵥ qv D i j w0 m 1 (v / u) x = s • x := fun x hx => by
      obtain ⟨s, hs⟩ := hrad x hx
      refine ⟨u⁻¹ * s, ?_⟩
      rw [← smul_smul, ← hs, ← mulVec_smul]; congr 1; funext k
      simp only [qv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp
    by_cases hr : radF D j (D.Fx y')
    · have hyy := ne_zero_of D hirr hy'
      obtain ⟨p, hp, -, hpi⟩ := zeros D hij.symm hj hi hy'
      have hri : radF D i (D.Fx y') := radF_of D hy' hp hpi fun x hx => by
        by_cases hx0 : x = 0
        · refine ⟨0, ?_⟩
          have := hsc (D.hom i) 0 (0 : V3)
          rw [smul_zero, zero_pow (by have := D.d_ge i; omega), zero_mul] at this
          rw [hx0, this, zero_smul, zero_smul]
        obtain ⟨s, hs⟩ := h1 x hx
        obtain ⟨s', hs'⟩ := hr x hx hx0
        refine ⟨s - (v / u * eval x (D.p j) + 1 * w0 * eval x (D.p i) ^ m) * s', ?_⟩
        rw [sub_smul, ← smul_smul, ← hs', ← hs, qv, mulVec_add, mulVec_smul, mulVec_smul, one_mul, add_sub_cancel_right]
      obtain ⟨s, hs⟩ := hri y' (self_Fx D y') hyy
      obtain ⟨s', hs'⟩ := hr y' (self_Fx D y') hyy
      have hk := D.finrank_ker_Tm y'
      rw [hy'] at hk
      let a : LinearMap.ker (D.Tm y').mulVecLin := ⟨Pi.single i 1 - s • D.e, by rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, mulVec_smul, D.Tm_e, hs, sub_self]⟩
      let b : LinearMap.ker (D.Tm y').mulVecLin := ⟨Pi.single j 1 - s' • D.e, by rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, mulVec_smul, D.Tm_e, hs', sub_self]⟩
      have ha : a ≠ 0 := fun h => by
        have := congrFun (congrArg Subtype.val h) i; simp [a, CDat.e, hi] at this
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' a ha).mp hk b
      have hc' : ∀ k, c * (Pi.single i 1 - s • D.e : V3) k = (Pi.single j 1 - s' • D.e : V3) k := fun k => congrFun (congrArg Subtype.val hc) k
      have e1 := hc' i; have e2 := hc' j
      simp [CDat.e, hi, hij] at e1
      simp [CDat.e, hj, hij.symm, e1] at e2
    · exact hw0 _ ⟨y', rfl⟩ ⟨hy', hr, v / u, h1⟩
  · have hlt : D.d i < D.d j := lt_of_le_of_ne hle fun h => hdvd (h ▸ dvd_rfl)
    have eq : ∀ u v x, qv D i j 0 1 u v x = pv D i j u v x := fun u v x => by simp [qv, pv]
    refine pencil_system D hirr hij hi hj (w0 := 0) (m := 1) le_rfl (Or.inl rfl) (fun u v hu hv y' hy' h => ?_) hy (fun h => ?_) (h01 _ _)
    · exact not_radial D hij hi hj hlt hdvd hy' hu hv (by simpa only [eq] using h)
    · obtain ⟨p, hp, -, hpi⟩ := zeros D hij.symm hj hi hy
      refine nFi (radF_of D hy hp hpi fun x hx => ?_)
      have := h x hx
      have e : qv D i j 0 1 1 0 x = eval x (D.p i) • Pi.single i 1 := by simp [qv]
      rwa [e, mulVec_smul] at this

end datum

open ComplexParking (mat IsRefl IsCRG IsFinIrr IsDuality)
open PARKDEGEN (EqMaps IsSystem RedSys)
open NONREAL (NotRed)

/-- **Rank three.** Let `W` be a finite irreducible group of complex `3 × 3` matrices that is generated by its reflections, with the duality
`d_i + d_i^* = h` of its degrees and codegrees. Then `W` has a system of degree `h + 1` that is not reduced. No list of groups is used. -/
theorem rank_three_notRed {W : Subgroup (GL (Fin 3) ℂ)} (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) : NotRed W (h + 1) := by
  classical
  have hF : IsFinIrr W := hW.toIsFinIrr
  have := hF.finite
  have := Fintype.ofFinite W
  have hh := ComplexParking.duality_pos hF hD
  obtain ⟨c, hc⟩ := ComplexParking.exists_regular hF hD (Complex.isPrimitiveRoot_exp h hh.ne')
  obtain ⟨D, rfl, -, hR⟩ := ComplexParking.exists_datum hF hD hc
  have hact : ∀ w x, D.act w x = mat w *ᵥ x := fun w x => by rw [D.act_apply, hR]
  have hRef : ∀ r : W, IsRefl r → Ref D r := fun r hr => by
    have h1 : fx D r = LinearMap.ker (1 - mat r).mulVecLin := by
      ext x; rw [mem_fx, hact, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero, eq_comm]
    have h2 := LinearMap.finrank_range_add_finrank_ker (1 - mat r).mulVecLin
    have h3 : finrank ℂ (LinearMap.range (1 - mat r).mulVecLin) = 1 := hr
    rw [h3, fin3] at h2
    rw [Ref, h1]; exact Nat.add_left_cancel (n := 1) h2
  have hirr : ∀ U : Submodule ℂ V3, (∀ r, Ref D r → ∀ x ∈ U, D.act r x ∈ U) → U = ⊥ ∨ U = ⊤ := fun U hU => by
    refine hF.irr U fun w => ?_
    have hw : w ∈ Subgroup.closure {r : W | IsRefl r} := by rw [hW.gen]; trivial
    have hinv : ∀ g : W, (∀ x ∈ U, D.act g x ∈ U) → ∀ x ∈ U, D.act g⁻¹ x ∈ U := fun g hg => by
      have h1 : U.map (D.act g) = U := Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.mpr hg)
        (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (D.act_injective g) U)).symm
      intro x hx
      rw [← h1] at hx
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
      rwa [D.act_inv_act]
    have h2 : ∀ x ∈ U, D.act w x ∈ U := by
      induction hw using Subgroup.closure_induction with
      | mem r hr => exact hU r (hRef r hr)
      | one => intro x hx; rwa [D.act_one]
      | mul a b _ _ ha hb => intro x hx; rw [D.act_mul]; exact ha _ (hb _ hx)
      | inv a _ ha => exact hinv a ha
    intro x hx; rw [← hact]; exact h2 x hx
  obtain ⟨T, hT, hTact, hT0, p, hp, s, hs, hs1, u, hu, hu1⟩ := exists_T D hirr
  have hmem : T ∈ EqMaps W (D.h + 1) := ⟨hT, fun w x => by
    have := hTact w x; rwa [hact, hact] at this⟩
  exact (StrongParking.Remark127.notRed_of_line (U := {u}) (τ := s) (by omega) ⟨hmem, fun x hx => hT0 x (funext hx)⟩ hs hp ⟨u, rfl, hu⟩ hs1
    (by rintro _ rfl; exact hu1)).2

end StrongParking.RankThree
