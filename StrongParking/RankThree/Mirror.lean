/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.RankThree.Datum

/-! # Mirrors, intersection lines, and a mirror with a proper pencil -/

@[expose] public section

namespace StrongParking.RankThree

open MvPolynomial Matrix Module NCL NCL.CRG

variable {W : Type} [Group W] [Fintype W] (D : CDat (Fin 3) W)

theorem mem_Fx {y u : V3} : u ∈ D.Fx y ↔ ∀ w, D.act w y = y → D.act w u = u := Iff.rfl

theorem self_Fx (y : V3) : y ∈ D.Fx y := fun _ h => h

theorem Fx_le {y x : V3} (h : x ∈ D.Fx y) : D.Fx x ≤ D.Fx y := fun _ hu w hw => hu w (h w hw)

/-- the fixed space of `w` -/
noncomputable def fx (w : W) : Submodule ℂ V3 := LinearMap.ker (D.act w - LinearMap.id)

theorem mem_fx {w : W} {x : V3} : x ∈ fx D w ↔ D.act w x = x := by
  rw [fx, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

/-- a reflection -/
def Ref (r : W) : Prop := finrank ℂ (fx D r) = 2

theorem fin3 : finrank ℂ V3 = 3 := by simp

theorem im_sub {r : W} (hr : Ref D r) {M : Submodule ℂ V3} {x : V3} (hx : D.act r x ≠ x) (hM : x - D.act r x ∈ M) (y : V3) : y - D.act r y ∈ M := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (D.act r - LinearMap.id)
  have h2 : finrank ℂ (LinearMap.ker (D.act r - LinearMap.id)) = 2 := hr
  rw [h2, fin3] at h1
  have h3 : finrank ℂ (LinearMap.range (D.act r - LinearMap.id)) = 1 := by omega
  let v : LinearMap.range (D.act r - LinearMap.id) := ⟨_, LinearMap.mem_range_self _ x⟩
  have hv : v ≠ 0 := fun h => hx (sub_eq_zero.mp (congrArg Subtype.val h))
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp h3 ⟨_, LinearMap.mem_range_self _ y⟩
  have h4 : c • (D.act r x - x) = D.act r y - y := congrArg Subtype.val hc
  have h5 : y - D.act r y = c • (x - D.act r x) := by rw [← neg_sub, ← h4, ← smul_neg, neg_sub]
  rw [h5]; exact M.smul_mem _ hM

theorem conj_fx (k m : W) (x : V3) : x ∈ fx D (k * m * k⁻¹) ↔ D.act k⁻¹ x ∈ fx D m := by
  rw [mem_fx, mem_fx, D.act_mul, D.act_mul]
  constructor
  · intro h; have := congrArg (D.act k⁻¹) h; rwa [D.act_inv_act] at this
  · intro h; rw [h, D.act_act_inv]

theorem conj_ref {m : W} (k : W) (hm : Ref D m) : Ref D (k * m * k⁻¹) := by
  have : fx D (k * m * k⁻¹) = (fx D m).map (D.act k) := by
    ext x; rw [conj_fx, Submodule.mem_map]
    exact ⟨fun h => ⟨_, h, D.act_act_inv k x⟩, by rintro ⟨y, hy, rfl⟩; rwa [D.act_inv_act]⟩
  rw [Ref, this]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (D.act_injective k) _)).symm.trans hm

theorem span_pair_eq {H : Submodule ℂ V3} (hH : finrank ℂ H = 2) {p q : V3} (hp : p ∈ H) (hq : q ∈ H) (hpq : LinearIndependent ℂ ![p, q]) {M : Submodule ℂ V3}
    (hpM : p ∈ M) (hqM : q ∈ M) (hM : finrank ℂ M = 2) : M = H := by
  have h1 : finrank ℂ (Submodule.span ℂ (Set.range ![p, q])) = 2 := by rw [finrank_span_eq_card hpq]; simp
  have h2 : Submodule.span ℂ (Set.range ![p, q]) ≤ H := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption)
  have h3 : Submodule.span ℂ (Set.range ![p, q]) ≤ M := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption)
  rw [← Submodule.eq_of_le_of_finrank_eq h2 (by omega), ← Submodule.eq_of_le_of_finrank_eq h3 (by omega)]

section lines

variable {D} {H : Submodule ℂ V3} (hH : finrank ℂ H = 2)

/-- the reflections with a mirror `≠ H` through `p` -/
def KK (D : CDat (Fin 3) W) (H : Submodule ℂ V3) (p : V3) (r : W) : Prop := Ref D r ∧ fx D r ≠ H ∧ D.act r p = p

include hH in
theorem not_both {p q : V3} (hp : p ∈ H) (hq : q ∈ H) (hpq : LinearIndependent ℂ ![p, q]) {r : W} (hr : Ref D r) (hr1 : fx D r ≠ H) (h1 : D.act r p = p) : D.act r q ≠ q :=
  fun h2 => hr1 (span_pair_eq hH hp hq hpq ((mem_fx D).mpr h1) ((mem_fx D).mpr h2) hr)

include hH in
theorem claimA {p q : V3} (hp : p ∈ H) (hq : q ∈ H) (hpq : LinearIndependent ℂ ![p, q])
    (hno : ∀ r, Ref D r → fx D r ≠ H → D.act r p = p ∨ D.act r q = q) {k m : W} (hk : KK D H p k) (hm : KK D H q m) (y : V3) : y - D.act k y ∈ fx D m := by
  obtain ⟨hk1, hk2, hk3⟩ := hk
  obtain ⟨hm1, hm2, hm3⟩ := hm
  have hkp : D.act k⁻¹ p = p := by conv_lhs => rw [← hk3]
                                   rw [D.act_inv_act]
  have hmp : D.act m p ≠ p := fun h => not_both hH hp hq hpq hm1 hm2 h hm3
  have h1 : p ∉ fx D (k * m * k⁻¹) := fun h => hmp ((mem_fx D).mp (by have := (conj_fx D k m p).mp h; rwa [hkp] at this))
  have h2 : D.act (k * m * k⁻¹) q = q := (hno _ (conj_ref D k hm1) fun h => h1 (h ▸ hp)).resolve_left fun h => h1 ((mem_fx D).mpr h)
  have h3 : D.act k⁻¹ q ∈ fx D m := (conj_fx D k m q).mp ((mem_fx D).mpr h2)
  refine im_sub D hk1 (x := D.act k⁻¹ q) ?_ ?_ y
  · rw [D.act_act_inv]; intro h
    have : D.act k q = q := by conv_lhs => rw [h]
                               rw [D.act_act_inv]
    exact not_both hH hp hq hpq hk1 hk2 hk3 this
  · rw [D.act_act_inv]; exact Submodule.sub_mem _ h3 ((mem_fx D).mpr hm3)

include hH in
theorem uniq_case (hirr : ∀ U : Submodule ℂ V3, (∀ r, Ref D r → ∀ x ∈ U, D.act r x ∈ U) → U = ⊥ ∨ U = ⊤)
    {p q : V3} (hp : p ∈ H) (hq : q ∈ H) (hpq : LinearIndependent ℂ ![p, q])
    (hno : ∀ r, Ref D r → fx D r ≠ H → D.act r p = p ∨ D.act r q = q) {m : W} (hm : KK D H q m) (hu : ∀ m', KK D H q m' → fx D m' = fx D m) : False := by
  have hmp : D.act m p ≠ p := fun h => not_both hH hp hq hpq hm.1 hm.2.1 h hm.2.2
  have h1 := hirr (fx D m) fun r hr x hx => by
    by_cases hrH : fx D r = H
    · have hrp : D.act r⁻¹ p = p := by
        have : D.act r p = p := (mem_fx D).mp (hrH ▸ hp)
        conv_lhs => rw [← this]
        rw [D.act_inv_act]
      have hrq : D.act r⁻¹ q = q := by
        have : D.act r q = q := (mem_fx D).mp (hrH ▸ hq)
        conv_lhs => rw [← this]
        rw [D.act_inv_act]
      have h2 := hu (r * m * r⁻¹) ⟨conj_ref D r hm.1, fun h => hmp ((mem_fx D).mp (by
        have := (conj_fx D r m p).mp (h ▸ hp); rwa [hrp] at this)), (mem_fx D).mp ((conj_fx D r m q).mpr (by rw [hrq]; exact (mem_fx D).mpr hm.2.2))⟩
      rw [← h2, conj_fx, D.act_inv_act]; exact hx
    · rcases hno r hr hrH with h | h
      · have := claimA hH hp hq hpq hno ⟨hr, hrH, h⟩ hm x
        have h3 := Submodule.sub_mem _ hx this
        rwa [sub_sub_cancel] at h3
      · rw [← hu r ⟨hr, hrH, h⟩] at hx ⊢
        rw [(mem_fx D).mp hx]; exact hx
  have h2 : finrank ℂ (fx D m) = 2 := hm.1
  rcases h1 with h | h
  · rw [h, finrank_bot] at h2; omega
  · rw [h, finrank_top, fin3] at h2; omega

theorem span_ne {p : V3} (hp : p ≠ 0) : ¬ (Submodule.span ℂ {p} = ⊥ ∨ Submodule.span ℂ {p} = ⊤) := by
  have h := finrank_span_singleton (K := ℂ) hp
  rintro (h1 | h1)
  · rw [h1, finrank_bot] at h; omega
  · rw [h1, finrank_top, fin3] at h; omega

theorem span_case (hirr : ∀ U : Submodule ℂ V3, (∀ r, Ref D r → ∀ x ∈ U, D.act r x ∈ U) → U = ⊥ ∨ U = ⊤) {p : V3} (hp0 : p ≠ 0)
    (h : ∀ r, Ref D r → D.act r p ∈ Submodule.span ℂ {p}) : False := by
  refine span_ne hp0 (hirr _ fun r hr x hx => ?_)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [map_smul]; exact Submodule.smul_mem _ _ (h r hr)

include hH in
/-- **the third intersection line**: the intersection lines of `H` with the other mirrors are not contained in two lines -/
theorem third_line (hirr : ∀ U : Submodule ℂ V3, (∀ r, Ref D r → ∀ x ∈ U, D.act r x ∈ U) → U = ⊥ ∨ U = ⊤)
    {p q : V3} (hp : p ∈ H) (hq : q ∈ H) (hp0 : p ≠ 0) (hq0 : q ≠ 0) :
    ∃ r, Ref D r ∧ fx D r ≠ H ∧ ∃ x ∈ H, x ≠ 0 ∧ D.act r x = x ∧ x ∉ Submodule.span ℂ {p} ∧ x ∉ Submodule.span ℂ {q} := by
  by_contra hcon
  have hno : ∀ r, Ref D r → fx D r ≠ H → D.act r p = p ∨ D.act r q = q := by
    intro r hr hrH
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (fx D r) H
    have h2 : finrank ℂ (fx D r) = 2 := hr
    have h3 : finrank ℂ ((fx D r ⊔ H : Submodule ℂ V3)) ≤ 3 := (Submodule.finrank_le _).trans fin3.le
    have h4 : (fx D r ⊓ H) ≠ ⊥ := fun h => by rw [h, finrank_bot] at h1; omega
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp h4
    by_contra hpq; push Not at hpq
    refine hcon ⟨r, hr, hrH, x, hx.2, hx0, (mem_fx D).mp hx.1, fun h => ?_, fun h => ?_⟩
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp h
      have hc : c ≠ 0 := fun h => hx0 (by rw [h, zero_smul])
      have := (mem_fx D).mp hx.1; rw [map_smul] at this
      exact hpq.1 (smul_right_injective _ hc this)
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp h
      have hc : c ≠ 0 := fun h => hx0 (by rw [h, zero_smul])
      have := (mem_fx D).mp hx.1; rw [map_smul] at this
      exact hpq.2 (smul_right_injective _ hc this)
  have hfix : ∀ {x r}, x ∈ H → fx D r = H → D.act r x = x := fun hx h => (mem_fx D).mp (h ▸ hx)
  by_cases hpq : LinearIndependent ℂ ![p, q]
  · have hqp : LinearIndependent ℂ ![q, p] := LinearIndependent.pair_symm_iff.mp hpq
    have hno' : ∀ r, Ref D r → fx D r ≠ H → D.act r q = q ∨ D.act r p = p := fun r h1 h2 => (hno r h1 h2).symm
    by_cases h2 : ∃ m, KK D H q m
    · by_cases h1 : ∃ k, KK D H p k
      · obtain ⟨m, hm⟩ := h2
        obtain ⟨k, hk⟩ := h1
        by_cases hk' : ∀ k', KK D H p k' → fx D k' = fx D k
        · exact uniq_case hH hirr hq hp hqp hno' hk hk'
        · push Not at hk'
          obtain ⟨k', hk', hne⟩ := hk'
          have hinf : fx D k' ⊓ fx D k = Submodule.span ℂ {p} := by
            have e1 := Submodule.finrank_sup_add_finrank_inf_eq (fx D k') (fx D k)
            have e2 : finrank ℂ (fx D k') = 2 := hk'.1
            have e3 : finrank ℂ (fx D k) = 2 := hk.1
            have e4 : 2 < finrank ℂ ((fx D k' ⊔ fx D k : Submodule ℂ V3)) := by
              by_contra hlt
              have e5 := Submodule.eq_of_le_of_finrank_le (le_sup_left : fx D k' ≤ fx D k' ⊔ fx D k) (by omega)
              have e6 := Submodule.eq_of_le_of_finrank_le (le_sup_right : fx D k ≤ fx D k' ⊔ fx D k) (by omega)
              exact hne (e5.trans e6.symm)
            refine (Submodule.eq_of_le_of_finrank_le ?_ ?_).symm
            · rw [Submodule.span_singleton_le_iff_mem]; exact ⟨(mem_fx D).mpr hk'.2.2, (mem_fx D).mpr hk.2.2⟩
            · rw [finrank_span_singleton hp0]; omega
          refine span_case hirr hp0 fun r hr => ?_
          have hps := Submodule.mem_span_singleton_self (R := ℂ) p
          by_cases hrH : fx D r = H
          · rw [hfix hp hrH]; exact hps
          rcases hno r hr hrH with h | h
          · rw [h]; exact hps
          · have e1 := claimA hH hq hp hqp hno' ⟨hr, hrH, h⟩ hk p
            have e2 := claimA hH hq hp hqp hno' ⟨hr, hrH, h⟩ hk' p
            have e3 : p - D.act r p ∈ Submodule.span ℂ {p} := hinf ▸ ⟨e2, e1⟩
            have := Submodule.sub_mem _ hps e3
            rwa [sub_sub_cancel] at this
      · refine span_case hirr hq0 fun r hr => ?_
        have hps := Submodule.mem_span_singleton_self (R := ℂ) q
        by_cases hrH : fx D r = H
        · rw [hfix hq hrH]; exact hps
        · rw [(hno r hr hrH).resolve_left fun h => h1 ⟨r, hr, hrH, h⟩]; exact hps
    · refine span_case hirr hp0 fun r hr => ?_
      have hps := Submodule.mem_span_singleton_self (R := ℂ) p
      by_cases hrH : fx D r = H
      · rw [hfix hp hrH]; exact hps
      · rw [(hno r hr hrH).resolve_right fun h => h2 ⟨r, hr, hrH, h⟩]; exact hps
  · obtain ⟨c, hc⟩ : ∃ c : ℂ, c • p = q := by
      rw [LinearIndependent.pair_iff' hp0] at hpq; push Not at hpq; exact hpq
    have hc0 : c ≠ 0 := fun h => hq0 (by rw [← hc, h, zero_smul])
    refine span_case hirr hp0 fun r hr => ?_
    have hps := Submodule.mem_span_singleton_self (R := ℂ) p
    by_cases hrH : fx D r = H
    · rw [hfix hp hrH]; exact hps
    · rcases hno r hr hrH with h | h
      · rw [h]; exact hps
      · rw [← hc, map_smul] at h; rw [smul_right_injective _ hc0 h]; exact hps

end lines

/-- a mirror has a reflection -/
theorem mirror_ref {y : V3} (hy : finrank ℂ (D.Fx y) = 2) : ∃ r, Ref D r ∧ fx D r = D.Fx y := by
  have h1 : ∃ r, D.act r y = y ∧ fx D r ≠ ⊤ := by
    by_contra h; push Not at h
    have : D.Fx y = ⊤ := eq_top_iff.mpr fun u _ w hw => (mem_fx D).mp (by rw [h w hw]; trivial)
    rw [this, finrank_top, fin3] at hy; omega
  obtain ⟨r, hr, hr1⟩ := h1
  have h2 : D.Fx y ≤ fx D r := fun u hu => (mem_fx D).mpr (hu r hr)
  have h3 : finrank ℂ (fx D r) < 3 := by have := Submodule.finrank_lt (lt_top_iff_ne_top.mpr hr1).ne; rwa [fin3] at this
  have h4 : D.Fx y = fx D r := Submodule.eq_of_le_of_finrank_le h2 ((Nat.lt_succ_iff.mp h3).trans hy.ge)
  exact ⟨r, by rw [Ref, ← h4]; exact hy, h4.symm⟩

/-- there is a point with three different eigenvalues -/
theorem exists_three {i j : Fin 3} (hij : i ≠ j) (hi : i ≠ D.last) (hj : j ≠ D.last) :
    ∃ (z : V3) (s1 s2 s3 : ℂ), s1 ≠ s2 ∧ s1 ≠ s3 ∧ s2 ≠ s3 ∧ D.K z s1 ≠ ⊥ ∧ D.K z s2 ≠ ⊥ ∧ D.K z s3 ≠ ⊥ := by
  classical
  by_contra hcon
  have h1 : ∀ z : V3, ∃ (y : V3) (s : ℂ), D.P y = z - s • D.e ∧ finrank ℂ (D.Fx y) ≤ 1 := by
    intro z
    obtain ⟨b, s, hb⟩ := eigenbasis D z
    have hK : ∀ k, D.K z (s k) ≠ ⊥ := fun k h => b.ne_zero k (by
      have : b k ∈ D.K z (s k) := (D.mem_K).mpr (hb k)
      rwa [h, Submodule.mem_bot] at this)
    obtain ⟨k, l, hkl, hs⟩ : ∃ k l, k ≠ l ∧ s k = s l := by
      by_contra h; push Not at h
      exact hcon ⟨z, s 0, s 1, s 2, h _ _ (by decide), h _ _ (by decide), h _ _ (by decide), hK _, hK _, hK _⟩
    obtain ⟨y, hy⟩ := D.P_surj (z - s k • D.e)
    refine ⟨y, s k, hy, ?_⟩
    have h2 := D.K_finrank hy
    have h3 : 2 ≤ finrank ℂ (D.K z (s k)) := by
      let v : Fin 2 → D.K z (s k) := ![⟨b k, (D.mem_K).mpr (hb k)⟩, ⟨b l, (D.mem_K).mpr (by rw [hs]; exact hb l)⟩]
      have h4 : LinearIndependent ℂ v := by
        refine LinearIndependent.of_comp (D.K z (s k)).subtype ?_
        have h5 : (D.K z (s k)).subtype ∘ v = b ∘ ![k, l] := by funext i; fin_cases i <;> rfl
        rw [h5]
        refine b.linearIndependent.comp _ fun a a' h => ?_
        fin_cases a <;> fin_cases a' <;> simp_all
      simpa using h4.fintype_card_le_finrank
    rw [h2] at h3; simp at h3; omega
  choose y s hy hF using fun m : ℕ => h1 (Pi.single i 1 + Pi.single j (m : ℂ))
  obtain ⟨m, m', hmm, hst⟩ := Finite.exists_ne_map_eq_of_infinite fun m : ℕ => {w : W | D.act w (y m) = y m}
  have hc : ∀ m, eval (y m) (D.p i) = 1 ∧ eval (y m) (D.p j) = m := fun m => by
    have h2 := hy m
    constructor
    · refine (congrFun h2 i).trans ?_; simp [CDat.e, hij, hi]
    · refine (congrFun h2 j).trans ?_; simp [CDat.e, hij.symm, hj]
  have hy0 : ∀ m, y m ≠ 0 := fun m h => by
    have h2 := (hc m).1; rw [h] at h2
    have h3 := hsc (D.hom i) 0 (0 : V3)
    rw [smul_zero, h2, zero_pow (by have := D.d_ge i; omega), zero_mul] at h3; exact one_ne_zero h3
  have h3 : y m' ∈ D.Fx (y m) := fun w hw => by
    have : w ∈ {w : W | D.act w (y m') = y m'} := hst ▸ hw
    exact this
  have h4 : D.Fx (y m) = Submodule.span ℂ {y m} := by
    refine (Submodule.eq_of_le_of_finrank_le ?_ ?_).symm
    · rw [Submodule.span_singleton_le_iff_mem]; exact self_Fx D _
    · rw [finrank_span_singleton (hy0 m)]; exact hF m
  rw [h4] at h3
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp h3
  have h5 := hsc (D.hom i) t (y m)
  have h6 := hsc (D.hom j) t (y m)
  rw [ht, (hc m').1, (hc m).1, mul_one] at h5
  rw [ht, (hc m').2, (hc m).2] at h6
  have h7 : ‖t‖ = 1 := by
    have := congrArg norm h5; rw [norm_one, norm_pow] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg t) (by have := D.d_ge i; omega)).mp this.symm
  have h8 := congrArg norm h6
  rw [norm_mul, norm_pow, h7, one_pow, one_mul, Complex.norm_natCast, Complex.norm_natCast] at h8
  exact hmm (by exact_mod_cast h8.symm)

/-- **a mirror on which neither of the two fields is radial** -/
theorem good_mirror {i j : Fin 3} (hij : i ≠ j) (hi : i ≠ D.last) (hj : j ≠ D.last) :
    ∃ y, finrank ℂ (D.Fx y) = 2 ∧ (∀ c : ℂ, D.Tm y *ᵥ (Pi.single i 1 - c • D.e) ≠ 0) ∧ ∀ c : ℂ, D.Tm y *ᵥ (Pi.single j 1 - c • D.e) ≠ 0 := by
  classical
  obtain ⟨z, s1, s2, s3, h12, h13, h23, h1, h2, h3⟩ := exists_three D hij hi hj
  have hpos : ∀ s, D.K z s ≠ ⊥ → 1 ≤ finrank ℂ (D.K z s) := fun s hs => Nat.one_le_iff_ne_zero.mpr fun h => hs (Submodule.finrank_eq_zero.mp h)
  have hsum := D.K_sum_le z {s1, s2, s3}
  rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]), Finset.sum_singleton] at hsum
  have p1 := hpos _ h1; have p2 := hpos _ h2; have p3 := hpos _ h3
  have hc3 : Fintype.card (Fin 3) = 3 := rfl
  by_contra hcon
  push Not at hcon
  have hne : ∀ k, k ≠ D.last → ∀ c : ℂ, (Pi.single k 1 - c • D.e : V3) ≠ 0 := fun k hk c h => by
    have := congrFun h k; simp [CDat.e, hk] at this
  have key : ∀ s, finrank ℂ (D.K z s) = 1 → (∃ c : ℂ, (Pi.single i 1 - c • D.e : V3) ∈ D.K z s) ∨ ∃ c : ℂ, (Pi.single j 1 - c • D.e : V3) ∈ D.K z s := by
    intro s hs
    obtain ⟨y, hy⟩ := D.P_surj (z - s • D.e)
    have h4 := D.K_finrank hy
    have h5 : finrank ℂ (D.Fx y) = 2 := by
      have := Submodule.finrank_le (D.Fx y); rw [fin3] at this; omega
    by_cases h6 : ∀ c : ℂ, D.Tm y *ᵥ (Pi.single i 1 - c • D.e) ≠ 0
    · obtain ⟨c, hc⟩ := hcon y h5 h6
      exact Or.inr ⟨c, (D.K_ker hy _).mpr hc⟩
    · push Not at h6; obtain ⟨c, hc⟩ := h6
      exact Or.inl ⟨c, (D.K_ker hy _).mpr hc⟩
  have k1 := key s1 (by omega); have k2 := key s2 (by omega); have k3 := key s3 (by omega)
  rcases k1 with ⟨c1, k1⟩ | ⟨c1, k1⟩ <;> rcases k2 with ⟨c2, k2⟩ | ⟨c2, k2⟩ <;> rcases k3 with ⟨c3, k3⟩ | ⟨c3, k3⟩ <;>
    first
    | exact one_type D h12 h13 h23 h3 k1 k2 (hne _ hi _)
    | exact one_type D h12 h13 h23 h3 k1 k2 (hne _ hj _)
    | exact one_type D h13 h12 h23.symm h2 k1 k3 (hne _ hi _)
    | exact one_type D h13 h12 h23.symm h2 k1 k3 (hne _ hj _)
    | exact one_type D h23 h12.symm h13.symm h1 k2 k3 (hne _ hi _)
    | exact one_type D h23 h12.symm h13.symm h1 k2 k3 (hne _ hj _)

end StrongParking.RankThree
