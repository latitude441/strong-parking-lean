/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.TextChangeInvariants

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Paper: "The Strong Parking Conjecture for reflection groups".

=== PRINTED TEXT
* Section 13.1 (factorizations) :
Then $s_l\,s_{l-1} = c$ for every $l$. So the reduced factorizations of $c$ are the $m$ pairs $(s_l, s_{l-1})$.
* text after Proposition 13.1 (first_components, sign_rule, sign_rule_data) :
For $k = 1$ and $k = 2$ the first components are
\[ z^{m+1} + 3zw^m \qquad\text{and}\qquad z^{2m+1} + 10z^{m+1}w^m + 5zw^{2m} . \]
The sign of the invariant $-(z^m+w^m)$ is a choice. With the invariant $z^m+w^m$ the map $\sys$ is multiplied by $(-1)^k$
* text after Proposition 13.3 (case_C_two) :
For $n = 2$ the group $G(m,m,2)$ is $I_2(m)$ in the coordinates of Section 13.1, and (C) and Proposition 13.1 give the same map.

=== HAND PROOF
factorizations. s_l s_(l-1) = c is a product of matrices. c has no eigenvalue 1, so l(c) = rk(1-c) = 2. The reflections of I_2(m) are the s_l. If s_l s_j = c, then s_j = s_l^(-1) c = s_(l-1). s_l depends only on l modulo m and different classes give different s_l, so there are m pairs.
first_components. Put k = 1 and k = 2 in the formula of Proposition 13.1; C(3,2) = 3, C(5,2) = 10, C(5,4) = 5.
sign_rule. change_invariants with f'_1 = f_1 and f'_2 = -f_2, so l = -1. sign_rule_data gives such a setting.
case_C_two. An element of G(m,m,2) is a permutation matrix times diag(a, b) with a^m = b^m = 1 and ab = 1. These are the rotations and the s_l. The invariants of (C) are x_1 x_2 and the coefficient -(x_1^m + x_2^m) of z in (z - x_1^m)(z - x_2^m). So change_invariants applies with l = 1.

=== STATEMENTS
* factorizations: for m >= 3, s_l s_(l-1) = c for all l, l(c) = 2, the set of all lists of reflections of the length l(c) with the product c is the set of the lists [s_l, s_(l-1)], l in Z/m, s_l = s_l' if and only if l = l' in Z/m, and this set has m elements.
* first_components: the printed polynomials for k = 1 and k = 2, for all (z, w).
* sign_rule: for every setting with the invariants zw and z^m + w^m, h' = m and Theta' = (-1)^k Theta. sign_rule_data: such a setting and pencil exist.
* case_C_two: G(m,m,2) and I_2(m) are the same subgroup of GL_2(C), and for each setting with the invariants of (C), h = m and the map Theta is the map of Proposition 13.1, for all k and x.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed sentence.
* factorizations : SAME. The sentence that (1,0) lies on no mirror is not stated here; it is TextClaims.vector_regular in TextRotationMaps.
* first_components : SAME.
* sign_rule : SAME.
* sign_rule_data : SAME; an auxiliary statement: it says that sign_rule is not empty.
* case_C_two : SAME.
-/

set_option autoImplicit false
set_option linter.all false

namespace StrongParking.TextClaims

open MvPolynomial Module Matrix
open ComplexParking ComplexParking.Printed ComplexParking.PLP8
open NCL NCL.CRG NCL.CRG.Rp ComplexParking.WellGen

variable {m : ℕ}

/-- **After Proposition 13.1**: the first components for `k = 1` and `k = 2`. -/
theorem first_components (hm : 3 ≤ m) {M0 M1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℂ)} (hM : IsPencil (fD m) (θD m) 1 M0 M1) (z w : ℂ) :
    Theta (fD m) (θD m) 1 m M0 M1 1 ![z, w] 0 = z ^ (m + 1) + 3 * z * w ^ m ∧
    Theta (fD m) (θD m) 1 m M0 M1 2 ![z, w] 0 = z ^ (2 * m + 1) + 10 * z ^ (m + 1) * w ^ m + 5 * z * w ^ (2 * m) := by
  rw [StrongParking.proposition_dihedral hm hM 1 z w, StrongParking.proposition_dihedral hm hM 2 z w]
  have e1 : (3 : ℕ).choose 2 = 3 := by decide
  have e2 : (5 : ℕ).choose 2 = 10 := by decide
  have e3 : (5 : ℕ).choose 4 = 5 := by decide
  constructor
  · simp [Finset.sum_range_succ, e1]
  · simp [Finset.sum_range_succ, e2, e3, mul_comm m 2]

/-- the factor `λ` for two systems of basic invariants of `I_2(m)` whose second members are `-(z^m + w^m)` and `-l (z^m + w^m)` -/
theorem factor_dihedral (hm : 3 ≤ m) {M0 M1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℂ)} (hM : IsPencil (fD m) (θD m) 1 M0 M1)
    {f' : Fin 2 → MvPolynomial (Fin 2) ℂ} {d' : Fin 2 → ℕ} {θ' : Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℂ} {ds' : Fin 2 → ℕ} {last' : Fin 2} {h' : ℕ} {M0' M1' : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℂ)}
    (S' : Setting (Dih m) f' d' θ' ds' last' h') (hM' : IsPencil f' θ' last' M0' M1') (l : ℂ) (hf : ∀ x, eval x (f' last') = -(l * (x 0 ^ m + x 1 ^ m))) (k : ℕ) (x : Fin 2 → ℂ) :
    last' = 1 ∧ h' = m ∧ Theta f' θ' last' h' M0' M1' k x = l ^ k • Theta (fD m) (θD m) 1 m M0 M1 k x := by
  obtain ⟨rfl, rfl, p, a, -, hp, -, h2, -, h3⟩ := change_invariants (dih_setting hm) hM S' hM'
  refine ⟨rfl, rfl, ?_⟩
  have hm0 : h' ≠ 0 := by omega
  have e : ∀ x, eval x (f' 1) = a * -(x 0 ^ h' + x 1 ^ h') + eval (Pm (fD h') x) (p 1) := fun x => by
    rw [h2, map_add, map_mul, eval_C, NCL.eval_aeval]; simp [fD, Pm]; rfl
  have hP : ∀ s : Fin 2 → ℂ, s 0 = 0 → eval s (p 1) = eval 0 (p 1) := fun s hs => by
    have := hp 1 0 (s 1)
    rw [← this]; congr 2; funext i; fin_cases i <;> simp [en, hs]
  have e0 := e ![0, 0]
  have e1 := e ![1, 0]
  rw [hf, hP _ (by simp [Pm, fD])] at e0 e1
  simp [hm0] at e0 e1
  have : a = l := by rw [← e0] at e1; simpa using e1.symm
  rw [h3, this]

/-- **After Proposition 13.1**: with the invariant `z^m + w^m` in the place of `-(z^m + w^m)` the map is multiplied by `(-1)^k`. -/
theorem sign_rule (hm : 3 ≤ m) {M0 M1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℂ)} (hM : IsPencil (fD m) (θD m) 1 M0 M1)
    {d' : Fin 2 → ℕ} {θ' : Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℂ} {ds' : Fin 2 → ℕ} {h' : ℕ} {M0' M1' : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℂ)}
    (S' : Setting (Dih m) ![X 0 * X 1, X 0 ^ m + X 1 ^ m] d' θ' ds' 1 h') (hM' : IsPencil ![X 0 * X 1, X 0 ^ m + X 1 ^ m] θ' 1 M0' M1') (k : ℕ) (x : Fin 2 → ℂ) :
    h' = m ∧ Theta ![X 0 * X 1, X 0 ^ m + X 1 ^ m] θ' 1 h' M0' M1' k x = (-1 : ℂ) ^ k • Theta (fD m) (θD m) 1 m M0 M1 k x :=
  (factor_dihedral hm hM S' hM' (-1) (fun x => by simp) k x).2

/-- the data of `sign_rule` exist -/
theorem sign_rule_data (hm : 3 ≤ m) : ∃ d' θ' ds' M0' M1', Setting (Dih m) ![X 0 * X 1, X 0 ^ m + X 1 ^ m] d' θ' ds' 1 m ∧ IsPencil ![X 0 * X 1, X 0 ^ m + X 1 ^ m] θ' 1 M0' M1' := by
  have S := dih_setting hm
  have hf : BasicInv (Dih m) ![X 0 * X 1, X 0 ^ m + X 1 ^ m] ![2, m] := by
    refine ⟨fun i => ?_, fun i w x => ?_, fun p hp => ?_⟩
    · fin_cases i
      · exact S.inv.hom 0
      · have := (S.inv.hom 1).neg; simpa [fD] using this
    · fin_cases i
      · exact S.inv.inv 0 w x
      · have := congrArg Neg.neg (S.inv.inv 1 w x); simpa [fD] using this
    · obtain ⟨q, hq⟩ := S.inv.gen p hp
      refine ⟨aeval ![X 0, -X 1] q, pext fun x => ?_⟩
      rw [hq, NCL.eval_aeval, NCL.eval_aeval, NCL.eval_aeval]
      congr 2; funext i; fin_cases i <;> simp [fD]
  have hd : IsDuality (Dih m) m := S.isDual
  have hθ : BasicFields (Dih m) ![X 0 * X 1, X 0 ^ m + X 1 ^ m] (θD m) ![m - 2, 0] := by
    refine ⟨S.fields.hom, S.fields.equiv, fun F hF => ?_⟩
    obtain ⟨a, ha⟩ := S.fields.gen F hF
    refine ⟨fun j => aeval ![X 0, -X 1] (a j), fun s => ?_⟩
    rw [ha s]
    refine Finset.sum_congr rfl fun j _ => congrArg (· * θD m j s) (pext fun x => ?_)
    rw [NCL.eval_aeval, NCL.eval_aeval, NCL.eval_aeval]
    congr 2; funext i; fin_cases i <;> simp [fD]
  have S' : Setting (Dih m) ![X 0 * X 1, X 0 ^ m + X 1 ^ m] ![2, m] (θD m) ![m - 2, 0] 1 m := ⟨S.crg, hf, hθ, S.le_last, S.mono, S.top, S.dual⟩
  obtain ⟨M, hM, -⟩ := pencil_exists S'
  exact ⟨_, _, _, M.1, M.2, S', hM⟩

theorem refl_iff (hm : 3 ≤ m) (g : Dih m) : IsRefl g ↔ ∃ l : ℤ, g = sD m l := by
  constructor
  · intro hg
    rcases el_cases hm g with ⟨a, b, hab, h⟩ | h
    · by_cases h1 : g = 1
      · rw [h1, IsRefl, rank_one] at hg; omega
      · rw [IsRefl, rank_rot hab h h1] at hg; omega
    · exact h
  · rintro ⟨l, rfl⟩; exact rank_s l

/-- **Section 13.1**: `s_l s_(l-1) = c` for each `l`, and the reduced factorizations of `c` are the `m` pairs `(s_l, s_(l-1))`, `l ∈ ℤ/m`. -/
theorem factorizations (hm : 3 ≤ m) :
    (∀ l : ℤ, sD m l * sD m (l - 1) = cD m) ∧ rlen (cD m) = 2 ∧
    {L : List (Dih m) | (∀ r ∈ L, IsRefl r) ∧ L.prod = cD m ∧ (L.length : ℕ∞) = rlen (cD m)} = Set.range (fun l : ZMod m => [sD m (l.val : ℤ), sD m ((l.val : ℤ) - 1)]) ∧
    (∀ l l' : ℤ, sD m l = sD m l' ↔ (l : ZMod m) = l') ∧
    {L : List (Dih m) | (∀ r ∈ L, IsRefl r) ∧ L.prod = cD m ∧ (L.length : ℕ∞) = rlen (cD m)}.ncard = m := by
  haveI : NeZero m := ⟨by omega⟩
  have hlen : rlen (cD m) = 2 := by
    obtain ⟨hω, hreg⟩ := c_reg' hm 0
    exact (StrongParking.theorem_main (dih_crg hm) (dih_setting hm).isDual 0 hω hreg).1.1
  have hz := Complex.isPrimitiveRoot_exp m (by omega)
  have hs : ∀ l l' : ℤ, sD m l = sD m l' ↔ (l : ZMod m) = l' := fun l l' => by
    rw [sD_eq_iff, ZMod.intCast_eq_intCast_iff_dvd_sub, ← hz.zpow_eq_one_iff_dvd]
    change _ ↔ ze m ^ (l' - l) = 1
    rw [zpow_sub₀ (ze_ne m), div_eq_one_iff_eq (zpow_ne_zero _ (ze_ne m))]; exact eq_comm
  have hval : ∀ l : ℤ, sD m (((l : ZMod m).val : ℕ) : ℤ) = sD m l := fun l => by rw [hs]; simp
  have hset : {L : List (Dih m) | (∀ r ∈ L, IsRefl r) ∧ L.prod = cD m ∧ (L.length : ℕ∞) = rlen (cD m)} = Set.range (fun l : ZMod m => [sD m (l.val : ℤ), sD m ((l.val : ℤ) - 1)]) := by
    ext L
    constructor
    · rintro ⟨h1, h2, h3⟩
      rw [hlen] at h3
      have h4 : L.length = 2 := by exact_mod_cast h3
      obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp h4
      obtain ⟨l, rfl⟩ := (refl_iff hm a).mp (h1 a (by simp))
      refine ⟨(l : ZMod m), ?_⟩
      have h5 : sD m l * b = cD m := by simpa using h2
      have h6 : b = sD m (l - 1) := mul_left_cancel (h5.trans (ss l).symm)
      have h7 : sD m ((((l : ZMod m).val : ℕ) : ℤ) - 1) = sD m (l - 1) := by rw [hs]; simp
      change [_, _] = _
      rw [hval, h7, h6]
    · rintro ⟨l, rfl⟩
      refine ⟨fun r hr => ?_, by simpa using ss _, by rw [hlen]; rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (refl_iff hm _).mpr ⟨_, rfl⟩
      · exact (refl_iff hm _).mpr ⟨_, rfl⟩
  refine ⟨ss, hlen, hset, hs, ?_⟩
  rw [hset, ← Set.image_univ, Set.ncard_image_of_injective, Set.ncard_univ, Nat.card_zmod]
  intro l l' H
  have h1 : sD m (l.val : ℤ) = sD m (l'.val : ℤ) := (List.cons.inj H).1
  rw [hs] at h1; simpa using h1

/-- `G(m, m, 2)` is `I_2(m)` in the coordinates of Section 13.1 -/
theorem Wg_eq_Dih (m : ℕ) : Wg (n := 2) LinearMap.id m True = Dih m := by
  ext g
  constructor
  · rintro ⟨τ, z, hz, hp, h⟩
    have hp := hp trivial
    rw [Fin.prod_univ_two] at hp
    have hp' : (z 0 : ℂ) * z 1 = 1 := by have := congrArg Units.val hp; simpa using this
    have hz' : ∀ i, (z i : ℂ) ^ m = 1 := fun i => by have := congrArg Units.val (hz i); simpa using this
    have hcol : ∀ i j, (g : Matrix (Fin 2) (Fin 2) ℂ) i j = z i * (Pi.single j 1 : Fin 2 → ℂ) (τ⁻¹ i) := fun i j => by
      have := h (Pi.single j 1) i
      simpa using this
    have hτ : τ = 1 ∨ τ = Equiv.swap 0 1 := (by decide : ∀ τ : Equiv.Perm (Fin 2), τ = 1 ∨ τ = Equiv.swap 0 1) τ
    rcases hτ with rfl | rfl
    · exact ⟨z 0, z 1, hp', hz' 0, Or.inl (by ext i j; rw [hcol, inv_one, Equiv.Perm.one_apply]; fin_cases i <;> fin_cases j <;> simp)⟩
    · exact ⟨z 1, z 0, by rw [mul_comm]; exact hp', hz' 1, Or.inr (by ext i j; rw [hcol]; fin_cases i <;> fin_cases j <;> simp)⟩
  · rintro ⟨a, b, hab, ha, hg⟩
    have hb : b ^ m = 1 := by have := congrArg (· ^ m) hab; simpa [mul_pow, ha] using this
    let ua : ℂˣ := ⟨a, b, hab, by rw [mul_comm]; exact hab⟩
    let ub : ℂˣ := ⟨b, a, by rw [mul_comm]; exact hab, hab⟩
    have hua : ua ^ m = 1 := Units.ext (by simpa [ua] using ha)
    have hub : ub ^ m = 1 := Units.ext (by simpa [ub] using hb)
    have hu : ua * ub = 1 := Units.ext hab
    rcases hg with hg | hg
    · refine ⟨1, ![ua, ub], fun i => by fin_cases i; exacts [hua, hub], fun _ => by rw [Fin.prod_univ_two]; exact hu, fun x i => ?_⟩
      rw [v2 x, hg, mv2]; fin_cases i <;> simp [ua, ub]
    · refine ⟨Equiv.swap 0 1, ![ub, ua], fun i => by fin_cases i; exacts [hub, hua], fun _ => by rw [Fin.prod_univ_two, mul_comm]; exact hu, fun x i => ?_⟩
      rw [v2 x, hg, mv2]; fin_cases i <;> simp [ua, ub]

/-- **After Proposition 13.3**: for `n = 2` the map of case (C) is the map of Proposition 13.1. -/
theorem case_C_two (hm : 3 ≤ m) : Wg (n := 2) LinearMap.id m True = Dih m ∧
    ∀ f d θ ds last h (σ : Equiv.Perm (Fin 2)) M0 M1, Setting (Wg (n := 2) LinearMap.id m True) f d θ ds last h → (σ last : ℕ) = 1 →
      (∀ x j, eval x (f j) = if (σ j : ℕ) = 0 then ∏ i, x i else (∏ i, (Polynomial.X - Polynomial.C (x i ^ m))).coeff (σ j)) → IsPencil f θ last M0 M1 →
      ∀ N0 N1, IsPencil (fD m) (θD m) 1 N0 N1 → h = m ∧ ∀ k x, Theta f θ last h M0 M1 k x = Theta (fD m) (θD m) 1 m N0 N1 k x := by
  refine ⟨Wg_eq_Dih m, fun f d θ ds last h σ M0 M1 S hσ hf hM N0 N1 hN => ?_⟩
  rw [Wg_eq_Dih] at S
  have h1 : ∀ x, eval x (f last) = -((1 : ℂ) * (x 0 ^ m + x 1 ^ m)) := fun x => by
    rw [hf x last, if_neg (by omega), hσ, Fin.prod_univ_two]
    have : ((Polynomial.X - Polynomial.C (x 0 ^ m)) * (Polynomial.X - Polynomial.C (x 1 ^ m)) : Polynomial ℂ) =
        Polynomial.X ^ 2 - Polynomial.C (x 0 ^ m + x 1 ^ m) * Polynomial.X + Polynomial.C (x 0 ^ m * x 1 ^ m) := by
      rw [Polynomial.C_add, Polynomial.C_mul]; ring
    rw [this]; generalize x 0 ^ m = a; generalize x 1 ^ m = b
    rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; simp
  refine ⟨(factor_dihedral hm hN S hM 1 h1 0 0).2.1, fun k x => ?_⟩
  rw [(factor_dihedral hm hN S hM 1 h1 k x).2.2, one_pow, one_smul]

end StrongParking.TextClaims
