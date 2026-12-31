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

=== PRINTED TEXT
Corollary 7.4:
Let $\rho$ be as in Proposition 7.3, and let $\beta$ be as in its proof. Then
$$\mathcal E_\beta \cong \mathcal O \oplus \mathcal O(-1)^{\oplus(n-1)} .$$

=== HAND PROOF
E_beta splits into line bundles O(m_1), ..., O(m_n), and the degree is -(n-1). A constant combination of the frame vectors with m_i >= 0 is a global section. Its component along v is t^{1/h} p(1/t), and it is 0 if p(0) = 0 (Lemma 6.2(2)). So the number p(0) is an injective linear form on the global sections, and their space has dimension at most 1. So at most one m_i is 0 and none is positive. The sum is -(n-1), so exactly one m_i is 0 and the others are -1.

=== STATEMENTS
* splitting : in a Setting, let c in W and v satisfy c v = e(1/h)^{-1} v and pi(v) = e_n; let p : Y -> C without Z be a universal covering with the end j, delta_inf the loop at infinity, delta_z the loops at z in Z; let rho be a homomorphism from the deck group to W with rho(delta_inf) = c^{-1} and with the sum over Z of rank(1 - rho(delta_z)) equal to n. Let the columns of the invertible matrix Cc be eigenvectors of rho(delta_inf) with the eigenvalues e(b_k), let the sum of the b_k be alpha(rho(delta_inf)) - (n-1), let b_{k0} = 1/h, let b_k < 0 for k not k0, and let the column k0 of Cc be a multiple of v. Then there is a splitting (IsSplit) of the sheaf with the sections IsSec rho j Cc b into line bundles O(m_k) such that m is 0 for one index and -1 for all others.

Differences. (1) The dimension of H^0, which the printed proof uses, is not in Lean. (2) The numbers b are those of the proof of Proposition 7.3: 1/h for the eigenvector v and tau_i - 1 for the others; here they are described by their sum, their signs and the eigenvalues. (3) Z may be empty only if n = 0.

No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed statement.
* splitting : SAME. The hypotheses on b have only the numbers beta of the paper as a solution, up to the order of the columns.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace StrongParking.NewSplitting

open MvPolynomial Module Matrix Topology Filter
open scoped ComplexOrder OnePoint
open ComplexParking
open Printed
open NCL NCL.CRG NCL.CRG.Rp ComplexParking.WellGen
open NCL.CRG.CDat

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}
variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
variable {Z : Finset ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Bs Z} {j : ℂ → Y}

local notation "MM" => Matrix (Fin n) (Fin n) ℂ

/-- numbers `e_m ≥ 0`, at most one of them `0`, with the sum `n - 1` -/
theorem one_zero {e : Fin n → ℤ} (h0 : ∀ m, 0 ≤ e m) (h1 : ∀ a b, e a = 0 → e b = 0 → a = b) (hs : ∑ m, e m = n - 1) : ∃ k1, e k1 = 0 ∧ ∀ k, k ≠ k1 → e k = 1 := by
  classical
  obtain ⟨k1, hk⟩ : ∃ k1, e k1 = 0 := by
    by_contra hc
    push Not at hc
    have : ∑ _m : Fin n, (1 : ℤ) ≤ ∑ m, e m := Finset.sum_le_sum fun m _ => by have := h0 m; have := hc m; omega
    simp at this; omega
  have h2 : ∀ k ∈ Finset.univ.erase k1, (1 : ℤ) ≤ e k := fun k hk' => by
    have h3 : k ≠ k1 := Finset.ne_of_mem_erase hk'
    have h4 : e k ≠ 0 := fun h5 => h3 (h1 _ _ h5 hk)
    have := h0 k; omega
  have hn : 0 < n := (Nat.zero_le _).trans_lt k1.2
  have h5 : ∑ _k ∈ Finset.univ.erase k1, (1 : ℤ) = ∑ k ∈ Finset.univ.erase k1, e k := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_erase_eq_sub (Finset.mem_univ _), hs, hk]
    simp
  exact ⟨k1, hk, fun k hk' => ((Finset.sum_eq_sum_iff_of_le h2).mp h5 k (Finset.mem_erase.mpr ⟨hk', Finset.mem_univ _⟩)).symm⟩

theorem splitting (S : Setting W f d θ ds last h) {c : W} {v : Fin n → ℂ} (hcv : mat c *ᵥ v = (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ • v) (hv : Pm f v = en last)
    (H : IsUCov Z p) (hj : IsEnd p j) {δi : deck p} (hδi : IsDinf p j δi) {dz : ℂ → deck p} (hdz : ∀ z ∈ Z, IsLoop p z (dz z)) {ρ : deck p →* W} (hρ : ρ δi = c⁻¹)
    (hlen : ∑ z ∈ Z, (1 - mat (ρ (dz z))).rank = n)
    {Cc : MM} (hCc : IsUnit Cc.det) {b : Fin n → ℝ} (hsb : mat (ρ δi) * Cc = Cc * diagonal fun k => Complex.exp (2 * Real.pi * Complex.I * b k))
    (hb : ∑ k, b k = alph (mat (ρ δi)) - (n - 1)) {k0 : Fin n} (hb0 : b k0 = 1 / h) (hbn : ∀ k, k ≠ k0 → b k < 0) (hβ : ∃ β : ℂ, (fun i => Cc i k0) = β • v) :
    ∃ (m : Fin n → ℤ) (F : Y → MM), IsSplit p (IsSec ρ j Cc b) m F ∧ ∃ k1, m k1 = 0 ∧ ∀ k, k ≠ k1 → m k = -1 := by
  classical
  haveI := S.fin.finite
  haveI := Fintype.ofFinite W
  haveI := H.sc
  obtain ⟨β, hβ⟩ := hβ
  choose Ce te hCe hte hse hce using fun z : ℂ => (rpG W).spec (ρ (dz z))
  obtain ⟨Ct, tc, hCt, htc, hsc, -⟩ := (rpG W).spec (ρ δi)
  have hh0 : (0 : ℝ) < h := by exact_mod_cast S.h_pos
  have hinv : ∀ k, 1 / (h : ℝ) ≤ tc k := inv_ang S hcv hv hCt htc (by rw [← hρ]; exact hsc)
  have hpos : ∀ k, tc k ≠ 0 := fun k => ((by positivity : (0 : ℝ) < 1 / h).trans_le (hinv k)).ne'
  have hang := yang_eq (D := rpG W) NCL.bgSplit H hj hδi hdz (fun z _ => hCe z) (fun z _ => hte z) (fun z _ => hse z) (fun z _ => hce z) hCt htc hsc hpos (by simp only [rpG_cod]; exact hlen)
  have hal : alph (mat (ρ δi)) = ∑ k, tc k := alph_eq hCt htc hsc
  obtain ⟨e, F, φ, K, R1, y1, y2, y3, y4, y5, y6⟩ := yglue (D := rpG W) NCL.bgSplit H hj hδi hdz (fun z _ => hCe z) (fun z _ => hse z) hCc hsb
  have Q : GF (rpG W) ρ j dz Ce te Cc b e F φ K R1 := ⟨y1, y2, y3, y4, y5, y6⟩
  have hdeg := ydeg H hj (fun z _ => hCe z) (fun z _ k => (hte z k).1) (fun z _ => hse z) hCc Q
  have hs := sec_split H hj hδi (fun z _ => hCe z) (fun z _ => hte z) hCc hsb Q
  have hsum : ∑ m, e m = (n : ℤ) - 1 := by
    have h1 : ∑ m, (e m : ℝ) = (n : ℝ) - 1 := by rw [hang, hb, hal] at hdeg; linarith
    exact_mod_cast h1
  have hF : ∀ y, IsUnit (F y).det := fun y => (Q.fr y (p y).2).2.2
  obtain ⟨y0⟩ : Nonempty Y := inferInstance
  have hH : ∀ k m, Tendsto (fun w : ℂ => K (Complex.exp (-w)) k m) (comap Complex.re atTop) (𝓝 (K 0 k m)) := fun k m => ((y3 k m).continuousAt.tendsto).comp eln
  -- a constant combination of the columns of `F` with `e_m ≤ 0` and no leading term is `0`
  have core : ∀ x : Fin n → ℂ, (∀ m, x m ≠ 0 → e m ≤ 0) → ∑ m, (if e m = 0 then K 0 k0 m * x m else 0) = 0 → x = 0 := by
    intro x hx h0
    let g : Y → Fin n → ℂ := fun y => F y *ᵥ x
    have gsum : ∀ y, g y = ∑ m, x m • fun i => F y i m := fun y => by
      funext i; simp [g, mulVec, dotProduct, mul_comm]
    have g1 : IsEqv (rpG W) ρ g := ⟨fun y => (Q.fr y (p y).2).2.1.mulVec ⟨fun _ => x, analyticAt_const, Eventually.of_forall fun _ => rfl⟩, fun δ y => by
      simp only [g]; rw [(Q.fr y (p y).2).1, ← mulVec_mulVec]; rfl⟩
    have g2 : Bdd p g := fun z hz => by
      choose C hC using fun m => (Q.col H (fun z _ k => (hte z k).1) m).2.1 z hz
      refine ⟨∑ m, ‖x m‖ * C m, (eventually_all.mpr hC).mono fun t ht y hy => ?_⟩
      rw [gsum]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (ht m y hy) (norm_nonneg _))
    have hgI : ∀ w : ℂ, R1 < w.re → Complex.exp (-(w / h)) • g (j w) = Cc *ᵥ fun k => ∑ m, Complex.exp (((b k - 1 / h + e m : ℝ) : ℂ) * w) * K (Complex.exp (-w)) k m * x m := by
      intro w hw
      simp only [g]
      rw [y6 w hw, Matrix.mul_assoc, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_smul]
      congr 1; funext k
      rw [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [diagonal_mul, mul_diagonal, show ((b k - 1 / h + e m : ℝ) : ℂ) * w = -(w / h) + b k * w + e m * w by push_cast; ring, Complex.exp_add, Complex.exp_add]; ring
    have hlim : Tendsto (fun w => fun k => ∑ m, Complex.exp (((b k - 1 / h + e m : ℝ) : ℂ) * w) * K (Complex.exp (-w)) k m * x m) (comap Complex.re atTop) (𝓝 0) := by
      rw [tendsto_pi_nhds]; intro k
      have h1 : ∀ m, Tendsto (fun w : ℂ => Complex.exp (((b k - 1 / h + e m : ℝ) : ℂ) * w) * K (Complex.exp (-w)) k m * x m) (comap Complex.re atTop) (𝓝 (if k = k0 ∧ e m = 0 then K 0 k m * x m else 0)) := by
        intro m
        by_cases hk : k = k0 ∧ e m = 0
        · rw [ite_eq_left hk]
          refine ((hH k m).mul_const (x m)).congr fun w => ?_
          rw [hk.1, hb0, hk.2]; simp
        · rw [ite_eq_right hk]
          by_cases hm : x m = 0
          · simp only [hm, mul_zero]; exact tendsto_const_nhds
          have hem : (e m : ℝ) ≤ 0 := by exact_mod_cast hx m hm
          have hneg : b k - 1 / h + e m < 0 := by
            have hp : (0 : ℝ) < 1 / h := by positivity
            by_cases hk' : k = k0
            · have : e m ≠ 0 := fun h' => hk ⟨hk', h'⟩
              have h2 : (e m : ℝ) < 0 := lt_of_le_of_ne hem (by exact_mod_cast this)
              rw [hk', hb0]; linarith
            · linarith [hbn k hk']
          simpa using ((el hneg).mul (hH k m)).mul_const (x m)
      have h2 := tendsto_finsetSum Finset.univ fun m _ => h1 m
      have h3 : ∑ m, (if k = k0 ∧ e m = 0 then K 0 k m * x m else 0) = 0 := by
        by_cases hk : k = k0
        · subst hk; simpa using h0
        · simp [hk]
      rw [h3] at h2; exact h2
    have hcts : Continuous fun x : Fin n → ℂ => Cc *ᵥ x := by fun_prop
    have hlimI : Tendsto (fun w => Complex.exp (-(w / h)) • g (j w)) (comap Complex.re atTop) (𝓝 0) := by
      have h1 := (hcts.tendsto 0).comp hlim
      rw [mulVec_zero] at h1
      refine h1.congr' ?_
      filter_upwards [preimage_mem_comap (Ioi_mem_atTop R1)] with w hw
      exact (hgI w hw).symm
    have hz : g y0 = 0 := zero_two (h := h) H hj hδi g1 g2 hCt hsc (fun k => ⟨hinv k, (htc k).2⟩) (fun ε hε => by
      obtain ⟨R2, -, hR2⟩ := ((atTop_basis_Ioi).comap Complex.re).eventually_iff.mp (Metric.tendsto_nhds.mp hlimI ε hε)
      refine ⟨R2, fun w hw _ _ => ?_⟩
      have h2 := (hR2 (x := w) hw).le
      rw [dist_zero_right, norm_smul, Complex.norm_exp] at h2
      have h3 : (-(w / h)).re = -(w.re / h) := by simp
      rw [h3, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h2
      linarith) y0
    exact Matrix.eq_zero_of_mulVec_eq_zero (hF y0).ne_zero hz
  have hsing : ∀ a, (∑ m, if e m = 0 then K 0 k0 m * (Pi.single a 1 : Fin n → ℂ) m else 0) = if e a = 0 then K 0 k0 a else 0 := fun a => by
    rw [Finset.sum_eq_single a (fun m _ hm => by simp [hm]) (fun h => absurd (Finset.mem_univ _) h)]; simp
  have hne : ∀ a, (Pi.single a 1 : Fin n → ℂ) ≠ 0 := fun a h => one_ne_zero (α := ℂ) (by simpa using congrFun h a)
  have hsupp : ∀ a, e a ≤ 0 → ∀ m, (Pi.single a 1 : Fin n → ℂ) m ≠ 0 → e m ≤ 0 := fun a ha m hm => by
    by_cases h1 : m = a
    · rwa [h1]
    · exact absurd (by simp [h1]) hm
  have he0 : ∀ m, 0 ≤ e m := fun a => by
    by_contra hc
    push Not at hc
    exact hne a (core _ (hsupp a hc.le) (by rw [hsing, ite_eq_right hc.ne]))
  have hKn : ∀ a, e a = 0 → K 0 k0 a ≠ 0 := fun a ha hK => hne a (core _ (hsupp a ha.le) (by rw [hsing, ite_eq_left ha, hK]))
  have he1 : ∀ a a', e a = 0 → e a' = 0 → a = a' := by
    intro a a' ha ha'
    by_contra hab
    have h1 := core (K 0 k0 a' • (Pi.single a 1 : Fin n → ℂ) - K 0 k0 a • (Pi.single a' 1 : Fin n → ℂ)) (fun m hm => by
      by_cases h1 : m = a
      · rw [h1, ha]
      by_cases h2 : m = a'
      · rw [h2, ha']
      exact absurd (by simp [h1, h2]) hm) (by
      have : ∀ m, (if e m = 0 then K 0 k0 m * (K 0 k0 a' • (Pi.single a 1 : Fin n → ℂ) - K 0 k0 a • (Pi.single a' 1 : Fin n → ℂ)) m else 0) =
          K 0 k0 a' * (if e m = 0 then K 0 k0 m * (Pi.single a 1 : Fin n → ℂ) m else 0) - K 0 k0 a * (if e m = 0 then K 0 k0 m * (Pi.single a' 1 : Fin n → ℂ) m else 0) := fun m => by
        split_ifs
        · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        · simp
      simp only [this]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsing, hsing, ite_eq_left ha, ite_eq_left ha']; ring)
    have h2 := congrFun h1 a
    simp [hab] at h2
    exact hKn a' ha' h2
  obtain ⟨k1, h1, h2⟩ := one_zero he0 he1 hsum
  exact ⟨_, F, hs, k1, by simp [h1], fun k hk => by simp [h2 k hk]⟩

end StrongParking.NewSplitting
