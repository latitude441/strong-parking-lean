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
# Lemma 7.1

This file proves Lemma 7.1 by the proof that the paper prints, except for the steps named under THE LEAN PROOF. The statement is the one of `Statements.lean`. The file does not use the other proof of
Lemma 7.1 in the library; it uses library theorems for other statements.

=== NOTATION
V = ℂ^n. W ⊂ GL_n(ℂ) is a finite irreducible reflection group with the degrees d_1 <= .. <= d_n and the codegrees d*_i. (D) says that
d_i + d*_i = h for all i, h = d_n. f_1, .., f_n are basic invariants, π = (f_1, .., f_n) is the orbit map, J its Jacobian matrix, and
ξ_i are the basic equivariant fields. s is a point of ℂ^n and e_n the last unit vector. U(s) and E(x) are the matrices of Lemma 4.6 with
J(x) E(x) = U(π(x)). The roots of s are the zeros t of det(U(s) + t), with the multiplicity m_t. λ*s = (λ^{d_i} s_i)_i. ℓ is the
reflection length. A system of degree D is an equivariant map T : V -> V whose coordinates are homogeneous of degree D and which has
only the zero 0; V^T is the set of its fixed points, and T is reduced if all fixed points are simple. Park_c(k) is the set of the pairs
(u W_{Fix(v_0)}; v_0, .., v_k) with v_0 .. v_k = c and Σ ℓ(v_i) = ℓ(c), and g is its rotation. All numbers of statements and formulas
are the numbers of the paper "The Strong Parking Conjecture for reflection groups".

=== HAND PROOF
The sections of ℰ_β are the holomorphic vector functions f on the universal covering of ℂ \ Z that transform by ρ, are
bounded near each z in Z, and near ∞ have coefficients in the eigenbasis y_i with the growth prescribed by β_i.

Local freeness. Away from Z and ∞ one branch gives a local trivialization. Let z be in Z. Choose a branch with the
monodromy w_z = ρ(δ_z) and an eigenbasis b_i of w_z with the eigenvalues e^{2πi α_i}, 0 <= α_i < 1. In the frame
(t - z)^{α_i} b_i the coefficients of a section are single valued. Boundedness gives the bound O(|t - z|^{-α_i}) for the
coefficients, with α_i < 1, so they have no negative Laurent power and extend holomorphically. Conversely holomorphic
coefficients give bounded branches. At ∞ the frame t^{β_i} y_i gives single valued coefficients, because e^{2πi β_i} is
the eigenvalue of y_i, and the growth condition says exactly that they extend holomorphically in 1/t. So ℰ_β is a
holomorphic vector bundle of rank n.

The degree. Put D = Π_z (t - z)^{α(w_z)} y_1 ∧ .. ∧ y_n, with α(w_z) = Σ α_i. Its monodromy about z is det w_z. The
conjugates of the δ_z generate the deck group, so D is a section of det ℰ_β, and by the local frames it generates
det ℰ_β at each finite point. In the frame at ∞ its coefficient is, up to a nonzero constant,
    t^{Σ_z α(w_z) - Σ_i β_i} Π_z (1 - z/t)^{α(w_z)}.
The product is a holomorphic unit at ∞. The exponent of t is an integer because the coefficient is single valued. So D has
no zero or pole at finite points, and its order at ∞ is Σ β_i - Σ α(w_z). This is the degree.

Vanishing. Let all β_i be negative and let f be a global section. Near ∞ all coefficients of f tend to 0. The group Γ is
finite, so all branches of f tend to 0 at ∞. By Lemma 6.2(1) (the maximum principle for a bounded function with finitely
many branches) f = 0.

=== THE LEAN PROOF
`trivializations`, `eigenframes`, `coordinates` and `bases` give the local bases; `extend_coeff`, `at_end` treat z in Z
and ∞; `line_form` to `order_of_line` treat D; `lemma_bundle_short` joins the parts.
- The Lean statement asks for a splitting of the bundle into line bundles. So the local bases are glued with the
  theorem of Birkhoff and Grothendieck, which is proved in the library.
- D enters through its logarithmic differential Σ α(w_z) dt/(t - z). This is compared with the logarithmic differential
  of the determinant of the splitting frame: the difference is regular at each finite point and tends to 0 at ∞, so it
  is 0 by Liouville. The order at ∞ is read from the limit of t times the coefficient.
- `split_deg_short`: a change between two splittings has a nonzero determinant; along a nonzero term of the determinant
  the degrees can only grow, and by symmetry the two sums of degrees are equal.

=== FIDELITY
The printed statement:
The sheaf $\mathcal E_\beta$ is a holomorphic vector bundle of rank $n$ and degree $\sum_{i=1}^n \beta_i - \sum_{z \in Z} \alpha(\rho(\delta_z))$. If all $\beta_i$ are negative, then $H^0(\mathcal E_\beta) = 0$.

The Lean statements in words (these are the words of the list in `Statements.lean`, and names of lemmas in them refer to that list):
* lemma_bundle_short : Let Z, p : Y -> C without Z, j, delta_inf and the loop elements delta_z be as in lemma_type, Gamma a finite subgroup of GL_n(C), rho a homomorphism from the deck group to Gamma such that 1 is not an eigenvalue of rho(delta_inf), Cc an invertible matrix and b_1..b_n real numbers with rho(delta_inf) Cc = Cc diag(e(b_1)..e(b_n)). For an open subset O of the projective line let the sections over O be the functions g : Y -> C^n that are holomorphic with g(delta y) = rho(delta) g(y) over the points of O outside of Z and infinity, bounded near each point of Z in O (as in lemma_zero), and, if infinity is in O, with |g_k(j(w))| <= K e^{b_k Re w} for each coordinate g_k in the basis Cc, for some K and R1 and all w with Re w > R1 and 0 <= Im w <= 2 pi. Then these sections are those of a vector bundle of rank n on the projective line (each point has a neighbourhood with a basis of sections, with unique coefficients that are holomorphic functions); there is an integer N that is its degree (the sum of the degrees m_k for some splitting into line bundles O(m_k)) with N = sum_k b_k - sum over z in Z of alph(rho(delta_z)), where alph(A) is the sum over the eigenvalues of A of the fractional part of their angles divided by 2 pi; and if all b_k < 0, then each global section is 0.
  It has the type of the theorem lemma_bundle of the file `Statements.lean`; the last lines of this file check this.
* split_deg_short : Let Z be a finite set in C and p : Y -> C without Z a covering map with Y simply connected. Let Sec be a family of sets of functions Y -> C^n, one for each open subset of the projective line, and N and N' integers such that Sec has a splitting into line bundles O(m_1)..O(m_n) with sum m_k = N and one with sum N'. Then N = N'.
  It has the type of the theorem split_deg of the file `Statements.lean`; the last lines of this file check this.

Differences between the Lean statements and the printed statement:
- The sheaf is given by its sections on open sets. "A holomorphic bundle on the projective line" is the statement that it is locally free, with a coordinate at infinity.
- `split_deg` says that the degree does not depend on the splitting.
- The set `Z` is any finite set.
No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxHeartbeats 1600000

namespace ShortProofs.S7_1

open MvPolynomial Module Matrix Topology Filter
open scoped ComplexOrder OnePoint
open ComplexParking
open Printed
open NCL NCL.CRG NCL.CRG.Rp ComplexParking.WellGen
open NCL.CRG.CDat
variable {n : ℕ} {Z : Finset ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Bs Z} {j : ℂ → Y}

local notation "MM" => Matrix (Fin n) (Fin n) ℂ

/-! Apply Birkhoff–Grothendieck to the changes of eigenframe.
On a multiply covered point each transition can be read on any sheet. -/
private lemma trivializations (H : IsUCov Z p) {Γ : Subgroup (GL (Fin n) ℂ)}
    [Fintype Γ] {ρ : deck p →* Γ} {ι : Type} {U : ι → Set ℂ} {A : ι → Y → MM}
    {R : ℝ} (hr : 0 < R) (i₀ : ι) (hi : U i₀ = {t | R < ‖t‖})
    (op : ∀ i, IsOpen (U i)) (cov : ∀ t, ∃ i, t ∈ U i)
    (sep : ∀ t ∈ Z, ∀ i k, t ∈ U i → t ∈ U k → i = k)
    (ha : ∀ i, FrO (rpG Γ) ρ (U i) (A i)) :
    ∃ (e : Fin n → ℤ) (F : Y → MM) (B : ι → ℂ → MM) (K : ℂ → MM),
      FrO (rpG Γ) ρ {t | t ∉ Z} F ∧
      (∀ i t, t ∈ U i → AnM (B i) t ∧ IsUnit (B i t).det) ∧
      (∀ i y, (p y : ℂ) ∈ U i → F y = A i y * B i (p y)) ∧
      AnM K 0 ∧ IsUnit (K 0).det ∧ ∀ t ∈ U i₀, B i₀ t = K t⁻¹ * diagonal fun k => t ^ e k := by
  classical
  let c := fun i k (t : ℂ) => if h : t ∉ Z then
    (A i (H.surj ⟨t,h⟩).choose)⁻¹ * A k (H.surj ⟨t,h⟩).choose else 1
  have val : ∀ i k y, (p y : ℂ) ∈ U i → (p y : ℂ) ∈ U k →
      c i k (p y) = (A i y)⁻¹ * A k y := by
    intro i k y hi' hk
    obtain ⟨δ, eq⟩ := H.trans (y := y) (y' := (H.surj (p y)).choose) (H.surj (p y)).choose_spec.symm
    have h : c i k (p y) = (A i (H.surj (p y)).choose)⁻¹ * A k (H.surj (p y)).choose :=
      dif_pos (p y).2
    rw [h, ← eq, (ha i y hi').1, (ha k y hk).1, Matrix.mul_inv_rev, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((rpG Γ).R _)⁻¹, nonsing_inv_mul _ ((rpG Γ).R_det _), Matrix.one_mul]
  have self : ∀ i t, t ∈ U i → c i i t = 1 := by
    intro i t ht
    by_cases hz : t ∉ Z
    · obtain ⟨y, hy⟩ := H.surj ⟨t,hz⟩
      obtain rfl : (p y : ℂ) = t := congrArg Subtype.val hy
      rw [val i i y ht ht, nonsing_inv_mul _ (ha i y ht).2.2]
    · exact dif_neg hz
  have an : ∀ i k t, t ∈ U i → t ∈ U k → AnM (c i k) t := by
    intro i k t ht hk
    by_cases hz : t ∈ Z
    · have h := sep t hz i k ht hk
      subst k
      refine (AnM.const (1 : MM) t).congr ?_
      filter_upwards [(op i).mem_nhds ht] with u hu
      exact (self i u hu).symm
    obtain ⟨y, hy⟩ := H.surj ⟨t,hz⟩
    obtain rfl : (p y : ℂ) = t := congrArg Subtype.val hy
    have h := (ha i y ht).2
    refine push H ((h.1.inv h.2).mul (ha k y hk).2.1) ?_
    filter_upwards [(pcont H).continuousAt ((op i).mem_nhds ht),
      (pcont H).continuousAt ((op k).mem_nhds hk)] with x hx hx'
    exact val i k x hx hx'
  have coc : ∀ i k m t, t ∈ U i → t ∈ U k → t ∈ U m → c i k t * c k m t = c i m t := by
    intro i k m t ht hk hm
    by_cases hz : t ∉ Z
    · obtain ⟨y, hy⟩ := H.surj ⟨t,hz⟩
      obtain rfl : (p y : ℂ) = t := congrArg Subtype.val hy
      rw [val i k y ht hk, val k m y hk hm, val i m y ht hm, Matrix.mul_assoc,
        ← Matrix.mul_assoc (A k y), mul_nonsing_inv _ (ha k y hk).2.2, Matrix.one_mul]
    · simp only [c, dif_neg hz, Matrix.one_mul]
  obtain ⟨e, B, K, hb, changeB, hK⟩ :=
    NCL.bgSplit (Fin n) ι U i₀ R c hr op cov hi an self coc
  choose s hs using cov
  let F := fun y => A (s (p y)) y * B (s (p y)) (p y)
  have eq : ∀ i y, (p y : ℂ) ∈ U i → F y = A i y * B i (p y) := by
    intro i y hy
    dsimp only [F]
    rw [← changeB i (s (p y)) _ hy (hs _), val _ _ y hy (hs _), ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, mul_nonsing_inv _ (ha i y hy).2.2, Matrix.one_mul]
  refine ⟨e, F, B, K, fun y _ => ?_, hb, eq, hK⟩
  let i := s (p y)
  have hy : (p y : ℂ) ∈ U i := hs (p y)
  obtain ⟨he, hd, hu⟩ := ha i y hy
  refine ⟨fun δ => ?_, ?_, ?_⟩
  · have pr : p (δ • y) = p y := deck.proj_smul δ y
    rw [eq i (δ • y) (by rw [pr]; exact hy), he, pr, eq i y hy, Matrix.mul_assoc]
  · refine (hd.mul (HolM.bs (p := p) (y := y) (F := B i) (hb i _ hy).1)).congr ?_
    filter_upwards [(pcont H).continuousAt ((op i).mem_nhds hy)] with x hx
    exact (eq i x hx).symm
  · rw [eq i y hy, det_mul]
    exact hu.mul (hb i _ hy).2

private lemma eigenframes (H : IsUCov Z p) (hj : IsEnd p j) {δi : deck p}
    (hδi : IsDinf p j δi) {dz : ℂ → deck p} (hdz : ∀ z ∈ Z, IsLoop p z (dz z))
    {Γ : Subgroup (GL (Fin n) ℂ)} [Fintype Γ] {ρ : deck p →* Γ}
    {Ce : ℂ → MM} {te : ℂ → Fin n → ℝ} {Cc : MM} {β : Fin n → ℝ}
    (hc : ∀ z ∈ Z, IsUnit (Ce z).det)
    (hs : ∀ z ∈ Z, (rpG Γ).R (ρ (dz z)) * Ce z =
      Ce z * diagonal fun k => Complex.exp (2 * Real.pi * Complex.I * te z k))
    (hi : IsUnit Cc.det)
    (hb : mat (ρ δi) * Cc = Cc * diagonal fun k => Complex.exp (2 * Real.pi * Complex.I * β k)) :
    ∃ e F φ K R, GF (rpG Γ) ρ j dz Ce te Cc β e F φ K R := by
  classical
  choose r A l hr sep ha hl using chart (D := rpG Γ) (ρ := ρ) H hdz hc hs
  let B := max (RZ Z) 0 + 1
  have bp : 0 < B := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have bz : RZ Z < B := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have incl : Out B ⊆ Out (RZ Z) := fun _ h => bz.trans h
  obtain ⟨T, et, ft⟩ := mkexp (D := rpG Γ) (ρ := ρ) (a := 0) (r := 1) (l := j)
    H (out_open B) (fun w hw u hu => by change B < Real.exp u.re; rw [hu]; exact hw) one_ne_zero
    ⟨hj.1.mono incl, fun w hw => by rw [hj.2 w (incl hw)]; ring⟩
    (Δ := δi) (fun w hw => (hδi w (incl hw)).symm) hi hb
  let U : Option ℂ → Set ℂ := fun i => i.elim {t | B < ‖t‖} fun z => Metric.ball z (r z)
  let M : Option ℂ → Y → MM := fun i => i.elim T A
  have op : ∀ i, IsOpen (U i) := by
    rintro (_ | z)
    · exact isOpen_lt continuous_const continuous_norm
    · exact Metric.isOpen_ball
  have cover : ∀ z, z ∈ U (some z) := fun z => Metric.mem_ball_self (hr z)
  have uniq : ∀ t ∈ Z, ∀ i, t ∈ U i → i = some t := by
    intro t ht i h
    cases i with
    | none => exact False.elim ((not_lt.mpr ((le_RZ ht).trans bz.le)) h)
    | some z => exact congrArg some (sep z t ht h).symm
  have fr : ∀ i, FrO (rpG Γ) ρ (U i) (M i) := by
    rintro (_ | z)
    · intro y hy
      have h : B < ‖(p y : ℂ)‖ := hy
      have hn := norm_pos_iff.mp (bp.trans h)
      refine ft y ⟨Complex.log (p y), ?_, ?_⟩
      · change B < Real.exp (Complex.log (p y)).re
        rw [Complex.log_re, Real.exp_log (norm_pos_iff.mpr hn)]
        exact h
      · beta_reduce
        rw [Complex.exp_log hn]
        ring
    · exact ha z
  obtain ⟨e, F, P, K, hF, hp, eq, hk, uk, pe⟩ :=
    trivializations H (ρ := ρ) (U := U) (A := M) bp none rfl op
      (fun t => ⟨some t, cover t⟩) (fun t ht i k h1 h2 =>
        (uniq t ht i h1).trans (uniq t ht k h2).symm) fr
  have far : ∀ w : ℂ, Real.log B < w.re → w ∈ Out B :=
    fun _ h => (Real.log_lt_iff_lt_exp bp).mp h
  refine ⟨e, F, fun z => P (some z), K, Real.log B, hF, fun z hz => ?_, hk, uk,
    fun w hw => incl (far w hw), fun w hw => ?_⟩
  · obtain ⟨hd, val⟩ := hl z hz
    refine ⟨r z, l z, hd, (hp _ _ (cover z)).1, (hp _ _ (cover z)).2, fun w hw => ?_⟩
    have pr : (p (l z w) : ℂ) = z + r z * Complex.exp w := hd.lft.2 w hw
    have mem : (p (l z w) : ℂ) ∈ U (some z) := by
      change _ ∈ Metric.ball z (r z)
      rw [pr, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hd.pos.le, Complex.norm_exp]
      have hlt := Real.exp_lt_one_iff.mpr hw
      nlinarith [hd.pos]
    rw [eq (some z) _ mem, pr]
    exact congrArg (fun X => X * P (some z) (z + r z * Complex.exp w)) (val w hw)
  · have h := far w hw
    have pr := hj.2 w (incl h)
    have mem : Complex.exp w ∈ U none := by
      change B < ‖Complex.exp w‖
      rw [Complex.norm_exp]
      exact h
    have et' : M none (j w) = Cc * diagonal fun i => Complex.exp (β i * w) := et w h
    rw [eq none (j w) (by rw [pr]; exact mem), pr, pe _ mem, et', ← Matrix.mul_assoc,
      Complex.exp_neg]
    congr 2
    funext i
    rw [← Complex.exp_int_mul]

/-! The logarithmic differential of a section of a flat line on the cover. -/

private lemma germ_eq (H : IsUCov Z p) {y : Y} {f g : ℂ → ℂ}
    (h : ∀ᶠ x in 𝓝 y, f (p x) = g (p x)) : f =ᶠ[𝓝 (p y : ℂ)] g := by
  obtain ⟨U, hu, ho, hy⟩ := mem_nhds_iff.mp h
  have op : IsOpen (Subtype.val '' (p '' U)) :=
    (bs_open Z).isOpenMap_subtype_val _ (H.cov.isLocalHomeomorph.isOpenMap U ho)
  filter_upwards [op.mem_nhds ⟨p y, ⟨y, hy, rfl⟩, rfl⟩] with t ht
  obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := ht
  exact hu hx

private lemma line_form (H : IsUCov Z p) {d : Y → ℂ}
    (hd : ∀ y, HolAt p d y) (hne : ∀ y, d y ≠ 0)
    (he : ∀ δ : deck p, ∃ c : ℂ, ∀ y, d (δ • y) = c * d y) :
    ∃ L : Y → ℂ, (∀ y, HolAt p L y) ∧ (∀ (δ : deck p) y, L (δ • y) = L y) ∧
      ∀ (l : ℂ → Y) (q : ℂ → ℂ) (w v : ℂ), ContinuousAt l w →
        (∀ᶠ s in 𝓝 w, (p (l s) : ℂ) = q s) → HasDerivAt q v w →
        HasDerivAt (fun s => d (l s)) (L (l w) * d (l w) * v) w := by
  unfold HolAt at hd
  choose f ha hf using hd
  let L : Y → ℂ := fun y => deriv (f y) (p y) / d y
  have val : ∀ y, L y * d y = deriv (f y) (p y) :=
    fun y => div_mul_cancel₀ _ (hne y)
  refine ⟨L, fun y => ?_, fun δ y => ?_, fun l q w v hl hq hv => ?_⟩
  · have fn : f y (p y) ≠ 0 := by rw [← (hf y).self_of_nhds]; exact hne y
    refine ⟨fun t => deriv (f y) t * (f y t)⁻¹,
      (ha y).deriv.mul ((ha y).inv fn), ?_⟩
    obtain ⟨U, hu, ho, hy⟩ := mem_nhds_iff.mp (hf y)
    filter_upwards [ho.mem_nhds hy] with x hx
    have eq : f x =ᶠ[𝓝 (p x : ℂ)] f y := by
      apply germ_eq H
      filter_upwards [hf x, ho.mem_nhds hx] with z hz hz'
      exact hz.symm.trans (hu hz')
    dsimp only [L]
    rw [eq.deriv_eq, show d x = f y (p x) from hu hx, div_eq_mul_inv]
  · obtain ⟨c, hc⟩ := he δ
    have eq : f (δ • y) =ᶠ[𝓝 (p y : ℂ)] fun t => c * f y t := by
      apply germ_eq H
      filter_upwards [(smul_cont δ).continuousAt.eventually (hf (δ • y)), hf y] with x hx hx'
      change d (δ • x) = f (δ • y) (p (δ • x)) at hx
      rw [show p (δ • x) = p x from deck.proj_smul δ x, hc, hx'] at hx
      exact hx.symm
    apply mul_right_cancel₀ (hne (δ • y))
    rw [val, show p (δ • y) = p y from deck.proj_smul δ y, eq.deriv_eq,
      ((ha y).differentiableAt.hasDerivAt.const_mul c).deriv,
      hc, mul_left_comm (L y), val]
  · rw [val]
    have ea : DifferentiableAt ℂ (f (l w)) (q w) := by
      rw [← hq.self_of_nhds]
      exact (ha _).differentiableAt
    rw [hq.self_of_nhds]
    refine (ea.hasDerivAt.comp w hv).congr_of_eventuallyEq ?_
    filter_upwards [hl.eventually (hf (l w)), hq] with s hs hs'
    exact hs.trans (congrArg (f (l w)) hs')

/-- The form of the product of the local powers, independent of their branches. -/
private noncomputable def productForm (Z : Finset ℂ) (a : ℂ → ℂ) (t : ℂ) :=
  ∑ z ∈ Z, a z / (t - z)

private lemma product_regular {t : ℂ} (ht : t ∉ Z) (a : ℂ → ℂ) :
    AnalyticAt ℂ (productForm Z a) t := by
  classical
  let l := fun z u : ℂ => ll (t - z) (u - z)
  let D := fun u => ∏ z ∈ Z, Complex.exp (a z * l z u)
  have hn : ∀ z ∈ Z, t - z ≠ 0 := by
    intro z hz
    apply sub_ne_zero.mpr
    intro e
    exact ht (e.symm ▸ hz)
  have hl : ∀ z ∈ Z, AnalyticAt ℂ (l z) t := by
    intro z hz
    exact AnalyticAt.comp (x := t) (f := fun u : ℂ => u - z)
      (g := ll (t - z)) (ll_an (hn z hz)) (by fun_prop)
  have hD : AnalyticAt ℂ D t := by
    unfold D
    refine Finset.analyticAt_fun_prod Z fun z hz => ?_
    have h : AnalyticAt ℂ (fun u => a z * l z u) t := analyticAt_const.mul (hl z hz)
    exact h.cexp
  have hne : ∀ u, D u ≠ 0 := by
    intro u
    unfold D
    exact Finset.prod_ne_zero_iff.mpr fun z _ => Complex.exp_ne_zero (a z * l z u)
  have dl : ∀ᶠ u in 𝓝 t, ∀ z ∈ Z,
      HasDerivAt (fun v => a z * l z v) (a z / (u - z)) u := by
    rw [Filter.eventually_all_finset]
    intro z hz
    filter_upwards [Complex.analyticAt_iff_eventually_differentiableAt.mp (hl z hz),
      isOpen_ne.mem_nhds (sub_ne_zero.mp (hn z hz))] with u hu hun
    change u ≠ z at hun
    have eq : (fun v => Complex.exp (l z v)) =ᶠ[𝓝 u] fun v => v - z := by
      filter_upwards [isOpen_ne.mem_nhds hun] with v hv
      exact ll_exp (hn z hz) (sub_ne_zero.mpr hv)
    have du : HasDerivAt (fun v : ℂ => v - z) 1 u := (hasDerivAt_id u).sub_const z
    have hu' : HasDerivAt (fun v => Complex.exp (l z v))
        (Complex.exp (l z u) * deriv (l z) u) u :=
      (Complex.hasDerivAt_exp (l z u)).comp u hu.hasDerivAt
    have h := (hu'.congr_of_eventuallyEq eq.symm).unique du
    rw [show Complex.exp (l z u) = u - z from eq.self_of_nhds] at h
    have de : deriv (l z) u = (u - z)⁻¹ := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr hun)
      rw [h, mul_inv_cancel₀ (sub_ne_zero.mpr hun)]
    rw [div_eq_mul_inv, ← de]
    exact hu.hasDerivAt.const_mul _
  refine (hD.deriv.mul (hD.inv (hne t))).congr ?_
  filter_upwards [dl] with u hu
  have ds : HasDerivAt (fun v => ∑ z ∈ Z, a z * l z v) (∑ z ∈ Z, a z / (u - z)) u :=
    HasDerivAt.fun_sum fun z hz => hu z hz
  have dD : HasDerivAt D (D u * productForm Z a u) u := by
    have h := (Complex.hasDerivAt_exp (∑ z ∈ Z, a z * l z u)).comp u ds
    simpa only [D, productForm, Function.comp_def, Complex.exp_sum] using h
  change deriv D u * (D u)⁻¹ = productForm Z a u
  rw [dD.deriv, mul_right_comm, mul_inv_cancel₀ (hne u), one_mul]

/-- Differentiate a power times a unit in a logarithmic chart. -/
private lemma in_chart {d u q : ℂ → ℂ} {w a L v b : ℂ}
    (hd : HasDerivAt d (L * d w * v) w)
    (he : d =ᶠ[𝓝 w] fun s => Complex.exp (a * s) * u (q s))
    (hq : HasDerivAt q b w) (hu : DifferentiableAt ℂ u (q w)) (hn : u (q w) ≠ 0) :
    L * v = a + deriv u (q w) / u (q w) * b := by
  have h1 : HasDerivAt (fun s : ℂ => Complex.exp (a * s))
      (Complex.exp (a * w) * a) w := by
    have lin : HasDerivAt (fun s : ℂ => a * s) a w := by
      simpa using (hasDerivAt_id w).const_mul a
    exact (Complex.hasDerivAt_exp (a * w)).comp w lin
  have h2 := hd.unique ((h1.mul (hu.hasDerivAt.comp w hq)).congr_of_eventuallyEq he)
  rw [he.self_of_nhds] at h2
  apply mul_right_cancel₀ (mul_ne_zero (Complex.exp_ne_zero (a * w)) hn)
  calc
    _ = L * (Complex.exp (a * w) * u (q w)) * v := by ring
    _ = _ := by
      simp only [h2, Function.comp_apply]
      field_simp

private lemma product_at_end (Z : Finset ℂ) (a : ℂ → ℂ) :
    Tendsto (fun w => productForm Z a (Complex.exp w) * Complex.exp w)
      (comap Complex.re atTop) (𝓝 (∑ z ∈ Z, a z)) := by
  simp only [productForm, Finset.sum_mul]
  refine tendsto_finsetSum _ fun z _ => ?_
  have h : Tendsto (fun w : ℂ => 1 - z * Complex.exp (-w)) (comap Complex.re atTop)
      (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub (eln.const_mul z)
  have v := (tendsto_const_nhds (x := a z)).div h one_ne_zero
  rw [div_one] at v
  refine v.congr fun w => ?_
  change a z / (1 - z * Complex.exp (-w)) = a z / (Complex.exp w - z) * Complex.exp w
  have e : 1 - z * Complex.exp (-w) = (Complex.exp w - z) / Complex.exp w := by
    rw [sub_div, div_self (Complex.exp_ne_zero w), Complex.exp_neg, div_eq_mul_inv]
  rw [e]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- The determinant section is specified up to constant by its logarithmic
differential. The regular part of its difference with the product form
descends to the plane and vanishes at infinity. -/
private lemma order_of_line (H : IsUCov Z p) (hj : IsEnd p j)
    {d : Y → ℂ} {a : ℂ → ℂ} {b : ℂ}
    (hd : ∀ y, HolAt p d y) (hne : ∀ y, d y ≠ 0)
    (he : ∀ δ : deck p, ∃ c : ℂ, ∀ y, d (δ • y) = c * d y)
    (hf : ∀ z ∈ Z, ∃ δ r l, IsDisc p z δ r l ∧ ∃ u : ℂ → ℂ,
      AnalyticAt ℂ u z ∧ u z ≠ 0 ∧ ∀ w : ℂ, w.re < 0 →
        d (l w) = Complex.exp (a z * w) * u (z + r * Complex.exp w))
    (hi : ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ w in comap Complex.re atTop, d (j w) = Complex.exp (b * w) * u (Complex.exp (-w))) :
    b = ∑ z ∈ Z, a z := by
  classical
  obtain ⟨L, hL, hδ, chain⟩ := line_form H hd hne he
  let E := fun y => L y - productForm Z a (p y)
  have reg : ∀ y, HolAt p E y := by
    intro y
    obtain ⟨f, h, e⟩ := hL y
    exact ⟨fun t => f t - productForm Z a t, h.sub (product_regular (p y).2 a),
      e.mono fun x hx => by simp only [E, hx]⟩
  have invE : ∀ (δ : deck p) y, E (δ • y) = E y := by
    intro δ y
    simp only [E, hδ, show p (δ • y) = p y from deck.proj_smul δ y]
  have bd : ∀ z ∈ Z, ∃ C, ∀ᶠ t in 𝓝[≠] z, ∀ y, (p y : ℂ) = t → ‖E y‖ ≤ C := by
    intro z hz
    obtain ⟨δ, r, l, hl, u, hu, hn, eq⟩ := hf z hz
    let B := fun t => deriv u t / u t - productForm (Z.erase z) a t
    have hB : ContinuousAt B z :=
      (hu.deriv.continuousAt.div hu.continuousAt hn).sub
        (product_regular (Z := Z.erase z) (t := z) (by simp) a).continuousAt
    refine ⟨‖B z‖ + 1, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hl.pos),
      mem_nhdsWithin_of_mem_nhds (hB.norm.eventually_lt_const (lt_add_one _)),
      mem_nhdsWithin_of_mem_nhds (Complex.analyticAt_iff_eventually_differentiableAt.mp hu),
      mem_nhdsWithin_of_mem_nhds (hu.continuousAt.eventually_ne hn)] with t ht ht' hbt hu' hn' y hy
    subst t
    obtain ⟨γ, w, hw, rfl, hq⟩ := hl.cov H ht' ht
    let q := fun s : ℂ => z + r * Complex.exp s
    have hq' : q w = p (γ • l w) := hq
    have hw' : {s : ℂ | s.re < 0} ∈ 𝓝 w :=
      (isOpen_lt Complex.continuous_re continuous_const).mem_nhds hw
    have dq : HasDerivAt q (r * Complex.exp w) w :=
      ((Complex.hasDerivAt_exp w).const_mul (r : ℂ)).const_add z
    have dh := chain l q w _ (hl.lft.1.continuousAt hw')
      (Eventually.mono hw' fun s hs => hl.lft.2 s hs) dq
    have du : DifferentiableAt ℂ u (q w) := hq'.symm ▸ hu'
    have nu : u (q w) ≠ 0 := hq'.symm ▸ hn'
    have key := in_chart (u := u) (q := q) (a := a z) dh
      (Eventually.mono hw' fun s hs => eq s hs) dq du nu
    have nz : (r : ℂ) * Complex.exp w ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hl.pos.ne') (Complex.exp_ne_zero _)
    have lp : L (l w) = a z / ((r : ℂ) * Complex.exp w) + deriv u (q w) / u (q w) := by
      apply mul_right_cancel₀ nz
      rw [add_mul, div_mul_cancel₀ _ nz]
      exact key
    have e : E (γ • l w) = B (p (γ • l w)) := by
      dsimp only [E, B]
      rw [hδ, lp, ← hq', productForm, ← Finset.add_sum_erase Z _ hz]
      dsimp only [q, productForm]
      rw [add_sub_cancel_left]
      ring
    rw [e]
    exact le_of_lt hbt
  obtain ⟨u, hu, hn, eq⟩ := hi
  have hu' := eln.eventually (Complex.analyticAt_iff_eventually_differentiableAt.mp hu)
  have hn' := eln.eventually (hu.continuousAt.eventually_ne hn)
  have lim : Tendsto (fun w => L (j w) * Complex.exp w) (comap Complex.re atTop) (𝓝 b) := by
    have h := (tendsto_const_nhds (x := b)).add
      (((hu.deriv.continuousAt.div hu.continuousAt hn).tendsto.comp eln).mul eln.neg)
    rw [neg_zero, mul_zero, add_zero] at h
    refine h.congr' ?_
    obtain ⟨R, -, hR⟩ := ((atTop_basis_Ioi).comap Complex.re).eventually_iff.mp eq
    filter_upwards [out_ev (RZ Z), hu', hn', preimage_mem_comap (Ioi_mem_atTop R)] with w hw h1 h2 h3
    have ho := (out_open _).mem_nhds hw
    have dh := chain j Complex.exp w _ (hj.1.continuousAt ho)
      (Eventually.mono ho fun s hs => hj.2 s hs) (Complex.hasDerivAt_exp w)
    have dq : HasDerivAt (fun s : ℂ => Complex.exp (-s)) (-Complex.exp (-w)) w := by
      have dn : HasDerivAt (fun s : ℂ => -s) (-1) w := (hasDerivAt_id w).neg
      simpa only [Function.comp_def, mul_neg, mul_one] using
        (Complex.hasDerivAt_exp (-w)).comp w dn
    refine (in_chart (u := u) (a := b) dh ?_ dq h1 h2).symm
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show R < w.re from h3)] with s hs
    exact hR (x := s) hs
  have ep : Tendsto (fun w => E (j w) * Complex.exp w) (comap Complex.re atTop)
      (𝓝 (b - ∑ z ∈ Z, a z)) := by
    refine (lim.sub (product_at_end Z a)).congr' ?_
    filter_upwards [out_ev (RZ Z)] with w hw
    simp only [E, hj.2 w hw, sub_mul]
  have zero : Tendsto (fun w => E (j w)) (comap Complex.re atTop) (𝓝 0) := by
    have h := ep.mul eln
    rw [mul_zero] at h
    refine h.congr fun w => ?_
    rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have hz := inv_zero H hj reg invE bd zero
  have h0 : Tendsto (fun w => E (j w) * Complex.exp w) (comap Complex.re atTop) (𝓝 0) := by
    simp only [hz, zero_mul]
    exact tendsto_const_nhds
  exact sub_eq_zero.mp (tendsto_nhds_unique (ep.comp log_tendsto) (h0.comp log_tendsto))

private lemma diag_exp (t : Fin n → ℝ) (w : ℂ) :
    (diagonal fun k => Complex.exp (t k * w)).det = Complex.exp ((∑ k, t k : ℝ) * w) := by
  rw [det_diagonal, ← Complex.exp_sum, Complex.ofReal_sum, Finset.sum_mul]

section Frames

variable {Γ : Subgroup (GL (Fin n) ℂ)} [Fintype Γ] {ρ : deck p →* Γ}

private lemma frame_order (H : IsUCov Z p) (hj : IsEnd p j)
    {dz : ℂ → deck p} {Ce : ℂ → MM} {te : ℂ → Fin n → ℝ} {Cc : MM}
    {β : Fin n → ℝ} {e : Fin n → ℤ} {F : Y → MM} {φ : ℂ → ℂ → MM} {K : ℂ → MM} {R : ℝ}
    (hc : ∀ z ∈ Z, IsUnit (Ce z).det) (hi : IsUnit Cc.det)
    (Q : GF (rpG Γ) ρ j dz Ce te Cc β e F φ K R) :
    (∑ k, β k) + (∑ k, (e k : ℝ)) = ∑ z ∈ Z, ∑ k, te z k := by
  let a : ℂ → ℂ := fun z => ((∑ k, te z k : ℝ) : ℂ)
  let b : ℂ := (((∑ k, β k) + ∑ k, (e k : ℝ) : ℝ) : ℂ)
  have ho : b = ∑ z ∈ Z, a z := by
    refine order_of_line H hj (d := fun y => (F y).det) (a := a) (b := b)
      (fun y => (Q.fr y (p y).2).2.1.det) (fun y => (Q.fr y (p y).2).2.2.ne_zero)
      (fun δ => ⟨((rpG Γ).R (ρ δ)).det, fun y => ?_⟩) (fun z hz => ?_) ?_
    · rw [(Q.fr y (p y).2).1, det_mul]
    · obtain ⟨r, l, hd, hφ, hu, hF⟩ := Q.fin z hz
      refine ⟨dz z, r, l, hd, fun t => (Ce z).det * (φ z t).det,
        analyticAt_const.mul hφ.det, mul_ne_zero (hc z hz).ne_zero hu.ne_zero, fun w hw => ?_⟩
      rw [hF w hw, det_mul, det_mul, diag_exp]
      dsimp only [a]
      ring
    · refine ⟨fun u => Cc.det * (K u).det, analyticAt_const.mul Q.an.det,
        mul_ne_zero hi.ne_zero Q.det.ne_zero, ?_⟩
      filter_upwards [preimage_mem_comap (Ioi_mem_atTop R)] with w hw
      have ie : (diagonal fun k => Complex.exp (e k * w)).det =
          Complex.exp ((∑ k, (e k : ℝ) : ℝ) * w) := by
        rw [← diag_exp fun k => (e k : ℝ)]
        push_cast
        rfl
      dsimp only [b]
      rw [Q.inf w hw, det_mul, det_mul, det_mul, diag_exp, ie, Complex.ofReal_add,
        add_mul, Complex.exp_add]
      ring
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, a, b] using ho

/-- Multiplication by t-z kills every possible principal part. Work one
eigenline at a time, before applying the holomorphic change of frame. -/
private lemma no_pole (H : IsUCov Z p)
    {dz : ℂ → deck p} {Ce : ℂ → MM} {te : ℂ → Fin n → ℝ} {Cc : MM}
    {β : Fin n → ℝ} {e : Fin n → ℤ} {F : Y → MM} {φ : ℂ → ℂ → MM} {K : ℂ → MM} {R : ℝ}
    (Q : GF (rpG Γ) ρ j dz Ce te Cc β e F φ K R)
    {O : Set (OnePoint ℂ)} (hO : IsOpen O) {g : Y → Fin n → ℂ} (hg : IsSec ρ j Cc β O g)
    {x : ℂ → Fin n → ℂ} (hx : ∀ y, (p y : ℂ) ∈ fp O → g y = F y *ᵥ x (p y))
    {z : ℂ} (hz : z ∈ Z) (hzO : z ∈ fp O) (hc : IsUnit (Ce z).det)
    (ht : ∀ i, te z i < 1) (k : Fin n) :
    Tendsto (fun t => x t k * (t - z)) (𝓝[≠] z) (𝓝 0) := by
  classical
  obtain ⟨r, l, hl, hφ, hu, hF⟩ := Q.fin z hz
  obtain ⟨C, hC⟩ := hg.bd z hz hzO
  let L := (Matrix.mulVecLin (Ce z)⁻¹).toContinuousLinearMap
  let v := fun t => φ z t *ᵥ x t
  have lim : ∀ i, Tendsto (fun t => v t i * (t - z)) (𝓝[≠] z) (𝓝 0) := by
    intro i
    let B := fun t : ℂ => ‖L‖ * C * (r * (‖t - z‖ / r) ^ (1 - te z i))
    have hB : ContinuousAt B z :=
      continuousAt_const.mul (continuousAt_const.mul
        (ContinuousAt.rpow_const (by fun_prop) (Or.inr (by linarith [ht i]))))
    have bz : B z = 0 := by
      simp only [B, sub_self, norm_zero, zero_div, Real.zero_rpow (by linarith [ht i] : 1 - te z i ≠ 0), mul_zero]
    have bl := hB.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))
    rw [bz] at bl
    refine squeeze_zero_norm' ?_ bl
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hl.pos),
      mem_nhdsWithin_of_mem_nhds ((fp_open hO).mem_nhds hzO), hC] with t hn hb ho hbound
    have htz : t ∉ Z := by
      intro h
      have h' := hl.sep t h hn
      rw [Metric.mem_ball, dist_eq_norm] at hb
      linarith
    obtain ⟨y, hy⟩ := H.surj ⟨t, htz⟩
    obtain rfl : (p y : ℂ) = t := congrArg Subtype.val hy
    obtain ⟨_, w, hw, _, eq⟩ := hl.cov H hb hn
    have pr : (p (l w) : ℂ) = p y := (hl.lft.2 w hw).trans eq
    have hval : Complex.exp (te z i * w) * v (p y) i = L (g (l w)) i := by
      change _ = ((Ce z)⁻¹ *ᵥ g (l w)) i
      rw [hx (l w) (by rw [pr]; exact ho), hF w hw, eq, pr, mulVec_mulVec,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ hc, Matrix.one_mul,
        ← mulVec_mulVec, mulVec_diagonal]
    have hnorm : ‖g (l w)‖ ≤ C := by
      have h := hbound (l w) pr 1
      rwa [mat_one, one_mulVec] at h
    have hi : Real.exp (te z i * w.re) * ‖v (p y) i‖ ≤ ‖L‖ * C := by
      have h := (norm_le_pi_norm (L (g (l w))) i).trans ((L.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)))
      rw [← hval, norm_mul, Complex.norm_exp] at h
      simpa using h
    have hr : ‖(p y : ℂ) - z‖ = r * Real.exp w.re := by
      rw [← eq, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.pos.le,
        Complex.norm_exp]
    dsimp only [B]
    rw [norm_mul, hr, mul_div_cancel_left₀ _ hl.pos.ne', ← Real.exp_mul]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hi
      (mul_nonneg hl.pos.le (Real.exp_pos _).le))
    calc
      _ = (Real.exp (te z i * w.re) * Real.exp (w.re * (1 - te z i))) *
          (‖v (p y) i‖ * r) := by
            rw [← Real.exp_add, show te z i * w.re + w.re * (1 - te z i) = w.re by ring]
            ring
      _ = _ := by ring
  have hsum : Tendsto (fun t => ∑ i, (φ z t)⁻¹ k i * (v t i * (t - z))) (𝓝[≠] z) (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun i _ =>
      ((((hφ.inv hu) k i).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := {z}ᶜ))).mul (lim i))
    simpa only [mul_zero, Finset.sum_const_zero] using h
  refine hsum.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hφ.det.continuousAt.eventually_ne hu.ne_zero)] with t h
  simp only [← mul_assoc]
  rw [← Finset.sum_mul]
  change ((φ z t)⁻¹ *ᵥ (φ z t *ᵥ x t)) k * (t - z) = x t k * (t - z)
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), one_mulVec]

private lemma exp_far : Tendsto Complex.exp (comap Complex.re atTop) (Bornology.cobounded ℂ) := by
  rw [← comap_norm_atTop, tendsto_comap_iff]
  refine (Real.tendsto_exp_atTop.comp tendsto_comap).congr fun w => ?_
  rw [Function.comp, Function.comp, Complex.norm_exp]

private lemma on_end (hj : IsEnd p j) {O : Set (OnePoint ℂ)} (ho : IsOpen O) (hi : ∞ ∈ O) :
    ∀ᶠ w in comap Complex.re atTop, (p (j w) : ℂ) ∈ fp O := by
  filter_upwards [out_ev (RZ Z), exp_far.eventually (fp_inf ho hi)] with w hw ht
  rwa [hj.2 w hw]

private lemma end_coeff (H : IsUCov Z p) (hj : IsEnd p j)
    {Cc : MM} {β : Fin n → ℝ}
    {δi : deck p} (hδi : IsDinf p j δi) (hc : IsUnit Cc.det)
    (hs : mat (ρ δi) * Cc = Cc * diagonal fun k => Complex.exp (2 * Real.pi * Complex.I * β k))
    {O : Set (OnePoint ℂ)} (ho : IsOpen O) (hi : ∞ ∈ O)
    {g : Y → Fin n → ℂ} (hg : IsSec ρ j Cc β O g) (i : Fin n) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ ∀ᶠ w in comap Complex.re atTop,
      crd Cc (g (j w)) i = Complex.exp (β i * w) * u (Complex.exp (-w)) := by
  obtain ⟨C, M, h⟩ := hg.gr hi i
  obtain ⟨B, -, hB⟩ := ((atTop_basis_Ioi).comap Complex.re).eventually_iff.mp
    (((out_ev (RZ Z)).and (on_end hj ho hi)).and ((eventually_gt_atTop M).comap Complex.re))
  obtain ⟨u, hu, he⟩ := inf_form (D := rpG Γ) (ρ := ρ) (g := g) (Cc := Cc) (b := β)
    H hj hδi (R1 := B) (K := C)
    (fun w hw => hg.rf.hol _ ⟨(hB (x := w) hw).1.2, (p _).2⟩)
    (fun w hw => hg.rf.eqv δi _ ⟨(hB (x := w) hw).1.2, (p _).2⟩)
    hc hs (fun w hw => (hB (x := w) hw).1.1) i (fun w hw => h w (hB (x := w) hw).2)
  exact ⟨u, hu, ((eventually_gt_atTop B).comap Complex.re).mono fun w hw => he w hw⟩

private lemma exp_diag_inv (c : Fin n → ℂ) (w : ℂ) :
    (diagonal fun k => Complex.exp (c k * w))⁻¹ =
      diagonal fun k => Complex.exp (-(c k * w)) := by
  apply Matrix.inv_eq_left_inv
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

private lemma at_end (H : IsUCov Z p) (hj : IsEnd p j)
    {dz : ℂ → deck p} {Ce : ℂ → MM} {te : ℂ → Fin n → ℝ} {Cc : MM}
    {β : Fin n → ℝ} {e : Fin n → ℤ} {F : Y → MM} {φ : ℂ → ℂ → MM} {K : ℂ → MM} {R : ℝ}
    {δi : deck p} (hδi : IsDinf p j δi) (hc : IsUnit Cc.det)
    (hs : mat (ρ δi) * Cc = Cc * diagonal fun k => Complex.exp (2 * Real.pi * Complex.I * β k))
    (Q : GF (rpG Γ) ρ j dz Ce te Cc β e F φ K R)
    {O : Set (OnePoint ℂ)} (ho : IsOpen O) (hi : ∞ ∈ O)
    {g : Y → Fin n → ℂ} (hg : IsSec ρ j Cc β O g)
    {a : Fin n → ℂ → ℂ} (ha : ∀ y, (p y : ℂ) ∈ fp O →
      (fun k => a k (p y)) = (F y)⁻¹ *ᵥ g y) (k : Fin n) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ ∀ᶠ t in Bornology.cobounded ℂ,
      a k t = t ^ (-e k) * u t⁻¹ := by
  choose P hp he using end_coeff H hj hδi hc hs ho hi hg
  refine ⟨fun t => ∑ i, (K t)⁻¹ k i * P i t,
    Finset.analyticAt_fun_sum _ fun i _ => ((Q.an.inv Q.det) k i).mul (hp i), ?_⟩
  have hev := ((eventually_all.mpr he).and (on_end hj ho hi)).and
    ((eventually_gt_atTop R).comap Complex.re)
  filter_upwards [log_tendsto.eventually hev, tendsto_norm_cobounded_atTop.eventually_gt_atTop 0]
    with t ht hn
  let w := Complex.log t
  have hw : R < w.re := ht.2
  have ew : Complex.exp w = t := Complex.exp_log (norm_pos_iff.mp hn)
  have h := congrFun (ha (j w) ht.1.2) k
  rw [hj.2 _ (Q.out w hw), ew] at h
  rw [h, Q.inf w hw, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    exp_diag_inv (fun i => (e i : ℂ)), exp_diag_inv (fun i => (β i : ℂ)),
    ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_diagonal,
    _root_.zpow_neg, ← ew, ← Complex.exp_int_mul, ← Complex.exp_neg, ← Complex.exp_neg]
  congr 1
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hw' : crd Cc (g (j w)) i = Complex.exp (β i * w) * P i (Complex.exp (-w)) := ht.1.1 i
  rw [mulVec_diagonal, ← show crd Cc (g (j w)) i = (Cc⁻¹ *ᵥ g (j w)) i from rfl,
    hw', ← mul_assoc (Complex.exp _), ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

private lemma extend_coeff {U : Set ℂ} (ho : IsOpen U) (x : ℂ → ℂ)
    (ha : ∀ t ∈ U, t ∉ Z → DifferentiableAt ℂ x t)
    (hb : ∀ z ∈ Z, z ∈ U → Tendsto (fun t => x t * (t - z)) (𝓝[≠] z) (𝓝 0)) :
    ∃ a : ℂ → ℂ, DifferentiableOn ℂ a U ∧ ∀ t ∉ Z, a t = x t := by
  classical
  let a := fun t => if t ∈ Z then limUnder (𝓝[≠] t) x else x t
  refine ⟨a, fun t ht => DifferentiableAt.differentiableWithinAt ?_, fun t h => if_neg h⟩
  by_cases hz : t ∈ Z
  · let V := U ∩ {s | s ∉ Z.erase t}
    have hv : V ∈ 𝓝 t := inter_mem (ho.mem_nhds ht)
      ((bs_open (Z.erase t)).mem_nhds (by simp))
    have hz' : ∀ s ∈ V \ {t}, s ∉ Z :=
      fun s hs h => hs.1.2 (Finset.mem_erase.mpr ⟨hs.2, h⟩)
    have hd := Complex.differentiableOn_update_limUnder_of_isLittleO (f := x) hv
      (fun s hs => (ha s hs.1.1 (hz' s hs)).differentiableWithinAt) (weak_sing (hb t hz ht))
    refine (hd.differentiableAt hv).congr_of_eventuallyEq ?_
    filter_upwards [hv] with s hs
    by_cases e : s = t
    · subst s
      simp [a, hz]
    · simp only [a, if_neg (hz' s ⟨hs, e⟩), Function.update_of_ne e]
  · refine (ha t ht hz).congr_of_eventuallyEq ?_
    filter_upwards [(bs_open Z).mem_nhds hz] with s hs
    exact if_neg hs

private lemma coordinates (H : IsUCov Z p) (hj : IsEnd p j)
    {dz : ℂ → deck p} {Ce : ℂ → MM} {te : ℂ → Fin n → ℝ} {Cc : MM}
    {β : Fin n → ℝ} {e : Fin n → ℤ} {F : Y → MM} {φ : ℂ → ℂ → MM} {K : ℂ → MM} {R : ℝ}
    {δi : deck p} (hδi : IsDinf p j δi) (hc : IsUnit Cc.det)
    (hs : mat (ρ δi) * Cc = Cc * diagonal fun k => Complex.exp (2 * Real.pi * Complex.I * β k))
    (Q : GF (rpG Γ) ρ j dz Ce te Cc β e F φ K R)
    (hC : ∀ z ∈ Z, IsUnit (Ce z).det) (ht : ∀ z ∈ Z, ∀ i, te z i < 1)
    {O : Set (OnePoint ℂ)} (ho : IsOpen O) {g : Y → Fin n → ℂ} (hg : IsSec ρ j Cc β O g) :
    ∃ a : Fin n → ℂ → ℂ, (∀ i, IsO (-e i) O (a i)) ∧
      ∀ y, (p y : ℂ) ∈ fp O → g y = F y *ᵥ fun i => a i (p y) := by
  classical
  let s := fun t : Bs Z => (H.surj t).choose
  let x := fun t : ℂ => if h : t ∉ Z then (F (s ⟨t,h⟩))⁻¹ *ᵥ g (s ⟨t,h⟩) else 0
  have hx : ∀ y, (p y : ℂ) ∈ fp O → x (p y) = (F y)⁻¹ *ᵥ g y := by
    intro y hy
    obtain ⟨δ, eq⟩ := H.trans (y := y) (y' := s (p y)) (H.surj (p y)).choose_spec.symm
    have h : x (p y) = (F (s (p y)))⁻¹ *ᵥ g (s (p y)) := dif_pos (p y).2
    rw [h, ← eq, (Q.fr y (p y).2).1, hg.rf.eqv δ y ⟨hy, (p y).2⟩, Matrix.mul_inv_rev,
      ← rpG_R, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ ((rpG Γ).R_det _), Matrix.mul_one]
  have gx : ∀ y, (p y : ℂ) ∈ fp O → g y = F y *ᵥ x (p y) := by
    intro y hy
    rw [hx y hy, mulVec_mulVec, mul_nonsing_inv _ (Q.fr y (p y).2).2.2, one_mulVec]
  have dx : ∀ i, ∀ t ∈ fp O, t ∉ Z → DifferentiableAt ℂ (fun s => x s i) t := by
    intro i t ht hn
    obtain ⟨y, hy⟩ := H.surj ⟨t, hn⟩
    obtain rfl : (p y : ℂ) = t := congrArg Subtype.val hy
    have hf := (Q.fr y (p y).2).2
    have h := pushE H (φ := x) ((hf.1.inv hf.2).mulVec (hg.rf.hol y ⟨ht, hn⟩)) (by
      filter_upwards [(pcont H).continuousAt ((fp_open ho).mem_nhds ht)] with y' hy'
      exact hx y' hy')
    exact (analyticAt_pi_iff.mp h i).differentiableAt
  choose a da ax using fun i => extend_coeff (Z := Z) (fp_open ho) (fun t => x t i) (dx i)
    (fun z hz h => no_pole H Q ho hg gx hz h (hC z hz) (ht z hz) i)
  have ea : ∀ y, (fun i => a i (p y)) = x (p y) := fun y => funext fun i => ax i _ (p y).2
  exact ⟨a, fun i => ⟨da i, fun hi => at_end H hj hδi hc hs Q ho hi hg
    (a := a) (fun y hy => (ea y).trans (hx y hy)) i⟩,
    fun y hy => by rw [ea y, ← gx y hy]⟩

private lemma col_sum (A : MM) (x : Fin n → ℂ) :
    A *ᵥ x = ∑ i, x i • fun k => A k i := by
  funext k
  rw [Finset.sum_apply, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma combination (H : IsUCov Z p) (hj : IsEnd p j)
    {dz : ℂ → deck p} {Ce : ℂ → MM} {te : ℂ → Fin n → ℝ} {Cc : MM}
    {β : Fin n → ℝ} {e : Fin n → ℤ} {F : Y → MM} {φ : ℂ → ℂ → MM} {K : ℂ → MM} {R : ℝ}
    (hc : IsUnit Cc.det)
    (Q : GF (rpG Γ) ρ j dz Ce te Cc β e F φ K R)
    (ht : ∀ z ∈ Z, ∀ i, 0 ≤ te z i)
    {O : Set (OnePoint ℂ)} (ho : IsOpen O) {g : Y → Fin n → ℂ}
    {a : Fin n → ℂ → ℂ} (ha : ∀ i, IsO (-e i) O (a i))
    (hx : ∀ y, (p y : ℂ) ∈ fp O → g y = F y *ᵥ fun i => a i (p y)) :
    IsSec ρ j Cc β O g := by
  classical
  refine ⟨⟨fun y hy => ?_, fun δ y hy => ?_⟩, fun z hz hzo => ?_, fun hi k => ?_⟩
  · have hv : HolAt p (fun x i => a i (p x)) y :=
      ⟨fun t i => a i t, analyticAt_pi_iff.mpr fun i =>
        ((ha i).hol.analyticOnNhd (fp_open ho)) _ hy.1, Eventually.of_forall fun _ => rfl⟩
    obtain ⟨f, hf, he⟩ := (Q.fr y (p y).2).2.1.mulVec hv
    refine ⟨f, hf, ?_⟩
    filter_upwards [he, (pcont H).continuousAt ((fp_open ho).mem_nhds hy.1)] with x h h'
    exact (hx x h').trans h
  · have h : p (δ • y) = p y := deck.proj_smul δ y
    rw [hx (δ • y) (by rw [h]; exact hy.1), h, (Q.fr y (p y).2).1, rpG_R, hx y hy.1, mulVec_mulVec]
  · obtain ⟨A, hA, hact⟩ := act_bd (rpG Γ)
    choose C hC using fun i => (Q.col H ht i).2.1 z hz
    have ca : ∀ i, ContinuousAt (a i) z :=
      fun i => ((ha i).hol.differentiableAt ((fp_open ho).mem_nhds hzo)).continuousAt
    refine ⟨A * ∑ i, (‖a i z‖ + 1) * C i, ?_⟩
    filter_upwards [eventually_all.mpr hC, mem_nhdsWithin_of_mem_nhds
      (eventually_all.mpr fun i => (ca i).norm.eventually_lt_const (lt_add_one _)),
      mem_nhdsWithin_of_mem_nhds ((fp_open ho).mem_nhds hzo)] with t hf hb h y hy w
    subst t
    refine (hact w (g y)).trans (mul_le_mul_of_nonneg_left ?_ hA.le)
    rw [hx y h, col_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul]
    exact mul_le_mul (le_of_lt (hb i)) (hf i y rfl) (norm_nonneg _) (by positivity)
  · choose u hu he using fun i => (ha i).inf hi
    let v := fun s => ∑ i, K s k i * u i s
    have cv : ContinuousAt v 0 :=
      (Finset.analyticAt_fun_sum _ fun i _ => (Q.an k i).mul (hu i)).continuousAt
    have ev : ∀ᶠ w in comap Complex.re atTop,
        ‖crd Cc (g (j w)) k‖ ≤ (‖v 0‖ + 1) * Real.exp (β k * w.re) := by
      filter_upwards [on_end hj ho hi, exp_far.eventually (eventually_all.mpr he),
        (cv.tendsto.comp eln).norm.eventually_lt_const (lt_add_one _),
        preimage_mem_comap (Ioi_mem_atTop R)] with w hw hpow hb hr
      have val : crd Cc (g (j w)) k = Complex.exp (β k * w) * v (Complex.exp (-w)) := by
        rw [hx _ hw, hj.2 w (Q.out w hr), Q.inf w hr, crd, mulVec_mulVec,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ hc,
          Matrix.one_mul, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_diagonal]
        congr 1
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mulVec_diagonal, hpow i, _root_.zpow_neg, ← Complex.exp_int_mul,
          ← Complex.exp_neg, ← Complex.exp_neg, ← mul_assoc (Complex.exp _),
          ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
      rw [val, norm_mul, mul_comm, Complex.norm_exp,
        show ((β k : ℂ) * w).re = β k * w.re by simp]
      exact mul_le_mul_of_nonneg_right (le_of_lt hb) (Real.exp_pos _).le
    obtain ⟨M, -, hM⟩ := ((atTop_basis_Ioi).comap Complex.re).eventually_iff.mp ev
    exact ⟨‖v 0‖ + 1, M, fun w hw _ _ => hM (x := w) hw⟩

private lemma vanish (H : IsUCov Z p) (hj : IsEnd p j)
    {Cc : MM} {β : Fin n → ℝ}
    {δi : deck p} (hδi : IsDinf p j δi) (hc : IsUnit Cc.det)
    (hs : mat (ρ δi) * Cc = Cc * diagonal fun k => Complex.exp (2 * Real.pi * Complex.I * β k))
    (hn : ∀ i, β i < 0) (g : Y → Fin n → ℂ) (hg : IsSec ρ j Cc β Set.univ g) :
    ∀ y, g y = 0 := by
  have hr : IsRF ρ {t | t ∉ Z} g :=
    ⟨fun y h => hg.rf.hol y ⟨trivial, h⟩, fun δ y h => hg.rf.eqv δ y ⟨trivial, h⟩⟩
  apply (lemma_zero H hr (fun z hz => hg.bd z hz trivial)).1
  have lim : Tendsto (fun w => crd Cc (g (j w))) (comap Complex.re atTop) (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    obtain ⟨u, hu, eq⟩ := end_coeff H hj hδi hc hs isOpen_univ trivial hg i
    have l := (el (hn i)).mul (hu.continuousAt.tendsto.comp eln)
    rw [zero_mul] at l
    exact l.congr' (eq.mono fun w hw => hw.symm)
  have cv : Continuous fun x : Fin n → ℂ => Cc *ᵥ x := by fun_prop
  have lim' := (cv.tendsto 0).comp lim
  rw [mulVec_zero] at lim'
  have small := inf_small (D := rpG Γ) (ρ := ρ) (g := g) H hj hr.toEqv.eqv
    (lim'.congr fun _ => crd_eq hc _)
  obtain ⟨A, hA, hact⟩ := act_bd (rpG Γ)
  intro ε hε
  filter_upwards [small (ε / A) (by positivity)] with t ht y hy w
  have h := (lt_div_iff₀ hA).mp (ht y hy)
  rw [mul_comm] at h
  exact (hact w (g y)).trans_lt h

end Frames

/-! On either of the two standard charts, rescale columns by powers of t.
This also gives the columns for comparing arbitrary splittings. -/
private lemma scalar_basis {m : Fin n → ℤ} {U : Set (OnePoint ℂ)} {b : Fin n → ℤ}
    (shift : ∀ O : Set (OnePoint ℂ), O ⊆ U → ∀ i (a : ℂ → ℂ),
      IsO 0 O a → IsO (m i) O (fun t => t ^ b i * a t))
    {Sec : Set (OnePoint ℂ) → (Y → Fin n → ℂ) → Prop} {F : Y → MM}
    (q : IsSplit p Sec m F) (hu : IsOpen U) (i : Fin n) :
    Sec U (fun y => (p y : ℂ) ^ b i • fun k => F y k i) := by
  refine (q.iff U hu _).mpr ⟨fun k t => t ^ b k * (if k = i then 1 else 0),
    fun k => shift U (Set.Subset.refl _) k (fun _ => if k = i then 1 else 0) ?_, fun y _ => ?_⟩
  · exact ⟨differentiableOn_const _, fun _ => ⟨fun _ => if k = i then 1 else 0,
      analyticAt_const, Eventually.of_forall fun t => by simp⟩⟩
  · rw [col_sum]
    simp [mul_ite, ite_smul]

private lemma finite_shift (m : Fin n → ℤ) :
    ∀ O : Set (OnePoint ℂ), O ⊆ {∞}ᶜ → ∀ i (a : ℂ → ℂ),
      IsO 0 O a → IsO (m i) O (fun t => t ^ (0 : ℤ) * a t) := by
  intro O h i a ha
  simpa using isO_iff (O := O) (fun h' => h h' rfl) 0 (m i) ha

private lemma outer_shift (m : Fin n → ℤ) :
    ∀ O : Set (OnePoint ℂ), O ⊆ {((0 : ℂ) : OnePoint ℂ)}ᶜ → ∀ i (a : ℂ → ℂ),
      IsO 0 O a → IsO (m i) O (fun t => t ^ m i * a t) := by
  intro O h i a ha
  have hn : (0 : ℂ) ∉ fp O := fun h' => h h' rfl
  simpa using isO_shift (m' := m i) hn ha

private lemma bases {Sec : Set (OnePoint ℂ) → (Y → Fin n → ℂ) → Prop}
    {F : Y → MM} {m : Fin n → ℤ} (q : IsSplit p Sec m F) : IsVB p Sec := by
  classical
  intro x
  have charts : ∃ (U : Set (OnePoint ℂ)) (b : Fin n → ℤ), IsOpen U ∧ x ∈ U ∧
      (∀ O : Set (OnePoint ℂ), O ⊆ U → ∀ i (a : ℂ → ℂ),
        IsO 0 O a → IsO (m i) O (fun t => t ^ b i * a t)) ∧
      (∀ O : Set (OnePoint ℂ), O ⊆ U → ∀ i (a : ℂ → ℂ),
        IsO (m i) O a → IsO 0 O (fun t => t ^ (-b i) * a t)) ∧
      ∀ i, ∀ t ∈ fp U, t ^ b i ≠ 0 := by
    by_cases h : x = ∞
    · subst x
      refine ⟨_, m, nz_open, by simp, outer_shift m, ?_, ?_⟩
      · intro O sub i a ha
        have hn : (0 : ℂ) ∉ fp O := fun h' => sub h' rfl
        simpa using isO_shift (m' := -m i) hn ha
      · intro i t ht
        exact zpow_ne_zero _ (by simpa [fp] using ht)
    · refine ⟨_, fun _ => 0, fin_open, h, finite_shift m, ?_, by simp⟩
      intro O sub i a ha
      simpa using isO_iff (O := O) (fun h' => sub h' rfl) (m i) 0 ha
  obtain ⟨U, b, hu, hx, fwd, rev, nz⟩ := charts
  let s := fun i y => (p y : ℂ) ^ b i • fun k => F y k i
  refine ⟨U, hu, hx, s, scalar_basis fwd q hu, fun O ho sub => ?_⟩
  let T := fun (a : Fin n → ℂ → ℂ) i (t : ℂ) => t ^ b i * a i t
  have eq : ∀ a : Fin n → ℂ → ℂ, ∀ y,
      (∑ i, a i (p y) • s i y) = F y *ᵥ fun i => T a i (p y) := by
    intro a y
    rw [col_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [s, T, smul_smul, mul_comm (a i (p y))]
  refine ⟨fun g => (q.iff O ho g).trans ⟨?_, ?_⟩, fun a a' ha ha' he i t ht => ?_⟩
  · rintro ⟨a, ha, h⟩
    let c : Fin n → ℂ → ℂ := fun i t => t ^ (-b i) * a i t
    refine ⟨c, fun i => rev O sub i (a i) (ha i), fun y hy => ?_⟩
    have hc : (fun i => T c i (p y)) = (fun i => a i (p y)) := by
      funext i
      change (p y : ℂ) ^ b i * ((p y : ℂ) ^ (-b i) * a i (p y)) = a i (p y)
      rw [_root_.zpow_neg, ← mul_assoc, mul_inv_cancel₀ (nz i (p y) (sub hy)), one_mul]
    exact (h y hy).trans ((eq c y).trans (congrArg (fun v => F y *ᵥ v) hc)).symm
  · rintro ⟨a, ha, h⟩
    exact ⟨T a, fun i => fwd O sub i _ (ha i), fun y hy => (h y hy).trans (eq a y)⟩
  · apply mul_left_cancel₀ (nz i t (sub ht))
    exact q.uniq O ho (T a) (T a') (fun k => fwd O sub k _ (ha k))
      (fun k => fwd O sub k _ (ha' k)) (fun y hy =>
        (eq a y).symm.trans ((he y hy).trans (eq a' y))) i t ht

/-- **Lemma 7.1.** -/
theorem lemma_bundle_short (H : IsUCov Z p) (hj : IsEnd p j) {δi : deck p} (hδi : IsDinf p j δi) {dz : ℂ → deck p} (hdz : ∀ z ∈ Z, IsLoop p z (dz z)) {Γ : Subgroup (GL (Fin n) ℂ)} [Finite Γ] (ρ : deck p →* Γ)
    (_h1 : ∀ x : Fin n → ℂ, mat (ρ δi) *ᵥ x = x → x = 0) {Cc : Matrix (Fin n) (Fin n) ℂ} (hCc : IsUnit Cc.det) {β : Fin n → ℝ} (hβ : mat (ρ δi) * Cc = Cc * diagonal fun k => Complex.exp (2 * Real.pi * Complex.I * β k)) :
    IsVB p (IsSec ρ j Cc β) ∧ (∃ N : ℤ, IsDeg p (IsSec ρ j Cc β) N ∧ (N : ℝ) = ∑ k, β k - ∑ z ∈ Z, alph (mat (ρ (dz z)))) ∧
    ((∀ k, β k < 0) → ∀ g : Y → Fin n → ℂ, IsSec ρ j Cc β Set.univ g → ∀ y, g y = 0) := by
  classical
  let instΓ : Fintype Γ := Fintype.ofFinite Γ
  choose Ce te hc ht hs hspec using fun z : ℂ => (rpG Γ).spec (ρ (dz z))
  obtain ⟨e, F, φ, K, R, Q⟩ := eigenframes H hj hδi hdz (ρ := ρ)
    (fun z _ => hc z) (fun z _ => hs z) hCc hβ
  have hF : ∀ y, IsUnit (F y).det := fun y => (Q.fr y (p y).2).2.2
  have split : IsSplit p (IsSec ρ j Cc β) (fun i => -e i) F := by
    refine ⟨hF, fun O ho g => ⟨coordinates (g := g) H hj hδi hCc hβ Q (fun z _ => hc z)
      (fun z _ i => (ht z i).2) ho, ?_⟩, ?_⟩
    · rintro ⟨a, ha, he⟩
      exact combination H hj hCc Q (fun z _ i => (ht z i).1) ho ha he
    · intro O ho a a' ha ha' h i
      apply fp_cont ho H (ha i).hol (ha' i).hol
      intro y hy
      have he := congrArg (fun v => (F y)⁻¹ *ᵥ v) (h y hy)
      simp only [mulVec_mulVec, nonsing_inv_mul _ (hF y), one_mulVec] at he
      exact congrFun he i
  refine ⟨bases split, ⟨_, ⟨_, F, split, rfl⟩, ?_⟩, vanish H hj hδi hCc hβ⟩
  have horder := frame_order H hj (fun z _ => hc z) hCc Q
  have heq : ∑ z ∈ Z, alph (mat (ρ (dz z))) = ∑ z ∈ Z, ∑ i, te z i :=
    Finset.sum_congr rfl fun z _ => alph_eq (hc z) (ht z) (hs z)
  rw [heq, ← horder]
  push_cast
  rw [Finset.sum_neg_distrib]
  ring

/-- An entry in a change of frame from a larger twist to a smaller
twist vanishes. This uses the order of just one scalar function. -/
private lemma entry_zero (H : IsUCov Z p) {m l : ℤ} (h : m < l)
    {a b : ℂ → ℂ} (ha : IsO m {∞}ᶜ a)
    (hb : IsO m {((0 : ℂ) : OnePoint ℂ)}ᶜ b)
    (eq : ∀ y, (p y : ℂ) ≠ 0 → (p y : ℂ) ^ l * a (p y) = b (p y)) :
    ∀ t, a t = 0 := by
  obtain ⟨u, hu, he⟩ := hb.inf (by simp)
  have hd : Differentiable ℂ a := fun t =>
    ha.hol.differentiableAt ((fp_open fin_open).mem_nhds (by simp [fp]))
  obtain ⟨d, ed⟩ := Int.eq_ofNat_of_zero_le (a := l - m) (by omega)
  have hd0 : d ≠ 0 := by omega
  have lim := ((tendsto_inv₀_cobounded (α := ℂ)).pow d).mul
    (hu.continuousAt.tendsto.comp (tendsto_inv₀_cobounded (α := ℂ)))
  rw [zero_pow hd0, zero_mul] at lim
  refine entire_zero hd (lim.congr' ?_)
  filter_upwards [he, tendsto_norm_cobounded_atTop.eventually_gt_atTop (max (RZ Z) 0)] with t ht hn
  have h0 : t ≠ 0 := norm_pos_iff.mp ((le_max_right _ _).trans_lt hn)
  have hZ : t ∉ Z := fun h' => (not_lt.mpr (le_RZ h')) ((le_max_left _ _).trans_lt hn)
  obtain ⟨y, hy⟩ := H.surj ⟨t,hZ⟩
  obtain rfl : (p y : ℂ) = t := congrArg Subtype.val hy
  change ((p y : ℂ)⁻¹) ^ d * u (p y : ℂ)⁻¹ = a (p y)
  apply mul_left_cancel₀ (zpow_ne_zero l h0)
  rw [eq y h0, ht, ← mul_assoc, inv_pow, ← zpow_natCast, ← _root_.zpow_neg,
    ← zpow_add₀ h0, show l + -(d : ℤ) = m by omega]

private lemma match_columns (H : IsUCov Z p) {Sec : Set (OnePoint ℂ) → (Y → Fin n → ℂ) → Prop}
    {m l : Fin n → ℤ} {F G : Y → MM} (q : IsSplit p Sec m F) (r : IsSplit p Sec l G) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, l i ≤ m (σ i) := by
  classical
  have scY : SimplyConnectedSpace Y := H.sc
  have finite : ∀ i, Sec {∞}ᶜ (fun y k => G y k i) := by
    intro i
    simpa using scalar_basis (b := fun _ => 0) (finite_shift l) r fin_open i
  choose A ha ea using fun i => (q.iff _ fin_open _).mp (finite i)
  choose B hb eb using fun i => (q.iff _ nz_open _).mp
    (scalar_basis (b := l) (outer_shift l) r nz_open i)
  have hf : ∀ t : ℂ, t ∈ fp {∞}ᶜ := fun t => by simp [fp]
  have zero : ∀ i k, m k < l i → ∀ t, A i k t = 0 := by
    intro i k hi
    refine entry_zero H hi (ha i k) (hb i k) ?_
    intro y hy
    have e : ((p y : ℂ) ^ l i • fun k => G y k i) = F y *ᵥ fun k => B i k (p y) :=
      eb i y (by simpa [fp] using hy)
    rw [ea i y (hf _), ← mulVec_smul] at e
    have v := congrArg (fun x => (F y)⁻¹ *ᵥ x) e
    simp only [mulVec_mulVec, nonsing_inv_mul _ (q.unit y), one_mulVec] at v
    exact congrFun v k
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  let T : MM := Matrix.of fun k i => A i k (p y)
  have eq : G y = F y * T := by
    ext k i
    exact congrFun (ea i y (hf _)) k
  have nz : T.det ≠ 0 := by
    intro h
    apply (r.unit y).ne_zero
    rw [eq, det_mul, h, mul_zero]
  by_contra h
  push Not at h
  apply nz
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  obtain ⟨i, hi⟩ := h σ
  have h0 : T (σ i) i = 0 := zero i (σ i) hi _
  have hp : (∏ k, T (σ k) k) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
  rw [hp, smul_zero]

theorem split_deg_short (H : IsUCov Z p) {Sec : Set (OnePoint ℂ) → (Y → Fin n → ℂ) → Prop} {N N' : ℤ} (h : IsDeg p Sec N) (h' : IsDeg p Sec N') : N = N' := by
  obtain ⟨m, F, q, rfl⟩ := h
  obtain ⟨l, G, r, rfl⟩ := h'
  obtain ⟨σ, hσ⟩ := match_columns H q r
  obtain ⟨τ, hτ⟩ := match_columns H r q
  exact le_antisymm
    ((Finset.sum_le_sum fun i _ => hτ i).trans_eq (Equiv.sum_comp τ l))
    ((Finset.sum_le_sum fun i _ => hσ i).trans_eq (Equiv.sum_comp σ m))

end ShortProofs.S7_1

/-! The statements are the statements of the paper: each theorem has the same type as the theorem for this statement in `Statements.lean` or `Separate.lean`. -/

example : type_of% @StrongParking.lemma_bundle := @ShortProofs.S7_1.lemma_bundle_short
example : type_of% @StrongParking.split_deg := @ShortProofs.S7_1.split_deg_short
