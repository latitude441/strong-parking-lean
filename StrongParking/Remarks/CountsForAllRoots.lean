/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.HilbertSeriesCounts
public import StrongParking.Remarks.S8_5

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Place: Section 11.4, the first proof of Theorem 11.1(3) and (4).

=== PRINTED TEXT
(3) and (4). Take $\lambda = \omega^j$ in (3) and $\lambda = \eta^j$ in (4). It generates the same group as $\omega_0^j$ or $\eta_0^j$, respectively. So by Proposition 11.2 the tuples in question correspond to the zeros $s$ of $A[t^{k+1}-t]$ or of $A[t^{k+1}-1]$ with $\lambda * s = s$. We apply Proposition 11.7, which we prove below from Lemma 5.5 alone, with these fields as $(Q_1, \ldots, Q_n)$. They have the $N_k$ simple zeros of Section 11.2. The weights of the monomials of $Q_i$ are $kh+d_i$ and, respectively, $d_i$ or $d_i-h$, and $\lambda$ has the same power for both weights, because $\lambda^{kh} = 1$ or $\lambda^{(k+1)h} = 1$. So by that proposition the number of these zeros is $\sum_j\lambda^{e_j}$, where the exponents are the weights of certain monomials. By the proof of (2) the sum $\sum_jq^{e_j}$ is the Hilbert series $\mathrm{Cat}^{(k)}(q)$. In (3) the factors of (11.1) with $\lambda^{d_i} \ne 1$ have the value $1$ at $q = \lambda$, because $\lambda^{kh} = 1$, and the others have the value $(kh+d_i)/d_i$. This gives the product.

=== HAND PROOF
(One element, one root) GapHilbert.counts_again proves the counts from Proposition 11.7 for an element c with a regular eigenvector of the eigenvalue e^{-2 pi i/h}, for omega_0 = e^{2 pi i/(kh)} and eta_0 = e^{2 pi i/((k+1)h)}, and for j >= 0: the number is sum_x (omega_0^j)^{wt u_x}, and sum_x q^{wt u_x} is Cat^(k)(q). So it is Cat^(k)(omega_0^j).
(Other roots) Let omega be another primitive root of the same order. A field automorphism tau of C takes omega_0 to omega. The coefficients of Cat^(k) are integers, so tau(Cat^(k)(omega_0^j)) = Cat^(k)(omega^j); the left side is tau of a natural number, so it is this number.
(Negative exponents) A map and its inverse have the same fixed points, and omega^{-1} is also a primitive root.
(Other elements) Let c have a regular eigenvector for a primitive h-th root of unity rho. By Remark 8.5 (Remark85.remark_8_5, for the parameter 1) a field automorphism gives a group W' with (D) for the same h and the same degrees and an isomorphism e of W with W', such that e(c) has a regular eigenvector for e^{-2 pi i/h}. The map e takes the tuples of c to those of e(c), and it commutes with the two rotations. So the numbers of the fixed tuples are the same.
(Product) Let lam = omega^j, so lam^{kh} = 1. In Cat^(k)(q) prod(1 - q^{d_i}) = prod(1 - q^{kh+d_i}) divide both sides by (1 - q/lam)^r, r the number of the i with lam^{d_i} = 1, and put q = lam. The factors with lam^{d_i} not 1 are the same on the two sides, and the others give Cat^(k)(lam) prod d_i = prod (kh + d_i) over the i with lam^{d_i} = 1, that is, with kh | j d_i.

=== STATEMENTS
* counts_all : W a finite irreducible complex reflection group with (D) for h, d its degrees, c an element with a regular eigenvector for a primitive h-th root of unity, k >= 0, P the polynomial Cat^(k)(q). For each primitive root eta of order (k+1)h and each integer j the number of the elements of NC c k that the j-th power of g-hat fixes is P(eta^j). For k = m+1, each primitive root omega of order kh and each integer j the number of the elements of NC c k that g^j fixes is P(omega^j), and it is the product of the (kh + d_i)/d_i over the i such that kh divides j d_i.
The proof uses Propositions 11.2 and 11.7 (through counts_again), Remark 8.5, and the uniqueness of P in Theorem 11.1(2). It does not use Theorem 11.1(3) or (4) (csp_three, csp_four), which have the same statement.

No published theorem is a hypothesis.
The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed text.
* counts_all : SAME, for Theorem 11.1(3) and (4). The polynomial P is given; that it exists is Theorem 11.1(2). The Hilbert series is in GapHilbert.hilbert (module HilbertSeriesCounts).
-/

set_option autoImplicit false

open MvPolynomial Module Matrix
open ComplexParking ComplexParking.Printed
open ComplexParking.Sieve (NC rotH IsCat cat_perm cat_C csp_two)
open ComplexParking.WellGen (IsRegEl)

namespace StrongParking.GapSieve

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

/-- a group with (D) has the data of the setting -/
theorem setting_ex (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) : ∃ f d θ ds last, Setting W f d θ ds last h := by
  classical
  have hcrg := hW
  have hW := hcrg.toIsFinIrr
  obtain ⟨v, hv⟩ := exists_nz hW
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; exact absurd (Subsingleton.elim v 0) hv
    · exact h0
  obtain ⟨f, d, θ, ds, hf, hθ, hd⟩ := hD
  obtain ⟨j, hj⟩ := exists_codeg_zero hW hθ hv
  let σ : Equiv.Perm (Fin n) := Tuple.sort d
  have hm : Monotone (d ∘ σ) := Tuple.monotone_sort d
  let l : Fin n := ⟨n - 1, by omega⟩
  have hl : ∀ i, i ≤ l := by
    intro i
    change i.val ≤ n - 1
    omega
  have ht' : h = (d ∘ σ) l := by
    have h1 := hm (hl (σ.symm j))
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1 ⊢
    have h2 := hd j
    have h3 := hd (σ l)
    omega
  have hf' := WellGen.basicInv_perm hf σ
  have hθ' := fields_change hf' hf hθ
  refine ⟨f ∘ σ, d ∘ σ, θ ∘ σ, ds ∘ σ, l, hcrg, hf', ?_, hl, hm, ht', fun i => hd (σ i)⟩
  refine ⟨fun i => hθ'.hom (σ i), fun i => hθ'.equiv (σ i), fun F hF => ?_⟩
  obtain ⟨a, ha⟩ := hθ'.gen F hF
  refine ⟨a ∘ σ, fun i => ?_⟩
  rw [ha]
  exact (Equiv.sum_comp σ fun j => aeval (f ∘ σ) (a j) * θ j i).symm

theorem normalize {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}
    (S : Setting W f d θ ds last h) {z : ℂ} (hz : IsPrimitiveRoot z h) {c : W} (hc : HasReg W z c) :
    ∃ v, mat c *ᵥ v = z • v ∧ Pm f v = en last := by
  obtain ⟨u, hu, hcu⟩ := hc
  obtain ⟨hlo, htop, -⟩ := (lemma_springer S hz).2 c u hu hcu
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (eval u (f last))⁻¹ S.h_pos
  refine ⟨a • u, by rw [mulVec_smul, hcu, smul_comm], ?_⟩
  funext i
  rw [Pm, NCL.Dat.hom_eval (S.inv.hom i)]
  by_cases hi : i = last
  · subst i
    rw [← S.top, ha, inv_mul_cancel₀ htop, en, Pi.single_eq_same]
  · rw [hlo i (lt_of_le_of_ne (S.le_last i) hi), mul_zero, en, Pi.single_eq_of_ne hi]

/-- one element and one root of unity: `counts_again` with the polynomial `P` -/
theorem special (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {d : Fin n → ℕ} (hd : IsDegrees W d) {c : W}
    (hc : HasReg W (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ c) (k : ℕ) {P : Polynomial ℕ} (hP : IsCat d h k P) :
    (∀ j : ℕ, ({t | t ∈ NC c k ∧ (rotH c ^ j) t = t}.ncard : ℂ) = P.eval₂ (Nat.castRingHom ℂ) (Complex.exp (2 * Real.pi * Complex.I / ((k + 1 : ℕ) * h)) ^ j)) ∧
    ∀ m : ℕ, k = m + 1 → ∀ j : ℕ, ({t | t ∈ NC c (m + 1) ∧ (Sieve.rotG c ^ j) t = t}.ncard : ℂ) = P.eval₂ (Nat.castRingHom ℂ) (Complex.exp (2 * Real.pi * Complex.I / ((m + 1 : ℕ) * h)) ^ j) := by
  classical
  obtain ⟨f, d', θ, ds, last, S⟩ := setting_ex hW hD
  obtain ⟨⟨M0, M1⟩, hM, -⟩ := pencil_exists S
  obtain ⟨v, hcv, hv⟩ := normalize S (Complex.isPrimitiveRoot_exp h S.h_pos.ne').inv hc
  obtain ⟨F, hF, -⟩ := apsi_ex S hM (Polynomial.X ^ (k + 1))
  obtain ⟨N, u, -, -, h1, h2, h3⟩ := GapHilbert.counts_again S hM hcv hv k (F := F) (fun s => by rw [hF s, Apsi_X])
  obtain ⟨s, hs⟩ := degrees_perm hW hd ⟨f, S.inv⟩
  have h4 : P = ∑ x, Polynomial.X ^ ComplexParking.WBez.wt d' (u x) := (csp_two hW hD hd k).unique hP ((cat_perm s hs _).mpr h1)
  have h5 : ∀ x : ℂ, P.eval₂ (Nat.castRingHom ℂ) x = ∑ y, x ^ ComplexParking.WBez.wt d' (u y) := fun x => by
    rw [h4, Polynomial.eval₂_finsetSum]
    exact Finset.sum_congr rfl fun y _ => by rw [Polynomial.eval₂_X_pow]
  exact ⟨fun j => by rw [h2, h5], fun m hm j => by rw [h3 m hm, h5]⟩

/-- the value at another primitive root of the same order -/
theorem other_root {N : ℕ} (hN : 0 < N) {a b : ℂ} (ha : IsPrimitiveRoot a N) (hb : IsPrimitiveRoot b N) {P : Polynomial ℕ} {r j : ℕ}
    (h : (r : ℂ) = P.eval₂ (Nat.castRingHom ℂ) (a ^ j)) : (r : ℂ) = P.eval₂ (Nat.castRingHom ℂ) (b ^ j) := by
  obtain ⟨τ, hτ⟩ := NCAut.exists_aut hN ha hb
  have h6 := Polynomial.hom_eval₂ P (Nat.castRingHom ℂ) (τ : ℂ →+* ℂ) (a ^ j)
  have h7 : (τ : ℂ →+* ℂ).comp (Nat.castRingHom ℂ) = Nat.castRingHom ℂ := RingHom.ext fun x => by simp
  rw [← h, h7, map_natCast] at h6
  rw [h6]
  congr 1
  change τ (a ^ j) = _
  rw [map_pow, hτ]

/-- from natural to integral exponents -/
theorem int_exp {X : Type*} (S : Set X) (g : Equiv.Perm X) {N : ℕ} {P : Polynomial ℕ}
    (H : ∀ ω : ℂ, IsPrimitiveRoot ω N → ∀ j : ℕ, ({t | t ∈ S ∧ (g ^ j) t = t}.ncard : ℂ) = P.eval₂ (Nat.castRingHom ℂ) (ω ^ j)) {ω : ℂ} (hω : IsPrimitiveRoot ω N) (j : ℤ) :
    ({t | t ∈ S ∧ (g ^ j) t = t}.ncard : ℂ) = P.eval₂ (Nat.castRingHom ℂ) (ω ^ j) := by
  obtain ⟨m, rfl | rfl⟩ := j.eq_nat_or_neg
  · simpa only [zpow_natCast] using H ω hω m
  · have h1 : {t | t ∈ S ∧ (g ^ (-(m : ℤ))) t = t} = {t | t ∈ S ∧ (g ^ m) t = t} := Set.ext fun t => by
      refine and_congr_right fun _ => ?_
      rw [_root_.zpow_neg, zpow_natCast, Equiv.Perm.inv_eq_iff_eq, eq_comm]
    rw [h1, H ω⁻¹ hω.inv m, _root_.zpow_neg, zpow_natCast, inv_pow]

/-- a bijection that commutes with two maps keeps the numbers of the fixed points -/
theorem carry {X Y : Type*} {S : Set X} {S' : Set Y} {F : X → Y} (hF : Set.BijOn F S S') (hF' : Function.Injective F) {g : Equiv.Perm X} {g' : Equiv.Perm Y} (h : ∀ v, F (g v) = g' (F v)) (j : ℕ) :
    {t | t ∈ S ∧ (g ^ j) t = t}.ncard = {t | t ∈ S' ∧ (g' ^ j) t = t}.ncard := by
  have h1 : ∀ v, F ((g ^ j) v) = (g' ^ j) (F v) := by
    induction j with
    | zero => intro v; simp
    | succ j ih => intro v; rw [pow_succ, pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, h]
  have h2 : {t | t ∈ S' ∧ (g' ^ j) t = t} = F '' {t | t ∈ S ∧ (g ^ j) t = t} := by
    ext y
    constructor
    · rintro ⟨hy, h3⟩
      obtain ⟨x, hx, rfl⟩ := hF.2.2 hy
      exact ⟨x, ⟨hx, hF' (by rw [h1, h3])⟩, rfl⟩
    · rintro ⟨x, ⟨hx, h3⟩, rfl⟩
      exact ⟨hF.1 hx, by rw [← h1, h3]⟩
  rw [h2, Set.ncard_image_of_injective _ hF']

/-- the value of `Cat^(k)(q)` at a root of unity as a product -/
theorem product {d : Fin n → ℕ} (hd : ∀ i, 0 < d i) {h k : ℕ} {P : Polynomial ℕ} (hP : IsCat d h k P) {lam : ℂ} (hl : lam ≠ 0) (hlam : lam ^ (k * h) = 1) [DecidablePred fun i => lam ^ d i = 1] :
    P.eval₂ (Nat.castRingHom ℂ) lam = ((∏ i with lam ^ d i = 1, (((k : ℚ) * h + d i) / d i) : ℚ) : ℂ) := by
  classical
  have h1 : ∀ i, lam ^ (k * h + d i) = lam ^ d i := fun i => by rw [pow_add, hlam, one_mul]
  obtain ⟨-, -, h2⟩ := ComplexParking.CatEval.val hl hd (fun i => by have := hd i; omega : ∀ i, 0 < k * h + d i) (cat_C hP)
  have h3 := h2 (Fintype.card_congr (Equiv.subtypeEquivRight fun i => by rw [h1]))
  have h4 : ∏ i : {i // lam ^ (k * h + d i) = 1}, ((k * h + d i : ℕ) : ℂ) = ∏ i : {i // lam ^ d i = 1}, ((k * h + d i : ℕ) : ℂ) :=
    Fintype.prod_equiv (Equiv.subtypeEquivRight fun i => by rw [h1]) _ _ fun i => rfl
  have h5 : ∏ i : {i // ¬ lam ^ (k * h + d i) = 1}, (1 - lam ^ (k * h + d i)) = ∏ i : {i // ¬ lam ^ d i = 1}, (1 - lam ^ d i) :=
    Fintype.prod_equiv (Equiv.subtypeEquivRight fun i => by rw [h1]) _ _ fun i => by rw [h1]; rfl
  rw [h4, h5, ← mul_assoc] at h3
  have h6 : ∏ i : {i // ¬ lam ^ d i = 1}, (1 - lam ^ d i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (Ne.symm i.2)
  have h7 := mul_right_cancel₀ h6 h3
  have h8 : (∏ i : {i // lam ^ d i = 1}, (d i : ℂ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (hd i).ne'
  have h9 : (∏ i with lam ^ d i = 1, (((k : ℚ) * h + d i) / d i)) = ∏ i : {i // lam ^ d i = 1}, (((k : ℚ) * h + d i) / d i) := Finset.prod_subtype _ (fun i => by simp) _
  rw [h9, ← Polynomial.eval_map, eq_div_of_mul_eq h8 h7]
  push_cast
  rw [Finset.prod_div_distrib]

/-- **The first proof of Theorem 11.1 (3) and (4), from Proposition 11.7, for all roots of unity, all exponents and all elements `c` of the theorem.** -/
theorem counts_all (hW : IsCRG W) {h : ℕ} (hD : IsDuality W h) {d : Fin n → ℕ} (hd : IsDegrees W d) {c : W}
    (hc : ∃ ρ, IsPrimitiveRoot ρ h ∧ IsRegEl c ρ) (k : ℕ) {P : Polynomial ℕ} (hP : IsCat d h k P) :
    (∀ η : ℂ, IsPrimitiveRoot η ((k + 1) * h) → ∀ j : ℤ,
      ({t | t ∈ NC c k ∧ (rotH c ^ j) t = t}.ncard : ℂ) = P.eval₂ (Nat.castRingHom ℂ) (η ^ j)) ∧
    ∀ m : ℕ, k = m + 1 → ∀ ω : ℂ, IsPrimitiveRoot ω ((m + 1) * h) → ∀ j : ℤ,
      ({t | t ∈ NC c (m + 1) ∧ (Sieve.rotG c ^ j) t = t}.ncard : ℂ) = P.eval₂ (Nat.castRingHom ℂ) (ω ^ j) ∧
      ({t | t ∈ NC c (m + 1) ∧ (Sieve.rotG c ^ j) t = t}.ncard : ℚ) = ∏ i with (((m + 1) * h : ℕ) : ℤ) ∣ j * d i, ((((m + 1 : ℕ) : ℚ) * h + d i) / d i) := by
  classical
  obtain ⟨ρ, hρ, v, hv, hcv⟩ := hc
  have hh := duality_pos hW.toIsFinIrr hD
  have hr : IsPrimitiveRoot ρ⁻¹ ((0 + 1) * h) := by rw [zero_add, one_mul]; exact hρ.inv
  obtain ⟨⟨τ, hτ⟩, h1⟩ := Remark85.remark_8_5 hW hD 0 hr (c := c) ⟨v, hv, by rw [zero_add, pow_one, inv_inv]; exact hcv⟩
  obtain ⟨W', e, -, h2, h3, h4, -, h5, h6, -, h7⟩ := h1 τ hτ
  rw [h6] at h5
  obtain ⟨s1, s2⟩ := special h2 h3 (h4 d hd) h5 k hP
  have hinj : ∀ q : ℕ, Function.Injective (fun (v : Fin (q + 1) → W) i => e (v i)) := fun q v v' h8 => funext fun i => e.injective (congrFun h8 i)
  have hpr : ∀ q : ℕ, IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / ((q + 1 : ℕ) * h))) ((q + 1) * h) := fun q => by
    have := Complex.isPrimitiveRoot_exp ((q + 1) * h) (by positivity)
    rwa [Nat.cast_mul] at this
  refine ⟨fun η hη j => ?_, ?_⟩
  · refine int_exp (NC c k) (rotH c) (fun ω hω j => ?_) hη j
    rw [carry (h7 k).1 (hinj k) (h7 k).2.1 j]
    exact other_root (by positivity) (hpr k) hω (s1 j)
  · rintro m rfl ω hω j
    have a1 : ({t | t ∈ NC c (m + 1) ∧ (Sieve.rotG c ^ j) t = t}.ncard : ℂ) = P.eval₂ (Nat.castRingHom ℂ) (ω ^ j) := by
      refine int_exp (NC c (m + 1)) (Sieve.rotG c) (fun ω hω j => ?_) hω j
      rw [carry (h7 (m + 1)).1 (hinj (m + 1)) (fun v => Remark85.rotG_iso e c v) j]
      exact other_root (by positivity) (hpr m) hω (s2 m rfl j)
    refine ⟨a1, ?_⟩
    have hN : (m + 1) * h ≠ 0 := by positivity
    have hpos : ∀ i, 0 < d i := fun i => by
      obtain ⟨f, d', θ, ds, last, S⟩ := setting_ex hW hD
      obtain ⟨s, hs⟩ := degrees_perm hW ⟨f, S.inv⟩ hd
      rw [hs]; exact (inv_facts S).2.2.2 _
    have a2 : (ω ^ j) ^ ((m + 1) * h) = 1 := by rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, hω.pow_eq_one, _root_.one_zpow]
    have a3 := a1.trans (product hpos hP (zpow_ne_zero j (hω.ne_zero hN)) a2)
    have a4 : ({t | t ∈ NC c (m + 1) ∧ (Sieve.rotG c ^ j) t = t}.ncard : ℚ) = ∏ i with (ω ^ j) ^ d i = 1, ((((m + 1 : ℕ) : ℚ) * h + d i) / d i) := by exact_mod_cast a3
    rw [a4]
    refine Finset.prod_congr (Finset.filter_congr fun i _ => ?_) fun _ _ => rfl
    rw [← hω.zpow_eq_one_iff_dvd, ← zpow_natCast, ← _root_.zpow_mul]

end StrongParking.GapSieve
