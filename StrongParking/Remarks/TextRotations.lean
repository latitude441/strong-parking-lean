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

Paper: "The Strong Parking Conjecture for reflection groups".

=== PRINTED TEXT
* Section 11, first paragraph (multichains) :
Put $p_i \coloneqq v_0v_1 \cdots v_{i-1}$. By the proof of Proposition A.3 in Appendix A the map $(v_0, \ldots, v_k) \mapsto (p_1, \ldots, p_k)$ is a bijection from $\mathrm{NC}^{(k)}$ onto the set of multichains $p_1 \le \cdots \le p_k$ in the poset $[1,c]$ of noncrossing partitions.
* Section 11.1 with (11.4) (rotations) :
An element of $\mathrm{NC}^{(k)}$ is determined by its last $k$ entries. So $g^k$ and $\hat g^{k+1}$ are the conjugation of all entries by $c$. The element $c^h$ fixes a regular vector, so $c^h = 1$. So
\begin{equation}
g^{kh} = 1, \qquad \hat g^{(k+1)h} = 1 .
\end{equation}

=== HAND PROOF
rotations. For ghat: j steps move the entries j places and conjugate by c each entry that passes the end (rotH_pow, by induction on j). After k+1 steps each entry has passed the end once, so ghat^(k+1) is the conjugation of all entries by c. The last k entries of g(v) are ghat of the last k entries of v, so g^k conjugates the last k entries by c. The product of g(v) is again c, so the first entry is also conjugated by c, because v_0 = c (v_1 .. v_k)^(-1). If c x = r x with a regular x and r^h = 1, then c^h fixes x, so c^h = 1. The h-th power of the conjugation by c is the conjugation by c^h = 1.
multichains. Let v be in NC^(k) and p_i = v_0 .. v_(i-1). By subadditivity l(p_i) <= l(v_0) + .. + l(v_(i-1)) and l(p_i^(-1) c) <= the sum of the other lengths. The total is l(c) = n, so there is equality everywhere, and p_i <= p_j <= c for i <= j. The entries are v_0 = p_1, v_i = p_i^(-1) p_(i+1), v_k = p_k^(-1) c, so the map is injective. For a multichain define v by these formulas. The product is c, and the lengths telescope to l(c).

=== STATEMENTS
* multichains: for W finite irreducible with (D) and c with a regular eigenvector for a primitive h-th root of unity, and every k >= 0, the map v -> (p_1, .., p_k) is a bijection from NC^(k) onto the set of the tuples with p_i <= c for all i and p_i <= p_j for i <= j. absLe is the absolute order. For k = 0 the target has one element.
* rotations: g^k and ghat^(k+1) are the conjugation of all entries by c on NC^(k), c^h = 1, g^(kh) = 1 and ghat^((k+1)h) = 1 on NC^(k). For g the number k is m + 1.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed sentence.
* multichains : SAME.
* rotations : SAME. That g and ghat map NC^(k) to itself is not a clause; it is TextClaims.rotations_maps in TextRotationMaps.
-/

set_option autoImplicit false
set_option linter.all false

namespace StrongParking.TextClaims

open MvPolynomial Module Matrix
open ComplexParking ComplexParking.Sieve
open NCL NCL.CRG
open WellGen (IsRegEl)

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {h : ℕ} {ρ : ℂ} {c : W}

/-! ## The two rotations -/

theorem rotH_pow (c : W) {k : ℕ} (v : Fin (k + 1) → W) : ∀ j ≤ k + 1, ∀ (i : ℕ) (hi : i < k + 1),
    ((rotH c ^ j) v) ⟨i, hi⟩ = if h : j ≤ i then v ⟨i - j, by omega⟩ else c * v (Fin.ofNat (k + 1) (k + 1 - j + i)) * c⁻¹ := by
  intro j
  induction j with
  | zero => intro _ i hi; simp
  | succ j ih =>
    intro hj i hi
    rw [pow_succ', Equiv.Perm.mul_apply]
    rcases i with _ | i
    · have h1 := ih (by omega) k (by omega)
      rw [dif_pos (by omega : j ≤ k)] at h1
      change c * ((rotH c ^ j) v) (Fin.last k) * c⁻¹ = _
      rw [dif_neg (by omega)]
      refine congrArg (fun a => c * a * c⁻¹) (h1.trans (congrArg v (Fin.ext ?_)))
      simp only [Fin.ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have h1 := ih (by omega) i (by omega)
      change ((rotH c ^ j) v) ⟨i, _⟩ = _
      rw [h1]
      by_cases hij : j ≤ i
      · rw [dif_pos hij, dif_pos (by omega)]; congr 2; omega
      · rw [dif_neg hij, dif_neg (by omega)]
        refine congrArg (fun a => c * v a * c⁻¹) (Fin.ext ?_)
        simp only [Fin.ofNat]; congr 1; omega

/-- `ĝ^(k+1)` is the conjugation of all entries by `c`, for each tuple. -/
theorem rotH_pow_conj (c : W) {k : ℕ} (v : Fin (k + 1) → W) : (rotH c ^ (k + 1)) v = fun i => c * v i * c⁻¹ := by
  funext ⟨i, hi⟩
  rw [rotH_pow c v (k + 1) le_rfl i hi, dif_neg (by omega)]
  refine congrArg (fun a => c * v a * c⁻¹) (Fin.ext ?_)
  simp only [Fin.ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem rotG_tail (c : W) {m : ℕ} (v : Fin (m + 2) → W) : Fin.tail (rotG c v) = rotH c (Fin.tail v) := rfl

theorem rotG_tail_pow (c : W) {m : ℕ} (v : Fin (m + 2) → W) (j : ℕ) : Fin.tail ((rotG c ^ j) v) = (rotH c ^ j) (Fin.tail v) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply, rotG_tail, ih, pow_succ', Equiv.Perm.mul_apply]

theorem prod_tail {k : ℕ} (v : Fin (k + 1) → W) : (List.ofFn v).prod = v 0 * (List.ofFn (Fin.tail v)).prod := by
  rw [List.ofFn_succ, List.prod_cons]; rfl

theorem prod_last {k : ℕ} (v : Fin (k + 1) → W) : (List.ofFn v).prod = (List.ofFn (Fin.init v)).prod * v (Fin.last k) := by
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]; rfl

theorem rotG_prod {m : ℕ} {v : Fin (m + 2) → W} (hv : (List.ofFn v).prod = c) : (List.ofFn (rotG c v)).prod = c := by
  rw [prod_tail, rotG_tail, prod_tail]
  change (c * v (Fin.last _) * c⁻¹ * v 0 * (c * v (Fin.last _) * c⁻¹)⁻¹) * (c * v (Fin.last _) * c⁻¹ * (List.ofFn (Fin.init (Fin.tail v))).prod) = c
  have h1 := prod_tail v
  rw [prod_last (Fin.tail v), hv] at h1
  have h2 : Fin.tail v (Fin.last m) = v (Fin.last _) := rfl
  rw [h2] at h1
  have h3 : v 0 * (List.ofFn (Fin.init (Fin.tail v))).prod = c * (v (Fin.last _))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc]; exact h1.symm
  calc _ = c * v (Fin.last _) * c⁻¹ * (v 0 * (List.ofFn (Fin.init (Fin.tail v))).prod) := by group
    _ = c := by rw [h3]; group

/-- `g^k` is the conjugation of all entries by `c`, for each tuple with the product `c`. -/
theorem rotG_pow_conj {m : ℕ} {v : Fin (m + 2) → W} (hv : (List.ofFn v).prod = c) : (rotG c ^ (m + 1)) v = fun i => c * v i * c⁻¹ := by
  have hp : ∀ j, (List.ofFn ((rotG c ^ j) v)).prod = c := by
    intro j
    induction j with
    | zero => exact hv
    | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact rotG_prod ih
  have ht : Fin.tail ((rotG c ^ (m + 1)) v) = fun i => c * Fin.tail v i * c⁻¹ := by rw [rotG_tail_pow, rotH_pow_conj]
  have hprod : (List.ofFn fun i => c * Fin.tail v i * c⁻¹).prod = c * (List.ofFn (Fin.tail v)).prod * c⁻¹ := by
    have := map_list_prod (MulAut.conj c) (List.ofFn (Fin.tail v))
    rw [List.map_ofFn] at this
    simpa [MulAut.conj_apply, Function.comp_def] using this.symm
  have h1 := hp (m + 1)
  rw [prod_tail, ht, hprod] at h1
  have h2 := prod_tail v
  rw [hv] at h2
  refine funext fun i => Fin.cases ?_ (fun i => congrFun ht i) i
  have h3 : (List.ofFn (Fin.tail v)).prod = (v 0)⁻¹ * c := by rw [eq_inv_mul_iff_mul_eq]; exact h2.symm
  rw [h3] at h1
  calc _ = c * (c * ((v 0)⁻¹ * c) * c⁻¹)⁻¹ := eq_mul_inv_of_mul_eq h1
    _ = c * v 0 * c⁻¹ := by group

/-- `c^h = 1`, because `c^h` fixes a regular vector. -/
theorem c_pow_h (hW : IsCRG W) (hD : IsDuality W h) (hc : ∃ ρ, IsPrimitiveRoot ρ h ∧ IsRegEl c ρ) : c ^ h = 1 := by
  obtain ⟨ρ, hρ, hr⟩ := hc
  obtain ⟨v, hv, hcv⟩ := (WellGen.isCox_of_regEl hW hD hρ hr).toCoxC hW |>.reg
  refine hv _ ?_
  rw [Galois.reg_pow_vec hcv, hρ.pow_eq_one, one_smul]

theorem conj_iter (c : W) {k : ℕ} (F : Equiv.Perm (Fin k → W)) (P : (Fin k → W) → Prop) (hF : ∀ v, P v → F v = fun i => c * v i * c⁻¹) (hP : ∀ v, P v → P (F v)) {v : Fin k → W} (hv : P v)
    (j : ℕ) : (F ^ j) v = fun i => c ^ j * v i * (c ^ j)⁻¹ := by
  have : P ((F ^ j) v) ∧ (F ^ j) v = fun i => c ^ j * v i * (c ^ j)⁻¹ := by
    induction j with
    | zero => exact ⟨hv, by simp⟩
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      refine ⟨hP _ ih.1, ?_⟩
      rw [hF _ ih.1, ih.2]; funext i; rw [pow_succ']; group
  exact this.2

/-- **Section 11.1**, the text with the equation for the orders: `k = m + 1` for the first rotation `g`. -/
theorem rotations (hW : IsCRG W) (hD : IsDuality W h) (hc : ∃ ρ, IsPrimitiveRoot ρ h ∧ IsRegEl c ρ) :
    (∀ (m : ℕ), ∀ v ∈ NC c (m + 1), (rotG c ^ (m + 1)) v = fun i => c * v i * c⁻¹) ∧ (∀ (k : ℕ), ∀ v ∈ NC c k, (rotH c ^ (k + 1)) v = fun i => c * v i * c⁻¹) ∧ c ^ h = 1 ∧
    (∀ (m : ℕ), ∀ v ∈ NC c (m + 1), (rotG c ^ ((m + 1) * h)) v = v) ∧ ∀ (k : ℕ), ∀ v ∈ NC c k, (rotH c ^ ((k + 1) * h)) v = v := by
  have h1 := c_pow_h hW hD hc
  refine ⟨fun m v hv => rotG_pow_conj hv.1, fun k v _ => rotH_pow_conj c v, h1, fun m v hv => ?_, fun k v _ => ?_⟩
  · rw [pow_mul, conj_iter c (rotG c ^ (m + 1)) (fun v => (List.ofFn v).prod = c) (fun v hv => rotG_pow_conj hv) (fun v hv => ?_) hv.1 h, h1]
    · simp
    · have : ∀ j, (List.ofFn ((rotG c ^ j) v)).prod = c := by
        intro j
        induction j with
        | zero => exact hv
        | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact rotG_prod ih
      exact this _
  · rw [pow_mul, conj_iter c (rotH c ^ (k + 1)) (fun _ => True) (fun v _ => rotH_pow_conj c v) (fun _ _ => trivial) trivial h, h1]
    simp

/-! ## The multichains -/

theorem rlen_fin (hW : IsCRG W) (w : W) : rlen w ≠ ⊤ := by
  haveI := hW.finite
  have hw : w ∈ Subgroup.closure {r : W | IsRefl r} := by rw [hW.gen]; trivial
  induction hw using Subgroup.closure_induction with
  | mem x hx => exact ne_top_of_le_ne_top (by simp) (rlen_le (l := [x]) (by simpa using hx) (by simp))
  | one => exact ne_top_of_le_ne_top (by simp) (rlen_le (w := (1 : W)) (l := []) (by simp) (by simp))
  | mul x y _ _ hx hy => exact ne_top_of_le_ne_top (by simp [hx, hy]) (CoxC.rlen_mul x y)
  | inv x _ hx => rwa [rlen_inv]

/-- **Section 11, first paragraph.** `(v_0, .., v_k) ↦ (p_1, .., p_k)`, `p_i = v_0 .. v_(i-1)`, is a bijection from `NC^(k)` onto the multichains `p_1 ≤ .. ≤ p_k` in `[1, c]`. -/
theorem multichains (hW : IsCRG W) (hD : IsDuality W h) (hc : ∃ ρ, IsPrimitiveRoot ρ h ∧ IsRegEl c ρ) (k : ℕ) :
    Set.BijOn (fun (v : Fin (k + 1) → W) (i : Fin k) => pprod v ((i : ℕ) + 1)) (NC c k)
      {p | (∀ i, absLe (p i) c) ∧ ∀ i j, i ≤ j → absLe (p i) (p j)} := by
  haveI := hW.finite
  obtain ⟨ρ, hρ, hr⟩ := hc
  have hlc : rlen c = n := ((WellGen.isCox_of_regEl hW hD hρ hr).toCoxC hW).rlen_c hW.toIsFinIrr (duality_pos hW.toIsFinIrr hD)
  let l : W → ℕ := fun w => (rlen w).toNat
  have hl : ∀ w, rlen w = (l w : ℕ∞) := fun w => (ENat.coe_toNat (rlen_fin hW w)).symm
  have hmul : ∀ a b : W, l (a * b) ≤ l a + l b := fun a b => by
    have := CoxC.rlen_mul a b; rw [hl, hl, hl] at this; exact_mod_cast this
  have hle : ∀ a b : W, absLe a b ↔ l a + l (a⁻¹ * b) = l b := fun a b => by
    rw [absLe, hl, hl, hl]; exact_mod_cast Iff.rfl
  have hc' : l c = n := by have := hlc; rw [hl] at this; exact_mod_cast this
  have h1 : l 1 = 0 := by have := rlen_le (w := (1 : W)) (l := []) (by simp) (by simp); rw [hl] at this; simpa using this
  have hNC : ∀ v : Fin (k + 1) → W, v ∈ NC c k ↔ pprod v (k + 1) = c ∧ ∑ i, l (v i) = n := fun v => by
    rw [pprod_all]; refine and_congr_right fun _ => ?_
    simp only [hl]; exact_mod_cast Iff.rfl
  -- the segments
  have hseg : ∀ (v : Fin (k + 1) → W) (a b : ℕ), a ≤ b → (hb : b ≤ k + 1) →
      l ((pprod v a)⁻¹ * pprod v b) + ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => (i : ℕ) < a), l (v i) ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => (i : ℕ) < b), l (v i) := by
    intro v a b hab
    induction b, hab using Nat.le_induction with
    | base => intro _; simp [h1]
    | succ b hab ih =>
      intro hb
      have h2 := pprod_succ v ⟨b, by omega⟩
      have h3 : (Finset.univ.filter fun i : Fin (k + 1) => (i : ℕ) < b + 1) = insert ⟨b, by omega⟩ (Finset.univ.filter fun i : Fin (k + 1) => (i : ℕ) < b) := by
        ext i; simp [Fin.ext_iff]; omega
      rw [h3, Finset.sum_insert (by simp)]
      have h4 := ih (by omega)
      have h5 := hmul ((pprod v a)⁻¹ * pprod v b) (v ⟨b, by omega⟩)
      simp only at h2
      rw [mul_assoc, ← h2] at h5
      omega
  have hall : ∀ v : Fin (k + 1) → W, (Finset.univ.filter fun i : Fin (k + 1) => (i : ℕ) < k + 1) = Finset.univ := fun v => by ext i; simp; omega
  have hzero : ∀ v : Fin (k + 1) → W, (Finset.univ.filter fun i : Fin (k + 1) => (i : ℕ) < 0) = ∅ := fun v => by ext i; simp
  have hchain : ∀ v ∈ NC c k, ∀ a b, a ≤ b → b ≤ k + 1 → absLe (pprod v a) (pprod v b) := by
    intro v hv a b hab hb
    obtain ⟨hp, hs⟩ := (hNC v).mp hv
    rw [hle]
    have e1 := hseg v 0 a (by omega) (by omega)
    have e2 := hseg v a b hab hb
    have e3 := hseg v b (k + 1) hb le_rfl
    have e5 := hseg v 0 b (by omega) hb
    rw [hzero v, Finset.sum_empty, pprod_zero, inv_one, one_mul] at e1 e5
    rw [hall v, hs, hp] at e3
    have e4 := hmul (pprod v b) ((pprod v b)⁻¹ * c)
    have e6 := hmul (pprod v a) ((pprod v a)⁻¹ * pprod v b)
    rw [mul_inv_cancel_left] at e4 e6
    omega
  refine ⟨fun v hv => ⟨fun i => ?_, fun i j hij => hchain v hv _ _ (by simpa using hij) (by omega)⟩, fun v hv v' hv' H => ?_, fun p hp => ?_⟩
  · have := hchain v hv (i + 1) (k + 1) (by omega) le_rfl
    rwa [((hNC v).mp hv).1] at this
  · have e : ∀ j ≤ k + 1, pprod v j = pprod v' j := by
      intro j hj
      rcases j with _ | j
      · rw [pprod_zero, pprod_zero]
      · by_cases hjk : j < k
        · exact congrFun H ⟨j, hjk⟩
        · obtain rfl : j = k := by omega
          rw [((hNC v).mp hv).1, ((hNC v').mp hv').1]
    funext i
    rw [← pprod_inv v i, ← pprod_inv v' i, e _ (by omega), e _ (by omega)]
  · obtain ⟨hp1, hp2⟩ := hp
    let q : ℕ → W := fun j => if j = 0 then 1 else if hj : j - 1 < k then p ⟨j - 1, hj⟩ else c
    have q0 : q 0 = 1 := rfl
    have q1 : ∀ i : Fin k, q (i + 1) = p i := fun i => by simp [q]
    have q2 : q (k + 1) = c := by simp [q]
    let v : Fin (k + 1) → W := fun i => (q i)⁻¹ * q (i + 1)
    have hq : ∀ j ≤ k + 1, pprod v j = q j := by
      intro j
      induction j with
      | zero => intro _; rw [pprod_zero, q0]
      | succ j ih =>
        intro hj
        have := pprod_succ v ⟨j, by omega⟩
        simp only at this
        rw [this, ih (by omega)]; exact mul_inv_cancel_left _ _
    have hstep : ∀ i : Fin (k + 1), l (q i) + l (v i) = l (q (i + 1)) := by
      rintro ⟨i, hi⟩
      change l (q i) + l ((q i)⁻¹ * q (i + 1)) = l (q (i + 1))
      rcases i with _ | i
      · rw [q0, h1]; simp
      · have hik : i < k := by omega
        rw [q1 ⟨i, hik⟩]
        by_cases h2 : i + 1 < k
        · rw [q1 ⟨i + 1, h2⟩]; exact (hle _ _).mp (hp2 _ _ (by simp))
        · have : i + 1 = k := by omega
          rw [this, q2]; exact (hle _ _).mp (hp1 _)
    have hsum : ∑ i, l (v i) = n := by
      have e1 : ∀ j ≤ k + 1, ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => (i : ℕ) < j), l (v i) = l (q j) := by
        intro j
        induction j with
        | zero => intro _; rw [hzero v, Finset.sum_empty, q0, h1]
        | succ b ih =>
          intro hb
          have h3 : (Finset.univ.filter fun i : Fin (k + 1) => (i : ℕ) < b + 1) = insert ⟨b, by omega⟩ (Finset.univ.filter fun i : Fin (k + 1) => (i : ℕ) < b) := by
            ext i; simp [Fin.ext_iff]; omega
          rw [h3, Finset.sum_insert (by simp), ih (by omega), add_comm]; exact hstep ⟨b, by omega⟩
      have := e1 (k + 1) le_rfl
      rwa [hall v, q2, hc'] at this
    refine ⟨v, (hNC v).mpr ⟨by rw [hq _ le_rfl, q2], hsum⟩, funext fun i => ?_⟩
    change pprod v (i + 1) = p i
    rw [hq _ (by omega), q1]

end StrongParking.TextClaims
