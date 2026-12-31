/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.ShortProofs.AppendixBNotReduced
public import StrongParking.Remarks.TextOnlyMap

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Place: the paper "The Strong Parking Conjecture for reflection groups".

=== PRINTED TEXT
Lemma 8.6:
Let $T$ be a system, let $v \in V^T$, and let $a$ be the dimension of $\ker(dT(v)-\operatorname{id})$. Then $\operatorname{mult}(v) \ge 2^a$.

Proposition B.3:
Let $n \ge 3$ and $k \ge 1$.
(1) The linear form $\Upsilon$ is not $0$ on $\mathcal A$, so $\mathcal H_v$ is a hyperplane of $\mathcal A$.
(2) $\mathcal H_v$ contains a system.
(3) Every system $T \in \mathcal H_v$ has a fixed point $y = sv$ with $s \ne 0$. There are at least $nkh$ different points $\omega^jwy$ with $w \in W$ and $j \in \mathbb Z$, each of them is a fixed point of $T$ of multiplicity at least $2^{n-1}$, and
$$|V^T| \le (kh+1)^n - (2^{n-1}-1)\,nkh .$$

Text after Proposition B.3:
If there are $N$ different points $\omega^jwy$, then the last step of the proof of (3) gives the bound $(kh+1)^n - (2^{n-1}-1)N$.

=== HAND PROOF
(a) Let K be the kernel of the map from C[V] to the local ring at v of the quotient by the ideal of T - id; its codimension is mult(v). Choose coordinates y_1, ..., y_n at v such that y_1, ..., y_a are coordinates on ker(dT(v)-1), and b = n - a. Give y_1, ..., y_a the weight 1 and the others the weight 2. The coordinates of T - id lie in the span of the polynomials of weight at least 2, and K = I + K^2 for the ideal I of T - id. So K^N has only terms of weight at least 2N, and the codimension of K^N is at most mult(v) times the number of the monomials of degree less than N in n variables. The number of the monomials of weight less than 2N is at least 2^a times the number of the exponents with a sum less than N - a. For N to infinity this gives 2^a <= mult(v). (The paper prints a shorter form with power series, after an elimination of b variables.)
(b) At a fixed point y with dT(y) = id on the orthogonal space of y, (a) gives the multiplicity at least 2^{n-1}. The group W x C_{kh} permutes the fixed points and preserves the dimension of the kernel. The orbit W y spans V, so it lies on at least n lines, and each line contains kh points omega^j w y. The multiplicities add up to (kh+1)^n.

=== STATEMENTS
* kernel_bound : T is a polynomial map such that the quotient of C[V] by the ideal of T - id has finite dimension, and T(v) = v. Then 2 to the power dim ker(dT(v) - 1) is at most mult T v, the dimension of the local ring of the quotient at v.
* line_points : W is a finite irreducible real reflection group, c a Coxeter element, k = m+1, T a system of (W,k) (Choice), x not 0 a fixed point with dT(x) u = u for all u orthogonal to x, omega a primitive root of unity of order kh. Then each point of orb W omega x = {omega^j w x} is a fixed point with multiplicity at least 2^{n-1}, the orbit has at least n k h points, and |V^T| + |orb| (2^{n-1} - 1) <= (kh+1)^n.
* few_points : for n >= 3 and each k = m+1 there is such a system, so a system with |V^T| + n k h (2^{n-1} - 1) <= (kh+1)^n.

The paper prints (3) with the number b of the lines C wv in the place of n: exactly bkh points, b >= n. `LineCountBound.lean` has this form.
Differences. (1) kernel_bound does not need that T is homogeneous or equivariant. (2) few_points is not a separate statement of the paper; it follows from the proposition on the hyperplane.

No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed statement.
* kernel_bound : WEAKER than Lemma 8.6 in one point: that C[V]/(T - id) has finite dimension is a hypothesis here, and the paper has it from Bezout's theorem, because T is a system. For the rest it is more general: any polynomial map T.
* line_points : WEAKER than the text after Proposition B.3 in one point: that x is a fixed point and that dT(x) is the identity on the orthogonal space of x are hypotheses. It has the bound with the number N of the points.
* few_points : STRONGER than Proposition B.1: some system has at least nkh fixed points of multiplicity at least 2^(n-1), and at most (kh+1)^n - nkh(2^(n-1)-1) fixed points.
-/

set_option autoImplicit false

namespace StrongParking.NewMultiplicity

open MvPolynomial Module Matrix

/-! ## a count -/
/-- the functions `σ → ℕ` with a sum less than `N` -/
def Sx (σ : Type) [Fintype σ] (N : ℕ) : Type := {c : σ → ℕ // ∑ i, c i < N}

theorem sx_inj (σ : Type) [Fintype σ] (N : ℕ) : Function.Injective fun (c : Sx σ N) (i : σ) => (⟨c.1 i, lt_of_le_of_lt (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) c.2⟩ : Fin N) := fun c c' h =>
  Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))

instance (σ : Type) [Fintype σ] (N : ℕ) : Finite (Sx σ N) := Finite.of_injective _ (sx_inj σ N)

theorem sx_le (σ : Type) [Fintype σ] (N : ℕ) : Nat.card (Sx σ N) ≤ N ^ Fintype.card σ := by
  classical
  have h := Nat.card_le_card_of_injective _ (sx_inj σ N)
  rwa [Nat.card_eq_fintype_card (α := σ → Fin N), Fintype.card_fun, Fintype.card_fin] at h

theorem sx_congr {σ τ : Type} [Fintype σ] [Fintype τ] (e : σ ≃ τ) (N : ℕ) : Nat.card (Sx σ N) = Nat.card (Sx τ N) := by
  refine Nat.card_congr ⟨fun c => ⟨fun i => c.1 (e.symm i), ?_⟩, fun c => ⟨fun i => c.1 (e i), ?_⟩, fun c => ?_, fun c => ?_⟩
  · rw [Equiv.sum_comp e.symm c.1]; exact c.2
  · rw [Equiv.sum_comp e c.1]; exact c.2
  · exact Subtype.ext (funext fun i => by simp)
  · exact Subtype.ext (funext fun i => by simp)

/-- a sequence that grows by a factor `B/A > 1` over each step of a fixed length is not bounded by a polynomial -/
theorem growth {a : ℕ → ℕ} {m r A B : ℕ} (h0 : 1 ≤ a 1) (hle : ∀ N, a N ≤ N ^ m) (h : ∀ N, B * a N ≤ A * a (N + r)) : B ≤ A := by
  by_contra hlt; push Not at hlt
  have h1 : ∀ j, B ^ j ≤ A ^ j * a (1 + j * r) := fun j => by
    induction j with
    | zero => simpa using h0
    | succ j ih =>
      calc B ^ (j + 1) = B ^ j * B := pow_succ _ _
        _ ≤ A ^ j * a (1 + j * r) * B := Nat.mul_le_mul_right _ ih
        _ = A ^ j * (B * a (1 + j * r)) := by ring
        _ ≤ A ^ j * (A * a (1 + j * r + r)) := Nat.mul_le_mul_left _ (h _)
        _ = A ^ (j + 1) * a (1 + (j + 1) * r) := by rw [show 1 + j * r + r = 1 + (j + 1) * r by ring]; ring
  have hA : 0 < A := by
    rcases Nat.eq_zero_or_pos A with rfl | hA
    · have := h1 1; simp at this; omega
    · exact hA
  have h2 : ∀ j : ℕ, 1 ≤ j → ((B : ℝ) / A) ^ j ≤ ((1 + r : ℕ) : ℝ) ^ m * (j : ℝ) ^ m := fun j hj => by
    have h3 : B ^ j ≤ A ^ j * (((1 + r) * j) ^ m) := (h1 j).trans (Nat.mul_le_mul_left _ ((hle _).trans (Nat.pow_le_pow_left (by nlinarith) _)))
    have h4 : (B : ℝ) ^ j ≤ (A : ℝ) ^ j * (((1 + r : ℕ) : ℝ) ^ m * (j : ℝ) ^ m) := by rw [← mul_pow]; exact_mod_cast h3
    rw [div_pow, div_le_iff₀ (by positivity)]; linarith
  have hq : 1 < (B : ℝ) / A := by rw [lt_div_iff₀ (by positivity), one_mul]; exact_mod_cast hlt
  have h5 := tendsto_pow_const_div_const_pow_of_one_lt m hq
  have h6 : ∀ᶠ j : ℕ in Filter.atTop, (j : ℝ) ^ m / ((B : ℝ) / A) ^ j < (((1 + r : ℕ) : ℝ) ^ m)⁻¹ := h5.eventually (gt_mem_nhds (by positivity))
  obtain ⟨j, h7, h8⟩ := (h6.and (Filter.eventually_ge_atTop 1)).exists
  have h9 : (0 : ℝ) < ((B : ℝ) / A) ^ j := by positivity
  rw [div_lt_iff₀ h9, lt_inv_mul_iff₀ (by positivity)] at h7
  exact absurd (h2 j h8) (not_le.mpr h7)

/-! ## the powers of an ideal -/
section powers

variable {R : Type} [CommRing R] [Algebra ℂ R] {K : Ideal R} {ι κ : Type} [Fintype ι]

/-- the products `g^α s_j` with `|α| = N` -/
def Vn (g : ι → R) (s : κ → R) (N : ℕ) : Submodule ℂ R := Submodule.span ℂ {p | ∃ (α : ι → ℕ) (j : κ), ∑ i, α i = N ∧ p = (∏ i, g i ^ α i) * s j}

theorem vn_mul (g : ι → R) (s : κ → R) (N : ℕ) (i : ι) {p : R} (hp : p ∈ Vn g s N) : g i * p ∈ Vn g s (N + 1) := by
  classical
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨α, j, h1, rfl⟩ := hp
    refine Submodule.subset_span ⟨α + Pi.single i 1, j, ?_, ?_⟩
    · simp [Finset.sum_add_distrib, h1]
    · simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      rw [Finset.prod_eq_single i (fun b _ hb => by rw [Pi.single_eq_of_ne hb, pow_zero]) (fun hb => absurd (Finset.mem_univ i) hb) (f := fun x => g x ^ (Pi.single i 1 : ι → ℕ) x), Pi.single_eq_same, pow_one]; ring
  | zero => rw [mul_zero]; exact zero_mem _
  | add p q _ _ hp hq => rw [mul_add]; exact add_mem hp hq
  | smul a p _ hp => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hp

theorem pow_step (g : ι → R) (s : κ → R) (hg : ∀ i, g i ∈ K) (hK : K ≤ Ideal.span (Set.range g) ⊔ K * K) (hs : ∀ p, ∃ q ∈ Submodule.span ℂ (Set.range s), p - q ∈ K) (N : ℕ) :
    ∀ p ∈ K ^ N, ∃ q ∈ Vn g s N, p - q ∈ K ^ (N + 1) := by
  induction N with
  | zero =>
    intro p _
    obtain ⟨q, h1, h2⟩ := hs p
    refine ⟨q, Submodule.span_mono ?_ h1, by rwa [zero_add, pow_one]⟩
    rintro _ ⟨j, rfl⟩; exact ⟨0, j, by simp, by simp⟩
  | succ N ih =>
    have key : ∀ p ∈ (Ideal.span (Set.range g) ⊔ K * K) * K ^ N, ∃ q ∈ Vn g s (N + 1), p - q ∈ K ^ (N + 1 + 1) := by
      intro p hp
      rw [Ideal.sup_mul] at hp
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hp
      have hw' : w ∈ K ^ (N + 1 + 1) := by rwa [show K ^ (N + 1 + 1) = K * K * K ^ N by rw [pow_succ, pow_succ, mul_comm, mul_comm (K ^ N), mul_assoc]]
      have hu' : ∃ q ∈ Vn g s (N + 1), u - q ∈ K ^ (N + 1 + 1) := by
        clear hp
        induction hu using Submodule.mul_induction_on' with
        | mem_mul_mem a ha b hb =>
          induction ha using Submodule.span_induction generalizing b with
          | mem a ha =>
            obtain ⟨i, rfl⟩ := ha
            obtain ⟨q, h1, h2⟩ := ih b hb
            refine ⟨g i * q, vn_mul g s N i h1, ?_⟩
            rw [← mul_sub, pow_succ' K (N + 1)]; exact Ideal.mul_mem_mul (hg i) h2
          | zero => exact ⟨0, zero_mem _, by simp⟩
          | add a a' _ _ h h' =>
            obtain ⟨q, h1, h2⟩ := h b hb
            obtain ⟨q', h1', h2'⟩ := h' b hb
            exact ⟨q + q', add_mem h1 h1', by rw [show (a + a') * b - (q + q') = (a * b - q) + (a' * b - q') by ring]; exact add_mem h2 h2'⟩
          | smul r a _ h =>
            obtain ⟨q, h1, h2⟩ := h (r * b) (Ideal.mul_mem_left _ _ hb)
            exact ⟨q, h1, by rw [smul_eq_mul, show r * a * b = a * (r * b) by ring]; exact h2⟩
        | add x _ y _ h h' =>
          obtain ⟨q, h1, h2⟩ := h
          obtain ⟨q', h1', h2'⟩ := h'
          exact ⟨q + q', add_mem h1 h1', by rw [show x + y - (q + q') = (x - q) + (y - q') by ring]; exact add_mem h2 h2'⟩
      obtain ⟨q, h1, h2⟩ := hu'
      exact ⟨q, h1, by rw [show u + w - q = (u - q) + w by ring]; exact add_mem h2 hw'⟩
    intro p hp
    rw [pow_succ'] at hp
    exact key p (Ideal.mul_mono_left hK hp)

theorem pow_span (g : ι → R) (s : κ → R) (hg : ∀ i, g i ∈ K) (hK : K ≤ Ideal.span (Set.range g) ⊔ K * K) (hs : ∀ p, ∃ q ∈ Submodule.span ℂ (Set.range s), p - q ∈ K) (N : ℕ) (p : R) :
    ∃ q ∈ Submodule.span ℂ (Set.range fun x : Sx ι N × κ => (∏ i, g i ^ x.1.1 i) * s x.2), p - q ∈ K ^ N := by
  induction N with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ N ih =>
    obtain ⟨q, h1, h2⟩ := ih
    obtain ⟨q', h1', h2'⟩ := pow_step g s hg hK hs N _ h2
    refine ⟨q + q', add_mem (Submodule.span_mono ?_ h1) (Submodule.span_mono ?_ h1'), by rwa [← sub_sub]⟩
    · rintro _ ⟨⟨α, j⟩, rfl⟩; exact ⟨⟨⟨α.1, α.2.trans (Nat.lt_succ_self _)⟩, j⟩, rfl⟩
    · rintro _ ⟨α, j, h3, rfl⟩; exact ⟨⟨⟨α, by omega⟩, j⟩, rfl⟩

end powers

/-! ## the weights 1 and 2 -/
section weights

variable {a b : ℕ}

/-- the weight of an exponent: 1 for each of the first `a` variables, 2 for each of the last `b` -/
def wt (β : (Fin a ⊕ Fin b) →₀ ℕ) : ℕ := ∑ i, β (Sum.inl i) + 2 * ∑ i, β (Sum.inr i)

theorem wt_add (β γ : (Fin a ⊕ Fin b) →₀ ℕ) : wt (β + γ) = wt β + wt γ := by
  simp only [wt, Finsupp.add_apply, Finset.sum_add_distrib]; ring

/-- the polynomials with all exponents of weight at least `w` -/
def Wt (a b w : ℕ) : Ideal (MvPolynomial (Fin a ⊕ Fin b) ℂ) where
  carrier := {p | ∀ β, p.coeff β ≠ 0 → w ≤ wt β}
  add_mem' := fun {p q} hp hq β h => by
    by_cases h1 : p.coeff β = 0
    · refine hq β fun h2 => h ?_
      change (p + q).coeff β = 0
      simp [h1, h2]
    · exact hp β h1
  zero_mem' := fun β h => h (by simp) |>.elim
  smul_mem' := fun r p hp β h => by
    classical
    rw [smul_eq_mul, MvPolynomial.coeff_mul] at h
    obtain ⟨x, h1, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h3 := hp x.2 (right_ne_zero_of_mul h2)
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp h1, wt_add]; omega

theorem wt_mul {w w' : ℕ} {p q : MvPolynomial (Fin a ⊕ Fin b) ℂ} (hp : p ∈ Wt a b w) (hq : q ∈ Wt a b w') : p * q ∈ Wt a b (w + w') := fun β h => by
  classical
  rw [MvPolynomial.coeff_mul] at h
  obtain ⟨x, h1, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h3 := hq x.2 (right_ne_zero_of_mul h2)
  have h4 := hp x.1 (left_ne_zero_of_mul h2)
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp h1, wt_add]; omega

theorem wt_pow {R : Type} [CommRing R] (φ : R →+* MvPolynomial (Fin a ⊕ Fin b) ℂ) {K : Ideal R} (hK : ∀ p ∈ K, φ p ∈ Wt a b 2) (N : ℕ) : ∀ p ∈ K ^ N, φ p ∈ Wt a b (2 * N) := by
  induction N with
  | zero => exact fun p _ β _ => Nat.zero_le _
  | succ N ih =>
    intro p hp
    rw [pow_succ'] at hp
    induction hp using Submodule.mul_induction_on' with
    | mem_mul_mem x hx y hy => rw [map_mul, show 2 * (N + 1) = 2 + 2 * N by ring]; exact wt_mul (hK x hx) (ih y hy)
    | add x _ y _ h h' => rw [map_add]; exact add_mem h h'

/-- the exponent of the pair `(e, c)`: `2 c + e` on the first `a` variables, `c` on the others -/
noncomputable def ex {N : ℕ} (x : (Fin a → Fin 2) × Sx (Fin a ⊕ Fin b) N) : (Fin a ⊕ Fin b) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (fun i => 2 * x.2.1 (Sum.inl i) + (x.1 i : ℕ)) fun i => x.2.1 (Sum.inr i))

theorem ex_inj {N : ℕ} : Function.Injective (ex (a := a) (b := b) (N := N)) := fun x y h => by
  have h1 : ∀ i, 2 * x.2.1 (Sum.inl i) + (x.1 i : ℕ) = 2 * y.2.1 (Sum.inl i) + (y.1 i : ℕ) := fun i => by simpa [ex] using DFunLike.congr_fun h (Sum.inl i)
  have h2 : ∀ i, x.2.1 (Sum.inr i) = y.2.1 (Sum.inr i) := fun i => by simpa [ex] using DFunLike.congr_fun h (Sum.inr i)
  refine Prod.ext (funext fun i => Fin.ext ?_) (Subtype.ext (funext fun i => ?_))
  · have := h1 i; omega
  · rcases i with i | i
    · have := h1 i; omega
    · exact h2 i

theorem ex_wt {N : ℕ} (x : (Fin a → Fin 2) × Sx (Fin a ⊕ Fin b) N) : wt (ex x) < 2 * (N + a) := by
  have h1 := x.2.2
  rw [Fintype.sum_sum_type] at h1
  have h2 : ∑ i, (x.1 i : ℕ) ≤ a := by
    calc ∑ i, (x.1 i : ℕ) ≤ ∑ _i : Fin a, 1 := Finset.sum_le_sum fun i _ => by omega
      _ = a := by simp
  have h3 : wt (ex x) = 2 * ∑ i, x.2.1 (Sum.inl i) + ∑ i, (x.1 i : ℕ) + 2 * ∑ i, x.2.1 (Sum.inr i) := by
    simp [wt, ex, Finset.sum_add_distrib, Finset.mul_sum]
  rw [h3]; omega

/-- **the bound for an ideal**: `K` has finite codimension, and modulo `K^2` it is generated by as many elements as there are variables; in some coordinates no element of `K` has a constant term or a linear term in the first
`a` variables. Then the codimension of `K` is at least `2^a` -/
theorem bound {R : Type} [CommRing R] [Algebra ℂ R] {K : Ideal R} [Module.Finite ℂ (R ⧸ K)] (φ : R →ₐ[ℂ] MvPolynomial (Fin a ⊕ Fin b) ℂ) (hφ : Function.Surjective φ)
    (g : Fin a ⊕ Fin b → R) (hg : ∀ i, g i ∈ K) (hK : K ≤ Ideal.span (Set.range g) ⊔ K * K) (h2 : ∀ p ∈ K, φ p ∈ Wt a b 2) : 2 ^ a ≤ finrank ℂ (R ⧸ K) := by
  classical
  let B := Module.finBasis ℂ (R ⧸ K)
  choose s hs using fun j => Ideal.Quotient.mk_surjective (B j)
  have hsp : ∀ p, ∃ q ∈ Submodule.span ℂ (Set.range s), p - q ∈ K := fun p => by
    refine ⟨∑ j, B.repr (Ideal.Quotient.mk K p) j • s j, Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩), ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum, sub_eq_zero]
    conv_lhs => rw [← B.sum_repr (Ideal.Quotient.mk K p)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hs j]; exact (map_smul (Ideal.Quotient.mkₐ ℂ K) _ _).symm
  refine growth (a := fun N => Nat.card (Sx (Fin a ⊕ Fin b) N)) (m := Fintype.card (Fin a ⊕ Fin b)) (r := a) ?_ (sx_le _) fun N => ?_
  · haveI : Nonempty (Sx (Fin a ⊕ Fin b) 1) := ⟨⟨0, by simp⟩⟩
    exact Nat.card_pos
  haveI := Fintype.ofFinite (Sx (Fin a ⊕ Fin b) N)
  haveI := Fintype.ofFinite (Sx (Fin a ⊕ Fin b) (N + a))
  let Φ : R →ₗ[ℂ] ((Fin a → Fin 2) × Sx (Fin a ⊕ Fin b) N → ℂ) := LinearMap.pi fun x => (MvPolynomial.lcoeff ℂ (ex x)).comp φ.toLinearMap
  have hΦ : ∀ p ∈ K ^ (N + a), Φ p = 0 := fun p hp => funext fun x => by
    by_contra h
    have h3 := wt_pow φ.toRingHom h2 (N + a) p hp (ex x) h
    exact absurd (ex_wt x) (not_lt.mpr h3)
  have hsurj : Function.Surjective Φ := fun t => by
    obtain ⟨p, hp⟩ := hφ (∑ x, monomial (ex x) (t x))
    refine ⟨p, funext fun y => ?_⟩
    change (φ p).coeff (ex y) = t y
    rw [hp, MvPolynomial.coeff_sum, Finset.sum_eq_single y (fun x _ hx => by rw [MvPolynomial.coeff_monomial, if_neg fun h => hx (ex_inj h)]) (fun h => absurd (Finset.mem_univ y) h), MvPolynomial.coeff_monomial, if_pos rfl]
  let G : Sx (Fin a ⊕ Fin b) (N + a) × Fin (finrank ℂ (R ⧸ K)) → ((Fin a → Fin 2) × Sx (Fin a ⊕ Fin b) N → ℂ) := fun x => Φ ((∏ i, g i ^ x.1.1 i) * s x.2)
  have htop : Submodule.span ℂ (Set.range G) = ⊤ := by
    refine eq_top_iff.mpr fun t _ => ?_
    obtain ⟨p, rfl⟩ := hsurj t
    obtain ⟨q, h3, h4⟩ := pow_span g s hg hK hsp (N + a) p
    have h5 : Φ p = Φ q := by rw [← sub_eq_zero, ← map_sub]; exact hΦ _ h4
    rw [h5, show Set.range G = Φ '' (Set.range fun x : Sx (Fin a ⊕ Fin b) (N + a) × Fin (finrank ℂ (R ⧸ K)) => (∏ i, g i ^ x.1.1 i) * s x.2) by rw [← Set.range_comp]; rfl, Submodule.span_image]
    exact Submodule.mem_map_of_mem h3
  have h3 := finrank_range_le_card (R := ℂ) (b := G)
  rw [Set.finrank, htop, finrank_top, finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at h3
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, mul_comm (finrank ℂ (R ⧸ K))]
  exact h3

end weights

/-! ## the multiplicity of a fixed point -/
section points

open PARKDEGEN
open ComplexParking (VT)

variable {n : ℕ}

theorem x_wt_one {a b : ℕ} (i : Fin a ⊕ Fin b) : (X i : MvPolynomial (Fin a ⊕ Fin b) ℂ) ∈ Wt a b 1 := fun β h => by
  classical
  rw [MvPolynomial.coeff_X'] at h
  have h1 : Finsupp.single i 1 = β := by by_contra h2; exact h (if_neg h2)
  subst h1
  rcases i with i | i
  · have : 1 ≤ ∑ j, (Finsupp.single (Sum.inl i : Fin a ⊕ Fin b) 1) (Sum.inl j) := by
      calc 1 = (Finsupp.single (Sum.inl i : Fin a ⊕ Fin b) 1) (Sum.inl i) := by simp
        _ ≤ _ := Finset.single_le_sum (f := fun j => (Finsupp.single (Sum.inl i : Fin a ⊕ Fin b) 1) (Sum.inl j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    unfold wt; omega
  · have : 1 ≤ ∑ j, (Finsupp.single (Sum.inr i : Fin a ⊕ Fin b) 1) (Sum.inr j) := by
      calc 1 = (Finsupp.single (Sum.inr i : Fin a ⊕ Fin b) 1) (Sum.inr i) := by simp
        _ ≤ _ := Finset.single_le_sum (f := fun j => (Finsupp.single (Sum.inr i : Fin a ⊕ Fin b) 1) (Sum.inr j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    unfold wt; omega

theorem x_wt_two {a b : ℕ} (i : Fin b) : (X (Sum.inr i) : MvPolynomial (Fin a ⊕ Fin b) ℂ) ∈ Wt a b 2 := fun β h => by
  classical
  rw [MvPolynomial.coeff_X'] at h
  have h1 : Finsupp.single (Sum.inr i) 1 = β := by by_contra h2; exact h (if_neg h2)
  subst h1
  have : 1 ≤ ∑ j, (Finsupp.single (Sum.inr i : Fin a ⊕ Fin b) 1) (Sum.inr j) := by
    calc 1 = (Finsupp.single (Sum.inr i : Fin a ⊕ Fin b) 1) (Sum.inr i) := by simp
      _ ≤ _ := Finset.single_le_sum (f := fun j => (Finsupp.single (Sum.inr i : Fin a ⊕ Fin b) 1) (Sum.inr j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  unfold wt; omega

/-- the affine substitution `x = v + ∑ X_k B_k` -/
noncomputable def sb {a b : ℕ} (v : Fin n → ℂ) (B : Fin a ⊕ Fin b → Fin n → ℂ) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin a ⊕ Fin b) ℂ :=
  aeval fun i => C (v i) + ∑ k, C (B k i) * X k

theorem sb_taylor {a b : ℕ} (v : Fin n → ℂ) (B : Fin a ⊕ Fin b → Fin n → ℂ) (p : MvPolynomial (Fin n) ℂ) :
    sb v B p - C (eval v p) - ∑ k, C (NCL.de v (B k) p) * X k ∈ Wt a b 2 := by
  have hL : ∀ c : Fin a ⊕ Fin b → ℂ, ∑ k, C (c k) * X k ∈ Wt a b 1 := fun c => Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (x_wt_one k)
  induction p using MvPolynomial.induction_on with
  | C r => rw [show sb v B (C r) = C r from (sb v B).commutes r, eval_C, sub_self, zero_sub, Finset.sum_eq_zero fun k _ => by rw [NCL.de_C, map_zero, zero_mul], neg_zero]; exact zero_mem _
  | add p q hp hq =>
    rw [show sb v B (p + q) - C (eval v (p + q)) - ∑ k, C (NCL.de v (B k) (p + q)) * X k = (sb v B p - C (eval v p) - ∑ k, C (NCL.de v (B k) p) * X k) + (sb v B q - C (eval v q) - ∑ k, C (NCL.de v (B k) q) * X k) by
      simp only [NCL.de_add, map_add, add_mul, Finset.sum_add_distrib]; ring]
    exact add_mem hp hq
  | mul_X p i hp =>
    set L := ∑ k, C (NCL.de v (B k) p) * (X k : MvPolynomial (Fin a ⊕ Fin b) ℂ) with hLd
    set Li := ∑ k, C (B k i) * (X k : MvPolynomial (Fin a ⊕ Fin b) ℂ) with hLi
    have h1 : sb v B (X i) = C (v i) + Li := by rw [sb, aeval_X]
    have h2 : ∑ k, C (NCL.de v (B k) (p * X i)) * (X k : MvPolynomial (Fin a ⊕ Fin b) ℂ) = C (eval v p) * Li + C (v i) * L := by
      rw [hLd, hLi, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [NCL.de_mul, NCL.de_X, eval_X, map_add, map_mul, map_mul]; ring
    rw [map_mul, h1, h2, map_mul, eval_X, map_mul]
    have h3 : sb v B p * (C (v i) + Li) - C (eval v p) * C (v i) - (C (eval v p) * Li + C (v i) * L) = (sb v B p - C (eval v p) - L) * (C (v i) + Li) + L * Li := by ring
    rw [h3]
    exact add_mem (Ideal.mul_mem_right _ _ hp) (wt_mul (w := 1) (w' := 1) (hL _) (hL _))

/-- **the lower bound of a multiplicity**: for a system `T` and a fixed point `v` the multiplicity of `v` is at least `2^r`, where `r` is the dimension of the space of the vectors `u` with `dT(v) u = u` -/
theorem kernel_bound {T : Fin n → MvPolynomial (Fin n) ℂ} [Module.Finite ℂ (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal T)] {v : Fin n → ℂ} (hv : v ∈ VT T) :
    2 ^ finrank ℂ (LinearMap.ker (Matrix.of (fun i j => eval v (pderiv j (T i))) - 1 : Matrix (Fin n) (Fin n) ℂ).mulVecLin) ≤ mult T v := by
  classical
  set U := LinearMap.ker (Matrix.of (fun i j => eval v (pderiv j (T i))) - 1 : Matrix (Fin n) (Fin n) ℂ).mulVecLin with hU
  obtain ⟨U', hU'⟩ := Submodule.exists_isCompl U
  let B : Basis (Fin (finrank ℂ U) ⊕ Fin (finrank ℂ U')) ℂ (Fin n → ℂ) := ((finBasis ℂ U).prod (finBasis ℂ U')).map (Submodule.prodEquivOfIsCompl U U' hU')
  have hBU : ∀ i, B (Sum.inl i) ∈ U := fun i => by simp [B]
  let K : Ideal (MvPolynomial (Fin n) ℂ) := RingHom.ker (cl T v)
  let e : (MvPolynomial (Fin n) ℂ ⧸ K) ≃ₗ[ℂ] Localization (denom T v) := (Ideal.quotientKerAlgEquivOfSurjective (cl_surj (T := T) (v := v))).toLinearEquiv
  have hm : mult T v = finrank ℂ (MvPolynomial (Fin n) ℂ ⧸ K) := e.finrank_eq.symm
  haveI : Module.Finite ℂ (Localization (denom T v)) := Module.Finite.of_surjective (Ideal.Quotient.liftₐ (PARKSTRONG.pideal T) (cl T v) fun p hp => cl_ideal hp).toLinearMap fun y => by
    obtain ⟨p, hp⟩ := cl_surj (T := T) (v := v) y
    exact ⟨Ideal.Quotient.mk _ p, hp⟩
  haveI : Module.Finite ℂ (MvPolynomial (Fin n) ℂ ⧸ K) := Module.Finite.equiv e.symm
  let eq : Fin (finrank ℂ U) ⊕ Fin (finrank ℂ U') ≃ Fin n := B.indexEquiv (Pi.basisFun ℂ (Fin n))
  rw [hm]
  refine bound (sb v B) ?_ (fun k => T (eq k) - X (eq k)) (fun k => ?_) (fun p hp => ?_) fun p hp => ?_
  · -- the substitution is onto
    rw [← AlgHom.range_eq_top, eq_top_iff, ← MvPolynomial.adjoin_range_X, Algebra.adjoin_le_iff]
    rintro _ ⟨k, rfl⟩
    refine ⟨∑ i, C (B.repr (Pi.single i 1) k) * (X i - C (v i)), ?_⟩
    change sb v B _ = X k
    rw [map_sum]
    have h1 : ∀ i, sb v B (C (B.repr (Pi.single i 1) k) * (X i - C (v i))) = ∑ l, C (B.repr (Pi.single i 1) k * B l i) * X l := fun i => by
      rw [map_mul, map_sub, show sb v B (C (B.repr (Pi.single i 1) k)) = C (B.repr (Pi.single i 1) k) from (sb v B).commutes _, show sb v B (C (v i)) = C (v i) from (sb v B).commutes _, sb, aeval_X, add_sub_cancel_left, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [map_mul, mul_assoc]
    simp only [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ l, ∑ i, B.repr (Pi.single i 1) k * B l i = if l = k then 1 else 0 := fun l => by
      have h3 : B l = ∑ i, B l i • (Pi.single i 1 : Fin n → ℂ) := by funext j; simp [Finset.sum_apply, Pi.single_apply]
      have h4 := congrArg (B.coord k) h3
      simp only [map_sum, map_smul, smul_eq_mul, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply] at h4
      rw [h4]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    calc ∑ l, ∑ i, C (B.repr (Pi.single i 1) k * B l i) * X l = ∑ l, C (∑ i, B.repr (Pi.single i 1) k * B l i) * (X l : MvPolynomial (Fin (finrank ℂ U) ⊕ Fin (finrank ℂ U')) ℂ) := Finset.sum_congr rfl fun l _ => by rw [map_sum, Finset.sum_mul]
      _ = X k := by simp [h2]
  · exact cl_ideal (Ideal.subset_span ⟨eq k, rfl⟩)
  · -- modulo the square the members of `T - id` generate
    obtain ⟨s, hs, h1⟩ := cl_eq_zero.mp (show cl T v p = 0 from hp)
    obtain ⟨t, ht⟩ : ∃ t, s * t - 1 ∈ K := by
      obtain ⟨y, hy⟩ := (cl_unit (T := T) hs).exists_right_inv
      obtain ⟨t, rfl⟩ := cl_surj (T := T) (v := v) y
      exact ⟨t, by change cl T v _ = 0; rw [map_sub, map_mul, hy, map_one, sub_self]⟩
    have h2 : p = t * (s * p) + -((s * t - 1) * p) := by ring
    rw [h2]
    refine Submodule.add_mem_sup (Ideal.mul_mem_left _ _ ?_) (neg_mem (Ideal.mul_mem_mul ht hp))
    refine (Ideal.span_mono ?_ : PARKSTRONG.pideal T ≤ _) h1
    rintro _ ⟨i, rfl⟩
    exact ⟨eq.symm i, by simp⟩
  · -- the members of `K` have no constant term and no linear term along `U`
    obtain ⟨s, hs, h1⟩ := cl_eq_zero.mp (show cl T v p = 0 from hp)
    have h0 : eval v p = 0 := by
      have := (ideal_de hv (u := 0) (by simp) _ h1).1
      rw [map_mul] at this; exact (mul_eq_zero.mp this).resolve_left hs
    have hd : ∀ i, NCL.de v (B (Sum.inl i)) p = 0 := fun i => by
      have h2 : (Matrix.of fun i j => eval v (pderiv j (T i))) *ᵥ B (Sum.inl i) = B (Sum.inl i) := by
        have h3 : (Matrix.of (fun i j => eval v (pderiv j (T i))) - 1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ B (Sum.inl i) = 0 := hBU i
        rwa [sub_mulVec, one_mulVec, sub_eq_zero] at h3
      have := (ideal_de hv h2 _ h1).2
      rw [NCL.de_mul, h0, mul_zero, zero_add] at this
      exact (mul_eq_zero.mp this).resolve_left hs
    have h2 := sb_taylor v B p
    rw [h0, map_zero, sub_zero, Fintype.sum_sum_type, Finset.sum_eq_zero fun i _ => by rw [hd, map_zero, zero_mul], zero_add] at h2
    have h3 : ∑ i, C (NCL.de v (B (Sum.inr i)) p) * (X (Sum.inr i) : MvPolynomial (Fin (finrank ℂ U) ⊕ Fin (finrank ℂ U')) ℂ) ∈ Wt (finrank ℂ U) (finrank ℂ U') 2 :=
      Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (x_wt_two i)
    have h4 := add_mem h2 h3
    rwa [sub_add_cancel] at h4

/-- if each point of a finite set `Z` of fixed points has a multiplicity of at least `m + 1`, then there are at most `D^n - m |Z|` fixed points -/
theorem count_le {D : ℕ} (hD : 2 ≤ D) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : ∀ i, (T i).IsHomogeneous D) (h0 : ∀ x, (∀ i, eval x (T i) = 0) → x = 0)
    {Z : Set (Fin n → ℂ)} (hZ : Z ⊆ VT T) {m : ℕ} (hm : ∀ v ∈ Z, m + 1 ≤ mult T v) : (VT T).Finite ∧ (VT T).ncard + Z.ncard * m ≤ D ^ n := by
  classical
  obtain ⟨hfin, hdim⟩ := quot_finrank hD hT h0
  have hf : (VT T).Finite := by
    refine (NRK1.fix_finite hD T hT h0).subset fun x hx t => ?_
    rw [map_sub, eval_X, hx t, sub_self]
  refine ⟨hf, ?_⟩
  have hZf := hf.subset hZ
  have h1 := sum_mult_le T hf.toFinset fun v hv => hf.mem_toFinset.mp hv
  rw [hdim] at h1
  refine le_trans ?_ h1
  rw [Set.ncard_eq_toFinset_card _ hf, Set.ncard_eq_toFinset_card _ hZf]
  have h2 : hZf.toFinset ⊆ hf.toFinset := fun v hv => hf.mem_toFinset.mpr (hZ (hZf.mem_toFinset.mp hv))
  calc hf.toFinset.card + hZf.toFinset.card * m = ∑ v ∈ hf.toFinset, (1 + if v ∈ hZf.toFinset then m else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.mpr h2]; simp
    _ ≤ ∑ v ∈ hf.toFinset, mult T v := Finset.sum_le_sum fun v hv => by
        split_ifs with h3
        · rw [add_comm]; exact hm v (hZf.mem_toFinset.mp h3)
        · exact mult_pos (hf.mem_toFinset.mp hv)

/-- the derivative of a map that carries `M` to `M'` -/
theorem de_map {M M' : Matrix (Fin n) (Fin n) ℂ} {T : Fin n → MvPolynomial (Fin n) ℂ} (h : ∀ y i, eval (M *ᵥ y) (T i) = ∑ j, M' i j * eval y (T j)) (x u : Fin n → ℂ) (i : Fin n) :
    NCL.de (M *ᵥ x) (M *ᵥ u) (T i) = ∑ j, M' i j * NCL.de x u (T j) := by
  have h1 : HasDerivAt (fun l : ℂ => x + l • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const u).const_add x
  have h2 : HasDerivAt (fun l : ℂ => M *ᵥ (x + l • u)) (M *ᵥ u) 0 := by
    have h3 : (fun l : ℂ => M *ᵥ (x + l • u)) = fun l : ℂ => M *ᵥ x + l • (M *ᵥ u) := funext fun l => by rw [mulVec_add, mulVec_smul]
    rw [h3]; simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (M *ᵥ u)).const_add (M *ᵥ x)
  have h3 := ComplexParking.Printed.deriv_curve (T i) h2
  have h4 : HasDerivAt (fun l : ℂ => ∑ j, M' i j * eval (x + l • u) (T j)) (∑ j, M' i j * NCL.de x u (T j)) 0 := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    have h5 := ComplexParking.Printed.deriv_curve (T j) h1
    simp only [zero_smul, add_zero] at h5
    exact h5.const_mul _
  simp only [h, zero_smul, add_zero] at h3
  exact h3.unique h4

/-- a space of `r` dimensions of vectors that the derivative at `y` fixes -/
def Many (T : Fin n → MvPolynomial (Fin n) ℂ) (r : ℕ) (y : Fin n → ℂ) : Prop := ∃ L : Submodule ℂ (Fin n → ℂ), r ≤ finrank ℂ L ∧ ∀ u ∈ L, ∀ i, NCL.de y u (T i) = u i

theorem Many.mult {T : Fin n → MvPolynomial (Fin n) ℂ} [Module.Finite ℂ (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal T)] {r : ℕ} {y : Fin n → ℂ} (h : Many T r y) (hy : y ∈ VT T) : 2 ^ r ≤ mult T y := by
  obtain ⟨L, h1, h2⟩ := h
  refine le_trans (Nat.pow_le_pow_right (by norm_num) (h1.trans (Submodule.finrank_mono fun u hu => ?_))) (kernel_bound hy)
  change (Matrix.of (fun i j => eval y (pderiv j (T i))) - 1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ u = 0
  rw [sub_mulVec, one_mulVec, sub_eq_zero]
  exact funext fun i => h2 u hu i

theorem Many.map {T : Fin n → MvPolynomial (Fin n) ℂ} {r : ℕ} {y : Fin n → ℂ} (h : Many T r y) {M : Matrix (Fin n) (Fin n) ℂ} (hM : Function.Injective M.mulVecLin)
    (h1 : ∀ y i, eval (M *ᵥ y) (T i) = ∑ j, M i j * eval y (T j)) : Many T r (M *ᵥ y) := by
  obtain ⟨L, h2, h3⟩ := h
  refine ⟨L.map M.mulVecLin, by rwa [← (Submodule.equivMapOfInjective _ hM L).finrank_eq], ?_⟩
  rintro _ ⟨u, hu, rfl⟩ i
  refine (de_map h1 y u i).trans ?_
  rw [Finset.sum_congr rfl fun j _ => by rw [h3 u hu j]]; rfl

variable {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}

theorem cM_one : C86.cM W 1 = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [C86.cM]
  · simp [C86.cM, h]

/-- the points `ω^j w x` -/
def orb (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (ω : ℂ) (x : Fin n → ℂ) : Set (Fin n → ℂ) := {y | ∃ (j : ℕ) (w : W), y = ω ^ j • (C86.cM W w *ᵥ x)}

/-- **the points on the lines of the orbit of `x`**: let `T` be a system of `(W, k)`, `k = m + 1`, and `x ≠ 0` a fixed point such that `dT(x)` fixes each vector orthogonal to `x`. Then the points `ω^j w x` are fixed points of `T` with
multiplicities of at least `2^(n-1)`, their number is at least `n k h`, and the number of the fixed points of `T` is at most `(kh+1)^n - (2^(n-1) - 1)` times their number -/
theorem line_points {m : ℕ} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : PARKSTRONG.Choice W c m T) {x : Fin n → ℂ} (hx0 : x ≠ 0) (hx : x ∈ VT T)
    (hu : ∀ u, x ⬝ᵥ u = 0 → ∀ i, NCL.de x u (T i) = u i) {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * orderOf c)) :
    (∀ y ∈ orb W ω x, y ∈ VT T ∧ 2 ^ (n - 1) ≤ mult T y) ∧ n * ((m + 1) * orderOf c) ≤ (orb W ω x).ncard ∧
      (VT T).ncard + (orb W ω x).ncard * (2 ^ (n - 1) - 1) ≤ ((m + 1) * orderOf c + 1) ^ n := by
  classical
  have hh : 0 < orderOf c := HXP6R95Aux.order_pos hW c
  set q := (m + 1) * orderOf c with hq
  have hq0 : 0 < q := Nat.mul_pos (Nat.succ_pos m) hh
  have hD : 2 ≤ q + 1 := by omega
  haveI := (quot_finrank hD hT.hom hT.zero).1
  have hω0 : ω ≠ 0 := hω.ne_zero hq0.ne'
  have hM : ∀ (j : ℕ) (w : W) y i, eval ((ω ^ j • C86.cM W w) *ᵥ y) (T i) = ∑ l, (ω ^ j • C86.cM W w) i l * eval y (T l) := fun j w y i => by
    rw [smul_mulVec, NCL.Dat.hom_eval (hT.hom i), hT.equiv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul, mul_assoc, pow_succ, ← pow_mul, mul_comm j q, pow_mul, hω.pow_eq_one, one_pow, one_mul]
  have hinj : ∀ (j : ℕ) (w : W), Function.Injective (ω ^ j • C86.cM W w).mulVecLin := fun j w => by
    have h1 : C86.cM W w⁻¹ * C86.cM W w = 1 := by
      rw [C86.cM_eq, C86.cM_eq, ← NCL.cmat_mul, inv_mul_cancel, ← C86.cM_eq]
      exact cM_one
    refine Function.LeftInverse.injective (g := (ω⁻¹ ^ j • C86.cM W w⁻¹).mulVecLin) fun y => ?_
    simp only [Matrix.mulVecLin_apply, mulVec_mulVec]
    rw [Matrix.smul_mul, Matrix.mul_smul, h1, smul_smul, ← mul_pow, inv_mul_cancel₀ hω0, one_pow, one_smul, one_mulVec]
  have hmany : Many T (n - 1) x := by
    refine ⟨LinearMap.ker (dotProductBilin ℂ ℂ x), ?_, fun u hu' i => hu u hu' i⟩
    have h1 := LinearMap.finrank_range_add_finrank_ker (dotProductBilin ℂ ℂ x)
    have h2 := (LinearMap.range (dotProductBilin ℂ ℂ x)).finrank_le
    rw [finrank_self] at h2
    rw [finrank_fin_fun] at h1; omega
  have hpts : ∀ y ∈ orb W ω x, y ∈ VT T ∧ 2 ^ (n - 1) ≤ mult T y := by
    rintro _ ⟨j, w, rfl⟩
    rw [← smul_mulVec]
    have h1 : (ω ^ j • C86.cM W w) *ᵥ x ∈ VT T := fun i => by
      rw [hM j w x i, Finset.sum_congr rfl fun l _ => by rw [hx l]]; rfl
    exact ⟨h1, (hmany.map (hinj j w) (hM j w)).mult h1⟩
  have hcount := count_le hD hT.hom hT.zero (Z := orb W ω x) (fun y hy => (hpts y hy).1) (m := 2 ^ (n - 1) - 1) fun y hy => by
    rw [Nat.sub_add_cancel Nat.one_le_two_pow]; exact (hpts y hy).2
  refine ⟨hpts, ?_, hcount.2⟩
  -- the lines of the orbit span the space
  let S : Set (Fin n → ℂ) := Set.range fun w : W => C86.cM W w *ᵥ x
  have hspan : Submodule.span ℂ S = ⊤ := by
    refine (HXP6R95Aux.irr hW hc (Submodule.span ℂ S) fun w y hy => ?_).resolve_left fun h0 => hx0 ?_
    · rw [← C86.cM_eq]
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨w', rfl⟩ := hy
        refine Submodule.subset_span ⟨w * w', ?_⟩
        change C86.cM W (w * w') *ᵥ x = C86.cM W w *ᵥ (C86.cM W w' *ᵥ x)
        rw [mulVec_mulVec, C86.cM_eq, C86.cM_eq, C86.cM_eq, ← NCL.cmat_mul]
      | zero => rw [mulVec_zero]; exact zero_mem _
      | add y z _ _ hy hz => rw [mulVec_add]; exact add_mem hy hz
      | smul r y _ hy => rw [mulVec_smul]; exact Submodule.smul_mem _ _ hy
    · have h1 : C86.cM W 1 *ᵥ x ∈ Submodule.span ℂ S := Submodule.subset_span ⟨1, rfl⟩
      rw [h0, Submodule.mem_bot, cM_one, one_mulVec] at h1
      exact h1
  obtain ⟨g, hg1, -, hg3⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ S
  have hn : finrank ℂ (Submodule.span ℂ S) = n := by rw [hspan, finrank_top, finrank_fin_fun]
  let F : Fin (finrank ℂ (Submodule.span ℂ S)) × Fin q → Fin n → ℂ := fun a => ω ^ (a.2 : ℕ) • g a.1
  have hF : Function.Injective F := fun a b hab => by
    have h1 : a.1 = b.1 := by
      by_contra hne
      have h2 := (linearIndependent_iff'.mp hg3) {a.1, b.1} (fun i => if i = a.1 then ω ^ (a.2 : ℕ) else -ω ^ (b.2 : ℕ)) (by
        rw [Finset.sum_pair hne, if_pos rfl, if_neg (Ne.symm hne), neg_smul, ← sub_eq_add_neg, sub_eq_zero]; exact hab) a.1 (by simp)
      simp only [if_true] at h2
      exact pow_ne_zero _ hω0 h2
    refine Prod.ext h1 (Fin.ext ?_)
    have h2 : ω ^ (a.2 : ℕ) • g a.1 = ω ^ (b.2 : ℕ) • g a.1 := by rw [show ω ^ (b.2 : ℕ) • g a.1 = F b by rw [h1]]; exact hab
    exact hω.pow_inj a.2.2 b.2.2 (smul_left_injective ℂ (hg3.ne_zero a.1) h2)
  have hsub : Set.range F ⊆ orb W ω x := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨w, hw⟩ := hg1 a.1
    exact ⟨a.2, w, by simp only [F]; rw [← hw]⟩
  have h1 := Set.ncard_le_ncard hsub (hcount.1.subset fun y hy => (hpts y hy).1)
  rw [← Set.image_univ, Set.ncard_image_of_injective _ hF, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hn] at h1
  exact h1

/-- **a system with few fixed points**: for `n ≥ 3` and each `k = m + 1` some system of `(W, k)` has a fixed point `x ≠ 0` such that the points `ω^j w x`, at least `n k h` in number, have multiplicities of at least `2^(n-1)`. So this system
has at most `(kh+1)^n - n k h (2^(n-1) - 1)` fixed points -/
theorem few_points {m : ℕ} (hn : 3 ≤ n) (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) :
    ∃ T : Fin n → MvPolynomial (Fin n) ℂ, PARKSTRONG.Choice W c m T ∧ ∃ x ∈ VT T, x ≠ 0 ∧
      (∀ ω : ℂ, IsPrimitiveRoot ω ((m + 1) * orderOf c) → (∀ y ∈ orb W ω x, y ∈ VT T ∧ 2 ^ (n - 1) ≤ mult T y) ∧ n * ((m + 1) * orderOf c) ≤ (orb W ω x).ncard) ∧
      (VT T).ncard + n * ((m + 1) * orderOf c) * (2 ^ (n - 1) - 1) ≤ ((m + 1) * orderOf c + 1) ^ n := by
  have := hW.fin
  have := Fintype.ofFinite W
  obtain ⟨D, hDc, hρ, hh⟩ := PARKRANGE.get_dat hW hc
  obtain ⟨T, z, u, hom, hE, hsys, hz, -, -, b, hb1, hb2⟩ := AppendixB.exists_system hn hW hc m hDc hρ
  have hT : PARKSTRONG.Choice W c m T := {
    hom := fun j => by rw [← hh]; exact hom j
    zero := hsys
    fin := C86.finite_quot hsys
    equiv := fun w z i => by
      have hm : C86.cM W w = D.R w := by rw [C86.cM_eq, NCL.Dat.R, hρ]; rfl
      rw [hm]
      exact congrFun (hE w z) i }
  have hh0 : 0 < orderOf c := HXP6R95Aux.order_pos hW c
  set q := (m + 1) * orderOf c with hq
  have hq0 : 0 < q := Nat.mul_pos (Nat.succ_pos m) hh0
  have hb0 : b ≠ 0 := fun h => hz (hsys z fun j => by rw [hb1, h, zero_mul])
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq b⁻¹ hq0
  have hs0 : s ≠ 0 := fun h => by rw [h, zero_pow hq0.ne'] at hs; exact inv_ne_zero hb0 hs.symm
  have hx : s • z ∈ VT T := fun i => by
    rw [NCL.Dat.hom_eval (hT.hom i), hb1, pow_succ, hs, Pi.smul_apply, smul_eq_mul]; field_simp
  have hd : ∀ u, (s • z) ⬝ᵥ u = 0 → ∀ i, NCL.de (s • z) u (T i) = u i := fun u hu i => by
    have hu' : z ⬝ᵥ (s⁻¹ • u) = 0 := by
      rw [smul_dotProduct, smul_eq_mul] at hu
      rw [dotProduct_smul, (mul_eq_zero.mp hu).resolve_left hs0, smul_zero]
    have h1 := de_map (M := s • 1) (M' := s ^ (q + 1) • 1) (T := T) (fun y i => by
      rw [smul_mulVec, one_mulVec, NCL.Dat.hom_eval (hT.hom i)]; simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; rfl) z (s⁻¹ • u) i
    rw [smul_mulVec, smul_mulVec, one_mulVec, one_mulVec, smul_smul, mul_inv_cancel₀ hs0, one_smul] at h1
    rw [h1, Finset.sum_congr rfl fun j _ => by rw [hb2 _ hu' j]]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Matrix.smul_apply, Matrix.one_apply, Ne.symm hj]) (fun hi => absurd (Finset.mem_univ i) hi)]
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, zero_add, Pi.smul_apply, pow_succ, hs]
    field_simp
  refine ⟨T, hT, s • z, hx, smul_ne_zero hs0 hz, fun ω hω => ?_, ?_⟩
  · have h1 := line_points hW hc hT (smul_ne_zero hs0 hz) hx hd hω
    exact ⟨h1.1, h1.2.1⟩
  · have h1 := line_points hW hc hT (smul_ne_zero hs0 hz) hx hd (Complex.isPrimitiveRoot_exp q hq0.ne')
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h1.2.1) _) h1.2.2

end points

end StrongParking.NewMultiplicity
