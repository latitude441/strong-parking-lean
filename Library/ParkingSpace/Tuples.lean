/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.ParkingSpace.Orbits

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Proposition 11.2 (2), The Strong Parking Conjecture for reflection groups.

Objects. W is a finite irreducible complex reflection group on V = C^n in the setting of the paper (Setting): basic invariants f_1, ..., f_n of the degrees d_1 <= ... <= d_n = h, a homogeneous basis of the equivariant vector fields with coefficients of the degrees d*_j + 1, and d_i + d*_i = h. The quotient map is x -> s = (f_1(x), ..., f_n(x)). A complex number t is a root of the point s if s + t*e_n is in the discriminant. The scaling is l*s = (l^{d_i}*s_i). M = M_0 + s_n*M_1 is the pencil of the paper (IsPencil), U = M*M_1^{-1}, and A_psi(s) = -psi(-U(s)) e_n.
The element c has a regular eigenvector for the eigenvalue exp(-2*pi*i/h) (IsRegFor); regular means that only 1 in W fixes it.
NC^(k) is the set of the tuples (v_0, ..., v_k) in W with v_0*v_1*...*v_k = c and l(v_0) + ... + l(v_k) = n, where l is the reflection length. For b = c*v_k*c^{-1} the maps are g'(v_0, ..., v_k) = (b, v_0, ..., v_{k-1}) (rotH) and, for k >= 1, g(v_0, ..., v_k) = (b*v_0*b^{-1}, b, v_1, ..., v_{k-1}) (rotG).
In the first two lemmas D is the package of the invariant data of W (CDat) with the complement Q of the discriminant, ZZ(D, M) is the set of the points z = (z_i) of the orbit space at which the maps G_M and G_0 of the package agree, and Rts(M, z) says that each u with z - u*e_n not in Q satisfies u*(u^M - 1) = 0.

rt_twist. Let l^h = -1. Then the scaling by l carries s + t*e_n to l*s + l^h*t*e_n = l*s - t*e_n. The scaling by l comes from the multiplication by l on V, which does not change stabilizers. So it keeps the discriminant. Hence s + t*e_n is in the discriminant if and only if l*s - t*e_n is.
ZZ_iff. Write z as the image of x in V. By Gp_fix the point z is in ZZ(D, M) if and only if x is a fixed point of the equivariant map Th_M of the package. By the two lemmas Rts_of_Th and Th_of_Rts this holds if and only if Rts(M, z) holds.

lab_ex. Let m >= 0 and M = m+1. Let S_M be the set of the points s for which each root t satisfies t*(t^M - 1) = 0. Take l with l^h = -1. By rt_twist and ZZ_iff, s is in S_M if and only if l*s is in ZZ(D, M). The theorem on tuples of the sieving part (tuples) gives a bijection Psi from ZZ(D, M) onto NC^(M) that carries the scaling by exp(2*pi*i/(M*h)) to g, and for which the entry 0 of Psi(z) is 1 if and only if z is not in the discriminant. Put lab(s) = Psi(l*s). The two scalings commute, so lab has the same properties on S_M; its entry 0 is 1 if and only if 0 is not a root of s.

proposition_tuples_two. Let psi = t^{k+1} - 1. By proposition_zeros_one, A_psi(s) = 0 if and only if t^{k+1} = 1 for each root t of s. This holds if and only if each root satisfies t*(t^{k+1} - 1) = 0 and 0 is not a root. So the zeros of A_psi are the points of S_{k+1} for which the entry 0 of lab(s) is 1. For a tuple with the entry v_0 = 1, the tuple is in NC^(k+1) if and only if (v_1, ..., v_{k+1}) is in NC^(k), since l(1) = 0. So lab'(s) = (the entries 1, ..., k+1 of lab(s)) is a bijection from the zeros onto NC^(k). For v_0 = 1 the map g gives (1, b, v_1, ..., v_k), whose last k+1 entries are g'(v_1, ..., v_{k+1}). This is the rule for the scaling.

=== STATEMENTS
* rt_twist : Let W be a finite group of complex n x n matrices with a package D of invariant data (basic invariants p, degrees d with the last degree h, and a dual basis of equivariant fields), whose representation is the given one by matrices. Let l be a complex number, l not 0, with l^h = -1. Then for each s in C^n and each t in C: s + t*e_n is in the discriminant (t is a root of s) if and only if l*s - t*e_n is not in the complement Q of the discriminant, where l*s = (l^{d_i}*s_i).
  Reader verdict: FAITHFUL
* ZZ_iff : Let D be a package of invariant data of a finite group W of complex n x n matrices, M a natural number and z in C^n. Then z is in the zero set ZZ(D, M) (all n coordinates of the maps G_M and G_0 on the orbit space agree at z) if and only if each complex u for which z - u*e_n is not in the complement Q of the discriminant satisfies u*(u^M - 1) = 0.
  Reader verdict: FAITHFUL
* proposition_tuples_two : Let W be a finite irreducible complex reflection group on C^n in the setting of the paper (degrees d_1 <= ... <= d_n = h, codegrees with d_i + d*_i = h), let M_0 + s_n*M_1 be its pencil, let k >= 0 be a natural number, and let c in W have an eigenvector with trivial stabilizer for the eigenvalue exp(2*pi*i/h)^{-1}. Then there is a map lab' that is a bijection from the set of the zeros of A_psi, psi = t^{k+1} - 1, onto the set NC^(k) of the tuples (v_0, ..., v_k) of elements of W with the product c and with the sum of the reflection lengths equal to n, such that for each zero s of A_psi: lab'(eta*s) = (c*v_k*c^{-1}, v_0, ..., v_{k-1}) if lab'(s) = (v_0, ..., v_k), where eta = exp(2*pi*i/((k+1)*h)) and eta*s = (eta^{d_i}*s_i).
  Reader verdict: FAITHFUL
-/

/-! # Tuples of zeros and chains of noncrossing partitions

-/

set_option linter.unusedSectionVars false

set_option linter.style.haveILetI false

set_option linter.deprecated false

open MvPolynomial Module Matrix

open scoped ComplexOrder

namespace ComplexParking

namespace Printed

open NCL NCL.CRG NCL.CRG.Rp ComplexParking.WellGen

open ComplexParking.Sieve (ZZ NC rotH rotG tuples)

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

variable {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ} {last : Fin n} {h : ℕ}

variable {M0 M1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)}

/-- the rotation by `l` with `l^h = -1` carries the line `s + t e_n` to the line `l * s - t e_n` -/
theorem rt_twist [Fintype W] {D : CDat (Fin n) W} (hR : ∀ w, D.R w = mat w) {l : ℂ} (hl0 : l ≠ 0) (hl : l ^ D.h = -1) (s : Fin n → ℂ) (t : ℂ) :
    IsRt W D.p D.last s t ↔ D.sc l s - t • D.e ∉ D.Q := by
  rw [isRt_iff hR, ne_eq, ← D.mem_Q_iff_K]
  have h3 : D.sc l s - t • D.e = D.sc l (s - (-t) • D.e) := by
    have := D.sc_line l s t
    rw [hl] at this
    rw [neg_smul, sub_neg_eq_add, this, neg_one_mul, neg_smul, sub_eq_add_neg]
  obtain ⟨y, hy⟩ := D.P_surj (s - (-t) • D.e)
  rw [h3, ← hy, ← D.P_smul, D.mem_Q, D.mem_Q]
  refine not_congr (forall_congr' fun w => ?_)
  rw [map_smul]
  exact imp_congr_left ⟨fun h => by rw [h], fun h => smul_right_injective _ hl0 h⟩

theorem ZZ_iff [Fintype W] (D : CDat (Fin n) W) (M : ℕ) (z : Fin n → ℂ) : z ∈ ZZ D M ↔ D.Rts M z := by
  obtain ⟨x, rfl⟩ := D.P_surj z
  exact (D.Gp_fix M x).trans ⟨fun h => D.Rts_of_Th h, fun h => D.Th_of_Rts h⟩

/-- the label map on the points with all roots in `{0} ∪ {t : t^M = 1}`, `M = m + 1` -/
theorem lab_ex (S : Setting W f d θ ds last h) (m : ℕ) {c : W} (hc : IsRegFor W c (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹) :
    ∃ lab : (Fin n → ℂ) → Fin (m + 2) → W, Set.BijOn lab {s | ∀ t, IsRt W f last s t → t * (t ^ (m + 1) - 1) = 0} (NC c (m + 1)) ∧
      (∀ s, (∀ t, IsRt W f last s t → t * (t ^ (m + 1) - 1) = 0) → lab (wsc d (Complex.exp (2 * Real.pi * Complex.I / ((m + 1 : ℕ) * h))) s) = rotG c (lab s)) ∧
      ∀ s, (∀ t, IsRt W f last s t → t * (t ^ (m + 1) - 1) = 0) → (lab s 0 = 1 ↔ ¬ IsRt W f last s 0) := by
  haveI := S.fin.finite
  haveI := Fintype.ofFinite W
  have hW := S.fin
  have hD := S.isDual
  obtain ⟨D, μ, hμ, rfl, rfl, rfl, rfl, hR, h6, h7, h8⟩ := S.dat
  obtain ⟨l, hl0, hl⟩ := exists_twist D.h_pos
  have hh : (D.h : ℂ) ≠ 0 := by exact_mod_cast D.h_pos.ne'
  have hm : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((m + 1 : ℕ) * D.h)) with hωd
  have hω : IsPrimitiveRoot ω ((m + 1) * D.h) := by
    have := Complex.isPrimitiveRoot_exp ((m + 1) * D.h) (Nat.mul_pos (Nat.succ_pos m) D.h_pos).ne'
    rwa [show (((m + 1) * D.h : ℕ) : ℂ) = ((m + 1 : ℕ) : ℂ) * D.h by push_cast; ring] at this
  have hω1 : ω ^ (m + 1) = Complex.exp (2 * Real.pi * Complex.I / D.h) := by
    rw [hωd, ← Complex.exp_nat_mul]; congr 1; field_simp
  obtain ⟨Ψ, h1, h2, h3⟩ := tuples hW D hD hR m hω (c := c) (by rw [hω1]; exact hc)
  have hZ : ∀ s, (∀ t, IsRt W D.p D.last s t → t * (t ^ (m + 1) - 1) = 0) ↔ D.sc l s ∈ ZZ D (m + 1) := fun s => by
    rw [ZZ_iff]; exact forall_congr' fun t => imp_congr_left (rt_twist hR hl0 hl s t)
  have hsc : ∀ (a : ℂ) s, wsc D.d a s = D.sc a s := fun a s => funext fun i => rfl
  have hinv : ∀ {a : ℂ}, a ≠ 0 → ∀ s, D.sc a (D.sc a⁻¹ s) = s := fun ha s => by
    rw [← D.sc_mul, mul_inv_cancel₀ ha]; funext i; simp [CDat.sc]
  have hinv' : ∀ {a : ℂ}, a ≠ 0 → ∀ s, D.sc a⁻¹ (D.sc a s) = s := fun ha s => by
    rw [← D.sc_mul, inv_mul_cancel₀ ha]; funext i; simp [CDat.sc]
  refine ⟨fun s => Ψ (D.sc l s), ⟨fun s hs => h1.1 ((hZ s).mp hs), fun s hs s' hs' he => ?_, fun v hv => ?_⟩, fun s hs => ?_, fun s hs => ?_⟩
  · have := h1.2.1 ((hZ s).mp hs) ((hZ s').mp hs') he
    rw [← hinv' hl0 s, this, hinv' hl0]
  · obtain ⟨z, hz, rfl⟩ := h1.2.2 hv
    refine ⟨D.sc l⁻¹ z, (hZ _).mpr (by rwa [hinv hl0]), ?_⟩
    change Ψ (D.sc l (D.sc l⁻¹ z)) = _
    rw [hinv hl0]
  · change Ψ (D.sc l (wsc D.d ω s)) = _
    rw [hsc, ← D.sc_mul, mul_comm, D.sc_mul, h2 _ ((hZ s).mp hs)]
  · change Ψ (D.sc l s) 0 = 1 ↔ _
    rw [h3 _ ((hZ s).mp hs), rt_twist hR hl0 hl, zero_smul, sub_zero, not_not]

theorem rlen_one' : rlen (1 : W) = 0 := le_antisymm (by simpa using rlen_le (w := (1 : W)) (l := []) (by simp) rfl) bot_le

/-- **Proposition 11.2 (2).** For `k ≥ 0` there is a bijection `lab'` from the set of the zeros of `A_ψ`, `ψ = t^(k+1) - 1`, onto `NC^(k)`, with
`lab'(η₀ * s) = ĝ(lab'(s))`, `η₀ = e^(2πi/((k+1)h))`. -/
theorem proposition_tuples_two (S : Setting W f d θ ds last h) (hM : IsPencil f θ last M0 M1) (k : ℕ) {c : W} (hc : IsRegFor W c (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹) :
    ∃ lab' : (Fin n → ℂ) → Fin (k + 1) → W, Set.BijOn lab' {s | Apsi last M0 M1 (Polynomial.X ^ (k + 1) - 1) s = 0} (NC c k) ∧
      ∀ s, Apsi last M0 M1 (Polynomial.X ^ (k + 1) - 1) s = 0 →
        lab' (wsc d (Complex.exp (2 * Real.pi * Complex.I / ((k + 1 : ℕ) * h))) s) = rotH c (lab' s) := by
  obtain ⟨lab, h1, h2, h3⟩ := lab_ex S k hc
  have h0 : ∀ s, Apsi last M0 M1 (Polynomial.X ^ (k + 1) - 1) s = 0 ↔ (∀ t, IsRt W f last s t → t * (t ^ (k + 1) - 1) = 0) ∧ ¬ IsRt W f last s 0 := fun s => by
    rw [(proposition_zeros_one S hM).1]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    constructor
    · refine fun h => ⟨fun t ht => by rw [h t ht, mul_zero], fun h4 => ?_⟩
      have := h 0 h4
      rw [zero_pow (Nat.succ_ne_zero k)] at this
      norm_num at this
    · rintro ⟨h, h4⟩ t ht
      exact (mul_eq_zero.mp (h t ht)).resolve_left fun h5 => h4 (h5 ▸ ht)
  have hcons : ∀ v : Fin (k + 2) → W, v 0 = 1 → (v ∈ NC c (k + 1) ↔ Fin.tail v ∈ NC c k) := fun v hv => by
    simp only [NC, Set.mem_ofPred_eq]
    rw [List.ofFn_succ, List.prod_cons, hv, one_mul, Fin.sum_univ_succ, hv, rlen_one', zero_add]
    rfl
  simp only [h0]
  refine ⟨fun s => Fin.tail (lab s), ⟨fun s hs => (hcons _ ((h3 s hs.1).mpr hs.2)).mp (h1.1 hs.1), fun s hs s' hs' he => h1.2.1 hs.1 hs'.1 ?_, fun v hv => ?_⟩, fun s hs => ?_⟩
  · rw [← Fin.cons_self_tail (lab s), ← Fin.cons_self_tail (lab s'), (h3 s hs.1).mpr hs.2, (h3 s' hs'.1).mpr hs'.2]
    exact congrArg _ he
  · have hv' : (Fin.cons 1 v : Fin (k + 2) → W) ∈ NC c (k + 1) := (hcons _ rfl).mpr hv
    obtain ⟨s, hs, he⟩ := h1.2.2 hv'
    refine ⟨s, ⟨hs, (h3 s hs).mp (by rw [he]; rfl)⟩, ?_⟩
    change Fin.tail (lab s) = v
    rw [he, Fin.tail_cons]
  · change Fin.tail (lab _) = _
    rw [h2 s hs.1]
    have h4 := (h3 s hs.1).mpr hs.2
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

end Printed

end ComplexParking
