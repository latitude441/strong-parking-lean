/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.ExampleS3Labels

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Example 11.5: the types of the noncrossing partitions of S_3

* `example_types` : Example 11.5.

=== NOTATION
The numbers of statements and formulas are the numbers of the paper "The Strong Parking Conjecture for reflection groups".
W = S_3 is the group `Dih 3` of the matrices diag(a, b) and antidiag(b, a) with a b = 1 and a^3 = 1, on C^2 with the coordinates (z, w).
ζ = `ze 3` = e^(2πi/3), h = 3, f_1 = z w, f_2 = -(z^3 + w^3) (`fD 3`), ξ_1 = -(w^2, z^2), ξ_2 = (z, w)/3 (`θD 3`), π = (f_1, f_2) (`Pm`),
e_2 = `en 1`. c = `cD 3`, s_l = `sD 3 l`. In Lean the index of the last coordinate is 1, so s_1 and s_2 are `s 0` and `s 1`.
For k = 1 the elements of NC^(1) are the pairs (v_0; v_1) with v_0 v_1 = c and l(v_0) + l(v_1) = 2; `gen (cD 3) 0` is the generator of the cyclic group. The type of
the pair is the orbit of Fix(v_0). Γ_X (`Gam`) is the stabilizer of X divided by its pointwise stabilizer, E_ν = ker(ν - ω^(-j)) in X (`eigIn`), and
χ_X(E, q) (`chi`) is the polynomial of Theorem 11.4.

=== HAND PROOF (the computation of the example; completed from the Lean proof, after it)
The reflections of W are s_0, s_1, s_2, and c is not a reflection and not 1. So l(c) = 2, and the pairs are (1; c), (c; 1) and (s_l; s_(l-1)), since c = s_l s_(l-1) and
s_l^(-1) c = s_(l-1). These are 5. The flats are V, the three mirrors and 0. The mirrors are the lines of (1, ζ^l). They are different, and
two of them meet in 0. For the arrangement of three lines in the plane χ(q) = q^2 - 3q + 2 = (q - 1)(q - 2), and for the point 0 in a line χ(q) = q - 1.
Γ_V = W has 6 elements, and (4 - 1)(4 - 2)/6 = 1. An element of W that maps the line of (1, ζ^l) to itself is 1 or s_l: the only eigenlines of a rotation of
order 3 are the two axes, and s_m maps the line of (1, ζ^l) to the line of (1, ζ^(2m-l)). Both 1 and s_l are 1 on the line. So Γ_X = 1 and the number is 4 - 1 = 3. The type 0 has the pair (c; 1) only.
Let j = 1 and let ω have the order 3. For X = V: a rotation of order 3 has the eigenvalues ζ and ζ^(-1), each once, with the axes of the coordinates as eigenlines.
So E_ν is an axis. An axis is in no mirror, so the number of its points off the mirrors is χ = q - 1 = 4 - 1. For ν = 1 and for a reflection ω^(-1) is not
an eigenvalue, so E_ν = 0. This is in a mirror, so χ = 0. The sum is 3 + 3 = 6, and 6/6 = 1. For a mirror X only ν = 1 occurs, and
E_ν = 0 is in each mirror. So the number is 0. For X = 0 it is 1. The generator maps (v_0; v_1) to its conjugate with c. c s_l c^(-1) = s_(l+2) ≠ s_l. So
1 and c are fixed and the s_l are not. With d = 2, 3 and h = 3 the q-Catalan function is (1-q^5)(1-q^6) / ((1-q^2)(1-q^3)) = 1 + q^2 + q^3 + q^4 + q^6, because
(1 + q^2 + q^3 + q^4 + q^6)(1 - q^2)(1 - q^3) = (1 - q^5)(1 - q^6). By Theorem 11.1 (2) no other polynomial has this property. At
q = e^(2πi/3) it is 1 + q^2 + 1 + q + 1 = 2 = (3+3)/3.

=== FIDELITY
The printed text:
\begin{example}\label{ncp:ex:s3}
Let $W = S_3$, $h = 3$, $k = 1$. So $kh+1 = 4$. The numbers of type $V$, of the type of a mirror and of type $0$ are $(4-1)(4-2)/6 = 1$, $4 - 1 = 3$ and $1$. Let $j = 1$. For $X = V$ only the two elements $\nu$ of order $3$ contribute, each with $4 - 1$, and $6/6 = 1$. For a mirror $X$ the group $\Gamma_X$ is trivial, and $\ker(1 - \omega^{-1}) = 0$ is contained in the other mirrors, so the number is $0$. For $X = 0$ it is $1$. So the conjugation by $c$ fixes two of the five noncrossing partitions, $1$ and $c$. This agrees with $\mathrm{Cat}^{(1)}(e^{2\pi i/3}) = (3+3)/3 = 2$.
\end{example}

The Lean statement in words:
* example_types : the elements of NC^(1) are (1; c), (c; 1), (s_l; s_(l-1)), and there are 5; the flats are V, the mirrors Fix(s_l) and 0. |Γ_V| = 6, χ_V = (q-1)(q-2), there is 1
  element of type V, and (4-1)(4-2)/6 = 1; for each mirror X |Γ_X| = 1, χ_X = q - 1, and there are 4 - 1 elements of the type of X; there is 1 element of type 0. For each primitive
  third root of unity ω and j = 1: two ν in Γ_V have the order 3, for these χ_V(E_ν, 4) = 4 - 1, for the other ν it is 0, the sum is 6; for a mirror X and each ν E_ν = 0, and it is in
  each mirror. The numbers of the elements of type V, mirror and 0 that the generator fixes are 1, 0, 1. The generator is the conjugation by c. There are 5 elements p with
  l(p) + l(p^(-1) c) = 2, and those that commute with c are 1 and c, which are different. The polynomial Cat^(1)(q) exists: P = 1 + q^2 + q^3 + q^4 + q^6 is
  the only polynomial with non-negative integer coefficients and P(q) (1-q^2)(1-q^3) = (1-q^5)(1-q^6); at each complex q with q^2 ≠ 1 and q^3 ≠ 1 its value is the product of the (1 - q^(3+d_i))/(1 - q^(d_i)), d = 2, 3; and
  P(e^(2πi/3)) = (3+3)/3 = 2.

Differences between the Lean statement and the printed text:
- "contributes" is stated as: the summand χ_V(E_ν, 4) of the other ν is 0.
- "the type of a mirror": each mirror X gives the same type, and the statement is given for each mirror.
- The explicit form 1 + q^2 + q^3 + q^4 + q^6 of Cat^(1)(q) is not printed in the example. It is added.
- "the five noncrossing partitions" are the first components v_0; both forms are stated.

No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.

=== STATEMENTS
* example_types : Example 11.5, for c = diag(ζ^(-1), ζ), the Coxeter element of Example 6.7. The conjugate element c^(-1) has no separate statement.
  Reader verdict: SAME as the printed example
-/

open Module Matrix

namespace StrongParking.ExampleS3

open ComplexParking ComplexParking.Printed ComplexParking.PLP8 ComplexParking.Types

instance dih_fin : Finite (Dih 3) := (dih_crg h3).finite

/-! ## Mirrors and flats -/
theorem mem_fix {w : Dih 3} {x : Fin 2 → ℂ} : x ∈ fixSp w ↔ mat w *ᵥ x = x := by
  rw [fixSp, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; rfl

theorem mem_mi {l : ℤ} {x : Fin 2 → ℂ} : x ∈ fixSp (sD 3 l) ↔ x 1 = ze 3 ^ l * x 0 := by
  have hz := zpow_ne_zero l (ze_ne 3)
  rw [mem_fix]; conv_lhs => rw [v2 x]
  rw [sD_vec]
  constructor
  · intro h; exact (congrFun h 1).symm
  · intro h; rw [h, inv_mul_cancel_left₀ hz]

theorem rot_form {g : Dih 3} (h : (1 - mat g).rank = 2) : g = cD 3 ∨ g = (cD 3)⁻¹ := by
  have hz := ze_ne 3
  rcases el_cases h3 g with ⟨a, b, hab, hg⟩ | ⟨l, rfl⟩
  · have ha : a ^ 3 = 1 := by
      obtain ⟨g, a', b', hab', ha', hg'⟩ := g
      rcases hg' with hg' | hg'
      · have h1 := congrFun (congrFun (hg'.symm.trans hg) 0) 0
        simp at h1; rwa [← h1]
      · have h1 := congrFun (congrFun (hg'.symm.trans hg) 0) 0
        simp at h1; rw [← h1] at hab; simp at hab
    have hb : b = a⁻¹ := eq_inv_of_mul_eq_one_right hab
    rcases cube_cases ha with h1 | h1 | h1
    · exfalso
      have h2 : g = 1 := mat_inj (by rw [hg, ComplexParking.mat_one, Matrix.one_fin_two, hb, h1, inv_one])
      rw [h2, PLP8.rank_one] at h; omega
    · right
      rw [eq_comm, inv_eq_iff_mul_eq_one]
      exact mat_inj (by rw [ComplexParking.mat_mul, cD_mat, hg, hb, h1, ComplexParking.mat_one, Matrix.one_fin_two]; simp [hz])
    · left
      have h2 : a = (ze 3)⁻¹ := by rw [h1]; exact eq_inv_of_mul_eq_one_left (by linear_combination ze3)
      exact mat_inj (by rw [cD_mat, hg, hb, h2, inv_inv])
  · rw [rank_s] at h; omega

theorem three_cases (g : Dih 3) : g = 1 ∨ (g = cD 3 ∨ g = (cD 3)⁻¹) ∨ ∃ l : ℤ, g = sD 3 l := by
  rcases el_cases h3 g with ⟨a, b, hab, hg⟩ | h
  · by_cases h1 : g = 1
    · exact Or.inl h1
    · exact Or.inr (Or.inl (rot_form (rank_rot hab hg h1)))
  · exact Or.inr (Or.inr h)

theorem mirror_iff {H : Submodule ℂ (Fin 2 → ℂ)} : IsMirror (Dih 3) H ↔ ∃ l : ℤ, H = fixSp (sD 3 l) := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    rcases el_cases h3 r with ⟨a, b, hab, hg⟩ | ⟨l, rfl⟩
    · by_cases h1 : r = 1
      · rw [IsRefl, h1, PLP8.rank_one] at hr; omega
      · rw [IsRefl, rank_rot hab hg h1] at hr; omega
    · exact ⟨l, rfl⟩
  · rintro ⟨l, rfl⟩; exact ⟨_, rank_s l, rfl⟩

theorem z_cases (l : ℤ) : ∃ i : Fin 3, ze 3 ^ l = ze 3 ^ ((i : ℕ) : ℤ) := by
  rcases cube_cases (ze_zpow 3 l) with h | h | h
  · exact ⟨0, by simpa using h⟩
  · exact ⟨1, by simpa using h⟩
  · exact ⟨2, by rw [h]; norm_cast⟩

theorem s_cases (l : ℤ) : ∃ i : Fin 3, sD 3 l = sD 3 ((i : ℕ) : ℤ) := (z_cases l).imp fun _ h => (sD_eq_iff _ _).mpr h

theorem z_inj {i j : Fin 3} (h : ze 3 ^ ((i : ℕ) : ℤ) = ze 3 ^ ((j : ℕ) : ℤ)) : i = j := by
  rw [zpow_natCast, zpow_natCast] at h
  exact Fin.ext ((Complex.isPrimitiveRoot_exp 3 (by norm_num)).pow_inj i.2 j.2 h)

theorem mi_le {l l' : ℤ} (h : fixSp (sD 3 l) ≤ fixSp (sD 3 l')) : ze 3 ^ l = ze 3 ^ l' := by
  have : (![1, ze 3 ^ l] : Fin 2 → ℂ) ∈ fixSp (sD 3 l') := h (mem_mi.mpr (by simp))
  simpa using mem_mi.mp this

theorem mi_inf {l l' : ℤ} (h : ze 3 ^ l ≠ ze 3 ^ l') : fixSp (sD 3 l) ⊓ fixSp (sD 3 l') = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro x ⟨h1, h2⟩
  have h1 := mem_mi.mp h1; have h2 := mem_mi.mp h2
  have h4 : (ze 3 ^ l - ze 3 ^ l') * x 0 = 0 := by linear_combination h2 - h1
  have h5 : x 0 = 0 := (mul_eq_zero.mp h4).resolve_left (sub_ne_zero.mpr h)
  rw [v2 x, h1, h5, mul_zero]; funext i; fin_cases i <;> rfl

theorem mi_rank (l : ℤ) : finrank ℂ (fixSp (sD 3 l)) = 1 := by
  have : fixSp (sD 3 l) = Submodule.span ℂ {![1, ze 3 ^ l]} := by
    ext x; rw [mem_mi, Submodule.mem_span_singleton]
    constructor
    · intro h; refine ⟨x 0, ?_⟩; rw [v2 x, h]; funext i; fin_cases i <;> simp [mul_comm]
    · rintro ⟨a, rfl⟩; simp [mul_comm]
  rw [this]; exact finrank_span_singleton fun h => one_ne_zero (congrFun h 0)

theorem inters_ind {ℋ : Set (Submodule ℂ (Fin 2 → ℂ))} {P : Submodule ℂ (Fin 2 → ℂ) → Prop} (hP : ∀ Z, P Z → ∀ H ∈ ℋ, P (Z ⊓ H)) :
    ∀ (l : ℕ) (E : Submodule ℂ (Fin 2 → ℂ)) (H : Fin l → Submodule ℂ (Fin 2 → ℂ)), P E → (∀ i, H i ∈ ℋ) → P (E ⊓ ⨅ i, H i)
  | 0, E, H, h, _ => by simpa using h
  | l + 1, E, H, h, h' => by
    have := inters_ind hP l (E ⊓ H 0) (fun i => H i.succ) (hP E h _ (h' 0)) fun i => h' i.succ
    convert this using 1
    exact eq_of_forall_le_iff fun c => by simp only [le_inf_iff, le_iInf_iff, Fin.forall_fin_succ, and_assoc]

theorem class_ind {Z : Submodule ℂ (Fin 2 → ℂ)} (h : Z = ⊤ ∨ (∃ l : ℤ, Z = fixSp (sD 3 l)) ∨ Z = ⊥) (l' : ℤ) :
    Z ⊓ fixSp (sD 3 l') = ⊤ ∨ (∃ l : ℤ, Z ⊓ fixSp (sD 3 l') = fixSp (sD 3 l)) ∨ Z ⊓ fixSp (sD 3 l') = ⊥ := by
  rcases h with rfl | ⟨l, rfl⟩ | rfl
  · exact Or.inr (Or.inl ⟨l', top_inf_eq _⟩)
  · by_cases h : ze 3 ^ l = ze 3 ^ l'
    · exact Or.inr (Or.inl ⟨l', by rw [(sD_eq_iff l l').mpr h, inf_idem]⟩)
    · exact Or.inr (Or.inr (mi_inf h))
  · exact Or.inr (Or.inr (bot_inf_eq _))

theorem flat_iff (X : Submodule ℂ (Fin 2 → ℂ)) : IsFlat (Dih 3) X ↔ X = ⊤ ∨ (∃ l : ℤ, X = fixSp (sD 3 l)) ∨ X = ⊥ := by
  constructor
  · rintro ⟨l, H, hH, rfl⟩
    have := inters_ind (ℋ := {H | IsMirror (Dih 3) H}) (P := fun Z => Z = ⊤ ∨ (∃ l : ℤ, Z = fixSp (sD 3 l)) ∨ Z = ⊥)
      (fun Z hZ H hH => by obtain ⟨l', rfl⟩ := mirror_iff.mp hH; exact class_ind hZ l') l ⊤ H (Or.inl rfl) hH
    rwa [top_inf_eq] at this
  · rintro (rfl | ⟨l, rfl⟩ | rfl)
    · exact ⟨0, fun i => i.elim0, fun i => i.elim0, by simp⟩
    · exact ⟨1, fun _ => _, fun _ => mirror_iff.mpr ⟨l, rfl⟩, by simp⟩
    · refine ⟨2, ![fixSp (sD 3 0), fixSp (sD 3 1)], fun i => ?_, ?_⟩
      · fin_cases i
        · exact mirror_iff.mpr ⟨0, rfl⟩
        · exact mirror_iff.mpr ⟨1, rfl⟩
      · rw [eq_comm, eq_bot_iff, ← mi_inf (l := 0) (l' := 1) (by rw [zpow_zero, zpow_one]; exact (ze_one h3).symm)]
        exact le_inf (iInf_le _ 0) (iInf_le _ 1)

theorem off_top (H : Submodule ℂ (Fin 2 → ℂ)) : H ∈ mirOff (Dih 3) ⊤ ↔ ∃ l : ℤ, H = fixSp (sD 3 l) := by
  refine ⟨fun h => mirror_iff.mp h.1, fun ⟨l, h⟩ => ⟨mirror_iff.mpr ⟨l, h⟩, fun h1 => ?_⟩⟩
  rw [top_le_iff.mp h1] at h
  have := mi_rank l
  rw [← h, finrank_top] at this; simp at this

theorem off_mi (l : ℤ) (H : Submodule ℂ (Fin 2 → ℂ)) : H ∈ mirOff (Dih 3) (fixSp (sD 3 l)) ↔ ∃ l' : ℤ, H = fixSp (sD 3 l') ∧ ze 3 ^ l ≠ ze 3 ^ l' := by
  constructor
  · rintro ⟨h, h1⟩
    obtain ⟨l', rfl⟩ := mirror_iff.mp h
    exact ⟨l', rfl, fun h2 => h1 (by rw [(sD_eq_iff l l').mpr h2])⟩
  · rintro ⟨l', rfl, h⟩; exact ⟨mirror_iff.mpr ⟨l', rfl⟩, fun h1 => h (mi_le h1)⟩

theorem z_succ (l : ℤ) : ze 3 ^ l ≠ ze 3 ^ (l + 1) := fun h => by
  rw [zpow_add_one₀ (ze_ne 3)] at h
  exact ze_one h3 (mul_left_cancel₀ (zpow_ne_zero l (ze_ne 3)) (by rw [mul_one]; exact h.symm))

/-! ## The polynomials `χ` -/
theorem chi_line {X E : Submodule ℂ (Fin 2 → ℂ)} (hE : finrank ℂ E = 1) (hn : ∀ H ∈ mirOff (Dih 3) X, ¬ E ≤ H) (he : (mirOff (Dih 3) X).Nonempty) :
    Types.chi (Dih 3) X E = Polynomial.X - 1 := by
  classical
  obtain ⟨H0, hH0⟩ := he
  have hbot : ∀ Z : Submodule ℂ (Fin 2 → ℂ), Z ≤ E → Z ≠ E → Z = ⊥ := fun Z h1 h2 => by
    have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne h1 h2)
    exact Submodule.finrank_eq_zero.mp (by omega)
  have ht : (⊥ : Submodule ℂ (Fin 2 → ℂ)) ∈ Inters (mirOff (Dih 3) X) E := ⟨1, fun _ => H0, fun _ => hH0, by
    rw [iInf_const]; exact (hbot _ inf_le_left fun h => hn H0 hH0 (inf_eq_left.mp h)).symm⟩
  have hle : ∀ Z : IPos (Dih 3) X E, (OrderDual.ofDual Z).1 ≤ E := fun Z => by
    obtain ⟨l, H, -, h⟩ := (OrderDual.ofDual Z).2; rw [h]; exact inf_le_left
  let b := ibot (Dih 3) X E
  let t : IPos (Dih 3) X E := OrderDual.toDual ⟨⊥, ht⟩
  have hbt : b ≠ t := fun h => by
    have : E = ⊥ := congrArg (fun Z : IPos (Dih 3) X E => (OrderDual.ofDual Z).1) h
    rw [this, finrank_bot] at hE; omega
  have hsum : ∑ Z : IPos (Dih 3) X E, IncidenceAlgebra.mu ℤ b Z = 0 := by
    have h := IncidenceAlgebra.sum_Icc_mu_right (𝕜 := ℤ) b t
    rw [ite_eq_right hbt] at h
    rw [← h]; refine Finset.sum_congr (Finset.ext fun Z => ?_) fun _ _ => rfl
    rw [Finset.mem_Icc]
    exact ⟨fun _ => ⟨hle Z, bot_le (a := (OrderDual.ofDual Z).1)⟩, fun _ => Finset.mem_univ _⟩
  rw [Types.chi, ite_eq_right (fun ⟨H, h1, h2⟩ => hn H h1 h2)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)] at hsum ⊢
  rw [IncidenceAlgebra.mu_self] at hsum
  have e : ∀ Z ∈ Finset.univ.erase b, Polynomial.C (IncidenceAlgebra.mu ℤ (ibot (Dih 3) X E) Z) * Polynomial.X ^ finrank ℂ (OrderDual.ofDual Z).1 = Polynomial.C (IncidenceAlgebra.mu ℤ b Z) := fun Z hZ => by
    have h1 : (OrderDual.ofDual Z).1 = ⊥ := hbot _ (hle Z) fun h => (Finset.ne_of_mem_erase hZ) (Subtype.ext h)
    rw [h1, finrank_bot, pow_zero, mul_one]
  rw [Finset.sum_congr rfl e, ← map_sum, show ∑ Z ∈ Finset.univ.erase b, IncidenceAlgebra.mu ℤ b Z = -1 by linarith]
  have e2 : IncidenceAlgebra.mu ℤ (ibot (Dih 3) X E) b = 1 := IncidenceAlgebra.mu_self _
  have e3 : finrank ℂ (OrderDual.ofDual b).1 = 1 := hE
  rw [e2, e3]; simp [sub_eq_add_neg]

theorem chi_plane : Types.chi (Dih 3) ⊤ ⊤ = (Polynomial.X - 1) * (Polynomial.X - 2) := by
  classical
  have h2 : finrank ℂ (⊤ : Submodule ℂ (Fin 2 → ℂ)) = 2 := by rw [finrank_top]; simp
  have hn : ¬ ∃ H ∈ mirOff (Dih 3) ⊤, (⊤ : Submodule ℂ (Fin 2 → ℂ)) ≤ H := fun ⟨H, h1, h⟩ => h1.2 h
  have hL : ∀ i : Fin 3, fixSp (sD 3 ((i : ℕ) : ℤ)) ∈ Inters (mirOff (Dih 3) ⊤) ⊤ := fun i => ⟨1, fun _ => fixSp (sD 3 ((i : ℕ) : ℤ)), fun _ => (off_top _).mpr ⟨_, rfl⟩, by rw [iInf_const, top_inf_eq]⟩
  have ht : (⊥ : Submodule ℂ (Fin 2 → ℂ)) ∈ Inters (mirOff (Dih 3) ⊤) ⊤ := by
    refine ⟨2, ![fixSp (sD 3 0), fixSp (sD 3 1)], fun i => ?_, ?_⟩
    · fin_cases i
      · exact (off_top _).mpr ⟨0, rfl⟩
      · exact (off_top _).mpr ⟨1, rfl⟩
    · rw [eq_comm, eq_bot_iff, ← mi_inf (l := 0) (l' := 1) (by rw [zpow_zero, zpow_one]; exact (ze_one h3).symm), top_inf_eq]
      exact le_inf (iInf_le _ 0) (iInf_le _ 1)
  let b := ibot (Dih 3) ⊤ ⊤
  let t : IPos (Dih 3) ⊤ ⊤ := OrderDual.toDual ⟨⊥, ht⟩
  let L : Fin 3 → IPos (Dih 3) ⊤ ⊤ := fun i => OrderDual.toDual ⟨_, hL i⟩
  have rk : ∀ {Y Z : IPos (Dih 3) ⊤ ⊤}, Y = Z → finrank ℂ (OrderDual.ofDual Y).1 = finrank ℂ (OrderDual.ofDual Z).1 := fun h => by rw [h]
  have rb : finrank ℂ (OrderDual.ofDual b).1 = 2 := h2
  have rt : finrank ℂ (OrderDual.ofDual t).1 = 0 := finrank_bot ℂ _
  have rL : ∀ i, finrank ℂ (OrderDual.ofDual (L i)).1 = 1 := fun i => mi_rank _
  have hbt : b ≠ t := fun h => by have := rk h; omega
  have hbL : ∀ i, b ≠ L i := fun i h => by have := rk h; rw [rL] at this; omega
  have hLt : ∀ i, L i ≠ t := fun i h => by have := rk h; rw [rL] at this; omega
  have hLi : Function.Injective L := fun i j h => z_inj (mi_le (le_of_eq (congrArg (fun Z : IPos (Dih 3) ⊤ ⊤ => (OrderDual.ofDual Z).1) h)))
  have hall : ∀ Z : IPos (Dih 3) ⊤ ⊤, Z = b ∨ (∃ i, Z = L i) ∨ Z = t := fun Z => by
    obtain ⟨l, H, h1, h⟩ := (OrderDual.ofDual Z).2
    have := inters_ind (ℋ := mirOff (Dih 3) ⊤) (P := fun Z => Z = ⊤ ∨ (∃ l : ℤ, Z = fixSp (sD 3 l)) ∨ Z = ⊥)
      (fun Z hZ H hH => by obtain ⟨l', rfl⟩ := (off_top H).mp hH; exact class_ind hZ l') l ⊤ H (Or.inl rfl) h1
    rw [← h] at this
    rcases this with h | ⟨l, h⟩ | h
    · exact Or.inl (Subtype.ext h)
    · obtain ⟨i, hi⟩ := s_cases l
      exact Or.inr (Or.inl ⟨i, Subtype.ext (by rw [hi] at h; exact h)⟩)
    · exact Or.inr (Or.inr (Subtype.ext h))
  have hu : ∀ F : IPos (Dih 3) ⊤ ⊤ → Polynomial ℤ, ∑ Z, F Z = F b + ∑ i, F (L i) + F t := fun F => by
    have e : (Finset.univ : Finset (IPos (Dih 3) ⊤ ⊤)) = insert b (insert t (Finset.univ.image L)) := by
      ext Z; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
      rcases hall Z with h | ⟨i, h⟩ | h
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨i, h.symm⟩)
      · exact Or.inr (Or.inl h)
    rw [e, Finset.sum_insert, Finset.sum_insert, Finset.sum_image fun i _ j _ h => hLi h]
    · ring
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]; exact hLt
    · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]; exact ⟨hbt, fun i h => hbL i h.symm⟩
  have m0 : IncidenceAlgebra.mu ℤ b b = 1 := IncidenceAlgebra.mu_self _
  have m1 : ∀ i, IncidenceAlgebra.mu ℤ b (L i) = -1 := fun i => by
    have h := IncidenceAlgebra.sum_Icc_mu_right (𝕜 := ℤ) b (L i)
    rw [ite_eq_right (hbL i)] at h
    have e : Finset.Icc b (L i) = {b, L i} := by
      ext Z; rw [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨-, h1⟩
        rcases hall Z with h | ⟨j, h⟩ | h
        · exact Or.inl h
        · right; rw [h] at h1 ⊢
          have h1 : fixSp (sD 3 ((i : ℕ) : ℤ)) ≤ fixSp (sD 3 ((j : ℕ) : ℤ)) := h1
          rw [z_inj (mi_le h1)]
        · exfalso; rw [h] at h1
          have h1 : fixSp (sD 3 ((i : ℕ) : ℤ)) ≤ ⊥ := h1
          have h3 := mi_rank ((i : ℕ) : ℤ)
          rw [le_bot_iff.mp h1, finrank_bot] at h3; omega
      · have h0 : b ≤ L i := le_top (a := fixSp (sD 3 ((i : ℕ) : ℤ)))
        rintro (rfl | rfl)
        · exact ⟨le_rfl, h0⟩
        · exact ⟨h0, le_rfl⟩
    rw [e, Finset.sum_pair (hbL i), m0] at h; linarith
  have m2 : IncidenceAlgebra.mu ℤ b t = 2 := by
    have h := IncidenceAlgebra.sum_Icc_mu_right (𝕜 := ℤ) b t
    rw [ite_eq_right hbt] at h
    have e : Finset.Icc b t = Finset.univ := Finset.ext fun Z => by
      rw [Finset.mem_Icc]
      exact ⟨fun _ => Finset.mem_univ _, fun _ => ⟨le_top (a := (OrderDual.ofDual Z).1), bot_le (a := (OrderDual.ofDual Z).1)⟩⟩
    rw [e] at h
    have h' := hu fun Z => Polynomial.C (IncidenceAlgebra.mu ℤ b Z)
    rw [← map_sum, h] at h'
    simp only [m0, m1, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h'
    have h4 := congrArg (Polynomial.eval 0) h'
    simp at h4; linarith
  rw [Types.chi, ite_eq_right hn]
  refine (hu fun Z => Polynomial.C (IncidenceAlgebra.mu ℤ b Z) * Polynomial.X ^ finrank ℂ (OrderDual.ofDual Z).1).trans ?_
  simp only [m0, m1, m2, rb, rt, rL, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp; ring

theorem chi_zero : Types.chi (Dih 3) ⊥ ⊥ = 1 := by
  classical
  have hn : ¬ ∃ H ∈ mirOff (Dih 3) ⊥, (⊥ : Submodule ℂ (Fin 2 → ℂ)) ≤ H := fun ⟨H, h1, h⟩ => h1.2 h
  rw [Types.chi, ite_eq_right hn, Finset.sum_eq_single (ibot (Dih 3) ⊥ ⊥)]
  · rw [IncidenceAlgebra.mu_self]
    have : finrank ℂ (OrderDual.ofDual (ibot (Dih 3) ⊥ ⊥)).1 = 0 := finrank_bot ℂ _
    rw [this]; simp
  · intro Z _ h
    obtain ⟨l, H, h1, h2⟩ := (OrderDual.ofDual Z).2
    exact absurd (Subtype.ext (h2.trans (bot_inf_eq _))) h
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ## The groups `Γ_X` -/
theorem stab_top (w : Dih 3) : w ∈ setStab (Dih 3) ⊤ := by
  change (⊤ : Submodule ℂ (Fin 2 → ℂ)).map (mat w).mulVecLin = ⊤
  rw [eq_top_iff]; intro y _
  exact ⟨mat w⁻¹ *ᵥ y, trivial, by change mat w *ᵥ (mat w⁻¹ *ᵥ y) = y; rw [← mat_mulVec, mul_inv_cancel, ComplexParking.mat_one, one_mulVec]⟩

/-- `W = Γ_V` -/
noncomputable def gamHom : Dih 3 →* Gam (Dih 3) ⊤ := (QuotientGroup.mk' _).comp ((MonoidHom.id (Dih 3)).codRestrict _ stab_top)

theorem gam_bij : Function.Bijective gamHom := by
  constructor
  · rw [injective_iff_map_eq_one]
    intro w hw
    have h1 := (QuotientGroup.eq_one_iff _).mp hw
    exact mat_ext fun x => Subgroup.mem_subgroupOf.mp h1 x trivial
  · intro ν
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective ν
    exact ⟨w.1, rfl⟩

theorem mem_eig {w : Dih 3} {z : ℂ} {x : Fin 2 → ℂ} : x ∈ eigIn (Dih 3) ⊤ (gamHom w) z ↔ mat w *ᵥ x = z • x := by
  rw [eigIn, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hy
    exact congrArg Subtype.val hy
  · intro h
    refine ⟨⟨x, trivial⟩, ?_, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    exact Subtype.ext h

theorem gam_mi (l : ℤ) : Subsingleton (Gam (Dih 3) (fixSp (sD 3 l))) := by
  have hz := ze_ne 3
  have h : (ptStab (Dih 3) (fixSp (sD 3 l))).subgroupOf (setStab (Dih 3) (fixSp (sD 3 l))) = ⊤ := by
    rw [Subgroup.subgroupOf_eq_top]
    intro w hw
    have h1 : mat w *ᵥ ![1, ze 3 ^ l] ∈ fixSp (sD 3 l) := setStab_apply (Dih 3) hw (mem_mi.mpr (by simp))
    have hu := zpow_ne_zero l hz
    rcases three_cases w with rfl | hw' | ⟨l', rfl⟩
    · exact one_mem _
    · exfalso
      have h5 : ze 3 ^ 2 = 1 := by
        rcases hw' with rfl | rfl
        · rw [cD_vec, mem_mi] at h1
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h1
          have h2 : ze 3 = (ze 3)⁻¹ := mul_right_cancel₀ hu (by rw [h1]; ring)
          rw [sq]; nth_rewrite 1 [h2]; exact inv_mul_cancel₀ hz
        · have h6 : mat (cD 3)⁻¹ *ᵥ ![1, ze 3 ^ l] = ![ze 3, (ze 3)⁻¹ * ze 3 ^ l] := by
            have h : mat (cD 3)⁻¹ *ᵥ (mat (cD 3) *ᵥ ![ze 3, (ze 3)⁻¹ * ze 3 ^ l]) = ![ze 3, (ze 3)⁻¹ * ze 3 ^ l] := by rw [← mat_mulVec, inv_mul_cancel, ComplexParking.mat_one, one_mulVec]
            rw [cD_vec, inv_mul_cancel₀ hz, mul_inv_cancel_left₀ hz] at h; exact h
          rw [h6, mem_mi] at h1
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
          have h2 : (ze 3)⁻¹ = ze 3 := mul_right_cancel₀ hu (by rw [h1]; ring)
          rw [sq]; nth_rewrite 1 [← h2]; exact inv_mul_cancel₀ hz
      exact ze_one h3 (by have := ze3; rw [pow_succ, h5, one_mul] at this; exact this)
    · intro x hx
      rw [sD_vec, mem_mi] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h1
      have hu' := zpow_ne_zero l' hz
      have h2 : (ze 3 ^ l') ^ 2 = (ze 3 ^ l) ^ 2 := by field_simp at h1; linear_combination h1
      have e1 := ze_zpow 3 l; have e2 := ze_zpow 3 l'
      have h4 : ze 3 ^ l = ze 3 ^ l' := by
        have : (ze 3 ^ l) ^ 2 * ze 3 ^ l' = (ze 3 ^ l) ^ 2 * ze 3 ^ l := by rw [← h2, ← pow_succ, e2, h2, ← pow_succ, e1]
        exact (mul_left_cancel₀ (pow_ne_zero 2 hu) this).symm
      exact mem_mi.mpr (by rw [← h4]; exact mem_mi.mp hx) |> mem_fix.mp
  change Subsingleton (_ ⧸ _)
  rw [h]; exact QuotientGroup.subsingleton_quotient_top

theorem gam_zero : Subsingleton (Gam (Dih 3) ⊥) := by
  have h : (ptStab (Dih 3) ⊥).subgroupOf (setStab (Dih 3) ⊥) = ⊤ := by
    rw [Subgroup.subgroupOf_eq_top]
    intro w _ x hx
    rw [(Submodule.mem_bot ℂ).mp hx, mulVec_zero]
  change Subsingleton (_ ⧸ _)
  rw [h]; exact QuotientGroup.subsingleton_quotient_top

/-! ## Orders -/
theorem c_cube : cD 3 ^ 3 = 1 := mat_inj (by
  have hz := ze_ne 3
  rw [pow_succ, sq, ComplexParking.mat_mul, ComplexParking.mat_mul, cD_mat, ComplexParking.mat_one, Matrix.one_fin_two, Matrix.mul_fin_two, Matrix.mul_fin_two]
  have := ze3
  simp only [mul_zero, zero_mul, add_zero, zero_add]
  rw [show ze 3 * ze 3 * ze 3 = 1 by linear_combination this, show (ze 3)⁻¹ * (ze 3)⁻¹ * (ze 3)⁻¹ = 1 by rw [← _root_.mul_inv, ← _root_.mul_inv, show ze 3 * ze 3 * ze 3 = 1 by linear_combination this, inv_one]])

theorem order_three (g : Dih 3) : orderOf g = 3 ↔ g = cD 3 ∨ g = (cD 3)⁻¹ := by
  have hc : orderOf (cD 3) = 3 := orderOf_eq_prime c_cube (c_ne_one h3)
  constructor
  · intro h
    rcases three_cases g with rfl | h1 | ⟨l, rfl⟩
    · rw [orderOf_one] at h; omega
    · exact h1
    · have : orderOf (sD 3 l) ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [sq]; nth_rewrite 1 [← sinv l]; exact inv_mul_cancel _)
      rw [h] at this; omega
  · rintro (rfl | rfl)
    · exact hc
    · rw [orderOf_inv, hc]

theorem gam_order (w : Dih 3) : orderOf (gamHom w) = orderOf w := orderOf_injective _ gam_bij.1 w

theorem prim_cases {ω : ℂ} (hω : IsPrimitiveRoot ω 3) : ω⁻¹ = ze 3 ∨ ω⁻¹ = (ze 3)⁻¹ := by
  have h1 := hω.inv
  rcases cube_cases h1.pow_eq_one with h | h | h
  · exact absurd h (h1.ne_one (by norm_num))
  · exact Or.inl h
  · right; rw [h]; exact eq_inv_of_mul_eq_one_left (by linear_combination ze3)

theorem z_ne_inv : ze 3 ≠ (ze 3)⁻¹ := fun h => by
  have h5 : ze 3 ^ 2 = 1 := by rw [sq]; nth_rewrite 1 [h]; exact inv_mul_cancel₀ (ze_ne 3)
  exact ze_one h3 (by have := ze3; rw [pow_succ, h5, one_mul] at this; exact this)

/-- the eigenspace of a diagonal element -/
theorem eig_line {w : Dih 3} {a b z : ℂ} (hw : ∀ x : Fin 2 → ℂ, mat w *ᵥ x = ![a * x 0, b * x 1]) (hab : a ≠ b) (hz : z = a ∨ z = b) :
    Types.chi (Dih 3) ⊤ (eigIn (Dih 3) ⊤ (gamHom w) z) = Polynomial.X - 1 := by
  have key : ∃ e : Fin 2 → ℂ, e ≠ 0 ∧ (∀ l, e ∉ fixSp (sD 3 l)) ∧ eigIn (Dih 3) ⊤ (gamHom w) z = Submodule.span ℂ {e} := by
    rcases hz with rfl | rfl
    · refine ⟨![1, 0], fun h => one_ne_zero (congrFun h 0), fun l h => ?_, ?_⟩
      · have := mem_mi.mp h; simp at this; exact zpow_ne_zero l (ze_ne 3) this.symm
      · ext x; rw [mem_eig, hw, Submodule.mem_span_singleton]
        constructor
        · intro h
          have h1 : b * x 1 = z * x 1 := congrFun h 1
          have h2 : x 1 = 0 := by_contra fun h3 => hab (mul_right_cancel₀ h3 h1).symm
          exact ⟨x 0, by rw [v2 x, h2]; funext i; fin_cases i <;> simp⟩
        · rintro ⟨r, rfl⟩; funext i; fin_cases i <;> simp
    · refine ⟨![0, 1], fun h => one_ne_zero (congrFun h 1), fun l h => ?_, ?_⟩
      · have := mem_mi.mp h; simp at this
      · ext x; rw [mem_eig, hw, Submodule.mem_span_singleton]
        constructor
        · intro h
          have h1 : a * x 0 = z * x 0 := congrFun h 0
          have h2 : x 0 = 0 := by_contra fun h3 => hab (mul_right_cancel₀ h3 h1)
          exact ⟨x 1, by rw [v2 x, h2]; funext i; fin_cases i <;> simp⟩
        · rintro ⟨r, rfl⟩; funext i; fin_cases i <;> simp
  obtain ⟨e, he, h1, h2⟩ := key
  rw [h2]
  refine chi_line (finrank_span_singleton he) (fun H hH h => ?_) ⟨_, (off_top _).mpr ⟨0, rfl⟩⟩
  obtain ⟨l, rfl⟩ := (off_top H).mp hH
  exact h1 l (h (Submodule.mem_span_singleton_self e))

theorem cvec (x : Fin 2 → ℂ) : mat (cD 3) *ᵥ x = ![(ze 3)⁻¹ * x 0, ze 3 * x 1] := by conv_lhs => rw [v2 x, cD_vec]

theorem civec (x : Fin 2 → ℂ) : mat (cD 3)⁻¹ *ᵥ x = ![ze 3 * x 0, (ze 3)⁻¹ * x 1] := by
  have hz := ze_ne 3
  have h : mat (cD 3)⁻¹ *ᵥ (mat (cD 3) *ᵥ ![ze 3 * x 0, (ze 3)⁻¹ * x 1]) = ![ze 3 * x 0, (ze 3)⁻¹ * x 1] := by rw [← mat_mulVec, inv_mul_cancel, ComplexParking.mat_one, one_mulVec]
  rw [cD_vec, inv_mul_cancel_left₀ hz, mul_inv_cancel_left₀ hz, ← v2 x] at h; exact h

theorem chi_nu {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (ν : Gam (Dih 3) ⊤) :
    (orderOf ν = 3 → Types.chi (Dih 3) ⊤ (eigIn (Dih 3) ⊤ ν ω⁻¹) = Polynomial.X - 1) ∧ (orderOf ν ≠ 3 → Types.chi (Dih 3) ⊤ (eigIn (Dih 3) ⊤ ν ω⁻¹) = 0) := by
  classical
  obtain ⟨w, rfl⟩ := gam_bij.2 ν
  rw [gam_order]
  have hp := prim_cases hω
  constructor
  · intro h
    rcases (order_three w).mp h with rfl | rfl
    · exact eig_line cvec z_ne_inv.symm hp.symm
    · exact eig_line civec z_ne_inv hp
  · intro h
    have h1 : eigIn (Dih 3) ⊤ (gamHom w) ω⁻¹ = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro x hx
      have hx := mem_eig.mp hx
      have ho := hω.inv
      rcases three_cases w with rfl | hw | ⟨l, rfl⟩
      · rw [ComplexParking.mat_one, one_mulVec] at hx
        have : (1 - ω⁻¹) • x = 0 := by rw [sub_smul, one_smul, ← hx, sub_self]
        exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (ho.ne_one (by norm_num)).symm)
      · exact absurd ((order_three w).mpr hw) h
      · have h2 : mat (sD 3 l) *ᵥ (mat (sD 3 l) *ᵥ x) = x := by rw [← mat_mulVec]; nth_rewrite 1 [← sinv l]; rw [inv_mul_cancel, ComplexParking.mat_one, one_mulVec]
        rw [hx, mulVec_smul, hx, smul_smul] at h2
        have h3 : ω⁻¹ * ω⁻¹ ≠ 1 := fun h => by
          have := ho.pow_eq_one; rw [pow_succ, sq, h, one_mul] at this; exact ho.ne_one (by norm_num) this
        have : (1 - ω⁻¹ * ω⁻¹) • x = 0 := by rw [sub_smul, one_smul, h2, sub_self]
        exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h3.symm)
    rw [h1, Types.chi, ite_eq_left ⟨_, (off_top _).mpr ⟨0, rfl⟩, bot_le⟩]

theorem two_nu : {ν : Gam (Dih 3) ⊤ | orderOf ν = 3}.ncard = 2 := by
  have : {ν : Gam (Dih 3) ⊤ | orderOf ν = 3} = gamHom '' {cD 3, (cD 3)⁻¹} := by
    ext ν; obtain ⟨w, rfl⟩ := gam_bij.2 ν
    rw [Set.mem_ofPred_eq, gam_order, order_three, gam_bij.1.mem_set_image]; rfl
  rw [this, Set.ncard_image_of_injective _ gam_bij.1, Set.ncard_pair]
  intro h
  have h1 : cD 3 ^ 2 = 1 := by rw [sq]; nth_rewrite 1 [h]; exact inv_mul_cancel _
  exact c_ne_one h3 (by have := c_cube; rw [pow_succ, h1, one_mul] at this; exact this)

theorem eig_one {X : Submodule ℂ (Fin 2 → ℂ)} {z : ℂ} (hz : z ≠ 1) : eigIn (Dih 3) X 1 z = ⊥ := by
  rw [eigIn, map_one, Submodule.eq_bot_iff]
  rintro _ ⟨y, hy, rfl⟩
  have hy : (1 : Module.End ℂ X) y - z • y = 0 := hy
  have h1 : (1 - z) • y = 0 := (sub_smul 1 z y).trans ((congrArg (· - z • y) (one_smul ℂ y)).trans hy)
  rw [(smul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hz.symm)]; rfl

/-! ## The five noncrossing partitions -/
theorem nc_iff (v : Fin 2 → Dih 3) : v ∈ Types.NC (cD 3) 1 ↔ v = ![1, cD 3] ∨ v = ![cD 3, 1] ∨ ∃ l : ℤ, v = ![sD 3 l, sD 3 (l - 1)] := by
  have S := dih_setting h3
  have hr : IsRegFor (Dih 3) (cD 3) (Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ)))⁻¹ := ⟨vv, (free_iff S vv).mpr (lemma_regular S vv Pm_vv), vv_eig⟩
  have hp : ∀ v : Fin 2 → Dih 3, (List.ofFn v).prod = v 0 * v 1 := fun v => by simp [List.ofFn_succ]
  have key : ∀ v : Fin 2 → Dih 3, v ∈ Types.NC (cD 3) 1 ↔ v 0 * v 1 = cD 3 ∧ (1 - mat (v 0)).rank + (1 - mat (v 1)).rank = 2 := fun v => by
    constructor
    · rintro ⟨h1, h2⟩
      have := (rlen_add' S.fin S.isDual hr h1).mp h2
      rw [Fin.sum_univ_two] at this
      exact ⟨(hp v).symm.trans h1, this⟩
    · rintro ⟨h1, h2⟩
      have h1 : (List.ofFn v).prod = cD 3 := (hp v).trans h1
      exact ⟨h1, (rlen_add' S.fin S.isDual hr h1).mpr (by rw [Fin.sum_univ_two]; exact h2)⟩
  have two : ∀ a b : Dih 3, v 0 = a → v 1 = b → v = ![a, b] := fun a b h1 h2 => by funext i; fin_cases i; exacts [h1, h2]
  rw [key]
  constructor
  · rintro ⟨h1, h2⟩
    rcases three_cases (v 0) with h | (h | h) | ⟨l, h⟩
    · left; exact two _ _ h (by rw [h, one_mul] at h1; exact h1)
    · right; left; exact two _ _ h (by rw [h] at h1; exact mul_eq_left.mp h1)
    · exfalso
      have h5 : (1 - mat (v 0)).rank = 2 := by
        rcases el_cases h3 (v 0) with ⟨a, b, hab, hg⟩ | ⟨l, hl⟩
        · refine rank_rot hab hg fun h0 => c_ne_one h3 ?_
          rw [h0] at h; exact inv_eq_one.mp h.symm
        · exfalso
          have h6 : orderOf (sD 3 l) = 3 := (order_three _).mpr (Or.inr (hl.symm.trans h))
          have : orderOf (sD 3 l) ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [sq]; nth_rewrite 1 [← sinv l]; exact inv_mul_cancel _)
          rw [h6] at this; omega
      have h6 : v 1 = 1 := rank_zero_imp (by omega)
      rw [h, h6, mul_one] at h1
      have h7 : cD 3 ^ 2 = 1 := by rw [sq]; nth_rewrite 1 [← h1]; exact inv_mul_cancel _
      exact c_ne_one h3 (by have := c_cube; rw [pow_succ, h7, one_mul] at this; exact this)
    · right; right; exact ⟨l, two _ _ h (by rw [h, ← ss l] at h1; exact mul_left_cancel h1)⟩
  · rintro (rfl | rfl | ⟨l, rfl⟩)
    · exact ⟨one_mul _, by change (1 - mat (1 : Dih 3)).rank + (1 - mat (cD 3)).rank = 2; rw [PLP8.rank_one, rank_c h3]⟩
    · exact ⟨mul_one _, by change (1 - mat (cD 3)).rank + (1 - mat (1 : Dih 3)).rank = 2; rw [PLP8.rank_one, rank_c h3]⟩
    · exact ⟨ss l, by change (1 - mat (sD 3 l)).rank + (1 - mat (sD 3 (l - 1))).rank = 2; rw [rank_s, rank_s]⟩

theorem gen_nc {v : Fin 2 → Dih 3} (h : v 0 * v 1 = cD 3) : gen (cD 3) 0 v = ![cD 3 * v 0 * (cD 3)⁻¹, cD 3 * v 1 * (cD 3)⁻¹] := by
  funext i; fin_cases i
  · change cD 3 * v 1 * (cD 3)⁻¹ * v 0 * (cD 3 * v 1 * (cD 3)⁻¹)⁻¹ = cD 3 * v 0 * (cD 3)⁻¹
    rw [← h]; group
  · rfl

/-- the noncrossing partitions: the elements `p` with `l(p) + l(p⁻¹ c) = 2` -/
theorem part_iff (p : Dih 3) : rlen p + rlen (p⁻¹ * cD 3) = 2 ↔ p = 1 ∨ p = cD 3 ∨ ∃ l : ℤ, p = sD 3 l := by
  have h : rlen p + rlen (p⁻¹ * cD 3) = 2 ↔ ![p, p⁻¹ * cD 3] ∈ Types.NC (cD 3) 1 := by
    have e : (List.ofFn ![p, p⁻¹ * cD 3]).prod = cD 3 := by simp [List.ofFn_succ]
    constructor
    · intro h; exact ⟨e, by rw [Fin.sum_univ_two]; exact h⟩
    · rintro ⟨-, h⟩; rw [Fin.sum_univ_two] at h; exact h
  rw [h, nc_iff]
  constructor
  · rintro (h | h | ⟨l, h⟩)
    · exact Or.inl (congrFun h 0)
    · exact Or.inr (Or.inl (congrFun h 0))
    · exact Or.inr (Or.inr ⟨l, congrFun h 0⟩)
  · rintro (rfl | rfl | ⟨l, rfl⟩)
    · left; simp
    · right; left; simp
    · right; right; exact ⟨l, by rw [← ss l]; simp⟩

theorem conj_fix (l : ℤ) : cD 3 * sD 3 l * (cD 3)⁻¹ ≠ sD 3 l := fun h => by
  rw [cs, sD_eq_iff, zpow_add₀ (ze_ne 3)] at h
  have h2 : ze 3 ^ (2 : ℤ) = 1 := mul_left_cancel₀ (zpow_ne_zero l (ze_ne 3)) (by rw [h, mul_one])
  have h2 : ze 3 ^ 2 = 1 := by exact_mod_cast h2
  exact ze_one h3 (by have := ze3; rw [pow_succ, h2, one_mul] at this; exact this)

/-- the polynomial `Cat^(1)(q)` of `S_3` -/
theorem cat_S3 : ∃ P : Polynomial ℕ, P = 1 + Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 + Polynomial.X ^ 6 ∧ (∀ P' : Polynomial ℕ, Sieve.IsCat ![2, 3] 3 1 P' ↔ P' = P) ∧
      (∀ q : ℂ, q ^ 2 ≠ 1 → q ^ 3 ≠ 1 → P.eval₂ (Nat.castRingHom ℂ) q = ∏ i, (1 - q ^ (1 * 3 + (![2, 3] : Fin 2 → ℕ) i)) / (1 - q ^ (![2, 3] : Fin 2 → ℕ) i)) ∧
      P.eval₂ (Nat.castRingHom ℂ) (Complex.exp (2 * Real.pi * Complex.I / 3)) = (3 + 3) / 3 ∧ ((3 + 3) / 3 : ℂ) = 2 := by
  have S := dih_setting h3
  have hP : Sieve.IsCat ![2, 3] 3 1 (1 + Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 + Polynomial.X ^ 6) := by
    unfold Sieve.IsCat
    rw [Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  obtain ⟨Q, -, hu⟩ := StrongParking.csp_two S.crg S.isDual (d := ![2, 3]) ⟨_, S.inv⟩ 1
  refine ⟨_, rfl, fun P' => ⟨fun h => (hu P' h).trans (hu _ hP).symm, fun h => h ▸ hP⟩, fun q h2 h3 => ?_, ?_, by norm_num⟩
  · have a2 : 1 - q ^ 2 ≠ 0 := sub_ne_zero.mpr h2.symm
    have a3 : 1 - q ^ 3 ≠ 0 := sub_ne_zero.mpr h3.symm
    rw [Fin.prod_univ_two]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_pow, Polynomial.eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  · have hz : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 3)) 3 := by simpa using Complex.isPrimitiveRoot_exp 3 (by norm_num)
    generalize Complex.exp (2 * Real.pi * Complex.I / 3) = q at *
    have h3 := hz.pow_eq_one
    have h1 : q ≠ 1 := hz.ne_one (by norm_num)
    have h : 1 + q + q ^ 2 = 0 := (mul_eq_zero.mp (by linear_combination h3 : (q - 1) * (1 + q + q ^ 2) = 0)).resolve_left (sub_ne_zero.mpr h1)
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_pow, Polynomial.eval₂_X]
    linear_combination h + (2 + q + q ^ 3) * h3

/-- **Example 11.5.** -/
theorem example_types :
    -- the elements of `NC^(1)` and the types
    (∀ v : Fin 2 → Dih 3, v ∈ Types.NC (cD 3) 1 ↔ v = ![1, cD 3] ∨ v = ![cD 3, 1] ∨ ∃ l : ℤ, v = ![sD 3 l, sD 3 (l - 1)]) ∧ (Types.NC (cD 3) 1).ncard = 5 ∧
    (∀ X, IsFlat (Dih 3) X ↔ X = ⊤ ∨ (∃ l : ℤ, X = fixSp (sD 3 l)) ∨ X = ⊥) ∧
    -- the numbers of the types `V`, mirror, `0`
    (Nat.card (Gam (Dih 3) ⊤) = 6 ∧ Types.chi (Dih 3) ⊤ ⊤ = (Polynomial.X - 1) * (Polynomial.X - 2) ∧ {v | v ∈ Types.NC (cD 3) 1 ∧ HasType v ⊤}.ncard = 1 ∧ ((4 - 1) * (4 - 2) / 6 : ℚ) = 1) ∧
    (∀ l : ℤ, Nat.card (Gam (Dih 3) (fixSp (sD 3 l))) = 1 ∧ Types.chi (Dih 3) (fixSp (sD 3 l)) (fixSp (sD 3 l)) = Polynomial.X - 1 ∧
      {v | v ∈ Types.NC (cD 3) 1 ∧ HasType v (fixSp (sD 3 l))}.ncard = 4 - 1) ∧
    {v | v ∈ Types.NC (cD 3) 1 ∧ HasType v ⊥}.ncard = 1 ∧
    -- `j = 1`
    (∀ ω : ℂ, IsPrimitiveRoot ω 3 →
      ({ν : Gam (Dih 3) ⊤ | orderOf ν = 3}.ncard = 2 ∧
        (∀ ν : Gam (Dih 3) ⊤, (orderOf ν = 3 → (Types.chi (Dih 3) ⊤ (eigIn (Dih 3) ⊤ ν ω⁻¹)).eval 4 = 4 - 1) ∧ (orderOf ν ≠ 3 → (Types.chi (Dih 3) ⊤ (eigIn (Dih 3) ⊤ ν ω⁻¹)).eval 4 = 0)) ∧
        ∑ ν : Gam (Dih 3) ⊤, (Types.chi (Dih 3) ⊤ (eigIn (Dih 3) ⊤ ν ω⁻¹)).eval 4 = 6) ∧
      ∀ (l : ℤ) (ν : Gam (Dih 3) (fixSp (sD 3 l))), eigIn (Dih 3) (fixSp (sD 3 l)) ν ω⁻¹ = ⊥ ∧ ∀ l' : ℤ, eigIn (Dih 3) (fixSp (sD 3 l)) ν ω⁻¹ ≤ fixSp (sD 3 l')) ∧
    {v | v ∈ Types.NC (cD 3) 1 ∧ HasType v ⊤ ∧ gen (cD 3) 0 v = v}.ncard = 1 ∧
    (∀ l : ℤ, {v | v ∈ Types.NC (cD 3) 1 ∧ HasType v (fixSp (sD 3 l)) ∧ gen (cD 3) 0 v = v}.ncard = 0) ∧
    {v | v ∈ Types.NC (cD 3) 1 ∧ HasType v ⊥ ∧ gen (cD 3) 0 v = v}.ncard = 1 ∧
    -- the conjugation by `c`
    (∀ v ∈ Types.NC (cD 3) 1, gen (cD 3) 0 v = ![cD 3 * v 0 * (cD 3)⁻¹, cD 3 * v 1 * (cD 3)⁻¹]) ∧
    {p : Dih 3 | rlen p + rlen (p⁻¹ * cD 3) = 2}.ncard = 5 ∧
    {p : Dih 3 | rlen p + rlen (p⁻¹ * cD 3) = 2 ∧ cD 3 * p * (cD 3)⁻¹ = p} = {1, cD 3} ∧ (1 : Dih 3) ≠ cD 3 ∧
    -- the polynomial `Cat^(1)`
    ∃ P : Polynomial ℕ, P = 1 + Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 + Polynomial.X ^ 6 ∧ (∀ P' : Polynomial ℕ, Sieve.IsCat ![2, 3] 3 1 P' ↔ P' = P) ∧
      (∀ q : ℂ, q ^ 2 ≠ 1 → q ^ 3 ≠ 1 → P.eval₂ (Nat.castRingHom ℂ) q = ∏ i, (1 - q ^ (1 * 3 + (![2, 3] : Fin 2 → ℕ) i)) / (1 - q ^ (![2, 3] : Fin 2 → ℕ) i)) ∧
      P.eval₂ (Nat.castRingHom ℂ) (Complex.exp (2 * Real.pi * Complex.I / 3)) = (3 + 3) / 3 ∧ ((3 + 3) / 3 : ℂ) = 2 := by
  classical
  have S := dih_setting h3
  have hW := dih_crg h3
  have hd : IsDegrees (Dih 3) ![2, 3] := ⟨fD 3, S.inv⟩
  have hds : IsCodegrees (Dih 3) ![3 - 2, 0] := ⟨fD 3, _, θD 3, S.inv, S.fields⟩
  have hz3 : IsPrimitiveRoot (ze 3) 3 := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have T := fun (ω : ℂ) (hω : IsPrimitiveRoot ω 3) => types hW hd hds ⟨Equiv.refl _, S.dual⟩ hz3.inv (c := cD 3) (c_reg h3) 0 (ω := ω) (by simpa using hω)
  have fT : IsFlat (Dih 3) ⊤ := (flat_iff _).mpr (Or.inl rfl)
  have fM : ∀ l : ℤ, IsFlat (Dih 3) (fixSp (sD 3 l)) := fun l => (flat_iff _).mpr (Or.inr (Or.inl ⟨l, rfl⟩))
  have fB : IsFlat (Dih 3) ⊥ := (flat_iff _).mpr (Or.inr (Or.inr rfl))
  have cT : Nat.card (Gam (Dih 3) ⊤) = 6 := by rw [← Nat.card_congr (Equiv.ofBijective _ gam_bij), dih_card h3]
  have cM : ∀ l : ℤ, Nat.card (Gam (Dih 3) (fixSp (sD 3 l))) = 1 := fun l => by have := gam_mi l; exact Nat.card_unique
  have cB : Nat.card (Gam (Dih 3) ⊥) = 1 := by have := gam_zero; exact Nat.card_unique
  have xM : ∀ l : ℤ, Types.chi (Dih 3) (fixSp (sD 3 l)) (fixSp (sD 3 l)) = Polynomial.X - 1 := fun l =>
    chi_line (mi_rank l) (fun H hH h => hH.2 h) ⟨_, (off_mi l _).mpr ⟨l + 1, rfl, z_succ l⟩⟩
  have q4 : (((0 + 1) * 3 + 1 : ℕ) : ℤ) = 4 := by norm_num
  have n5 : (Types.NC (cD 3) 1).ncard = 5 := by
    have h := Sieve.csp_one hW S.isDual hd (c := cD 3) ⟨_, hz3.inv, c_reg h3⟩ 1
    have h : ((Types.NC (cD 3) 1).ncard : ℚ) = ∏ i, (((1 : ℕ) * (3 : ℕ) + (![2, 3] i : ℕ) : ℚ) / (![2, 3] i : ℕ)) := h
    rw [Fin.prod_univ_two] at h
    have h : ((Types.NC (cD 3) 1).ncard : ℚ) = 5 := h.trans (by norm_num)
    exact_mod_cast h
  have sumT : ∀ ω : ℂ, IsPrimitiveRoot ω 3 → ∑ ν : Gam (Dih 3) ⊤, (Types.chi (Dih 3) ⊤ (eigIn (Dih 3) ⊤ ν ω⁻¹)).eval 4 = 6 := fun ω hω => by
    have e : ∀ ν : Gam (Dih 3) ⊤, (Types.chi (Dih 3) ⊤ (eigIn (Dih 3) ⊤ ν ω⁻¹)).eval 4 = if orderOf ν = 3 then 3 else 0 := fun ν => by
      split_ifs with h
      · rw [(chi_nu hω ν).1 h]; simp
      · rw [(chi_nu hω ν).2 h]; simp
    rw [Finset.sum_congr rfl fun ν _ => e ν, ← Finset.sum_filter, Finset.sum_const]
    have h2 := two_nu
    rw [Set.ncard_eq_toFinset_card'] at h2
    rw [show (Finset.univ.filter fun ν : Gam (Dih 3) ⊤ => orderOf ν = 3).card = 2 from Eq.trans (by congr 1; ext ν; simp) h2]; rfl
  have eB : ∀ ω : ℂ, IsPrimitiveRoot ω 3 → ω⁻¹ ≠ 1 := fun ω hω => hω.inv.ne_one (by norm_num)
  have eM : ∀ (ω : ℂ), IsPrimitiveRoot ω 3 → ∀ (l : ℤ) (ν : Gam (Dih 3) (fixSp (sD 3 l))), eigIn (Dih 3) (fixSp (sD 3 l)) ν ω⁻¹ = ⊥ := fun ω hω l ν => by
    have := gam_mi l
    rw [Subsingleton.elim ν 1]; exact eig_one (eB ω hω)
  have T3 := T _ hz3
  have gz : ∀ v : Fin 2 → Dih 3, (gen (cD 3) 0 ^ (1 : ℤ)) v = gen (cD 3) 0 v := fun v => by rw [zpow_one]
  have prodc : ∀ v ∈ Types.NC (cD 3) 1, v 0 * v 1 = cD 3 := fun v hv => by
    rcases (nc_iff v).mp hv with rfl | rfl | ⟨l, rfl⟩
    · exact one_mul _
    · exact mul_one _
    · exact ss l
  refine ⟨nc_iff, n5, flat_iff, ⟨cT, chi_plane, ?_, by norm_num⟩, fun l => ⟨cM l, xM l, ?_⟩, ?_, fun ω hω => ⟨⟨two_nu, fun ν => ⟨fun h => ?_, fun h => ?_⟩, sumT ω hω⟩, fun l ν => ⟨eM ω hω l ν, fun l' => ?_⟩⟩, ?_, fun l => ?_, ?_,
    fun v hv => gen_nc (prodc v hv), ?_, ?_, fun h => c_ne_one h3 h.symm, cat_S3⟩
  · have h : (({v | v ∈ Types.NC (cD 3) 1 ∧ HasType v ⊤}.ncard : ℕ) : ℚ) = _ := T3.2.2.2 ⊤ fT
    rw [q4, ← Nat.card_eq_fintype_card, cT, chi_plane] at h
    have h : (({v | v ∈ Types.NC (cD 3) 1 ∧ HasType v ⊤}.ncard : ℕ) : ℚ) = 1 := h.trans (by simp)
    exact_mod_cast h
  · have h : (({v | v ∈ Types.NC (cD 3) 1 ∧ HasType v (fixSp (sD 3 l))}.ncard : ℕ) : ℚ) = _ := T3.2.2.2 _ (fM l)
    rw [q4, ← Nat.card_eq_fintype_card, cM, xM] at h
    have h : (({v | v ∈ Types.NC (cD 3) 1 ∧ HasType v (fixSp (sD 3 l))}.ncard : ℕ) : ℚ) = 3 := h.trans (by simp)
    exact_mod_cast h
  · have h : (({v | v ∈ Types.NC (cD 3) 1 ∧ HasType v ⊥}.ncard : ℕ) : ℚ) = _ := T3.2.2.2 _ fB
    rw [q4, ← Nat.card_eq_fintype_card, cB, chi_zero] at h
    have h : (({v | v ∈ Types.NC (cD 3) 1 ∧ HasType v ⊥}.ncard : ℕ) : ℚ) = 1 := h.trans (by simp)
    exact_mod_cast h
  · rw [(chi_nu hω ν).1 h]; simp
  · rw [(chi_nu hω ν).2 h]; simp
  · rw [eM ω hω l ν]; exact bot_le
  · have h : (({v | v ∈ Types.NC (cD 3) 1 ∧ HasType v ⊤ ∧ (gen (cD 3) 0 ^ (1 : ℤ)) v = v}.ncard : ℕ) : ℚ) = _ := T3.2.2.1 ⊤ fT 1
    simp only [gz] at h
    rw [q4, ← Nat.card_eq_fintype_card, cT, _root_.zpow_neg_one, ← Int.cast_sum, sumT _ hz3] at h
    have h : (({v | v ∈ Types.NC (cD 3) 1 ∧ HasType v ⊤ ∧ gen (cD 3) 0 v = v}.ncard : ℕ) : ℚ) = 1 := h.trans (by norm_num)
    exact_mod_cast h
  · have h : (({v | v ∈ Types.NC (cD 3) 1 ∧ HasType v (fixSp (sD 3 l)) ∧ (gen (cD 3) 0 ^ (1 : ℤ)) v = v}.ncard : ℕ) : ℚ) = _ := T3.2.2.1 _ (fM l) 1
    simp only [gz] at h
    have e : ∀ ν : Gam (Dih 3) (fixSp (sD 3 l)), Types.chi (Dih 3) (fixSp (sD 3 l)) (eigIn (Dih 3) (fixSp (sD 3 l)) ν (ze 3)⁻¹) = 0 := fun ν => by
      rw [eM _ hz3 l ν, Types.chi, ite_eq_left ⟨_, (off_mi l _).mpr ⟨l + 1, rfl, z_succ l⟩, bot_le⟩]
    rw [q4, _root_.zpow_neg_one, Finset.sum_congr rfl fun ν _ => by rw [e ν]] at h
    have h : (({v | v ∈ Types.NC (cD 3) 1 ∧ HasType v (fixSp (sD 3 l)) ∧ gen (cD 3) 0 v = v}.ncard : ℕ) : ℚ) = 0 := h.trans (by simp)
    exact_mod_cast h
  · have h : (({v | v ∈ Types.NC (cD 3) 1 ∧ HasType v ⊥ ∧ (gen (cD 3) 0 ^ (1 : ℤ)) v = v}.ncard : ℕ) : ℚ) = _ := T3.2.2.1 _ fB 1
    simp only [gz] at h
    have e : ∀ ν : Gam (Dih 3) ⊥, Types.chi (Dih 3) ⊥ (eigIn (Dih 3) ⊥ ν (ze 3)⁻¹) = 1 := fun ν => by
      have := gam_zero
      rw [Subsingleton.elim ν 1, eig_one (eB _ hz3), chi_zero]
    rw [q4, _root_.zpow_neg_one, Finset.sum_congr rfl fun ν _ => by rw [e ν], Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, cB] at h
    have h : (({v | v ∈ Types.NC (cD 3) 1 ∧ HasType v ⊥ ∧ gen (cD 3) 0 v = v}.ncard : ℕ) : ℚ) = 1 := h.trans (by simp)
    exact_mod_cast h
  · have e : {p : Dih 3 | rlen p + rlen (p⁻¹ * cD 3) = 2} = (fun v : Fin 2 → Dih 3 => v 0) '' Types.NC (cD 3) 1 := by
      ext p; rw [Set.mem_ofPred_eq, part_iff]
      constructor
      · rintro (rfl | rfl | ⟨l, rfl⟩)
        · exact ⟨![1, cD 3], (nc_iff _).mpr (Or.inl rfl), rfl⟩
        · exact ⟨![cD 3, 1], (nc_iff _).mpr (Or.inr (Or.inl rfl)), rfl⟩
        · exact ⟨![sD 3 l, sD 3 (l - 1)], (nc_iff _).mpr (Or.inr (Or.inr ⟨l, rfl⟩)), rfl⟩
      · rintro ⟨v, hv, rfl⟩
        rcases (nc_iff v).mp hv with rfl | rfl | ⟨l, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨l, rfl⟩)
    rw [e, Set.InjOn.ncard_image, n5]
    intro v hv v' hv' h
    have h : v 0 = v' 0 := h
    have h1 := prodc v hv; have h2 := prodc v' hv'
    rw [← h2, h] at h1
    funext i; fin_cases i
    · exact h
    · exact mul_left_cancel h1
  · ext p
    rw [Set.mem_ofPred_eq, part_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h | h | ⟨l, rfl⟩, h1⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h1 (conj_fix l)
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, by group⟩
      · exact ⟨Or.inr (Or.inl rfl), by group⟩

end StrongParking.ExampleS3
