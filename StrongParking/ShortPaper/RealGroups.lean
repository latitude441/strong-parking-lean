/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Statements
public import StrongParking.Remarks.FrobeniusStructure
public import StrongParking.Remarks.TextRecord
public import StrongParking.Remarks.CountsForAllRoots

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The statements of the short parking paper for a real reflection group

The short paper prints for a real group `W` what the long paper proves for each group with the condition on degrees and codegrees. This file
states the printed forms and derives them from the theorems of the release.

NOTATION. `W` is a finite irreducible real reflection group on `ℝ^n` (`IsFinIrrRefl`), `c` a Coxeter element (`IsCoxeterElt`), `h = orderOf c`.
`cx W` is the same group as a group of complex matrices, `e W : W → cx W` the isomorphism. `f` are basic invariants of the degrees
`d_1 ≤ ... ≤ d_n`, `π = Pm f`, `J = Jac f`, `e_n = en last` with `last` the greatest index, `V^(W_x) = VW (cx W) x`.
-/

open MvPolynomial Module Matrix
open ComplexParking Printed
open HXP6R95Aux (e e_surj e_inj)
open P6R95 (cx)
open NCCount (IsFinIrrRefl IsCoxeterElt refLen)

namespace StrongParking.ShortPaper

variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))}

/-! ## Lemma 3.1 (lem:carter) -/

/-- HAND PROOF. `1 - ab = (1 - a) + a (1 - b)`, and the rank of a sum is at most the sum of the ranks.
FIDELITY. A help lemma, not printed as a statement; it is the first sentence before Lemma 3.1. -/
theorem rank_mul_le' (a b : Matrix (Fin n) (Fin n) ℂ) : (1 - a * b).rank ≤ (1 - a).rank + (1 - b).rank := by
  have h : 1 - a * b = (1 - a) + a * (1 - b) := by rw [mul_sub, mul_one]; abel
  have h2 : LinearMap.range ((1 - a) + a * (1 - b)).mulVecLin ≤ LinearMap.range (1 - a).mulVecLin ⊔ LinearMap.range (a * (1 - b)).mulVecLin := by
    rw [Matrix.mulVecLin_add]; exact LinearMap.range_add_le _ _
  rw [h]
  exact ((Submodule.finrank_mono h2).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)).trans (Nat.add_le_add_left (rank_mul_le_right _ _) _)

/-- **Lemma 3.1 of the short paper (lem:carter).** For `w` in `W` the reflection length is the rank of `1 - w`. So the length is subadditive, with equality if and only
if the ranks add up.
HAND PROOF. The first statement is the theorem `len_eq` of the library (a reflection has rank 1, so rank `≤` length; if `w ≠ 1`, a reflection `r` with a root `α = wu - u`
orthogonal to `Fix(w)` gives `Fix(rw)` greater than `Fix(w)`, and induction gives the length). It is stated there for a group with a Coxeter element, and each `W ≠ 1` has one.
The second statement is `rank(1 - ab) ≤ rank(1 - a) + rank(1 - b)` with the first.
FIDELITY. `W ≠ ⊥` is the printed `W ≠ 1` of Section 3.1. The rank is that of the complex matrix of `1 - w`, as `V` is the complex space. No other difference. -/
theorem lemma_carter (hW : IsFinIrrRefl W) (h1 : W ≠ ⊥) :
    (∀ w : W, refLen W w = (1 - mat (e W w)).rank) ∧
    ∀ w w' : W, refLen W (w * w') ≤ refLen W w + refLen W w' ∧
      (refLen W (w * w') = refLen W w + refLen W w' ↔ (1 - mat (e W (w * w'))).rank = (1 - mat (e W w)).rank + (1 - mat (e W w')).rank) := by
  have := hW.fin
  have := Fintype.ofFinite W
  obtain ⟨-, ⟨c, hc⟩, -⟩ := TextRecord.record_exists hW h1
  have h := HXP6R95Aux.len_eq hW hc
  refine ⟨h, fun w w' => ⟨?_, by rw [h, h, h]⟩⟩
  rw [h, h, h, map_mul, ComplexParking.mat_mul]
  exact rank_mul_le' _ _

/-! ## Lemma 3.2 (spine:lem:average) -/

/-- **Lemma 3.2 of the short paper (spine:lem:average).** The gradients `∇f_i(x)` span `V^(W_x)`, and each polynomial map `ξ : V → V` that commutes with `W` is `∑ g_i ∇f_i`
with unique invariant polynomials `g_i`.
HAND PROOF. The gradients are a basis of the module of equivariant polynomial fields over the invariants (`gradients_basis`: the determinants of `J` and of a homogeneous basis have the
same degree). By `lemma_average` such a basis spans `V^(W_x)` at each `x`. For the second statement `ξ_s = ∑ a_i(f) ∂_s f_i` for polynomials `a_i`; put `g_i = a_i(f)`. If `g` and `g'` are
two such systems, then `g_i = a_i(f)` and `g'_i = a'_i(f)` as invariants, `∑ (a_i - a'_i)(f) ∇f_i = 0`, so `a = a'`.
FIDELITY. The statement is the printed one. "Commutes with `W`" is `IsEquiv`; "invariant" is written out. The printed proof of the second statement uses Cramer's rule; the proof here does not. -/
theorem lemma_average_gradients (hW : IsFinIrrRefl W) (h1 : W ≠ ⊥) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hf : BasicInv (cx W) f d) :
    (∀ x : Fin n → ℂ, Submodule.span ℂ (Set.range fun i => fun s => eval x (pderiv s (f i))) = VW (cx W) x) ∧
    ∀ ξ : Fin n → MvPolynomial (Fin n) ℂ, IsEquiv (cx W) ξ →
      ∃! g : Fin n → MvPolynomial (Fin n) ℂ, (∀ i (w : cx W) x, eval (mat w *ᵥ x) (g i) = eval x (g i)) ∧ ∀ s, ξ s = ∑ i, g i * pderiv s (f i) := by
  have := hW.fin
  have := Fintype.ofFinite W
  obtain ⟨-, ⟨c, hc⟩, -⟩ := TextRecord.record_exists hW h1
  obtain ⟨hB, -, hu, -, -⟩ := TextGradients.gradients_basis hW hc hf
  have hfin := (HXP6R95Aux.crg hW hc).finite
  refine ⟨fun x => (StrongParking.lemma_average hfin hf hB x).1, fun ξ hξ => ?_⟩
  obtain ⟨a, ha⟩ := hB.gen ξ hξ
  refine ⟨fun i => aeval f (a i), ⟨fun i w x => ?_, ha⟩, fun g hg => ?_⟩
  · rw [NCL.eval_aeval, NCL.eval_aeval]
    congr 2
    exact funext fun j => hf.inv j w x
  · choose b hb using fun i => hf.gen (g i) (hg.1 i)
    have h2 := hu (fun i => b i - a i) fun s => by
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
      rw [← ha s, hg.2 s, sub_eq_zero]
      exact Finset.sum_congr rfl fun i _ => by rw [hb i]
    exact funext fun i => by rw [hb i, sub_eq_zero.mp (congrFun h2 i)]

/-! ## Section 4.1: the matrix of the products of the gradients -/

/-- `𝒢`: the matrix of polynomials on `ℂ^n` with `J(x) J(x)ᵀ = 𝒢(π(x))` -/
def IsGram (f : Fin n → MvPolynomial (Fin n) ℂ) (G : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) : Prop := ∀ x, Jac f x * (Jac f x)ᵀ = evm G (Pm f x)

/-- `η = ∂𝒢/∂s_n` -/
noncomputable def eta (last : Fin n) (G : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ) := G.map (pderiv last)

/-- `U(s) = 𝒢(s) η(s)⁻¹` -/
noncomputable def Us (last : Fin n) (G : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) (s : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := evm G s * (evm (eta last G) s)⁻¹

/-- `E(x) = J(x)ᵀ η(π(x))⁻¹` -/
noncomputable def Ex (f : Fin n → MvPolynomial (Fin n) ℂ) (last : Fin n) (G : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) (x : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (Jac f x)ᵀ * (evm (eta last G) (Pm f x))⁻¹

/-- the fields `ξ_j = ∇f_(n+1-j)` -/
noncomputable def xi (f : Fin n → MvPolynomial (Fin n) ℂ) : Fin n → Fin n → MvPolynomial (Fin n) ℂ := fun j s => pderiv s (f (Fin.rev j))

/-- The setting of the long paper for a real group, with the index `last` as a variable.
HAND PROOF. This is `real_setting`; the greatest index is unique. FIDELITY. A help lemma. -/
theorem setting_real {c : W} (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hf : BasicInv (cx W) f d)
    (hd : Monotone d) {last : Fin n} (hl : ∀ i, i ≤ last) : Setting (cx W) f d (xi f) (fun j => d (Fin.rev j) - 2) last (orderOf c) := by
  obtain ⟨l, S⟩ := Frobenius.real_setting hW hc hf hd
  obtain rfl : l = last := le_antisymm (hl l) (S.le_last last)
  exact S

/-- **The two definitions of `U` and `E` are the same.** For a real group the matrix `𝒢` exists and is unique and symmetric. It has degree at most 1 in `s_n`:
`𝒢(s + t e_n) = 𝒢(s) + t η(s)`, and `η` does not depend on `s_n`. The matrices `U = 𝒢 η⁻¹` and `E(x) = J(x)ᵀ η(π(x))⁻¹` of the short paper are the matrices `Um` and `Em`
of the long paper for the basis of fields `ξ_j = ∇f_(n+1-j)` and its pencil.
HAND PROOF. By `real_setting` the fields `ξ_j` are a setting, and by `pencil_exists` there is one pencil `M = M_0 + s_n M_1` with `J (ξ_1 | ... | ξ_n) = M(π)`. The entry `(i,j)` of the left
side is `∇f_i · ∇f_(n+1-j)`. As `π` is onto, `𝒢_(i,n+1-j) = M_ij` is one polynomial. So `𝒢` is `M` with its columns in the opposite order and `η` is `M_1` with its columns in the opposite order. The
order of the columns cancels in `M M_1⁻¹` and in `(ξ_1 | ... | ξ_n) M_1⁻¹`.
FIDELITY. These are the sentences before Lemma 4.1 of the short paper. The weights of the entries are not stated here. -/
theorem gram_pencil {c : W} (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hf : BasicInv (cx W) f d)
    (hd : Monotone d) {last : Fin n} (hl : ∀ i, i ≤ last) :
    (∃! G, IsGram f G) ∧ ∀ G, IsGram f G → Gᵀ = G ∧ (∀ i j, NoLast last (eta last G i j)) ∧
      (∀ (s : Fin n → ℂ) (t : ℂ), evm G (s + t • en last) = evm G s + t • evm (eta last G) s) ∧
      ∃ M0 M1, IsPencil f (xi f) last M0 M1 ∧ M1 = (eta last G).submatrix id Fin.revPerm ∧ (∀ x, Em f (xi f) M1 x = Ex f last G x) ∧ ∀ s, Um last M0 M1 s = Us last G s := by
  have S := setting_real hW hc hf hd hl
  obtain ⟨⟨M0, M1⟩, hM, -⟩ := pencil_exists S
  replace hM : IsPencil f (xi f) last M0 M1 := hM
  have hs := (inv_facts S).2.1
  obtain ⟨p1, p2⟩ := TextGradients.pencil_gram hM
  have huniq : ∀ G G', IsGram f G → IsGram f G' → G = G' := fun G G' h h' => Matrix.ext fun i j => MvPolynomial.funext fun s => by
    obtain ⟨x, rfl⟩ := hs s
    exact congrFun (congrFun ((h x).symm.trans (h' x)) i) j
  have hkey : ∀ G, IsGram f G → ∀ i j, G i (Fin.rev j) = M0 i j + X last * M1 i j := fun G hG i j => MvPolynomial.funext fun s => by
    obtain ⟨x, rfl⟩ := hs s
    rw [p1 x i j]
    exact (congrFun (congrFun (hG x) i) (Fin.rev j)).symm
  refine ⟨⟨Matrix.of fun i j => M0 i (Fin.rev j) + X last * M1 i (Fin.rev j), fun x => ?_, fun G hG => ?_⟩, fun G hG => ?_⟩
  · ext i j
    change _ = eval (Pm f x) (M0 i (Fin.rev j) + X last * M1 i (Fin.rev j))
    rw [p1 x i (Fin.rev j), Fin.rev_rev]
    rfl
  · ext1 i j
    have := hkey G hG i (Fin.rev j)
    rw [Fin.rev_rev] at this
    exact this
  · have h1 : ∀ i j, eta last G i (Fin.rev j) = M1 i j := fun i j => by
      change pderiv last (G i (Fin.rev j)) = _
      rw [hkey G hG i j, p2]
    have h1' : ∀ i j, eta last G i j = M1 i (Fin.rev j) := fun i j => by rw [← h1, Fin.rev_rev]
    have h2 : M1 = (eta last G).submatrix id Fin.revPerm := Matrix.ext fun i j => (h1 i j).symm
    have h2' : ∀ s, evm M1 s = (evm (eta last G) s).submatrix (Equiv.refl _) Fin.revPerm := fun s => by rw [h2]; rfl
    have h3 : ∀ s, evm M0 s + s last • evm M1 s = (evm G s).submatrix (Equiv.refl _) Fin.revPerm := fun s => Matrix.ext fun i j => by
      change eval s (M0 i j) + s last * eval s (M1 i j) = eval s (G i (Fin.rev j))
      rw [hkey G hG i j]; simp
    refine ⟨huniq _ _ (fun x => ?_) hG, fun i j => by rw [h1']; exact hM.free1 i _, fun s t => Matrix.ext fun i j => ?_, M0, M1, hM, h2, fun x => ?_, fun s => ?_⟩
    · have := congrArg Matrix.transpose (hG x)
      rw [transpose_mul, transpose_transpose] at this
      exact this
    · change eval (s + t • en last) (G i j) = eval s (G i j) + t * eval s (eta last G i j)
      have h4 := hkey G hG i (Fin.rev j)
      rw [Fin.rev_rev] at h4
      rw [h4, h1' i j, map_add, map_mul, map_add, map_mul, eval_X, eval_X, hM.free0 i _ s t, hM.free1 i _ s t]
      simp [en]; ring
    · have h4 : Fm (xi f) x = ((Jac f x)ᵀ).submatrix (Equiv.refl _) Fin.revPerm := rfl
      rw [Em, h4, h2', Matrix.inv_submatrix_equiv, Matrix.submatrix_mul_equiv]
      rfl
    · rw [Um, h3, h2', Matrix.inv_submatrix_equiv, Matrix.submatrix_mul_equiv]
      rfl

/-- **Lemma 4.1 of the short paper (spine:lem:linear)**, for the matrix of the products of the gradients.
HAND PROOF. By `gram_pencil` the matrices `U` and `E` are those of the long paper for the fields `ξ_j = ∇f_(n+1-j)`, so all formulas are those of `lemma_linear`. The determinant of `η` is that of `M_1`
up to the sign of the permutation of the columns.
FIDELITY. The printed statement, in the printed order: `det η` is a nonzero constant; `E` and `U` are matrices of polynomials; `J E = U(π)`; `U(s + t e_n) = U(s) + t`; the three rules of scaling
with `S_λ = Sl d λ` and `λ * s = wsc d λ s`; `x = h E(x) e_n`; the columns of `E(x)` span `V^(W_x)`; `det U(s) = 0` if and only if `s ∈ 𝒟 = Disc (cx W) f`. `G` is the printed `𝒢` (it exists and is unique by `gram_pencil`). -/
theorem lemma_linear_gram {c : W} (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hf : BasicInv (cx W) f d)
    (hd : Monotone d) {last : Fin n} (hl : ∀ i, i ≤ last) {G : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (hG : IsGram f G) :
    (∃ a : ℂ, a ≠ 0 ∧ (eta last G).det = C a) ∧
    (∃ Ep, ∀ x, Ex f last G x = evm Ep x) ∧ (∃ Up, ∀ s, Us last G s = evm Up s) ∧
    (∀ x, Jac f x * Ex f last G x = Us last G (Pm f x)) ∧
    (∀ (s : Fin n → ℂ) (t : ℂ), Us last G (s + t • en last) = Us last G s + t • 1) ∧
    (∀ (w : cx W) x, Ex f last G (mat w *ᵥ x) = mat w * Ex f last G x) ∧
    (∀ l : ℂ, l ≠ 0 → ∀ x, Ex f last G (l • x) = l ^ (orderOf c + 1) • (Ex f last G x * (Sl d l)⁻¹)) ∧
    (∀ l : ℂ, l ≠ 0 → ∀ s, Us last G (wsc d l s) = l ^ orderOf c • (Sl d l * Us last G s * (Sl d l)⁻¹)) ∧
    (∀ x, x = (orderOf c : ℂ) • (Ex f last G x *ᵥ en last)) ∧
    (∀ x, Submodule.span ℂ (Set.range (Ex f last G x)ᵀ) = VW (cx W) x) ∧
    ∀ s, (Us last G s).det = 0 ↔ s ∈ Disc (cx W) f := by
  have S := setting_real hW hc hf hd hl
  obtain ⟨-, -, -, M0, M1, hM, h2, hE, hU⟩ := (gram_pencil hW hc hf hd hl).2 G hG
  obtain ⟨⟨a, ha, h3⟩, h4⟩ := StrongParking.lemma_linear S hM
  simp only [hE, hU] at h4
  refine ⟨?_, h4⟩
  rw [h2, Matrix.det_permute'] at h3
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n))) with h | h <;> rw [h] at h3
  · exact ⟨a, ha, by simpa using h3⟩
  · refine ⟨-a, neg_ne_zero.mpr ha, ?_⟩
    have h5 : -(eta last G).det = C a := by simpa using h3
    rw [C_neg, ← h5, neg_neg]

/-- the roots of `s` with multiplicity: the zeros of `det(U(s) + t)` -/
noncomputable def Rts (last : Fin n) (G : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) (s : Fin n → ℂ) : Multiset ℂ :=
  ((Us last G s).map Polynomial.C + (Polynomial.X : Polynomial ℂ) • 1).det.roots

/-- **Lemma 4.2 of the short paper (spine:lem:monodromy), (1) and (3), and (2) for the length.**
HAND PROOF. (1), first equation, and (3) are `lemma_monodromy_one` and `lemma_monodromy_three` with the identification of `U` in `gram_pencil`. By `hasT_ex` there is an invertible `Q` with
`U(s) Q = Q diag(-t_i)`; this is the diagonal form, and `t_1, ..., t_n` are the roots of `s`. So `U(s) + t = Q diag(t - t_i) Q⁻¹` has the rank `#{i : t_i ≠ t}`, and its kernel has the dimension `#{i : t_i = t}`,
which is the multiplicity of `t`. (2) is `lemma_monodromy_two`: `IsCirc γ` says that `γ` is a lift of a small positive circle around `t` in the line `s + ℂ e_n`, and `w` with `γ(2π) = w γ(0)` is the monodromy.
FIDELITY. (1) has the three printed terms, for each point `x` over `s + t e_n`, and the diagonal form. (2) has both printed statements, `w` conjugate to an element of `W_(x_t)` and `ℓ_R(w) = m_t`; the length is that of `W`. (3)
is the printed statement: the set of the points with `n` different roots is open and dense. -/
theorem lemma_monodromy_gram {c : W} (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hf : BasicInv (cx W) f d)
    (hd : Monotone d) {last : Fin n} (hl : ∀ i, i ≤ last) {G : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (hG : IsGram f G) :
    (∀ (s : Fin n → ℂ) (t : ℂ) (x : Fin n → ℂ), Pm f x = s + t • en last →
      n - finrank ℂ (VW (cx W) x) = (Rts last G s).count t ∧ (Rts last G s).count t = finrank ℂ (LinearMap.ker (Us last G s + t • 1).mulVecLin)) ∧
    (∀ s, ∃ (Q : Matrix (Fin n) (Fin n) ℂ) (t : Fin n → ℂ), IsUnit Q.det ∧ Us last G s * Q = Q * diagonal fun i => -(t i)) ∧
    (∀ (s : Fin n → ℂ) (t : ℂ) (x : Fin n → ℂ), Pm f x = s + t • en last → ∀ r : ℝ, SmallR (cx W) f last s t r →
      (∃ γ, IsCirc f last s t r γ) ∧ ∀ γ, IsCirc f last s t r γ → (∃! w : W, γ (2 * Real.pi) = mat (e W w) *ᵥ γ 0) ∧
        ∀ w : W, γ (2 * Real.pi) = mat (e W w) *ᵥ γ 0 → (∃ g : W, mat (e W (g * w * g⁻¹)) *ᵥ x = x) ∧ refLen W w = (Rts last G s).count t) ∧
    IsOpen {s | (Rts last G s).Nodup} ∧ Dense {s | (Rts last G s).Nodup} := by
  have S := setting_real hW hc hf hd hl
  obtain ⟨-, -, -, M0, M1, hM, h2, hE, hU⟩ := (gram_pencil hW hc hf hd hl).2 G hG
  have hR : ∀ s, Rm last M0 M1 s = Rts last G s := fun s => by rw [Rm, hU]; rfl
  have hker : ∀ s t, (Rts last G s).count t = finrank ℂ (LinearMap.ker (Us last G s + t • 1).mulVecLin) := fun s t => by
    classical
    obtain ⟨τ, H⟩ := hasT_ex S hM s
    have h3 : (Finset.univ.val.map τ : Multiset ℂ) = Rm last M0 M1 s := H.isRts
    obtain ⟨Q, hQ, h4⟩ := H
    rw [hU] at h4
    have h5 : (Us last G s + t • 1) * Q = Q * diagonal fun i => t - τ i := by
      rw [add_mul, h4, smul_mul_assoc, one_mul]
      ext i j
      simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]; ring
    have hQ' : IsUnit Q := (Matrix.isUnit_iff_isUnit_det Q).mpr hQ
    have h6 : (Us last G s + t • 1).rank = (diagonal fun i => t - τ i).rank := by
      rw [← Matrix.rank_mul_eq_left_of_isUnit_det Q _ hQ, h5, Matrix.rank_mul_eq_right_of_isUnit_det Q _ hQ]
    rw [Matrix.rank_diagonal] at h6
    have h7 := LinearMap.finrank_range_add_finrank_ker (Us last G s + t • 1).mulVecLin
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h7
    change (Us last G s + t • 1).rank + _ = n at h7
    rw [← hR, ← h3, Multiset.count_map]
    have h8 : Multiset.card (Multiset.filter (fun a => t = τ a) Finset.univ.val) = Fintype.card {i // t - τ i = 0} := by
      rw [Fintype.card_subtype]
      simp only [sub_eq_zero]
      rfl
    have h9 : Fintype.card {i // t - τ i = 0} + Fintype.card {i // t - τ i ≠ 0} = n := by
      have := Fintype.card_subtype_compl fun i => t - τ i = 0
      have h10 := Fintype.card_subtype_le fun i => t - τ i = 0
      rw [Fintype.card_fin] at this h10
      have h11 : Fintype.card {i // t - τ i ≠ 0} = Fintype.card {i // ¬ (t - τ i = 0)} := rfl
      omega
    omega
  have h3 := StrongParking.lemma_monodromy_three S hM
  have hUg : Ug last M0 M1 = {s | (Rts last G s).Nodup} := Set.ext fun s => by change (Rm last M0 M1 s).Nodup ↔ _; rw [hR]; rfl
  rw [hUg] at h3
  refine ⟨fun s t x hx => ⟨by rw [← hR]; exact StrongParking.lemma_monodromy_one S hM s t x hx, hker s t⟩, fun s => ?_, fun s t x hx r hr => ?_, h3.2.1, h3.2.2.1⟩
  · obtain ⟨τ, Q, hQ, h4⟩ := hasT_ex S hM s
    rw [hU] at h4
    exact ⟨Q, τ, hQ, h4⟩
  · obtain ⟨h4, h5⟩ := StrongParking.lemma_monodromy_two S hM s t x hx hr
    refine ⟨h4, fun γ hγ => ?_⟩
    obtain ⟨⟨w, hw, hw'⟩, h6⟩ := h5 γ hγ
    obtain ⟨w, rfl⟩ := e_surj w
    refine ⟨⟨w, hw, fun w' h => e_inj (hw' _ h)⟩, fun w' h => ?_⟩
    obtain ⟨⟨g, hg⟩, h7, -⟩ := h6 _ h
    obtain ⟨g, rfl⟩ := e_surj g
    refine ⟨⟨g, by rw [map_mul, map_mul, map_inv]; exact hg⟩, ?_⟩
    rw [HXP6R95Aux.len_eq hW hc, h7, hR]

/-! ## Lemma 5.2 (spine:lem:speed) for the field `L_r` -/

/-- `L_r(x) = E(x) r(-U(π(x))) e_n` -/
noncomputable def Lr (f : Fin n → MvPolynomial (Fin n) ℂ) (last : Fin n) (G : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)) (r : Polynomial ℂ) (x : Fin n → ℂ) : Fin n → ℂ :=
  Ex f last G x *ᵥ (Polynomial.aeval (-(Us last G (Pm f x))) r *ᵥ en last)

/-- **Lemma 5.2(2) of the short paper (spine:lem:speed)**: `dF_x L_r(x) = B_(t r)(F(x))` for `F = Λ ∘ π`.
HAND PROOF. By the chain rule and `J E = U(π)`, `dF_x L_r(x) = dΛ_s U(s) r(-U(s)) e_n` with `s = π(x)`. For `ψ = t r` the vector `U(s) r(-U(s)) e_n` is `A_ψ(s) = -ψ(-U(s)) e_n`, which is linear in `ψ`, and for
`ψ = t^m` it is the field `A_m` of `lemma_speed_two`: `dΛ_s A_m(s) = B_(t^m)(Λ(s))`. Let `t_1, ..., t_n` have the elementary symmetric functions `Λ(s)`. The coordinate `i` of `B_ψ` at this point is
`∑_j ψ(t_j) ∂σ_i/∂t_j`, which is linear in `ψ` also. So the formula holds for each `ψ`.
FIDELITY. The printed formula. `Λ` are the polynomials whose values are the elementary symmetric functions of the roots (they exist and are unique, `ll_exists`), `F = Ff f Λ`, `dT` is the matrix of the differential,
`B` is the printed `B_ψ` for `ψ = t r(t)` (`IsBf`; it exists and is unique, `bf_exists`). Part (1) of the printed lemma is `StrongParking.lemma_speed_one`, with the same words. -/
theorem lemma_speed_field {c : W} (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hf : BasicInv (cx W) f d)
    (hd : Monotone d) {last : Fin n} (hl : ∀ i, i ≤ last) {G : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ)} (hG : IsGram f G)
    {Λ : Fin n → MvPolynomial (Fin n) ℂ} (hΛ : ∀ s i, eval s (Λ i) = (Rts last G s).esymm (i + 1)) (r : Polynomial ℂ)
    {B : Fin n → MvPolynomial (Fin n) ℂ} (hB : IsBf (Polynomial.X * r) B) (x : Fin n → ℂ) :
    dT (Ff f Λ) x *ᵥ Lr f last G r x = fun i => eval (Pm (Ff f Λ) x) (B i) := by
  have S := setting_real hW hc hf hd hl
  obtain ⟨-, -, -, M0, M1, hM, h2, hE, hU⟩ := (gram_pencil hW hc hf hd hl).2 G hG
  have hR : ∀ s, Rm last M0 M1 s = Rts last G s := fun s => by rw [Rm, hU]; rfl
  have hΛ' : IsLL last M0 M1 Λ := fun s i => by rw [hR]; exact hΛ s i
  have hJE := (lemma_linear_gram hW hc hf hd hl hG).2.2.2.1 x
  set s := Pm f x with hs
  have h1 : dT (Ff f Λ) x = dT Λ s * Jac f x := Frobenius.jac_comp (f := f) (τ := Λ) (p := Ff f Λ) (fun _ => rfl) x
  have h3 : dT (Ff f Λ) x *ᵥ Lr f last G r x = dT Λ s *ᵥ Apsi last M0 M1 (Polynomial.X * r) s := by
    have h6 : Apsi last M0 M1 (Polynomial.X * r) s = Us last G s *ᵥ (Polynomial.aeval (-(Us last G s)) r *ᵥ en last) := by
      rw [Apsi, hU, map_mul, Polynomial.aeval_X, neg_mul, neg_mulVec, neg_neg, mulVec_mulVec]
    rw [h6, h1, Lr, ← hs, mulVec_mulVec, Matrix.mul_assoc, hJE, ← mulVec_mulVec]
  have h4 : Pm (Ff f Λ) x = Pm Λ s := Ff_eval f Λ x
  obtain ⟨t, ht⟩ := esv_surj (Pm Λ s)
  rw [h3, h4, Apsi_sum]
  funext i
  rw [← ht, hB t i, Polynomial.sum_def, Matrix.mulVec_sum, Finset.sum_apply]
  have h5 : ∀ m, (dT Λ s *ᵥ Am last M0 M1 m s) i = ∑ j, t j ^ m * eval t (pderiv j (esymm (Fin n) ℂ (i + 1))) := fun m => by
    obtain ⟨Bm, hBm, -⟩ := bf_exists (n := n) (Polynomial.X ^ m)
    rw [StrongParking.lemma_speed_two S hM hΛ' m hBm s, ← ht]
    refine (hBm t i).trans ?_
    simp
  simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul, h5, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun m _ => by ring

/-! ## Theorem 1.3, Propositions 3.4 and 7.2 for real groups -/

/-- The vector `v` of (3.2) exists: `c v = ζ⁻¹ v`, `v` regular, `π(v) = e_n`.
HAND PROOF. `c` has a regular eigenvector for `ζ⁻¹` (`regular`); the invariants `f_i`, `i < n`, are 0 there, and a scaling gives `f_n = 1` (`normalize`).
FIDELITY. The sentence after (3.2) of the short paper. -/
theorem vector_exists {c : W} (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hf : BasicInv (cx W) f d)
    (hd : Monotone d) {last : Fin n} (hl : ∀ i, i ≤ last) :
    ∃ v : Fin n → ℂ, mat (e W c) *ᵥ v = (Complex.exp (2 * Real.pi * Complex.I / orderOf c))⁻¹ • v ∧ Regular (cx W) v ∧ Pm f v = en last := by
  have S := setting_real hW hc hf hd hl
  obtain ⟨v, h1, h2⟩ := GapSieve.normalize S (Complex.isPrimitiveRoot_exp _ S.h_pos.ne').inv (HXP6R95Aux.regular hW hc)
  exact ⟨v, h1, StrongParking.lemma_regular S v h2, h2⟩

section cover
variable {Y : Type} [TopologicalSpace Y]
open scoped Topology

/-- **Theorem 1.3 of the short paper (intro:thm:reconstruction)**, for each real group.
HAND PROOF. By `real_setting` a real group with its basic invariants is a setting of the long paper, and the pencil exists (`pencil_exists`). So this is the case of `proposition_triv`.
FIDELITY. The printed theorem. `p : Y → ℂ \ Z` is the universal covering (`IsUCov`), `deck p` its group `Π_Z`, `δ_∞ = δi` (`IsDinf`), `δ_z = dz z` (`IsLoop`); "all roots of `s` in `Z`" is `RtsIn`; `ρ_s` is the homomorphism
with `IsRho`, and the first part says that it exists and is unique. The statement holds for `Z` empty also. -/
theorem reconstruction_real {Z : Finset ℂ} {p : Y → Bs Z} {j : ℂ → Y} {c : W} (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ}
    (hf : BasicInv (cx W) f d) (hd : Monotone d) {last : Fin n} (hl : ∀ i, i ≤ last) {v : Fin n → ℂ}
    (hcv : mat (e W c) *ᵥ v = (Complex.exp (2 * Real.pi * Complex.I / orderOf c))⁻¹ • v) (hv : Pm f v = en last)
    (H : IsUCov Z p) (hj : IsEnd p j) {δi : deck p} (hδi : IsDinf p j δi) {dz : ℂ → deck p} (hdz : ∀ z ∈ Z, IsLoop p z (dz z)) :
    (∀ s, RtsIn (cx W) f last Z s → ∃! ρ : deck p →* cx W, IsRho f last (orderOf c) v p j s ρ) ∧
    ∀ R : (Fin n → ℂ) → (deck p →* cx W), (∀ s, RtsIn (cx W) f last Z s → IsRho f last (orderOf c) v p j s (R s)) →
      Set.BijOn R {s | RtsIn (cx W) f last Z s} {ρ | ρ δi = (e W c)⁻¹ ∧ ∑ z ∈ Z, (1 - mat (ρ (dz z))).rank = n} := by
  have S := setting_real hW hc hf hd hl
  obtain ⟨⟨M0, M1⟩, hM, -⟩ := pencil_exists S
  exact StrongParking.proposition_triv S hM hcv hv H hj hδi hdz

/-- **Proposition 7.2 of the short paper (spine:prop:surj)**: with lengths in place of ranks.
HAND PROOF. By Lemma 3.1 the length is the rank, so this is the case of `proposition_surj_cov`.
FIDELITY. The printed proposition with the printed `k = m + 1`. `V_i = v_i`; `labR` is the label `lab(s)` read from `ρ_s`; the sum is that of the reflection lengths in `W`. -/
theorem surjective_real {m : ℕ} {p : Y → Bs (Sig (m + 1))} {j : ℂ → Y} {c : W} (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ}
    (hf : BasicInv (cx W) f d) (hd : Monotone d) {last : Fin n} (hl : ∀ i, i ≤ last) {v : Fin n → ℂ}
    (hcv : mat (e W c) *ᵥ v = (Complex.exp (2 * Real.pi * Complex.I / orderOf c))⁻¹ • v) (hv : Pm f v = en last)
    (H : IsUCov (Sig (m + 1)) p) (hj : IsEnd p j) {L : ℤ → ℂ → Y} (hL : ∀ i, IsDel p j i (L i)) {ν : ℤ → deck p} (hν : ∀ i, IsNu p L i (ν i))
    {V : Fin (m + 2) → W} (h1 : (List.ofFn V).prod = c) (h2 : ∑ i, refLen W (V i) = n) :
    ∃! s, RtsIn (cx W) f last (Sig (m + 1)) s ∧ ∃ ρ : deck p →* cx W, IsRho f last (orderOf c) v p j s ρ ∧ LabelCov.labR (e W c) m ν ρ = fun i => e W (V i) := by
  have S := setting_real hW hc hf hd hl
  refine (StrongParking.proposition_surj_cov S hcv hv H hj hL hν (V := fun i => e W (V i)) ?_ ?_).1
  · rw [← h1, map_list_prod, List.map_ofFn]; rfl
  · exact (Finset.sum_congr rfl fun i _ => (HXP6R95Aux.len_eq hW hc _).symm).trans h2

end cover

/-- **Proposition 3.4 of the short paper (spine:prop:chains)**: parking functions and chains of cosets, for a real group and a Coxeter element.
HAND PROOF. A real group satisfies the duality with `h` the order of `c` (`dual`), and `c` is regular for `ζ⁻¹` (`regular`). So this is the first part of `proposition_chains`.
FIDELITY. `LPark` are the parking functions with the reflection length, `cosetFix u x = u W_(Fix x)`, `p_i = v_0 ⋯ v_(i-1)` is `pprod v i`, and `[1,c]` is `absLe p c`. The groups are written as groups of complex matrices. -/
theorem chains_real {c : W} (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) {k : ℕ} (hk : 1 ≤ k) :
    ∃ Ψ : Set (cx W) × (Fin (k + 1) → cx W) → Fin k → Set (cx W),
      (∀ (u : cx W) (v : Fin (k + 1) → cx W), (cosetFix u (v 0), v) ∈ LPark (e W c) k → ∀ i : Fin k, Ψ (cosetFix u (v 0), v) i = cosetFix u (pprod v (i + 1))) ∧
      Set.BijOn Ψ (LPark (e W c) k) {C | (∃ (u : cx W) (p : Fin k → cx W), (∀ i, absLe (p i) (e W c)) ∧ ∀ i, C i = cosetFix u (p i)) ∧ ∀ i j, i ≤ j → C i ⊆ C j} :=
  (StrongParking.proposition_chains (HXP6R95Aux.crg hW hc) (HXP6R95Aux.dual hW hc) (Complex.isPrimitiveRoot_exp _ (HXP6R95Aux.order_pos hW c).ne').inv (HXP6R95Aux.regular hW hc) hk).1

end StrongParking.ShortPaper
