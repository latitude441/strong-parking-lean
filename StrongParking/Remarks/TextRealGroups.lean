/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Remarks.TextGradients
public import StrongParking.Remarks.TextRecord

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Place: the paper "The Strong Parking Conjecture for reflection groups".

=== PRINTED TEXT (Section 3.3)
(a) "Let $W$ be the complexification of a finite irreducible real reflection group $W_0$ of rank $n$. [...] An endomorphism of $V$ that commutes with $W$ has every normal vector of a mirror as an eigenvector. The simple roots of $W_0$ are such vectors and a basis, and two simple roots that are not orthogonal have the same eigenvalue. So the endomorphism is a scalar, and $W$ is irreducible on $V$."
(b) "This is the symmetry of the exponents: $h = d_n$ is the order of a Coxeter element of $W_0$, its eigenvalues are the numbers $e^{2\pi i(d_j-1)/h}$ with $1 \le d_j - 1 \le h-1$, and they are closed under complex conjugation [Humphreys 1990, Sections 3.16 to 3.19]. So the complexification of every finite irreducible real reflection group satisfies (D)."
(c) "If $n = 1$, then the Coxeter element is $c = -1$, $h = 2$, and every nonzero vector is a regular eigenvector."
(d) "Let $n \ge 2$. Every Coxeter element $c$ acts as a rotation through $2\pi/h$ on a real plane that contains a vector on no mirror [Humphreys 1990, Sections 3.17 to 3.19]. The eigenvectors of $c$ for the eigenvalues $e^{\pm 2\pi i/h}$ in the complexification of this plane are vectors $x + iy$, where $x$ and $y$ are a basis of the real plane. A mirror that contains $x + iy$ contains $x$ and $y$, and so the plane, a contradiction. So these eigenvectors lie on no mirror."

=== HAND PROOF
complex_irreducible. Let U be a complex subspace that W maps to itself. If U contains a simple root, it contains the simple roots of all neighbours in the diagram, and the diagram is connected, so U = V. If U contains no simple root, then x - s_i x is a multiple of the simple root alpha_i and lies in U for each x in U, so it is 0. So U is orthogonal to a basis, and U = 0. (This is the theorem `irr` of the library.) Let A commute with W. A has an eigenvalue a over C. The eigenspace is not 0 and W maps it to itself, so it is V, and A = a.
coxeter_spectrum. Let v be the regular eigenvector of c for zeta = e^(2 pi i/h). The gradients of the basic invariants p_j at v are independent. As p_j is invariant and homogeneous of degree d_j, c multiplies grad p_j(v) by zeta^(d_j - 1). So c is similar to the diagonal matrix of these numbers. Any two systems of basic invariants have the same degrees. By the theorem on the gradients (gradients_basis) d_j >= 2 and (d_j - 1) + (d_(n+1-j) - 1) = h. So 1 <= d_j - 1 <= h - 1, and the conjugate of zeta^(d_j - 1) is zeta^(h - d_j + 1) = zeta^(d_(n+1-j) - 1). One degree is h and none is larger, so d_n = h.
coxeter_plane. For n >= 2 there is a degree d with 2 <= d < h, so h >= 3. Let v be an eigenvector for zeta that only the identity fixes; it is unique up to a factor. Write v = x - iy with x, y real. The real and the imaginary part of c v = zeta v are the two formulas of the rotation. c keeps the bilinear form, so (v,v) = zeta^2 (v,v), and (v,v) = 0 since zeta^2 is not 1. So |x| = |y| and (x,y) = 0. x is not 0, since otherwise v = 0. For a reflection r at most one real t has r(x + ty) = x + ty: two such t give r y = y and r x = x, so r v = v and r = 1. W is finite, so some x + ty is on no mirror. The eigenvectors for the conjugate eigenvalue are the conjugates, because c is real. A reflection that fixes a multiple of v or of its conjugate fixes v, a contradiction.
rank_one. There is one simple root and c = s_1 = -1. An element of W that fixes a vector z not 0 of the line C is 1, and 1 is no reflection.

=== STATEMENTS
W is a finite irreducible real reflection group (IsFinIrrRefl) in dimension n, cmat w the complex matrix of w, cx W the complexification, c a Coxeter element, h = orderOf c.
* complex_irreducible : (a), W not trivial. Each complex subspace that W maps to itself is 0 or C^n; each complex matrix that commutes with W is a scalar; cx W is a finite irreducible complex reflection group in the sense of the paper (IsCRG).
* coxeter_spectrum : (b). For basic invariants of cx W with increasing degrees d_1 <= .. <= d_n: d_n = h; the characteristic polynomial of c is the product of the X - e^(2 pi i(d_j - 1)/h); 1 <= d_j - 1 <= h - 1; the conjugate of the eigenvalue of the number j is the one of the number n+1-j; (d_j - 1) + (d_(n+1-j) - 1) = h; cx W satisfies (D) with the number h.
* rank_one : (c). c x = -x for all x, h = 2, and each complex z not 0 has c z = -z and is fixed by no reflection of W.
* coxeter_plane : (d). There are real x, y, not 0, of the same length and orthogonal, with c x = cos(2 pi/h) x + sin(2 pi/h) y and c y = -sin(2 pi/h) x + cos(2 pi/h) y; some vector a x + b y is fixed by no reflection of W; the solutions z in C^n of c z = e^(2 pi i/h) z are the multiples of x - iy, those of c z = e^(-2 pi i/h) z the multiples of x + iy; each eigenvector for one of the two eigenvalues is fixed by no reflection of W.

Differences. (1) The step of (a) on the normal vectors of the mirrors is in the hand proof only; the Lean proof takes irreducibility first and the scalar after it. (2) (d) is stronger: the eigenvectors are taken in all of C^n, not only in the complexification of the plane, and the basis x, y is orthogonal with equal lengths. (3) "Lies on no mirror" is written as "no reflection of W fixes it". (4) In (b) the equality of the last clause is the printed formula before the sentence.

No published theorem is a hypothesis. There is no `sorry`, and the axioms are `propext`, `Classical.choice` and `Quot.sound`.
Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed sentence.
* complex_irreducible : SAME.
* coxeter_spectrum : WEAKER than the whole paragraph on the degrees. Missing: the gradients are a basis of the module of the equivariant fields, and the codegrees are the numbers d_i - 2. TextGradients.gradients_basis states both.
* coxeter_plane : STRONGER: it gives all eigenvectors in C^n for the two eigenvalues.
* rank_one : SAME.
The last sentences of Section 3.3, that Theorem 3.1 applies to every Coxeter element, are not stated here; the theorems above supply its hypotheses.
-/

set_option autoImplicit false

namespace StrongParking.TextRealGroups

open MvPolynomial Module Matrix
open ComplexParking HXP6R95Aux P6R95
open NCL (cmat cr re' im')
open scoped RealInnerProductSpace

variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : W}

/-! ## Irreducibility -/

/-- **Section 3.3**: the complexification of a finite irreducible real reflection group is irreducible, and its commutant consists of the scalars. -/
theorem complex_irreducible (hW : NCCount.IsFinIrrRefl W) (h1W : W ≠ ⊥) :
    (∀ U : Submodule ℂ (Fin n → ℂ), (∀ w : W, ∀ x ∈ U, cmat w.1 *ᵥ x ∈ U) → U = ⊥ ∨ U = ⊤) ∧
    (∀ A : Matrix (Fin n) (Fin n) ℂ, (∀ w : W, A * cmat w.1 = cmat w.1 * A) → ∃ a : ℂ, A = a • 1) ∧
    IsCRG (cx W) := by
  have := hW.fin
  have := Fintype.ofFinite W
  obtain ⟨-, ⟨c, hc⟩, -⟩ := TextRecord.record_exists hW h1W
  have hI := irr hW hc
  refine ⟨hI, fun A hA => ?_, crg hW hc⟩
  have : Nonempty (Fin n) := ⟨⟨0, n_pos hW⟩⟩
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue A.mulVecLin
  refine ⟨a, ?_⟩
  have h1 := (hI (Module.End.eigenspace A.mulVecLin a) fun w x hx => by
    rw [Module.End.mem_eigenspace_iff, mulVecLin_apply] at hx ⊢
    rw [mulVec_mulVec, hA, ← mulVec_mulVec, hx, mulVec_smul]).resolve_left ha
  refine Matrix.ext_of_mulVec_single fun j => ?_
  have h2 : (Pi.single j 1 : Fin n → ℂ) ∈ Module.End.eigenspace A.mulVecLin a := by rw [h1]; trivial
  rw [Module.End.mem_eigenspace_iff, mulVecLin_apply] at h2
  rw [h2, smul_mulVec, one_mulVec]

/-! ## The eigenvalues of a Coxeter element -/

/-- **Section 3.3**: `h = d_n` is the order of a Coxeter element, its eigenvalues are the numbers `exp(2πi(d_j - 1)/h)`, `1 ≤ d_j - 1 ≤ h - 1`, they are closed under the complex conjugation, and `W` satisfies (D). -/
theorem coxeter_spectrum (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ}
    (hf : BasicInv (cx W) f d) (hd : Monotone d) :
    (∀ i : Fin n, i.1 = n - 1 → d i = orderOf c) ∧
    (cmat c.1).charpoly = ∏ j, (Polynomial.X - Polynomial.C (Complex.exp (2 * Real.pi * Complex.I * ((d j : ℂ) - 1) / orderOf c))) ∧
    (∀ j, 1 ≤ d j - 1 ∧ d j - 1 ≤ orderOf c - 1) ∧
    (∀ j, (starRingEnd ℂ) (Complex.exp (2 * Real.pi * Complex.I * ((d j : ℂ) - 1) / orderOf c)) =
      Complex.exp (2 * Real.pi * Complex.I * ((d (Fin.rev j) : ℂ) - 1) / orderOf c)) ∧
    (∀ i, (d i - 1) + (d (Fin.rev i) - 1) = orderOf c) ∧
    IsDuality (cx W) (orderOf c) := by
  have := hW.fin
  have := Fintype.ofFinite W
  obtain ⟨D, hDc, hρ, hh⟩ := PARKRANGE.get_dat hW hc
  have hDf : BasicInv (cx W) D.p D.d := by
    have ha : ∀ (w : W) x, mat (e W w) *ᵥ x = D.act w x := fun w x => (NRK2.act_cmat hρ w x).symm
    refine ⟨D.hom, fun i w x => ?_, fun p hp => D.gen p fun w x => ?_⟩
    · obtain ⟨w, rfl⟩ := e_surj w
      rw [ha]; exact D.inv w x i
    · have := hp (e W w) x
      rw [ha] at this; exact this
  obtain ⟨σ, hσ⟩ := degrees_perm (crg hW hc) ⟨f, hf⟩ ⟨D.p, hDf⟩
  obtain ⟨-, h2, -, -, hdu⟩ := TextGradients.gradients_basis hW hc hf
  have hdu := hdu hd
  have hpos : 0 < orderOf c := orderOf_pos c
  have hh0 : (orderOf c : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hle : ∀ j, d j ≤ orderOf c := fun j => by
    have := hdu j; have := h2 j; have := h2 (Fin.rev j); omega
  have hlast : ∀ i : Fin n, i.1 = n - 1 → d i = orderOf c := fun i hi => by
    have h3 : d (σ D.last) = orderOf c := by rw [← hσ, D.d_last, hh]
    have h4 : d (σ D.last) ≤ d i := hd (Fin.le_def.mpr (by have := (σ D.last).2; omega))
    exact le_antisymm (hle i) (h3 ▸ h4)
  have hpow : ∀ m : ℕ, 1 ≤ m → Complex.exp (2 * Real.pi * Complex.I / orderOf c) ^ (m - 1) = Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) - 1) / orderOf c) := fun m hm => by
    rw [← Complex.exp_nat_mul, Nat.cast_sub hm]; congr 1; push_cast; ring
  refine ⟨hlast, ?_, fun j => ?_, fun j => ?_, hdu, dual hW hc⟩
  · obtain ⟨hJ, hE⟩ := AppendixB.coxeter_diag (D := D)
    have hR : D.R D.c = cmat c.1 := by rw [NCL.Dat.R, hρ, hDc]; rfl
    rw [hR] at hE
    rw [AppendixB.charpoly_of hJ hE, Matrix.charpoly_diagonal, hh]
    refine (Finset.prod_congr rfl fun j _ => ?_).trans
      (Equiv.prod_comp σ fun j => Polynomial.X - Polynomial.C (Complex.exp (2 * Real.pi * Complex.I * ((d j : ℂ) - 1) / orderOf c)))
    rw [hσ, hpow _ (by have := h2 (σ j); omega)]
  · have := h2 j; have := hle j; omega
  · have h3 : (d j : ℂ) - 1 + ((d (Fin.rev j) : ℂ) - 1) = orderOf c := by
      have h4 := hdu j
      have h5 := h2 j; have h6 := h2 (Fin.rev j)
      have h7 : d j + d (Fin.rev j) = orderOf c + 2 := by omega
      have h8 : (d j : ℂ) + d (Fin.rev j) = orderOf c + 2 := by exact_mod_cast h7
      linear_combination h8
    rw [← Complex.exp_conj]
    have h4 : (starRingEnd ℂ) (2 * Real.pi * Complex.I * ((d j : ℂ) - 1) / orderOf c) = -(2 * Real.pi * Complex.I * ((d j : ℂ) - 1) / orderOf c) := by
      have h7 : 2 * Real.pi * Complex.I * ((d j : ℂ) - 1) / orderOf c = ((2 * Real.pi * ((d j : ℝ) - 1) / orderOf c : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h7, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    have h5 : 2 * Real.pi * Complex.I * ((d (Fin.rev j) : ℂ) - 1) / orderOf c = -(2 * Real.pi * Complex.I * ((d j : ℂ) - 1) / orderOf c) + 2 * Real.pi * Complex.I := by
      rw [show (d (Fin.rev j) : ℂ) - 1 = orderOf c - ((d j : ℂ) - 1) by linear_combination h3]
      field_simp; ring
    rw [h4, h5, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-! ## The plane of a Coxeter element -/

theorem refl_ne_one {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] : ¬ NCCount.IsRefl (1 : V ≃ₗᵢ[ℝ] V) := by
  rintro ⟨a, ha, h⟩
  have h1 := h a
  have h2 : ⟪a, a⟫ ≠ 0 := inner_self_ne_zero.mpr ha
  rw [mul_div_assoc, div_self h2, mul_one, two_smul] at h1
  have h3 : a = a - (a + a) := h1
  rw [sub_add_cancel_left] at h3
  have h4 : (2 : ℝ) • a = 0 := by rw [two_smul]; nth_rewrite 1 [h3]; exact neg_add_cancel a
  exact ha ((smul_eq_zero.mp h4).resolve_left two_ne_zero)

theorem star_cmat (g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (z : Fin n → ℂ) : star (cmat g *ᵥ z) = cmat g *ᵥ star z := by
  funext i
  simp [cmat, mulVec, dotProduct, Complex.conj_ofReal]

theorem three_le (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (hn : 2 ≤ n) : 3 ≤ orderOf c := by
  obtain ⟨p, d, hp⟩ := NCL.chevalleyThm n W hW
  obtain ⟨⟨last, l1, l2⟩, -⟩ := NCL.coxeterThm n W c p d hW hc hp
  obtain ⟨f, hf⟩ := deg_of hp
  have h2 := (TextGradients.gradients_basis hW hc hf).2.1
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j, hj⟩ := exists_ne last
  have := l2 j hj; have := h2 j; omega

/-- **Section 3.3, `n ≥ 2`**: a Coxeter element acts as a rotation through `2π/h` on a real plane that contains a vector on no mirror; the eigenvectors for `exp(±2πi/h)` are the multiples of `x ∓ iy`, and they lie on no mirror. -/
theorem coxeter_plane (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (hn : 2 ≤ n) :
    ∃ x y : EuclideanSpace ℝ (Fin n), x ≠ 0 ∧ ‖x‖ = ‖y‖ ∧ ⟪x, y⟫ = 0 ∧
      c.1 x = Real.cos (2 * Real.pi / orderOf c) • x + Real.sin (2 * Real.pi / orderOf c) • y ∧
      c.1 y = -Real.sin (2 * Real.pi / orderOf c) • x + Real.cos (2 * Real.pi / orderOf c) • y ∧
      (∃ a b : ℝ, ∀ r ∈ W, NCCount.IsRefl r → r (a • x + b • y) ≠ a • x + b • y) ∧
      (∀ z : Fin n → ℂ, cmat c.1 *ᵥ z = Complex.exp (2 * Real.pi * Complex.I / orderOf c) • z ↔ ∃ a : ℂ, z = a • (cr x.ofLp - Complex.I • cr y.ofLp)) ∧
      (∀ z : Fin n → ℂ, cmat c.1 *ᵥ z = Complex.exp (-(2 * Real.pi * Complex.I / orderOf c)) • z ↔ ∃ a : ℂ, z = a • (cr x.ofLp + Complex.I • cr y.ofLp)) ∧
      ∀ z : Fin n → ℂ, z ≠ 0 → (cmat c.1 *ᵥ z = Complex.exp (2 * Real.pi * Complex.I / orderOf c) • z ∨ cmat c.1 *ᵥ z = Complex.exp (-(2 * Real.pi * Complex.I / orderOf c)) • z) →
        ∀ r ∈ W, NCCount.IsRefl r → cmat r *ᵥ z ≠ z := by
  have := hW.fin
  have h3 := three_le hW hc hn
  obtain ⟨p, d, hp⟩ := NCL.chevalleyThm n W hW
  obtain ⟨-, -, v, v1, v2, v3⟩ := NCL.coxeterThm n W c p d hW hc hp
  set ζ := Complex.exp (2 * Real.pi * Complex.I / orderOf c) with hζ
  have hprim : IsPrimitiveRoot ζ (orderOf c) := Complex.isPrimitiveRoot_exp _ (by omega)
  set θ : ℝ := 2 * Real.pi / orderOf c with hθ
  have hcs : ζ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, hζ, hθ]; congr 1; push_cast; ring
  have hbar : (starRingEnd ℂ) ζ = Complex.exp (-(2 * Real.pi * Complex.I / orderOf c)) := by
    rw [hζ, ← Complex.exp_conj]; congr 1
    have h7 : 2 * Real.pi * Complex.I / orderOf c = ((2 * Real.pi / orderOf c : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h7, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  -- the two real vectors
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (re' v)
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (-im' v)
  have hv : v = cr x.ofLp - Complex.I • cr y.ofLp := by
    funext i
    change v i = ((v i).re : ℂ) - Complex.I * ((-(v i).im : ℝ) : ℂ)
    rw [Complex.ofReal_neg, mul_neg, sub_neg_eq_add, mul_comm]; exact (Complex.re_add_im _).symm
  have hsv : star v = cr x.ofLp + Complex.I • cr y.ofLp := by
    funext i
    apply Complex.ext <;> simp [cr, x, y, re', im']
  have hv0 : v ≠ 0 := fun h0 => by
    have h1 : c = 1 := Subtype.ext (v2 c.1 c.2 (by rw [h0, mulVec_zero]))
    rw [h1, orderOf_one] at h3; omega
  have hcomp : ∀ i, ((c.1 x).ofLp i : ℂ) - Complex.I * ((c.1 y).ofLp i : ℂ) = ζ * (((x.ofLp i : ℝ) : ℂ) - Complex.I * ((y.ofLp i : ℝ) : ℂ)) := fun i => by
    have h4 := v1
    rw [hv, mulVec_sub, mulVec_smul, NCL.cmat_cr, NCL.cmat_cr, NCL.mat_ofLp, NCL.mat_ofLp] at h4
    exact congrFun h4 i
  have hcx : c.1 x = Real.cos θ • x + Real.sin θ • y := by
    ext i
    have h4 := congrArg Complex.re (hcomp i)
    rw [hcs] at h4
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin] at h4
    simpa using h4
  have hcy : c.1 y = -Real.sin θ • x + Real.cos θ • y := by
    ext i
    have h4 := congrArg Complex.im (hcomp i)
    rw [hcs] at h4
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin] at h4
    simp; linarith
  have hvv : v ⬝ᵥ v = 0 := by
    have h4 := NCL.cmat_dot c v v
    rw [v1, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul] at h4
    have h5 : ζ * ζ ≠ 1 := by rw [← sq]; exact hprim.pow_ne_one_of_pos_of_lt two_ne_zero (by omega)
    have h6 : (ζ * ζ - 1) * (v ⬝ᵥ v) = 0 := by rw [sub_mul, h4, one_mul, sub_self]
    exact (mul_eq_zero.mp h6).resolve_left (sub_ne_zero.mpr h5)
  have hvv2 : ((⟪x, x⟫ - ⟪y, y⟫ : ℝ) : ℂ) - 2 * Complex.I * ((⟪x, y⟫ : ℝ) : ℂ) = 0 := by
    rw [← hvv, hv]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, NCL.cr_dot, NCL.inner_dot]
    rw [dotProduct_comm y.ofLp x.ofLp]; push_cast
    linear_combination (-(((y.ofLp ⬝ᵥ y.ofLp : ℝ)) : ℂ)) * Complex.I_sq
  have hri : ∀ a b : ℝ, (a : ℂ) - 2 * Complex.I * (b : ℂ) = 0 → a = 0 ∧ b = 0 := fun a b h =>
    ⟨by simpa using congrArg Complex.re h, by simpa using congrArg Complex.im h⟩
  have hxy : ⟪x, y⟫ = 0 := (hri _ _ hvv2).2
  have hnn : ⟪x, x⟫ = ⟪y, y⟫ := sub_eq_zero.mp (hri _ _ hvv2).1
  have hnorm : ‖x‖ = ‖y‖ := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hnn
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hnn
  have hx0 : x ≠ 0 := fun h0 => by
    have h1 : y = 0 := by rw [← norm_eq_zero, ← hnorm, h0, norm_zero]
    refine hv0 ?_
    rw [hv, h0, h1]; funext i; simp [cr]
  -- mirrors
  have hrv : ∀ r ∈ W, NCCount.IsRefl r → cmat r *ᵥ v ≠ v := fun r hr h1 h2 => refl_ne_one (v2 r hr h2 ▸ h1)
  have hrsv : ∀ r ∈ W, NCCount.IsRefl r → cmat r *ᵥ star v ≠ star v := fun r hr h1 h2 => hrv r hr h1 (by
    rw [← star_cmat] at h2; exact star_injective h2)
  have hE1 : ∀ z : Fin n → ℂ, cmat c.1 *ᵥ z = ζ • z ↔ ∃ a : ℂ, z = a • v := fun z => ⟨v3 z, by
    rintro ⟨a, rfl⟩; rw [mulVec_smul, v1, smul_comm]⟩
  have hE2 : ∀ z : Fin n → ℂ, cmat c.1 *ᵥ z = (starRingEnd ℂ) ζ • z ↔ ∃ a : ℂ, z = a • star v := fun z => by
    have h4 : cmat c.1 *ᵥ z = (starRingEnd ℂ) ζ • z ↔ cmat c.1 *ᵥ star z = ζ • star z := by
      rw [← star_cmat, ← star_inj (x := cmat c.1 *ᵥ z), star_smul]
      simp
    rw [h4, hE1]
    constructor
    · rintro ⟨a, ha⟩; exact ⟨star a, by rw [← star_smul, ← ha, star_star]⟩
    · rintro ⟨a, rfl⟩; exact ⟨star a, by rw [star_smul, star_star]⟩
  have hlin : ∀ r ∈ W, ∀ (a : ℂ) (u : Fin n → ℂ), a • u ≠ 0 → cmat r *ᵥ (a • u) = a • u → cmat r *ᵥ u = u := fun r _ a u h0 h => by
    rw [mulVec_smul] at h
    exact smul_right_injective _ (fun h1 : a = 0 => h0 (by rw [h1, zero_smul])) h
  refine ⟨x, y, hx0, hnorm, hxy, hcx, hcy, ?_, fun z => ?_, fun z => ?_, ?_⟩
  · -- a real vector of the plane on no mirror
    have hfin : (⋃ r : W, {t : ℝ | NCCount.IsRefl r.1 ∧ r.1 (x + t • y) = x + t • y}).Finite := by
      refine Set.finite_iUnion fun r => Set.Subsingleton.finite ?_
      rintro t ⟨hr, ht⟩ t' ⟨-, ht'⟩
      by_contra hne
      rw [map_add, map_smul] at ht ht'
      have h4 : (t - t') • (r.1 y - y) = 0 := by
        have h5 : (r.1 x + t • r.1 y) - (r.1 x + t' • r.1 y) = (x + t • y) - (x + t' • y) := by rw [ht, ht']
        have h6 : (t - t') • (r.1 y - y) = ((r.1 x + t • r.1 y) - (r.1 x + t' • r.1 y)) - ((x + t • y) - (x + t' • y)) := by module
        rw [h6, h5, sub_self]
      have h7 : r.1 y = y := sub_eq_zero.mp ((smul_eq_zero.mp h4).resolve_left (sub_ne_zero.mpr hne))
      rw [h7] at ht
      have h8 : r.1 x = x := add_right_cancel ht
      refine hrv r.1 r.2 hr ?_
      rw [hv, mulVec_sub, mulVec_smul, NCL.cmat_real, NCL.cmat_real, h7, h8]
    obtain ⟨t, ht⟩ := hfin.exists_notMem
    refine ⟨1, t, fun r hr h1 h2 => ht (Set.mem_iUnion.mpr ⟨⟨r, hr⟩, h1, ?_⟩)⟩
    rwa [one_smul] at h2
  · rw [hE1, hv]
  · rw [← hbar, hE2, hsv]
  · intro z hz h r hr h1 h2
    rcases h with h | h
    · obtain ⟨a, rfl⟩ := (hE1 z).mp h
      exact hrv r hr h1 (hlin r hr a v hz h2)
    · rw [← hbar] at h
      obtain ⟨a, rfl⟩ := (hE2 z).mp h
      exact hrsv r hr h1 (hlin r hr a _ hz h2)

/-- **Section 3.3, `n = 1`**: the Coxeter element is `-1`, `h = 2`, and every vector `≠ 0` is a regular eigenvector. -/
theorem rank_one {W : Subgroup (EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1))} {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) :
    (∀ x, c.1 x = -x) ∧ orderOf c = 2 ∧
    ∀ z : Fin 1 → ℂ, z ≠ 0 → cmat c.1 *ᵥ z = (-1 : ℂ) • z ∧ ∀ r ∈ W, NCCount.IsRefl r → cmat r *ᵥ z ≠ z := by
  obtain ⟨α, s, hs, rfl⟩ := NCL.cox_sys hc
  have h1 : (List.ofFn s).prod = s 0 := by simp
  rw [h1]
  have h2 : ∀ x : EuclideanSpace ℝ (Fin 1), (s 0).1 x = -x := fun x => by
    have h3 : x = α.repr x 0 • α 0 := by have := α.sum_repr x; simpa using this.symm
    rw [hs.apply, h3, inner_smul_right, real_inner_self_eq_norm_sq, hs.unit]
    module
  have hz : ∀ (g : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)) (z : Fin 1 → ℂ), z ≠ 0 → cmat g *ᵥ z = z → g = 1 := fun g z hz h => by
    have h0 : z 0 ≠ 0 := fun h0 => hz (funext fun i => by rw [Subsingleton.elim i 0, h0]; rfl)
    have h3 : cmat g 0 0 * z 0 = z 0 := by have := congrFun h 0; simpa [mulVec, dotProduct] using this
    have h4 : cmat g 0 0 = 1 := mul_right_cancel₀ h0 (by rw [h3, one_mul])
    have h5 : ∀ u : Fin 1 → ℂ, cmat g *ᵥ u = u := fun u => by
      funext i; rw [Subsingleton.elim i 0]; simp [mulVec, dotProduct, h4]
    refine LinearIsometryEquiv.ext fun x => WithLp.ofLp_injective 2 (NCL.cr_inj ?_)
    rw [← NCL.mat_ofLp, ← NCL.cmat_cr, h5]; rfl
  refine ⟨h2, ?_, fun z hz0 => ⟨?_, fun r hr h3 h4 => refl_ne_one (hz r z hz0 h4 ▸ h3)⟩⟩
  · refine orderOf_eq_prime (by rw [sq]; exact hs.sq 0) fun h3 => ?_
    have h4 := h2 (α 0)
    rw [h3] at h4
    have h5 : α 0 = -α 0 := h4
    have h6 : (2 : ℝ) • α 0 = 0 := by rw [two_smul]; nth_rewrite 1 [h5]; exact neg_add_cancel _
    exact α.ne_zero 0 ((smul_eq_zero.mp h6).resolve_left two_ne_zero)
  · rw [NCL.re_im z, mulVec_add, mulVec_smul, NCL.cmat_cr, NCL.cmat_cr, NCL.mat_mulVec, NCL.mat_mulVec, h2, h2]
    funext i; simp [cr]; ring

end StrongParking.TextRealGroups
