/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Strong.EverySystem
public import Library.Strong.FibreMarks

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Corollary 8.9 of "The Strong Parking Conjecture for reflection groups", with the properties of Theorem 8.8 for the same maps.

Objects. W is a finite irreducible subgroup of GL_n(C), not trivial, with the duality of degrees and codegrees d_i + d*_i = h (for a choice of basic invariants and basic fields). k = m + 1 with m >= 0, omega is a primitive root of unity of order kh, and c in W has an eigenvector with trivial stabilizer for the eigenvalue omega^(-k). N = kh and D = kh + 1 >= 2. A system is an equivariant map T whose coordinates are homogeneous of degree D and which has only the zero 0. A reduced system is a system T' for which the Jacobian determinant of T' - id is not 0 at each fixed point. V^T = {x : T(x) = x}. mult(T, v) is the dimension of the local ring at v of the equations T(x) = x.
A pair (w, j) with w in W and j a natural number acts on C^n by x -> omega^j w x (pmat) and on tuples by a -> w g^j(a) (pact), where g is the generator of the cyclic group. For a set S of pairs, V^S is the common fixed space of S in C^n (FixS). Linear coordinates (B, A) of a subspace E are matrices with A B = 1 and E = image of B; the restriction of T in these coordinates is y -> A T(B y) (resT).
A deformation map from T through T' is a map Phi from Park_c(k) to C^n such that there are a non-trivial filter of parameters t /= 0 that go to 0 and bijections f_t from Park_c(k) to V^(T_t), T_t = (1 - t) T + t T', that commute with W and carry g to the multiplication by omega, for all t in a set of the filter, and Phi(a) = lim f_t(a) for every a in Park_c(k). Paths and sequences to 0 are special cases.

pmat_mulVec and mem_FixS are the definitions.

LPark_stable. A reduced system T' exists (good_exists), and there is a bijection Psi from V^(T') to Park_c(k) that commutes with W and carries omega to g (parking_prim). V^(T') is stable under W and under omega. So Park_c(k) is stable under W and g.

Preparation. For t /= 0 near 0 the map T_t is a reduced system (line_red): the set of the reduced systems is open for the topology given by polynomials, T_1 = T' is in it, so only finitely many t on the line are excluded. A system T with omega^N = 1 commutes with each pair (sys_equiv): T(omega^j w x) = (omega^j)^(N+1) w T(x) = omega^j w T(x). So T maps V^S to V^S (sys_FixS). If Phi is a deformation map for W and g, the same bijections f_t commute with all pairs (to_pairs).

fibre_marks. Let v be in V^T and let all pairs of S fix v. For t near 0 the bijection f_t sends the tuples a that are fixed by S to the fixed points of T_t in V^S, and Phi(a) = v means that f_t(a) goes to v. So for t near 0 in the filter, the number of the tuples a with Phi(a) = v that are fixed by S is the number of the fixed points of T_t in V^S near v. In the coordinates of V^S these are the fixed points near A v of the restriction A T_t B, a system on V^S that is a small deformation of A T B with simple fixed points. The number of the simple solutions near a solution of multiplicity mu is mu (conservation of the number, marks_general). So the number is mult(A T B, A v).

deform_props. Phi maps into V^T and commutes with W and with omega, because these are closed conditions on the limits (limit_basic). For the empty set S, V^S = C^n with the coordinates B = A = 1 and A T B = T (resT_one), so fibre_marks says that the fibre over v has mult(T, v) elements. This number is positive for v in V^T, so Phi is onto V^T.

deform_exists. For t near 0, t /= 0, T_t is a reduced system, so there is an equivariant bijection f_t from Park_c(k) to V^(T_t) (parking_prim, inverted). The fixed points of T_t stay in one ball for t near 0, because T has only the zero 0. Take an ultrafilter of parameters t /= 0 that goes to 0. As the ball is compact, f_t(a) has a limit along the ultrafilter for each a. These limits define Phi.

fibre_iso (used for the last clause). Let c_1, c_2 satisfy the condition on c, let T_1, T_2 be reduced systems and Phi_1, Phi_2 deformation maps from T through them. Let G be the stabilizer of v in W x Z, where (w, j) acts by omega^j w; each element of G acts as a pair with a natural number j, because omega^N = 1. For one parameter t the bijection f_t embeds the fibre over v as a finite set Y of points of C^n on which G acts by linear maps. For each subgroup H of G the number of the points of Y that H fixes is mult(A T B, A v) for the space V^H, by fibre_marks, and it does not depend on the deformation. Two finite G-sets with the same number of fixed points for every subgroup are isomorphic (Burnside's theorem on marks). The isomorphism, read on the fibres, commutes with each pair that fixes v.

collision_printed. For a finite irreducible complex reflection group W with the degrees d, codegrees ds and d_i + ds_sigma(i) = h for a permutation sigma, the condition of duality holds (duality_iff_lists), and "an eigenvector on no mirror" is the same as "an eigenvector with trivial stabilizer" (regFor_iff_mirror). Then the four clauses are good_exists, deform_exists, deform_props with fibre_marks, and fibre_iso for c_1 = c_2 = c.

Difference from the print. The print speaks of a subgroup H of the stabilizer G_v in W x C_kh; here S is any set of pairs (w, j), j a natural number, that fix v, which includes the subgroups. V^S is given in all linear coordinates (B, A).

=== STATEMENTS
* pmat_mulVec : For W a subgroup of GL_n(C), a complex number omega, a pair g = (w, j) with w in W and j a natural number, and x in C^n: the matrix pmat(omega, g) applied to x is omega^j (w x).
  Reader verdict: FAITHFUL
* mem_FixS : For a set S of pairs (w, j) (w in W, j a natural number), a complex number omega and x in C^n: x is in the subspace FixS(S, omega) if and only if omega^j w x = x for every pair (w, j) in S.
  Reader verdict: FAITHFUL
* LPark_stable : Let W be a finite irreducible non-trivial subgroup of GL_n(C), h >= 1 with the duality d_i + d*_i = h (for some basic invariants and basic equivariant fields), m a natural number, omega a primitive root of unity of order (m+1) h, and let c in W have an eigenvector with trivial stabilizer for the eigenvalue (omega^(m+1))^(-1). Then every operation (the left multiplication by an element w of W on the coset, and the generator g) maps Park_c(m+1) (defined with reflection lengths) into itself.
  Reader verdict: FAITHFUL
* fibre_marks : Let W, h, m, omega, c be as in LPark_stable, let T be a system of degree (m+1) h + 1 (equivariant, homogeneous, only zero 0), T' a reduced system of this degree (the Jacobian determinant of T' - id is not 0 at each fixed point), and Phi a deformation map from T through T' (a limit, along a non-trivial filter of parameters t /= 0 that go to 0, of bijections from Park_c(m+1) to the fixed points of T + t (T' - T) that commute with W and carry g to omega). Let v be a point with T(v) = v, S a set of pairs (w, j) with omega^j w v = v for every pair in S, and (B, A) linear coordinates of FixS(S, omega) (B an n x d matrix, A a d x n matrix, A B = 1, FixS = image of B). Then the number of the a in Park_c(m+1) with Phi(a) = v and w g^j(a) = a for all (w, j) in S is the multiplicity of A v as a fixed point of the map y -> A T(B y) of C^d.
  Reader verdict: FAITHFUL
* deform_props : With W, h, m, omega, c, T, T', Phi as in fibre_marks: Phi maps Park_c(m+1) into the set of the fixed points of T and is onto this set; Phi(w a) = w Phi(a) for all w in W and a in Park_c(m+1); Phi(g a) = omega Phi(a) for all a in Park_c(m+1); and for each fixed point v of T the number of the a in Park_c(m+1) with Phi(a) = v is mult(T, v).
  Reader verdict: FAITHFUL
* deform_exists : With W, h, m, omega, c as in LPark_stable, for every system T and every reduced system T' of degree (m+1) h + 1 there is a deformation map Phi from T through T'.
  Reader verdict: FAITHFUL
* collision_printed : Let W be a finite irreducible non-trivial subgroup of GL_n(C) generated by complex reflections, h > 0, d a list of its degrees and ds a list of its codegrees with d_i + ds_sigma(i) = h for all i for some permutation sigma, m a natural number, omega a primitive root of unity of order (m+1) h, and let c in W have an eigenvector that no reflection of W fixes, for the eigenvalue (omega^(m+1))^(-1). Let T be a system of degree (m+1) h + 1. Then: (1) a reduced system T' of this degree exists; (2) for every reduced system T' there is a deformation map from T through T'; (3) for every reduced T' and every deformation map Phi from T through T', Phi maps Park_c(m+1) onto the fixed points of T, commutes with W, satisfies Phi(g a) = omega Phi(a), and has exactly mult(T, v) elements in the fibre over each fixed point v; and for each fixed point v, each set S of pairs (w, j) with omega^j w v = v, each r and all linear coordinates (B, A) of FixS(S, omega) with r coordinates, the number of the a in the fibre over v with w g^j(a) = a for all (w, j) in S is the multiplicity of A v as a fixed point of y -> A T(B y); (4) for all reduced T_1, T_2, all deformation maps Phi_1 from T through T_1 and Phi_2 from T through T_2 (for the same c), and every fixed point v of T, there is a bijection e from the fibre of Phi_1 over v to the fibre of Phi_2 over v with e(w g^j(a)) = w g^j(e(a)) for every pair (w, j) with omega^j w v = v and every a in the fibre of Phi_1.
  Reader verdict: FAITHFUL
-/

/-! # The fibres of the maps from the parking functions to the fixed points of a system

-/

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

open scoped Topology

namespace PLF1

open PARKDEGEN ComplexParking

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

/-- the action of the pair `(w, j)` on the parking functions: `w g^j` -/
def pact (c : W) (m : ℕ) (g : W × ℕ) (a : Set W × (Fin (m + 2) → W)) : Set W × (Fin (m + 2) → W) := Ract g.1 ((Rgen c)^[g.2] a)

/-- the action of the pair `(w, j)` on `V`: `ω^j w` -/
noncomputable def pmat (ω : ℂ) (g : W × ℕ) : Matrix (Fin n) (Fin n) ℂ := ω ^ g.2 • mat g.1

theorem pmat_mulVec (ω : ℂ) (g : W × ℕ) (x : Fin n → ℂ) : pmat ω g *ᵥ x = ω ^ g.2 • (mat g.1 *ᵥ x) := by rw [pmat, smul_mulVec]

/-- the common fixed space `V^S` of a set `S` of pairs `(w, j)` -/
noncomputable def FixS (S : Set (W × ℕ)) (ω : ℂ) : Submodule ℂ (Fin n → ℂ) where
  carrier := {x | ∀ g ∈ S, pmat ω g *ᵥ x = x}
  add_mem' := fun ha hb g hg => by rw [mulVec_add, ha g hg, hb g hg]
  zero_mem' := fun g _ => by rw [mulVec_zero]
  smul_mem' := fun c x hx g hg => by rw [mulVec_smul, hx g hg]

theorem mem_FixS {S : Set (W × ℕ)} {ω : ℂ} {x : Fin n → ℂ} : x ∈ FixS S ω ↔ ∀ g ∈ S, pmat ω g *ᵥ x = x := Iff.rfl

/-- a map with the properties of the deformation map of Theorem 8.8: `Φ` is the limit for `t → 0` of bijections `f_t` from `Park_c(k)`, `k = m + 1`, to the fixed points of `(1 - t) T + t T'`
that commute with `W` and carry the generator `g` to the multiplication by `ω` -/
def IsDeformMap (c : W) (m : ℕ) (ω : ℂ) (T T' : Fin n → MvPolynomial (Fin n) ℂ) (Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ) : Prop :=
  IsLimitMap (LPark c (m + 1)) (ops c m) (lin ω) T T' Φ

section

variable {h : ℕ} {m : ℕ} {ω : ℂ} {c : W} {T T' : Fin n → MvPolynomial (Fin n) ℂ} {Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ}

theorem LPark_stable (hW : IsFinIrr W) (hh : 1 ≤ h) (hD : IsDuality W h) (hω : IsPrimitiveRoot ω ((m + 1) * h)) (hc : IsRegFor W c (ω ^ (m + 1))⁻¹) :
    ∀ k, ∀ a ∈ LPark c (m + 1), ops c m k a ∈ LPark c (m + 1) := by
  obtain ⟨T', hT'⟩ := good_exists hW hh hD m hω hc
  obtain ⟨Ψ, e1, e2, e3⟩ := parking_prim hW hh hD m hω hc hT'
  intro k a ha
  obtain ⟨x, hx, rfl⟩ := e1.2.2 ha
  cases k with
  | none => change Rgen c (Ψ x) ∈ _; rw [← (e3 x hx).2]; exact e1.1 (e3 x hx).1
  | some w => change Ract w (Ψ x) ∈ _; rw [← (e2 w x hx).2]; exact e1.1 (e2 w x hx).1

/-- the operations for the pairs `(w, j)` in place of the generators -/
theorem to_pairs (hst : ∀ k, ∀ a ∈ LPark c (m + 1), ops c m k a ∈ LPark c (m + 1)) :
    (∀ g, ∀ a ∈ LPark c (m + 1), pact c m g a ∈ LPark c (m + 1)) ∧
    (IsDeformMap c m ω T T' Φ → IsLimitMap (LPark c (m + 1)) (pact c m) (pmat ω) T T' Φ) := by
  have h1 : ∀ j : ℕ, ∀ a ∈ LPark c (m + 1), (Rgen c)^[j] a ∈ LPark c (m + 1) := fun j => by
    induction j with
    | zero => intro a ha; exact ha
    | succ j ih => intro a ha; rw [Function.iterate_succ_apply']; exact hst none _ (ih a ha)
  refine ⟨fun g a ha => hst (some g.1) _ (h1 _ a ha), ?_⟩
  rintro ⟨L, f, hL, hL0, hf, hlim⟩
  refine ⟨L, f, hL, hL0, hf.mono fun t ht => ⟨ht.1, fun g a ha => ?_⟩, hlim⟩
  have h2 : ∀ j : ℕ, f t ((Rgen c)^[j] a) = ω ^ j • f t a := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      have e := ht.2 none _ (h1 j a ha)
      rw [Function.iterate_succ_apply', pow_succ', mul_smul, ← ih]
      simpa [ops, lin, smul_mulVec, one_mulVec] using e
  have e := ht.2 (some g.1) _ (h1 g.2 a ha)
  rw [pmat_mulVec, ← mulVec_smul, ← h2]; exact e

theorem sys_equiv {N : ℕ} (hω : ω ^ N = 1) (hT : IsSystem W (N + 1) T) (g : W × ℕ) (x : Fin n → ℂ) :
    (fun s => eval (pmat ω g *ᵥ x) (T s)) = pmat ω g *ᵥ fun s => eval x (T s) := by
  rw [pmat_mulVec, pmat_mulVec]
  funext s
  rw [NCL.Dat.hom_eval (hT.1.1 s), Pi.smul_apply, smul_eq_mul]
  have h1 : (ω ^ g.2) ^ (N + 1) = ω ^ g.2 := by rw [← pow_mul, mul_comm, pow_mul, pow_succ, hω, one_mul]
  rw [h1]; congr 1
  exact congrFun (hT.1.2 g.1 x) s

theorem sys_FixS {N : ℕ} (hω : ω ^ N = 1) (hT : IsSystem W (N + 1) T) (S : Set (W × ℕ)) : ∀ x ∈ FixS S ω, (fun j => eval x (T j)) ∈ FixS S ω := fun x hx g hg => by
  rw [← sys_equiv hω hT, hx g hg]

theorem good_sys {D : ℕ} (h : IsGoodMap W D T) : IsSystem W D T := ⟨⟨h.hom, h.equiv⟩, h.zero⟩

/-- near `t = 0`, `t ≠ 0`, the maps of the deformation are reduced systems -/
theorem line_red {D : ℕ} (hD : 2 ≤ D) (hT : IsSystem W D T) (hT' : IsGoodMap W D T') :
    ∀ᶠ t : ℂ in 𝓝[≠] 0, IsGoodMap W D (T + t • (T' - T)) := by
  have hopen := line_open (redSys_open (W := W) hD) (v := (⟨T, hT.1⟩ : EqMaps W D)) (w := (⟨T', hT'.hom, hT'.equiv⟩ : EqMaps W D) - ⟨T, hT.1⟩)
    (by rw [add_sub_cancel]; exact (mem_redSys _).mpr hT')
  exact hopen.mono fun t ht => (mem_redSys _).mp ht

/-- **THE MARKS OF THE COLLISION FIBRES.** `|(Φ⁻¹(v))^S| = mult_v(T restricted to V^S)` for each deformation map `Φ`, each fixed point `v` of `T` and each set `S` of elements of `W × C_kh` that fix `v`. -/
theorem fibre_marks (hW : IsFinIrr W) (hh : 1 ≤ h) (hD : IsDuality W h) (hω : IsPrimitiveRoot ω ((m + 1) * h)) (hc : IsRegFor W c (ω ^ (m + 1))⁻¹)
    (hT : IsSystem W ((m + 1) * h + 1) T) (hT' : IsGoodMap W ((m + 1) * h + 1) T') (hΦ : IsDeformMap c m ω T T' Φ) {v : Fin n → ℂ} (hv : v ∈ VT T)
    (S : Set (W × ℕ)) (hS : ∀ g ∈ S, pmat ω g *ᵥ v = v) {d : ℕ} {B : Matrix (Fin n) (Fin d) ℂ} {A : Matrix (Fin d) (Fin n) ℂ} (hBA : IsCoord (FixS S ω) B A) :
    {a | a ∈ LPark c (m + 1) ∧ Φ a = v ∧ ∀ g ∈ S, pact c m g a = a}.ncard = mult (resT B A T) (A *ᵥ v) := by
  obtain ⟨h1, h2⟩ := to_pairs (ω := ω) (T := T) (T' := T') (Φ := Φ) (LPark_stable hW hh hD hω hc)
  have hD2 := deg_two hh m
  exact marks_general hD2 hT.1.1 hT'.hom hT.2 h1 ((line_red hD2 hT hT').mono fun t ht => ⟨ht.zero, ht.simple⟩) (h2 hΦ) S (fun x => mem_FixS)
    (sys_FixS hω.pow_eq_one hT S) (sys_FixS hω.pow_eq_one (good_sys hT') S) hBA hv hS

theorem resT_one : resT (1 : Matrix (Fin n) (Fin n) ℂ) 1 T = T := by
  classical
  funext i
  have e : (fun k => ∑ l, C ((1 : Matrix (Fin n) (Fin n) ℂ) k l) * (X l : MvPolynomial (Fin n) ℂ)) = X := by
    funext k; simp [Matrix.one_apply]
  unfold resT
  rw [e]
  simp [Matrix.one_apply]

/-- each deformation map has the properties of Theorem 8.8 -/
theorem deform_props (hW : IsFinIrr W) (hh : 1 ≤ h) (hD : IsDuality W h) (hω : IsPrimitiveRoot ω ((m + 1) * h)) (hc : IsRegFor W c (ω ^ (m + 1))⁻¹)
    (hT : IsSystem W ((m + 1) * h + 1) T) (hT' : IsGoodMap W ((m + 1) * h + 1) T') (hΦ : IsDeformMap c m ω T T' Φ) :
    Set.MapsTo Φ (LPark c (m + 1)) (VT T) ∧ Set.SurjOn Φ (LPark c (m + 1)) (VT T) ∧
      (∀ w : W, ∀ a ∈ LPark c (m + 1), Φ (Ract w a) = mat w *ᵥ Φ a) ∧ (∀ a ∈ LPark c (m + 1), Φ (Rgen c a) = ω • Φ a) ∧
      ∀ v ∈ VT T, {a | a ∈ LPark c (m + 1) ∧ Φ a = v}.ncard = mult T v := by
  obtain ⟨h1, h2⟩ := limit_basic (LPark_stable hW hh hD hω hc) hΦ
  have hBA : IsCoord (FixS (∅ : Set (W × ℕ)) ω) (1 : Matrix (Fin n) (Fin n) ℂ) 1 :=
    ⟨by rw [one_mul], fun x => ⟨fun _ => ⟨x, one_mulVec x⟩, fun _ g hg => absurd hg (Set.notMem_empty g)⟩⟩
  have h3 : ∀ v ∈ VT T, {a | a ∈ LPark c (m + 1) ∧ Φ a = v}.ncard = mult T v := fun v hv => by
    have := fibre_marks hW hh hD hω hc hT hT' hΦ hv ∅ (fun g hg => absurd hg (Set.notMem_empty g)) hBA
    rw [resT_one, one_mulVec] at this
    rw [← this]; congr 1; ext a; simp
  refine ⟨h1, fun v hv => ?_, fun w a ha => h2 (some w) a ha, fun a ha => by simpa [lin, ops, smul_mulVec, one_mulVec] using h2 none a ha, h3⟩
  have := (quot_finrank (deg_two hh m) hT.1.1 hT.2).1
  have h4 := mult_pos hv
  rw [← h3 v hv] at h4
  obtain ⟨a, ha, h5⟩ := Set.nonempty_of_ncard_ne_zero h4.ne'
  exact ⟨a, ha, h5⟩

/-- for each system `T` and each reduced system `T'` there is a deformation map -/
theorem deform_exists (hW : IsFinIrr W) (hh : 1 ≤ h) (hD : IsDuality W h) (hω : IsPrimitiveRoot ω ((m + 1) * h)) (hc : IsRegFor W c (ω ^ (m + 1))⁻¹)
    (hT : IsSystem W ((m + 1) * h + 1) T) (hT' : IsGoodMap W ((m + 1) * h + 1) T') : ∃ Φ, IsDeformMap c m ω T T' Φ := by
  classical
  have hD2 := deg_two hh m
  have hgood : ∀ᶠ t : ℂ in 𝓝[≠] 0, ∃ f : Set W × (Fin (m + 2) → W) → Fin n → ℂ, Set.BijOn f (LPark c (m + 1)) (VT (T + t • (T' - T))) ∧
      ∀ k, ∀ a ∈ LPark c (m + 1), f (ops c m k a) = lin ω k *ᵥ f a := (line_red hD2 hT hT').mono fun t ht => by
    obtain ⟨Ψ, e1, e2, e3⟩ := parking_prim hW hh hD m hω hc ht
    obtain ⟨f1, f2⟩ := inv_equivariant e1 (fun k x => lin ω k *ᵥ x) (ops c m) (fun k x hx => by
      cases k with
      | none => simpa [lin, ops, smul_mulVec, one_mulVec] using e3 x hx
      | some w => exact e2 w x hx)
    exact ⟨_, f1, fun k a ha => (f2 k a ha).2⟩
  let U : Ultrafilter ℂ := Ultrafilter.of (𝓝[≠] (0 : ℂ))
  have hU1 : (U : Filter ℂ) ≤ 𝓝[≠] 0 := Ultrafilter.of_le _
  have hU0 : (U : Filter ℂ) ≤ 𝓝 0 := hU1.trans nhdsWithin_le_nhds
  obtain ⟨f, hf⟩ : ∃ f : ℂ → Set W × (Fin (m + 2) → W) → Fin n → ℂ, ∀ᶠ t in (U : Filter ℂ), Set.BijOn (f t) (LPark c (m + 1)) (VT (T + t • (T' - T))) ∧
      ∀ k, ∀ a ∈ LPark c (m + 1), f t (ops c m k a) = lin ω k *ᵥ f t a := (hgood.filter_mono hU1).choice
  obtain ⟨R, hR⟩ := bounded hD2 hT.1.1 hT'.hom hT.2
  have hlim : ∀ a, ∃ z : Fin n → ℂ, a ∈ LPark c (m + 1) → Filter.Tendsto (fun t => f t a) U (𝓝 z) := fun a => by
    by_cases ha : a ∈ LPark c (m + 1)
    · have h1 : ∀ᶠ t in (U : Filter ℂ), f t a ∈ Metric.closedBall (0 : Fin n → ℂ) R := (hf.and (hR.filter_mono hU0)).mono fun t ht => by
        rw [mem_closedBall_zero_iff]
        exact ht.2 _ fun i => by rw [← eval_line]; exact ht.1.1.1 ha i
      obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0 : Fin n → ℂ) R).ultrafilter_le_nhds (U.map fun t => f t a) (Filter.le_principal_iff.mpr h1)
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose Φ hΦ using hlim
  exact ⟨Φ, U, f, inferInstance, hU1, hf, hΦ⟩

end

/-- **THE COLLISION FIBRE IS INTRINSIC.** For one system `T` and one fixed point `v` let `Φ₁`, `Φ₂` be two deformation maps: other reduced systems `T₁`, `T₂`, other limits, other labellings, and also other
elements `c₁`, `c₂` with a regular eigenvector for `ω^(-k)`. Then there is a bijection `Φ₁⁻¹(v) → Φ₂⁻¹(v)` that commutes with each element of `W × C_kh` that fixes `v`. -/
theorem fibre_iso (hW : IsFinIrr W) {h : ℕ} (hh : 1 ≤ h) (hD : IsDuality W h) {m : ℕ} {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * h)) {c₁ c₂ : W}
    (hc₁ : IsRegFor W c₁ (ω ^ (m + 1))⁻¹) (hc₂ : IsRegFor W c₂ (ω ^ (m + 1))⁻¹) {T T₁ T₂ : Fin n → MvPolynomial (Fin n) ℂ}
    (hT : IsSystem W ((m + 1) * h + 1) T) (hT₁ : IsGoodMap W ((m + 1) * h + 1) T₁) (hT₂ : IsGoodMap W ((m + 1) * h + 1) T₂)
    {Φ₁ Φ₂ : Set W × (Fin (m + 2) → W) → Fin n → ℂ} (hΦ₁ : IsDeformMap c₁ m ω T T₁ Φ₁) (hΦ₂ : IsDeformMap c₂ m ω T T₂ Φ₂) {v : Fin n → ℂ} (hv : v ∈ VT T) :
    ∃ e : Set W × (Fin (m + 2) → W) → Set W × (Fin (m + 2) → W), Set.BijOn e {a | a ∈ LPark c₁ (m + 1) ∧ Φ₁ a = v} {a | a ∈ LPark c₂ (m + 1) ∧ Φ₂ a = v} ∧
      ∀ g : W × ℕ, pmat ω g *ᵥ v = v → ∀ a, a ∈ LPark c₁ (m + 1) → Φ₁ a = v → e (pact c₁ m g a) = pact c₂ m g (e a) := by
  classical
  have hN : (m + 1) * h ≠ 0 := by positivity
  have hω0 : ω ≠ 0 := hω.ne_zero hN
  have hD2 := deg_two hh m
  let _ := gact (W := W) ω hω0
  have sm : ∀ (g : W × Multiplicative ℤ) (x : Fin n → ℂ), g • x = ω ^ (Multiplicative.toAdd g.2) • (mat g.1 *ᵥ x) := fun _ _ => rfl
  let G : Subgroup (W × Multiplicative ℤ) := MulAction.stabilizer (W × Multiplicative ℤ) v
  -- each element of the group acts as a pair `(w, j)` with `j` in `ℕ`
  have nat : ∀ g : W × Multiplicative ℤ, ∃ j : ℕ, ∀ x : Fin n → ℂ, g • x = pmat ω (g.1, j) *ᵥ x := fun g => by
    refine ⟨(Multiplicative.toAdd g.2 % (((m + 1) * h : ℕ) : ℤ)).toNat, fun x => ?_⟩
    rw [sm, pmat_mulVec]
    congr 1
    have h1 : (((m + 1) * h : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hN
    change _ = ω ^ (Multiplicative.toAdd g.2 % (((m + 1) * h : ℕ) : ℤ)).toNat
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ h1)]
    conv_lhs => rw [← Int.emod_add_mul_ediv (Multiplicative.toAdd g.2) (((m + 1) * h : ℕ) : ℤ)]
    rw [zpow_add₀ hω0, _root_.zpow_mul, zpow_natCast, hω.pow_eq_one, _root_.one_zpow, mul_one]
  choose nj hnj using nat
  -- the picture of a fibre in the fixed points of one `T_t`
  have pic : ∀ {c : W} {T' : Fin n → MvPolynomial (Fin n) ℂ} {Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ}, IsRegFor W c (ω ^ (m + 1))⁻¹ → IsGoodMap W ((m + 1) * h + 1) T' → IsDeformMap c m ω T T' Φ →
      ∃ (p : Set W × (Fin (m + 2) → W) → Fin n → ℂ) (Y : Finset (Fin n → ℂ)), Set.BijOn p {a | a ∈ LPark c (m + 1) ∧ Φ a = v} Y ∧
        (∀ g : W × ℕ, pmat ω g *ᵥ v = v → ∀ a ∈ {a | a ∈ LPark c (m + 1) ∧ Φ a = v}, pact c m g a ∈ {a | a ∈ LPark c (m + 1) ∧ Φ a = v} ∧ p (pact c m g a) = pmat ω g *ᵥ p a) ∧
        ∀ S : Set (W × ℕ), {y | y ∈ Y ∧ ∀ g ∈ S, pmat ω g *ᵥ v = v ∧ pmat ω g *ᵥ y = y}.ncard = {a | a ∈ LPark c (m + 1) ∧ Φ a = v ∧ ∀ g ∈ S, pmat ω g *ᵥ v = v ∧ pact c m g a = a}.ncard := by
    intro c T' Φ hc hT' hΦ
    obtain ⟨q1, q2⟩ := to_pairs (ω := ω) (T := T) (T' := T') (Φ := Φ) (LPark_stable hW hh hD hω hc)
    have hΦ' := q2 hΦ
    obtain ⟨b1, b2⟩ := limit_basic q1 hΦ'
    obtain ⟨L, f, hL, hL0, hf, hlim⟩ := hΦ'
    obtain ⟨t, ⟨h1, h2⟩, h3⟩ := (hf.and ((line_red hD2 hT hT').filter_mono hL0)).exists
    have hsub : {a | a ∈ LPark c (m + 1) ∧ Φ a = v} ⊆ LPark c (m + 1) := fun a ha => ha.1
    have hfin : (f t '' {a | a ∈ LPark c (m + 1) ∧ Φ a = v}).Finite := (VT_finite hD2 h3.hom h3.zero).subset (by rintro _ ⟨a, ha, rfl⟩; exact h1.1 ha.1)
    have hinj : Set.InjOn (f t) {a | a ∈ LPark c (m + 1) ∧ Φ a = v} := h1.2.1.mono hsub
    refine ⟨f t, hfin.toFinset, ?_, fun g hg a ha => ⟨⟨q1 g a ha.1, by rw [b2 g a ha.1, ha.2, hg]⟩, h2 g a ha.1⟩, fun S => ?_⟩
    · rw [Set.Finite.coe_toFinset]; exact hinj.bijOn_image
    · have hs2 : {a | a ∈ LPark c (m + 1) ∧ Φ a = v ∧ ∀ g ∈ S, pmat ω g *ᵥ v = v ∧ pact c m g a = a} ⊆ {a | a ∈ LPark c (m + 1) ∧ Φ a = v} := fun a ha => ⟨ha.1, ha.2.1⟩
      have hinj2 := hinj.mono hs2
      rw [← hinj2.ncard_image]
      congr 1; ext y
      simp only [Set.mem_ofPred_eq, Set.Finite.mem_toFinset, Set.mem_image]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, h5⟩
        exact ⟨a, ⟨ha.1, ha.2, fun g hg => ⟨(h5 g hg).1, h1.2.1 (q1 g a ha.1) ha.1 (by rw [h2 g a ha.1, (h5 g hg).2])⟩⟩, rfl⟩
      · rintro ⟨a, ⟨ha, ha2, h5⟩, rfl⟩
        exact ⟨⟨a, ⟨ha, ha2⟩, rfl⟩, fun g hg => ⟨(h5 g hg).1, by rw [← h2 g a ha, (h5 g hg).2]⟩⟩
  obtain ⟨p₁, Y₁, hp₁, he₁, hm₁⟩ := pic hc₁ hT₁ hΦ₁
  obtain ⟨p₂, Y₂, hp₂, he₂, hm₂⟩ := pic hc₂ hT₂ hΦ₂
  have stab : ∀ {c : W} {Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ} {p : Set W × (Fin (m + 2) → W) → Fin n → ℂ} {Y : Finset (Fin n → ℂ)},
      Set.BijOn p {a | a ∈ LPark c (m + 1) ∧ Φ a = v} Y →
      (∀ g : W × ℕ, pmat ω g *ᵥ v = v → ∀ a ∈ {a | a ∈ LPark c (m + 1) ∧ Φ a = v}, pact c m g a ∈ {a | a ∈ LPark c (m + 1) ∧ Φ a = v} ∧ p (pact c m g a) = pmat ω g *ᵥ p a) →
      ∀ g : G, ∀ y ∈ Y, g • y ∈ Y := by
    intro c Φ p Y hp he g y hy
    obtain ⟨a, ha, rfl⟩ := hp.2.2 hy
    have hg : pmat ω (g.1.1, nj g.1) *ᵥ v = v := by rw [← hnj]; exact g.2
    change g.1 • p a ∈ Y
    rw [hnj, ← (he _ hg a ha).2]
    exact hp.1 (he _ hg a ha).1
  have marks : ∀ H : Subgroup G, Set.ncard {y | y ∈ Y₁ ∧ ∀ g ∈ H, g • y = y} = Set.ncard {y | y ∈ Y₂ ∧ ∀ g ∈ H, g • y = y} := by
    intro H
    let S : Set (W × ℕ) := {g | ∃ g' ∈ H, g = (g'.1.1, nj g'.1)}
    have hS : ∀ g ∈ S, pmat ω g *ᵥ v = v := by rintro _ ⟨g, -, rfl⟩; rw [← hnj]; exact g.2
    have e : ∀ Y : Finset (Fin n → ℂ), {y | y ∈ Y ∧ ∀ g ∈ H, g • y = y} = {y | y ∈ Y ∧ ∀ g ∈ S, pmat ω g *ᵥ v = v ∧ pmat ω g *ᵥ y = y} := fun Y => by
      ext y
      refine and_congr_right fun _ => ⟨?_, fun h1 g hg => ?_⟩
      · rintro h1 _ ⟨g, hg, rfl⟩; exact ⟨hS _ ⟨g, hg, rfl⟩, by rw [← hnj]; exact h1 g hg⟩
      · change g.1 • y = y; rw [hnj]; exact (h1 _ ⟨g, hg, rfl⟩).2
    have e' : ∀ (c : W) (Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ), {a | a ∈ LPark c (m + 1) ∧ Φ a = v ∧ ∀ g ∈ S, pmat ω g *ᵥ v = v ∧ pact c m g a = a} =
        {a | a ∈ LPark c (m + 1) ∧ Φ a = v ∧ ∀ g ∈ S, pact c m g a = a} := fun c Φ => by
      ext a
      exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun g hg => and_iff_right (hS g hg)
    obtain ⟨d, B, A, hBA⟩ := exists_coord (FixS S ω)
    rw [e, e, hm₁, hm₂, e', e', fibre_marks hW hh hD hω hc₁ hT hT₁ hΦ₁ hv S hS hBA, fibre_marks hW hh hD hω hc₂ hT hT₂ hΦ₂ hv S hS hBA]
  obtain ⟨f, f1, f2⟩ := Marks.marks (G := G) _ Y₁ Y₂ rfl (stab hp₁ he₁) (stab hp₂ he₂) marks
  let F₂ := {a | a ∈ LPark c₂ (m + 1) ∧ Φ₂ a = v}
  have : Nonempty (Set W × (Fin (m + 2) → W)) := ⟨(∅, fun _ => 1)⟩
  have r1 : ∀ x ∈ F₂, Function.invFunOn p₂ F₂ (p₂ x) = x := fun x hx => hp₂.2.1.leftInvOn_invFunOn hx
  have r2 : Set.BijOn (Function.invFunOn p₂ F₂) Y₂ F₂ := by
    refine ⟨?_, ?_, fun x hx => ⟨p₂ x, hp₂.1 hx, r1 x hx⟩⟩
    · intro b hb; obtain ⟨x, hx, rfl⟩ := hp₂.2.2 hb; rw [r1 x hx]; exact hx
    · intro b hb b' hb' e
      obtain ⟨x, hx, rfl⟩ := hp₂.2.2 hb; obtain ⟨x', hx', rfl⟩ := hp₂.2.2 hb'
      rw [r1 x hx, r1 x' hx'] at e; rw [e]
  refine ⟨fun a => Function.invFunOn p₂ F₂ (f (p₁ a)), r2.comp (f1.comp hp₁), fun g hg a ha hav => ?_⟩
  obtain ⟨x, hx, hx2⟩ := hp₂.2.2 (f1.1 (hp₁.1 (show a ∈ {a | a ∈ LPark c₁ (m + 1) ∧ Φ₁ a = v} from ⟨ha, hav⟩)))
  let g' : W × Multiplicative ℤ := (g.1, Multiplicative.ofAdd (g.2 : ℤ))
  have hg' : ∀ x : Fin n → ℂ, g' • x = pmat ω g *ᵥ x := fun x => by rw [sm, pmat_mulVec]; exact congrArg (· • _) (zpow_natCast ω g.2)
  have hgG : g' ∈ G := by change g' • v = v; rw [hg', hg]
  have h3 := f2 ⟨g', hgG⟩ (p₁ a) (hp₁.1 ⟨ha, hav⟩)
  change f (g' • p₁ a) = g' • f (p₁ a) at h3
  rw [hg', hg', ← hx2] at h3
  change Function.invFunOn p₂ F₂ (f (p₁ (pact c₁ m g a))) = pact c₂ m g (Function.invFunOn p₂ F₂ (f (p₁ a)))
  rw [(he₁ g hg a ⟨ha, hav⟩).2, h3, ← hx2, r1 x hx, ← (he₂ g hg x hx).2, r1 _ (he₂ g hg x hx).1]

/-! ## The statement in the words of the paper -/
/-- **LOCAL REFINEMENT OF THEOREM 7.7** (`strong:thm:every`), for the groups of the paper: a finite irreducible complex reflection group `W ≠ 1` with the degrees `d`, the codegrees `ds` and
`d_i + d*_σ(i) = h`, `k = m + 1`, `ω` a primitive root of unity of order `k h`, `c` with an eigenvector of the eigenvalue `ω^(-k)` on no mirror. For every system `T` of degree `k h + 1`:
(1) a reduced system `T'` exists; (2) for each reduced system `T'` there is a deformation map from `T` through `T'`; (3) each deformation map has the properties of Theorem 8.8;
(4) `|(Φ⁻¹(v))^S| = mult_v(T | V^S)` for each deformation map, each fixed point `v` and each set `S` of elements of `W × C_kh` that fix `v`, in all linear coordinates of `V^S`;
(5) for two deformation maps there is a bijection of the fibres over `v` that commutes with the stabilizer of `v`. -/
theorem collision_printed (hW : IsCRG W) {h : ℕ} (hh : 0 < h) {d ds : Fin n → ℕ} (hd : IsDegrees W d) (hds : IsCodegrees W ds) (hD : ∃ σ : Equiv.Perm (Fin n), ∀ i, d i + ds (σ i) = h)
    (m : ℕ) {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * h)) {c : W}
    (hc : ∃ v : Fin n → ℂ, (∀ r : W, IsRefl r → mat r *ᵥ v ≠ v) ∧ mat c *ᵥ v = (ω ^ (m + 1))⁻¹ • v) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : IsSystem W ((m + 1) * h + 1) T) :
    (∃ T', IsGoodMap W ((m + 1) * h + 1) T') ∧
    (∀ T', IsGoodMap W ((m + 1) * h + 1) T' → ∃ Φ, IsDeformMap c m ω T T' Φ) ∧
    (∀ T' Φ, IsGoodMap W ((m + 1) * h + 1) T' → IsDeformMap c m ω T T' Φ →
      (Set.MapsTo Φ (LPark c (m + 1)) (VT T) ∧ Set.SurjOn Φ (LPark c (m + 1)) (VT T) ∧
        (∀ w : W, ∀ a ∈ LPark c (m + 1), Φ (Ract w a) = mat w *ᵥ Φ a) ∧ (∀ a ∈ LPark c (m + 1), Φ (Rgen c a) = ω • Φ a) ∧
        ∀ v ∈ VT T, {a | a ∈ LPark c (m + 1) ∧ Φ a = v}.ncard = mult T v) ∧
      ∀ v ∈ VT T, ∀ S : Set (W × ℕ), (∀ g ∈ S, pmat ω g *ᵥ v = v) →
        ∀ (r : ℕ) (B : Matrix (Fin n) (Fin r) ℂ) (A : Matrix (Fin r) (Fin n) ℂ), IsCoord (FixS S ω) B A →
          {a | a ∈ LPark c (m + 1) ∧ Φ a = v ∧ ∀ g ∈ S, pact c m g a = a}.ncard = mult (resT B A T) (A *ᵥ v)) ∧
    (∀ T₁ T₂ Φ₁ Φ₂, IsGoodMap W ((m + 1) * h + 1) T₁ → IsGoodMap W ((m + 1) * h + 1) T₂ → IsDeformMap c m ω T T₁ Φ₁ → IsDeformMap c m ω T T₂ Φ₂ → ∀ v ∈ VT T,
      ∃ e : Set W × (Fin (m + 2) → W) → Set W × (Fin (m + 2) → W), Set.BijOn e {a | a ∈ LPark c (m + 1) ∧ Φ₁ a = v} {a | a ∈ LPark c (m + 1) ∧ Φ₂ a = v} ∧
        ∀ g : W × ℕ, pmat ω g *ᵥ v = v → ∀ a, a ∈ LPark c (m + 1) → Φ₁ a = v → e (pact c m g a) = pact c m g (e a)) := by
  obtain ⟨f, d', θ, ds', hf, hθ⟩ := ComplexParking.exists_basic hW.toIsFinIrr hW.gen
  have hD' := (ComplexParking.duality_iff_lists hW hd hds).mpr hD
  have hc' := (ComplexParking.regFor_iff_mirror hW.finite ⟨f, d', θ, ds', hf, hθ⟩ c _).mpr hc
  have hW' := hW.toIsFinIrr
  exact ⟨good_exists hW' hh hD' m hω hc', fun T' hT' => deform_exists hW' hh hD' hω hc' hT hT',
    fun T' Φ hT' hΦ => ⟨deform_props hW' hh hD' hω hc' hT hT' hΦ, fun v hv S hS r B A hBA => fibre_marks hW' hh hD' hω hc' hT hT' hΦ hv S hS hBA⟩,
    fun T₁ T₂ Φ₁ Φ₂ h1 h2 h3 h4 v hv => fibre_iso hW' hh hD' hω hc' hc' hT h1 h2 h3 h4 hv⟩

end PLF1
