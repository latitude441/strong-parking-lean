/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Strong.EverySystem

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof. The file is used in the proof of Corollary 8.9 of "The Strong Parking Conjecture for reflection groups".

Objects. T and T' are n-tuples of polynomials on C^n, homogeneous of degree D, regarded as maps from C^n to C^n. V^T is the set of fixed points of T. T_t = T + t (T' - T). For a subspace E, IsCoord E B A says that A B = 1 and that E is the set of all vectors B y with y in C^d; so y -> B y is a linear bijection from C^d onto E and A is its inverse on E. resT B A T is the map y -> A T(B y) in these coordinates. mult(Q)(z) is the dimension over C of the localization at z of the ring C[y] modulo the ideal of the polynomials Q_i(y) - y_i. P is a set, op_k are maps, M_k are matrices. IsLimitMap P op M T T' Phi says: there is a filter that is not trivial and is finer than the punctured neighbourhoods of 0, and there are maps f_t such that, for t in a member of the filter, f_t is a bijection from P onto the fixed points of T_t with f_t(op_k a) = M_k f_t(a), and f_t(a) -> Phi(a) for each a in P.

Coordinates. A (B y) = (A B) y = y (IsCoord.AB). B y is in E by definition (IsCoord.mem). By IsCoord.AB the map y -> B y is injective, and its image is E, so dim E = d (IsCoord.dim). For any subspace E take the columns of B to be a basis of E and let A be a left inverse of the inclusion followed by the coordinates in this basis (exists_coord). eval_line is the evaluation of a linear combination of polynomials.

limit_basic. For a in P the points f_t(a) are fixed by T_t. T_t(x) depends continuously on (t, x), so in the limit T(Phi(a)) = Phi(a). In f_t(op_k a) = M_k f_t(a) the limit of both sides is Phi(op_k a) = M_k Phi(a).

marks_general. Let S be a set of operations, E the common fixed space of M_k for k in S, and P^S the set of the a in P with op_k a = a for all k in S. Because f_t is injective and equivariant, f_t maps P^S bijectively onto the fixed points of T_t in E. T and T' map E to E, so in the coordinates of E these are the fixed points of the restricted map, which is homogeneous of degree D on C^d and has only the zero 0. Its fixed points are simple: a kernel vector of the derivative of the restricted map minus 1 is a kernel vector of the full one. So by the theorem of Bezout their number is D^d, and |P^S| = D^d. In the same way the sum of the multiplicities mult(resT B A T)(z) over the fixed points z of the restricted T is D^d (quot_finrank, sum_mult_le). For a fixed point v of T in E the fibre {a in P^S : Phi(a) = v} gives, for t near 0, as many different fixed points of the restricted T_t near A v. By the semicontinuity of the multiplicity their number is at most mult(resT B A T)(A v) (fibre_le). The fibres of Phi on P^S are a partition of P^S, so the sum of their sizes is D^d. The sum of the upper bounds is at most D^d. So each inequality is an equality.

=== STATEMENTS
* IsCoord.AB : Let E be a subspace of C^n and B (n x d), A (d x n) complex matrices with IsCoord E B A, that is A B = 1 and E = {B y : y in C^d}. Then A (B y) = y for all y in C^d.
  Reader verdict: FAITHFUL
* IsCoord.mem : Under IsCoord E B A, B y is in E for every y in C^d.
  Reader verdict: FAITHFUL
* IsCoord.dim : Under IsCoord E B A, the dimension of E over C is d.
  Reader verdict: FAITHFUL
* exists_coord : For every complex subspace E of C^n there are a natural number d and matrices B (n x d) and A (d x n) with IsCoord E B A.
  Reader verdict: FAITHFUL
* eval_line : For tuples T, T' of n polynomials in n variables over C, t in C, x in C^n and an index i: the value at x of the i-th component of T + t (T' - T) is T_i(x) + t (T'_i(x) - T_i(x)).
  Reader verdict: FAITHFUL
* limit_basic : Let op_k map P into P for each k, and let IsLimitMap P op M T T' Phi hold. Then Phi maps P into the set of fixed points of T, and Phi(op_k a) = M_k Phi(a) for every k and every a in P. (No condition on the degrees of T and T' is made.)
  Reader verdict: FAITHFUL
* marks_general : Let D >= 2; let all components of T and of T' be homogeneous of degree D; let 0 be the only common zero of T; let op_k map P into P for each k; assume that for all t not 0 near 0 the map T_t = T + t (T' - T) has only the zero 0, and det of the derivative of T_t(x) - x is not 0 at each fixed point of T_t; let IsLimitMap P op M T T' Phi hold. Let S be a set of indices k, and E the subspace of the x with M_k x = x for all k in S; assume that T(x) and T'(x) are in E for all x in E. Let IsCoord E B A with B of size n x d, and let v be a fixed point of T that is in E. Then the number of the a in P with Phi(a) = v and op_k a = a for all k in S (the cardinality as a natural number, 0 for an infinite set) is the multiplicity at A v of the fixed point scheme of the restricted map y -> A T(B y): the dimension over C of the localization at A v of C[y_1..y_d] modulo the polynomials (A T(B y))_i - y_i.
  Reader verdict: FAITHFUL
-/

/-! # Fixed points of subgroups on the fibres of a limit map

-/

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

open scoped Topology

namespace PLF1

open PARKDEGEN ComplexParking

variable {n : ℕ}

/-! ## The restriction of a map to a linear subspace -/
/-- the map `T` in the coordinates of a subspace: `y ↦ A T(B y)` -/
noncomputable def resT {d : ℕ} (B : Matrix (Fin n) (Fin d) ℂ) (A : Matrix (Fin d) (Fin n) ℂ) (T : Fin n → MvPolynomial (Fin n) ℂ) :
    Fin d → MvPolynomial (Fin d) ℂ :=
  fun i => ∑ j, C (A i j) * aeval (fun k => ∑ l, C (B k l) * (X l : MvPolynomial (Fin d) ℂ)) (T j)

/-- `B`, `A` are linear coordinates of the subspace `E`: `y ↦ B y` is a bijection from `ℂ^d` to `E`, and `A` is inverse to it on `E` -/
def IsCoord {d : ℕ} (E : Submodule ℂ (Fin n → ℂ)) (B : Matrix (Fin n) (Fin d) ℂ) (A : Matrix (Fin d) (Fin n) ℂ) : Prop :=
  A * B = 1 ∧ ∀ x, x ∈ E ↔ ∃ y, B *ᵥ y = x

section coord

variable {d : ℕ} {E : Submodule ℂ (Fin n → ℂ)} {B : Matrix (Fin n) (Fin d) ℂ} {A : Matrix (Fin d) (Fin n) ℂ}

theorem IsCoord.AB (h : IsCoord E B A) (y : Fin d → ℂ) : A *ᵥ (B *ᵥ y) = y := by
  rw [mulVec_mulVec, h.1, one_mulVec]

theorem IsCoord.BA (h : IsCoord E B A) {x : Fin n → ℂ} (hx : x ∈ E) : B *ᵥ (A *ᵥ x) = x := by
  obtain ⟨y, rfl⟩ := (h.2 x).mp hx; rw [h.AB]

theorem IsCoord.mem (h : IsCoord E B A) (y : Fin d → ℂ) : B *ᵥ y ∈ E := (h.2 _).mpr ⟨y, rfl⟩

theorem IsCoord.dim (h : IsCoord E B A) : finrank ℂ E = d := by
  have e : E = LinearMap.range B.mulVecLin := by
    ext x; rw [h.2 x]; simp [LinearMap.mem_range]
  rw [e, LinearMap.finrank_range_of_inj, Module.finrank_fin_fun]
  intro y y' hy
  have := congrArg (fun z => A *ᵥ z) (show B *ᵥ y = B *ᵥ y' from hy)
  simpa [h.AB] using this

/-- every subspace has linear coordinates -/
theorem exists_coord (E : Submodule ℂ (Fin n → ℂ)) : ∃ (d : ℕ) (B : Matrix (Fin n) (Fin d) ℂ) (A : Matrix (Fin d) (Fin n) ℂ), IsCoord E B A := by
  classical
  let b := Module.finBasis ℂ E
  obtain ⟨π, hπ⟩ := E.subtype.exists_leftInverse_of_injective (by simp)
  have hπ' : ∀ x : E, π x.1 = x := fun x => LinearMap.congr_fun hπ x
  let f : (Fin (finrank ℂ E) → ℂ) →ₗ[ℂ] (Fin n → ℂ) := E.subtype ∘ₗ b.equivFun.symm.toLinearMap
  let g : (Fin n → ℂ) →ₗ[ℂ] (Fin (finrank ℂ E) → ℂ) := b.equivFun.toLinearMap ∘ₗ π
  have hf : ∀ y, LinearMap.toMatrix' f *ᵥ y = f y := fun y => by rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  have hgf : g ∘ₗ f = LinearMap.id := by
    refine LinearMap.ext fun y => ?_
    change b.equivFun (π (b.equivFun.symm y).1) = y
    rw [hπ', LinearEquiv.apply_symm_apply]
  refine ⟨finrank ℂ E, LinearMap.toMatrix' f, LinearMap.toMatrix' g, ?_, fun x => ⟨fun hx => ⟨b.equivFun ⟨x, hx⟩, ?_⟩, ?_⟩⟩
  · rw [← LinearMap.toMatrix'_comp, hgf, LinearMap.toMatrix'_id]
  · rw [hf]; simp [f]
  · rintro ⟨y, rfl⟩; rw [hf]; exact (b.equivFun.symm y).2

theorem eval_resT (B : Matrix (Fin n) (Fin d) ℂ) (A : Matrix (Fin d) (Fin n) ℂ) (T : Fin n → MvPolynomial (Fin n) ℂ) (y : Fin d → ℂ) :
    (fun i => eval y (resT B A T i)) = A *ᵥ fun j => eval (B *ᵥ y) (T j) := by
  have key : (eval y).comp (aeval (fun k => ∑ l, C (B k l) * (X l : MvPolynomial (Fin d) ℂ)) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] _).toRingHom = eval (B *ᵥ y) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun k => ?_
    · simp
    · simp [Matrix.mulVec, dotProduct]
  funext i
  simp only [resT, map_sum, map_mul, eval_C, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact RingHom.congr_fun key (T j)

/-- `resT B A T` is the restriction of `T`: if `T` maps `E` to `E`, then `B (resT y) = T (B y)` -/
theorem resT_spec (h : IsCoord E B A) {T : Fin n → MvPolynomial (Fin n) ℂ} (hE : ∀ x ∈ E, (fun j => eval x (T j)) ∈ E) (y : Fin d → ℂ) :
    B *ᵥ (fun i => eval y (resT B A T i)) = fun j => eval (B *ᵥ y) (T j) := by
  rw [eval_resT, h.BA (hE _ (h.mem y))]

theorem resT_hom {D : ℕ} (B : Matrix (Fin n) (Fin d) ℂ) (A : Matrix (Fin d) (Fin n) ℂ) {T : Fin n → MvPolynomial (Fin n) ℂ} (hT : ∀ i, (T i).IsHomogeneous D) (i : Fin d) :
    (resT B A T i).IsHomogeneous D := by
  refine IsHomogeneous.sum _ _ _ fun j _ => ?_
  have h1 : (aeval (fun k => ∑ l, C (B k l) * (X l : MvPolynomial (Fin d) ℂ)) (T j)).IsHomogeneous (1 * D) :=
    (hT j).aeval _ fun k => IsHomogeneous.sum _ _ _ fun l _ => by simpa using (isHomogeneous_C (Fin d) (B k l)).mul (isHomogeneous_X ℂ l)
  simpa using (isHomogeneous_C (Fin d) (A i j)).mul h1

theorem resT_zero (h : IsCoord E B A) {T : Fin n → MvPolynomial (Fin n) ℂ} (hE : ∀ x ∈ E, (fun j => eval x (T j)) ∈ E)
    (h0 : ∀ x, (∀ i, eval x (T i) = 0) → x = 0) (y : Fin d → ℂ) (hy : ∀ i, eval y (resT B A T i) = 0) : y = 0 := by
  have h1 := resT_spec h hE y
  rw [show (fun i => eval y (resT B A T i)) = 0 from funext hy, mulVec_zero] at h1
  rw [← h.AB y, h0 (B *ᵥ y) fun i => (congrFun h1 i).symm, mulVec_zero]

theorem mem_VT_resT (h : IsCoord E B A) {T : Fin n → MvPolynomial (Fin n) ℂ} {x : Fin n → ℂ} (hx : x ∈ E) (hv : x ∈ VT T) : A *ᵥ x ∈ VT (resT B A T) := fun i => by
  have := congrFun (eval_resT B A T (A *ᵥ x)) i
  rw [this, h.BA hx, show (fun j => eval x (T j)) = x from funext hv]

end coord

/-! ## Limits of a deformation -/
/-- `Φ` is **the limit for `t → 0`** of the fixed points of `T_t = T + t (T' - T) = (1 - t) T + t T'`: along a filter `L` of parameters `t ≠ 0` that go to `0` (a path `t ↓ 0`, a sequence, an ultrafilter)
there are bijections `f t` from `P` to the fixed points of `T_t` that carry the operations `op k` to the linear maps `M k`, and `Φ a = lim f t a`. -/
def IsLimitMap {α κ : Type} (P : Set α) (op : κ → α → α) (M : κ → Matrix (Fin n) (Fin n) ℂ) (T T' : Fin n → MvPolynomial (Fin n) ℂ) (Φ : α → Fin n → ℂ) : Prop :=
  ∃ (L : Filter ℂ) (f : ℂ → α → Fin n → ℂ), L.NeBot ∧ L ≤ 𝓝[≠] 0 ∧
    (∀ᶠ t in L, Set.BijOn (f t) P (VT (T + t • (T' - T))) ∧ ∀ k, ∀ a ∈ P, f t (op k a) = M k *ᵥ f t a) ∧
    ∀ a ∈ P, Filter.Tendsto (fun t => f t a) L (𝓝 (Φ a))

theorem eval_line (T T' : Fin n → MvPolynomial (Fin n) ℂ) (t : ℂ) (x : Fin n → ℂ) (i : Fin n) :
    eval x ((T + t • (T' - T)) i) = eval x (T i) + t * (eval x (T' i) - eval x (T i)) := by
  rw [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, map_add, smul_eval, map_sub]

variable {α κ : Type} {P : Set α} {op : κ → α → α} {M : κ → Matrix (Fin n) (Fin n) ℂ} {D : ℕ} {T T' : Fin n → MvPolynomial (Fin n) ℂ} {Φ : α → Fin n → ℂ}

/-- the limit is a fixed point of `T`, and it commutes with the operations -/
theorem limit_basic (hop : ∀ k, ∀ a ∈ P, op k a ∈ P) (hΦ : IsLimitMap P op M T T' Φ) :
    Set.MapsTo Φ P (VT T) ∧ ∀ k, ∀ a ∈ P, Φ (op k a) = M k *ᵥ Φ a := by
  obtain ⟨L, f, hL, hL0, hf, hlim⟩ := hΦ
  have hU : Filter.Tendsto (fun t : ℂ => t) L (𝓝 0) := hL0.trans nhdsWithin_le_nhds
  constructor
  · intro a ha i
    have h1 : Filter.Tendsto (fun t => eval (f t a) (T i) + t * (eval (f t a) (T' i) - eval (f t a) (T i))) L
        (𝓝 (eval (Φ a) (T i) + 0 * (eval (Φ a) (T' i) - eval (Φ a) (T i)))) := by
      have e1 := ((MvPolynomial.continuous_eval (T i)).tendsto _).comp (hlim a ha)
      have e2 := ((MvPolynomial.continuous_eval (T' i)).tendsto _).comp (hlim a ha)
      exact e1.add (hU.mul (e2.sub e1))
    have h2 : Filter.Tendsto (fun t => f t a i) L (𝓝 (Φ a i)) := ((continuous_apply i).tendsto _).comp (hlim a ha)
    have h3 := tendsto_nhds_unique (h1.congr' (hf.mono fun t ht => by rw [← eval_line]; exact ht.1.1 ha i)) h2
    rwa [zero_mul, add_zero] at h3
  · intro k a ha
    have h2 : Filter.Tendsto (fun t => M k *ᵥ f t a) L (𝓝 (M k *ᵥ Φ a)) :=
      ((Continuous.matrix_mulVec continuous_const continuous_id).tendsto (Φ a)).comp (hlim a ha)
    exact tendsto_nhds_unique ((hlim _ (hop k a ha)).congr' (hf.mono fun t ht => ht.2 k a ha)) h2

/-- **The marks of the fibres, general form.** `S` is any set of operations, `E` the common fixed space of the linear maps `M k`, `k ∈ S`. The number of the points of `Φ⁻¹(v)` that are fixed by all `op k`,
`k ∈ S`, is the multiplicity of `v` as a fixed point of the restriction of `T` to `E`. -/
theorem marks_general (hD : 2 ≤ D) (hT : ∀ i, (T i).IsHomogeneous D) (hT' : ∀ i, (T' i).IsHomogeneous D) (h0 : ∀ x, (∀ i, eval x (T i) = 0) → x = 0)
    (hop : ∀ k, ∀ a ∈ P, op k a ∈ P)
    (hred : ∀ᶠ t : ℂ in 𝓝[≠] 0, (∀ x, (∀ i, eval x ((T + t • (T' - T)) i) = 0) → x = 0) ∧
      ∀ x ∈ VT (T + t • (T' - T)), (Matrix.of fun i j => eval x (pderiv j ((T + t • (T' - T)) i - X i))).det ≠ 0)
    (hΦ : IsLimitMap P op M T T' Φ) (S : Set κ) {E : Submodule ℂ (Fin n → ℂ)} (hES : ∀ x, x ∈ E ↔ ∀ k ∈ S, M k *ᵥ x = x)
    (hE : ∀ x ∈ E, (fun j => eval x (T j)) ∈ E) (hE' : ∀ x ∈ E, (fun j => eval x (T' j)) ∈ E)
    {d : ℕ} {B : Matrix (Fin n) (Fin d) ℂ} {A : Matrix (Fin d) (Fin n) ℂ} (hc : IsCoord E B A) {v : Fin n → ℂ} (hv : v ∈ VT T) (hvE : v ∈ E) :
    {a | a ∈ P ∧ Φ a = v ∧ ∀ k ∈ S, op k a = a}.ncard = mult (resT B A T) (A *ᵥ v) := by
  classical
  obtain ⟨hVT, heq⟩ := limit_basic hop hΦ
  obtain ⟨L, f, hL, hL0, hf, hlim⟩ := hΦ
  let U : Ultrafilter ℂ := Ultrafilter.of L
  have hUL : (U : Filter ℂ) ≤ L := Ultrafilter.of_le _
  have hU : Filter.Tendsto (fun t : ℂ => t) U (𝓝 0) := (hUL.trans hL0).trans nhdsWithin_le_nhds
  have hhom : ∀ t : ℂ, ∀ i, ((T + t • (T' - T)) i).IsHomogeneous D := fun t i => by
    rw [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_C_mul]
    exact (hT i).add (by simpa using (isHomogeneous_C (Fin n) t).mul ((hT' i).sub (hT i)))
  have hEt : ∀ t : ℂ, ∀ x ∈ E, (fun j => eval x ((T + t • (T' - T)) j)) ∈ E := fun t x hx => by
    have e : (fun j => eval x ((T + t • (T' - T)) j)) = (fun j => eval x (T j)) + t • ((fun j => eval x (T' j)) - fun j => eval x (T j)) := by
      funext j; rw [eval_line]; rfl
    rw [e]; exact E.add_mem (hE x hx) (E.smul_mem t (E.sub_mem (hE' x hx) (hE x hx)))
  -- the points of `P` that are fixed by `S`
  let Q : Set α := {a | a ∈ P ∧ ∀ k ∈ S, op k a = a}
  have hQE : ∀ t, Set.BijOn (f t) P (VT (T + t • (T' - T))) → (∀ k, ∀ a ∈ P, f t (op k a) = M k *ᵥ f t a) → ∀ a ∈ P, ((∀ k ∈ S, op k a = a) ↔ f t a ∈ E) := by
    intro t h1 h2 a ha
    rw [hES]
    refine forall₂_congr fun k _ => ?_
    rw [← h2 k a ha]
    exact ⟨fun h => by rw [h], fun h => h1.2.1 (hop k a ha) ha h⟩
  have hcard : Q.Finite ∧ Q.ncard = D ^ d := by
    obtain ⟨t, ⟨h1, h2⟩, h3, h4⟩ := (hf.and (hred.filter_mono hL0)).exists
    have h5 := NCBez.bez_sub (T + t • (T' - T)) D hD (hhom t) h3 (fun x hx x' h => of_simple (h4 x hx) x' h) E (hEt t)
    have h6 : f t '' Q = {x | x ∈ E ∧ ∀ i, eval x ((T + t • (T' - T)) i) = x i} := by
      ext x; constructor
      · rintro ⟨a, ⟨ha, hk⟩, rfl⟩; exact ⟨(hQE t h1 h2 a ha).mp hk, h1.1 ha⟩
      · rintro ⟨hx, hx'⟩
        obtain ⟨a, ha, rfl⟩ := h1.2.2 hx'
        exact ⟨a, ⟨ha, (hQE t h1 h2 a ha).mpr hx⟩, rfl⟩
    have h7 : Set.InjOn (f t) Q := h1.2.1.mono fun a ha => ha.1
    refine ⟨Set.Finite.of_finite_image ?_ h7, ?_⟩
    · rw [h6]; exact (VT_finite hD (hhom t) h3).subset fun x hx => hx.2
    · rw [← h7.ncard_image, h6, h5, hc.dim]
  obtain ⟨hQfin, hQcard⟩ := hcard
  have hQΦ : ∀ a ∈ Q, Φ a ∈ E := fun a ha => (hES _).mpr fun k hk => by rw [← heq k a ha.1, ha.2 k hk]
  have rh := resT_hom B A hT
  have rz := resT_zero hc hE h0
  obtain ⟨hfin, hdim⟩ := quot_finrank hD rh rz
  have hZfin := VT_finite hD rh rz
  let F := hQfin.toFinset
  let Z := hZfin.toFinset
  let cc : (Fin d → ℂ) → ℕ := fun u => (F.filter fun a => A *ᵥ Φ a = u).card
  have hF : ∀ a, a ∈ F ↔ a ∈ Q := fun a => hQfin.mem_toFinset
  have h1 : ∀ u ∈ Z, cc u ≤ mult (resT B A T) u := fun u _ => by
    have h2 : Fintype.card {a // a ∈ F.filter fun a => A *ᵥ Φ a = u} ≤ mult (resT B A T) u := by
      refine fibre_le (resT B A T) (resT B A T') u U hU (fun t a => A *ᵥ f t a.1) ((hf.filter_mono hUL).mono fun t ht => ?_) fun a => ?_
      · have hm : ∀ a : {a // a ∈ F.filter fun a => A *ᵥ Φ a = u}, a.1 ∈ Q := fun a => (hF _).mp (Finset.mem_filter.mp a.2).1
        have hmE : ∀ a : {a // a ∈ F.filter fun a => A *ᵥ Φ a = u}, f t a.1 ∈ E := fun a => (hQE t ht.1 ht.2 a.1 (hm a).1).mp (hm a).2
        refine ⟨fun a b hab => ?_, fun a i => ?_⟩
        · have h3 := congrArg (fun z => B *ᵥ z) hab
          simp only [hc.BA (hmE a), hc.BA (hmE b)] at h3
          exact Subtype.ext (ht.1.2.1 (hm a).1 (hm b).1 h3)
        · have e1 : eval (A *ᵥ f t a.1) (resT B A T i) = (A *ᵥ fun j => eval (B *ᵥ (A *ᵥ f t a.1)) (T j)) i := congrFun (eval_resT B A T (A *ᵥ f t a.1)) i
          have e2 : eval (A *ᵥ f t a.1) (resT B A T' i) = (A *ᵥ fun j => eval (B *ᵥ (A *ᵥ f t a.1)) (T' j)) i := congrFun (eval_resT B A T' (A *ᵥ f t a.1)) i
          rw [e1, e2, hc.BA (hmE a)]
          have e3 : f t a.1 = (fun j => eval (f t a.1) (T j)) + t • ((fun j => eval (f t a.1) (T' j)) - fun j => eval (f t a.1) (T j)) := by
            funext j; exact ((eval_line T T' t _ j).symm.trans (ht.1.1 (hm a).1 j)).symm
          have e4 := congrFun (congrArg (fun z => A *ᵥ z) e3) i
          simp only [mulVec_add, mulVec_smul, mulVec_sub] at e4
          rw [e4]; rfl
      · have hm : a.1 ∈ Q := (hF _).mp (Finset.mem_filter.mp a.2).1
        have h3 : Filter.Tendsto (fun t => A *ᵥ f t a.1) U (𝓝 (A *ᵥ Φ a.1)) :=
          ((Continuous.matrix_mulVec continuous_const continuous_id).tendsto (Φ a.1)).comp ((hlim a.1 hm.1).mono_left hUL)
        rwa [(Finset.mem_filter.mp a.2).2] at h3
    rwa [Fintype.card_coe] at h2
  have h2 : ∑ u ∈ Z, cc u = D ^ d := by
    rw [← hQcard, Set.ncard_eq_toFinset_card _ hQfin]
    exact (Finset.card_eq_sum_card_fiberwise fun a ha => hZfin.mem_toFinset.mpr
      (mem_VT_resT hc (hQΦ a ((hF a).mp ha)) (hVT ((hF a).mp ha).1))).symm
  have h3 : ∑ u ∈ Z, mult (resT B A T) u ≤ D ^ d := by
    rw [← hdim]; exact sum_mult_le _ Z fun u hu => hZfin.mem_toFinset.mp hu
  have h4 := (Finset.sum_eq_sum_iff_of_le h1).mp (le_antisymm (Finset.sum_le_sum h1) (h2 ▸ h3))
  rw [← h4 _ (hZfin.mem_toFinset.mpr (mem_VT_resT hc hvE hv))]
  have e : {a | a ∈ P ∧ Φ a = v ∧ ∀ k ∈ S, op k a = a} = ((F.filter fun a => A *ᵥ Φ a = A *ᵥ v : Finset α) : Set α) := by
    ext a
    rw [Finset.mem_coe, Finset.mem_filter, hF]
    constructor
    · rintro ⟨ha, h5, h6⟩; exact ⟨⟨ha, h6⟩, by rw [h5]⟩
    · rintro ⟨ha, h5⟩
      have h6 := congrArg (fun z => B *ᵥ z) h5
      simp only [hc.BA (hQΦ a ha), hc.BA hvE] at h6
      exact ⟨ha.1, h6, ha.2⟩
  rw [e, Set.ncard_coe_finset]

end PLF1
