/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Strong.EverySystem
public import Library.ComplexReflection.GaloisTwists
public import Library.Strong.Bijection
public import Library.Sieving.CyclicSieving
public import Library.Strong.Generic
public import Library.ComplexReflection.ParkingOrbit
public import Library.ParkingSpace.ParkingMap

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Theorems 1.1, 1.2, 1.3, 1.4 and 1.5, Theorem 12.1 and Proposition 12.2, The Strong Parking Conjecture for reflection groups.

Objects. k = m+1 with a natural number m >= 0, so k >= 1. For a finite irreducible complex reflection group W on V = C^n with degrees d_i and codegrees d*_i, (D) says that d_i + d*_i = h for all i (DualData).
Park_c(k) is the set of the noncrossing parking functions: pairs (C; v_0, ..., v_k) of a coset C and a tuple with v_0*...*v_k = c and with lengths that add up to the length of c. W acts by left multiplication on the coset (lact). With b = c*v_k*c^{-1} the rotation is g(C; v_0, ..., v_k) = (C*b^{-1}; b*v_0*b^{-1}, b, v_1, ..., v_{k-1}) (rot). On tuples alone it is rotT.
A system of the degree D is an equivariant map T, homogeneous of the degree D, with the only zero 0. V^T is its set of fixed points. T is reduced if 1 is not an eigenvalue of dT(x) at any fixed point x. Iso (and IsoR for real groups) says that there is a bijection V^T -> Park_c(k) that commutes with W and carries the multiplication by omega to g.
For a real reflection group W, c is a Coxeter element, h is the order of c, and omega = exp(2*pi*i/(k*h)).

mult_eq. The polynomial X^N - 1 has only simple zeros and is 0 at A. So A is semisimple, its generalized eigenspaces are its eigenspaces, and the multiplicity of mu in the characteristic polynomial is the dimension of the eigenspace.
DualData.isDual, DualData.fin, DualData.pos, DualData.reg. The first is the lemma that compares the property (D) for lists with the property (D) for basic invariants and basic fields. The second is part of the definition. The third follows since the degrees are positive. The fourth is the theorem of Springer in the form reg_of_eig: under (D) an element that has a primitive root of unity of the order h as an eigenvalue has an eigenvector for it on no mirror.

The count (count_int). For j = v >= 0 the elements of Park_c(k) that w*g^v fixes correspond to the fixed points x of a reduced system with omega^v*w x = x. These are the fixed points in the eigenspace of w for omega^{-v}, and their number is (k*h+1)^dim. For j = -v the maps w*g^{-v} and w^{-1}*g^v fix the same elements, because g commutes with W, and the eigenspace of w^{-1} for omega^{-v} is the eigenspace of w for omega^v. By mult_eq the dimension is the multiplicity of the eigenvalue omega^{-j}.

intro_duality. The number omega^{-k} is a primitive root of unity of the order h. By DualData.reg each element with this eigenvalue is regular for it. The theorem on groups with duality (parkingSpaces_of_duality) gives the existence and the conjugacy of the elements, the length n, the bijection for each reduced system, the number n!*h^n/|W| of the factorizations into n reflections, and the transitivity of the braid group. The existence of a reduced system is the theorem on generic systems (theorem_generic). The count is count_int.

intro_all_duality. The first part is theorem_generic: the reduced systems are the set where one of a family of polynomial functions is not 0, and this set is not empty. The second part is theorem_every for the element c, which is regular by DualData.reg.

intro_sieving. The quotient of the product of the 1 - q^{k*h+d_i} by the product of the 1 - q^{d_i} is exactly one polynomial P with coefficients in the natural numbers (csp_two). The two statements on the rotations are csp_three and csp_four. The power j = 0 of the second rotation fixes all tuples and gives |NC^(k)| = P(1).

count_eq. Two products of linear factors that are equal have the same multiset of zeros. So each number a occurs equally often in the two lists.

intro_roots. The element c is regular for exp(-2*pi*i/h). The theorem roots_main gives the equivalence of the conjugacy of c and c^u with (1), (3) and (4). The clause on real groups is real_exponents. For the degree, let U be the set of the units modulo h of the form d*_i + 1. By galois_three the degree of Q_W times |U| is phi(h). As d*_i + 1 = -(d_i - 1) modulo h, U is the set of the -(d_i - 1) for the d_i - 1 that are prime to h. It remains to show that different i with d_i - 1 prime to h give different degrees (exp_inj, card_exp). Let d_i = d_j with d_i - 1 prime to h, and let eta = zeta^{d_i - 1}, zeta = exp(2*pi*i/h); eta is a primitive root of unity of the order h. An element c that is regular for zeta^{-1} has the eigenvalues zeta^{d_l - 1}. So eta is an eigenvalue of c, with multiplicity at least 2 if i is not j. By DualData.reg c is also regular for eta, so its eigenvalues are also the eta^{1 - d_l}. By count_eq eta occurs equally often in both lists. But eta^{1-d_l} = eta only if h divides d_l, so d_l = h and d*_l = 0 (top_of). Only one codegree is 0 (codeg_zero_unique): a basic field of the degree 1 is a multiple of the identity field, and at a regular point the basic fields are linearly independent. So i = j.

two_le. The order of c is at least 1, so k*h + 1 >= 2.

intro_main. The length of c is n by the first part of the existence theorem of the points. The existence of a reduced system and the bijection for each reduced system are the theorems unit_RR_open and unit_GSTRONG on real groups. There "reduced" says that the ring of the equations T(x) = x is reduced; by Bezout this is the same as simple fixed points (mem_RR_iff). For the count (count_real) one passes to the group of the complex matrices of W, which satisfies (D), and c has a regular eigenvector for exp(-2*pi*i/h) = omega^{-k}. So count_int gives the count with the multiplicity of omega^{-j}. The matrices of W are real, so conjugate numbers have the same multiplicity, and omega^{-j} is conjugate to omega^j (mult_neg).

intro_all. (1) is unit_RR_open. (2) is real_every. (3) is strongBij_iff for the bijection and range_simple for "reduced" (strongIso_iff, strongRed_iff). The definition of a system in these theorems asks also that the quotient of the polynomial ring by the T_i has finite dimension; this follows from the only zero 0 (choice_iff).
strong_range. Both statements are equivalent to the same condition on n, k and h, by strongIso_iff and strongRed_iff.
strong_ranktwo. These are the cases n = 1 and n = 2 of strongRed_iff.

=== STATEMENTS
* mult_eq : Let A be a complex n x n matrix with A^N = 1 for a natural number N >= 1, and mu a complex number. Then the multiplicity of mu as a zero of the characteristic polynomial of A is the dimension of the eigenspace of A for mu.
  Reader verdict: FAITHFUL
* DualData.isDual : Let W be a group of complex n x n matrices that is a finite irreducible complex reflection group with the degrees d_i and the codegrees d*_i and with d_i + d*_i = h for all i. Then W has the property (D) for h in the form with basic invariants and basic fields (there are basic invariants and a basis of the equivariant fields with degree plus codegree equal to h for each index).
  Reader verdict: FAITHFUL
* DualData.fin : Let W satisfy (D) with the lists d, d* and the number h. Then W is a finite irreducible group and is not trivial.
  Reader verdict: FAITHFUL
* DualData.pos : Let W satisfy (D) with the lists d, d* and the number h. Then h > 0.
  Reader verdict: FAITHFUL
* DualData.reg : Let W satisfy (D) with the lists d, d* and the number h, let rho be a primitive root of unity of the order h, and let c in W have the eigenvalue rho. Then c has an eigenvector v for rho such that only 1 in W fixes v.
  Reader verdict: FAITHFUL
* intro_duality : Let W satisfy (D) with the lists d, d* and the number h, let k = m+1 with m >= 0, and let omega be a primitive root of unity of the order k*h. Then there is a c in W with the eigenvalue omega^{-k}, any two such elements are conjugate in W, and for each such c: the reflection length of c is n; there is a reduced system of the degree k*h+1; for each reduced system T of this degree there is a bijection from V^T onto Park_c(k) that commutes with W and carries the multiplication by omega to g; for each w in W and each integer j the number of the elements of Park_c(k) that w*g^j fixes is (k*h+1)^e, where e is the multiplicity of omega^{-j} as a zero of the characteristic polynomial of w; the number of the n-tuples of reflections with the product c is n!*h^n/|W| (as a rational number); and any two such n-tuples are equivalent under the braid moves.
  Reader verdict: FAITHFUL
* intro_all_duality : Let W satisfy (D) with the lists d, d* and the number h, and let k = m+1 with m >= 0. (1) The reduced systems of the degree k*h+1 are a non-empty subset of the space of the equivariant maps that are homogeneous of this degree, and this subset is the set of the points at which one of a family of polynomial functions is not 0. (2) For each primitive root of unity omega of the order k*h, each c in W with the eigenvalue omega^{-k}, and each system T of the degree k*h+1 there is a map from Park_c(k) onto V^T that commutes with W, carries g to the multiplication by omega, and has over each v in V^T as many elements of Park_c(k) as the multiplicity of v (the dimension of the local ring of the equations T(x) = x at v).
  Reader verdict: FAITHFUL
* intro_sieving : Let W satisfy (D) with the lists d, d* and the number h, let c in W have the eigenvalue exp(2*pi*i/h)^{-1}, and let k = m+1 with m >= 0. Then there is a polynomial P with natural number coefficients that is the only polynomial with natural number coefficients equal to the product over i of (1 - q^{k*h+d_i})/(1 - q^{d_i}); the number of the tuples (v_0, ..., v_k) in W with the product c and with lengths that add up to n is P(1); for each integer j the power j of (v_0, ..., v_k) -> (b*v_0*b^{-1}, b, v_1, ..., v_{k-1}), b = c*v_k*c^{-1}, fixes P(exp(2*pi*i/(k*h))^j) of these tuples; and for each integer j the power j of (v_0, ..., v_k) -> (b, v_0, ..., v_{k-1}) fixes P(exp(2*pi*i/((k+1)*h))^j) of them.
  Reader verdict: FAITHFUL
* count_eq : Let mu_1, ..., mu_n and nu_1, ..., nu_n be complex numbers such that the polynomials prod (X - mu_l) and prod (X - nu_l) are equal. Then for each complex a the number of the l with a = mu_l is the number of the l with a = nu_l.
  Reader verdict: FAITHFUL
* intro_roots : Let W satisfy (D) with the lists d, d* and the number h. (a) For each c in W with the eigenvalue exp(2*pi*i/h)^{-1}, each m >= 0 with k = m+1, and each integer u prime to k*h these are equivalent: (1) for each reduced system T of the degree k*h+1 there is a bijection from V^T onto Park_c(k) that commutes with W and carries the multiplication by exp(2*pi*i*u/(k*h)) to g; (2) c and c^u are conjugate in W; (3) u = d*_i + 1 modulo h for some i; (4) the field Q_W that the traces of W generate is contained in Q(zeta), zeta = exp(2*pi*i/h), and the automorphism zeta -> zeta^u fixes it. (b) If W is conjugate in GL_n(C) to a group of real matrices, then for each integer u: u = d*_i + 1 modulo h for some i if and only if u = d_i - 1 modulo h for some i. (c) The degree of Q_W over Q is phi(h) divided by the number of the indices i with d_i - 1 prime to h.
  Reader verdict: FAITHFUL
* two_le : Let W be a finite irreducible real reflection group, c in W with the order h, and m >= 0 a natural number. Then 2 <= (m+1)*h + 1.
  Reader verdict: FAITHFUL
* intro_main : Let W be a finite irreducible real reflection group on R^n, c a Coxeter element of the order h, k = m+1 with m >= 0, and omega = exp(2*pi*i/(k*h)). Then the reflection length of c is n; there is a reduced system of the degree k*h+1; for each reduced system T of this degree there is a bijection from V^T onto Park_c(k) that commutes with W and carries the multiplication by omega to g; for each w in W and each integer j the number of the elements of Park_c(k) that w*g^j fixes is (k*h+1)^e with e the multiplicity of omega^j as a zero of the characteristic polynomial of w; and the multiplicities of omega^j and omega^{-j} are equal.
  Reader verdict: FAITHFUL
* intro_all : Let W be a finite irreducible real reflection group on R^n, c a Coxeter element of the order h, k = m+1 with m >= 0, and omega = exp(2*pi*i/(k*h)). (1) The reduced systems of the degree k*h+1 are a non-empty subset of the space of the equivariant maps that are homogeneous of this degree, and it is the set of the points at which one of a family of polynomial functions is not 0. (2) For each system T of this degree there is a map from Park_c(k) onto V^T that commutes with W, carries g to the multiplication by omega, and has over each v in V^T as many elements as the multiplicity of v (the dimension of the local ring of T(x) = x at v). (3) Each system T has a bijection from V^T onto Park_c(k) that commutes with W and carries the multiplication by omega to g, if and only if n = 1, or n = 2 and k = 1, or n = 2, k = 2 and h is odd. Each system is reduced if and only if the same condition holds.
  Reader verdict: FAITHFUL
* strong_range : Let W be a finite irreducible real reflection group on R^n, c a Coxeter element of the order h, and k = m+1 with m >= 0. The statement "for each system T of the degree k*h+1 there is a bijection from V^T onto Park_c(k) that commutes with W and carries the multiplication by exp(2*pi*i/(k*h)) to g" is equivalent to the statement "each system of the degree k*h+1 is reduced", and it holds if and only if n = 1, or n = 2 and k = 1, or n = 2, k = 2 and h is odd.
  Reader verdict: FAITHFUL
* strong_ranktwo : Let W be a finite irreducible real reflection group on R^n, c a Coxeter element of the order h, and k = m+1 with m >= 0. If n = 1, each system of the degree k*h+1 is reduced. If n = 2, each system of the degree k*h+1 is reduced if and only if k = 1, or k = 2 and h is odd.
  Reader verdict: FAITHFUL
-/

/-! # The theorems of the introduction

-/

noncomputable section

open MvPolynomial Module Matrix

open ComplexParking

open HXP6R95Aux (e e_surj e_inj mat_e Ps Ps_inj Ps_surj Ps_act Ps_gen mem_park)

open P6R95 (cx)

namespace PaperP

section rot

variable {G : Type} [Group G]

def rotT (c : G) {m : ℕ} : Equiv.Perm (Fin (m + 2) → G) where
  toFun v := Fin.cons (c * v (Fin.last _) * c⁻¹ * v 0 * (c * v (Fin.last _) * c⁻¹)⁻¹)
    (Fin.cons (c * v (Fin.last _) * c⁻¹) (fun i : Fin m => v i.succ.castSucc))
  invFun v := Fin.cons ((v 1)⁻¹ * v 0 * v 1) (Fin.snoc (fun i : Fin m => v i.succ.succ) (c⁻¹ * v 1 * c) : Fin (m + 1) → G)
  left_inv v := by
    refine funext fun i => Fin.cases ?_ (fun i => Fin.lastCases ?_ (fun i => ?_) i) i
    · simp only [Fin.cons_zero, show (1 : Fin (m + 2)) = Fin.succ 0 from rfl, Fin.cons_succ]
      group
    · simp only [show (1 : Fin (m + 2)) = Fin.succ 0 from rfl, Fin.cons_succ, Fin.cons_zero, Fin.snoc_last]
      rw [Fin.succ_last]; group
    · simp only [Fin.cons_succ, Fin.snoc_castSucc]
      rw [Fin.succ_castSucc]
  right_inv v := by
    refine funext fun i => Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
    · simp only [Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]
      group
    · simp only [Fin.cons_succ, Fin.cons_zero, ← Fin.succ_last, Fin.snoc_last]
      change _ = v 1
      group
    · simp only [Fin.cons_succ, ← Fin.succ_castSucc, Fin.snoc_castSucc]

/-- right multiplication of a set by an element -/
def rmul (C : Set G) (x : G) : Set G := {g | ∃ t ∈ C, g = t * x}

theorem rmul_rmul (C : Set G) (x y : G) : rmul (rmul C x) y = rmul C (x * y) := by
  ext g; constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, mul_assoc _ _ _⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨t * x, ⟨t, ht, rfl⟩, (mul_assoc _ _ _).symm⟩

theorem rmul_one (C : Set G) : rmul C 1 = C := by
  ext g; constructor
  · rintro ⟨t, ht, rfl⟩; rwa [mul_one]
  · intro h; exact ⟨g, h, (mul_one g).symm⟩

/-- **the rotation** `g (C; v_0, .., v_k) = (C b⁻¹; b v_0 b⁻¹, b, v_1, .., v_(k-1))`, `b = c v_k c⁻¹`, `k = m + 1`, as a permutation of all pairs. For `v_0 .. v_k = c` the factor
`v_0 .. v_(k-1) c⁻¹` is `b⁻¹`. -/
def rot (c : G) {m : ℕ} : Equiv.Perm (Set G × (Fin (m + 2) → G)) where
  toFun a := (rmul a.1 ((List.ofFn (Fin.init a.2)).prod * c⁻¹), rotT c a.2)
  invFun a := (rmul a.1 ((List.ofFn (Fin.init ((rotT c).symm a.2))).prod * c⁻¹)⁻¹, (rotT c).symm a.2)
  left_inv a := by
    refine Prod.ext ?_ ((rotT c).symm_apply_apply a.2)
    change rmul (rmul a.1 _) ((List.ofFn (Fin.init ((rotT c).symm (rotT c a.2)))).prod * c⁻¹)⁻¹ = a.1
    rw [(rotT c).symm_apply_apply, rmul_rmul, mul_inv_cancel, rmul_one]
  right_inv a := by
    refine Prod.ext ?_ ((rotT c).apply_symm_apply a.2)
    change rmul (rmul a.1 _) _ = a.1
    rw [rmul_rmul, inv_mul_cancel, rmul_one]

/-- left multiplication on the coset -/
def lact (w : G) {k : ℕ} : Equiv.Perm (Set G × (Fin k → G)) where
  toFun a := ({g | ∃ t ∈ a.1, g = w * t}, a.2)
  invFun a := ({g | ∃ t ∈ a.1, g = w⁻¹ * t}, a.2)
  left_inv a := by
    refine Prod.ext (Set.ext fun g => ⟨?_, fun h => ⟨w * g, ⟨g, h, rfl⟩, by group⟩⟩) rfl
    rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; simpa using ht
  right_inv a := by
    refine Prod.ext (Set.ext fun g => ⟨?_, fun h => ⟨w⁻¹ * g, ⟨g, h, rfl⟩, by group⟩⟩) rfl
    rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; simpa using ht

theorem lact_inv (w : G) {k : ℕ} : (lact w⁻¹ : Equiv.Perm (Set G × (Fin k → G))) = (lact w)⁻¹ := Equiv.ext fun _ => rfl

theorem lact_rot (w c : G) {m : ℕ} : Commute (lact w) (rot c : Equiv.Perm (Set G × (Fin (m + 2) → G))) := by
  refine Equiv.ext fun a => Prod.ext (Set.ext fun g => ?_) rfl
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨w * t, ⟨t, ht, rfl⟩, (mul_assoc _ _ _).symm⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨_, ⟨t, ht, rfl⟩, mul_assoc _ _ _⟩

/-- `w g^(-j)` and `w⁻¹ g^j` fix the same pairs -/
theorem fix_neg (w c : G) {m : ℕ} (j : ℤ) (a : Set G × (Fin (m + 2) → G)) : lact w ((rot c ^ (-j)) a) = a ↔ lact w⁻¹ ((rot c ^ j) a) = a := by
  have h : (lact w * rot c ^ (-j))⁻¹ = lact w⁻¹ * (rot c ^ j : Equiv.Perm (Set G × (Fin (m + 2) → G))) := by
    rw [_root_.mul_inv_rev, _root_.zpow_neg, inv_inv, lact_inv]
    exact (((lact_rot w c).inv_left).zpow_right j).eq.symm
  rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← h, Equiv.Perm.inv_eq_iff_eq]
  exact eq_comm

end rot

/-! ## Multiplicities of eigenvalues of a matrix of finite order -/
theorem mult_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {N : ℕ} (hN : 0 < N) (hA : A ^ N = 1) (μ : ℂ) :
    A.charpoly.rootMultiplicity μ = finrank ℂ (End.eigenspace A.mulVecLin μ) := by
  have h1 : (A.mulVecLin : End ℂ (Fin n → ℂ)) = Matrix.toLinAlgEquiv' A := rfl
  have h2 : End.IsSemisimple (Matrix.toLinAlgEquiv' A : End ℂ (Fin n → ℂ)) := by
    refine End.isSemisimple_of_squarefree_aeval_eq_zero (p := Polynomial.X ^ N - 1) ?_ ?_
    · exact (Polynomial.X_pow_sub_one_separable_iff.mpr (by exact_mod_cast hN.ne')).squarefree
    · rw [map_sub, map_pow, Polynomial.aeval_X, map_one, ← map_pow, hA, map_one, sub_self]
  rw [h1, ← h2.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, LinearMap.finrank_maxGenEigenspace_eq]
  congr 1
  exact (Matrix.charpoly_mulVecLin A).symm

theorem mat_fin {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} [Finite W] (w : W) : mat w ^ orderOf w = 1 := by
  rw [← Galois.mat_pow, pow_orderOf_eq_one]; rfl

section fixed

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

theorem rgen_iter (c : W) {m : ℕ} (v : ℕ) (a : Set W × (Fin (m + 2) → W)) : (rot c ^ (v : ℤ)) a = (Rgen c)^[v] a := by
  rw [zpow_natCast, Equiv.Perm.coe_pow]; rfl

theorem count_nat (hW : IsFinIrr W) {h : ℕ} (hD : IsDuality W h) (m : ℕ) {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * h)) {c : W} (hc : IsRegFor W c (ω ^ (m + 1))⁻¹) (w : W) (v : ℕ) :
    Set.ncard {a | a ∈ LPark c (m + 1) ∧ lact w ((rot c ^ (v : ℤ)) a) = a} = ((m + 1) * h + 1) ^ finrank ℂ (End.eigenspace (mat w).mulVecLin (ω ^ v)⁻¹) := by
  have hh := duality_pos hW hD
  have h0 : ω ≠ 0 := hω.ne_zero (Nat.mul_pos (Nat.succ_pos m) hh).ne'
  rw [← Galois.finrank_Efix w v h0, ← parking_fixed_prim hW hh hD m hω hc {(w, v)}]
  congr 1; ext a
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq, rgen_iter]
  rfl

theorem eig_inv {A B : Matrix (Fin n) (Fin n) ℂ} (hAB : A * B = 1) {μ : ℂ} (hμ : μ ≠ 0) : End.eigenspace A.mulVecLin μ = End.eigenspace B.mulVecLin μ⁻¹ := by
  have hBA : B * A = 1 := mul_eq_one_comm.mp hAB
  ext x
  rw [End.mem_eigenspace_iff, End.mem_eigenspace_iff, mulVecLin_apply, mulVecLin_apply]
  constructor
  · intro h
    have h1 : B *ᵥ (A *ᵥ x) = B *ᵥ (μ • x) := by rw [h]
    rw [mulVec_mulVec, hBA, one_mulVec, mulVec_smul] at h1
    conv_rhs => rw [h1]
    rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]
  · intro h
    have h1 : A *ᵥ (B *ᵥ x) = A *ᵥ (μ⁻¹ • x) := by rw [h]
    rw [mulVec_mulVec, hAB, one_mulVec, mulVec_smul] at h1
    conv_rhs => rw [h1]
    rw [smul_smul, mul_inv_cancel₀ hμ, one_smul]

theorem count_int (hW : IsFinIrr W) {h : ℕ} (hD : IsDuality W h) (m : ℕ) {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * h)) {c : W} (hc : IsRegFor W c (ω ^ (m + 1))⁻¹) (w : W) (j : ℤ) :
    Set.ncard {a | a ∈ LPark c (m + 1) ∧ lact w ((rot c ^ j) a) = a} = ((m + 1) * h + 1) ^ (mat w).charpoly.rootMultiplicity (ω ^ (-j)) := by
  have := hW.finite
  have hh := duality_pos hW hD
  have h0 : ω ≠ 0 := hω.ne_zero (Nat.mul_pos (Nat.succ_pos m) hh).ne'
  rw [mult_eq _ (orderOf_pos w) (mat_fin w)]
  obtain ⟨v, rfl | rfl⟩ := j.eq_nat_or_neg
  · rw [count_nat hW hD m hω hc, _root_.zpow_neg, zpow_natCast]
  · simp only [fix_neg]
    rw [count_nat hW hD m hω hc, neg_neg, zpow_natCast]
    have h1 : mat w * mat w⁻¹ = 1 := by rw [← mat_mul, mul_inv_cancel]; rfl
    rw [eig_inv h1 (pow_ne_zero v h0)]

end fixed

section duality

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

/-- `W` satisfies (D): `d` is the list of the degrees, `ds` the list of the codegrees, and `d_i + d*_i = h` for all `i` -/
structure DualData (W : Subgroup (GL (Fin n) ℂ)) (d ds : Fin n → ℕ) (h : ℕ) : Prop where
  crg : IsCRG W
  deg : IsDegrees W d
  codeg : IsCodegrees W ds
  dual : ∀ i, d i + ds i = h

theorem DualData.isDual {d ds : Fin n → ℕ} {h : ℕ} (S : DualData W d ds h) : IsDuality W h := (duality_iff_lists S.crg S.deg S.codeg).mpr ⟨1, S.dual⟩

theorem DualData.fin {d ds : Fin n → ℕ} {h : ℕ} (S : DualData W d ds h) : IsFinIrr W := S.crg.toIsFinIrr

theorem DualData.pos {d ds : Fin n → ℕ} {h : ℕ} (S : DualData W d ds h) : 0 < h := duality_pos S.fin S.isDual

/-- `ω^(-k)` is a primitive root of unity of order `h` -/
theorem prim_inv {h m : ℕ} (hh : 0 < h) {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * h)) : IsPrimitiveRoot (ω ^ (m + 1))⁻¹ h :=
  (hω.pow (Nat.mul_pos (Nat.succ_pos m) hh) rfl).inv

theorem DualData.reg {d ds : Fin n → ℕ} {h : ℕ} (S : DualData W d ds h) {ρ : ℂ} (hρ : IsPrimitiveRoot ρ h) {c : W} (hc : Galois.IsEig c ρ) : IsRegFor W c ρ :=
  Galois.reg_of_eig S.fin S.isDual hρ hc

end duality

section duality2

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {d ds : Fin n → ℕ} {h : ℕ}

/-- there is a bijection `V^T → Park_c(k)`, `k = m + 1`, that commutes with `W` and carries the multiplication by `ω` to `g` -/
def Iso (c : W) (m : ℕ) (ω : ℂ) (T : Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ Φ : (Fin n → ℂ) → Set W × (Fin (m + 2) → W), Set.BijOn Φ (VT T) (LPark c (m + 1)) ∧
    (∀ w : W, ∀ x ∈ VT T, mat w *ᵥ x ∈ VT T ∧ Φ (mat w *ᵥ x) = lact w (Φ x)) ∧ ∀ x ∈ VT T, ω • x ∈ VT T ∧ Φ (ω • x) = rot c (Φ x)

/-- **Theorem `intro:thm:duality`.**
Source: In plain words: let `W` satisfy (D), `k ≥ 1`, `ω` a primitive root of unity of order `kh`. Elements `c` with the eigenvalue `ω^(-k)` exist and are conjugate. For each of them:
the reflection length is `n`; a reduced system of degree `kh+1` exists; for every reduced system `V^T ≅ Park_c(k)`, with `W` and with `ω ↦ g`; `w g^j` fixes `(kh+1)^m` elements, `m` the multiplicity of the
eigenvalue `ω^(-j)` of `w`; `c` has `n! h^n / |W|` factorizations into `n` reflections, and the braid group is transitive on them.
HAND PROOF. `ω^(-k)` is a primitive root of unity of order `h`. So an element with this eigenvalue has an eigenvector for it on no mirror (`Galois.reg_of_eig`, Springer), and the theorem for groups
with duality (`WellGen.parkingSpaces_of_duality`) applies: it gives the existence, the conjugacy, the length, the bijection, the number of factorizations and the transitivity. The reduced system is from
`PARKDEGEN.theorem_generic`. The count is `count_int`: for `j = v ≥ 0` the count is `(kh+1)^(dim E)`, `E` the `x` with `ω^v w x = x`, that is, the eigenspace of `w` for `ω^(-v)`; for `j = -v` the maps
`w g^(-v)` and `w⁻¹ g^v` fix the same elements, because `g` commutes with `W`, and the eigenspace of `w⁻¹` for `ω^(-v)` is that of `w` for `ω^v`. As `w` has finite order it is semisimple, so the dimension of
the eigenspace is the multiplicity in the characteristic polynomial (`mult_eq`).
FIDELITY. The multiplicity is the root multiplicity of the characteristic polynomial. "Reduced" is `PARKDEGEN.RedSys`: 1 is not an eigenvalue of `dT(x)` at a fixed point. Two factorizations are in one braid orbit:
`BraidEq`, the equivalence relation that the braid moves generate. The number of factorizations is an equation in ℚ. No difference to the print except the order of the lists (see above). -/
theorem intro_duality (S : DualData W d ds h) (m : ℕ) {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * h)) :
    (∃ c : W, Galois.IsEig c (ω ^ (-((m + 1 : ℕ) : ℤ)))) ∧
    (∀ c c' : W, Galois.IsEig c (ω ^ (-((m + 1 : ℕ) : ℤ))) → Galois.IsEig c' (ω ^ (-((m + 1 : ℕ) : ℤ))) → IsConj c c') ∧
    ∀ c : W, Galois.IsEig c (ω ^ (-((m + 1 : ℕ) : ℤ))) →
      rlen c = n ∧
      (∃ T : PARKDEGEN.EqMaps W ((m + 1) * h + 1), T ∈ PARKDEGEN.RedSys W ((m + 1) * h + 1)) ∧
      (∀ T ∈ PARKDEGEN.RedSys W ((m + 1) * h + 1), Iso c m ω T.1) ∧
      (∀ (w : W) (j : ℤ), Set.ncard {a | a ∈ LPark c (m + 1) ∧ lact w ((rot c ^ j) a) = a} = ((m + 1) * h + 1) ^ (mat w).charpoly.rootMultiplicity (ω ^ (-j))) ∧
      (Set.ncard {t : Fin n → W | (∀ i, IsRefl (t i)) ∧ (List.ofFn t).prod = c} : ℚ) = n.factorial * h ^ n / Nat.card W ∧
      ∀ t t' : Fin n → W, (∀ i, IsRefl (t i)) → (List.ofFn t).prod = c → (∀ i, IsRefl (t' i)) → (List.ofFn t').prod = c → BraidEq (List.ofFn t) (List.ofFn t') := by
  have hP := WellGen.parkingSpaces_of_duality S.crg S.isDual
  have hr := prim_inv S.pos hω
  have hfin := S.fin.finite
  simp only [_root_.zpow_neg, zpow_natCast]
  have hreg : ∀ {c : W}, Galois.IsEig c (ω ^ (m + 1))⁻¹ → WellGen.IsRegEl c (ω ^ (m + 1))⁻¹ := fun hc => (WellGen.regFor S.crg _ _).mp (S.reg hr hc)
  refine ⟨?_, fun c c' hc hc' => ?_, fun c hc => ⟨hP.length _ hr c (hreg hc), ?_, fun T hT => ?_, fun w j => ?_, ?_, hP.orbit _ hr c (hreg hc)⟩⟩
  · obtain ⟨c, hc⟩ := hP.regular' m ω hω
    exact ⟨c, Galois.eig_of_reg S.fin ((WellGen.regFor S.crg _ _).mpr hc)⟩
  · obtain ⟨w, hw⟩ := hP.conj _ hr c c' (hreg hc) (hreg hc')
    exact isConj_iff.mpr ⟨w, hw.symm⟩
  · exact (PARKDEGEN.theorem_generic S.crg S.pos S.deg S.codeg ⟨1, S.dual⟩ m).2
  · exact hP.parking m ω hω c (hreg hc) T.1 ((PARKDEGEN.mem_redSys T).mp hT)
  · rw [count_int S.fin S.isDual m hω (S.reg hr hc), _root_.zpow_neg]
  · have h1 := hP.count _ hr c (hreg hc)
    rw [eq_div_iff (by exact_mod_cast Nat.card_pos.ne')]
    exact_mod_cast h1

/-- **Theorem `intro:thm:all`, the last sentence**: statements (1) and (2) for all `W`, `c`, `ω` of Theorem `intro:thm:duality`. Source:
HAND PROOF. `c` has the eigenvalue `ω^(-k)`, a primitive root of unity of order `h`; by `Galois.reg_of_eig` it has an eigenvector for it on no mirror; now `PARKDEGEN.theorem_generic` and `PARKDEGEN.theorem_every`.
FIDELITY. `ZOpen`: the set of the points at which one of a family of polynomial functions is not 0. `mult T v` is the dimension of the local ring of the fixed point equations at `v`. No difference. -/
theorem intro_all_duality (S : DualData W d ds h) (m : ℕ) :
    (GSTRONG.ZOpen (PARKDEGEN.RedSys W ((m + 1) * h + 1)) ∧ (PARKDEGEN.RedSys W ((m + 1) * h + 1)).Nonempty) ∧
    ∀ {ω : ℂ}, IsPrimitiveRoot ω ((m + 1) * h) → ∀ {c : W}, Galois.IsEig c (ω ^ (-((m + 1 : ℕ) : ℤ))) → ∀ T, PARKDEGEN.IsSystem W ((m + 1) * h + 1) T →
      ∃ Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ, Set.MapsTo Φ (LPark c (m + 1)) (VT T) ∧ Set.SurjOn Φ (LPark c (m + 1)) (VT T) ∧
        (∀ w : W, ∀ a ∈ LPark c (m + 1), Φ (lact w a) = mat w *ᵥ Φ a) ∧ (∀ a ∈ LPark c (m + 1), Φ (rot c a) = ω • Φ a) ∧
        ∀ v ∈ VT T, {a | a ∈ LPark c (m + 1) ∧ Φ a = v}.ncard = PARKDEGEN.mult T v := by
  refine ⟨PARKDEGEN.theorem_generic S.crg S.pos S.deg S.codeg ⟨1, S.dual⟩ m, fun {ω} hω {c} hc T hT => ?_⟩
  rw [_root_.zpow_neg, zpow_natCast] at hc
  exact PARKDEGEN.theorem_every S.crg S.pos S.deg S.codeg ⟨1, S.dual⟩ m hω ((WellGen.regFor S.crg _ _).mp (S.reg (prim_inv S.pos hω) hc)) hT

end duality2

section sieving

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {d ds : Fin n → ℕ} {h : ℕ}

/-- **Theorem `intro:thm:sieving`.** Source: In plain words: `W` satisfies (D), `k ≥ 1`, `c` has the eigenvalue `exp(-2πi/h)`. Then `|NC^(k)| = Cat^(k)(1)`; the power `j` of the first rotation
fixes `Cat^(k)(ω^j)` tuples, `ω = exp(2πi/(kh))`; the power `j` of the second one fixes `Cat^(k)(η^j)` tuples, `η = exp(2πi/((k+1)h))`.
HAND PROOF. `c` has an eigenvector on no mirror (`Galois.reg_of_eig`). The theorems `Sieve.csp_two` (the quotient is one polynomial `P`), `Sieve.csp_three` and `Sieve.csp_four` give the rest; `j = 0` in the last
one is the first statement.
FIDELITY. `Cat^(k)(q)` is the one polynomial `P` with `P ∏ (1 - q^(d_i)) = ∏ (1 - q^(kh+d_i))`; the coefficients are natural numbers. `rotT c` is the first rotation, `Sieve.rotH c` the second one. No difference. -/
theorem intro_sieving (S : DualData W d ds h) {c : W} (hc : Galois.IsEig c (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹) (m : ℕ) :
    ∃ P : Polynomial ℕ, (∀ P' : Polynomial ℕ, Sieve.IsCat d h (m + 1) P' ↔ P' = P) ∧
      ((Sieve.NC c (m + 1)).ncard : ℂ) = P.eval₂ (Nat.castRingHom ℂ) 1 ∧
      (∀ j : ℤ, ({v | v ∈ Sieve.NC c (m + 1) ∧ (rotT c ^ j) v = v}.ncard : ℂ) = P.eval₂ (Nat.castRingHom ℂ) (Complex.exp (2 * Real.pi * Complex.I / ((m + 1) * h : ℕ)) ^ j)) ∧
      ∀ j : ℤ, ({v | v ∈ Sieve.NC c (m + 1) ∧ (Sieve.rotH c ^ j) v = v}.ncard : ℂ) = P.eval₂ (Nat.castRingHom ℂ) (Complex.exp (2 * Real.pi * Complex.I / ((m + 1 + 1) * h : ℕ)) ^ j) := by
  have hh := S.pos
  have hp := Complex.isPrimitiveRoot_exp h hh.ne'
  have hr : ∃ ρ, IsPrimitiveRoot ρ h ∧ WellGen.IsRegEl c ρ := ⟨_, hp.inv, (WellGen.regFor S.crg _ _).mp (S.reg hp.inv hc)⟩
  obtain ⟨P, hP, hu⟩ := Sieve.csp_two S.crg S.isDual S.deg (m + 1)
  have h4 : ∀ j : ℤ, ({v | v ∈ Sieve.NC c (m + 1) ∧ (Sieve.rotH c ^ j) v = v}.ncard : ℂ) = P.eval₂ (Nat.castRingHom ℂ) (Complex.exp (2 * Real.pi * Complex.I / ((m + 1 + 1) * h : ℕ)) ^ j) :=
    fun j => Sieve.csp_four S.crg S.isDual S.deg hr (m + 1) (Complex.isPrimitiveRoot_exp _ (Nat.mul_pos (Nat.succ_pos _) hh).ne') hP j
  refine ⟨P, fun P' => ⟨fun h' => hu P' h', fun h' => h' ▸ hP⟩, ?_, fun j => (Sieve.csp_three S.crg S.isDual S.deg hr m (Complex.isPrimitiveRoot_exp _ (Nat.mul_pos (Nat.succ_pos _) hh).ne') hP j).1, h4⟩
  simpa using h4 0

end sieving

section roots

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {d ds : Fin n → ℕ} {h : ℕ}

/-- only one codegree is `0` -/
theorem codeg_zero_unique (hW : IsFinIrr W) {f : Fin n → MvPolynomial (Fin n) ℂ} {d' : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds' : Fin n → ℕ}
    (hf : BasicInv W f d') (hθ : BasicFields W f θ ds') {v : Fin n → ℂ} (hv : ∀ w : W, mat w *ᵥ v = v → w = 1) {l l' : Fin n} (h7 : ds' l = 0) (h8 : ds' l' = 0) : l = l' := by
  by_contra hne
  have := Printed.nontriv_vec hW
  obtain ⟨a, ha⟩ := schur_field hW hθ l h7
  obtain ⟨b, hb⟩ := schur_field hW hθ l' h8
  have hli := ((Printed.lemma_average hW.finite hf hθ v).2.2.2.1.mpr hv).1
  have e1 : (fun s => eval v (θ l s)) = a • v := funext fun s => by rw [ha]; simp
  have e2 : (fun s => eval v (θ l' s)) = b • v := funext fun s => by rw [hb]; simp
  have h11 : a ≠ 0 := fun h0 => hli.ne_zero l (by rw [e1, h0, zero_smul])
  have hinj : Function.Injective ![l, l'] := by
    intro x y hxy
    fin_cases x <;> fin_cases y
    · rfl
    · exact absurd hxy hne
    · exact absurd hxy.symm hne
    · rfl
  have h12 := LinearIndependent.pair_iff.mp (hli.comp ![l, l'] hinj |> fun h => by
    have e : ((fun j => fun s => eval v (θ j s)) ∘ ![l, l']) = ![fun s => eval v (θ l s), fun s => eval v (θ l' s)] := by
      funext x; fin_cases x <;> rfl
    rwa [e] at h) b (-a) (by rw [e1, e2, smul_smul, smul_smul, ← add_smul, neg_mul, mul_comm b a, add_neg_cancel, zero_smul])
  exact h11 (neg_eq_zero.mp h12.2)

theorem prod_roots (μ : Fin n → ℂ) : (∏ l, (Polynomial.X - Polynomial.C (μ l))).roots = Finset.univ.val.map μ := by
  have : (∏ l, (Polynomial.X - Polynomial.C (μ l))) = ((Finset.univ.val.map μ).map fun a => Polynomial.X - Polynomial.C a).prod := by rw [Multiset.map_map]; rfl
  rw [this, Polynomial.roots_multiset_prod_X_sub_C]

open Classical in
theorem count_eq {μ ν : Fin n → ℂ} (h : ∏ l, (Polynomial.X - Polynomial.C (μ l)) = ∏ l, (Polynomial.X - Polynomial.C (ν l))) (a : ℂ) :
    (Finset.univ.filter fun l => a = μ l).card = (Finset.univ.filter fun l => a = ν l).card := by
  have h2 := congrArg (fun p => p.roots.count a) h
  simp only [prod_roots, Multiset.count_map] at h2
  exact h2

/-- `η^(1-a) = η` for a primitive `h`-th root `η` and `0 < a ≤ h` only for `a = h` -/
theorem top_of {η : ℂ} {h a : ℕ} (hη : IsPrimitiveRoot η h) (h0 : η ≠ 0) (ha : 0 < a) (hl : η = η⁻¹ ^ (a - 1)) : h ≤ a := by
  obtain ⟨t, rfl⟩ : ∃ t, a = t + 1 := ⟨a - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hl
  refine Nat.le_of_dvd ha ((hη.pow_eq_one_iff_dvd _).mp ?_)
  calc η ^ (t + 1) = η ^ t * η := pow_succ _ _
    _ = η ^ t * η⁻¹ ^ t := congrArg (η ^ t * ·) hl
    _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ h0, one_pow]

/-- if `d_i - 1` is prime to `h`, then no other degree is equal to `d_i` -/
theorem exp_inj (S : DualData W d ds h) {i j : Fin n} (hi : Nat.Coprime (d i - 1) h) (hij : d i = d j) : i = j := by
  classical
  have hh := S.pos
  obtain ⟨f, d', θ, ds', hf, hθ, hdu⟩ := S.isDual
  obtain ⟨σ, hσ⟩ := degrees_perm S.crg ⟨f, hf⟩ S.deg
  have hz := Galois.ze_prim hh
  obtain ⟨c, hc⟩ := Galois.reg_exists S.fin S.isDual
  have hη : IsPrimitiveRoot (Galois.ze h ^ (d i - 1)) h := hz.pow_of_coprime _ hi
  have he : Galois.IsEig c (Galois.ze h ^ (d i - 1)) := (Galois.isEig_iff_deg S.fin hh hf hθ hc _).mpr ⟨σ i, by rw [hσ]⟩
  obtain ⟨J, hJ⟩ := Galois.diag_form S.fin.finite hf hθ (hz.ne_zero hh.ne') hc
  generalize hηe : Galois.ze h ^ (d i - 1) = η at hη he
  have hη0 : η ≠ 0 := hη.ne_zero hh.ne'
  obtain ⟨J', hJ'⟩ := Galois.diag_form S.fin.finite hf hθ (inv_ne_zero hη0) (c := c) (by rw [inv_inv]; exact S.reg hη he)
  have h2 := count_eq ((Galois.charpoly_diag hJ).symm.trans (Galois.charpoly_diag hJ')) η
  have h3 : ∀ l, η = η⁻¹ ^ (d' l - 1) → ds' l = 0 := fun l hl => by
    have h4 := top_of hη hη0 (ComplexParking.deg_pos S.fin.finite hf hθ l) hl
    have h5 := hdu l; omega
  obtain ⟨v, hv, -⟩ := hc
  have h13 : (Finset.univ.filter fun l => η = η⁻¹ ^ (d' l - 1)).card ≤ 1 :=
    Finset.card_le_one.mpr fun x hx y hy => codeg_zero_unique S.fin hf hθ hv (h3 x (Finset.mem_filter.mp hx).2) (h3 y (Finset.mem_filter.mp hy).2)
  rw [← h2] at h13
  exact σ.injective (Finset.card_le_one.mp h13 (σ i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hσ, hηe]⟩) (σ j)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hσ, ← hij, hηe]⟩))

/-- The set `U_W` of the residues `d*_i + 1` that are prime to `h` has as many elements as there are exponents `d_i - 1` prime to `h`. (`d*_i + 1 = -(d_i - 1)` modulo `h`, and `exp_inj`.) -/
theorem card_exp (S : DualData W d ds h) :
    Set.ncard {u : (ZMod h)ˣ | ∃ i, (u : ZMod h) = (ds i : ZMod h) + 1} = (Finset.univ.filter fun i => Nat.Coprime (d i - 1) h).card := by
  classical
  have hh := S.pos
  have : NeZero h := ⟨hh.ne'⟩
  have hge : ∀ i, 1 ≤ d i := fun i => by
    obtain ⟨f, hf⟩ := S.deg
    obtain ⟨f', d', θ, ds', hf', hθ, -⟩ := S.isDual
    obtain ⟨σ, hσ⟩ := degrees_perm S.crg ⟨f', hf'⟩ S.deg
    rw [hσ]; exact ComplexParking.deg_pos S.fin.finite hf' hθ _
  -- `ds_i + 1 = -(d_i - 1)` modulo `h`
  have hneg : ∀ i, (ds i : ZMod h) + 1 = -((d i - 1 : ℕ) : ZMod h) := fun i => by
    have h1 : ((d i : ℕ) : ZMod h) + (ds i : ZMod h) = 0 := by rw [← Nat.cast_add, S.dual i, ZMod.natCast_self]
    rw [Nat.cast_sub (hge i), Nat.cast_one, neg_sub, ← eq_neg_of_add_eq_zero_right h1 |>.symm]; ring
  symm
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun i hi => -ZMod.unitOfCoprime (d i - 1) (Finset.mem_filter.mp hi).2) ?_ ?_ ?_
  · intro i hi
    exact ⟨i, by rw [hneg, Units.val_neg, ZMod.coe_unitOfCoprime]⟩
  · intro i j hi hj hij
    have h1 := congrArg Units.val (neg_injective hij)
    rw [ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime, ZMod.natCast_eq_natCast_iff'] at h1
    have h2 := S.dual i; have h3 := S.dual j; have h4 := hge i; have h5 := hge j
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    exact exp_inj S (Finset.mem_filter.mp hi).2 (by omega)
  · rintro u ⟨i, hi⟩
    have h1 : ((d i - 1 : ℕ) : ZMod h) = ((-u : (ZMod h)ˣ) : ZMod h) := by rw [Units.val_neg, hi, hneg, neg_neg]
    have h2 : Nat.Coprime (d i - 1) h := (ZMod.isUnit_iff_coprime _ _).mp (h1 ▸ (-u).isUnit)
    refine ⟨i, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩), ?_⟩
    rw [neg_eq_iff_eq_neg]
    exact Units.ext (by rw [ZMod.coe_unitOfCoprime, h1])

/-- **Theorem `intro:thm:roots`.** Source: In plain words: `W` satisfies (D), `c` has the eigenvalue `exp(-2πi/h)`, `k ≥ 1`, `u` is prime to `kh`, `ω = exp(2πiu/(kh))`. Equivalent are:
(1) every reduced system has the bijection with `Park_c(k)` for `ω` and `g`; (2) `c` and `c^u` are conjugate; (3) `u ≡ d*_i + 1` modulo `h` for some `i`, and for real `W` this says that `u` is congruent to an
exponent; (4) `ℚ_W ⊂ ℚ(ζ)`, and `ζ ↦ ζ^u` fixes `ℚ_W`. The degree of `ℚ_W` is `φ(h)` divided by the number of the `d_i - 1` prime to `h`.
HAND PROOF. `c` has an eigenvector on no mirror (`Galois.reg_of_eig`), so the theorem `Galois.roots_main` gives the equivalences, and `Galois.real_exponents` the real case. By `Galois.galois_three`,
`[ℚ_W : ℚ] |U_W| = φ(h)`, `U_W` the set of the residues `d*_i + 1` prime to `h`. These are the `-(d_i - 1)`. They are different for different `i` (`exp_inj`): let `d_i = d_j` with `d_i - 1` prime to `h`, and put
`η = ζ^(d_i-1)`, a primitive root of unity of order `h`. A `ζ⁻¹`-regular `c` has the eigenvalues `ζ^(d_l-1)`, so `η` occurs at least twice if `i ≠ j`. But `c` has the eigenvalue `η`, so it is `η`-regular, and its
eigenvalues are also the numbers `η^(1-d_l)`; this is `η` only if `h` divides `d_l`, so `d_l = h` and `d*_l = 0`, and only one codegree is 0 (`codeg_zero_unique`: such a basic field is a multiple of the identity, and the
basic fields are linearly independent at a regular point). So `i = j`.
FIDELITY. The sentence "for real `W`" is the second clause; `IsRealGroup W`: `W` is conjugate in `GL_n(ℂ)` to a group of real matrices. The degree formula is an equation in ℚ and does not use `c`. No difference. -/
theorem intro_roots (S : DualData W d ds h) :
    (∀ {c : W}, Galois.IsEig c (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ → ∀ (m : ℕ) {u : ℤ}, IsCoprime u (((m + 1) * h : ℕ) : ℤ) →
      List.TFAE [
        ∀ T ∈ PARKDEGEN.RedSys W ((m + 1) * h + 1), Iso c m (Complex.exp (2 * Real.pi * Complex.I * u / ((m + 1) * h : ℕ))) T.1,
        IsConj c (c ^ u),
        ∃ i, u ≡ (ds i : ℤ) + 1 [ZMOD (h : ℤ)],
        Galois.FixesQW W h u]) ∧
    (Galois.IsRealGroup W → ∀ u : ℤ, (∃ i, u ≡ (ds i : ℤ) + 1 [ZMOD (h : ℤ)]) ↔ ∃ i, u ≡ (d i : ℤ) - 1 [ZMOD (h : ℤ)]) ∧
    (finrank ℚ (Galois.QW W) : ℚ) = h.totient / (Finset.univ.filter fun i => Nat.Coprime (d i - 1) h).card := by
  have hh := S.pos
  refine ⟨fun {c} hc m u hu => ?_, fun hR u => Galois.real_exponents S.crg S.isDual S.deg S.codeg hR u, ?_⟩
  · have hr := (WellGen.regFor S.crg _ _).mp (S.reg (Complex.isPrimitiveRoot_exp h hh.ne').inv hc)
    have key := Galois.roots_main S.crg S.isDual S.codeg hr m hu
    have e1 : Complex.exp (2 * Real.pi * Complex.I * u / ((m + 1) * h : ℕ)) = om (m + 1) h ^ u := by
      rw [om, ← Complex.exp_int_mul]; congr 1; push_cast; ring
    rw [e1]
    have k1 : (∀ T ∈ PARKDEGEN.RedSys W ((m + 1) * h + 1), Iso c m (om (m + 1) h ^ u) T.1) ↔ Galois.BijAll h m c (om (m + 1) h ^ u) :=
      ⟨fun H T hT => H ⟨T, hT.hom, hT.equiv⟩ ((PARKDEGEN.mem_redSys _).mpr hT), fun H T hT => H T.1 ((PARKDEGEN.mem_redSys T).mp hT)⟩
    have k2 : IsConj c (c ^ u) ↔ IsConj (c ^ u) c := isConj_comm
    tfae_have 1 ↔ 2 := by rw [k1, k2]; exact key.out 1 4
    tfae_have 2 ↔ 3 := by rw [k2]; exact key.out 4 6
    tfae_have 2 ↔ 4 := by rw [k2]; exact key.out 4 5
    tfae_finish
  · have h1 := (Galois.galois_three S.crg S.isDual S.codeg).1
    rw [card_exp S] at h1
    have h2 : (Finset.univ.filter fun i => Nat.Coprime (d i - 1) h).card ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at h1; exact (Nat.totient_pos.mpr hh).ne h1
    rw [eq_div_iff (by exact_mod_cast h2)]
    exact_mod_cast h1

end roots

section real

variable {n : ℕ} (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)))

/-- a system of degree `D`: a homogeneous map `T : V → V` of degree `D` over `ℂ` that commutes with `W` and has the only zero `0` -/
def IsSys (D : ℕ) (T : Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  T ∈ GSTRONG.HomW W D ∧ ∀ x : Fin n → ℂ, (∀ i, eval x (T i) = 0) → x = 0

/-- reduced: each fixed point is simple, that is, `1` is not an eigenvalue of `dT(x)` -/
def Reduced (T : Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ x ∈ VT T, ∀ u : Fin n → ℂ, (Matrix.of fun i j => eval x (pderiv j (T i))) *ᵥ u = u → u = 0

variable {W}

/-- `ω = exp(2 π i / (k h))`, `k = m + 1`, `h` the order of `c` -/
def omR (c : W) (m : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (((m + 1 : ℕ) : ℂ) * orderOf c))

/-- a bijection `V^T → Park_c(k)`, `k = m + 1`, that commutes with `W` and carries the multiplication by `ω` to `g` -/
def IsoR (c : W) (m : ℕ) (T : Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ Φ : (Fin n → ℂ) → Set W × (Fin (m + 2) → W), Set.BijOn Φ (VT T) (C86.RPark W c (m + 1)) ∧
    (∀ w : W, ∀ x ∈ VT T, C86.cM W w *ᵥ x ∈ VT T ∧ Φ (C86.cM W w *ᵥ x) = lact w (Φ x)) ∧
    ∀ x ∈ VT T, omR c m • x ∈ VT T ∧ Φ (omR c m • x) = rot c (Φ x)

theorem isoR_iff (c : W) (m : ℕ) (T : Fin n → MvPolynomial (Fin n) ℂ) : IsoR c m T ↔ GSTRONG.ParkIso W c m T := by
  unfold IsoR GSTRONG.ParkIso; rw [GSTRONG.VT_eq]; rfl

theorem reduced_iff_det (T : Fin n → MvPolynomial (Fin n) ℂ) : Reduced T ↔ ∀ x ∈ C86.VT T, (Matrix.of fun i j => eval x (pderiv j (T i - X i))).det ≠ 0 := by
  rw [GSTRONG.VT_eq]; exact forall₂_congr fun x _ => PARKDEGEN.det_iff T x

theorem two_le {c : W} (hW : NCCount.IsFinIrrRefl W) (m : ℕ) : 2 ≤ (m + 1) * orderOf c + 1 := by
  have h1 := HXP6R95Aux.order_pos hW c
  have h2 : 0 < (m + 1) * orderOf c := Nat.mul_pos (Nat.succ_pos m) h1
  omega

theorem mem_RR_iff {c : W} (hW : NCCount.IsFinIrrRefl W) (m : ℕ) (T : GSTRONG.HomW W ((m + 1) * orderOf c + 1)) :
    T ∈ GSTRONG.RR W ((m + 1) * orderOf c + 1) ↔ IsSys W ((m + 1) * orderOf c + 1) T.1 ∧ Reduced T.1 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨T.2, h1⟩, (reduced_iff_det _).mpr ((GSTRONG.reduced_iff (two_le hW m) T.2.1 h1).mp h2)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.2, (GSTRONG.reduced_iff (two_le hW m) T.2.1 h1.2).mpr ((reduced_iff_det _).mp h2)⟩

theorem choice_iff (c : W) (m : ℕ) (T : Fin n → MvPolynomial (Fin n) ℂ) : PARKSTRONG.Choice W c m T ↔ IsSys W ((m + 1) * orderOf c + 1) T :=
  ⟨fun h => ⟨⟨h.hom, h.equiv⟩, h.zero⟩, fun h => ⟨h.1.1, h.2, C86.finite_quot h.2, h.1.2⟩⟩

/-- the pairs for `W` and the pairs for its group of complex matrices -/
def PsE (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (k : ℕ) : (Set W × (Fin k → W)) ≃ (Set (cx W) × (Fin k → cx W)) := Equiv.ofBijective Ps ⟨Ps_inj, Ps_surj⟩

theorem Ps_rot (c : W) {m : ℕ} (j : ℤ) (a : Set W × (Fin (m + 2) → W)) : Ps ((rot c ^ j) a) = (rot (e W c) ^ j) (Ps a) := by
  have h1 : (PsE W (m + 2)).permCongrHom (rot c) = rot (e W c) := Equiv.ext fun b => by
    obtain ⟨b, rfl⟩ := (PsE W (m + 2)).surjective b
    change Ps (rot c ((PsE W (m + 2)).symm (PsE W (m + 2) b))) = _
    rw [Equiv.symm_apply_apply]; exact Ps_gen c b
  rw [← h1, ← map_zpow]
  change _ = Ps ((rot c ^ j) ((PsE W (m + 2)).symm (PsE W (m + 2) a)))
  rw [Equiv.symm_apply_apply]

theorem mult_conj (w : W) (μ : ℂ) : (C86.cM W w).charpoly.rootMultiplicity ((starRingEnd ℂ) μ) = (C86.cM W w).charpoly.rootMultiplicity μ := by
  have h1 : (C86.cM W w).map (starRingEnd ℂ) = C86.cM W w := by
    ext i j; exact Complex.conj_ofReal _
  have h2 : (C86.cM W w).charpoly.map (starRingEnd ℂ) = (C86.cM W w).charpoly := by rw [← Matrix.charpoly_map, h1]
  conv_lhs => rw [← h2]
  exact (Polynomial.eq_rootMultiplicity_map (starRingEnd ℂ).injective μ).symm

theorem mult_neg (c w : W) (m : ℕ) (j : ℤ) : (C86.cM W w).charpoly.rootMultiplicity (omR c m ^ j) = (C86.cM W w).charpoly.rootMultiplicity (omR c m ^ (-j)) := by
  rw [← mult_conj w (omR c m ^ j)]
  congr 1
  have h := HXP6R95Aux.conj_ze (h := (m + 1) * orderOf c) j
  rw [_root_.zpow_neg]
  unfold omR
  push_cast at h ⊢
  exact h

/-- the count for a real group: `W` and its group of complex matrices have the same parking functions (`Ps`), and the eigenvalues `ω^j` and `ω^(-j)` have the same multiplicity (`mult_neg`) -/
theorem count_real {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (m : ℕ) (w : W) (j : ℤ) :
    Set.ncard {a | a ∈ C86.RPark W c (m + 1) ∧ lact w ((rot c ^ j) a) = a} = ((m + 1) * orderOf c + 1) ^ (C86.cM W w).charpoly.rootMultiplicity (omR c m ^ j) := by
  have hG := (HXP6R95Aux.crg hW hc).toIsFinIrr
  have hh := HXP6R95Aux.order_pos hW c
  have hr : IsRegFor (cx W) (e W c) (om (m + 1) (orderOf c) ^ (m + 1))⁻¹ := by
    rw [Galois.om_pow_eq hh]; exact (WellGen.regFor (HXP6R95Aux.crg hW hc) _ _).mpr (HXP6R95Aux.regular hW hc)
  have h1 := count_int hG (HXP6R95Aux.dual hW hc) m (Galois.om_prim hh m) hr (e W w) j
  rw [mat_e, ← C86.cM_eq] at h1
  rw [mult_neg]
  refine Eq.trans ?_ h1
  rw [← Set.ncard_image_of_injective _ (Ps_inj (W := W))]
  congr 1; ext b
  constructor
  · rintro ⟨a, ⟨h2, h3⟩, rfl⟩
    refine ⟨(mem_park hW hc _ a).mpr h2, ?_⟩
    rw [← Ps_rot]; exact (Ps_act w _).symm.trans (congrArg Ps h3)
  · rintro ⟨h2, h3⟩
    obtain ⟨a, rfl⟩ := Ps_surj b
    refine ⟨a, ⟨(mem_park hW hc _ a).mp h2, Ps_inj ?_⟩, rfl⟩
    rw [← Ps_rot] at h3; exact (Ps_act w _).trans h3

/-- **Theorem `intro:thm:main`.** Source: In plain words: for a finite irreducible real reflection group `W`, a Coxeter element `c`, `k ≥ 1`, `ω = exp(2πi/(kh))`: (1) a reduced system of
degree `kh+1` exists; (2) for every reduced system there is a bijection `V^T → Park_c(k)` that commutes with `W` and carries `ω` to `g`; (3) `w g^j` fixes `(kh+1)^m` elements of `Park_c(k)`, `m` the multiplicity of
the eigenvalue `ω^j` of `w`; the eigenvalues `ω^j` and `ω^(-j)` have the same multiplicity.
HAND PROOF. (1) and (2) are the `GSTRONG.unit_RR_open` and `GSTRONG.unit_GSTRONG`; there "reduced" says that the ring of the equations `T(x) = x` is reduced, which is the same as simple fixed points
(`GSTRONG.reduced_iff`). (3): the complexified group satisfies (D), and `c` has an eigenvector for `exp(-2πi/h) = ω^(-k)` on no mirror; `count_int` gives the count with the multiplicity of `ω^(-j)`. The matrix of `w` is
real, so its characteristic polynomial is real, and the conjugate numbers `ω^j` and `ω^(-j)` have the same multiplicity.
FIDELITY. The first clause says that the sum of the lengths in the definition of `Park_c(k)`, which Lean compares with the length of `c`, is `n`, as printed. `W` acts on `ℂ^n` by the matrices `cM W w` of an orthonormal
basis. The multiplicity is the root multiplicity of the characteristic polynomial. No difference. -/
theorem intro_main {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (m : ℕ) :
    NCCount.refLen W c = n ∧
    (∃ T, IsSys W ((m + 1) * orderOf c + 1) T ∧ Reduced T) ∧
    (∀ T, IsSys W ((m + 1) * orderOf c + 1) T → Reduced T → IsoR c m T) ∧
    (∀ (w : W) (j : ℤ), Set.ncard {a | a ∈ C86.RPark W c (m + 1) ∧ lact w ((rot c ^ j) a) = a} =
      ((m + 1) * orderOf c + 1) ^ (C86.cM W w).charpoly.rootMultiplicity (omR c m ^ j)) ∧
    ∀ (w : W) (j : ℤ), (C86.cM W w).charpoly.rootMultiplicity (omR c m ^ j) = (C86.cM W w).charpoly.rootMultiplicity (omR c m ^ (-j)) := by
  refine ⟨(C86.exists_points hW hc 0).1, ?_, fun T h1 h2 => ?_, count_real hW hc m, fun w j => mult_neg c w m j⟩
  · obtain ⟨T, hT⟩ := (GSTRONG.unit_RR_open W c m hW hc).2
    exact ⟨T.1, (mem_RR_iff hW m T).mp hT⟩
  · exact (isoR_iff c m T).mpr ((GSTRONG.unit_GSTRONG W c m hW hc).1 ⟨T, h1.1⟩ ((mem_RR_iff hW m ⟨T, h1.1⟩).mpr ⟨h1, h2⟩))

/-- the bijection for every system: the `PARKSTRONGBIJ.strongBij_iff` in the words of this file -/
theorem strongIso_iff {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (m : ℕ) :
    (∀ T, IsSys W ((m + 1) * orderOf c + 1) T → IsoR c m T) ↔ n = 1 ∨ (n = 2 ∧ m + 1 = 1) ∨ (n = 2 ∧ m + 1 = 2 ∧ Odd (orderOf c)) := by
  refine Iff.trans ?_ (PARKSTRONGBIJ.strongBij_iff W c m hW hc)
  exact forall_congr' fun T => by rw [choice_iff, isoR_iff]

/-- every system is reduced: the `PARKRANGE.range_simple` in the words of this file -/
theorem strongRed_iff {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (m : ℕ) :
    (∀ T, IsSys W ((m + 1) * orderOf c + 1) T → Reduced T) ↔ n = 1 ∨ (n = 2 ∧ m + 1 = 1) ∨ (n = 2 ∧ m + 1 = 2 ∧ Odd (orderOf c)) := by
  refine Iff.trans ?_ (PARKRANGE.range_simple W c m hW hc)
  exact forall_congr' fun T => by rw [choice_iff, reduced_iff_det]

/-- **Theorem `intro:thm:all`, statements (1), (2), (3)** for real groups; the last sentence is `intro_all_duality`. Source: In plain words: (1) the reduced systems are a non-empty Zariski open
subset of the space of the homogeneous equivariant maps of degree `kh+1`; (2) for every system there is a surjective map `Park_c(k) → V^T` that commutes with `W` and carries `g` to `ω`, with `mult(v)` elements over `v`;
(3) "every system has the bijection" is true if and only if `n = 1`, or `n = 2` and `k = 1`, or `n = 2`, `k = 2` and `h` is odd; the same for "every system is reduced".
HAND PROOF. (1) is `GSTRONG.unit_RR_open`, with the two forms of "reduced" identified (`mem_RR_iff`). (2) is `PARKDEGEN.real_every`. (3) is `PARKSTRONGBIJ.strongBij_iff` and `PARKRANGE.range_simple`; the
definition of a system also asks that the quotient by the forms has finite dimension, which follows from the only zero 0 (`choice_iff`).
FIDELITY. `ZOpen`: the points at which one of a family of polynomial functions is not 0. `mult T v` is the dimension of the local ring of the fixed point equations at `v`. No difference. -/
theorem intro_all {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (m : ℕ) :
    (GSTRONG.ZOpen {T : GSTRONG.HomW W ((m + 1) * orderOf c + 1) | IsSys W ((m + 1) * orderOf c + 1) T.1 ∧ Reduced T.1} ∧
      {T : GSTRONG.HomW W ((m + 1) * orderOf c + 1) | IsSys W ((m + 1) * orderOf c + 1) T.1 ∧ Reduced T.1}.Nonempty) ∧
    (∀ T, IsSys W ((m + 1) * orderOf c + 1) T →
      ∃ Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ, Set.MapsTo Φ (C86.RPark W c (m + 1)) (VT T) ∧ Set.SurjOn Φ (C86.RPark W c (m + 1)) (VT T) ∧
        (∀ w : W, ∀ a ∈ C86.RPark W c (m + 1), Φ (lact w a) = C86.cM W w *ᵥ Φ a) ∧ (∀ a ∈ C86.RPark W c (m + 1), Φ (rot c a) = omR c m • Φ a) ∧
        ∀ v ∈ VT T, {a | a ∈ C86.RPark W c (m + 1) ∧ Φ a = v}.ncard = PARKDEGEN.mult T v) ∧
    ((∀ T, IsSys W ((m + 1) * orderOf c + 1) T → IsoR c m T) ↔ n = 1 ∨ (n = 2 ∧ m + 1 = 1) ∨ (n = 2 ∧ m + 1 = 2 ∧ Odd (orderOf c))) ∧
    ((∀ T, IsSys W ((m + 1) * orderOf c + 1) T → Reduced T) ↔ n = 1 ∨ (n = 2 ∧ m + 1 = 1) ∨ (n = 2 ∧ m + 1 = 2 ∧ Odd (orderOf c))) := by
  have h1 : {T : GSTRONG.HomW W ((m + 1) * orderOf c + 1) | IsSys W ((m + 1) * orderOf c + 1) T.1 ∧ Reduced T.1} = GSTRONG.RR W ((m + 1) * orderOf c + 1) :=
    Set.ext fun T => (mem_RR_iff hW m T).symm
  rw [h1]
  exact ⟨GSTRONG.unit_RR_open W c m hW hc, fun T hT => PARKDEGEN.real_every W c m hW hc ⟨T, hT.1⟩ hT.2, strongIso_iff hW hc m, strongRed_iff hW hc m⟩

/-- **Theorem `strong:thm:range`.** Source: In plain words: "every system of `(W,k)` has the bijection with `Park_c(k)`" and "every system is reduced" are equivalent, and they hold if and only if `n = 1`,
or `n = 2` and `k = 1`, or `n = 2`, `k = 2` and `h` is odd. HAND PROOF. Both are equivalent to the condition on `(n, k, h)`, by the theorems `PARKSTRONGBIJ.strongBij_iff` and `PARKRANGE.range_simple`. FIDELITY. No difference. -/
theorem strong_range {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (m : ℕ) :
    ((∀ T, IsSys W ((m + 1) * orderOf c + 1) T → IsoR c m T) ↔ ∀ T, IsSys W ((m + 1) * orderOf c + 1) T → Reduced T) ∧
    ((∀ T, IsSys W ((m + 1) * orderOf c + 1) T → IsoR c m T) ↔ n = 1 ∨ (n = 2 ∧ m + 1 = 1) ∨ (n = 2 ∧ m + 1 = 2 ∧ Odd (orderOf c))) :=
  ⟨(strongIso_iff hW hc m).trans (strongRed_iff hW hc m).symm, strongIso_iff hW hc m⟩

/-- **Proposition `strong:prop:ranktwo`.** Source: In plain words: for `n = 1` every system is reduced; for `n = 2` every system is reduced if and only if `k = 1`, or `k = 2` and `h` is odd.
HAND PROOF. The cases `n = 1` and `n = 2` of `PARKRANGE.range_simple`. FIDELITY. No difference. -/
theorem strong_ranktwo {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (m : ℕ) :
    (n = 1 → ∀ T, IsSys W ((m + 1) * orderOf c + 1) T → Reduced T) ∧
    (n = 2 → ((∀ T, IsSys W ((m + 1) * orderOf c + 1) T → Reduced T) ↔ m + 1 = 1 ∨ (m + 1 = 2 ∧ Odd (orderOf c)))) :=
  ⟨fun h => (strongRed_iff hW hc m).mpr (Or.inl h), fun h => (strongRed_iff hW hc m).trans (by simp [h])⟩

end real

end PaperP
