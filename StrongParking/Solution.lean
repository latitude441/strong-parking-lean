/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import StrongParking.Challenge
import StrongParking.Statements

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Theorems 1.1 to 1.5, Theorem 12.9 with two local facts from its proof, and Corollary 12.10 of "The Strong Parking Conjecture for reflection groups".

This file proves the statements that Challenge.lean writes with Mathlib notions only. Each of them is, after its definitions are unfolded, the corresponding theorem in Statements.lean. The only definitions that do not agree by unfolding are records of properties, and for the introduction four lemmas compare them field by field: realGroup_of (finite irreducible real reflection groups), invariants_of (basic invariants of given degrees), fields_of (basic equivariant fields of given codegrees), and dual_of (condition (D): a finite irreducible complex reflection group with degrees d_i, codegrees d*_i and d_i + d*_i = h). With these, theorem_1_1 is intro_main, theorem_1_2 is intro_all, theorem_1_2_D is intro_all_duality, theorem_1_3 is intro_duality, theorem_1_4 is intro_roots and theorem_1_5 is intro_sieving. The mathematical reasons are the following. For the introduction k = m + 1.

theorem_1_1. Let W be real and c a Coxeter element of order h. (0) 1 is not an eigenvalue of c, so c fixes only 0. In a finite real reflection group the reflection length of an element is the codimension of its fixed space (Carter), so l(c) = n. The existence of a reduced system of degree k h + 1 comes from the openness and non-emptiness of the set of the reduced systems. For a reduced system T, the parking space theorem for reduced systems gives the bijection V^T -> Park_c(k). For the count, the complexified group satisfies (D), and c has an eigenvector for w^(-k) = exp(-2 pi i / h) on no mirror. The elements fixed by g^j followed by an element u of W correspond under the bijection to the fixed points of T in the subspace of the x with w^j u x = x, that is, in the eigenspace of u for w^(-j). The number is (k h + 1)^e with e the dimension of this space (count_int). An element of finite order is semisimple, so e is the multiplicity in the characteristic polynomial. The matrix of u is real, so the conjugate numbers w^j and w^(-j) have the same multiplicity.

theorem_1_2. (1) The reduced systems are the non-zero locus of polynomial functions on the space of the equivariant maps of degree k h + 1, and this locus is not empty. (2) For a system T that need not be reduced, one deforms T to reduced systems; the fixed points of the reduced systems that move to a fixed point v of T are mult(v) many, and the labels go over to the limit. This gives the surjection Park_c(k) -> V^T. (3) The two questions are the same one. A reduced system has the bijection by theorem_1_1. If T is not reduced, the multiplicities of its fixed points have the sum |Park_c(k)| = (k h + 1)^n and one of them is at least 2, so T has fewer fixed points than Park_c(k) has elements, and there is no bijection. So it is enough to find the pairs (W, k) for which every system is reduced.
n = 1: W is the group with the elements 1 and -1, h = 2, T = a x^(2k+1) with a not 0, and dT = 2k + 1 at each fixed point different from 0. So every system is reduced.
n = 2: W is the dihedral group of order 2h, h >= 3. In suitable coordinates x, y the basic invariants are f1 = x y and f2 = x^h + y^h, and each equivariant map is T = a1 (x, y) + a2 (y^(h-1), x^(h-1)) with invariant polynomials a1 of degree k h and a2 of degree (k-1) h + 2. Put beta = y T_1 - x T_2 = a2 (y^h - x^h). The lines through the fixed points different from 0 are the zero lines of beta. At a fixed point v the map dT(v) has the eigenvalue k h + 1 on v and an eigenvalue t on C^2/Cv, and the derivative of beta at v in a direction that is not on Cv is a non-zero multiple of t - 1. So T is reduced if and only if beta has only simple zero lines.
If k = 1, a2 is a multiple of f1. If k = 2 and h is odd, a2 is a multiple of f1 f2. The factor is not 0, because T would otherwise be a1 (x, y), with zeros different from 0. So beta is a multiple of x y (y^h - x^h) or of x y (y^(2h) - x^(2h)), and all its zero lines are simple.
In the other cases there is a system for which x = 0 is a multiple zero line of beta. If (k-1) h is even and k >= 2, take a1 = f2^k and a2 = f1^e with e = ((k-1) h + 2)/2 >= 2. If (k-1) h is odd and k >= 4, take a1 = f2^k + f1^(k h/2) and a2 = f2 f1^e with e = ((k-2) h + 2)/2 >= 2. A common zero of T_1 and T_2 different from 0 would be on a zero line of beta. On x = 0 and on y = 0 the other coordinate is a1 y or a1 x, not 0. On f2 = 0, with x y not 0, a1 is a power of f1, not 0. On y = u x with u^h = 1, T_1 is x^(k h + 1) times 2^k + u^(e-1) in the first case and times 2^k + 1 + 2 u^(e-1) in the second case, and these numbers are not 0. So 0 is the only zero.
n >= 3: for each k there is a system that is not reduced. This is the theorem not_reduced_exists of Statements.lean; its proof finds a linear form, not zero, on the space of the equivariant maps such that each system in its kernel has a fixed point that is not simple, and shows that the kernel contains a system. This case is used here by reference.

theorem_1_4. As c has an eigenvector for exp(-2 pi i / h) on no mirror, the theorem on Galois twists (Galois.roots_main) gives the equivalence of the four statements, and Galois.real_exponents gives the clause on real groups. For the degree: [Q_W : Q] times the number of the residues u in (Z/h)^* that fix Q_W is phi(h) (Galois.galois_three). These residues are the classes d*_i + 1 = -(d_i - 1) prime to h. They are different for different i: if d_i = d_j with d_i - 1 prime to h and i, j different, then the primitive root e = exp(2 pi i / h)^(d_i - 1) would be a double eigenvalue of c; but c is regular for e, so its eigenvalues are also the e^(1 - d_l), and e occurs only for d_l = h, that is, for codegree 0, which occurs once. So the number of the residues is the number of the i with d_i - 1 prime to h.

theorem_1_2_D. Here W has (D), w is a primitive root of unity of order k h, and c has the eigenvalue w^(-k), a primitive root of unity of order h. In a group with (D) such an element has an eigenvector for this eigenvalue on no mirror (Galois.reg_of_eig). So the two arguments of theorem_1_2 (1) and (2) apply without a change: they use only (D) and this eigenvector, and not that W is real.

theorem_1_3. Again let mu = w^(-k). (a) By the theory of Springer, for each primitive root of unity mu of order h some element of W has an eigenvector for mu on no mirror, and all elements with the eigenvalue mu are conjugate. (b) For such an element c the space of the fixed points is 0, so l(c) >= n; and c is a product of n reflections, so l(c) = n. (c) A reduced system exists, namely the system of the Lyashko-Looijenga map, whose fixed points have the labels in Park_c(k). This is the bijection for this one system and w = exp(2 pi i / (k h)); a field automorphism of C carries it to each other primitive root of unity. For any reduced system T each subgroup L of W x C_(kh) fixes (k h + 1)^(dim V^L) points of V^T, by the theorem of Bezout on the fixed space of L. The number does not depend on T, so by the lemma of Burnside all reduced systems have isomorphic sets of fixed points. (d) The elements of Park_c(k) that g^j followed by u fixes correspond to the fixed points x of T with w^j u x = x. These are the fixed points in the eigenspace of u for w^(-j), and their number is (k h + 1)^e. As u has finite order, e is the multiplicity in the characteristic polynomial. (e) The map from the points with n different roots to the sets of n different numbers is a covering of degree n! h^n / |W|, the product of the weights h, 2h, .., nh divided by the product of the degrees. The points over one set correspond to the factorizations of c into n reflections. This is the number. The space of the points with n different roots is connected, so the braid group is transitive on them, and its generators act by the moves on two neighbours.

theorem_1_5. The numbers d_i are the weights of the coordinates of a weighted homogeneous map with the only zero 0 and with the coordinate degrees k h + d_i. So the product of the (1 - q^(k h + d_i)) / (1 - q^(d_i)) is the Hilbert series of the quotient ring, a polynomial P with coefficients in the natural numbers; it is the only one, because the product of the 1 - q^(d_i) is not 0. The orbits of W on Park_c(k) are the elements of NC^(k), and the orbits of W on the fixed points of a reduced system are the zeros of the corresponding map on the quotient C^n; the bijection of theorem_1_3 carries g to the action of w with the weights d_i. For an action of a root of unity on the simple zeros of such a map, the number of the fixed zeros is the value of the Hilbert series at this root of unity. This gives P(w^j) for g^j. The second rotation on NC^(k) is the first one on the tuples of NC^(k+1) with v_0 = 1, that is, on the zeros at which 0 is no root; the same count with the root of unity of order (k + 1) h gives P(eta^j). For j = 0 the value P(1) is the number of the elements of NC^(k).

Theorem 12.9 and Corollary 12.10. The last four lemmas compare the group, the degree and codegree lists and (D). The two definitions of a unitary degree agree by unfolding. The pair a, ma gives a correction of a reduced system and a product of invariants of total degree h with a correcting field for every factor. A pencil in the space where the value and normal scalars agree then contains a system with a multiple fixed point. The four cases use m = 2. The first comment of OpenCase.lean gives the proof.

=== STATEMENTS
* theorem_1_1 : For every n, every finite irreducible real reflection group W on R^n (a subgroup of the linear isometries, generated by its reflections, n >= 1), every Coxeter element c of W (the product, in some order, of the simple reflections of a simple system), and every natural number m, with k = m + 1, h = the order of c and w = exp(2 pi i / (k h)): (0) the reflection length of c is n; (1) there is a reduced system of degree k h + 1, where a system is a homogeneous polynomial map T from C^n to C^n that commutes with W and has 0 as its only zero, and it is reduced if 1 is not an eigenvalue of its differential at any fixed point; (2) for every reduced system T of degree k h + 1 there is a bijection from the set of the fixed points of T onto Park_c(k) that commutes with W and carries the multiplication by w to the rotation g, where Park_c(k) is the set of the pairs (u W_X; v_0, .., v_k) with X = Fix(v_0), v_0 .. v_k = c and l(v_0) + .. + l(v_k) = l(c), W acts by left multiplication on the coset, and g(C; v_0, .., v_k) = (C b^(-1); b v_0 b^(-1), b, v_1, .., v_(k-1)) with b = c v_k c^(-1); (3) for every u in W and every integer j, the number of the elements of Park_c(k) fixed by g^j followed by u is (k h + 1)^e, where e is the root multiplicity of w^j in the characteristic polynomial of u; and this multiplicity is the same for w^j and w^(-j).
  Reader verdict: FAITHFUL
* theorem_1_2 : For W, c, m, k = m + 1, h, w as in theorem_1_1: (1) in the complex vector space of the homogeneous maps of degree k h + 1 from C^n to C^n that commute with W, the set of the reduced systems is Zariski open (it is the set where some member of a family of polynomial functions is not 0) and not empty; (2) for every system T of degree k h + 1, reduced or not, there is a map Phi defined on all pairs that sends Park_c(k) onto the set of the fixed points of T, commutes with W, carries the rotation g to the multiplication by w, and has exactly mult(v) elements of Park_c(k) over each fixed point v, where mult(v) is the dimension over C of the local ring at v of the scheme T(x) = x; (3) every system of degree k h + 1 has the bijection of theorem_1_1 if and only if n = 1, or n = 2 and k = 1, or n = 2 and k = 2 and h is odd; and every system of degree k h + 1 is reduced if and only if the same condition holds. The last sentence of the printed theorem, for groups with condition (D), is the separate statement theorem_1_2_D.
  Reader verdict: FAITHFUL
* theorem_1_4 : Let W be a subgroup of GL_n(C) with condition (D): W is a finite irreducible group, not 1, generated by complex reflections, d lists its degrees, ds lists its codegrees, and d_i + ds_i = h for all i. (A) For every c in W with the eigenvalue exp(-2 pi i / h), every natural number m with k = m + 1, and every integer u prime to k h, these four statements are equivalent: (1) for every reduced system T of degree k h + 1 there is a bijection from the fixed points of T onto Park_c(k) (here with the sum of the lengths equal to n) that commutes with W and carries the multiplication by exp(2 pi i u / (k h)) to the rotation g; (2) c and c^u are conjugate in W; (3) u is congruent to ds_i + 1 modulo h for some i; (4) the field Q_W generated by the traces of the elements of W lies in Q(z), z = exp(2 pi i / h), and every automorphism of Q(z) that sends z to z^u fixes every element of Q_W. (B) If W is real, that is, some change of basis makes all its matrices real, then for every integer u: u is congruent to some ds_i + 1 modulo h if and only if u is congruent to some d_i - 1 modulo h. (C) The degree of Q_W over Q is phi(h) divided by the number of the indices i with d_i - 1 prime to h (an equation in Q, with d_i - 1 the truncated difference of natural numbers); this part does not mention c or m.
  Reader verdict: FAITHFUL
* theorem_1_2_D : the last sentence of the printed Theorem 1.2. Let W be a subgroup of GL_n(C) with condition (D), with the lists d and ds of the degrees and the codegrees and d_i + ds_i = h, and let k = m + 1. Then (1) the reduced systems of degree k h + 1 are a non-empty Zariski open subset of the space of the homogeneous equivariant maps of degree k h + 1; (2) for each primitive root of unity w of order k h, each c in W with the eigenvalue w^(-k) and each system T of degree k h + 1 there is a map Phi defined on all pairs that sends Park_c(k) onto the set of the fixed points of T, commutes with W, carries g to the multiplication by w, and has exactly mult(v) elements of Park_c(k) over each fixed point v.
  The statement is that of the theorem intro_all_duality of Statements.lean, written with the definitions of Challenge.lean. The verdict for intro_all_duality is FAITHFUL.
  Reader verdict: SAME as the last sentence of the printed Theorem 1.2
* theorem_1_3 : Let W, d, ds, h, k = m + 1 and w be as in theorem_1_2_D. Then some c in W has the eigenvalue w^(-k), and any two such elements are conjugate in W. For each such c: l(c) = n; there is a reduced system of degree k h + 1; for each reduced system T there is a bijection from its fixed points onto Park_c(k) that commutes with W and carries the multiplication by w to g; for u in W and an integer j, g^j followed by u fixes exactly (k h + 1)^e elements of Park_c(k), where e is the root multiplicity of w^(-j) in the characteristic polynomial of u; the number of the n-tuples of reflections with the product c is n! h^n / |W|, as an equation in Q; and any two of them are equivalent under the relation that the moves of two neighbours generate.
  Differences from the print: the relation is generated by the inverse of the printed move of the braid group, and its classes are the orbits of the braid group. The lists d and ds are in an order with d_i + ds_i = h.
  The statement is that of the theorem intro_duality of Statements.lean, written with the definitions of Challenge.lean. The verdict for intro_duality is FAITHFUL.
  Reader verdict: SAME as the printed Theorem 1.3
* theorem_1_5 : Let W, d, ds, h be as in theorem_1_2_D, let c in W have the eigenvalue exp(-2 pi i / h), and let k = m + 1. Then there is a polynomial P with coefficients in the natural numbers such that P is the only one with P(q) prod (1 - q^(d_i)) = prod (1 - q^(k h + d_i)); NC^(k) has P(1) elements; for each integer j the map g^j fixes P(w^j) elements of NC^(k), w = exp(2 pi i / (k h)); and for each integer j the j-th power of the second rotation (v_0, .., v_k) -> (c v_k c^(-1), v_0, .., v_(k-1)) fixes P(eta^j) elements, eta = exp(2 pi i / ((k + 1) h)).
  Difference from the print: that Cat^(k)(q) is a polynomial is the clause that P exists, and the equation has no denominators.
  The statement is that of the theorem intro_sieving of Statements.lean, written with the definitions of Challenge.lean. The verdict for intro_sieving is FAITHFUL.
  Reader verdict: STRONGER than the printed Theorem 1.5: the coefficients of Cat^(k)(q) are natural numbers
* theorem_12_9_invariantValues and theorem_12_9_normalSeparation give the two existence conclusions from Steps 1 and 2 for each vertex and each unitary degree below h. The second is for every reflection fixing the vertex and every nonzero displacement of that reflection.
* theorem_12_9 gives a system of degree h + 1 that is not reduced for any finite irreducible nontrivial complex reflection group with (D) and unitary degrees a and ma < h, m ≥ 2. Here m is the multiplier in the pair.
* theorem_12_9_G29, theorem_12_9_G32, theorem_12_9_G33 and theorem_12_9_G34 give the four cases of Corollary 12.10, each with a system that is not reduced, of degree 21, 31, 19 and 43 respectively. They take the degree lists and (D) as conditions on W, as in Statements.lean.
-/

/-!
# The theorems of `Challenge.lean`, proved

Each theorem here has a statement of `Challenge.lean` as its type. The lemmas compare the structures of `Challenge.lean` with those of `Library/`; all other
definitions agree by unfolding.
-/

namespace StrongParking.Solution

open StrongParking.Challenge

lemma realGroup_of {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} (h : IsRealReflectionGroup W) :
    NCCount.IsFinIrrRefl W := ⟨h.finite, h.generated, h.nontrivial, h.irreducible⟩

lemma invariants_of {n : ℕ} {W : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)} {f d} (h : IsBasicInvariants W f d) :
    ComplexParking.BasicInv W f d := ⟨h.homogeneous, h.invariant, h.generate⟩

lemma fields_of {n : ℕ} {W : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)} {f θ ds} (h : IsBasicFields W f θ ds) :
    ComplexParking.BasicFields W f θ ds := ⟨h.homogeneous, h.equivariant, h.generate⟩

lemma dual_of {n : ℕ} {W : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)} {d ds : Fin n → ℕ} {h : ℕ} (S : SatisfiesD W d ds h) :
    PaperP.DualData W d ds h where
  crg := ⟨⟨S.group.finite, S.group.irreducible, S.group.nontrivial⟩, S.group.generated⟩
  deg := S.degrees.imp fun _ hf => invariants_of hf
  codeg := S.codegrees.imp fun _ hf => hf.imp fun _ hd => hd.imp fun _ ht => ⟨invariants_of ht.1, fields_of ht.2⟩
  dual := S.duality

theorem theorem_1_1 : Theorem_1_1 := fun hW hc m => intro_main (realGroup_of hW) hc m

theorem theorem_1_2 : Theorem_1_2 := fun hW hc m => intro_all (realGroup_of hW) hc m

theorem theorem_1_2_D : Theorem_1_2_D := fun S m => intro_all_duality (dual_of S) m

theorem theorem_1_3 : Theorem_1_3 := fun S m _ hω => intro_duality (dual_of S) m hω

theorem theorem_1_4 : Theorem_1_4 := fun S => intro_roots (dual_of S)

theorem theorem_1_5 : Theorem_1_5 := fun S _ hc m => intro_sieving (dual_of S) hc m

/-! ## Theorem 12.9 and Corollary 12.10 -/

lemma complexGroup_of {n : ℕ} {W : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)}
    (hW : IsComplexReflectionGroup W) : ComplexParking.IsCRG W :=
  ⟨⟨hW.finite, hW.irreducible, hW.nontrivial⟩, hW.generated⟩

lemma degrees_of {n : ℕ} {W : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)} {d : Fin n → ℕ}
    (hd : IsDegrees W d) : ComplexParking.IsDegrees W d := by
  obtain ⟨f, hf⟩ := hd
  exact ⟨f, invariants_of hf⟩

lemma codegrees_of {n : ℕ} {W : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)} {ds : Fin n → ℕ}
    (hds : IsCodegrees W ds) : ComplexParking.IsCodegrees W ds := by
  obtain ⟨f, d, θ, hf, hθ⟩ := hds
  exact ⟨f, d, θ, invariants_of hf, fields_of hθ⟩

lemma duality_of {n : ℕ} {W : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)} {h : ℕ}
    (hD : IsDuality W h) : ComplexParking.IsDuality W h := by
  obtain ⟨f, d, θ, ds, hf, hθ, he⟩ := hD
  exact ⟨f, d, θ, ds, invariants_of hf, fields_of hθ, he⟩

theorem theorem_12_9_invariantValues : Theorem_12_9_invariantValues :=
  fun hW hh hd hds hD =>
    StrongParking.invariantValues (complexGroup_of hW) hh (degrees_of hd) (codegrees_of hds) hD

theorem theorem_12_9_normalSeparation : Theorem_12_9_normalSeparation :=
  fun hW hh hd hds hD =>
    StrongParking.normalSeparation (complexGroup_of hW) hh (degrees_of hd) (codegrees_of hds) hD

/-- **Theorem 12.9.** The unitary pair criterion. -/
theorem theorem_12_9 : Theorem_12_9 :=
  fun hW hd hD ha hm hb hlt =>
    StrongParking.unitary_pair_general (complexGroup_of hW) (degrees_of hd) (duality_of hD)
      ha hm hb hlt

theorem theorem_12_9_G29 : Theorem_12_9_G29 :=
  fun hW hd hD => StrongParking.G29 (complexGroup_of hW) (degrees_of hd) (duality_of hD)

theorem theorem_12_9_G32 : Theorem_12_9_G32 :=
  fun hW hd hD => StrongParking.G32 (complexGroup_of hW) (degrees_of hd) (duality_of hD)

theorem theorem_12_9_G33 : Theorem_12_9_G33 :=
  fun hW hd hD => StrongParking.G33 (complexGroup_of hW) (degrees_of hd) (duality_of hD)

theorem theorem_12_9_G34 : Theorem_12_9_G34 :=
  fun hW hd hD => StrongParking.G34 (complexGroup_of hW) (degrees_of hd) (duality_of hD)

end StrongParking.Solution
