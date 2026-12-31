/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrongParking.Challenge
public import StrongParking.Statements
public import StrongParking.Remarks.ConstructedMaps

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Theorems 1.1 to 1.7, Theorem 12.9 with two local facts from its proof, and Corollary 12.10 of "The Strong Parking Conjecture for reflection groups".

This file proves the statements that Challenge.lean writes with Mathlib notions only. Except for Theorems 1.6 and 1.7, each of them is, after its definitions are unfolded, the corresponding theorem in Statements.lean. The only definitions that do not agree by unfolding are records of properties, and for the introduction four lemmas compare them field by field: realGroup_of (finite irreducible real reflection groups), invariants_of (basic invariants of given degrees), fields_of (basic equivariant fields of given codegrees), and dual_of (condition (D): a finite irreducible complex reflection group with degrees d_i, codegrees d*_i and d_i + d*_i = h). With these, theorem_1_1 is intro_main, theorem_1_2 is intro_all, theorem_1_2_D is intro_all_duality, theorem_1_3 is intro_duality, theorem_1_4 is intro_roots and theorem_1_5 is intro_sieving. The mathematical reasons are the following. For the introduction k = m + 1.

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

theorem_1_6. The theorem proposition_triv (Proposition 7.3) has the same bijection for the definitions of `Library/`. It needs in addition a basis of the equivariant fields, which (D) gives, and the two matrices of the pencil of Section 4, which always exist (pencil_exists). The definitions agree: a point is on a mirror if and only if its stabilizer is not trivial (Steinberg), so the two discriminants are the same set; and |t| > |z| for all z in Z is |t| > R_Z. For s with all roots in Z the library theorem xs_rho gives exactly one normalized lift x. Its monodromy is the homomorphism of proposition_triv, which is unique; call it P s. A homomorphism is a monodromy of the lift if and only if it is P s. The second part of proposition_triv, for this map P, is the bijection.

theorem_1_6_objects. The universal covering, the component far out, the element delta_infinity and the elements delta_z exist by the theorems ucov_exists, end_exists, dinf_exists and loop_exists of the library. For a group with (D): the identity is an equivariant field of degree 1, so some codegree is 0 and the degree with the same index is h; the largest degree d_n is at most h, so h = d_n. By Springer's theorem some c in W has an eigenvector u with the eigenvalue exp(-2 pi i / h) on no mirror. At u the invariants f_i with i < n vanish and f_n does not. As C is algebraically closed, there is a number a with a^h f_n(u) = 1, and v = a u has pi(v) = e_n.

theorem_1_7. Let Phi be a constructed map, with T_1, a, the paths b and the isomorphism F. (a) Phi is a limit map in the sense of collision_printed (Corollary 8.9). The library constructs from the same data T_1, a and F paths b' and a map Phi' that is a limit map (constructed_deform). For each fixed point y of T_a the paths b y and b' y are continuous paths of simple fixed points and agree at t = a, so they agree on (0, a], and their limits Phi(F y) and Phi'(F y) are the same. (b) The first clause. The subspace V^H is the common fixed space of the matrices w^j u for the pairs (u, j) in H. T maps it to itself: T commutes with W and is homogeneous of degree k h + 1, and (w^j)^(k h) = 1. So T has a restriction S in each choice of linear coordinates, and S is unique because a polynomial over C is determined by its values. The third part of collision_printed gives the number of the elements over v that H fixes, which is the multiplicity of S at v. (c) The second clause is the last part of collision_printed for the limit maps Phi and Phi'. If g fixes v and Phi(q) = v, then Phi(g q) = g Phi(q) = v, so g maps the set over v to itself.

theorem_1_7_objects. There is a reduced system T_0 (good_exists), and a bijection from its fixed points onto Park_c(k) that commutes with W and carries the multiplication by w to g (parking_prim). On the fixed points of T_0 the multiplication by w commutes with W, and its power k h is 1. So the same holds for g on Park_c(k), and W and g map Park_c(k) to itself. The construction in the proof of Theorem 8.8 gives a constructed map for each T and each reduced T_1 (proof_map_exists). By (a) above it is a limit map, so it maps Park_c(k) onto V^T by collision_printed.

Theorem 12.9 and Corollary 12.10. The four lemmas from complexGroup_of to duality_of compare the group, the degree and codegree lists and (D). The two definitions of a unitary degree agree by unfolding. The pair a, ma gives a correction of a reduced system and a product of invariants of total degree h with a correcting field for every factor. A pencil in the space where the value and normal scalars agree then contains a system with a multiple fixed point. The four cases use m = 2. The first comment of OpenCase.lean gives the proof.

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
* theorem_1_6 : Let W be a subgroup of GL_n(C) with condition (D), the degrees d_1 <= .. <= d_n = h, basic invariants f of these degrees, c in W and v in C^n with c v = exp(-2 pi i / h) v and (f_1(v), .., f_n(v)) = e_n, and let Z be a finite non-empty set of complex numbers. Let p : Y -> C minus Z be a universal covering, that is, a covering map with Y simply connected, with a continuous map j from the set of the w with |exp w| > |z| for all z in Z to Y, such that j(w) lies over exp w. Let delta_infinity be the deck transformation with delta_infinity(j(w)) = j(w + 2 pi i), and for z in Z let delta_z be a deck transformation that carries the start of some lift of a small positive circle around z to its end. Then there is a map P from C^n to the homomorphisms from the deck group to W such that for each s in C^n for which s + t e_n is on the image of a mirror only if t is in Z: there is exactly one continuous x : Y -> C^n that lies over the line s + C e_n and satisfies exp(-w/h) x(j(w)) -> v for Re w -> infinity; and a homomorphism rho satisfies x(delta y) = rho(delta) x(y) for all delta and y if and only if rho = P(s). And P is a bijection from the set of these s onto the set of the rho with rho(delta_infinity) = c^(-1) for which the sum over z in Z of the ranks of 1 - rho(delta_z) is n.
  Difference from the print: the deck group of the universal covering, as in Section 6.2, stands in place of the fundamental group with the base point far out. `StrongParking.DeckGroup.deck_fundamental` proves that the two groups are the same, and `StrongParking.DeckGroup.reconstruction_fundamental` is the theorem with the fundamental group.
  Reader verdict: two readers, SAME as the printed Theorem 1.6 (`READERS.md`)
* theorem_1_6_objects : For each finite non-empty set Z of complex numbers there are Y, p, j, delta_infinity and delta_z as in theorem_1_6. For each W with (D) and the degrees in increasing order: h = d_n, and there are f, c and v as in theorem_1_6.
  Reader verdict: one reader, MATCH (`READERS.md`, Section 6)
* theorem_1_7 : Let W, d, ds, h, k = m + 1, w and c be as in theorem_1_2_D, let T be a system of degree k h + 1, let Phi be a map constructed from T as in the proof of Theorem 8.8, and let v be a fixed point of T. The group W x C_(kh) acts on C^n, the generator of C_(kh) by the multiplication by w, and on the pairs of a coset and a tuple, the generator by g. (1) Let H be a subgroup of W x C_(kh) with v in V^H, and let e be linear coordinates of V^H. Then T has a restriction to V^H in these coordinates, and for each such restriction S the number of the a in Park_c(k) with Phi(a) = v that every element of H fixes is the multiplicity of S at the point e^(-1)(v). (2) For each other map Phi' constructed from T there is a bijection beta from the set of the a in Park_c(k) with Phi(a) = v onto the same set for Phi', and for each x in W x C_(kh) that fixes v and each a in the first set, x a is in this set and beta(x a) = x beta(a).
  Constructed means: there are a reduced system T_1 of degree k h + 1 and a > 0 such that T_t = (1 - t) T + t T_1 is a reduced system for 0 < t <= a, for each fixed point y of T_a a continuous path of fixed points b(y, t) of T_t with b(y, a) = y, and a bijection F from the fixed points of T_a onto Park_c(k) that commutes with W and carries the multiplication by w to g, such that Phi(F(y)) is the limit of b(y, t) for t -> 0.
  Reader verdict: two readers, SAME as the printed Theorem 1.7 (`READERS.md`)
* theorem_1_7_objects : For W, d, ds, h, k = m + 1, w and c as in theorem_1_7: for each a in Park_c(k), g a is in Park_c(k), g^(k h) a = a, and for u in W the pair u a is in Park_c(k) and g u a = u g a; there is a reduced system of degree k h + 1; for each system T of this degree and each reduced system T_1 there is a map constructed from T and T_1; and each constructed map sends Park_c(k) onto the set of the fixed points of T.
  Reader verdict: one reader, MATCH (`READERS.md`, Section 6)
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

/-! ## Theorems 1.6 and 1.7

Theorem 1.6 follows from `StrongParking.proposition_triv` and `ComplexParking.Printed.xs_rho`, and Theorem 1.7 from `StrongParking.collision_printed` and the
theorems of `Remarks/ConstructedMaps.lean`. -/

namespace StrongParking.Solution

open MvPolynomial Module Matrix Topology Filter ComplexParking
open StrongParking.Challenge (quotientMap lastVector discriminant IsRootOf pointsWithRootsIn IsUniversalCovering farOut IsEnd IsLargeCircle IsSmallCircle IsNormalizedLift HasMonodromy Theorem_1_6 Theorem_1_6_objects WC actV actPark fixedSpace IsRestriction family IsConstructedFrom IsConstructed fibre Theorem_1_7 Theorem_1_7_objects)

/-! ## Theorem 1.6 -/
section line

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {f : Fin n → MvPolynomial (Fin n) ℂ} {d ds : Fin n → ℕ} {h : ℕ} {last : Fin n}

/-- The standing choices of the paper for a group with (D) and given basic invariants. -/
lemma setting_of (S : StrongParking.Challenge.SatisfiesD W d ds h) (hf : StrongParking.Challenge.IsBasicInvariants W f d) (hm : Monotone d) (hl : ∀ i, i ≤ last)
    (ht : h = d last) : ∃ θ, Printed.Setting W f d θ ds last h := by
  obtain ⟨f', d', θ, hf', hθ⟩ := S.codegrees
  exact ⟨θ, (dual_of S).crg, invariants_of hf, fields_change (invariants_of hf) (invariants_of hf') (fields_of hθ), hl, hm, ht, S.duality⟩

lemma disc_eq {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} (S : Printed.Setting W f d θ ds last h) : discriminant W f = Printed.Disc W f := by
  refine congrArg (quotientMap f '' ·) (Set.ext fun x => ?_)
  constructor
  · rintro ⟨r, hr, hx⟩
    by_contra hc
    exact (Printed.free_iff S x).mp (fun w hw => by by_contra h1; exact hc ⟨w, h1, hw⟩) r hr hx
  · rintro ⟨w, hw, hx⟩
    by_contra hc
    exact hw ((Printed.free_iff S x).mpr (fun r hr h1 => hc ⟨r, hr, h1⟩) w hx)

lemma points_iff {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} (S : Printed.Setting W f d θ ds last h) {Z : Finset ℂ} {s : Fin n → ℂ} :
    s ∈ pointsWithRootsIn W f last Z ↔ Printed.RtsIn W f last Z s := by
  change (∀ t, s + t • lastVector last ∈ discriminant W f → t ∈ Z) ↔ ∀ t, s + t • Printed.en last ∈ Printed.Disc W f → t ∈ Z
  rw [disc_eq S]; rfl

lemma farOut_eq (Z : Finset ℂ) : farOut Z = Printed.Out (Printed.RZ Z) := by
  ext w
  constructor
  · intro hw
    have h1 : (Z.sup fun z => ‖z‖₊) < (⟨Real.exp w.re, (Real.exp_pos _).le⟩ : NNReal) :=
      (Finset.sup_lt_iff (Real.exp_pos w.re)).mpr fun z hz => hw z hz
    exact h1
  · exact fun hw z hz => (Printed.le_RZ hz).trans_lt hw

variable {Z : Finset ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → {t : ℂ // t ∉ Z}} {j : ℂ → Y}

lemma ucov_iff : IsUniversalCovering p ↔ Printed.IsUCov Z p := ⟨fun H => ⟨H.1, H.2⟩, fun H => ⟨H.1, H.2⟩⟩
lemma end_iff : IsEnd p j ↔ Printed.IsEnd p j := by
  change (ContinuousOn j (farOut Z) ∧ ∀ w ∈ farOut Z, _) ↔ (ContinuousOn j (Printed.Out (Printed.RZ Z)) ∧ ∀ w ∈ Printed.Out (Printed.RZ Z), _)
  rw [farOut_eq]
lemma large_iff {δ : deck p} : IsLargeCircle p j δ ↔ Printed.IsDinf p j δ := by
  change (∀ w ∈ farOut Z, _) ↔ ∀ w ∈ Printed.Out (Printed.RZ Z), _
  rw [farOut_eq]; rfl
lemma small_iff {z : ℂ} {δ : deck p} : IsSmallCircle p z δ ↔ Printed.IsLoop p z δ := Iff.rfl
lemma lift_iff {v s : Fin n → ℂ} {x : Y → Fin n → ℂ} : IsNormalizedLift f last h v p j s x ↔ Printed.IsXs f last h v p j s x :=
  ⟨fun H => ⟨H.1, H.2, H.3⟩, fun H => ⟨H.1, H.2, H.3⟩⟩

end line

theorem theorem_1_6 : Theorem_1_6 := by
  intro n W f d ds h last c v S hf hm hl ht hcv hv Z _ Y _ p j δinf δ H hj hδi hδ
  classical
  obtain ⟨θ, S⟩ := setting_of S hf hm hl ht
  obtain ⟨⟨M0, M1⟩, hM, -⟩ := Printed.pencil_exists S
  have hcv' : mat c *ᵥ v = (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ • v := by rw [← Complex.exp_neg]; exact hcv
  have H' := ucov_iff.mp H
  have hj' := end_iff.mp hj
  obtain ⟨h1, h2⟩ := StrongParking.proposition_triv S hM hcv' hv H' hj' (large_iff.mp hδi) fun z hz => small_iff.mp (hδ z hz)
  have h3 : pointsWithRootsIn W f last Z = {s | Printed.RtsIn W f last Z s} := Set.ext fun s => points_iff S
  let P : (Fin n → ℂ) → (deck p →* W) := fun s => if hs : Printed.RtsIn W f last Z s then (h1 s hs).choose else 1
  have hP : ∀ s, Printed.RtsIn W f last Z s → Printed.IsRho f last h v p j s (P s) := fun s hs => by
    have h4 : P s = (h1 s hs).choose := dite_eq_left hs
    rw [h4]; exact (h1 s hs).choose_spec.1
  refine ⟨P, fun s hs => ?_, fun s hs x hx ρ => ?_, by rw [h3]; exact h2 P hP⟩
  · obtain ⟨x, hx, hu, -⟩ := Printed.xs_rho S hcv' hv H' hj' ((points_iff S).mp hs)
    exact ⟨x, lift_iff.mpr hx, fun x' hx' => hu x' (lift_iff.mp hx')⟩
  · have hs' := (points_iff S).mp hs
    obtain ⟨x0, hx0, hu, -⟩ := Printed.xs_rho S hcv' hv H' hj' hs'
    constructor
    · exact fun hρ => (h1 s hs').unique ⟨x, lift_iff.mp hx, hρ⟩ (hP s hs')
    · rintro rfl
      obtain ⟨x', hx', hρ⟩ := hP s hs'
      obtain rfl : x = x' := (hu x (lift_iff.mp hx)).trans (hu x' hx').symm
      exact hρ

theorem theorem_1_6_objects : Theorem_1_6_objects := by
  refine ⟨fun Z _ => ?_, ?_⟩
  · obtain ⟨Y, tY, p, H⟩ := Printed.ucov_exists Z
    obtain ⟨j, hj⟩ := Printed.end_exists H
    obtain ⟨δi, hδi, -⟩ := Printed.dinf_exists H hj
    choose δ hδ using fun z => Printed.loop_exists H z
    exact ⟨Y, tY, p, j, δi, δ, ucov_iff.mpr H, end_iff.mpr hj, large_iff.mpr hδi, fun z _ => small_iff.mpr (hδ z)⟩
  · intro n W d ds h last S hm hl
    obtain ⟨f, hf⟩ := S.degrees
    have D := dual_of S
    -- the identity field has the degree 1, so some codegree is 0
    have h0 : ∃ i, ds i = 0 := by
      obtain ⟨u, hu⟩ := Printed.exists_nz D.fin
      obtain ⟨f', d', θ, hf', hθ⟩ := S.codegrees
      exact exists_codeg_zero D.fin (fields_of hθ) hu
    obtain ⟨i, hi⟩ := h0
    have ht : h = d last := by
      have h1 := S.duality i; have h2 := S.duality last; have h3 := hm (hl i); omega
    refine ⟨ht, ?_⟩
    obtain ⟨θ, S'⟩ := setting_of S hf hm hl ht
    have hz := (Complex.isPrimitiveRoot_exp h S'.h_pos.ne').inv
    obtain ⟨⟨c, ⟨u, hu, hcu⟩, -⟩, h2⟩ := Printed.lemma_springer S' hz
    obtain ⟨hlo, htop, -⟩ := h2 c u hu hcu
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (eval u (f last))⁻¹ S'.h_pos
    refine ⟨f, c, a • u, hf, ?_, ?_⟩
    · rw [mulVec_smul, hcu, smul_comm, Complex.exp_neg]
    · funext i
      change eval (a • u) (f i) = _
      rw [NCL.Dat.hom_eval (S'.inv.hom i)]
      by_cases hi : i = last
      · subst hi; rw [← S'.top, ha, inv_mul_cancel₀ htop, lastVector, Pi.single_eq_same]
      · rw [hlo i (lt_of_le_of_ne (S'.le_last i) hi), mul_zero, lastVector, Pi.single_eq_of_ne hi]

/-! ## Theorem 1.7 -/
section fibre

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {d ds : Fin n → ℕ} {h m : ℕ} {ω : ℂ} {c : W} {T T₁ : Fin n → MvPolynomial (Fin n) ℂ}
  {Φ : Set W × (Fin (m + 2) → W) → Fin n → ℂ}

lemma good_iff {D : ℕ} : IsGoodMap W D T ↔ StrongParking.Challenge.IsSystem W D T ∧ StrongParking.Challenge.Reduced T := by
  constructor
  · intro H
    have h1 : (⟨T, H.hom, H.equiv⟩ : PARKDEGEN.EqMaps W D) ∈ PARKDEGEN.RedSys W D := (PARKDEGEN.mem_redSys _).mpr H
    exact h1
  · rintro ⟨h1, h2⟩
    exact (PARKDEGEN.mem_redSys ⟨T, h1.1⟩).mp ⟨h1, h2⟩

lemma reg_of (S : StrongParking.Challenge.SatisfiesD W d ds h) (hω : IsPrimitiveRoot ω ((m + 1) * h))
    (hc : StrongParking.Challenge.HasEigenvalue c (ω ^ (-((m + 1 : ℕ) : ℤ)))) : IsRegFor W c (ω ^ (m + 1))⁻¹ := by
  rw [_root_.zpow_neg, zpow_natCast] at hc
  exact (dual_of S).reg (PaperP.prim_inv (dual_of S).pos hω) hc

/-- A constructed map in the sense of `Challenge.lean` is a limit map in the sense of `Library/`. -/
lemma deform_of (S : StrongParking.Challenge.SatisfiesD W d ds h) (hω : IsPrimitiveRoot ω ((m + 1) * h)) (hc : IsRegFor W c (ω ^ (m + 1))⁻¹)
    (hT : StrongParking.Challenge.IsSystem W ((m + 1) * h + 1) T) (H : IsConstructedFrom c m h ω T T₁ Φ) :
    IsGoodMap W ((m + 1) * h + 1) T₁ ∧ PLF1.IsDeformMap c m ω T T₁ Φ := by
  have D := dual_of S
  have hD := PARKDEGEN.deg_two D.pos m
  obtain ⟨h1, a, b, F, ha, hred, hb, hF, hFW, hFg, hlim⟩ := H
  have hT₁ := good_iff.mpr h1
  have hred' : ∀ t ∈ Set.Ioc 0 a, IsGoodMap W ((m + 1) * h + 1) (StrongParking.ConstructedMaps.line T T₁ t) := fun t ht => good_iff.mpr (hred t ht)
  obtain ⟨b', Φ', H'⟩ := StrongParking.ConstructedMaps.construct (ω := ω) (c := c) D.pos hT hT₁ ha hred' hF hFW hFg
  refine ⟨hT₁, ?_⟩
  obtain ⟨L, g, e1, e2, e3, e4⟩ := StrongParking.ConstructedMaps.constructed_deform D.fin D.pos D.isDual hω hc hT H'
  refine ⟨L, g, e1, e2, e3, fun q hq => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hF.2.2 hq
  -- the branches agree, because they agree at `t = a`
  let TE : PARKDEGEN.EqMaps W ((m + 1) * h + 1) := ⟨T, hT.1⟩
  let TE₁ : PARKDEGEN.EqMaps W ((m + 1) * h + 1) := ⟨T₁, hT₁.hom, hT₁.equiv⟩
  have hv : ∀ t, (StrongParking.ConstructedMaps.seg TE TE₁ t).1 = StrongParking.ConstructedMaps.line T T₁ t := fun t => StrongParking.ConstructedMaps.seg_val TE TE₁ t
  have h2 : ∀ t ∈ Set.Ioc 0 a, b y t = b' y t := by
    refine StrongParking.ConstructedMaps.branch_unique hD (T := TE) (T₁ := TE₁) (fun t ht => (PARKDEGEN.mem_redSys _).mpr (by rw [hv]; exact hred' t ht)) (hb y hy).2.1 (H'.cont y hy)
      (fun t ht => by rw [hv]; exact (hb y hy).2.2 t ht) (fun t ht => by rw [hv]; exact (H'.bij t ht).1 hy) (t₀ := a) ⟨ha, le_rfl⟩ ?_
    rw [(hb y hy).1, H'.start y hy]
  have h3 : Φ (F y) = Φ' (F y) :=
    tendsto_nhds_unique ((hlim y hy).congr' (Filter.mem_of_superset (Ioc_mem_nhdsGT ha) h2)) (H'.lim y hy)
  rw [h3]; exact e4 _ hq

/-- The pair `(w, j)` of `Library/` for an element of `W × C_N`. -/
def pr {N : ℕ} (x : WC W N) : W × ℕ := (x.1, (Multiplicative.toAdd x.2).val)

lemma actPark_eq {N : ℕ} (x : WC W N) (a : Set W × (Fin (m + 2) → W)) : actPark c x a = PLF1.pact c m (pr x) a := by
  change StrongParking.Challenge.leftAct x.1 ((StrongParking.Challenge.rot c ^ (Multiplicative.toAdd x.2).val) a) = Ract x.1 ((Rgen c)^[(Multiplicative.toAdd x.2).val] a)
  rw [← PaperP.rgen_iter, zpow_natCast]; rfl

lemma actV_eq {N : ℕ} (x : WC W N) : PLF1.pmat ω (pr x) = actV ω x := rfl

lemma fixedSpace_eq {N : ℕ} (H : Subgroup (WC W N)) : fixedSpace ω H = PLF1.FixS (pr '' (H : Set (WC W N))) ω := by
  ext y
  have h1 : y ∈ fixedSpace ω H ↔ ∀ x ∈ H, actV ω x *ᵥ y = y := Iff.rfl
  rw [h1, PLF1.mem_FixS, Set.forall_mem_image]
  exact forall₂_congr fun x _ => by rw [actV_eq]

/-- `V^H` is stable under a map that commutes with `W` and is homogeneous of the degree `N + 1`, if `ω^N = 1`. -/
lemma stable {N : ℕ} (hN : ω ^ N = 1) (hT : StrongParking.Challenge.IsSystem W (N + 1) T) (H : Subgroup (WC W N)) {y : Fin n → ℂ} (hy : y ∈ fixedSpace ω H) :
    (fun i => eval y (T i)) ∈ fixedSpace ω H := by
  intro x hx
  have h1 := hy x hx
  have h2 : ∀ z : ℂ, z ^ N = 1 → ∀ u : Fin n → ℂ, (fun i => eval (z • u) (T i)) = z • fun i => eval u (T i) := fun z hz u => by
    funext i; rw [NCL.Dat.hom_eval (hT.1.1 i), pow_succ, hz, one_mul]; rfl
  have h3 : (ω ^ (Multiplicative.toAdd x.2).val) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hN, one_pow]
  have h4 : (fun i => eval (mat x.1 *ᵥ y) (T i)) = mat x.1 *ᵥ fun i => eval y (T i) := hT.1.2 x.1 y
  rw [actV, smul_mulVec] at h1 ⊢
  rw [← h4, ← h2 _ h3, h1]

/-- Linear coordinates as matrices. -/
lemma coord_of {E : Submodule ℂ (Fin n → ℂ)} {r : ℕ} (e : (Fin r → ℂ) ≃ₗ[ℂ] E) :
    ∃ (B : Matrix (Fin n) (Fin r) ℂ) (A : Matrix (Fin r) (Fin n) ℂ), PLF1.IsCoord E B A ∧ (∀ y, B *ᵥ y = (e y : Fin n → ℂ)) ∧ ∀ y : E, A *ᵥ (y : Fin n → ℂ) = e.symm y := by
  obtain ⟨π, hπ⟩ := E.subtype.exists_leftInverse_of_injective (by simp)
  have hπ' : ∀ y : E, π y = y := fun y => LinearMap.congr_fun hπ y
  let B := LinearMap.toMatrix' (E.subtype ∘ₗ e.toLinearMap)
  let A := LinearMap.toMatrix' (e.symm.toLinearMap ∘ₗ π)
  have hB : ∀ y, B *ᵥ y = (e y : Fin n → ℂ) := fun y => by rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl
  have hA : ∀ y : E, A *ᵥ (y : Fin n → ℂ) = e.symm y := fun y => by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; exact congrArg e.symm (hπ' y)
  refine ⟨B, A, ⟨?_, fun x => ⟨fun hx => ⟨e.symm ⟨x, hx⟩, ?_⟩, ?_⟩⟩, hB, hA⟩
  · refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← mulVec_mulVec, hB, hA, e.symm_apply_apply, one_mulVec]
  · rw [hB, e.apply_symm_apply]
  · rintro ⟨y, rfl⟩; rw [hB]; exact (e y).2

/-- The restriction in the coordinates `e` exists, and it is the restriction of `Library/`. -/
lemma restriction_iff {E : Submodule ℂ (Fin n → ℂ)} {r : ℕ} (e : (Fin r → ℂ) ≃ₗ[ℂ] E) {B : Matrix (Fin n) (Fin r) ℂ} {A : Matrix (Fin r) (Fin n) ℂ}
    (hBA : PLF1.IsCoord E B A) (hB : ∀ y, B *ᵥ y = (e y : Fin n → ℂ)) (hE : ∀ x ∈ E, (fun i => eval x (T i)) ∈ E) (R : Fin r → MvPolynomial (Fin r) ℂ) :
    IsRestriction T E e R ↔ R = PLF1.resT B A T := by
  have h1 : IsRestriction T E e (PLF1.resT B A T) := fun y => by
    rw [← hB, PLF1.resT_spec hBA hE y, hB]
  refine ⟨fun hR => funext fun i => MvPolynomial.funext fun y => ?_, fun hR => hR ▸ h1⟩
  exact congrFun (e.injective (Subtype.ext ((hR y).trans (h1 y).symm))) i

end fibre

theorem theorem_1_7 : Theorem_1_7 := by
  intro n W d ds h S m ω hω c hc T hT Φ hΦ v hv
  have D := dual_of S
  have hreg := reg_of S hω hc
  obtain ⟨T₁, hΦ⟩ := hΦ
  obtain ⟨g1, d1⟩ := deform_of S hω hreg hT hΦ
  have hmir : ∃ v : Fin n → ℂ, (∀ r : W, IsRefl r → mat r *ᵥ v ≠ v) ∧ mat c *ᵥ v = (ω ^ (m + 1))⁻¹ • v :=
    (regFor_iff_mirror D.fin.finite (exists_basic D.fin D.crg.gen) c _).mp hreg
  obtain ⟨-, -, h3, h4⟩ := StrongParking.collision_printed D.crg D.pos D.deg D.codeg ⟨1, D.dual⟩ m hω hmir hT
  refine ⟨fun H hvH r e => ?_, fun Φ' ⟨T₂, hΦ'⟩ => ?_⟩
  · obtain ⟨B, A, hBA, hB, hA⟩ := coord_of e
    have hE : ∀ x ∈ fixedSpace ω H, (fun i => eval x (T i)) ∈ fixedSpace ω H := fun x hx => stable hω.pow_eq_one hT H hx
    refine ⟨⟨_, (restriction_iff e hBA hB hE _).mpr rfl⟩, fun R hR => ?_⟩
    rw [(restriction_iff e hBA hB hE _).mp hR, ← hA ⟨v, hvH⟩]
    have h5 := (h3 T₁ Φ g1 d1).2 v hv (pr '' (H : Set (WC W ((m + 1) * h)))) (by rintro _ ⟨x, hx, rfl⟩; exact hvH x hx) r B A (by rw [← fixedSpace_eq]; exact hBA)
    refine Eq.trans (congrArg Set.ncard (Set.ext fun a => ?_)) h5
    constructor
    · rintro ⟨⟨a1, a2⟩, a3⟩
      exact ⟨a1, a2, by rintro _ ⟨x, hx, rfl⟩; rw [← actPark_eq]; exact a3 x hx⟩
    · rintro ⟨a1, a2, a3⟩
      exact ⟨⟨a1, a2⟩, fun x hx => by rw [actPark_eq]; exact a3 _ ⟨x, hx, rfl⟩⟩
  · obtain ⟨g2, d2⟩ := deform_of S hω hreg hT hΦ'
    obtain ⟨β, b1, b2⟩ := h4 T₁ T₂ Φ Φ' g1 g2 d1 d2 v hv
    obtain ⟨s1, s2⟩ := PLF1.to_pairs (ω := ω) (T := T) (T' := T₁) (Φ := Φ) (PLF1.LPark_stable D.fin D.pos D.isDual hω hreg)
    refine ⟨β, b1, fun x hx a ha => ?_⟩
    rw [actPark_eq, actPark_eq]
    refine ⟨⟨s1 _ a ha.1, ?_⟩, b2 (pr x) hx a ha.1 ha.2⟩
    have h6 := (PLF1.limit_basic s1 (s2 d1)).2 (pr x) a ha.1
    rw [h6, ha.2]; exact hx

theorem theorem_1_7_objects : Theorem_1_7_objects := by
  intro n W d ds h S m ω hω c hc
  have D := dual_of S
  have hreg := reg_of S hω hc
  have hmir : ∃ v : Fin n → ℂ, (∀ r : W, IsRefl r → mat r *ᵥ v ≠ v) ∧ mat c *ᵥ v = (ω ^ (m + 1))⁻¹ • v :=
    (regFor_iff_mirror D.fin.finite (exists_basic D.fin D.crg.gen) c _).mp hreg
  obtain ⟨T₀, hT₀⟩ := good_exists D.fin D.pos D.isDual m hω hreg
  refine ⟨fun a ha => ?_, ⟨T₀, good_iff.mp hT₀⟩, fun T hT => ⟨fun T₁ h1 h2 => ?_, fun Φ ⟨T₁, hΦ⟩ => ?_⟩⟩
  · obtain ⟨Ψ, e1, e2, e3⟩ := parking_prim D.fin D.pos D.isDual m hω hreg hT₀
    obtain ⟨x, hx, rfl⟩ := e1.2.2 ha
    have hg : ∀ y ∈ VT T₀, StrongParking.Challenge.rot c (Ψ y) = Ψ (ω • y) := fun y hy => (e3 y hy).2.symm
    have hw : ∀ w : W, ∀ y ∈ VT T₀, StrongParking.Challenge.leftAct w (Ψ y) = Ψ (mat w *ᵥ y) := fun w y hy => (e2 w y hy).2.symm
    have hp : ∀ j : ℕ, ω ^ j • x ∈ VT T₀ ∧ (StrongParking.Challenge.rot c ^ j) (Ψ x) = Ψ (ω ^ j • x) := fun j => by
      induction j with
      | zero => simp [hx]
      | succ j ih =>
        rw [pow_succ' ω, mul_smul]
        exact ⟨(e3 _ ih.1).1, by rw [pow_succ', Equiv.Perm.mul_apply, ih.2, hg _ ih.1]⟩
    refine ⟨by rw [hg x hx]; exact e1.1 (e3 x hx).1, by rw [(hp _).2, hω.pow_eq_one, one_smul], fun w => ⟨by rw [hw w x hx]; exact e1.1 (e2 w x hx).1, ?_⟩⟩
    rw [hw w x hx, hg _ (e2 w x hx).1, hg x hx, hw w _ (e3 x hx).1, mulVec_smul]
  · obtain ⟨a, b, F, Φ, H⟩ := StrongParking.ConstructedMaps.proof_map_exists D.fin D.pos D.isDual hω hreg hT (good_iff.mpr ⟨h1, h2⟩)
    exact ⟨Φ, ⟨h1, h2⟩, a, b, F, H.pos, fun t ht => good_iff.mp (H.red t ht), fun y hy => ⟨H.start y hy, H.cont y hy, fun t ht => (H.bij t ht).1 hy⟩, H.iso, H.iso_W, H.iso_g, H.lim⟩
  · obtain ⟨g1, d1⟩ := deform_of S hω hreg hT hΦ
    obtain ⟨-, -, h3, -⟩ := StrongParking.collision_printed D.crg D.pos D.deg D.codeg ⟨1, D.dual⟩ m hω hmir hT
    exact ⟨(h3 T₁ Φ g1 d1).1.1, (h3 T₁ Φ g1 d1).1.2.1⟩

end StrongParking.Solution
