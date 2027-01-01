/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Noncrossing.InvariantTheory
public import Library.Noncrossing.RotationNumbers
public import Library.RootSystem.FormB
public import Mathlib.Order.Sigma
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Library.RootSystem.FormBBridge
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Data.Finset.Sum
public import Mathlib.Order.Sum.Order
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Logic.Relation
public import Mathlib.GroupTheory.Coxeter.Basic
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.GroupTheory.Coxeter.Length
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.Coxeter.Inversion
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Algebra.Group.Conj
public import Library.CoxeterGroups.GeometricRepresentation
public import Library.RootSystem.FormABridge
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.GroupTheory.CosetCover
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Library.CoxeterGroups.ParabolicCosets
public import Library.CoxeterGroups.ExchangeCondition
public import Library.CoxeterGroups.ParabolicMembership
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Library.RootSystem.Main
public import Library.RootSystem.Bridge
public import Mathlib.GroupTheory.NoncommPiCoprod
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Function.Iterate
public import Mathlib.SetTheory.Cardinal.Order
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.Data.Set.Card
public import Library.RootSystem.Interfaces
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Library.RootSystem.Fixer
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Int.Order.Units
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.Tactic.Abel
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Tactic.Group
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Order.Hom.Basic
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Even
public import Library.RootSystem.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.GroupTheory.Perm.List
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.LinearAlgebra.Trace
public import Library.RootSystem.PositiveDefinite
public import Mathlib.Algebra.Group.Int.Even
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearMap

@[expose] public section

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Theorem 3.1, the first statement of Lemma 4.4, Corollary 7.6, Lemma A.1, Lemma A.2 and Proposition A.3 of "The Strong Parking Conjecture for reflection groups", and Theorem 1.3 of that paper for elements c with a regular eigenvector.

The printed statements are contained in the theorems reflection_main, reflection_lattice, exists_regular, regular_conj, regular_order and coxC_of_duality of this file. The form is different in these points.
(a) The number k >= 1 of the paper is k = m + 1 with a natural number m in the statements on the good maps. A "reduced system of degree k h + 1" of the paper is a good map (IsGoodMap): homogeneous, equivariant, with the only zero 0, and with an invertible derivative of theta - id at each fixed point.
(b) The number h is a parameter. The duality IsDuality(W, h) says that there are basic invariants and basic fields, numbered such that d_i + d*_i = h for each i. It is not assumed in the statement that h is the largest degree or that the degrees are in increasing order.
(c) "c has a regular eigenvector for zeta" means here: c v = zeta v for some v with trivial stabilizer. That each eigenvector of c for this eigenvalue is regular is not proved in this file. So Theorem 1.3, which assumes only an eigenvalue, is proved here only for the c with a regular eigenvector.
(d) The subgroups in the third statement of Theorem 3.1 are given by sets S of pairs (w, j), j a natural number, and the dimension is the dimension of the space of the vectors x with omega^j w x = x for all pairs of S.

The file proves more than these printed statements: the equivalence of the duality with the existence of a factorization of c into n reflections (theoremA, reflection_A), the existence of basic invariants and basic fields for groups generated by reflections, the uniqueness of the degrees and the codegrees, the generation of W by the reflections of each such factorization, and an example (the last part).

OBJECTS AND CONVENTIONS

s is a finite index type, n is the number of its elements, V = C^s is the space of the column vectors, and S = C[X_s] is the ring of the polynomials on V. W is a finite group. "Datum" and "marked representation" name the following structures.

Marked representation (Rp). A homomorphism w -> R(w) from W to the invertible s x s matrices, together with one element c of W. We write w x for act(w)(x) = R(w) x. Fx(y) is the space of the vectors that are fixed by each w with w y = y. fixS(w) is the kernel of w - 1. cod(w) = n - dim fixS(w) = rank(1 - w).

Datum with duality (CDat). A marked representation with the following additional data. There are invariant polynomials p_j, homogeneous of degree d_j, such that each invariant polynomial is a polynomial in the p_j. There are equivariant polynomial vector fields q_j whose coordinates q_{j,s} are homogeneous of degree h + 1 - d_j, such that each equivariant field is a combination of the q_j with coefficients that are polynomials in the p_j. So the codegrees are h - d_j; this is the duality d_j + d*_j = h. One index "last" has q_last = the Euler field x -> x and d_last = h; 2 <= d_j for all j, and d_j < h for j not last. There is a vector v with c v = exp(2 pi i/h) v whose stabilizer in W is trivial.

Data without duality. PDat has only the p_j and the q_j with the two generation properties. QDat adds the degrees d_j of the p_j and the degrees m_j of the coordinates of the q_j without a relation between them, with 2 <= d_j <= h, and the regular eigenvector v of c for exp(2 pi i/h).

Derived objects. P(x) = (p_j(x))_j is the quotient map. J(x) is its Jacobian matrix. Tm(x) is the matrix with the columns q_j(x). B is the polynomial matrix in the coordinates z of the quotient with B(P(x)) = J(x) Tm(x) (exists_Bp, B_P). Q is the set of the z with det B(z) not 0, the complement of the discriminant. e is the unit vector of the index last. sc_t(z) = (t^(d_j) z_j)_j. eta(z) = B(z + e) - B(z), and U(z) = eta(z)^-1 B(z). K(z, s) is the eigenspace of U(z) for the eigenvalue s. The numbers s with K(z, s) not 0 are called the roots of z. rk(z) = n - dim Fx(y) for any y over z. ze = exp(2 pi i/h).

A lift of q on a set Omega is a function f that is continuous on Omega with P(f(u)) = q(u) there. Its values outside Omega have no meaning.

Marks. st(j) = 2 pi j/M. strip(a, b) is the set a < Im u < b. For a map a from the integers to W, pr(k) = a(1) a(2) ... a(k).

The splitting theorem. BGSplit is the statement that an analytic cocycle of invertible matrices on an open cover of C splits, one set of the cover being the outside of a disc, up to a diagonal matrix of powers of the coordinate at infinity (the theorem of Birkhoff and Grothendieck in matrix form). In several lemmas it is a hypothesis with the name hBG. It is proved in another file of the library (NCL.bgSplit), and the theorems on matrix groups (namespace ComplexParking) do not have it as a hypothesis.

1. INVARIANTS, FIELDS AND THE QUOTIENT MAP

The first statements (R_mul, R_one, act_apply, act_mul, act_one, act_inv_act, act_act_inv, act_injective) say that x -> R(w) x is an action of W by invertible linear maps. grad_inv: differentiate f(w x) = f(x) with the chain rule. d_le: d_last = h and d_j < h for the other j. P_act is the invariance of the p_j, and grad_comp is the chain rule for phi(P(x)).

loc1. Let y be a point and let f be invariant under the stabilizer of y. Take a polynomial g with g(y) = 1 and g = 0 at the other points of the orbit W y. Put chi = 1 - (1 - g^M)^M. Then chi - 1 has order at least M at y, and chi has order at least M at the other points of the orbit. Put f'(x) = chi(x) f(x - y) and F(x) = sum_w f'(w x). F is invariant, so F = phi0(p) (axiom gen). At the point y + x, the terms with w y = y are f(x) modulo order M, because f is invariant under these w. The other terms have order at least M. So F(y + x) = m f(x) modulo order M, where m is the order of the stabilizer, and phi = phi0/m has the property.

grad_span. Apply loc1 with M = 2 to the linear form x -> u . x, which is invariant under the stabilizer of y. The linear terms give grad(phi(p))(y) = u. By grad_comp the left side is J(y)^T grad phi (P(y)). det_J_ne_zero: if the stabilizer of y is trivial, each u is in the image of J(y)^T. If det J(y) = 0, there is u not 0 with u^T J(y)^T = 0. Take a with J(y)^T a = conj(u). Then the sum of |u_s|^2 is 0, a contradiction.

Tm_act is the equivariance of the q_j. So the columns of Tm(y) are in Fx(y). field_span: let u be in Fx(y) and take g with g(y) = 1 and g = 0 at the other points of W y. The field x -> sum_w g(w^-1 x) w u is equivariant, and its value at y is m u, m the order of the stabilizer. By the axiom qgen it is a combination of the q_j with coefficients a_j(p), so u is a combination of the q_j(y). range_Tm combines the two inclusions. det_Tm_ne: with a trivial stabilizer Fx(y) = V, and the argument of det_J_ne_zero applies.

integral. For x in S the polynomial prod_w (T - x o w) is monic, its coefficients are invariant, so they are polynomials in the p_j, and x is a root (factor w = 1). aeval_inj: S is algebraic over the algebra generated by the n elements p_j, and S has the transcendence degree n, so the p_j are a transcendence basis. P_surj: S is integral over the injective image of S. So the maximal ideal of a point q lies under a maximal ideal of S, which is the ideal of a point x (Nullstellensatz), and P(x) = q. orbit: if x' is not in W x, take f with the value 1 on W x and 0 on W x'. The product of the f o w is invariant, so it is phi(p). It is 1 at x and 0 at x', so P(x) and P(x') are different.

2. THE MATRIX B AND THE PENCIL U

exists_Bp: the polynomial sum_s (d_s p_i) q_{j,s} is invariant, because by grad_inv and qinv the factors R(w) cancel. So it is a polynomial in the p_j. B_P is the same equation in matrix form. P_smul, J_smul and Tm_smul are the homogeneity of the p_j, of their derivatives and of the q_j. For B_sc write z = P(x) (P_surj) and use the last two: the exponent is (d_i - 1) + (h + 1 - d_j) = d_i + h - d_j.

last_deg. By B_sc with t = 2 each monomial of Bp_{ij} has the weight d_i + h - d_j, where X_k has the weight d_k. This weight is at most 2h - 2, and X_last has the weight h. So its exponent is at most 1. affine: a polynomial with this property is affine in the last coordinate. B_line and eta_line follow, and sc_line is d_last = h. h_ge is 2 <= d_last = h. B and eta have polynomial entries, so they are continuous (continuous_B, continuous_eta).

eta_sc. Compare the coefficients of e in B(sc_t(z + e)) with B_sc and sc_line. det_eta: take the determinant in eta_sc. For t not 0 the factors t cancel, so det eta(sc_t(z)) = det eta(z). Both sides are continuous in t, and sc_0(z) = 0. B_zero is B_sc with t = 0, because the exponent is positive.

P_v. As c v = ze v, P(v) = P(c v) = sc_ze(P(v)), so (ze^(d_j) - 1) P(v)_j = 0. For j not last 0 < d_j < h, so ze^(d_j) is not 1 (zeta_pow_ne: ze is a primitive h-th root of unity) and P(v)_j = 0. det_eta_ne: B(P(v)) = J(v) Tm(v) is invertible, because the stabilizer of v is trivial. With P(v) = r e and B(0) = 0, B(P(v)) = r eta(0) (B_line). So r and det eta(0) are not 0. det_eta_unit follows with det_eta.

J_act is grad_inv for the p_i. J at the point v diagonalizes c: J(v) x = diag(ze^(d_j - 1)) J(v) c x (from J_act and J_smul), and J(v) is injective. v_ne: J(0) has the row "last" equal to 0, but det J(v) is not 0. c_mult: if c x = ze x, then (ze^(d_j) - 1)(J(v) x)_j = 0, so J(v) x has only the coordinate last. The same is true for v, and (J(v) v)_last is not 0. So x is a multiple of v. c_fix: if c x = x, then (ze^(d_j - 1) - 1)(J(v) x)_j = 0 with 0 < d_j - 1 < h, so J(v) x = 0 and x = 0. exists_v1: take t with t^h = -1/r, r = P(v)_last, and v1 = t v.

eta_U, eta_U_sub, eta_inj and eigen_iff use that eta(z) is invertible and B_line: eta(z)(U(z) - s) = B(z) - s eta(z) = B(z - s e). Tm_e: q_last(x) = x. B_e: with z = P(x), B(z) e = J(x) x = (d_i p_i(x))_i by the identity of Euler. eta_e is the difference of two such vectors.

The space Fx(w y) is w Fx(y), so rk(z) does not depend on the point over z. By range_Tm, dim ker Tm(y) = n - dim Fx(y) = rk(P(y)). As B(P(y)) = J(y) Tm(y), ker Tm(y) is contained in ker B(P(y)). So rk(z) <= dim ker B(z).

mem_fixS, fix_le, fixS_inv, cod_inv and cod_one follow from the definitions. cod_mul: fixS(g) and fixS(h) have their intersection in fixS(g h), and the dimension of the intersection is at least the sum of the dimensions minus n. cod_pr is the induction on k.

3. LIFTS

hasStrictFDerivAt_P and continuous_P: P is polynomial with the Jacobian matrix J. act_eq_all: such a w fixes v. mem_Q: if P(x) is in Q, Tm(x) is invertible by B_P, its columns are in Fx(x), so each w that fixes x fixes all vectors, and w = 1. Conversely, if the stabilizer of x is trivial, J(x) and Tm(x) are invertible. P_zero: d_j > 0. P_eq_zero: by orbit, x is in the orbit of 0. P_bound: let delta > 0 be the minimum of |P| on the unit sphere. For |x| >= 1 and y = x/|x| take j with |P(y)| = |P(y)_j|. Then |P(x)_j| = |x|^(d_j) |P(y)_j| >= delta |x|. So P is proper (isProperMap_P). fiber_finite: a fibre is one orbit.

covering. At a point x over Q the derivative J(x) is invertible (hasStrict'), so P is a local homeomorphism there. P is closed and has finite fibres. Such a map is a covering over Q. exists_lift is the lifting theorem for coverings: a convex open set is contractible and locally path connected. lift_unique: at one point u0 the values f(u0) and g(u0) are in one orbit, so g(u0) = w f(u0). The lifts g and w f agree at u0, so they agree on the preconnected set Omega. act_unique: w'^-1 w fixes x, and x has a trivial stabilizer. lift_differentiable: near u the lift is the local inverse of P applied to q. tube: P is closed, so the image of the complement of V is closed and does not contain z.

lift_limit. The fibre over q(u0) is finite. Take disjoint open neighbourhoods U_y of its points. By tube there is a ball around u0 such that f maps its intersection with Omega into the union of the U_y. This intersection is convex, so f maps it into one U_y. The same argument with a smaller neighbourhood of y shows that f tends to y.

h_pos, ze_pow, ze_ne, ze_norm, sc_mul, sc_add and sc_e are direct computations.

infty. P is locally invertible at v1 and P(v1) = -e. Let psi be the local inverse. For large |t| put k(t) = -e + sc_{1/t}(z), which tends to -e, and F(t) = t psi(k(t)). Then P(F(t)) = sc_t(k(t)) = z - t^h e, and F(t)/t tends to v1. The points psi(k(t)) and ze c^-1 psi(k(ze t)) are over the same point k(t) and are both near v1. So they are equal, and this is F(ze t) = c F(t).

4. THE PENCIL IS DIAGONALIZABLE

Ends(q, la, mu, R, S) means: R > 0, q is continuous, q(u) is in Q exactly when u is not in the finite set S, the elements of S have |Re u| < R and |Im u| < R and distinct imaginary parts, la is a lift of q on Re u < -R and mu is a lift of q on Re u > R. Ml(q, la, mu, R, a, b, w) means: there is a lift f of q on strip(a, b) with f = la for Re u < -R and f = w mu for Re u > R.

IsLift.mono, IsLift.act, Ends.Q_left, Ends.Q_right and Ml.mono are direct. Ends.ex: take the lift f on the strip that agrees with la at one point on the left. It agrees with la on the connected left part, and on the right part it is w mu for one w (lift_unique). Ends.uniq: two such lifts agree on the left, so they are equal, and act_unique gives w = w'.

Ends.jump. Cut the strip (a, b) at Re u = Re u0. The left half L and the right half G contain no point of S. Let g be the lift on L that extends la and k the lift on G that extends mu. Let f and f' be the lifts for the lower strip and the upper strip. On the common parts f = g and f' = g on the left, and f = w k and f' = w' k on the right. By lift_limit all these lifts have limits at u0: y is the limit of g, and y1 is the limit of k. So y = w y1 and y = w' y1. So w' w^-1 y = y and P(y) = q(u0).

Ends.count is an induction on the number of the points of S below a. If there are none, w = c0 by Ends.uniq, and dim fixS(1) = n. If there are some, let u0 be the highest one and let w' be the element of the strip below u0. By Ends.jump, w w'^-1 fixes a point y over q(u0), so it fixes Fx(y). So fixS(w c0^-1) contains the intersection of fixS(w' c0^-1) and Fx(y), and its dimension is at least dim fixS(w' c0^-1) - (n - dim Fx(y)) = dim fixS(w' c0^-1) - rk(q(u0)). The induction hypothesis for w' completes the step.

exists_ends. Use the chart F of infty for z. The functions gg(u) = F(exp((l(u) + kappa)/h)), where l is a branch of the logarithm of -u, are lifts of q(u) = z + exp(kappa) u e for large |u|. Three branches are used: l0 = log(-u), l1 = log(u) - pi i and l2 = l1 + 2 pi i. Put la = gg for l0 and mu = gg for l1. For Im u > 0 l0 = l1, so the element far above is 1. For Im u < 0 l0 = l2, and the change of the branch by 2 pi i multiplies the argument of F by ze, so the element far below is c.

mem_K is the definition of the eigenspace, and K_eq is eigen_iff. Eigenspaces for different eigenvalues are independent (K_indep), so the sum of their dimensions is at most n (K_sum_le). mem_Q_iff_K: det B(z - s e) is not 0 if and only if the kernel is 0.

The lower bound. Let T be the set of the roots of z. Choose kappa such that the numbers -s exp(-kappa), s in T, have distinct imaginary parts. Use exists_ends and Ends.count for the strip (R, R + 1), where the element is 1 and c0 = c. As fixS(c^-1) = 0 (c_fix), n is at most the sum of rk(z - s e) over T. As rk(z - s e) <= dim K(z, s) and the sum of the dim K(z, s) is at most n, all these inequalities are equalities (lemma rk_eq_K). So the eigenspaces span V (diagonalizable), and K_finrank follows. K_ker: ker Tm(y) is contained in ker B(P(y)) = K(z, s) and has the same dimension. ker_B is the case s = 0. K_pow is an induction on k. K_sum_zero is the independence of the eigenspaces.

5. FLAT SECTIONS WITH MARKED POINTS

Fix M >= 1. The marks are 0 and the M-th roots of unity in the z-plane, and w = log z is the coordinate. The points over the roots of unity are i st(j). Bs(j) is the set st(j-1) < Im w < st(j+1), Re w < 0.

Web(M, a, f) means: f is analytic at each w with Im w different from all st(j), and at each w with Re w > 0; at a point w with Im w = st(j) and Re w < 0 the function that is f below the line Im = st(j) and a(j) f on and above this line is analytic; and f(w + 2 pi i) = c f(w) for all w. So f jumps by a(j) across the half line to the left of i st(j). glu_j is the function that is f below the height st(j) and a(j) f from this height on.

WL(M, a, p, f) means Web(M, a, f) together with P(f(w)) = qe_p(w) = p - exp(w) e for each w with Re w not 0 or Im w different from all st(j), and f(w) - exp(w/h) v1 -> 0 for Re w -> infinity. The map a is the label of p. Rts(M, p) means that each root u of p (p - u e not in Q) satisfies u (u^M - 1) = 0.

Web.glu_an: below and above the line glu_j is f or a(j) f, and on the line it is the third axiom. Web.inv_diff: an invariant polynomial has the same value on f and on a(j) f, so the jump disappears. Web.smul is clear.

grad_last: B(z + s e) = B(z) + s eta(z), and the derivative at s = 0 gives the statement. The vector v1 is chosen by exists_v1; this gives P_v1, c_v1, v1_reg, v1_ne and v1_mult.

The file also proves the lemma e_im: if J(y) u = e, then P(y) is in Q. Suppose not, and let z = P(y). Average u over the stabilizer of y; then u is fixed by it, and P(y + s u) is outside Q for all s. The matrices N(s) = B(P(y + s u)) are singular with N(0) = B(z) and N'(0) = eta(z). Take unit vectors a_s in ker N(s) and a limit b for s -> 0. Then B(z) b = 0, and eta(z) b is in the image of B(z). So U(z) b = 0 and b is in the image of U(z). As U(z) is diagonalizable, b = 0 (lemma ker_im), a contradiction.

infty' refines infty. The function t psi(k(t)) - t v1 has a limit delta, the derivative at s = 0 of psi(-e + sc_s(z)). From F(ze t) = c F(t) and c v1 = ze v1, c delta = delta. So delta = 0 by c_fix.

lift_eq is lift_unique with act_unique. lift_extend: start the lift on Omega at a point of the intersection with the value of f0, then use lift_eq on the convex intersection. lift_analytic is lift_differentiable for an open set. qe_Q: if p - exp(w) e is not in Q, then exp(w)^M = 1, so Re w = 0 and Im w = st(j) for some j. qe_diff, qe_per and IsLift.shift are clear.

exists_WL. On the half plane Re w > 0 there is a lift FH of qe_p that is F(exp(w/h)) for large Re w, F from infty'. It satisfies FH(w + 2 pi i) = c FH(w). On each strip A(j) = (st(j), st(j+1)) take the lift f_j that agrees with FH for Re w > 0 (lift_extend). On Bs(j) take the lift g_j that agrees with f_{j-1} on the lower part. On the upper part g_j = a(j) f_j for one element a(j) (lift_unique). The shift by 2 pi i carries f_j to c f_j and g_j to c g_j, so a(j + M) = c a(j) c^-1. Put f = FH for Re w > 0, f = f_j on A(j), f = a(j)^-1 g_j on the half lines Im w = st(j), Re w < 0, and f = 0 at the points i st(j). Then all axioms of WL hold. The asymptotic axiom is the last statement of infty'.

lift_limit' is the proof of lift_limit for a filter with a basis of connected sets. qe_lim: exp(w) -> 0 for Re w -> minus infinity. WL.onA, WL.onH and WL.onB are the lifting axiom on three kinds of sets.

WL.left. By lift_limit' f has a limit Y(j) over p in each strip A(j) for Re w -> minus infinity. The lift glu_j on Bs(j) has a limit too. From below it is Y(j-1) and from above it is a(j) Y(j). The shift by 2 pi i gives Y(j+M) = c Y(j).

WL.sing. Near w0 = i st(j) the lifts on Re w > 0, on A(j-1), on A(j) and glu_j on Bs(j) have limits at w0 (lift_limit). On the right all agree with the limit y of f. On the left the limit of glu_j is the limit of f on A(j-1), which is y, and it is also a(j) times the limit of f on A(j), which is a(j) y. So a(j) y = y.

WL.uniq. On Re w > 0, f' = g f for one g in W. Divide by exp(w/h) and let w -> infinity: v1 = g v1, so g = 1. So f = f' on Re w > 0, then on each A(j) (lift_eq), and then glu_j is the same for both on Bs(j). So a(j) = a'(j) by act_unique.

cod_c is c_fix. WL.len. Induction gives a(1)...a(k) Y(k) = Y(0). With Y(M) = c Y(0) the element g = a(1)...a(M) c fixes Y(0). So Fx(Y(0)) is contained in fixS(g), and cod(g) <= n - dim Fx(Y(0)) = dim K(p, 0) by K_finrank. In the same way WL.sing gives cod(a(j)) <= dim K(p, exp(i st(j))). The numbers 0 and exp(i st(j)), j = 1, ..., M, are distinct, so the sum of these dimensions is at most n (K_sum_le). On the other side n = cod(c) <= cod(g) + the sum of the cod(a(j)) (cod_mul, cod_pr, cod_inv). So all inequalities are equalities, and fixS(g) = Fx(Y(0)).

WL.bdd: P(f(w)) = p - exp(w) e is bounded for |exp(w)| <= R, and P is proper. WL.inj. Let g = f - f'. It is a Web for the same a and tends to 0 for Re w -> infinity. For each j, p_j(g(w)) has no jumps and has the period 2 pi i, so it is a function of z = exp(w). This function is bounded near the marks by WL.bdd, so it extends to an entire function, and it tends to 0 at infinity. So it is 0 (Liouville), P(g) = 0, g = 0, and p = p'.

WL.rot. The function th^-1 f(w + i st(1)) has the jumps a(j+1). As th^h = exp(i st(1)), P of it is sc_{1/th}(p) - exp(w) e, and th^-1 exp((w + i st(1))/h) = exp(w/h).

WL.rts. Let z0 be a root that is not a mark and w0 = log z0. Near w0 there is an analytic lift F of qe_p (f or glu_j). The derivative at w0 is J(F(w0)) F'(w0) = -z0 e. So e is in the image of J(F(w0)), and by e_im P(F(w0)) = p - z0 e is in Q, a contradiction.

6. EVERY LABEL WITH ADDITIVE CODIMENSIONS OCCURS

R_det, R_det_pow and R_R are elementary (g^|W| = 1). a_addM is an induction on n, and lf_shift follows with st(j + n M) = st(j) + 2 pi n.

lf(w0, u) is the jump that a section needs near w0: it is a(j) if w0 is on the half line Im = st(j), Re < 0 and u is on or above this line, and 1 in all other cases. A frame FrOK(M, a, U, F) is a matrix function F with F(w + 2 pi i) = R(c) F(w) and det F(w) not 0 for all w, such that u -> R(lf(w0, u)) F(u) is analytic at w0 for each w0 with exp(w0) in U and exp(w0)^M not 1.

ex_eq, ex_eq0 and ex_ok: a frame on one strip of height at most 2 pi extends to all its translates with the factors R(c^n). PhE_an: near the mark i st(j) the frame C diag(exp(t_k log(w - i st(j)))) has the jump a(j) across the half line to the left, because the principal logarithm jumps there by 2 pi i and R(a(j)) C = C diag(exp(-2 pi i t_k)). PhI_ok: C diag(exp(b_k w)) is multiplied by R(c) when w grows by 2 pi i. lam_addM is an induction with lam(j+1) = lam(j) a(j+1). Ph0_ok: for Re w < 0 the frame R(lam(j))^-1 C diag(exp(t_k w)) on the strip j has the jumps a(j), and lam_addM gives the rule for w + 2 pi i. Frr_ok collects these frames for the four kinds of members of the cover: the outside of the unit disc, the unit disc, the images of the strips |Im w - st(j)| < pi/M, and the images of the strips (st(j), st(j+1)), where the frame is the constant 1.

glue. For two members i, j of the cover the matrix Frr_i^-1 Frr_j has the period 2 pi i and no jumps, so it is a function g_ij of z = exp(w). A root of unity is in only one member, and 0 is only in the disc. So the g_ij are an analytic cocycle. BGSplit gives phi_i with g_ij phi_j = phi_i and the diagonal form at infinity. Put Y(w) = Frr_i(w) phi_i(exp(w)) for any member i that contains exp(w). The properties of the list are the properties of the Frr_i and the phi_i.

fixS_conj and cod_conj: g maps fixS(x) onto fixS(g x g^-1). sum_shift: cod(a(M)) = cod(c a(0) c^-1) = cod(a(0)). Web.of reads the axioms of Web from the properties of a column of Y. ev_pow, col_rel and col_ne are elementary. ang_nat: the eigenvalue exp(2 pi i t_k) of g has the power |W| equal to 1, so |W| t_k is an integer, and it is not negative. spec: g has finite order, so it is diagonalizable with eigenvalues of absolute value 1. Write each as exp(2 pi i t_k) with 0 <= t_k < 1. The rank of g - 1 is the number of the t_k that are not 0.

deg. Put G(w) = exp(L0 w) prod_j (exp(w) - exp(i st(j)))^(l_j) / det(Y(w))^m. As det R(g)^m = 1, G has the period 2 pi i and no jumps. By the local forms of Y, det(Y)^m has the order L0 at z = 0 and l_j at the mark j, so G is bounded near the marks. So it is an entire function of z. If the inequality is false, G tends to 0 at infinity, because its exponent there is L0 + sum of l_j - m (sum of b_k + sum of e_k) < 0. Then G = 0, but G is not 0 at a point that is no mark. This is a contradiction.

Web.zero. For T in C and a coordinate s take the invariant polynomial q_T(x) = prod_g (T - (g x)_s). By the hypotheses q_T(f(w)) is a bounded entire function of z with the limit q_T(0) = T^|W| at infinity. So it is constant. For T = f(w)_s the left side is 0. So f(w)_s = 0.

The angle equality. The lemma ang_le says: for the data C0, t0 >= 0 at the centre, te_j >= 0 at the marks and tc < 1 for c, the sum of tc is at most the sum of t0 plus the sum of all te_j, j < M. Proof: apply glue with b_k = tc_k - 1. If e_m <= 0 for some m, the column m of Y tends to 0 at infinity, and its invariants are bounded near the marks. So it is 0 by Web.zero, but det Y is not 0. So all e_m >= 1, and deg with m = |W| gives the inequality. tb_sum, bar_rel and bar_unit are the passage to the conjugate representation, where the angle t not 0 becomes 1 - t. The lemma ang_eq applies ang_le to D and to its conjugate. As the number of the non-zero angles of an element is its codimension and the codimensions add up to n = cod(c), the two inequalities give an equality.

specInf. v1 is an eigenvector of c for exp(2 pi i/h), so it has a non-zero coordinate k0 in the eigenbasis C with t_{k0} = 1/h. By v1_mult the column k0 is a multiple of v1. Put b_{k0} = t_{k0} and b_k = t_k - 1 for the other k. eLL and eLN are the definition of e.

sur. Take the spectral data of g = a(1)...a(M) c, of the a(j)^-1 and of c (spec), and the numbers b_k of specInf. Glue them to Y. With ang_eq and deg, the sum of the e_k is at most n - 1. So some e_m <= 0. Let f0 be the column m of Y. It is not 0 at any point. By the form of Y at infinity, exp(-w/h) f0(w) has a limit y_inf, which is a multiple of v1 and is 0 if e_m < 0, because all other exponents are negative. The function p_j(f0(w)) is an entire function of z (Web.inv_diff and the local forms), and divided by z it has the limit 0 for j not last and P(y_inf)_last for j = last. So P(f0(w)) = q + g0 exp(w) e with g0 = P(y_inf)_last. If g0 = 0, f0 is constant on Re w > 0, because the fibres of P are finite. Then f0 = c f0 = 0, a contradiction. So y_inf = alpha v1 with alpha not 0, and g0 = -alpha^h. Then alpha^-1 f0 satisfies WL(M, a, p, .) with p = sc_{1/alpha}(q). WL.rts gives Rts(M, p).

7. TUPLES, COSETS AND POINTS

For a tuple y = (y_0, ..., y_{M-1}) let rp(y) = y_{M-1} ... y_0, let xt(y) be its extension to all integers with xt(j + M) = c xt(j) c^-1, and let lab(y)(j) = xt(y)(j-1)^-1. xt_nat, xt_per, xt_uniq, lab_per, lab_succ, pr_eq, pr_lab, lab_of, lab_inj and sum_lab are direct computations. So the maps a with a(j + M) = c a(j) c^-1 correspond to the tuples. Len(y) is the condition cod(rp(y)^-1 c) + the sum of the cod(y_i) = n. IsB(y, z) means: there are p, f with WL(M, lab(y), p, f) and Rts(M, p), and z is the limit of f in the strip (st(0), st(1)) for Re w -> minus infinity.

B_exists is sur and WL.left. lims is WL.left with the uniqueness of limits. IsB_P: P(z) = p, so the two sections have the same p, and WL.uniq gives the same label and the same limit. B_uniq: the same label gives the same p by WL.inj; then use IsB_P. B_fix is WL.len with Y(0) = z. B_surj: take the label of P(z) by exists_WL; the limit z' is over the same point as z, so z = w z' (orbit). st0 and th_ne are clear. B_rot: WL.rot shifts the label by one, and the shifted label belongs to the tuple (y_1, ..., y_{M-1}, c y_0 c^-1). Its limit is th^-1 Y(1), and Y(1) = y_0 Y(0) = y_0 z.

PkD(M) is the set of the pairs (A, y) with Len(y) such that A is a coset u {t : fixS(rp(y)^-1 c) is contained in fixS(t)}. Rel((A, y), v) means: v = u z for some u in A and some z with IsB(y, z).

R1 is B_exists. R2: z is unique, and the elements t of the subgroup fix z, because z is in fixS(rp(y)^-1 c). R3 is clear. R4 is B_rot: th^-1 (u y_0^-1)(y_0 z) = th^-1 u z. R5: P(z) = P(z'), so y = y' and z = z' by IsB_P. If u z = u' z, then u'^-1 u fixes z. So it fixes Fx(z) = fixS(rp(y)^-1 c), and the two cosets are equal. R6 is B_fix with the invariance of P. R7 is B_surj. So the relation Rel is a bijection between PkD(M) and the set of the v whose image P(v) has all its roots in the marks.

8. THE MAP THETA

For M >= 0 let Theta_M(x) = Tm(x) U(P(x))^M e. It has polynomial coordinates, because det(eta(z)) is the constant det(eta(0)) and so U is a polynomial matrix (ev_Jp, ev_etap, ev_Up, ev_cp, ev_Tmp, Th_eq). It is equivariant, because P is invariant and Tm(w x) = R(w) Tm(x) (Th_act).

U_sc: B(sc_t z) and eta(sc_t z) are obtained from B(z) and eta(z) by multiplication with diag(t^(d_k)) on the left and diag(t^(h - d_k)) on the right, up to the factor t^h for eta. Th_smul follows with Tm(t x) = t Tm(x) diag(t^(h - d_k)), and e is fixed by this diagonal matrix, because d_last = h. Tp_hom: a polynomial f with f(t x) = t^N f(x) for all t not 0 is homogeneous of degree N.

exists_kap: U(z) is diagonalizable, so e is the sum of its components kap(s) in the eigenspaces K(z, s). kap_ne: suppose that kap(s) = 0 and K(z, s) is not 0. Take y over z - s e and let b be the sum of the kap(t)/(t - s) over t. Then (U(z) - s) b = e, so J(y) Tm(y) b = B(z - s e) b = eta(z) e = h e. So e is in the image of J(y), and by e_im z - s e is in Q. But K(z, s) is not 0, a contradiction.

Bx: J(x) Tm(x) = B(P(x)) = eta U. Th_fix: Tm(x) e = x. So Theta_M(x) = x means Tm(x) (U^M e - e) = 0, and U^M e - e is the sum of the (s^M - 1) kap(s). By Bx and the independence of the eigenspaces, s (s^M - 1) kap(s) = 0 for each eigenvalue s. By kap_ne, s (s^M - 1) = 0. The converse uses that B(P(x)) and Tm(x) have the same kernel. Th_zero: in the same way s^(M+1) kap(s) = 0, so 0 is the only eigenvalue. Then U(P(x)) = 0, e is in K(P(x), 0) = ker Tm(x), and x = Tm(x) e = 0. Th_of_Rts and Rts_of_Th: K(P(x), s) is not 0 if and only if P(x) - s e is not in Q.

So Theta_M is a W-equivariant homogeneous map of degree M h + 1, its only zero is 0, and its fixed points are the x with Rts(M, P(x)).

9. THE FIXED POINTS OF THETA ARE SIMPLE

Let f(T) = T^(M+1) - T. For a polynomial phi in one variable let tp(phi)(x) = trace phi(U(P(x))).

de_cp is the chain rule. dv_Tm_fixed: differentiate Tm(w x) = R(w) Tm(x) for w in the stabilizer of y in a direction u that w fixes. The lemma Ud_tangent: if b is in K(z, s), then the derivative of U at z in the direction B(z - s e) a maps b into the image of U(z) - s. This follows from the derivative of J Tm = eta U at a point y over z - s e in the direction u = Tm(y) a, with dv_Tm_fixed and field_span. The lemma Ud_field: divide f(T) - f(s) by T - s. The direction J(x)(Theta_M(x) - x) is h f(s) e plus a vector of the form B(z - s e) a, and the derivative of U in the direction e is the identity. So on K(z, s) the derivative of U along the field Theta_M - id is h f(s) up to the image of U(z) - s.

ev_aeval, eigC, eig_col, eig_poly and eval_tp are linear algebra with the diagonalizable matrix U(z). tp_field: the derivative of trace phi(U) is trace(phi'(U) dU). In an eigenbasis the diagonal entries of dU along Theta_M - id are h f(mu_k), so the sum is h times trace((phi' f)(U)).

FF_finite: by R7 and R2 the set of the x with Rts(M, P(x)) is the image of the finite set PkD(M). ff_eval, ff_der, ff_ne, ff_dvd: f has simple zeros for M >= 1. Rts_of_tp: if an eigenvalue t0 of U(P(x)) has f(t0) not 0, choose by interpolation a polynomial a with a f = 1 at t0 and 0 at the other eigenvalues. Then tp(a f)(x) is the multiplicity of t0, not 0. ff_U: at a fixed point all eigenvalues are zeros of f. mat_pow_mem is an induction.

The lemma on jets. Let m be the ideal of the variables. A vector A of polynomials with A(0) = 0 gives the derivation Dl_A(f) = sum of A_s d_s f, which acts on the finite dimensional algebra of the polynomials modulo m^N (Dl_apply, Dl_mul, pi_zero, dq_pi). HH is the sum of its generalized eigenspaces for the non-zero eigenvalues. gen_top is the decomposition in generalized eigenspaces. mem_HH: write u = a + b with a of weight 0 and b in HH; then delta(a) = l a, and a is of weight 0, so a = 0. kill: a linear form phi with phi(Dl_A(f)) = 0 gives phi((Dl_A - mu)^k f) = (-mu)^k phi(f). small is the estimate of the monomials.

jets. Suppose that v is not 0 with (dA)(0) v = 0. The form f -> v . grad f(0) is killed by the field, so it is 0 on HH. So there is a function z0 of weight 0 with z0(0) = 0 and a non-zero gradient at 0. Complete it to coordinates y_i of weights mu_i modulo m^N, N = N0 + 2. The products of coordinates have additive weights. So each u in HH is modulo m^N a combination of monomials of non-zero weight, and it vanishes modulo m^N on the axis on which only the coordinate y_{i0} = z0 is not 0. By the inverse function theorem there are points x on this axis near 0 and different from 0. There each element w of the ideal of E satisfies |w(x)| <= C |x|^N. Take s with |x_s| = |x|. By hypothesis |x|^N0 |g(x)| <= C |x|^(N0 + 2) with g(0) not 0. This is false for small x. So v = 0.

Th_simple. Let x0 be a fixed point and A(x) = (Theta_M - id)(x + x0), so A(0) = 0. By tp_field, Dl_A(tp(phi)) = h tp(phi' f) in these coordinates. The lemma tp_HH says that for j >= 1 the class of tp(a f^j) modulo m^N is in HH. The proof goes down from j >= N, where f(U)^j has entries in m^j (ff_U, mat_pow_mem). For the step, decompose a modulo f by interpolation at the zeros s of f. For a polynomial l that vanishes at all zeros of f except s, (l f^j)' f = j f'(s) l f^j modulo f^(j+1). So Dl_A(tp(l f^j)) = h j f'(s) tp(l f^j) modulo terms that are already in HH, with h j f'(s) not 0, and mem_HH applies. By Rts_of_tp, the common zeros of the functions tp(a f) are the finitely many fixed points. So by the Nullstellensatz, for each coordinate s a power of (X_s - x0_s) g is in the ideal of these functions, where g(x0) = 1 and g is 0 at the other fixed points. So the hypotheses of jets are true for the set E of the functions tp(a f), and a vector fixed by the derivative of Theta_M at x0 is 0.

Th_count: a homogeneous map of degree D = M h + 1 >= 2 on a space of dimension r whose only zero is 0 and whose fixed points are simple has exactly D^r fixed points (Bezout, in the library). Apply this on E.

10. THE COUNT OF THE FACTORIZATIONS

The statements of this part are used by the main theorems. Let n be the number of the indices. By Th_count the number of the x with Rts(M, P(x)) is (M h + 1)^n (FF_ncard). With R1 to R7 this is the number of the elements of PkD(M) (park_ncard).

The lemma red_count says: the number r of the tuples (y_0, ..., y_{n-1}) with cod(y_i) = 1 and y_{n-1} ... y_0 = c satisfies r |W| = n! h^n. Proof. Let sz(y) be the number of the letters of y that are not 1. If Len(y) holds, sz(y) <= n, with equality exactly for the tuples with n letters of codimension 1, the other letters 1, and the product c (Len_full). There are C(M, n) r such tuples (cT_choose), and for them the subgroup of the coset is trivial, so each gives |W| elements of PkD(M). The other tuples have at most n - 1 letters different from 1, and their number is at most a constant times M^(n-1) (few). So for all M >= 1, |W| C(M, n) r <= (M h + 1)^n <= |W| C(M, n) r + const M^(n-1). Compare the coefficients of M^n for M -> infinity: |W| r/n! = h^n.

11. GROUPS OF MATRICES

A datum PDat has only invariants p with the generating property and fields q with the generating property. grad_comp is the chain rule. loc1: let g be a polynomial with g(y) = 1 and g = 0 at the other points of the orbit of y. Then chi = 1 - (1 - g^M)^M is 1 modulo the M-th power at y and 0 modulo the M-th power at the other points. The average over W of chi times the translate of f is an invariant polynomial with the required jet. grad_span: apply loc1 with M = 2 to the linear form u. det_J_ne_zero: at a regular point each linear form is in the span of the gradients. field_span: average g times the constant vector u over W; the result is an equivariant field F with F(y) = u times the order of the stabilizer; expand it by the generating property. det_Tm_ne is the case of a trivial stabilizer.

Now W is a subgroup of GL_n(C). IsFinIrr(W): W is finite, its only stable subspaces of C^n are 0 and C^n, and W is not trivial. BasicInv(W, f, d): f_i is homogeneous of degree d_i and invariant, and each invariant polynomial is a polynomial in the f_i. BasicFields(W, f, theta, ds): the coordinates of the field theta_j are homogeneous of degree ds_j + 1, theta_j is equivariant, and each equivariant polynomial field is a combination of the theta_j with coefficients that are polynomials in the f_i. IsDuality(W, h): there are such f, d, theta, ds with d_i + ds_i = h for each index i. IsRegFor(W, c, zeta): c has an eigenvector v for zeta such that w v = v implies w = 1. A good map of degree D (IsGoodMap) is an n-tuple of homogeneous polynomials of degree D that is equivariant, has the only common zero 0, and at each fixed point x the matrix of the derivative of theta - id is invertible.

exists_datum. Take f, theta and v. By det_J_ne_zero and det_Tm_ne the matrices J(v) and Tm(v) are invertible. d_i >= 2: if d_i = 0, a row of J(v) is 0; if d_i = 1, f_i is an invariant linear form, its kernel is a stable subspace, and with the irreducibility W is trivial or the form is 0. Some ds_j is 0: expand the Euler field x in the theta_j at t v and let t -> 0. If ds_j = 0, theta_j is a linear equivariant map, so it is a multiple of the Euler field (Schur). As Tm(v) is invertible, only one index last has ds = 0. Replace theta_last by the Euler field. By the duality d_last = h, and the other d_j are smaller than h. So all axioms of CDat hold. mat_ext and cod_rank (rank and nullity) are elementary, and rev_ofFn is about lists.

Theorem factorization_count: let W be finite, irreducible and not trivial, IsDuality(W, h), and c with a regular eigenvector for exp(2 pi i/h). Then the number of the n-tuples (t_1, ..., t_n) in W with rank(1 - t_i) = 1 and t_1 ... t_n = c, multiplied by |W|, is n! h^n. This is red_count for the reversed tuples; a tuple of n letters with n non-trivial letters has no letter 1.

12. THE STRONG PARKING THEOREM

For c in W and k >= 0, RPark(c, k) is the set of the pairs (A; v_0, ..., v_k) with v_0 v_1 ... v_k = c, the sum of the ranks of the 1 - v_i equal to n, and A = u {t in W : t fixes each point that v_0 fixes} for some u in W. W acts by left multiplication on A (Ract). For k >= 1 the generator Rgen of the cyclic action maps (A; v_0, ..., v_k) to (A v_0 ... v_{k-1} c^-1; b v_0 b^-1, b, v_1, ..., v_{k-1}), b = c v_k c^-1.

pair, orb and marks are the theorem of Burnside on the table of marks. If A and B have equal numbers of fixed points for all subgroups, take a stabilizer that is maximal among all stabilizers of points of A and B. It occurs in both sets. Then two orbits are isomorphic; remove them and use induction on the number of points.

The dictionary. dict(A, y) = (A, (x^-1, y_0^-1, ..., y_{M-1}^-1)) with x = rp(y)^-1 c. prod_inv' and mat_inv_fix are elementary. The product of the entries of dict is c^-1, and the condition Len becomes the condition on the ranks. So dict is a bijection from PkD(M) onto RPark(c^-1, M) (dict_bij). rot_x and dict_rot are computations in the group: the rotation of the tuples in R4 corresponds to the inverse of Rgen. simple_of and of_simple say that the determinant of d(theta - id) is not 0 if and only if d theta has no fixed vector other than 0. reg_inv is clear.

parking. Let c have a regular eigenvector for exp(-2 pi i/h). Apply exists_datum to c^-1 and take theta = Theta_M with M = k = m + 1. It is a good map by Tp_hom, Th_zero, Th_act and Th_simple, and it has (k h + 1)^n fixed points by FF_ncard. By R1, R2, R5, R6, R7 the relation Rel gives a bijection between PkD(M) and the set of the fixed points. Phi is its inverse followed by dict. R3 gives the rule for W, and R4 with dict_rot gives the rule for om. Here the splitting theorem BGSplit is used as a proved theorem, so the statement has no such hypothesis.

mat_mul and mat_one are clear. good_equiv: om^(k h + 1) = om, and theta is homogeneous and equivariant. The lemma good_count: for each set S of pairs (w, j) the number of the fixed points x of a good map theta of degree k h + 1 with om^j w x = x for all (w, j) in S is (k h + 1)^(dim E), E the space of the vectors with this property; theta maps E into E, and the Bezout count applies on E. So this number does not depend on theta. good_iso is then marks for the group W x Z that acts by (w, j) x = om^j w x. The lemma parking_all is the combination of parking with good_iso: for h >= 1 the bijection Phi with the same two rules exists for every good map of degree k h + 1.

13. THE BRAID ACTION ON THE FACTORIZATIONS

For z in C^s call s a root of z if z - s e is not in Q. There are at most n roots (K_sum_le). A chart of z with the bound rho (IsCh) is a function xi on Re w > rho with P(xi(w)) = z - exp(w) e in Q, xi(w + 2 pi i) = c xi(w) and xi(w) - exp(w/h) v1 -> 0. It exists, uniformly for z in a ball, by the construction of infty' with parameters, and two charts of z are equal where both are defined, because c-equivariant lifts with the same asymptotics are equal. WL.ch: a section WL is a chart on Re w > 0. LiftOn.mono and LiftOn.act are clear. IsCh.far: each s with |s| > exp(rho) is exp(w) with Re w > rho.

For a direction theta put X(s) + i Y(s) = exp(-i theta) s, with X = X_theta and Y = Y_theta. IsCh.half: on a half plane X_theta > R >= exp(rho) the function xi(lm_theta(s)) is a lift. Take a line Y_theta = y without roots and the lift f on this line that is the chart at the right end X_theta -> infinity. At the left end f is w times the chart in the direction theta + pi. This is the relation Om(z, theta, y, w). It does not depend on the chart and the bound (Om.with), and it determines w (Om.uniq). gap is the statement that a finite set has a positive distance from a point outside.

For a root r let rho(z, theta, r) = w_above w_below^-1, where w_above and w_below are the elements of the lines just above and just below the height Y_theta(r). Lines below all roots have the element c^-1, lines above all roots the element 1.

The product rule. Let theta < theta' < theta + pi, let L' list the roots in decreasing order of Y_theta', and let y be a height without roots for theta. Then w^-1, for the element w of the line Y_theta = y, is the product of the rho(z, theta', r) over the r in L' that lie above this line, in the order of L'. To see this, move a line of the direction theta' from far below to far above and compare its lift with the lift on the fixed line at the point of intersection. The comparison element changes only when the moving line passes a root above the fixed line, and then by the factor rho(z, theta', r).

comb is a statement on lists. A Hurwitz move replaces two neighbours a, b by a b a^-1, a. HE is the equivalence relation that these moves generate, so HE.refl, HE.symm and HE.trans hold. Moving an element x to the left through a block B conjugates it by the product of B. By induction along L, the hypothesis on rho makes the tuple of rho equivalent to the tuple of rho'. cmp is comb with the product rule at heights just above and just below each root. Srt.nodup and Srt.gen are clear.

Ranks. cod(rho(z, theta, r)) is at most the dimension of K(z, r): the two lifts near r have a common limit that rho fixes up to conjugation. The product of all rho(z, theta, r) in the order of L is c. cod_list is the subadditivity of cod. So for a good point z, that is, with n different roots (Good.len), each rho has codimension 1.

The class is constant. The set of the lists that are Hurwitz equivalent to the tuple of a good point z for a direction in (0, pi) does not depend on the direction (cmp, with a third direction). It is locally constant in z, because the elements of n + 1 fixed separating lines are locally constant. The good points are the points where the Hankel determinant det(trace U^(i+j)) is not 0. So on a complex line through a good point only finitely many points are not good, and the complement of a finite set in C is connected. So all good points have the same class.

Every factorization occurs. Let r_1 ... r_n = c with additive codimensions. Take M = 4 n + 4 and the label a with a(j) = r_{n+1-j}^-1 for 1 <= j <= n and a(j) = 1 for n < j <= M. The marks 1, ..., n have angles in (0, pi/2). By sur there is a section with this label. For heights sin(alpha_k) with angles alpha_k between the marks, a horizontal line passes the marks in a way that its element is a partial product of the inverses of the r_i. So the elements of n + 1 parallel lines are w_0 = 1, w_i = r_i^-1 w_{i-1}. If all cod(r_i) = 1, the n differences are not trivial. So there is exactly one root between neighbouring lines, the base point is good, and its tuple is (r_1, ..., r_n).

The result is the lemma hurwitz: any two factorizations of c in n elements of codimension 1 are Hurwitz equivalent. The lemma c_fact: by the count n! h^n/|W| > 0 there is a factorization of c in n elements of codimension 1. So good_ex holds, and the good points are dense. rank_len: apply the construction to the factorization c = w (w^-1 c). The middle line has the element w^-1. This does not change at a near good point z, and there the product rule writes w as a product of root elements of codimension 1. With cod_rest their number is cod(w). factor_len: the same for each factor of a factorization with additive codimensions, after a conjugation.

For a group W of matrices with the hypotheses of factorization_count this gives two theorems. single_orbit: any two n-tuples of reflections with the product c are related by braid moves (..., a, b, ...) -> (..., a b a^-1, a, ...) and their inverses. coxeter_length: c is a product of n reflections and not a product of fewer than n reflections.

The reflection length rlen(w) is the least length of a list of reflections with the product w, and infinity if there is no such list. rlen_le is the definition. rank_inv: 1 - w^-1 = -w^-1 (1 - w). rlen_add: rank(1 - v) <= rlen(v) always, and the ranks in a factorization of c have a sum of at least n; if the ranks add up to n, factor_len gives rlen(v_i) = rank(1 - v_i). rlen_add' is rlen_add for the inverse reversed factorization of c^-1. LPark(c, k) is defined as RPark(c, k) with the reflection lengths in the place of the ranks, so LPark_eq follows. The lemma parking_len is parking_all with LPark.

14. OTHER ROOTS OF UNITY

exists_aut: both primitive N-th roots of unity are roots of the cyclotomic polynomial, which is irreducible over Q. So there is an isomorphism of the two subfields that they generate, and it extends to C by transcendence bases, because C is algebraically closed. Apply tau to all matrix entries and to all coefficients. The conjugate group tau(W) has the same properties, invariants, fields, good maps, ranks and reflection lengths, and an eigenvalue zeta goes to tau(zeta).

parking_prim: choose tau with tau(omega) = exp(2 pi i/(k h)), apply parking_len to tau(W) and tau(c), and go back. good_exists: go back with the map theta of the theorem parking. good_equiv' is as good_equiv. parking_fixed_prim: by the bijection Phi the elements a with w Rgen^j(a) = a for all (w, j) in S correspond to the fixed points x of theta in the space E of the x with omega^j w x = x. theta maps E to itself, and the Bezout count gives (k h + 1)^(dim E).

15. THE DUALITY FROM A FACTORIZATION

Here the duality is not assumed. For a datum PDat: integral: x is a zero of the monic polynomial prod_w (T - x(w .)), whose coefficients are invariant and so polynomials in the p_j. aeval_inj: the ring of all polynomials is algebraic over C[p_1, ..., p_n], so the n polynomials p_j are algebraically independent. P_surj: lying over for maximal ideals. orbit: if x and x' are not in one orbit, there is a polynomial that is 1 on the orbit of x and 0 on the orbit of x'; the product of its translates is an invariant that separates x and x'.

A datum QDat has basic invariants p_j of degrees d_j with 2 <= d_j <= h, basic fields q_j with coordinates of degree m_j, h >= 2, and a vector v with trivial stabilizer and c v = exp(2 pi i/h) v. P_act, inv_p, Tm_act, J_act, P_smul, J_smul, Tm_smul, act_eq_all and P_zero are elementary. fiber_finite follows from orbit. P_v: exp(2 pi i/h)^(d_j) P(v)_j = P(v)_j, and exp(2 pi i d_j/h) is not 1 for 2 <= d_j < h.

The eigenvalues of c. J(v) is invertible (hJu). From J(c v) R(c) = J(v) the columns of J(v)^-1 are eigenvectors of c for exp(2 pi i tc_j), tc_j = (h + 1 - d_j)/h, and 0 < tc_j < 1 (hpos, htc). So c has no eigenvalue 1 (c_fix, cod_c). specInf: d_{k0} = h for an index k0 with (J(v) v)_{k0} not 0 (Euler and P_v). Replace the column k0 by v and subtract 1 from the other angles.

sec. Let a be a label with a(1)...a(M) c = 1 and with codimensions that add up to n. As in the proof of sur, glue the frames, with trivial monodromy at 0. The angle equality and the degree inequality give a column f0 with P(f0(w)) = q + exp(w) gamma. Here gamma is supported on the indices with d_j = h, it is not 0, and it is P(alpha v) with alpha not 0. The angle equality says that the sum of the tc_k is the sum of all te_{j,k}.

The local orders. Let M = n and let all a(j) have codimension 1. Near the mark i the section has the form of Loc: in an eigenbasis C of the monodromy r = a(i)^-1, all coordinates but the coordinate k1 have limits, and the coordinate k1 is of the order rho^A, where rho = |u - w_i| and 0 < A < 1 is the only non-zero angle of r. rA and bd are clear, and col_eq is matrix multiplication. expo compares coefficients: if f(xi') = zet^-1 f(xi), each monomial has A (m_{k1} + 1) in the positive integers. The derivative of the invariants in the direction of the root is such a function. So it is of the order rho^(1 - A) at least, and det J(f0(u)) = O(rho^(1 - A)) (the lemma J_order). If det J has exactly this order, the kernel of J at the limit point y0 is the root line. So the stabilizer of y0 fixes the hyperplane of r. Then field_span and an averaged field in the direction of the root give rho^A = O(det Tm(f0(u))) (the lemma T_order).

The global count (count_le). Powers of det J and det Tm are polynomials in the invariants: det J(x)^N = phi_J(P(x)), det Tm(x)^N = phi_T(P(x)), N = |W|. On the line q + t P(alpha v) the polynomial phi_J has the degree N (sum of the d_j - 1)/h, and phi_T has the degree N (sum of the m_j)/h, because these polynomials are weighted homogeneous and do not vanish at P(alpha v). At the mark i the multiplicity of phi_J is at least N (1 - A_i). The sum of these numbers is N (n - sum of A_i) = N (sum of the d_j - 1)/h, because the sum of the A_i is the sum of the tc_j. This is the degree of phi_J. So all these inequalities are equalities, and phi_J has no other zeros on the line. By T_order the multiplicity of phi_T at the mark i is at most N A_i, and its zeros are among the zeros of phi_J, because det J(y) not 0 implies a trivial stabilizer and det Tm(y) not 0. So N (sum of the m_j)/h <= N sum of the A_i = N (sum of the h + 1 - d_j)/h. This gives sum of the (d_j + m_j) <= n (h + 1).

The pairing. The columns of J(v)^-1 and of Tm(v) are two eigenbases of c with the eigenvalues exp(2 pi i (1 - d_j)/h) and exp(2 pi i m_j/h). So there is a permutation s with h | d_j + m_{s(j)} - 1 for all j, and d_j + m_{s(j)} >= h + 1. With count_le all these inequalities are equalities. This is the statement duality.

degree_ge_two is the first step of the proof of exists_datum. cod_rank' is as cod_rank. duality_of_length: use the datum QDat with m_j = ds_j + 1 and the label of the reversed tuple of the reflections. The splitting theorem is used as a proved theorem.

CoxC(W, h, rho, c) is the condition: rho is a primitive h-th root of unity; there are basic invariants of degrees d_i <= h and basic fields; c has a regular eigenvector for rho; c is a product of n reflections. dual, count, orbit, rlen_c and add_iff carry the results for exp(2 pi i/h) to rho by a field automorphism, with duality_of_length, factorization_count, single_orbit, coxeter_length and rlen_add. The permutation s is used to number the basic fields again, so that d_i + ds_i = h for each i.

Two main theorems follow.

theoremA: let W be finite, irreducible and not trivial, h > 0, rho a primitive h-th root of unity, W with basic invariants of degrees at most h and basic fields, and c with a regular eigenvector for rho. Then IsDuality(W, h) holds if and only if c is a product of n reflections of W. One direction is dual, the other is coxeter_length.

CoxC.park (the parking theorem): let k = m + 1 >= 1, omega a primitive root of unity of the order k h, h > 0, W finite, irreducible and not trivial, and c with CoxC(W, h, (omega^k)^-1, c). Then (1) there is a good map of degree k h + 1; (2) for each good map theta of this degree there is a bijection Phi from its fixed points onto LPark(c, k) with Phi(w x) = w Phi(x) and Phi(omega x) = Rgen(Phi(x)); (3) for each set S of pairs (w, j) the number of the elements of LPark(c, k) fixed by all w Rgen^j is (k h + 1)^d, d the dimension of the space of the x with omega^j w x = x for all pairs. This is dual with good_exists, parking_prim and parking_fixed_prim. With S empty or S = {(1, 0)}, the number of the elements of LPark(c, k) is (k h + 1)^n.

16. THE INTERVAL [1, c] AND THE CHAINS OF COSETS

Let W be finite, irreducible and not trivial, h > 0, and CoxC(W, h, rho, c). NCpart(c) is the set of the p in W with rlen(p) + rlen(p^-1 c) = n, and absLe(p, q) means rlen(p) + rlen(p^-1 q) = rlen(q). Rep(c) is the natural representation of W on C^n with the marked element c. Then cod(w) = rank(1 - w) (Rep_cod), the representation is faithful (Rep_one), and cod(c) = n, because the ranks of the factors of c have at least the sum n (cod_c'; see add_iff and rlen_c). cod_add_fin is the rank formula, and eq_one_of_cod follows from it. By add_iff the condition on the reflection lengths in NCpart(c) and in LPark(c, k) is the same condition on the codimensions (mem_LPark). mat_mulVec, mat_inv_mulVec, mem_cosetFix_self and pprod_one are clear.

Lemma 1 (fix_of_add). If cod(p) + cod(p^-1 q) = cod(q), then Fix(q) is contained in Fix(p). Proof: Fix(p) intersected with Fix(p^-1 q) is contained in Fix(q), and its dimension is at least n - cod(p) - cod(p^-1 q) = dim Fix(q). So the two spaces are equal.

Lemma 2 (im_le). If Fix(q) is contained in Fix(p), then im(p - 1) is contained in im(q - 1). Proof: let K be the group of the elements that fix Fix(q) pointwise and E the sum of the elements of K. The image of E is Fix(q), and im(g - 1) is in ker E for g in K. As dim im(q - 1) = cod(q) = dim ker E, im(q - 1) = ker E, and this space contains im(p - 1).

Lemma 3 (cod_between). Let cod(p) + cod(p^-1 c) = n, the same for q, and Fix(q) contained in Fix(p). Then cod(p) + cod(p^-1 q) = cod(q). Proof: c - 1 is bijective. For q the image of q - c is (c - 1) Fix(q), because it contains this space and has the dimension cod(q^-1 c) = dim Fix(q). The same holds for p. So im(q - c) is contained in im(p - c), and im(p - q) is contained in the intersection of im(q - 1) and im(p - c), by Lemma 2 and by p - q = (p - 1) - (q - 1) = (p - c) - (q - c). The sum of these two spaces contains im(c - 1), that is, C^n. So the dimension of the intersection is cod(q) + (n - cod(p)) - n, and cod(p^-1 q) <= cod(q) - cod(p). The other inequality is the subadditivity.

order: add_iff for the factorization c = p (p^-1 q)(q^-1 c) changes absLe(p, q) into cod(p) + cod(p^-1 q) = cod(q). Lemmas 1 and 3 give the first statement. If Fix(p) = Fix(q), Lemma 3 gives cod(p^-1 q) = 0, so p = q.

pp_add: in a factorization with codimensions of the sum n = cod(c), the subadditivity makes all partial products additive. Then Lemma 1 applies.

chains. For a = (A; v_0, ..., v_k) the chain toChain(a) has the members C_i = {t s : t in A, s fixes each vector that v_0 ... v_i fixes}, 0 <= i < k. ChainPark(c, k) is the set of the k-tuples (C_0, ..., C_{k-1}), increasing for the inclusion, for which there are one u in W and elements pi_i of NCpart(c) with C_i = cosetFix(u, pi_i). If A = cosetFix(u, v_0), then C_i = cosetFix(u, v_0 ... v_i) (toChain_eq). By pp_add the chain of an element of LPark(c, k) is in ChainPark(c, k). Injective: an inclusion of cosets cosetFix(u, p) in cosetFix(u', p') implies that p fixes each vector that p' fixes. So equal chains have partial products with equal fixed spaces, these products are equal by order, and so all v_i are equal, also v_k, because the full product is c; and A = C_0. Surjective: for a chain with the elements pi_0, ..., pi_{k-1} put g_0 = 1, g_{i+1} = pi_i, g_{k+1} = c and v_i = g_i^-1 g_{i+1}. The product of the v_i is c, and by Lemma 3 the codimensions of the v_i add up to n. The chain of (cosetFix(u, v_0); v) is the given chain. The rule for the action of W is clear.

17. REFLECTIONS, MIRRORS AND REGULAR ELEMENTS

lf1(u) is the linear form with the coefficients u; lf1_eval, lf1_deg and lf1_ne are clear. exists_reg: C^n is not a finite union of proper subspaces.

mirror_of_stab: let W be finite with basic invariants and basic fields, and let v in C^n be fixed by some w1 not 1. (The Lean statement also has as a hypothesis a vector v0 with trivial stabilizer; it exists by exists_reg.) Then a reflection of W fixes v. Proof: the polynomial F = det J is not 0, and F(x) = 0 exactly for the x with a non-trivial stabilizer. (If w x = x and w y is not y, then J(x)(w y - y) = 0; the other direction is det_J_ne_zero.) Let p be an irreducible factor of F with p(v) = 0. For each w not 1 take a linear form that is not 0 and that is 0 on Fix(w). The product of these forms is 0 on the zero set of p, so p divides the product by the Nullstellensatz, and p is a multiple of one form. So the zero set of p is a hyperplane H. It is covered by the spaces Fix(r), r not 1, so it is contained in one of them. This r is a reflection and fixes v. reg_iff_mirror and regFor_iff_mirror follow, because a reflection is not 1.

schur_field: a basic field of codegree 0 is linear, theta_j(x) = A x, and A commutes with W. An eigenspace of A is invariant and not 0, so it is C^n. deg_pos: if d_i = 0, f_i is constant, but P is surjective by P_surj.

exists_regular. Let d_i + ds_i = h for all i. (1) Some ds_j is 0: write the field x as the sum of the a_j(P(x)) theta_j(x), put x = t v with v not 0, divide by t and let t go to 0; if all ds_j > 0, this gives v = 0. So d_l = h for an index l, and h > 0. (2) Let v be a point with P(v)_l = 1 and P(v)_i = 0 for i not l. Then v is not 0, and P(rho v) = P(v), so c v = rho v for some c in W. (3) The stabilizer of v is trivial. Let w1 v = v, x in C^n and y = w1 x - x. The gradients of the f_i at v are invariant under w1, so they are 0 on y, and the same holds at all rho^k v. Let g be a polynomial that is 1 at v, 0 at the other points of the orbit of v, and with gradient 0 at all these points (g = 3 kappa^2 - 2 kappa^3 for an interpolation polynomial kappa). The field F(x) = sum over w of g(w^-1 x) w v is equivariant, F(rho^k v) = N_k rho^k v with N_k the number of the w with w v = rho^k v, and the derivative of F at rho^k v is 0. Write F as the sum of the a_j(P) theta_j and A_j = a_j(P(v)). The value and the derivative in the direction y at rho^k v give: sum of the A_j rho^(k ds_j) theta_j(v) = N_k v, and sum of the A_j rho^(k ds_j) D_y theta_j(v) = 0. Add these equations for k = 0, ..., h - 1. As 0 <= ds_j < h, only the j with ds_j = 0 remain, and for them theta_j(x) = l_j x. With L = h times the sum of these A_j l_j this is L v = (sum of the N_k) v and L y = 0. As N_0 > 0, L is not 0, so y = 0. So w1 x = x for all x.

duality_pos is h = d_i + ds_i >= d_i > 0. coxC_of_duality is theoremA. regular_conj: let c v = rho v and c' v' = rho v'. For the degrees of W under the duality only one d_j is h and the others are smaller, so P(v) and P(v') have only this coordinate. For a suitable t in C, P(t v) = P(v'), so w (t v) = v' for some w. Then c' and w c w^-1 have the same value at v', and the stabilizer of v' is trivial. regular_order: c^k v = rho^k v, and the stabilizer of v is trivial, so c^k = 1 if and only if rho^k = 1.

18. BASIC INVARIANTS AND BASIC FIELDS EXIST

Notation: sb(w, p)(x) = p(w x); IsInv(W, p) is the invariance; hc(m, d, g) is the component of g of degree m - d; avg is the average over W; II is the ideal of all polynomials that is generated by the homogeneous invariants of positive degree. The statements eval_sb, hc_hom, comp_of_hom, comp_mul, IsInv.comp, IsInv.hc, IsInv.zero, IsInv.C, IsInv.mul, IsInv.add, avg_isInv, avg_mul, avg_of, IsEquiv.comp and IsEquiv.hc are direct: the action of W keeps the homogeneous components, and the average is linear over the invariants.

refl_form: for a reflection r, 1 - r = a u^T with a, u not 0. So x_i(r x) - x_i(x) = -a_i (u . x), and the statement follows for products and sums.

chev (the lemma of Chevalley). Let W be finite and generated by its reflections, f0 and the finitely many f_i invariants, f0 not in the ideal of the ring of the invariants that is generated by the f_i, and f0 g0 + (sum of the f_i g_i) = 0 with g0 homogeneous. Then g0 is in II. Proof by induction on the degree of g0. If g0 is a constant a, the average of the relation gives a = 0. For a reflection r subtract the relation from its image under r and divide by lf1(u). By refl_form this gives a relation with the quotient of sb(r, g0) - g0 by lf1(u), of a smaller degree, in the place of g0. So sb(r, g0) - g0 is in II. As II is stable under W and the reflections generate W, sb(w, g0) - g0 is in II for all w. The average of g0 is in II, so g0 is in II. If f0 and the f_i are homogeneous, the statement holds for each g0 (chev'), component by component.

rel_unit. Let u_i be finitely many vectors of homogeneous polynomials, with a matrix A for each w such that A u_i(w x) = u_i(x) for all i, and with a non-trivial relation, sum of the H_i u_i = 0. Then there are an index i0 and polynomials V_j such that all entries of u_{i0} + (sum over j not i0 of the V_j u_j) are in II. Proof: multiply with the product of the translates of one H_i that is not 0 and take the average; so the H_i can be taken as invariants, and then as homogeneous. Take a smallest set T of indices such that the H_i, i in T, generate the ideal of the ring of the invariants that all H_j generate, and write H_j as the sum over i in T of H_i b_{ji}. The relation becomes: sum over i in T of H_i (sum over j of b_{ji} u_j) = 0. For i0 in T, chev' says that the sum over j of b_{j i0} u_j is in II, and b_{i0 i0} = 1.

exists_basicInv: a finite W that is generated by its reflections has basic invariants f_1, ..., f_n, with d_i > 0 if f_i is not 0, and the f_i generate II. Proof: II has a minimal finite set of generators that are homogeneous invariants of positive degree. There are at most n of them. If not, their gradients are more than n vectors of length n, so they have a relation, and rel_unit applies. Take the scalar product with x. By the formula of Euler, d_{i0} f_{i0} + (sum of the V_j d_j f_j) is the sum of the f_l (sum of the x_k c_{kl}). In the component of degree d_{i0} the coefficient of f_{i0} on the right is the constant term of sum of the x_k c_{k i0}, that is 0. So f_{i0} is in the ideal of the others, against the minimality. Add zeros to get n polynomials. They generate all invariants, by induction on the degree and with the average. (By basicInv_free no f_i is in fact 0 if W is irreducible.)

exists_basicFields: let W be also irreducible. An equivariant field has no constant term, because a vector fixed by W is 0. So the module of the equivariant combinations has a minimal finite set of generators that are homogeneous equivariant fields of positive degree. By rel_unit and a degree argument, again with the average, there are at most n of them. Add zeros. The average changes the coefficients of an equivariant field into invariants. Together this is exists_basic.

19. THE DEGREES, AND THE EQUIVALENCE FOR REFLECTION GROUPS

IsCRG(W) means: W is a finite irreducible non-trivial subgroup of GL_n(C) that is generated by its reflections. A list of degrees is the list d of some basic invariants, a list of codegrees is the list ds of some basic fields. exists_degrees is exists_basic.

orbit_inv: two different orbits are separated by the average of an interpolation polynomial. Jac_f(x) is the matrix of the partial derivatives; Jac_poly, Jac_smul and hom_of_smul are elementary. fields_change: the two systems of basic invariants generate the same ring. Jac_ne is det_J_ne_zero and det_Tm_ne.

degrees_unique and codegrees_unique: two lists of degrees of a finite W with basic fields are equal up to a permutation, and the same holds for two lists of codegrees. Proof: let f_i = phi_i(f'). By the chain rule Jac_f(x) = Jac_phi(f'(x)) Jac_f'(x). At x = t v, v with trivial stabilizer, the entry (i, j) of A(t) = Jac_phi(f'(t v)) satisfies A(t)_{ij} t^(d'_j - 1) = t^(d_i - 1) A(1)_{ij}. A(1) is invertible, so there is a permutation s with A(1)_{s(j) j} not 0 for all j. For t to 0 this gives d'_j <= d_{s(j)}. With the two systems exchanged there is a permutation for the other inequality, so the sums are equal and all inequalities are equalities (perm_le, perm_eq). The proof for the fields is the same, with the matrix that writes one system of fields by the other. degrees_perm and codegrees_perm follow. duality_iff_lists: order the basic fields again with the permutation.

IsCox(W, h, rho, c) is: rho is a primitive h-th root of unity; all entries of some list of degrees are at most h; c v = rho v for some v that no reflection of W fixes; c is a product of n reflections. For a reflection group this is the same as CoxC (IsCox.toCoxC, CoxC.toIsCox), by exists_basic and regFor_iff_mirror.

reflection_A: by duality_iff_lists the left side is IsDuality(W, h). If it holds, exists_regular gives c, and coxC_of_duality and CoxC.toIsCox give IsCox. If IsCox holds for some c, dual gives the duality.

20. GENERATION

closure_basic is exists_basicInv for the subgroup.

subgroup_eq: let W' be a subgroup of the finite group W, both with basic invariants f' and f, the degrees d_i of W at most h, rho a primitive h-th root of unity, h > 0, v a vector with a trivial stabilizer in W and det Jac_f(v) not 0, and c in W' with c v = rho v. Then W' = W. Proof: let f_i = phi_i(f') and M(z) = Jac_phi(z). As above, M(f'(t v))_{ij} t^(d'_j - 1) = t^(d_i - 1) M(f'(v))_{ij}. If M(f'(v))_{ij} is not 0, t to 0 gives d'_j <= d_i. For t = rho, f'(rho v) = f'(c v) = f'(v), so rho^(d'_j) = rho^(d_i); as both numbers are between 1 and h, d'_j = d_i. So the two lists have the same sum. det Jac_f and det Jac_f' are homogeneous of the same degree, so det M(f'(x)) is a constant, not 0, and M(0) is invertible. So phi is injective near 0, and by the homogeneity f(a) = f(b) implies f'(a) = f'(b) for all a, b. So each orbit of W is an orbit of W' (orbit_inv). For g in W there is w' in W' with w' v = g v, so g = w'.

CoxC.generate: the subgroup W' generated by t_1, ..., t_n contains c and has basic invariants by closure_basic, so W' = W by subgroup_eq. reflection_main is the collection of count, orbit, CoxC.generate and CoxC.park.

21. THE STABILIZERS OF THE FIXED SPACES

inj_near is the inverse function theorem. isRefl_conj: 1 - g t g^-1 = g (1 - t) g^-1. A reflection t in a shortest factorization of p satisfies absLe(t, p): move t to the front by conjugation. If p is in NCpart(c) and absLe(t, p), then t is in NCpart(c), by the subadditivity of rlen and rlen(c) = n.

parabolic_le: let CoxC(W, h, rho, c), p in NCpart(c), and let t_1, ..., t_k be reflections of W whose group contains p. Then this group contains each g in W that fixes each vector that p fixes.

Proof, first for rho = exp(2 pi i/h). Apply sec to a label with two marks whose monodromies at the marks are p and an element conjugate to p^-1 c; the codimensions add up to n. As in section 15, the degree of phi_J on the line is equal to the sum of the two lower bounds for its multiplicities at the marks, so both bounds are equalities. (The lower bound for a monodromy r with the angles te_k uses all coordinates of an eigenbasis: the entry of J(C xi) C in the column k is of the order rho^(1 - te_k) if te_k is not 0, and bounded if te_k = 0.) So there is a section x(u) near a mark with a limit y0 in Fix(p), and det Jac_f(x(u)) has exactly the order rho^b, with b the sum of the 1 - te_k over the te_k not 0. Let U be the subgroup generated by the t_i, with basic invariants f' (closure_basic), and f_i = phi_i(f'). As p is in U, the same lower bound holds for Jac_f'. By the chain rule det Jac_phi(f'(y0)) is not 0. So phi is injective near f'(y0). Now g y0 = y0. For u near the mark, f'(x) and f'(g x), x = x(u), are both near f'(y0), and phi(f'(g x)) = f(g x) = f(x) = phi(f'(x)). So f'(g x) = f'(x), and g x = w' x for some w' in U. As det Jac_f(x) is not 0, the stabilizer of x in W is trivial, and g = w' is in U. For other rho use a field automorphism.

parabolic: each reflection t with absLe(t, p) fixes each vector that p fixes, by order; so the group that these reflections generate does it also. For the other inclusion use parabolic_le with the reflections of a shortest factorization of p; they satisfy absLe(t, p). reflection_lattice is the collection of parabolic, order and chains.

basicInv_free: the independence is aeval_inj, with the basic fields of exists_basic and fields_change. So no f_i is 0. d_i > 0 is deg_pos.

22. AN EXAMPLE

Let m be a natural number. G(m) is the group of the matrices with the rows (a, 0), (0, b) or (0, a), (b, 0), where a^m = b^m = 1. root_ne, mat_inj and el are clear. rank_one: a 2 x 2 matrix that is not 0 and not invertible has the rank 1. fin: there are at most 2 m^2 elements for m not 0.

irr, m >= 2: let U be an invariant subspace and x in U, x not 0. After the exchange of the coordinates, if necessary, x_1 is not 0. With z = exp(2 pi i/m), diag(z, 1) x - x = ((z - 1) x_1, 0), so (1, 0) and, after the exchange, (0, 1) are in U.

crg: the elements diag(a, 1) and diag(1, b) with a, b not 1, and the elements with the rows (0, a), (a^-1, 0) are reflections, by rank_one. diag(a, b) = diag(a, 1) diag(1, b), and the matrix with the rows (0, a), (b, 0) is diag(a b, 1) times the matrix with the rows (0, b^-1), (b, 0).

basicInv: the invariance is clear. If p is invariant under diag(z, 1) and diag(1, z), all exponents in p are divisible by m, so p(x, y) = Q(x^m, y^m). As p is invariant under the exchange of the coordinates, Q is symmetric, so it is a polynomial in the elementary symmetric polynomials.

cox, m >= 2, h = 2 m, rho a primitive root of unity of the order 2 m: let c be the matrix with the rows (0, rho^2), (1, 0). For v = (rho, 1), c v = (rho^2, rho) = rho v. No element of G(m) but 1 fixes v: a diagonal element that fixes v is 1, and the matrix with the rows (0, a), (b, 0) fixes v only if a = rho, but rho^m is not 1. The degrees m and 2 m are at most 2 m. c is the product of the reflection diag(rho^2, 1) and the exchange of the coordinates. So G(m) satisfies all hypotheses of reflection_main and reflection_lattice with h = 2 m.

=== STATEMENTS
* R_mul : Let D be a marked representation (Rp) of a finite group W on C^s. For all w, u in W, R(w u) = R(w) R(u).
  AI reader verdict: FAITHFUL
* R_one : For a marked representation D of W, R(1) is the identity matrix.
  AI reader verdict: FAITHFUL
* act_apply : For a marked representation D, w in W and x in C^s, act(w)(x) is the product of the matrix R(w) with the vector x. (It holds by definition.)
  AI reader verdict: FAITHFUL
* act_mul : For a marked representation D, all w, u in W and x in C^s, act(w u)(x) = act(w)(act(u)(x)).
  AI reader verdict: FAITHFUL
* act_one : For a marked representation D and every x in C^s, act(1)(x) = x.
  AI reader verdict: FAITHFUL
* act_inv_act : For a marked representation D, every w in W and every x in C^s, act(w^-1)(act(w)(x)) = x.
  AI reader verdict: FAITHFUL
* act_act_inv : For a marked representation D, every w in W and every x in C^s, act(w)(act(w^-1)(x)) = x.
  AI reader verdict: FAITHFUL
* act_injective : For a marked representation D and every w in W, the linear map act(w) of C^s is injective.
  AI reader verdict: FAITHFUL
* grad_inv : Let D be a marked representation, f a polynomial on C^s and w in W with f(w x) = f(x) for all x. Then for every x the transpose of R(w), applied to the vector grad f (w x), is grad f (x). Here grad f (x) is the vector of the partial derivatives of f at x.
  AI reader verdict: FAITHFUL
* P_act : For a datum D (CDat), w in W and x in C^s, P(w x) = P(x).
  AI reader verdict: FAITHFUL
* d_le : For a datum D (CDat) and every index j, d_j <= h.
  AI reader verdict: FAITHFUL
* grad_comp : (CDat) For a datum D, a polynomial phi and x in C^s, the gradient at x of the polynomial phi(p) (each variable X_j replaced by p_j) is the transpose of J(x) applied to grad phi (P(x)).
  AI reader verdict: FAITHFUL
* loc1 : (CDat) Let D be a datum, y in C^s, M a natural number, and f a polynomial with f(w x) = f(x) for all x and all w in W with w y = y. Then there is a polynomial phi such that the polynomial x -> phi(P(x + y)) - f(x) is in the M-th power of the ideal of the variables.
  AI reader verdict: FAITHFUL
* grad_span : (CDat) Let D be a datum and y, u in C^s with u . (w x) = u . x for all x and all w in W with w y = y (u . x is the bilinear dot product). Then there is a vector a with J(y)^T a = u.
  AI reader verdict: FAITHFUL
* det_J_ne_zero : (CDat) Let D be a datum and y in C^s such that w y = y holds only for w = 1. Then det J(y) is not 0.
  AI reader verdict: FAITHFUL
* Tm_act : (CDat) For a datum D, w in W and x in C^s, Tm(w x) = R(w) Tm(x).
  AI reader verdict: FAITHFUL
* field_span : (CDat) Let D be a datum, y in C^s and u in Fx(y), that is, u is fixed by each w in W with w y = y. Then there is a vector a with Tm(y) a = u.
  AI reader verdict: FAITHFUL
* range_Tm : For a datum D (CDat) and y in C^s, the image of the linear map with the matrix Tm(y) is Fx(y), the space of the vectors that the stabilizer of y fixes.
  AI reader verdict: FAITHFUL
* det_Tm_ne : (CDat) Let D be a datum and y in C^s such that w y = y holds only for w = 1. Then det Tm(y) is not 0.
  AI reader verdict: FAITHFUL
* integral : (CDat) For a datum D, every polynomial x in C[X_s] is integral over the ring homomorphism g -> g(p): it is a root of a monic polynomial whose coefficients are polynomials in the basic invariants p_j.
  AI reader verdict: FAITHFUL
* aeval_inj : (CDat) For a datum D, the algebra homomorphism g -> g(p) from C[X_s] to C[X_s] is injective, that is, the basic invariants are algebraically independent.
  AI reader verdict: FAITHFUL
* P_surj : (CDat) For a datum D, the quotient map P: C^s -> C^s is surjective.
  AI reader verdict: FAITHFUL
* orbit : (CDat) For a datum D and x, x' in C^s with P(x) = P(x'), there is w in W with w x = x'.
  AI reader verdict: FAITHFUL
* exists_Bp : For a datum D (CDat) there is a matrix Bp of polynomials such that for all i, j the sum over s of (d p_i / d X_s) q_{j,s} is the polynomial Bp_{ij}(p). Here q_{j,s} is the s-th coordinate of the field q_j.
  AI reader verdict: FAITHFUL
* B_P : For a datum D (CDat) and x in C^s, B(P(x)) = J(x) Tm(x).
  AI reader verdict: FAITHFUL
* P_smul : (CDat) For a datum D, t in C and x in C^s, P(t x) = sc_t(P(x)), where sc_t multiplies the j-th coordinate by t^(d_j).
  AI reader verdict: FAITHFUL
* J_smul : (CDat) For a datum D, t in C, x in C^s and indices j, s, J(t x)_{js} = t^(d_j - 1) J(x)_{js}.
  AI reader verdict: FAITHFUL
* Tm_smul : (CDat) For a datum D, t in C, x in C^s and indices s, j, Tm(t x)_{sj} = t^(h + 1 - d_j) Tm(x)_{sj}.
  AI reader verdict: FAITHFUL
* B_sc : For a datum D (CDat), t in C, z in C^s and indices i, j, B(sc_t(z))_{ij} = t^(d_i + h - d_j) B(z)_{ij}.
  AI reader verdict: FAITHFUL
* last_deg : For a datum D (CDat) and indices i, j, each monomial m that occurs in Bp_{ij} contains the last variable X_last with an exponent at most 1.
  AI reader verdict: FAITHFUL
* affine : Let D be a datum (CDat) and f a polynomial in which each monomial contains X_last with an exponent at most 1. Then for all z in C^s and s in C, f(z + s e) = f(z) + s (f(z + e) - f(z)), where e is the unit vector of the index last.
  AI reader verdict: FAITHFUL
* B_line : For a datum D (CDat), z in C^s and s in C, B(z + s e) = B(z) + s eta(z).
  AI reader verdict: FAITHFUL
* eta_line : For a datum D (CDat), z in C^s and s in C, eta(z + s e) = eta(z).
  AI reader verdict: FAITHFUL
* sc_line : For a datum D (CDat), t, s in C and z in C^s, sc_t(z + s e) = sc_t(z) + (t^h s) e.
  AI reader verdict: FAITHFUL
* h_ge : For a datum D (CDat), 2 <= h.
  AI reader verdict: FAITHFUL
* continuous_B : For a datum D (CDat), the map z -> B(z) from C^s to matrices is continuous.
  AI reader verdict: FAITHFUL
* continuous_eta : For a datum D (CDat), the map z -> eta(z) from C^s to matrices is continuous.
  AI reader verdict: FAITHFUL
* eta_sc : For a datum D (CDat), t in C and z in C^s, t^h eta(sc_t(z)) = diag(t^(d_k)) eta(z) diag(t^(h - d_k)).
  AI reader verdict: FAITHFUL
* det_eta : For a datum D (CDat) and every z in C^s, det eta(z) = det eta(0).
  AI reader verdict: FAITHFUL
* B_zero : For a datum D (CDat), B(0) = 0.
  AI reader verdict: FAITHFUL
* zeta_pow_ne : For a datum D (CDat) and a natural number m with 0 < m < h, exp(2 pi i/h)^m is not 1.
  AI reader verdict: FAITHFUL
* P_v : (CDat) For a datum D with the regular eigenvector v, P(v) = P(v)_last e; that is, all coordinates of P(v) other than the last are 0.
  AI reader verdict: FAITHFUL
* det_eta_ne : For a datum D (CDat), det eta(0) is not 0 and the last coordinate of P(v) is not 0.
  AI reader verdict: FAITHFUL
* det_eta_unit : For a datum D (CDat) and every z in C^s, det eta(z) is a unit of C (it is not 0).
  AI reader verdict: FAITHFUL
* J_act : (CDat) For a datum D, w in W and x in C^s, J(w x) R(w) = J(x).
  AI reader verdict: FAITHFUL
* v_ne : For a datum D (CDat), v is not 0.
  AI reader verdict: FAITHFUL
* c_mult : For a datum D (CDat) and x in C^s with c x = exp(2 pi i/h) x, there is a in C with x = a v.
  AI reader verdict: FAITHFUL
* c_fix : (CDat) For a datum D, if x in C^s satisfies c x = x, then x = 0.
  AI reader verdict: FAITHFUL
* exists_v1 : For a datum D (CDat) there is v1 in C^s such that P(v1) = -e, c v1 = exp(2 pi i/h) v1, only the identity of W fixes v1, v1 is not 0, and each x with c x = exp(2 pi i/h) x is a scalar multiple of v1.
  AI reader verdict: FAITHFUL
* eta_U : For a datum D (CDat) and z in C^s, eta(z) U(z) = B(z), where U(z) = eta(z)^-1 B(z).
  AI reader verdict: FAITHFUL
* eta_U_sub : For a datum D (CDat), z in C^s and s in C, eta(z) (U(z) - s 1) = B(z - s e).
  AI reader verdict: FAITHFUL
* eta_inj : For a datum D (CDat) and z, a in C^s, if eta(z) a = 0, then a = 0.
  AI reader verdict: FAITHFUL
* eigen_iff : For a datum D (CDat), z, a in C^s and s in C, U(z) a = s a if and only if B(z - s e) a = 0.
  AI reader verdict: FAITHFUL
* Tm_e : For a datum D (CDat) and x in C^s, Tm(x) e = x.
  AI reader verdict: FAITHFUL
* B_e : For a datum D (CDat) and z in C^s, B(z) e is the vector with the i-th coordinate d_i z_i.
  AI reader verdict: FAITHFUL
* eta_e : For a datum D (CDat) and z in C^s, eta(z) e = h e.
  AI reader verdict: FAITHFUL
* mem_fixS : For a marked representation D (Rp), w in W and x in C^s, x is in fixS(w) if and only if w x = x.
  AI reader verdict: FAITHFUL
* fix_le : For a marked representation D (Rp) and w in W, dim fixS(w) is at most n, the number of the indices.
  AI reader verdict: FAITHFUL
* cod_mul : For a marked representation D (Rp) and g, h in W, cod(g h) <= cod(g) + cod(h).
  AI reader verdict: FAITHFUL
* fixS_inv : For a marked representation D (Rp) and g in W, fixS(g^-1) = fixS(g).
  AI reader verdict: FAITHFUL
* cod_inv : For a marked representation D (Rp) and g in W, cod(g^-1) = cod(g).
  AI reader verdict: FAITHFUL
* cod_one : For a marked representation D (Rp), cod(1) = 0.
  AI reader verdict: FAITHFUL
* cod_pr : For a marked representation D (Rp), a map a from the integers to W and a natural number k, cod(a(1) a(2) ... a(k)) <= cod(a(1)) + ... + cod(a(k)).
  AI reader verdict: FAITHFUL
* hasStrictFDerivAt_P : For a datum D (CDat) and x in C^s, the map P is strictly differentiable at x and its derivative is the linear map with the matrix J(x).
  AI reader verdict: FAITHFUL
* continuous_P : For a datum D (CDat), P is continuous.
  AI reader verdict: FAITHFUL
* act_eq_all : (CDat) For a datum D and w in W, if w x = x for all x in C^s, then w = 1.
  AI reader verdict: FAITHFUL
* mem_Q : For a datum D (CDat) and x in C^s, P(x) is in Q (that is, det B(P(x)) is not 0) if and only if every w in W with w x = x is 1.
  AI reader verdict: FAITHFUL
* P_zero : (CDat) For a datum D, P(0) = 0.
  AI reader verdict: FAITHFUL
* P_eq_zero : For a datum D (CDat) and x in C^s, if P(x) = 0, then x = 0.
  AI reader verdict: FAITHFUL
* P_bound : For a datum D (CDat) there is a real delta > 0 such that delta |x| <= |P(x)| for all x in C^s with |x| >= 1. The norm is the maximum norm of the coordinates.
  AI reader verdict: FAITHFUL
* isProperMap_P : For a datum D (CDat), P is a proper map from C^s to C^s.
  AI reader verdict: FAITHFUL
* fiber_finite : (CDat) For a datum D and z in C^s, the set of the x with P(x) = z is finite.
  AI reader verdict: FAITHFUL
* hasStrict' : For a datum D (CDat) and x in C^s with P(x) in Q, P is strictly differentiable at x and the derivative is the invertible continuous linear map dP(x), which has the matrix J(x).
  AI reader verdict: FAITHFUL
* covering : For a datum D (CDat), P is a covering map over the set Q.
  AI reader verdict: FAITHFUL
* exists_lift : Let D be a datum (CDat), Omega a convex open subset of C, q: C -> C^s continuous on Omega with q(u) in Q for u in Omega, u0 in Omega and x0 in C^s with P(x0) = q(u0). Then there is a function f: C -> C^s that is a lift of q on Omega (continuous on Omega with P(f(u)) = q(u) there) and has f(u0) = x0.
  AI reader verdict: FAITHFUL
* lift_unique : Let D be a datum (CDat), Omega a preconnected non-empty subset of C, q with q(u) in Q for u in Omega, and f, g two lifts of q on Omega. Then there is w in W with g(u) = w f(u) for all u in Omega.
  AI reader verdict: FAITHFUL
* act_unique : Let D be a datum (CDat), q: C -> C^s, u in C with q(u) in Q, x with P(x) = q(u), and w, w' in W with w x = w' x. Then w = w'.
  AI reader verdict: FAITHFUL
* lift_differentiable : Let D be a datum (CDat), Omega an open subset of C, q with values in Q on Omega and complex differentiable on Omega, and f a lift of q on Omega. Then f is complex differentiable on Omega.
  AI reader verdict: FAITHFUL
* tube : Let D be a datum (CDat), z in C^s and V an open subset of C^s that contains the fibre of P over z. Then there is a neighbourhood N of z whose preimage under P is contained in V.
  AI reader verdict: FAITHFUL
* lift_limit : Let D be a datum (CDat), Omega a convex subset of C, u0 in the closure of Omega, q: C -> C^s continuous at u0, and f a lift of q on Omega. Then there is y with P(y) = q(u0) such that f(u) tends to y when u tends to u0 inside Omega. Here q(u0) can be outside of Q.
  AI reader verdict: FAITHFUL
* h_pos : For a datum D (CDat), 0 < h.
  AI reader verdict: FAITHFUL
* ze_pow : For a datum D (CDat) and ze = exp(2 pi i/h), ze^h = 1.
  AI reader verdict: FAITHFUL
* ze_ne : For a datum D (CDat), ze = exp(2 pi i/h) is not 0.
  AI reader verdict: FAITHFUL
* ze_norm : For a datum D (CDat), |exp(2 pi i/h)| = 1.
  AI reader verdict: FAITHFUL
* sc_mul : For a datum D (CDat), a, b in C and z in C^s, sc_{ab}(z) = sc_a(sc_b(z)).
  AI reader verdict: FAITHFUL
* sc_add : For a datum D (CDat), a in C and z, z' in C^s, sc_a(z + z') = sc_a(z) + sc_a(z').
  AI reader verdict: FAITHFUL
* sc_e : For a datum D (CDat) and a in C, sc_a(-e) = -(a^h) e.
  AI reader verdict: FAITHFUL
* infty : Let D be a datum (CDat) and z in C^s. There are v1 in C^s, a real R > 0 and F: C -> C^s such that: v1 is not 0, P(v1) = -e, c v1 = ze v1 with ze = exp(2 pi i/h); each x with c x = ze x is a scalar multiple of v1; F is continuous on |t| > R; for |t| > R, P(F(t)) = z - t^h e and F(ze t) = c F(t); and t^-1 F(t) tends to v1 when |t| tends to infinity.
  AI reader verdict: FAITHFUL
* IsLift.mono : (CDat) If f is a lift of q on Omega and Omega' is a subset of Omega, then f is a lift of q on Omega'.
  AI reader verdict: FAITHFUL
* IsLift.act : (CDat) If f is a lift of q on Omega and w is in W, then u -> w f(u) is a lift of q on Omega.
  AI reader verdict: FAITHFUL
* Ends.Q_left : (CDat) Under the hypotheses Ends(q, la, mu, R, S), if Re u < -R, then q(u) is in Q.
  AI reader verdict: FAITHFUL
* Ends.Q_right : (CDat) Under the hypotheses Ends(q, la, mu, R, S), if Re u > R, then q(u) is in Q.
  AI reader verdict: FAITHFUL
* Ends.ex : (CDat) Assume Ends(q, la, mu, R, S), and let a < b be real such that no u in S has a < Im u < b. Then there is w in W with Ml(q, la, mu, R, a, b, w).
  AI reader verdict: FAITHFUL
* Ends.uniq : (CDat) Assume Ends(q, la, mu, R, S), and let a < b be real such that no u in S has a < Im u < b. If Ml(q, la, mu, R, a, b, w) and Ml(q, la, mu, R, a, b, w') hold, then w = w'.
  AI reader verdict: FAITHFUL
* Ml.mono : (CDat) If Ml(q, la, mu, R, a, b, w) holds, a <= a' and b' <= b, then Ml(q, la, mu, R, a', b', w) holds. No hypothesis Ends is used.
  AI reader verdict: FAITHFUL
* Ends.jump : (CDat) Assume Ends(q, la, mu, R, S). Let u0 be in S and a < Im u0 < b such that no u in S has a < Im u < Im u0 or Im u0 < Im u < b. If Ml holds for the strip (a, Im u0) with w and for the strip (Im u0, b) with w', then there is y in C^s with P(y) = q(u0) and w' w^-1 y = y.
  AI reader verdict: FAITHFUL
* Ends.count : (CDat) Assume Ends(q, la, mu, R, S), and let c0 in W satisfy Ml(q, la, mu, R, -R-1, -R, c0). Let k be a natural number, a < b real with -R-1 <= a, w in W, such that no u in S has a < Im u < b, exactly k elements of S have Im u <= a, and Ml(q, la, mu, R, a, b, w) holds. Then n <= dim fixS(w c0^-1) + the sum of rk(q(u)) over the u in S with Im u <= a. Here n is the number of the indices.
  AI reader verdict: FAITHFUL
* exists_ends : Let D be a datum (CDat), z in C^s, kappa in C and S a finite subset of C such that for all u, z + exp(kappa) u e is in Q if and only if u is not in S, and such that distinct elements of S have distinct imaginary parts. Put q(u) = z + exp(kappa) u e. Then there are la, mu, R with Ends(q, la, mu, R, S), Ml(q, la, mu, R, R, R+1, 1) and Ml(q, la, mu, R, -R-1, -R, c).
  AI reader verdict: FAITHFUL
* mem_K : For a datum D (CDat), z, a in C^s and s in C, a is in K(z, s) if and only if U(z) a = s a.
  AI reader verdict: FAITHFUL
* K_eq : For a datum D (CDat), z in C^s and s in C, K(z, s) is the kernel of the matrix B(z - s e).
  AI reader verdict: FAITHFUL
* K_indep : For a datum D (CDat) and z in C^s, the eigenspaces K(z, s), s in C, are linearly independent (each one meets the sum of the others in 0).
  AI reader verdict: FAITHFUL
* mem_Q_iff_K : For a datum D (CDat), z in C^s and s in C, z - s e is in Q if and only if K(z, s) = 0.
  AI reader verdict: FAITHFUL
* K_sum_le : For a datum D (CDat), z in C^s and a finite set T of complex numbers, the sum over s in T of dim K(z, s) is at most n.
  AI reader verdict: FAITHFUL
* diagonalizable : For a datum D (CDat) and every z in C^s, the eigenspaces K(z, s), s in C, of U(z) span C^s; that is, U(z) is diagonalizable.
  AI reader verdict: FAITHFUL
* K_finrank : For a datum D (CDat), z, y in C^s and s in C with P(y) = z - s e, dim K(z, s) = n - dim Fx(y).
  AI reader verdict: FAITHFUL
* K_ker : For a datum D (CDat), z, y in C^s and s in C with P(y) = z - s e, and a in C^s: a is in K(z, s) if and only if Tm(y) a = 0.
  AI reader verdict: FAITHFUL
* ker_B : For a datum D (CDat) and y, a in C^s, B(P(y)) a = 0 if and only if Tm(y) a = 0.
  AI reader verdict: FAITHFUL
* K_pow : For a datum D (CDat), a in K(z, s) and a natural number k, U(z)^k a = s^k a.
  AI reader verdict: FAITHFUL
* K_sum_zero : For a datum D (CDat), z in C^s, a finite set T of complex numbers and vectors v(s) with v(s) in K(z, s) for s in T: if the sum of the v(s) over T is 0, then v(s) = 0 for each s in T.
  AI reader verdict: FAITHFUL
* Web.glu_an : Let D be a marked representation (Rp), M >= 1, a a map from the integers to W and f with Web(M, a, f). Let j be an integer and w in Bs(j), that is, st(j-1) < Im w < st(j+1) and Re w < 0. Then the function glu_j(u), which is f(u) for Im u < st(j) and a(j) f(u) for Im u >= st(j), is analytic at w.
  AI reader verdict: FAITHFUL
* Web.inv_diff : Let D be a marked representation (Rp), M >= 1, f with Web(M, a, f), and q a polynomial with q(w x) = q(x) for all w in W and all x. For w in C with exp(w)^M not equal to 1, the function u -> q(f(u)) is complex differentiable at w.
  AI reader verdict: FAITHFUL
* Web.smul : Let D be a marked representation (Rp) and f with Web(M, a, f). For each s in C, Web(M, a, s f) holds.
  AI reader verdict: FAITHFUL
* grad_last : For a datum D (CDat), z in C^s and indices i, j, the partial derivative of the polynomial Bp_{ij} in the direction of the last variable at z is eta(z)_{ij}.
  AI reader verdict: FAITHFUL
* P_v1 : For a datum D (CDat) with the chosen normalized regular eigenvector v1, P(v1) = -e.
  AI reader verdict: FAITHFUL
* c_v1 : For a datum D (CDat), c v1 = ze v1 with ze = exp(2 pi i/h).
  AI reader verdict: FAITHFUL
* v1_reg : For a datum D (CDat) and w in W, if w v1 = v1, then w = 1.
  AI reader verdict: FAITHFUL
* v1_ne : For a datum D (CDat), v1 is not 0.
  AI reader verdict: FAITHFUL
* v1_mult : For a datum D (CDat), each x in C^s with c x = ze x is a scalar multiple of v1.
  AI reader verdict: FAITHFUL
* infty' : Let D be a datum (CDat) and z in C^s. There are a real R > 0 and F: C -> C^s such that F is continuous on |t| > R, for |t| > R we have P(F(t)) = z - t^h e and F(ze t) = c F(t), and F(t) - t v1 tends to 0 when |t| tends to infinity.
  AI reader verdict: FAITHFUL
* lift_eq : Let D be a datum (CDat), Omega a preconnected subset of C, q with values in Q on Omega, and f, g lifts of q on Omega with f(u0) = g(u0) for one u0 in Omega. Then f = g on Omega.
  AI reader verdict: FAITHFUL
* lift_extend : Let D be a datum (CDat), Omega a convex open and Omega0 a convex subset of C with a non-empty intersection, q: C -> C^s continuous with values in Q on Omega, and f0 a lift of q on Omega0. Then there is a lift f of q on Omega with f = f0 on the intersection of Omega and Omega0.
  AI reader verdict: FAITHFUL
* lift_analytic : Let D be a datum (CDat), Omega an open subset of C, q: C -> C^s complex differentiable everywhere with values in Q on Omega, and f a lift of q on Omega. Then f is analytic at each u in Omega.
  AI reader verdict: FAITHFUL
* qe_Q : Let D be a datum (CDat), M >= 1, and p with Rts(M, p) (each u with p - u e not in Q satisfies u (u^M - 1) = 0). If w in C has Re w not 0, or Im w different from all st(j), then p - exp(w) e is in Q.
  AI reader verdict: FAITHFUL
* qe_diff : For a datum D (CDat) and p in C^s, the map w -> qe_p(w) = p - exp(w) e is complex differentiable.
  AI reader verdict: FAITHFUL
* qe_per : For a datum D (CDat), p in C^s and w in C, qe_p(w + 2 pi i) = qe_p(w).
  AI reader verdict: FAITHFUL
* IsLift.shift : Let D be a datum (CDat), f a lift of qe_p on Omega', and Omega a subset of C with w + 2 pi i in Omega' for each w in Omega. Then w -> f(w + 2 pi i) is a lift of qe_p on Omega.
  AI reader verdict: FAITHFUL
* exists_WL : Let D be a datum (CDat), M >= 1 and p with Rts(M, p). Then there are a map a from the integers to W and a function f with WL(M, a, p, f) such that a(j + M) = c a(j) c^-1 for all j.
  AI reader verdict: FAITHFUL
* lift_limit' : Let D be a datum (CDat) and l a filter on C that has a basis of preconnected non-empty sets B(r), r < 0 (connectedness and non-emptiness are assumed for all real r). Let q tend to q0 along l, and let f be a lift of q on B(r) for each r < 0. Then there is y with P(y) = q0 such that f tends to y along l.
  AI reader verdict: FAITHFUL
* qe_lim : For a datum D (CDat), p in C^s and real a, b, the function qe_p tends to p along the filter le(a, b), that is, when Re w tends to minus infinity inside the strip a < Im w < b.
  AI reader verdict: FAITHFUL
* WL.onA : (CDat) If WL(M, a, p, f) holds and M >= 1, then for each integer j, f is a lift of qe_p on the strip st(j) < Im w < st(j+1).
  AI reader verdict: FAITHFUL
* WL.onH : (CDat) If WL(M, a, p, f) holds, then f is a lift of qe_p on the half plane Re w > 0.
  AI reader verdict: FAITHFUL
* WL.onB : (CDat) If WL(M, a, p, f) holds and M >= 1, then for each integer j, the function glu_j (f below the height st(j), a(j) f from this height on) is a lift of qe_p on Bs(j): st(j-1) < Im w < st(j+1), Re w < 0.
  AI reader verdict: FAITHFUL
* WL.left : (CDat) Assume WL(M, a, p, f) and M >= 1. Then there is a family Y(j), j an integer, in C^s such that for all j: P(Y(j)) = p, f tends to Y(j) when Re w tends to minus infinity inside st(j) < Im w < st(j+1), Y(j-1) = a(j) Y(j), and Y(j+M) = c Y(j).
  AI reader verdict: FAITHFUL
* WL.sing : (CDat) Assume WL(M, a, p, f) and M >= 1. For each integer j there is y with P(y) = p - exp(i st(j)) e and a(j) y = y.
  AI reader verdict: FAITHFUL
* WL.uniq : (CDat) Assume WL(M, a, p, f) and WL(M, a', p, f') for the same p, M >= 1 and Rts(M, p). Then a = a', and f = f' on each strip st(j) < Im w < st(j+1).
  AI reader verdict: FAITHFUL
* cod_c : (CDat) For a datum D, cod(c) = n, that is, c has no fixed vector other than 0.
  AI reader verdict: FAITHFUL
* WL.len : (CDat) Assume WL(M, a, p, f), M >= 1, and a family Y(j) with P(Y(j)) = p, Y(j-1) = a(j) Y(j) and Y(j+M) = c Y(j) for all integers j. Put g = a(1) a(2) ... a(M) c. Then g Y(0) = Y(0), fixS(g) = Fx(Y(0)), and cod(g) + cod(a(1)) + ... + cod(a(M)) = n.
  AI reader verdict: FAITHFUL
* inv_p : (CDat) For a datum D, an index j, w in W and x in C^s, p_j(w x) = p_j(x).
  AI reader verdict: FAITHFUL
* WL.bdd : (CDat) Assume M >= 1 and WL(M, a, p, f). For each real R there is C such that |f(w)| <= C for all w with exp(w)^M not equal to 1 and |exp(w)| <= R.
  AI reader verdict: FAITHFUL
* WL.inj : (CDat) If M >= 1 and WL(M, a, p, f) and WL(M, a, p', f') hold with the same map a, then p = p'.
  AI reader verdict: FAITHFUL
* WL.rot : (CDat) Assume M >= 1 and WL(M, a, p, f), and put th = exp(2 pi i/(M h)). Then WL holds for M, the map j -> a(j+1), the point sc_{1/th}(p) and the function w -> th^-1 f(w + i st(1)), where st(1) = 2 pi/M.
  AI reader verdict: FAITHFUL
* WL.rts : (CDat) If M >= 1 and WL(M, a, p, f) holds, then Rts(M, p) holds: each u with p - u e not in Q is 0 or an M-th root of unity.
  AI reader verdict: FAITHFUL
* R_det : For a marked representation D (Rp) and g in W, det R(g) is a unit (not 0).
  AI reader verdict: FAITHFUL
* R_det_pow : For a marked representation D (Rp) and g in W, det R(g) to the power |W| is 1.
  AI reader verdict: FAITHFUL
* R_R : For a marked representation D (Rp), x, y in W and an s x s matrix A, R(x) (R(y) A) = R(x y) A.
  AI reader verdict: FAITHFUL
* a_addM : Let D be a marked representation (Rp) and a a map from the integers to W with a(j + M) = c a(j) c^-1 for all j. Then a(j + n M) = c^n a(j) c^-n for all integers j, n.
  AI reader verdict: FAITHFUL
* lf_shift : Let D be a marked representation (Rp), M >= 1 and a(j + M) = c a(j) c^-1 for all j. Then for w, u in C and an integer n, lf(w + 2 pi i n, u + 2 pi i n) = c^n lf(w, u) c^-n. Here lf(w, u) = a(j) if Im w = st(j), Re w < 0 and Im u >= st(j), where j is the integer with st(j) <= Im w < st(j+1); in all other cases lf(w, u) = 1.
  AI reader verdict: FAITHFUL
* ex_eq : Let D be a marked representation (Rp), alpha, beta real with beta <= alpha + 2 pi, Phi a matrix function, w with alpha < Im w < beta and n an integer. Then ex_alpha(Phi)(w + 2 pi i n) = R(c^n) Phi(w), where ex_alpha(Phi)(w) = R(c^k) Phi(w - 2 pi i k) with k = floor((Im w - alpha)/(2 pi)).
  AI reader verdict: FAITHFUL
* ex_eq0 : With the notation of ex_eq and beta <= alpha + 2 pi, ex_alpha(Phi)(w) = Phi(w) for alpha < Im w < beta.
  AI reader verdict: FAITHFUL
* ex_ok : Let D be a marked representation (Rp), M >= 1, a(j + M) = c a(j) c^-1 for all j, and beta <= alpha + 2 pi. Let Phi be a matrix function with det Phi(w) not 0 for all w, such that for each w0 with alpha < Im w0 < beta and exp(w0)^M not 1 the function u -> R(lf(w0, u)) Phi(u) is analytic at w0. Then ex_alpha(Phi) is a frame (FrOK) over the image of the strip (alpha, beta) under exp.
  AI reader verdict: FAITHFUL
* PhE_an : Let D be a marked representation (Rp), M >= 1, j an integer, C a matrix and t a family of real numbers with R(a(j)^-1) C = C diag(exp(2 pi i t_k)). Then for each w0 with |Im w0 - st(j)| < pi/M and exp(w0)^M not 1, the function u -> R(lf(w0, u)) C diag(exp(t_k log(u - i st(j)))) is analytic at w0. The logarithm is the principal branch.
  AI reader verdict: FAITHFUL
* PhI_ok : Let D be a marked representation (Rp), C an invertible matrix and b a family of real numbers with R(c) C = C diag(exp(2 pi i b_k)). Then w -> C diag(exp(b_k w)) is a frame (FrOK, for any M and a) over the set |z| > 1.
  AI reader verdict: FAITHFUL
* lam_addM : Let D be a marked representation (Rp) with a(j + M) = c a(j) c^-1 for all j. Let lam be the map from the integers to W with lam(0) = 1 and lam(j+1) = lam(j) a(j+1). Then lam(j + M) = a(1)...a(M) c lam(j) c^-1 for each integer j.
  AI reader verdict: FAITHFUL
* Ph0_ok : Let D be a marked representation (Rp), M >= 1, a(j + M) = c a(j) c^-1 for all j, C an invertible matrix and t real numbers with R(a(1)...a(M) c) C = C diag(exp(2 pi i t_k)). Then the function u -> R(lam(j(u)))^-1 C diag(exp(t_k u)), where j(u) is the integer with st(j) <= Im u < st(j+1), is a frame (FrOK) over the disc |z| < 1.
  AI reader verdict: FAITHFUL
* Frr_ok : Let D be a marked representation (Rp), M >= 1 and a(j + M) = c a(j) c^-1 for all j. Let C0, Ce_j (j a natural number) and Cc be invertible matrices and t0, te_j, b families of real numbers with R(a(1)...a(M) c) C0 = C0 diag(exp(2 pi i t0_k)), R(a(j)^-1) Ce_j = Ce_j diag(exp(2 pi i te_{j,k})) for all natural numbers j, and R(c) Cc = Cc diag(exp(2 pi i b_k)). Then for each member i of the standard cover of C (the outside of the unit disc, the open unit disc, the M sectors around the M-th roots of unity and the sectors between them), the function Frr_i is a frame (FrOK) over this member.
  AI reader verdict: FAITHFUL
* glue : Let D be a marked representation (Rp). Assume BGSplit (the splitting theorem), M >= 1, a(j + M) = c a(j) c^-1 for all j, and the matrices C0, Ce_j, Cc and the real numbers t0, te_j, b as in Frr_ok. Then there are integers e_k, matrix functions phi0, phie_j, H and Y such that: Y(w + 2 pi i) = R(c) Y(w) and det Y(w) is not 0 for all w; for each w0 with exp(w0)^M not 1, u -> R(lf(w0, u)) Y(u) is analytic at w0; phi0 is analytic at 0 with det phi0(0) not 0, and for |exp(w)| < 1, Y(w) = Ph0(w) phi0(exp(w)); for each j < M, phie_j is analytic at exp(i st(j)) with an invertible value there, and for |Im w - st(j)| < pi/M, Y(w) = Ce_j diag(exp(te_{j,k} log(w - i st(j)))) phie_j(exp(w)); H is analytic at 0 with det H(0) not 0, and for Re w > 0, Y(w) = Cc diag(exp(b_k w)) H(exp(-w)) diag(exp(e_k w)).
  AI reader verdict: FAITHFUL
* fixS_conj : For a marked representation D (Rp), g, x in W and y in C^s, y is in fixS(g x g^-1) if and only if g^-1 y is in fixS(x).
  AI reader verdict: FAITHFUL
* cod_conj : For a marked representation D (Rp) and g, x in W, cod(g x g^-1) = cod(x).
  AI reader verdict: FAITHFUL
* sum_shift : For a marked representation D (Rp) and a map a with a(j + M) = c a(j) c^-1 for all j, cod(a(1)) + ... + cod(a(M)) = cod(a(0)) + ... + cod(a(M-1)).
  AI reader verdict: FAITHFUL
* Web.of : Let D be a marked representation (Rp), M >= 1, and Y a matrix function with Y(w + 2 pi i) = R(c) Y(w) for all w, such that u -> R(lf(w0, u)) Y(u) is analytic at each w0 with exp(w0)^M not 1. Then each column m of Y satisfies Web(M, a, .).
  AI reader verdict: FAITHFUL
* ev_pow : For a marked representation D (Rp), g in W, x in C^s and mu in C with g x = mu x, and a natural number k, g^k x = mu^k x.
  AI reader verdict: FAITHFUL
* col_rel : For a marked representation D (Rp), g in W, a matrix C and complex numbers mu_k with R(g) C = C diag(mu_k), the k-th column x of C satisfies g x = mu_k x.
  AI reader verdict: FAITHFUL
* col_ne : If the matrix C has a determinant that is not 0, then each column of C is not 0.
  AI reader verdict: FAITHFUL
* ang_nat : Let D be a marked representation (Rp), g in W, C an invertible matrix and t_k >= 0 real numbers with R(g) C = C diag(exp(2 pi i t_k)). Then |W| times the sum of the t_k is a natural number.
  AI reader verdict: FAITHFUL
* spec : Let D be a marked representation (Rp) and g in W. Then there are an invertible matrix C and real numbers t_k with 0 <= t_k < 1, such that R(g) C = C diag(exp(2 pi i t_k)) and cod(g) is the number of the k with t_k not 0.
  AI reader verdict: FAITHFUL
* deg : Let D be a marked representation (Rp), M >= 1, m a natural number with det R(g)^m = 1 for all g in W, C0, Ce_j, Cc invertible matrices, and t0, te_j, b real numbers such that m times the sum of the t0_k is the natural number L0 and m times the sum over k of the te_{j,k} is the natural number l_j. Let Y, phi0, phie_j, H and the integers e_k satisfy the list of properties in the conclusion of glue. Then m (sum of the b_k + sum of the e_k) <= L0 + l_0 + l_1 + ... + l_{M-1}, where L0 belongs to the centre and l_j to the mark j.
  AI reader verdict: FAITHFUL
* Web.zero : Let D be a marked representation (Rp), M >= 1 and f with Web(M, a, f). Assume: for each invariant polynomial q and each z0 with z0 = 0 or z0^M = 1 there is C such that |q(f(w))| <= C for all z in a punctured neighbourhood of z0 and all w with exp(w) = z; and f(w) tends to 0 when Re w tends to infinity. Then f(w) = 0 for each w with exp(w)^M not 1.
  AI reader verdict: FAITHFUL
* tb_sum : For real numbers t_k put tb(t)_k = 0 if t_k = 0 and 1 - t_k otherwise. Then the sum of the tb(t)_k is the number of the k with t_k not 0, minus the sum of the t_k.
  AI reader verdict: FAITHFUL
* bar_rel : Let D be a marked representation (Rp), bar D the complex conjugate representation (same c), g in W, C a matrix and t_k real numbers with R(g) C = C diag(exp(2 pi i t_k)). Then barR(g) conj(C) = conj(C) diag(exp(2 pi i tb(t)_k)).
  AI reader verdict: FAITHFUL
* bar_unit : If det C is not 0, then the determinant of the complex conjugate matrix of C is not 0.
  AI reader verdict: FAITHFUL
* specInf : (CDat) Let D be a datum, C an invertible matrix and t_k real with 0 <= t_k < 1 and R(c) C = C diag(exp(2 pi i t_k)). Then there are real numbers b_k, an index k0 and beta in C such that R(c) C = C diag(exp(2 pi i b_k)), the sum of the b_k is the sum of the t_k minus (n - 1), b_{k0} = 1/h, b_k < 0 for k not k0, and the column k0 of C is beta v1.
  AI reader verdict: FAITHFUL
* eLL : For a datum D (CDat), the coordinate last of e is 1.
  AI reader verdict: FAITHFUL
* eLN : For a datum D (CDat) and an index j not last, the coordinate j of e is 0.
  AI reader verdict: FAITHFUL
* sur : Let D be a datum (CDat). Assume BGSplit, M >= 1, a(j + M) = c a(j) c^-1 for all j, and cod(a(1)...a(M) c) + cod(a(1)) + ... + cod(a(M)) = n. Then there are p in C^s and f with WL(M, a, p, f) and Rts(M, p).
  AI reader verdict: FAITHFUL
* xt_nat : For a marked representation D (Rp), M >= 1, a tuple y = (y_0, ..., y_{M-1}) in W and an index i < M, xt(y)(i) = y_i. Here xt(y)(j) = c^q y_r c^-q for j = q M + r, 0 <= r < M.
  AI reader verdict: FAITHFUL
* xt_per : For a marked representation D (Rp), M >= 1, a tuple y of length M and an integer j, xt(y)(j + M) = c xt(y)(j) c^-1.
  AI reader verdict: FAITHFUL
* xt_uniq : Let D be a marked representation (Rp), M >= 1, and g a map from the integers to W with g(j + M) = c g(j) c^-1 for all j and g(i) = y_i for 0 <= i < M. Then g = xt(y).
  AI reader verdict: FAITHFUL
* lab_per : For a marked representation D (Rp), M >= 1, a tuple y of length M and an integer j, lab(y)(j + M) = c lab(y)(j) c^-1. Here lab(y)(j) = xt(y)(j - 1)^-1.
  AI reader verdict: FAITHFUL
* lab_succ : For a marked representation D (Rp), M >= 1, a tuple y of length M and 0 <= i < M, lab(y)(i + 1) = y_i^-1.
  AI reader verdict: FAITHFUL
* pr_eq : For a map a from the integers to W and a natural number k, a(1) a(2) ... a(k) is the inverse of rp(b), where b is the tuple with b_i = a(i+1)^-1 for 0 <= i < k and rp(b) = b_{k-1} ... b_1 b_0 is the product in the reversed order.
  AI reader verdict: FAITHFUL
* pr_lab : For a marked representation D (Rp), M >= 1 and a tuple y of length M, lab(y)(1) ... lab(y)(M) = rp(y)^-1, rp(y) = y_{M-1} ... y_0.
  AI reader verdict: FAITHFUL
* lab_of : Let D be a marked representation (Rp), M >= 1 and a a map with a(j + M) = c a(j) c^-1 for all j. Then a = lab(y) for the tuple y_i = a(i+1)^-1, 0 <= i < M.
  AI reader verdict: FAITHFUL
* lab_inj : For a marked representation D (Rp), M >= 1 and tuples y, y' of length M, if lab(y) = lab(y'), then y = y'.
  AI reader verdict: FAITHFUL
* sum_lab : For a marked representation D (Rp), M >= 1 and a tuple y of length M, cod(lab(y)(1)) + ... + cod(lab(y)(M)) = cod(y_0) + ... + cod(y_{M-1}).
  AI reader verdict: FAITHFUL
* B_exists : Let D be a datum (CDat). Assume BGSplit, M >= 1, and let the tuple y of length M satisfy Len(y): cod(rp(y)^-1 c) + the sum of the cod(y_i) = n. Then there is z with IsB(y, z).
  AI reader verdict: FAITHFUL
* lims : Let D be a datum (CDat), M >= 1, WL(M, a, p, f), and let f tend to z when Re w tends to minus infinity inside st(0) < Im w < st(1). Then there is a family Y(j), j an integer, with Y(0) = z such that for all j: P(Y(j)) = p, f tends to Y(j) inside the strip (st(j), st(j+1)), Y(j-1) = a(j) Y(j) and Y(j+M) = c Y(j).
  AI reader verdict: FAITHFUL
* IsB_P : Let D be a datum (CDat) and M >= 1. If IsB(y, z) and IsB(y', z') hold and P(z) = P(z'), then y = y' and z = z'.
  AI reader verdict: FAITHFUL
* B_uniq : Let D be a datum (CDat) and M >= 1. If IsB(y, z) and IsB(y, z') hold for the same tuple y, then z = z'.
  AI reader verdict: FAITHFUL
* B_fix : Let D be a datum (CDat), M >= 1 and IsB(y, z). Then z is in fixS(rp(y)^-1 c), fixS(rp(y)^-1 c) = Fx(z), Rts(M, P(z)) holds, and Len(y) holds.
  AI reader verdict: FAITHFUL
* B_surj : Let D be a datum (CDat), M >= 1 and z with Rts(M, P(z)). Then there are a tuple y of length M, z' and w in W with IsB(y, z') and w z' = z.
  AI reader verdict: FAITHFUL
* st0 : For each natural number M, st(0) = 0.
  AI reader verdict: FAITHFUL
* th_ne : For a datum D (CDat) and a natural number M, exp(2 pi i/(M h)) is not 0.
  AI reader verdict: FAITHFUL
* B_rot : Let D be a datum (CDat), M = m + 1, and IsB(y, z) for a tuple y = (y_0, ..., y_m). Then IsB holds for the tuple (y_1, ..., y_m, c y_0 c^-1) and the point th^-1 y_0 z, th = exp(2 pi i/(M h)).
  AI reader verdict: FAITHFUL
* R1 : Let D be a datum (CDat). Assume BGSplit and M >= 1, and let a = (A, y) be in PkD(M). Then there is v with Rel(a, v).
  AI reader verdict: FAITHFUL
* R2 : Let D be a datum (CDat), M >= 1 and a in PkD(M). If Rel(a, v) and Rel(a, v') hold, then v = v'.
  AI reader verdict: FAITHFUL
* R3 : Let D be a datum (CDat), M >= 1, a = (A, y) a pair of a subset of W and a tuple of length M, w in W, and Rel(a, v). Then Rel((w A, y), w v).
  AI reader verdict: FAITHFUL
* R4 : Let D be a datum (CDat), M = m + 1, a = (A, y) with y = (y_0, ..., y_m), and Rel(a, v). Then Rel holds for the pair (A y_0^-1, (y_1, ..., y_m, c y_0 c^-1)) and the vector th^-1 v, th = exp(2 pi i/(M h)).
  AI reader verdict: FAITHFUL
* R5 : Let D be a datum (CDat), M >= 1 and a, a' in PkD(M). If Rel(a, v) and Rel(a', v) hold for the same v, then a = a'.
  AI reader verdict: FAITHFUL
* R6 : Let D be a datum (CDat), M >= 1 and Rel(a, v). Then Rts(M, P(v)) holds.
  AI reader verdict: FAITHFUL
* R7 : Let D be a datum (CDat), M >= 1 and v with Rts(M, P(v)). Then there is a in PkD(M) with Rel(a, v).
  AI reader verdict: FAITHFUL
* ev_Jp : For a datum D (CDat) and x in C^s, the value at x of the polynomial matrix with the entries d_s p_j is the Jacobian matrix J(x).
  AI reader verdict: FAITHFUL
* ev_etap : For a datum D (CDat) and z in C^s, the value at z of the polynomial matrix with the entries Bp_{ij}(z + e) - Bp_{ij}(z) is eta(z).
  AI reader verdict: FAITHFUL
* ev_Up : For a datum D (CDat) and z in C^s, the value at z of the polynomial matrix Up = det(eta(0))^-1 adj(etap) Bp is U(z) = eta(z)^-1 B(z).
  AI reader verdict: FAITHFUL
* ev_cp : For a datum D (CDat), x in C^s and a polynomial matrix A, the value at x of the matrix A(p_1, ..., p_n) is the value of A at P(x).
  AI reader verdict: FAITHFUL
* ev_Tmp : For a datum D (CDat) and x in C^s, the value at x of the polynomial matrix with the entry q_{j,s} in the row s and the column j is Tm(x).
  AI reader verdict: FAITHFUL
* Th_eq : For a datum D (CDat), a natural number M and x in C^s, Theta_M(x) = Tm(x) U(P(x))^M e.
  AI reader verdict: FAITHFUL
* Th_act : For a datum D (CDat), a natural number M, w in W and x in C^s, Theta_M(w x) = w Theta_M(x).
  AI reader verdict: FAITHFUL
* U_sc : For a datum D (CDat), z in C^s and t in C with t not 0, let S = diag(t^(h - d_k)). Then S U(sc_t(z)) = t^h U(z) S.
  AI reader verdict: FAITHFUL
* Th_smul : For a datum D (CDat), a natural number M, x in C^s and t in C with t not 0, Theta_M(t x) = t^(M h + 1) Theta_M(x).
  AI reader verdict: FAITHFUL
* Tp_hom : For a datum D (CDat), a natural number M and an index s, the polynomial that is the coordinate s of Theta_M is homogeneous of degree M h + 1.
  AI reader verdict: FAITHFUL
* exists_kap : Let D be a datum (CDat) and z in C^s. There are a finite set T of complex numbers and a map kap from C to C^s such that kap(s) is in K(z, s) for s in T, each s with K(z, s) not 0 is in T, and the sum of the kap(s), s in T, is e.
  AI reader verdict: FAITHFUL
* kap_ne : Let D be a datum (CDat), z in C^s, T a finite set of complex numbers and kap a map with kap(s) in K(z, s) for s in T and with the sum e over T. If s is in T and K(z, s) is not 0, then kap(s) is not 0.
  AI reader verdict: FAITHFUL
* Bx : For a datum D (CDat) and x, a in C^s, if Tm(x) a = 0, then U(P(x)) a = 0.
  AI reader verdict: FAITHFUL
* Th_fix : For a datum D (CDat), a natural number M and x in C^s, Theta_M(x) = x if and only if each s with K(P(x), s) not 0 satisfies s (s^M - 1) = 0.
  AI reader verdict: FAITHFUL
* Th_zero : For a datum D (CDat), a natural number M and x in C^s, if Theta_M(x) = 0, then x = 0.
  AI reader verdict: FAITHFUL
* Th_of_Rts : For a datum D (CDat), a natural number M and z in C^s, if Rts(M, P(z)) holds, then Theta_M(z) = z.
  AI reader verdict: FAITHFUL
* Rts_of_Th : For a datum D (CDat), a natural number M and z in C^s, if Theta_M(z) = z, then Rts(M, P(z)) holds.
  AI reader verdict: FAITHFUL
* de_cp : For a datum D (CDat), x, x' in C^s and a polynomial f, the derivative of f(p_1, ..., p_n) at x in the direction x' is the scalar product of the gradient of f at P(x) and the vector J(x) x'.
  AI reader verdict: FAITHFUL
* dv_Tm_fixed : Let D be a datum (CDat), y, u, b in C^s, and let u be in Fx(y), that is, each w in W with w y = y fixes u. Then the derivative of the matrix function Tm at y in the direction u, applied to b, is in Fx(y).
  AI reader verdict: FAITHFUL
* gen_top : Let Q be a commutative C-algebra of finite dimension over C and delta a C-linear endomorphism of Q. Each u in Q is a sum a + b with a in the generalized eigenspace of delta for 0 and b in HH(delta), the sum of the generalized eigenspaces for the non-zero eigenvalues.
  AI reader verdict: FAITHFUL
* mem_HH : Let Q be a commutative C-algebra of finite dimension over C, delta a C-linear endomorphism of Q, u in Q and l in C not 0. If delta(u) - l u is in HH(delta), then u is in HH(delta).
  AI reader verdict: FAITHFUL
* pi_zero : For a polynomial f and a natural number N, the class of f modulo m^N is 0 if and only if f is in m^N, where m is the ideal of the variables.
  AI reader verdict: FAITHFUL
* Dl_apply : For a vector A of polynomials and a polynomial f, Dl_A(f) is the sum over s of A_s d_s f.
  AI reader verdict: FAITHFUL
* Dl_mul : For a vector A of polynomials and polynomials f, g, Dl_A(f g) = Dl_A(f) g + f Dl_A(g).
  AI reader verdict: FAITHFUL
* dq_pi : Let A be a vector of polynomials with A_s(0) = 0 for all s and N a natural number. The endomorphism dq of the quotient by m^N maps the class of a polynomial f to the class of Dl_A(f).
  AI reader verdict: FAITHFUL
* kill : Let A be a vector of polynomials with A_s(0) = 0 for all s, N a natural number, and phi a C-linear map from the polynomials to a C-vector space with phi(f) = 0 for f in m^N and phi(Dl_A(f)) = 0 for all f. Let mu in C be not 0. If the class of f modulo m^N is in the generalized eigenspace of dq for mu, then phi(f) = 0.
  AI reader verdict: FAITHFUL
* small : For a polynomial r in m^N there is a real C >= 0 with |r(x)| <= C |x|^N for all x with |x| <= 1, where |x| is the maximum norm.
  AI reader verdict: FAITHFUL
* jets : Let the index set be non-empty, A a vector of polynomials with A_s(0) = 0 for all s, and E a set of polynomials such that for each N and each u in E the class of u modulo m^N is in HH(dq), dq the endomorphism of the quotient by m^N given by Dl_A. Let N0 be a natural number such that for each s there is a polynomial g with g(0) not 0 and X_s^N0 g in the ideal generated by E. If v in C^s satisfies: for each t the sum over j of (d_j A_t)(0) v_j is 0, then v = 0.
  AI reader verdict: FAITHFUL
* ev_aeval : For x in C^s, a square polynomial matrix A and a polynomial phi in one variable, the value at x of the matrix phi(A) is phi of the value of A at x.
  AI reader verdict: FAITHFUL
* mat_pow_mem : Let R be a commutative ring, I an ideal and F a square matrix over R with all entries in I. Then all entries of F^k are in I^k, for each natural number k.
  AI reader verdict: FAITHFUL
* ff_eval : The polynomial f_M(T) = T^(M+1) - T has the value s (s^M - 1) at s, for each natural number M and s in C.
  AI reader verdict: FAITHFUL
* ff_der : For M >= 1 and s in C with f_M(s) = 0, the derivative of f_M at s is not 0.
  AI reader verdict: FAITHFUL
* ff_ne : For M >= 1 the polynomial f_M(T) = T^(M+1) - T is not 0.
  AI reader verdict: FAITHFUL
* ff_dvd : For M >= 1, if a polynomial p in C[T] vanishes at each zero of f_M, then f_M divides p.
  AI reader verdict: FAITHFUL
* eigC : For a datum D (CDat) and z in C^s there are a matrix C with a non-zero determinant and numbers mu_k with U(z) C = C diag(mu_k).
  AI reader verdict: FAITHFUL
* eig_col : (CDat) If U(z) C = C diag(mu_k), then the column k of C is in K(z, mu_k), for each k.
  AI reader verdict: FAITHFUL
* eig_poly : (CDat) If U(z) C = C diag(mu_k), then phi(U(z)) C = C diag(phi(mu_k)) for each polynomial phi in one variable.
  AI reader verdict: FAITHFUL
* eval_tp : For a datum D (CDat), x in C^s and a polynomial phi in one variable, the polynomial tp(phi) has the value trace phi(U(P(x))) at x.
  AI reader verdict: FAITHFUL
* tp_field : For a datum D (CDat), a natural number M, x in C^s and a polynomial phi in one variable, the derivative of tp(phi) at x in the direction Theta_M(x) - x is h times the value at x of tp(phi' f_M), f_M(T) = T^(M+1) - T.
  AI reader verdict: FAITHFUL
* FF_finite : Let D be a datum (CDat). Assume BGSplit and M >= 1. Then the set of the x in C^s with Rts(M, P(x)) is finite.
  AI reader verdict: FAITHFUL
* Rts_of_tp : For a datum D (CDat), a natural number M and x in C^s, if tp(a f_M) vanishes at x for each polynomial a in one variable, then Rts(M, P(x)) holds.
  AI reader verdict: FAITHFUL
* ff_U : For a datum D (CDat), a natural number M and x in C^s with Rts(M, P(x)), f_M(U(P(x))) = 0.
  AI reader verdict: FAITHFUL
* Th_simple : Let D be a datum (CDat). Assume BGSplit and M >= 1, and let Theta_M(x) = x. If x' in C^s satisfies: for each t the sum over j of (d_j Theta_{M,t})(x) x'_j is x'_t, then x' = 0. So the derivative of Theta_M at x has no eigenvalue 1.
  AI reader verdict: FAITHFUL
* Th_count : Let D be a datum (CDat). Assume BGSplit and M >= 1, and let E be a linear subspace of C^s with Theta_M(x) in E for each x in E. Then the number of the x in E with Theta_M(x) = x is (M h + 1)^(dim E).
  AI reader verdict: FAITHFUL
* grad_comp : For a datum D (PDat), a polynomial phi and x in C^s, the gradient of phi(p_1, ..., p_n) at x is the transpose of J(x) applied to the gradient of phi at P(x).
  AI reader verdict: FAITHFUL
* loc1 : Let D be a datum (PDat), y in C^s, M a natural number and f a polynomial with f(w x) = f(x) for all x and all w in W with w y = y. Then there is a polynomial phi such that phi(p_1, ..., p_n)(x + y) - f(x) is in m^M, the M-th power of the ideal of the variables.
  AI reader verdict: FAITHFUL
* grad_span : Let D be a datum (PDat) and y, u in C^s such that the linear form x -> sum of u_s x_s is invariant under each w in W with w y = y. Then u is the transpose of J(y) applied to some vector a.
  AI reader verdict: FAITHFUL
* det_J_ne_zero : Let D be a datum (PDat) and y in C^s such that w y = y implies w = 1. Then det J(y) is not 0.
  AI reader verdict: FAITHFUL
* field_span : Let D be a datum (PDat), y in C^s and u in Fx(y). Then there is a in C^s with Tm(y) a = u.
  AI reader verdict: FAITHFUL
* det_Tm_ne : Let D be a datum (PDat) and y in C^s such that w y = y implies w = 1. Then det Tm(y) is not 0.
  AI reader verdict: FAITHFUL
* mat_ext : Let W be a subgroup of GL_n(C). If w in W satisfies w x = x for all x in C^n, then w = 1.
  AI reader verdict: FAITHFUL
* exists_datum : Let W be a finite irreducible non-trivial subgroup of GL_n(C), h a natural number such that the duality IsDuality(W, h) holds, and c in W with a regular eigenvector for exp(2 pi i/h) (an eigenvector whose stabilizer in W is trivial). Then there is a datum D (CDat) for the index set {0, ..., n-1} and the group W with the number h, the element c and R(w) = w for all w in W.
  AI reader verdict: FAITHFUL
* cod_rank : Let W be a finite subgroup of GL_n(C) and D a datum (CDat) with R(w) = w for all w in W. Then cod(w) = rank(1 - w) for each w in W.
  AI reader verdict: FAITHFUL
* rev_ofFn : For a type G (no structure on G is assumed), a natural number k and a map f from {0, ..., k-1} to G, the reverse of the list (f(0), ..., f(k-1)) is the list (f(k-1), ..., f(0)).
  AI reader verdict: FAITHFUL
* pair : Let a group G act on X and Y, and let A in X and B in Y be finite sets such that for each subgroup H of G the numbers of the points of A and of B that are fixed by H are equal. If A is not empty, there are x0 in A and y0 in B with equal stabilizers in G.
  AI reader verdict: FAITHFUL
* orb : Let a group G act on X and Y, Y non-empty, and let x0 in X and y0 in Y have equal stabilizers. Then there is a map f from X to Y with f(g x0) = g y0 for all g in G.
  AI reader verdict: FAITHFUL
* marks : Let a group G act on X and Y, Y non-empty. Let A in X be a finite set with N elements and B in Y a finite set, both stable under G, such that for each subgroup H of G the numbers of the points of A and of B that are fixed by H are equal. Then there is a map f from X to Y that maps A bijectively onto B with f(g x) = g f(x) for all g in G and x in A.
  AI reader verdict: FAITHFUL
* prod_inv' : For a tuple (y_0, ..., y_{M-1}) in a group, y_0^-1 y_1^-1 ... y_{M-1}^-1 = rp(y)^-1, where rp(y) = y_{M-1} ... y_1 y_0.
  AI reader verdict: FAITHFUL
* mat_inv_fix : Let W be a subgroup of GL_n(C), x in W and v in C^n. Then x^-1 v = v if and only if x v = v.
  AI reader verdict: FAITHFUL
* rot_x : Let W be a subgroup of GL_n(C), c in W, A a subset of W and y = (y_0, ..., y_m) a tuple in W. Let y' be the tuple (y_1, ..., y_m, c y_0 c^-1). Then rp(y')^-1 c = y_0 (rp(y)^-1 c) y_0^-1.
  AI reader verdict: FAITHFUL
* dict_rot : Let W be a subgroup of GL_n(C), c in W and a = (A, y) a pair of a subset of W and a tuple y = (y_0, ..., y_m). Let rot(a) = (A y_0^-1, (y_1, ..., y_m, c y_0 c^-1)) and dict(a) = (A, ((rp(y)^-1 c)^-1, y_0^-1, ..., y_m^-1)). Then the generator Rgen for the element c^-1 maps dict(rot(a)) to dict(a).
  AI reader verdict: FAITHFUL
* dict_bij : Let W be a finite subgroup of GL_n(C), D a datum (CDat) with R(w) = w for all w in W, and m a natural number. The map dict for c maps PkD(m + 1) bijectively onto RPark(c^-1, m + 1), the set of the noncrossing parking functions for c^-1 and k = m + 1.
  AI reader verdict: FAITHFUL
* simple_of : Let theta be an n-tuple of polynomials in n variables and x in C^n. If each x' with (derivative of theta at x) x' = x' is 0, then the determinant of the matrix of the partial derivatives d_j(theta_i - X_i) at x is not 0.
  AI reader verdict: FAITHFUL
* of_simple : Let theta be an n-tuple of polynomials in n variables and x in C^n such that the determinant of the matrix of the partial derivatives d_j(theta_i - X_i) at x is not 0. Then each x' with (derivative of theta at x) x' = x' is 0.
  AI reader verdict: FAITHFUL
* reg_inv : Let W be a subgroup of GL_n(C), c in W and zeta in C not 0. If c has a regular eigenvector for zeta, then c^-1 has a regular eigenvector for zeta^-1.
  AI reader verdict: FAITHFUL
* parking : Let W be a finite irreducible non-trivial subgroup of GL_n(C), h a natural number with IsDuality(W, h), c in W with a regular eigenvector for exp(2 pi i/h)^-1, and m a natural number. Put k = m + 1. There is an n-tuple theta of polynomials that is a good map of degree k h + 1 (homogeneous of this degree, with 0 as the only common zero, W-equivariant, and with an invertible derivative of theta - id at each fixed point) such that theta has exactly (k h + 1)^n fixed points, and there is a map Phi that maps the set of the fixed points bijectively onto RPark(c, k) such that: for w in W and a fixed point x, w x is a fixed point and Phi(w x) = w Phi(x); and for om = exp(2 pi i/(k h)) and a fixed point x, om x is a fixed point and Phi(om x) = Rgen(Phi(x)).
  AI reader verdict: FAITHFUL
* mat_mul : Let W be a subgroup of GL_n(C). The matrix of w u is the product of the matrices of w and u, for w, u in W.
  AI reader verdict: FAITHFUL
* mat_one : Let W be a subgroup of GL_n(C). The matrix of the element 1 of W is the identity matrix.
  AI reader verdict: FAITHFUL
* good_equiv : Let W be a subgroup of GL_n(C), k >= 1, h >= 1 and theta a good map of degree k h + 1. For w in W, an integer j and x in C^n, theta(om^j w x) = om^j w theta(x), where om = exp(2 pi i/(k h)).
  AI reader verdict: FAITHFUL
* good_iso : Let W be a subgroup of GL_n(C), k >= 1, h >= 1 and theta, theta' two good maps of degree k h + 1. There is a map f from C^n to C^n that maps the fixed points of theta bijectively onto the fixed points of theta' with f(w x) = w f(x) for w in W and f(om x) = om f(x), for each fixed point x of theta, om = exp(2 pi i/(k h)).
  AI reader verdict: FAITHFUL
* LiftOn.mono : Let D be a datum (CDat), E a topological space, q, f maps from E to C^s and f a lift of q on Omega, that is, f is continuous on Omega and P(f(u)) = q(u) for u in Omega. Then f is a lift of q on each subset of Omega.
  AI reader verdict: FAITHFUL
* LiftOn.act : Let D be a datum (CDat), E a topological space, f a lift of q on a subset Omega of E, and w in W. Then u -> w f(u) is a lift of q on Omega.
  AI reader verdict: FAITHFUL
* WL.ch : Let D be a datum (CDat), M >= 1, WL(M, a, p, f) and Rts(M, p). Then f is a chart of p with the bound 0 (IsCh): on Re w > 0, f is continuous, P(f(w)) = p - exp(w) e is in Q and f(w + 2 pi i) = c f(w), and f(w) - exp(w/h) v1 tends to 0 when Re w tends to infinity.
  AI reader verdict: FAITHFUL
* gap : For a finite set F of real numbers and a real y not in F there is eps > 0 with eps < |t - y| for all t in F.
  AI reader verdict: FAITHFUL
* IsCh.far : Let D be a datum (CDat) and xi a chart of z with the bound rho. For s in C with |s| > exp(rho), z - s e is in Q.
  AI reader verdict: FAITHFUL
* IsCh.half : Let D be a datum (CDat), xi a chart of z with the bound rho, R >= exp(rho) and theta real. Then s -> xi(lm_theta(s)) is a lift of s -> z - s e on the half plane X_theta(s) > R. Here X_theta(s) = cos(theta) Re s + sin(theta) Im s, and lm_theta(s) = log(exp(-i theta) s) + i theta with the principal logarithm.
  AI reader verdict: FAITHFUL
* Om.with : Let D be a datum (CDat) and Om(z, theta, y, w). Let xi be a chart of z with the bound rho and R >= exp(rho). Then there is a map f with OmF(z, xi, R, theta, y, w, f): f is a lift of s -> z - s e on the line Y_theta(s) = y, f(s) = xi(lm_theta(s)) on this line for X_theta(s) > R, and f(s) = w xi(lm_{theta + pi}(s)) on this line for X_theta(s) < -R.
  AI reader verdict: FAITHFUL
* Om.uniq : Let D be a datum (CDat). If Om(z, theta, y, w) and Om(z, theta, y, w') hold and z - s e is in Q for each s on the line Y_theta(s) = y, then w = w'.
  AI reader verdict: FAITHFUL
* HE.refl : Each list l of elements of a group is Hurwitz equivalent to itself.
  AI reader verdict: FAITHFUL
* HE.symm : For lists l, l' of elements of a group, if l is Hurwitz equivalent to l', then l' is Hurwitz equivalent to l.
  AI reader verdict: FAITHFUL
* HE.trans : For lists l, l', l'' of elements of a group, if l is Hurwitz equivalent to l' and l' to l'', then l is Hurwitz equivalent to l''.
  AI reader verdict: FAITHFUL
* comb : Let W be a group, L' and L two lists in a type with the same elements, L' without repetition, rho and rho' maps to W and g a map to the real numbers, such that g is strictly decreasing along L. Assume that for each r in L, rho(r) = A^-1 B, where A is the product of the rho'(x) over the x in L' with g(r) < g(x) and B the product over the x in L' with g(r) <= g(x), both in the order of L'. Then the list of the rho(r), r in L, is Hurwitz equivalent to the list of the rho'(x), x in L'.
  AI reader verdict: FAITHFUL
* Srt.nodup : Let D be a datum (CDat) and L a list with Srt(z, theta, L): L lists the roots of z in strictly decreasing order of Y_theta. Then L has no repetition.
  AI reader verdict: FAITHFUL
* cmp : Let D be a datum (CDat), theta < theta' < theta + pi, and let L and L' list the roots of z in strictly decreasing order of Y_theta and Y_theta'. Then the list of the root elements rho(z, theta, r), r in L, is Hurwitz equivalent to the list of the rho(z, theta', r), r in L'.
  AI reader verdict: FAITHFUL
* cod_list : For a datum D (CDat) and a list l in W, the codimension of the product of l is at most the sum of the codimensions of its elements.
  AI reader verdict: FAITHFUL
* Srt.gen : Let D be a datum (CDat) and Srt(z, theta, L). If s and s' are roots of z with Y_theta(s) = Y_theta(s'), then s = s'.
  AI reader verdict: FAITHFUL
* Good.len : Let D be a datum (CDat) and z a good point, that is, z has at least n different roots, n the number of the indices. If Srt(z, theta, L) holds, then L has the length n.
  AI reader verdict: FAITHFUL
* good_ex : Let D be a datum (CDat). If BGSplit holds, there is a good point z.
  AI reader verdict: FAITHFUL
* rank_len : Let D be a datum (CDat). Assume BGSplit, and let w in W satisfy cod(w) + cod(w^-1 c) = n. Then w is the product of a list of cod(w) elements of W, each of codimension 1.
  AI reader verdict: FAITHFUL
* rlen_le : Let W be a subgroup of GL_n(C) and w in W. If w is the product of a list l of reflections (elements r with rank(1 - r) = 1), then the reflection length rlen(w) is at most the length of l. rlen takes values in the natural numbers with infinity.
  AI reader verdict: FAITHFUL
* rank_inv : Let W be a finite subgroup of GL_n(C). For w in W, rank(1 - w^-1) = rank(1 - w).
  AI reader verdict: FAITHFUL
* rlen_add : Let W be a finite irreducible non-trivial subgroup of GL_n(C), IsDuality(W, h), c in W with a regular eigenvector for exp(2 pi i/h), and v_0, ..., v_{k-1} in W with v_0 ... v_{k-1} = c. Then the sum of the reflection lengths of the v_i is n if and only if the sum of the ranks of the 1 - v_i is n.
  AI reader verdict: FAITHFUL
* rlen_add' : Let W be a finite irreducible non-trivial subgroup of GL_n(C), IsDuality(W, h), c in W with a regular eigenvector for exp(2 pi i/h)^-1, and v_0, ..., v_{k-1} in W with v_0 ... v_{k-1} = c. Then the sum of the reflection lengths of the v_i is n if and only if the sum of the ranks of the 1 - v_i is n.
  AI reader verdict: FAITHFUL
* LPark_eq : Let W be a finite irreducible non-trivial subgroup of GL_n(C), IsDuality(W, h), and c in W with a regular eigenvector for exp(2 pi i/h)^-1. For each natural number k the set LPark(c, k) of the parking functions with the condition on the reflection lengths is equal to the set RPark(c, k) with the condition on the ranks.
  AI reader verdict: FAITHFUL
* exists_aut : Let N > 0 and let omega and lam be primitive N-th roots of unity in C. Then there is a field automorphism tau of C with tau(omega) = lam.
  AI reader verdict: FAITHFUL
* parking_prim : Let W be a finite irreducible non-trivial subgroup of GL_n(C), h >= 1, IsDuality(W, h), m a natural number, k = m + 1, omega a primitive root of unity of the order k h, c in W with a regular eigenvector for (omega^k)^-1, and theta a good map of degree k h + 1. Then there is a map Phi that maps the fixed points of theta bijectively onto LPark(c, k) such that for each fixed point x: for w in W, w x is a fixed point and Phi(w x) = w Phi(x); omega x is a fixed point and Phi(omega x) = Rgen(Phi(x)).
  AI reader verdict: FAITHFUL
* good_exists : Let W be a finite irreducible non-trivial subgroup of GL_n(C), h >= 1, IsDuality(W, h), m a natural number, k = m + 1, omega a primitive root of unity of the order k h and c in W with a regular eigenvector for (omega^k)^-1. Then there is a good map of degree k h + 1.
  AI reader verdict: FAITHFUL
* good_equiv' : Let W be a subgroup of GL_n(C), N a natural number, omega in C with omega^N = 1 and theta a good map of degree N + 1. For w in W, an integer j and x in C^n, theta(omega^j w x) = omega^j w theta(x).
  AI reader verdict: FAITHFUL
* parking_fixed_prim : Let W be a finite irreducible non-trivial subgroup of GL_n(C), h >= 1, IsDuality(W, h), m a natural number, k = m + 1, omega a primitive root of unity of the order k h and c in W with a regular eigenvector for (omega^k)^-1. Let S be a set of pairs (w, j) with w in W and j a natural number. The number of the elements a of LPark(c, k) with w Rgen^j(a) = a for all (w, j) in S is (k h + 1)^d, where d is the dimension of the space of the x in C^n with omega^j w x = x for all (w, j) in S.
  AI reader verdict: FAITHFUL
* integral : For a datum D (PDat), each polynomial x is integral over the ring of the polynomials in p_1, ..., p_n.
  AI reader verdict: FAITHFUL
* aeval_inj : For a datum D (PDat), the map g -> g(p_1, ..., p_n) on the polynomials is injective, that is, the p_j are algebraically independent.
  AI reader verdict: FAITHFUL
* P_surj : For a datum D (PDat), the map P from C^s to C^s is surjective.
  AI reader verdict: FAITHFUL
* orbit : Let D be a datum (PDat). If P(x) = P(x'), then there is w in W with w x = x'.
  AI reader verdict: FAITHFUL
* P_act : For a datum D (QDat), w in W and x in C^s, P(w x) = P(x).
  AI reader verdict: FAITHFUL
* inv_p : For a datum D (QDat), an index j, w in W and x in C^s, p_j(w x) = p_j(x).
  AI reader verdict: FAITHFUL
* Tm_act : For a datum D (QDat), w in W and x in C^s, Tm(w x) = R(w) Tm(x).
  AI reader verdict: FAITHFUL
* J_act : For a datum D (QDat), w in W and x in C^s, J(w x) R(w) = J(x).
  AI reader verdict: FAITHFUL
* P_smul : For a datum D (QDat), t in C, x in C^s and an index j, the coordinate j of P(t x) is t^(d_j) times the coordinate j of P(x).
  AI reader verdict: FAITHFUL
* J_smul : For a datum D (QDat), t in C, x in C^s and indices j, s, J(t x)_{js} = t^(d_j - 1) J(x)_{js}.
  AI reader verdict: FAITHFUL
* Tm_smul : For a datum D (QDat), t in C, x in C^s and indices s, j, Tm(t x)_{sj} = t^(m_j) Tm(x)_{sj}, where m_j is the degree of the coordinates of the field q_j.
  AI reader verdict: FAITHFUL
* act_eq_all : For a datum D (QDat) and w in W, if w x = x for all x in C^s, then w = 1.
  AI reader verdict: FAITHFUL
* fiber_finite : For a datum D (QDat) and z in C^s, the set of the x with P(x) = z is finite.
  AI reader verdict: FAITHFUL
* P_v : Let D be a datum (QDat), v its regular eigenvector for exp(2 pi i/h), and j an index with d_j not equal to h. Then the coordinate j of P(v) is 0.
  AI reader verdict: FAITHFUL
* expo : Let f be a polynomial, k1 an index and A > 0 a real number, zet = exp(2 pi i A). Assume that for each xi, zet f(xi') = f(xi), where xi' is xi with the coordinate k1 multiplied by zet. Then 1 <= A (m_{k1} + 1) for each exponent vector m of a monomial of f with a non-zero coefficient.
  AI reader verdict: FAITHFUL
* rA : Let D be a datum (QDat) and let Loc(l, rho, A, k1, r, C, xi, xi0) hold. Then rho(u)^A tends to 0 along the filter l. Loc(l, rho, A, k1, r, C, xi, xi0) is this hypothesis along the filter l: 0 < A < 1; C is invertible; R(r) C = C diag(z_k) with z_k = exp(2 pi i A) for k = k1 and z_k = 1 for the other k; rho > 0 tends to 0; xi0_{k1} = 0; xi(u)_k - xi0_k = O(rho(u)^A) for each k; and rho^A = O(xi_{k1}) or xi_{k1} = O(rho^(1 + A)).
  AI reader verdict: FAITHFUL
* bd : Let D be a datum (QDat), let Loc(l, rho, A, k1, r, C, xi, xi0) hold (see rA), and let k be an index. Then xi(u)_k = O(1) along the filter l.
  AI reader verdict: FAITHFUL
* col_eq : Let D be a datum (QDat), and let Loc(l, rho, A, k1, r, C, xi, xi0) hold (see rA; the Lean statement carries this hypothesis, but the conclusion does not use it). For a matrix E, x in C^s and indices i, k, the entry (i, k) of J(x) E is the coordinate i of J(x) applied to the column k of E.
  AI reader verdict: FAITHFUL
* P_zero : For a datum D (QDat), P(0) = 0.
  AI reader verdict: FAITHFUL
* hpos : For a datum D (QDat), the real number h is positive.
  AI reader verdict: FAITHFUL
* htc : For a datum D (QDat) and an index j, the number tc_j = (h + 1 - d_j)/h satisfies 0 <= tc_j < 1.
  AI reader verdict: FAITHFUL
* hJu : For a datum D (QDat) with the regular eigenvector v, det J(v) is a unit, that is, not 0.
  AI reader verdict: FAITHFUL
* c_fix : For a datum D (QDat) and x in C^s, if c x = x, then x = 0.
  AI reader verdict: FAITHFUL
* cod_c : For a datum D (QDat), cod(c) = n, the number of the indices.
  AI reader verdict: FAITHFUL
* specInf : Let D be a datum (QDat) with a non-empty index set. There are a matrix C with a non-zero determinant, real numbers b_k and an index k0 such that R(c) C = C diag(exp(2 pi i b_k)), the sum of the b_k is the sum of the tc_k minus (n - 1), b_{k0} = 1/h, b_k < 0 for k not k0, and the column k0 of C is v.
  AI reader verdict: FAITHFUL
* sec : Let D be a datum (QDat) with a non-empty index set. Assume BGSplit, M >= 1, a(j + M) = c a(j) c^-1 for all integers j, a(1)...a(M) c = 1, and cod(a(1)) + ... + cod(a(M)) = n. Then there are f0: C -> C^s, q in C^s, alpha in C not 0, invertible matrices Ce_j and real numbers te_{j,k} with 0 <= te_{j,k} < 1 (j a natural number) such that: P(f0(w)) = q + exp(w) P(alpha v) for all w with exp(w)^M not 1; R(a(j))^-1 Ce_j = Ce_j diag(exp(2 pi i te_{j,k})), and cod(a(j)^-1) is the number of the k with te_{j,k} not 0, for all j; the sum of the tc_k is the sum of all te_{j,k} with j < M; and for each i < M there are functions phi_k analytic at exp(i st(i)) with f0(u) = Ce_i applied to the vector exp(te_{i,k} log(u - i st(i))) phi_k(exp(u)), for all u with |Im u - st(i)| < pi/M. (In i st(i) the first i is the imaginary unit.)
  AI reader verdict: FAITHFUL
* duality : Let D be a datum (QDat) with a non-empty index set, and n the number of the indices. Assume BGSplit, and let a be a map from the integers to W with a(j + n) = c a(j) c^-1 for all j, a(1)...a(n) c = 1 and cod(a(j)) = 1 for all j. Then there is a permutation s of the indices with d_j + m_{s(j)} = h + 1 for all j, where m_j is the degree of the coordinates of q_j.
  AI reader verdict: FAITHFUL
* degree_ge_two : Let W be a finite irreducible non-trivial subgroup of GL_n(C) with basic invariants of degrees d_i and basic fields, and let v in C^n have a trivial stabilizer in W. Then d_i >= 2 for all i.
  AI reader verdict: FAITHFUL
* cod_rank' : Let W be a finite subgroup of GL_n(C) and D a marked representation (Rp) with R(w) = w for all w in W. Then cod(w) = rank(1 - w) for w in W.
  AI reader verdict: FAITHFUL
* duality_of_length : Let W be a finite irreducible non-trivial subgroup of GL_n(C) with basic invariants of degrees d_i and basic fields of codegrees ds_i, h a natural number with d_i <= h for all i, and c in W with a regular eigenvector for exp(2 pi i/h). If c is a product of n reflections, there is a permutation s of the indices with d_i + ds_{s(i)} = h for all i.
  AI reader verdict: FAITHFUL
* dual : If W is a finite irreducible non-trivial subgroup of GL_n(C), h > 0 and c satisfies the condition CoxC(W, h, rho, c), then IsDuality(W, h) holds.
  AI reader verdict: FAITHFUL
* count : Let W be a finite irreducible non-trivial subgroup of GL_n(C), h > 0 and CoxC(W, h, rho, c). The number of the n-tuples (t_1, ..., t_n) of reflections of W with t_1 ... t_n = c, multiplied by |W|, is n! h^n.
  AI reader verdict: FAITHFUL
* orbit : Let W be a finite irreducible non-trivial subgroup of GL_n(C), h > 0 and CoxC(W, h, rho, c). If t and t' are two n-tuples of reflections of W with the product c, then the lists of t and t' are equivalent for the relation generated by the braid moves (..., a, b, ...) -> (..., a b a^-1, a, ...).
  AI reader verdict: FAITHFUL
* rlen_c : Let W be a finite irreducible non-trivial subgroup of GL_n(C), h > 0 and CoxC(W, h, rho, c). Then the reflection length of c is n.
  AI reader verdict: FAITHFUL
* add_iff : Let W be a finite irreducible non-trivial subgroup of GL_n(C), h > 0, CoxC(W, h, rho, c), and v_0, ..., v_{k-1} in W with v_0 ... v_{k-1} = c. Then the sum of the reflection lengths of the v_i is n if and only if the sum of the ranks of the 1 - v_i is n.
  AI reader verdict: FAITHFUL
* cod_add_fin : For a datum D (Rp) and w in W, cod(w) plus the dimension of the fixed space of w is n, the number of the indices.
  AI reader verdict: FAITHFUL
* eq_one_of_cod : Let D be a datum (Rp) whose representation is faithful, that is, w x = x for all x implies w = 1. If cod(w) = 0, then w = 1.
  AI reader verdict: FAITHFUL
* mem_cosetFix_self : Let W be a subgroup of GL_n(C) and u, p in W. Then u is an element of cosetFix(u, p), the set of the u t, t in W, for which t fixes each y with p y = y.
  AI reader verdict: FAITHFUL
* mat_mulVec : For p, q in a subgroup W of GL_n(C) and y in C^n, (p q) y = p (q y).
  AI reader verdict: FAITHFUL
* mat_inv_mulVec : For p in a subgroup W of GL_n(C) and y in C^n, if p y = y, then p^-1 y = y.
  AI reader verdict: FAITHFUL
* Rep_cod : Let W be a finite subgroup of GL_n(C) and Rep(c) its natural representation on C^n with the marked element c. The codimension of w in Rep(c) is rank(1 - w).
  AI reader verdict: FAITHFUL
* Rep_one : Let W be a finite subgroup of GL_n(C) and c, w in W. If w x = x in the representation Rep(c) for all x in C^n, then w = 1.
  AI reader verdict: FAITHFUL
* cod_c' : Let W be a finite irreducible non-trivial subgroup of GL_n(C), h > 0 and CoxC(W, h, rho, c). Then the codimension of c in Rep(c) is n.
  AI reader verdict: FAITHFUL
* mem_LPark : Let W be a finite irreducible non-trivial subgroup of GL_n(C), h > 0, CoxC(W, h, rho, c), k a natural number, A a subset of W and v_0, ..., v_k in W. Then (A; v_0, ..., v_k) is in LPark(c, k) if and only if A = cosetFix(u, v_0) for some u in W, v_0 ... v_k = c, and the sum of the codimensions of the v_i in Rep(c) is n.
  AI reader verdict: FAITHFUL
* order : Let W be a finite irreducible non-trivial subgroup of GL_n(C), h > 0, CoxC(W, h, rho, c), and p, q in NCpart(c), that is, rlen(p) + rlen(p^-1 c) = n and the same for q. Then: absLe(p, q), that is rlen(p) + rlen(p^-1 q) = rlen(q), holds if and only if p y = y for each y in C^n with q y = y; and if p and q fix the same vectors, then p = q.
  AI reader verdict: FAITHFUL
* pp_add : Let W be a finite irreducible non-trivial subgroup of GL_n(C), h > 0, CoxC(W, h, rho, c), v_0, ..., v_k in W with v_0 ... v_k = c and with codimensions in Rep(c) of the sum n. For i <= j <= k + 1, each y fixed by the product v_0 ... v_{j-1} is fixed by the product v_0 ... v_{i-1}, and v_0 ... v_{j-1} is in NCpart(c).
  AI reader verdict: FAITHFUL
* toChain_eq : Let W be a subgroup of GL_n(C), k a natural number, a = (A; v_0, ..., v_k) with A = cosetFix(u, v_0), and 0 <= i < k. If each y fixed by v_0 ... v_i is fixed by v_0, then the member i of toChain(a) is cosetFix(u, v_0 ... v_i).
  AI reader verdict: FAITHFUL
* pprod_one : For v_0, ..., v_k in W, the partial product pprod(v, 1) is v_0.
  AI reader verdict: FAITHFUL
* chains : Let W be a finite irreducible non-trivial subgroup of GL_n(C), h > 0, CoxC(W, h, rho, c) and k > 0. The map toChain maps LPark(c, k) bijectively onto ChainPark(c, k). For each w in W, each pair a of a subset of W and a (k + 1)-tuple in W, and each i with 0 <= i < k, the member i of toChain(w a) is w times the member i of toChain(a).
  AI reader verdict: FAITHFUL
* lf1_eval : For u, x in C^n, the linear form lf1(u) = u_1 X_1 + ... + u_n X_n has the value u_1 x_1 + ... + u_n x_n at x.
  AI reader verdict: FAITHFUL
* lf1_deg : For u in C^n the total degree of lf1(u) is at most 1.
  AI reader verdict: FAITHFUL
* lf1_ne : For u in C^n, u not 0, the polynomial lf1(u) is not 0.
  AI reader verdict: FAITHFUL
* exists_reg : Let W be a finite subgroup of GL_n(C). There is v in C^n such that w v = v implies w = 1, for w in W.
  AI reader verdict: FAITHFUL
* reg_iff_mirror : Let W be a finite subgroup of GL_n(C) that has basic invariants and basic fields. For v in C^n: (w v = v implies w = 1, for each w in W) if and only if (r v is not v, for each reflection r in W).
  AI reader verdict: FAITHFUL
* regFor_iff_mirror : Let W be a finite subgroup of GL_n(C) that has basic invariants and basic fields, c in W and zeta in C. Then c has a regular eigenvector for zeta (an eigenvector with trivial stabilizer) if and only if there is v in C^n with r v not v for each reflection r in W and c v = zeta v.
  AI reader verdict: FAITHFUL
* schur_field : Let C^n be not 0, W a finite irreducible non-trivial subgroup of GL_n(C) with basic fields theta_j of codegrees ds_j for a system f of polynomials, and j an index with ds_j = 0. Then there is l in C such that the coordinate s of theta_j is l X_s for all s.
  AI reader verdict: FAITHFUL
* deg_pos : Let W be a finite subgroup of GL_n(C) with basic invariants of degrees d_i and basic fields. Then d_i > 0 for each i.
  AI reader verdict: FAITHFUL
* exists_regular : Let W be a finite irreducible non-trivial subgroup of GL_n(C), h a natural number with IsDuality(W, h) and rho a primitive h-th root of unity. Then some c in W has a regular eigenvector for rho.
  AI reader verdict: FAITHFUL
* duality_pos : If W is a finite irreducible non-trivial subgroup of GL_n(C) and IsDuality(W, h) holds, then h > 0.
  AI reader verdict: FAITHFUL
* coxC_of_duality : Let W be a finite irreducible non-trivial subgroup of GL_n(C), IsDuality(W, h), rho a primitive h-th root of unity and c in W with a regular eigenvector for rho. Then CoxC(W, h, rho, c) holds.
  AI reader verdict: FAITHFUL
* regular_conj : Let W be a finite irreducible non-trivial subgroup of GL_n(C), IsDuality(W, h), rho a primitive h-th root of unity, and c, c' in W, both with a regular eigenvector for rho. Then there is w in W with c' = w c w^-1.
  AI reader verdict: FAITHFUL
* regular_order : Let W be a finite irreducible non-trivial subgroup of GL_n(C), rho a primitive h-th root of unity and c in W with a regular eigenvector for rho. Then the order of c is h. (The duality is not assumed.)
  AI reader verdict: FAITHFUL
* eval_sb : For w in a subgroup W of GL_n(C), a polynomial p and x in C^n, the polynomial sb(w, p) has at x the value p(w x).
  AI reader verdict: FAITHFUL
* hc_hom : For natural numbers m, d and a polynomial g, hc(m, d, g) is homogeneous of the degree m - d (0 if m < d). Here hc(m, d, g) is the homogeneous component of degree m - d of g if d <= m, and 0 if d > m.
  AI reader verdict: FAITHFUL
* comp_of_hom : Let p be a homogeneous polynomial of degree d. Its homogeneous component of degree m is p if m = d, and 0 if m is not d.
  AI reader verdict: FAITHFUL
* comp_mul : Let f be a homogeneous polynomial of degree d and g a polynomial. The homogeneous component of degree m of f g is f hc(m, d, g).
  AI reader verdict: FAITHFUL
* IsInv.comp : If p is invariant under W (p(w x) = p(x) for all w in W and x), then each homogeneous component of p is invariant under W.
  AI reader verdict: FAITHFUL
* IsInv.hc : If p is invariant under W, then hc(m, d, p) is invariant under W for all natural numbers m, d.
  AI reader verdict: FAITHFUL
* IsInv.zero : The polynomial 0 is invariant under W.
  AI reader verdict: FAITHFUL
* IsInv.C : Each constant polynomial is invariant under W.
  AI reader verdict: FAITHFUL
* IsInv.mul : The product of two polynomials that are invariant under W is invariant under W.
  AI reader verdict: FAITHFUL
* IsInv.add : The sum of two polynomials that are invariant under W is invariant under W.
  AI reader verdict: FAITHFUL
* avg_isInv : Let W be a finite subgroup of GL_n(C). For each polynomial p the average avg(p) = (1/|W|) sum over w in W of p(w x) is invariant under W.
  AI reader verdict: FAITHFUL
* avg_mul : Let W be a finite subgroup of GL_n(C), f a polynomial that is invariant under W and p a polynomial. Then avg(f p) = f avg(p).
  AI reader verdict: FAITHFUL
* avg_of : Let W be a finite subgroup of GL_n(C). If f is invariant under W, then avg(f) = f.
  AI reader verdict: FAITHFUL
* refl_form : Let r be a reflection in a subgroup W of GL_n(C). There is u in C^n, u not 0, such that for each polynomial p there is a polynomial q with p(r x) - p(x) = lf1(u)(x) q(x).
  AI reader verdict: FAITHFUL
* IsEquiv.comp : If a polynomial vector field F is equivariant (F(w x) = w F(x) for w in W), then the field of the homogeneous components of degree m of its coordinates is equivariant, for each m.
  AI reader verdict: FAITHFUL
* IsEquiv.hc : If a polynomial vector field F is equivariant, then the field with the coordinates hc(m, d, F_k) is equivariant, for all natural numbers m, d.
  AI reader verdict: FAITHFUL
* exists_basic : Let W be a finite irreducible non-trivial subgroup of GL_n(C) that is generated by its reflections. Then there are basic invariants f of some degrees d and basic fields theta of some codegrees ds of W: BasicInv(W, f, d) and BasicFields(W, f, theta, ds).
  AI reader verdict: FAITHFUL
* orbit_inv : Let W be a finite subgroup of GL_n(C) with basic invariants f_i. If f_i(x) = f_i(x') for all i, then w x = x' for some w in W.
  AI reader verdict: FAITHFUL
* Jac_poly : For polynomials f_1, ..., f_n in n variables there is a polynomial F with F(x) = det Jac_f(x) for all x, where Jac_f(x) is the matrix of the d f_i/d x_s at x (row i, column s).
  AI reader verdict: FAITHFUL
* Jac_smul : Let f_i be homogeneous of degree d_i. For t in C and x in C^n, Jac_f(t x) = diag(t^(d_i - 1)) Jac_f(x), with d_i - 1 = 0 if d_i = 0.
  AI reader verdict: FAITHFUL
* hom_of_smul : If a polynomial F and a natural number D satisfy F(t x) = t^D F(x) for all t in C and x in C^n, then F is homogeneous of degree D.
  AI reader verdict: FAITHFUL
* fields_change : Let W be a subgroup of GL_n(C), f and f' two systems of basic invariants of W, of degrees d and d', and theta basic fields of codegrees ds for f'. Then theta are basic fields of codegrees ds for f.
  AI reader verdict: FAITHFUL
* Jac_ne : Let W be a finite subgroup of GL_n(C) with basic invariants f and basic fields theta, and let v in C^n have a trivial stabilizer in W. Then det Jac_f(v) is not 0, and the determinant of the matrix with the columns theta_j(v) is not 0.
  AI reader verdict: FAITHFUL
* exists_degrees : Let W be a finite irreducible complex reflection group (IsCRG: a finite irreducible non-trivial subgroup of GL_n(C) that is generated by its reflections). Then W has a list of degrees and a list of codegrees.
  AI reader verdict: FAITHFUL
* degrees_perm : Let W be a finite irreducible complex reflection group (IsCRG). If d and d' are two lists of degrees of W, there is a permutation s of the indices with d'_j = d_{s(j)} for all j.
  AI reader verdict: FAITHFUL
* codegrees_perm : Let W be a finite irreducible complex reflection group (IsCRG). If ds and ds' are two lists of codegrees of W, there is a permutation s of the indices with ds'_j = ds_{s(j)} for all j.
  AI reader verdict: FAITHFUL
* duality_iff_lists : Let W be a finite irreducible complex reflection group (IsCRG), h a natural number, d a list of degrees and ds a list of codegrees of W. Then IsDuality(W, h) holds if and only if there is a permutation s of the indices with d_i + ds_{s(i)} = h for all i.
  AI reader verdict: FAITHFUL
* IsCox.toCoxC : Let W be a finite irreducible complex reflection group (IsCRG). If IsCox(W, h, rho, c) holds, then CoxC(W, h, rho, c) holds.
  AI reader verdict: FAITHFUL
* CoxC.toIsCox : Let W be a finite irreducible complex reflection group (IsCRG). If CoxC(W, h, rho, c) holds, then IsCox(W, h, rho, c) holds.
  AI reader verdict: FAITHFUL
* reflection_A : Let W be a finite irreducible complex reflection group (IsCRG), h > 0, rho a primitive h-th root of unity, d a list of degrees and ds a list of codegrees of W. There is a permutation s of the indices with d_i + ds_{s(i)} = h for all i if and only if there is c in W with IsCox(W, h, rho, c): each list entry of some list of degrees is at most h, c v = rho v for some v that no reflection of W fixes, and c is a product of n reflections of W.
  AI reader verdict: FAITHFUL
* closure_basic : Let W be a finite subgroup of GL_n(C) and t_1, ..., t_k reflections in W. The subgroup of GL_n(C) generated by t_1, ..., t_k has basic invariants, of some degrees.
  AI reader verdict: FAITHFUL
* CoxC.generate : Let W be a finite irreducible non-trivial subgroup of GL_n(C), h > 0 and CoxC(W, h, rho, c). If t_1, ..., t_n are n reflections in W with t_1 ... t_n = c, then they generate W.
  AI reader verdict: FAITHFUL
* reflection_main : Let W be a finite irreducible complex reflection group (IsCRG), h > 0 and IsCox(W, h, rho, c). Then: (1) the number of the n-tuples of reflections of W with the product c, multiplied by |W|, is n! h^n; (2) any two such n-tuples are equivalent under the braid moves; (3) the members of each such n-tuple generate W; (4) for each natural number m, k = m + 1, and each primitive root of unity omega of the order k h with (omega^k)^-1 = rho: there is a good map of degree k h + 1; for each good map theta of this degree there is a map Phi that maps the fixed points of theta bijectively onto LPark(c, k), with w x a fixed point and Phi(w x) = w Phi(x) for w in W, and omega x a fixed point and Phi(omega x) = Rgen(Phi(x)); and for each set S of pairs (w, j), w in W and j a natural number, the number of the a in LPark(c, k) with w Rgen^j(a) = a for all (w, j) in S is (k h + 1)^d, d the dimension of the space of the x with omega^j w x = x for all (w, j) in S.
  AI reader verdict: FAITHFUL
* inj_near : Let phi_1, ..., phi_n be polynomials in n variables and z in C^n with det Jac_phi(z) not 0. Then there is a neighbourhood V of z on which the map y -> (phi_1(y), ..., phi_n(y)) is injective.
  AI reader verdict: FAITHFUL
* isRefl_conj : Let W be a subgroup of GL_n(C). If t in W is a reflection and g is in W, then g t g^-1 is a reflection.
  AI reader verdict: FAITHFUL
* parabolic : Let W be a finite irreducible non-trivial subgroup of GL_n(C), h > 0, CoxC(W, h, rho, c) and p in NCpart(c). Then: (1) an element g of W is in the subgroup generated by the reflections t of W with absLe(t, p) if and only if g y = y for each y with p y = y; (2) for each k and all reflections t_1, ..., t_k of W with t_1 ... t_k = p and k = rlen(p), an element g of W is in the subgroup generated by t_1, ..., t_k if and only if g y = y for each y with p y = y.
  AI reader verdict: FAITHFUL
* reflection_lattice : Let W be a finite irreducible complex reflection group (IsCRG), h > 0 and IsCox(W, h, rho, c). Then: (a) for p in NCpart(c), the subgroup generated by the reflections t with absLe(t, p) is the set of the g in W that fix each y with p y = y, and the same holds for the subgroup generated by the members of any k-tuple of reflections with the product p and k = rlen(p); (b) for p, q in NCpart(c), absLe(p, q) holds if and only if p fixes each vector that q fixes, and if p and q fix the same vectors, then p = q; (c) for each k > 0 the map toChain maps LPark(c, k) bijectively onto ChainPark(c, k), and for each w in W, each pair a and each i the member i of toChain(w a) is w times the member i of toChain(a).
  AI reader verdict: FAITHFUL
* basicInv_free : Let W be a finite irreducible complex reflection group (IsCRG) with basic invariants f_i of degrees d_i. Then the f_i are algebraically independent over C, no f_i is 0, and each d_i is positive.
  AI reader verdict: FAITHFUL
* root_ne : Let m be a natural number, m not 0, and a in C with a^m = 1. Then a is not 0.
  AI reader verdict: FAITHFUL
* mat_inj : If two elements of G(m) have the same matrix, they are equal.
  AI reader verdict: FAITHFUL
* el : Let m be not 0. Each w in G(m) is the matrix with the rows (a, 0), (0, b) or the matrix with the rows (0, a), (b, 0), for some a, b in C with a^m = b^m = 1.
  AI reader verdict: FAITHFUL
* rank_one : Let A be a complex 2 x 2 matrix that is not 0 and has det A = 0. Then the rank of A is 1.
  AI reader verdict: FAITHFUL
* fin : For m not 0 the group G(m) is finite.
  AI reader verdict: FAITHFUL
* irr : For m >= 2 the group G(m) is a finite irreducible non-trivial subgroup of GL_2(C).
  AI reader verdict: FAITHFUL
* crg : For m >= 2 the group G(m) is a finite irreducible complex reflection group (IsCRG).
  AI reader verdict: FAITHFUL
* basicInv : For m not 0 the polynomials x^m + y^m and x^m y^m are basic invariants of G(m), of the degrees m and 2 m.
  AI reader verdict: FAITHFUL
* cox : For m >= 2 and rho a primitive root of unity of the order 2 m, there is c in G(m) with IsCox(G(m), 2 m, rho, c).
  AI reader verdict: FAITHFUL
-/

/-! # Complex reflection groups, invariants, regular elements and the zeros of the parking system

-/

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

open scoped ComplexOrder

namespace NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- a complex representation of a finite group with a marked element -/
structure Rp (σ : Type) [Fintype σ] [DecidableEq σ] (W : Type) [Group W] [Fintype W] where
  ρ : W →* Matrix σ σ ℂ
  c : W

namespace Rp

variable {W : Type} [Group W] [Fintype W] (D : Rp σ W)

noncomputable def R (w : W) : Matrix σ σ ℂ := D.ρ w

theorem R_mul (w u : W) : D.R (w * u) = D.R w * D.R u := map_mul D.ρ w u

theorem R_one : D.R 1 = 1 := map_one D.ρ

noncomputable def act (w : W) : (σ → ℂ) →ₗ[ℂ] (σ → ℂ) := (D.R w).mulVecLin

theorem act_apply (w : W) (x : σ → ℂ) : D.act w x = D.R w *ᵥ x := rfl

theorem act_mul (w u : W) (x : σ → ℂ) : D.act (w * u) x = D.act w (D.act u x) := by
  rw [act_apply, act_apply, act_apply, R_mul, mulVec_mulVec]

theorem act_one (x : σ → ℂ) : D.act 1 x = x := by rw [act_apply, R_one, one_mulVec]

theorem act_inv_act (w : W) (x : σ → ℂ) : D.act w⁻¹ (D.act w x) = x := by rw [← act_mul, inv_mul_cancel, act_one]

theorem act_act_inv (w : W) (x : σ → ℂ) : D.act w (D.act w⁻¹ x) = x := by rw [← act_mul, mul_inv_cancel, act_one]

theorem act_injective (w : W) : Function.Injective (D.act w) := fun x y h => by
  rw [← D.act_inv_act w x, h, act_inv_act]

/-- the fixed space of the stabilizer of `y` -/
noncomputable def Fx (y : σ → ℂ) : Submodule ℂ (σ → ℂ) where
  carrier := {u | ∀ w, D.act w y = y → D.act w u = u}
  add_mem' := fun ha hb w hw => by rw [map_add, ha w hw, hb w hw]
  zero_mem' := fun w _ => map_zero _
  smul_mem' := fun c x hx w hw => by rw [map_smul, hx w hw]

theorem Fx_act_le (w : W) (y : σ → ℂ) : finrank ℂ (D.Fx y) ≤ finrank ℂ (D.Fx (D.act w y)) := by
  refine LinearMap.finrank_le_finrank_of_injective (f := ((D.act w).restrict (p := D.Fx y) (q := D.Fx (D.act w y)) fun u hu => ?_)) ?_
  · intro g hg
    have h1 : D.act (w⁻¹ * g * w) y = y := by rw [act_mul, act_mul, hg, act_inv_act]
    have h2 := congrArg (D.act w) (hu _ h1)
    rw [← act_mul, show w * (w⁻¹ * g * w) = g * w by group, act_mul] at h2; exact h2
  · intro u u' h
    have : D.act w u.1 = D.act w u'.1 := congrArg Subtype.val h
    exact Subtype.ext (D.act_injective w this)

theorem Fx_act (w : W) (y : σ → ℂ) : finrank ℂ (D.Fx (D.act w y)) = finrank ℂ (D.Fx y) := by
  refine le_antisymm ?_ (D.Fx_act_le w y)
  have := D.Fx_act_le w⁻¹ (D.act w y)
  rwa [act_inv_act] at this

theorem grad_inv (f : MvPolynomial σ ℂ) (w : W) (hf : ∀ x, eval (D.act w x) f = eval x f) (x : σ → ℂ) :
    (D.R w)ᵀ *ᵥ grad f (D.act w x) = grad f x := by
  have h1 : sub (D.R w) f = f := pext fun x => by rw [eval_sub]; exact hf x
  have h2 := grad_sub (D.R w) f x
  rw [h1] at h2
  exact h2.symm

end Rp

/-- The data: a finite group of matrices, basic invariants `p j` of degree `d j`, basic equivariant polynomial fields `q j` of degree
`h + 1 - d j` (so the codegrees are `h - d j`: the duality `d_i + d*_i = h`), and an element `c` with an eigenvector `v` with trivial
stabilizer for the eigenvalue `exp(2 pi i / h)`.  The field `q last` is the Euler field. -/
structure CDat (σ : Type) [Fintype σ] [DecidableEq σ] (W : Type) [Group W] [Fintype W] extends Rp σ W where
  p : σ → MvPolynomial σ ℂ
  d : σ → ℕ
  q : σ → σ → MvPolynomial σ ℂ
  last : σ
  h : ℕ
  hom : ∀ j, (p j).IsHomogeneous (d j)
  inv : ∀ w x j, eval (ρ w *ᵥ x) (p j) = eval x (p j)
  gen : ∀ f : MvPolynomial σ ℂ, (∀ w x, eval (ρ w *ᵥ x) f = eval x f) → ∃ g : MvPolynomial σ ℂ, f = aeval p g
  qhom : ∀ j s, (q j s).IsHomogeneous (h + 1 - d j)
  qinv : ∀ w x j, (fun s => eval (ρ w *ᵥ x) (q j s)) = ρ w *ᵥ fun s => eval x (q j s)
  qgen : ∀ f : σ → MvPolynomial σ ℂ, (∀ w x, (fun s => eval (ρ w *ᵥ x) (f s)) = ρ w *ᵥ fun s => eval x (f s)) →
    ∃ a : σ → MvPolynomial σ ℂ, ∀ s, f s = ∑ j, aeval p (a j) * q j s
  q_last : ∀ s, q last s = X s
  d_ge : ∀ j, 2 ≤ d j
  d_last : d last = h
  d_lt : ∀ j, j ≠ last → d j < h
  v : σ → ℂ
  cv : ρ c *ᵥ v = Complex.exp (2 * Real.pi * Complex.I / h) • v
  v_reg : ∀ w, ρ w *ᵥ v = v → w = 1

namespace CDat

open Rp

variable {W : Type} [Group W] [Fintype W] (D : CDat σ W)

/-- the quotient map `V → V/W = C^n` -/
noncomputable def P (x : σ → ℂ) : σ → ℂ := fun j => eval x (D.p j)

theorem P_act (w : W) (x : σ → ℂ) : D.P (D.act w x) = D.P x := funext fun j => D.inv w x j

noncomputable def J (x : σ → ℂ) : Matrix σ σ ℂ := Matrix.of fun j s => eval x (pderiv s (D.p j))

theorem d_le (j : σ) : D.d j ≤ D.h := by
  by_cases hj : j = D.last
  · rw [hj, D.d_last]
  · exact (D.d_lt j hj).le

theorem grad_comp (φ : MvPolynomial σ ℂ) (x : σ → ℂ) : grad (aeval D.p φ) x = (D.J x)ᵀ *ᵥ grad φ (D.P x) := by
  funext s
  simp only [grad, NCBez.pderiv_aeval, map_sum, map_mul, mulVec, dotProduct, transpose_apply, eval_aeval]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

/-- approximation of a function that is invariant under the stabilizer of `y` by an invariant of `W` -/
theorem loc1 (y : σ → ℂ) (M : ℕ) (f : MvPolynomial σ ℂ)
    (hf : ∀ w, D.act w y = y → ∀ x, eval (D.act w x) f = eval x f) :
    ∃ φ : MvPolynomial σ ℂ, tr y (aeval D.p φ) - f ∈ O σ M := by
  classical
  obtain ⟨g, hg1, hg0⟩ := NCBez.interp (Finset.univ.image fun w => D.act w y) y
    (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, D.act_one y⟩)
  let χ : MvPolynomial σ ℂ := 1 - (1 - g ^ M) ^ M
  let f' := χ * tr (-y) f
  let F := ∑ w : W, sub (D.R w) f'
  obtain ⟨φ, hφ⟩ := D.gen F (by
    intro u x
    simp only [F, map_sum, eval_sub]
    refine Fintype.sum_equiv (Equiv.mulRight u) _ _ fun w => ?_
    simp only [Equiv.coe_mulRight, Rp.R_mul, mulVec_mulVec]; rfl)
  let S := Finset.univ.filter fun w : W => D.act w y = y
  have hS : (S.card : ℂ) ≠ 0 := by
    have : 0 < S.card := Finset.card_pos.mpr ⟨1, by simp [S, D.act_one]⟩
    exact_mod_cast this.ne'
  have h1 : ∀ w, tr y (sub (D.R w) f') - (if D.act w y = y then f else 0) ∈ O σ M := by
    intro w
    have h2 : tr y (sub (D.R w) f') = tr y (sub (D.R w) χ) * sub (D.R w) (tr (D.act w y - y) f) := by
      refine pext fun x => ?_
      simp only [f', map_mul, eval_tr, eval_sub, mulVec_add, act_apply]
      congr 2; ext i; simp; ring
    rw [h2]
    split_ifs with hw
    · have h3 : sub (D.R w) (tr (D.act w y - y) f) = f := by
        refine pext fun x => ?_
        rw [eval_sub, eval_tr, hw, sub_self, add_zero]; exact hf w hw x
      have h4 : tr y (sub (D.R w) χ) = 1 - (tr y (sub (D.R w) (1 - g ^ M))) ^ M := by
        simp only [χ, tr, sub, map_sub, map_one, map_pow]
      rw [h3, h4]
      have h5 : (tr y (sub (D.R w) (1 - g ^ M))) ^ M ∈ O σ M := by
        refine pow_mem_O ?_ M
        rw [eval_tr, zero_add, eval_sub, ← act_apply, hw]; simp [hg1]
      have := Ideal.mul_mem_left _ (-f) h5
      convert this using 1; ring
    · have h4 : tr y (sub (D.R w) g) ^ M ∣ tr y (sub (D.R w) χ) := by
        have : g ^ M ∣ χ := by
          have := sub_dvd_pow_sub_pow (1 : MvPolynomial σ ℂ) (1 - g ^ M) M
          simpa [χ] using this
        obtain ⟨q, hq⟩ := this
        exact ⟨tr y (sub (D.R w) q), by rw [hq, sub_mul', tr_mul]; simp only [tr, sub, map_pow]⟩
      have h5 : (tr y (sub (D.R w) g)) ^ M ∈ O σ M := by
        refine pow_mem_O ?_ M
        rw [eval_tr, zero_add, eval_sub, ← act_apply]
        exact hg0 _ (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩) hw
      obtain ⟨q, hq⟩ := h4
      rw [sub_zero, hq, mul_assoc]
      exact Ideal.mul_mem_right _ _ h5
  refine ⟨C (S.card : ℂ)⁻¹ * φ, ?_⟩
  have h6 : tr y (aeval D.p (C (S.card : ℂ)⁻¹ * φ)) - f =
      C (S.card : ℂ)⁻¹ * ∑ w, (tr y (sub (D.R w) f') - (if D.act w y = y then f else 0)) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, map_mul, ← hφ, tr_mul, mul_sub]
    congr 1
    · simp only [F, tr, map_sum, aeval_C, algebraMap_eq]
    · have : (C (S.card : ℂ)⁻¹ : MvPolynomial σ ℂ) * C (S.card : ℂ) = 1 := by rw [← C_mul, inv_mul_cancel₀ hS, C_1]
      rw [nsmul_eq_mul, ← mul_assoc]
      have h7 : ((S.card : ℕ) : MvPolynomial σ ℂ) = C (S.card : ℂ) := by simp
      change f = C (S.card : ℂ)⁻¹ * ((S.card : ℕ) : MvPolynomial σ ℂ) * f
      rw [h7, this, one_mul]
  rw [h6]
  exact Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun w _ => h1 w)

/-- the gradients at `y` of the invariants span the forms that are invariant under the stabilizer -/
theorem grad_span (y u : σ → ℂ) (hu : ∀ w, D.act w y = y → ∀ x, u ⬝ᵥ D.act w x = u ⬝ᵥ x) : ∃ a : σ → ℂ, (D.J y)ᵀ *ᵥ a = u := by
  obtain ⟨φ, hφ⟩ := D.loc1 y 2 (∑ i, C (u i) * X i) (by
    intro w hw x
    have : ∀ x : σ → ℂ, eval x (∑ i, C (u i) * X i) = u ⬝ᵥ x := fun x => by simp [dotProduct]
    rw [this, this, hu w hw])
  refine ⟨grad φ (D.P y), ?_⟩
  rw [← grad_comp]
  funext s
  have h1 := pderiv_mem_O _ 1 hφ s
  rw [O, pow_one, mem_O_one, map_sub, map_sub] at h1
  have h2 : eval 0 (pderiv s (∑ i, C (u i) * X i : MvPolynomial σ ℂ)) = u s := by
    rw [map_sum, Finset.sum_eq_single s]
    · simp [pderiv_C_mul]
    · intro j _ hj; simp [pderiv_C_mul, pderiv_X_of_ne hj]
    · simp
  have h3 : eval 0 (pderiv s (tr y (aeval D.p φ))) = grad (aeval D.p φ) y s := by
    rw [pderiv_tr, eval_tr, zero_add]; rfl
  rw [h2, h3, sub_eq_zero] at h1
  exact h1

theorem det_J_ne_zero (y : σ → ℂ) (hy : ∀ w, D.act w y = y → w = 1) : (D.J y).det ≠ 0 := by
  intro h0
  rw [← det_transpose] at h0
  obtain ⟨u, hu, hu0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  obtain ⟨a, ha⟩ := D.grad_span y (star u) (fun w hw x => by rw [hy w hw, act_one])
  have : u ⬝ᵥ star u = 0 := by rw [← ha, dotProduct_mulVec, hu0, zero_dotProduct]
  exact hu (dotProduct_self_star_eq_zero.mp this)

/-! ### the basic fields -/
/-- the matrix with the columns `q j (x)` -/
noncomputable def Tm (x : σ → ℂ) : Matrix σ σ ℂ := Matrix.of fun s j => eval x (D.q j s)

theorem Tm_act (w : W) (x : σ → ℂ) : D.Tm (D.act w x) = D.R w * D.Tm x := by
  ext s j; exact congrFun (D.qinv w x j) s

theorem Tm_fixed (y a : σ → ℂ) : D.Tm y *ᵥ a ∈ D.Fx y := fun w hw => by
  have h := D.Tm_act w y
  rw [hw] at h
  conv_rhs => rw [h, ← mulVec_mulVec]
  rfl

theorem field_span (y u : σ → ℂ) (hu : u ∈ D.Fx y) : ∃ a : σ → ℂ, D.Tm y *ᵥ a = u := by
  classical
  obtain ⟨g, hg1, hg0⟩ := NCBez.interp (Finset.univ.image fun w => D.act w y) y
    (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, D.act_one y⟩)
  let f : σ → MvPolynomial σ ℂ := fun s => ∑ w : W, C (D.act w u s) * sub (D.R w⁻¹) g
  have hf : ∀ x s, eval x (f s) = ∑ w, D.act w u s * eval (D.act w⁻¹ x) g := by
    intro x s; simp [f, eval_sub, act_apply]
  obtain ⟨a, ha⟩ := D.qgen f (by
    intro h x; funext s
    change eval (D.act h x) (f s) = D.act h (fun s => eval x (f s)) s
    have e : (fun s => eval x (f s)) = ∑ w, eval (D.act w⁻¹ x) g • D.act w u := by
      funext s; rw [hf]; simp [Finset.sum_apply, mul_comm]
    rw [e, hf, map_sum, Finset.sum_apply]
    refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun w => ?_
    rw [Equiv.coe_mulLeft, map_smul, ← act_mul, ← act_mul, mul_inv_cancel_left, _root_.mul_inv_rev, inv_inv, Pi.smul_apply, smul_eq_mul, mul_comm])
  let S := Finset.univ.filter fun w : W => D.act w y = y
  have hS : (S.card : ℂ) ≠ 0 := by
    have : 0 < S.card := Finset.card_pos.mpr ⟨1, by simp [S, D.act_one]⟩
    exact_mod_cast this.ne'
  have h1 : ∀ s, eval y (f s) = S.card * u s := by
    intro s
    rw [hf]
    have h2 : ∀ w, D.act w u s * eval (D.act w⁻¹ y) g = if D.act w y = y then u s else 0 := by
      intro w
      split_ifs with hw
      · have : D.act w⁻¹ y = y := by
          have h := D.act_inv_act w y
          rwa [hw] at h
        rw [this, hg1, hu w hw, mul_one]
      · rw [hg0 _ (Finset.mem_image.mpr ⟨w⁻¹, Finset.mem_univ _, rfl⟩) (fun h => hw (by
          have h' := D.act_act_inv w y
          rwa [h] at h')), mul_zero]
    simp only [h2]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine ⟨(S.card : ℂ)⁻¹ • fun j => eval (D.P y) (a j), ?_⟩
  funext s
  have h3 := h1 s
  rw [ha s, map_sum] at h3
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
  have h4 : ∑ j, D.Tm y s j * eval (D.P y) (a j) = S.card * u s := by
    rw [← h3]; exact Finset.sum_congr rfl fun j _ => by rw [map_mul, eval_aeval, mul_comm]; rfl
  rw [h4, inv_mul_cancel_left₀ hS]

theorem range_Tm (y : σ → ℂ) : LinearMap.range (D.Tm y).mulVecLin = D.Fx y := by
  ext u; constructor
  · rintro ⟨a, rfl⟩; exact D.Tm_fixed y a
  · intro hu; exact D.field_span y u hu

theorem det_Tm_ne (y : σ → ℂ) (hy : ∀ w, D.act w y = y → w = 1) : (D.Tm y).det ≠ 0 := by
  intro h0
  obtain ⟨u, hu, hu0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  obtain ⟨a, ha⟩ := D.field_span y (star u) (fun w hw => by rw [hy w hw, act_one])
  have : u ⬝ᵥ star u = 0 := by rw [← ha, dotProduct_mulVec, hu0, zero_dotProduct]
  exact hu (dotProduct_self_star_eq_zero.mp this)

/-! ### the quotient map -/
theorem integral (x : MvPolynomial σ ℂ) : (aeval D.p : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ).toRingHom.IsIntegralElem x := by
  classical
  let Q : Polynomial (MvPolynomial σ ℂ) := ∏ w : W, (Polynomial.X - Polynomial.C (sub (D.R w) x))
  have hQm : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun w _ => Polynomial.monic_X_sub_C _
  have hss : ∀ u w, sub (D.R u) (sub (D.R w) x) = sub (D.R (w * u)) x := by
    intro u w; refine pext fun z => ?_
    rw [eval_sub, eval_sub, eval_sub, Rp.R_mul, mulVec_mulVec]
  have hg : ∀ u, ∃ g : MvPolynomial σ ℂ →+* MvPolynomial σ ℂ, ∀ f, g f = sub (D.R u) f := fun u =>
    ⟨(aeval (fun i => ∑ j, C (D.R u i j) * X j) : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ).toRingHom, fun _ => rfl⟩
  have hQi : ∀ u (g : MvPolynomial σ ℂ →+* MvPolynomial σ ℂ), (∀ f, g f = sub (D.R u) f) → Q.map g = Q := by
    intro u g hg
    have key : ∀ w, (Polynomial.X - Polynomial.C (sub (D.R w) x)).map g = Polynomial.X - Polynomial.C (sub (D.R (w * u)) x) := by
      intro w
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hg, hss]
    simp only [Q, Polynomial.map_prod, key]
    exact Equiv.prod_comp (Equiv.mulRight u) (fun w => Polynomial.X - Polynomial.C (sub (D.R w) x))
  have hl : Q ∈ Polynomial.lifts (aeval D.p : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ).toRingHom := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    obtain ⟨q, hq⟩ := D.gen (Q.coeff n) (by
      intro u z
      obtain ⟨g, hg⟩ := hg u
      have h1 := congrArg (fun q => Polynomial.coeff q n) (hQi u g hg)
      simp only [Polynomial.coeff_map, hg] at h1
      rw [show D.ρ u = D.R u from rfl, ← eval_sub, h1])
    exact ⟨q, hq.symm⟩
  obtain ⟨q, hq1, -, hq2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hQm
  refine ⟨q, hq2, ?_⟩
  rw [← Polynomial.eval_map, hq1, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ 1) ?_
  have : sub (D.R 1) x = x := pext fun z => by rw [eval_sub, R_one, one_mulVec]
  simp [this]

theorem aeval_inj : Function.Injective (aeval D.p : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ) := by
  haveI : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range D.p)) (MvPolynomial σ ℂ) := by
    refine ⟨fun x => ?_⟩
    have hr : ∀ p : MvPolynomial σ ℂ, aeval D.p p ∈ Algebra.adjoin ℂ (Set.range D.p) := fun p => by
      rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩
    let ψ : MvPolynomial σ ℂ →+* Algebra.adjoin ℂ (Set.range D.p) := ((aeval D.p).codRestrict _ hr).toRingHom
    obtain ⟨q, hq, h0⟩ := D.integral x
    have : IsIntegral (Algebra.adjoin ℂ (Set.range D.p)) x := by
      refine ⟨q.map ψ, hq.map _, ?_⟩
      rw [Polynomial.eval₂_map]; exact h0
    exact this.isAlgebraic
  have := Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite ℂ D.p (by
    rw [MvPolynomial.trdeg_of_isDomain]; simp)
  exact this.1

theorem P_surj : Function.Surjective D.P := by
  intro q
  let f := (aeval D.p : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ).toRingHom
  have hI : (vanishingIdeal ℂ {q} : Ideal (MvPolynomial σ ℂ)).IsMaximal := inferInstance
  have hf : f.IsIntegral := D.integral
  letI := f.toAlgebra
  haveI : Algebra.IsIntegral (MvPolynomial σ ℂ) (MvPolynomial σ ℂ) := ⟨fun x => hf x⟩
  obtain ⟨M, hM, hMc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := MvPolynomial σ ℂ)
    (vanishingIdeal ℂ {q} : Ideal (MvPolynomial σ ℂ)) (by
      intro x hx
      have : x = 0 := D.aeval_inj (by rw [map_zero]; exact hx)
      rw [this]; exact Ideal.zero_mem _)
  obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hM
  refine ⟨x, funext fun j => ?_⟩
  have h1 : (X j - C (q j) : MvPolynomial σ ℂ) ∈ (vanishingIdeal ℂ {q} : Ideal (MvPolynomial σ ℂ)) :=
    (mem_vanishingIdeal_singleton_iff q _).mpr (by simp)
  rw [← hMc] at h1
  have h2 : f (X j - C (q j)) ∈ M := h1
  rw [hx, mem_vanishingIdeal_singleton_iff] at h2
  have h3 : f (X j - C (q j)) = D.p j - C (q j) := by simp [f, algebraMap_eq]
  rw [h3] at h2
  simpa [sub_eq_zero, P] using h2

theorem orbit {x x' : σ → ℂ} (h : D.P x = D.P x') : ∃ w, D.act w x = x' := by
  classical
  by_contra hne
  push Not at hne
  let Z := (Finset.univ.image fun w => D.act w x) ∪ (Finset.univ.image fun w => D.act w x')
  obtain ⟨f, hf⟩ := NCBez.interp' Z (fun z => if z ∈ Finset.univ.image (fun w => D.act w x) then (1 : ℂ) else 0)
  let F := ∏ w : W, sub (D.R w) f
  obtain ⟨φ, hφ⟩ := D.gen F (by
    intro u z
    simp only [F, map_prod, eval_sub]
    refine Fintype.prod_equiv (Equiv.mulRight u) _ _ fun w => ?_
    simp only [Equiv.coe_mulRight, Rp.R_mul, mulVec_mulVec]; rfl)
  have h1 : eval x F = 1 := by
    simp only [F, map_prod, eval_sub]
    refine Finset.prod_eq_one fun w _ => ?_
    have hm : D.act w x ∈ Finset.univ.image (fun w => D.act w x) := Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩
    rw [← act_apply, hf _ (Finset.mem_union_left _ hm)]; simp only [hm, if_true]
  have h2 : eval x' F = 0 := by
    simp only [F, map_prod, eval_sub]
    refine Finset.prod_eq_zero (Finset.mem_univ 1) ?_
    rw [← act_apply]
    have hm : D.act 1 x' ∉ Finset.univ.image (fun w => D.act w x) := by
      rw [D.act_one]; intro hm
      obtain ⟨w, -, hw⟩ := Finset.mem_image.mp hm
      exact hne w hw
    rw [hf _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩))]; simp only [hm, if_false]
  rw [hφ, eval_aeval] at h1 h2
  have h3 : (fun j => eval x (D.p j)) = fun j => eval x' (D.p j) := h
  rw [h3, h2] at h1
  exact zero_ne_one h1

/-- the matrix `B`: the fields applied to the invariants -/
theorem exists_Bp : ∃ Bp : σ → σ → MvPolynomial σ ℂ, ∀ i j, ∑ s, pderiv s (D.p i) * D.q j s = aeval D.p (Bp i j) := by
  have : ∀ i j, ∃ g : MvPolynomial σ ℂ, ∑ s, pderiv s (D.p i) * D.q j s = aeval D.p g := by
    intro i j
    refine D.gen _ fun w x => ?_
    have h : ∀ x, eval x (∑ s, pderiv s (D.p i) * D.q j s) = grad (D.p i) x ⬝ᵥ fun s => eval x (D.q j s) := by
      intro x; simp [grad, dotProduct]
    have h1 := D.grad_inv (D.p i) w (fun x => D.inv w x i) x
    have h2 := D.qinv w x j
    rw [h, h, h2, ← h1, dotProduct_mulVec, mulVec_transpose]; rfl
  choose g hg using this
  exact ⟨g, hg⟩

noncomputable def Bp : σ → σ → MvPolynomial σ ℂ := D.exists_Bp.choose

noncomputable def B (z : σ → ℂ) : Matrix σ σ ℂ := Matrix.of fun i j => eval z (D.Bp i j)

theorem B_P (x : σ → ℂ) : D.B (D.P x) = D.J x * D.Tm x := by
  ext i j
  have := congrArg (eval x) (D.exists_Bp.choose_spec i j)
  rw [eval_aeval] at this
  change eval (D.P x) (D.exists_Bp.choose i j) = _
  rw [← show eval x (∑ s, pderiv s (D.p i) * D.q j s) = eval (D.P x) (D.exists_Bp.choose i j) from this]
  simp [Matrix.mul_apply, J, Tm]

/-- weighted scaling -/
noncomputable def sc (t : ℂ) (z : σ → ℂ) : σ → ℂ := fun j => t ^ D.d j * z j

theorem P_smul (t : ℂ) (x : σ → ℂ) : D.P (t • x) = D.sc t (D.P x) := funext fun j => hom_eval (D.hom j) t x

theorem J_smul (t : ℂ) (x : σ → ℂ) (j s : σ) : D.J (t • x) j s = t ^ (D.d j - 1) * D.J x j s :=
  hom_eval ((D.hom j).pderiv) t x

theorem Tm_smul (t : ℂ) (x : σ → ℂ) (s j : σ) : D.Tm (t • x) s j = t ^ (D.h + 1 - D.d j) * D.Tm x s j :=
  hom_eval (D.qhom j s) t x

theorem B_sc (t : ℂ) (z : σ → ℂ) (i j : σ) : D.B (D.sc t z) i j = t ^ (D.d i + D.h - D.d j) * D.B z i j := by
  obtain ⟨x, rfl⟩ := D.P_surj z
  rw [← P_smul, B_P, B_P, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 := D.d_ge i; have h2 := D.d_le j
  rw [J_smul, Tm_smul, show D.d i + D.h - D.d j = (D.d i - 1) + (D.h + 1 - D.d j) by omega, pow_add]
  ring

noncomputable def e : σ → ℂ := Pi.single D.last 1

theorem last_deg (i j : σ) : ∀ m ∈ (D.Bp i j).support, m D.last ≤ 1 := by
  intro m hm
  set f := D.Bp i j
  set D0 := D.d i + D.h - D.d j
  let wt : (σ →₀ ℕ) → ℕ := fun m => ∑ k, D.d k * m k
  let g : MvPolynomial σ ℂ := ∑ m ∈ f.support, monomial m (f.coeff m * ((2 : ℂ) ^ wt m - 2 ^ D0))
  have hg : g = 0 := by
    refine pext fun z => ?_
    have h1 : eval (D.sc 2 z) f = 2 ^ D0 * eval z f := D.B_sc 2 z i j
    rw [eval_eq', eval_eq', Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
    rw [map_zero, ← h1]
    simp only [g, map_sum, eval_monomial]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have : ∏ k, D.sc 2 z k ^ m k = 2 ^ wt m * ∏ k, z k ^ m k := by
      simp only [sc, mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum, wt]
    rw [this]; ring
  have h2 := congrArg (fun q : MvPolynomial σ ℂ => q.coeff m) hg
  simp [g, AddMonoidAlgebra.coeff_sum, coeff_monomial] at h2
  have h3 : (2 : ℂ) ^ wt m = 2 ^ D0 := by
    have h0 := mem_support_iff.mp hm
    exact sub_eq_zero.mp ((h2 h0).resolve_left h0)
  have h4 : wt m = D0 := Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h3)
  have h5 : D.d D.last * m D.last ≤ wt m := Finset.single_le_sum (f := fun k => D.d k * m k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have h6 := D.d_le i; have h7 := D.d_le j; have h8 := D.d_ge j
  rw [D.d_last] at h5
  by_contra hc
  have : D.h * 2 ≤ D.h * m D.last := Nat.mul_le_mul_left _ (by omega)
  omega

theorem affine (f : MvPolynomial σ ℂ) (hf : ∀ m ∈ f.support, m D.last ≤ 1) (z : σ → ℂ) (s : ℂ) :
    eval (z + s • D.e) f = eval z f + s * (eval (z + D.e) f - eval z f) := by
  simp only [eval_eq', ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h1 : ∀ s : ℂ, ∏ k, (z + s • D.e) k ^ m k = (z D.last + s) ^ m D.last * ∏ k ∈ Finset.univ.erase D.last, z k ^ m k := by
    intro s
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ D.last)]
    congr 1
    · simp [e]
    · refine Finset.prod_congr rfl fun k hk => ?_
      simp [e, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk)]
  have h2 := h1 s; have h3 := h1 1; have h4 := h1 0
  rw [one_smul] at h3
  rw [zero_smul, add_zero, add_zero] at h4
  rw [h2, h3, h4]
  have := hf m hm
  interval_cases m D.last <;> ring

noncomputable def eta (z : σ → ℂ) : Matrix σ σ ℂ := D.B (z + D.e) - D.B z

theorem B_line (z : σ → ℂ) (s : ℂ) : D.B (z + s • D.e) = D.B z + s • D.eta z := by
  ext i j
  exact D.affine _ (D.last_deg i j) z s

theorem eta_line (z : σ → ℂ) (s : ℂ) : D.eta (z + s • D.e) = D.eta z := by
  have : z + s • D.e + D.e = z + (s + 1) • D.e := by rw [add_smul, one_smul, add_assoc]
  rw [eta, this, B_line, B_line, add_smul, one_smul]; abel

theorem sc_line (t : ℂ) (z : σ → ℂ) (s : ℂ) : D.sc t (z + s • D.e) = D.sc t z + (t ^ D.h * s) • D.e := by
  funext k
  by_cases hk : k = D.last
  · subst hk; simp [sc, e, D.d_last]; ring
  · simp [sc, e, Pi.single_eq_of_ne hk]

theorem h_ge : 2 ≤ D.h := D.d_last ▸ D.d_ge D.last

theorem continuous_B : Continuous D.B := by
  refine continuous_matrix fun i j => MvPolynomial.continuous_eval _

theorem continuous_eta : Continuous D.eta := (D.continuous_B.comp (by fun_prop)).sub D.continuous_B

theorem eta_sc (t : ℂ) (z : σ → ℂ) : t ^ D.h • D.eta (D.sc t z) =
    diagonal (fun k => t ^ D.d k) * D.eta z * diagonal (fun k => t ^ (D.h - D.d k)) := by
  ext i j
  have h1 := D.sc_line t z 1
  have h2 := congrFun (congrFun (D.B_line (D.sc t z) (t ^ D.h * 1)) i) j
  rw [← h1, B_sc, one_smul, mul_one] at h2
  have h3 := D.B_sc t z i j
  rw [mul_diagonal, diagonal_mul]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h2 ⊢
  rw [h3] at h2
  have h4 : D.eta z i j = D.B (z + D.e) i j - D.B z i j := rfl
  have h6 := D.d_le j
  have h7 : t ^ D.d i * D.eta z i j * t ^ (D.h - D.d j) = t ^ (D.d i + D.h - D.d j) * D.eta z i j := by
    rw [show D.d i + D.h - D.d j = D.d i + (D.h - D.d j) by omega, pow_add]; ring
  rw [h7, h4]
  linear_combination -h2

theorem det_eta (z : σ → ℂ) : (D.eta z).det = (D.eta 0).det := by
  have h1 : (fun t : ℂ => (D.eta (D.sc t z)).det) = fun _ => (D.eta z).det := by
    refine Continuous.ext_on (dense_compl_singleton (0 : ℂ)) ?_ continuous_const ?_
    · refine (D.continuous_eta.comp ?_).matrix_det
      unfold sc; fun_prop
    · intro t ht
      have ht : t ≠ 0 := ht
      have h2 := congrArg det (D.eta_sc t z)
      rw [det_smul, det_mul, det_mul, det_diagonal, det_diagonal] at h2
      have h3 : (t ^ D.h) ^ Fintype.card σ = (∏ k, t ^ D.d k) * ∏ k, t ^ (D.h - D.d k) := by
        rw [← Finset.prod_mul_distrib, ← Finset.card_univ, ← Finset.prod_const]
        exact Finset.prod_congr rfl fun k _ => by rw [← pow_add]; congr 1; have := D.d_le k; omega
      have h4 : (t ^ D.h) ^ Fintype.card σ ≠ 0 := by positivity
      refine mul_left_cancel₀ h4 (h2.trans ?_)
      rw [h3]; ring
  have h2 := congrFun h1 0
  have h3 : D.sc 0 z = 0 := by funext k; have := D.d_ge k; simp [sc]; omega
  simp only [h3] at h2
  exact h2.symm

theorem B_zero : D.B 0 = 0 := by
  have h3 : D.sc 0 0 = 0 := by funext k; simp [sc]
  ext i j
  have := D.B_sc 0 0 i j
  rw [h3, zero_pow (by have := D.d_ge i; have := D.d_le j; omega), zero_mul] at this
  exact this

theorem zeta_pow_ne {m : ℕ} (h0 : 0 < m) (h1 : m < D.h) : Complex.exp (2 * Real.pi * Complex.I / D.h) ^ m ≠ 1 := by
  have h2 := Complex.isPrimitiveRoot_exp D.h (by omega)
  exact h2.pow_ne_one_of_pos_of_lt h0.ne' h1

theorem P_v : D.P D.v = (D.P D.v D.last) • D.e := by
  funext j
  by_cases hj : j = D.last
  · subst hj; simp [e]
  · have h1 := congrFun (D.P_act D.c D.v) j
    have h2 : D.act D.c D.v = Complex.exp (2 * Real.pi * Complex.I / D.h) • D.v := D.cv
    rw [h2, P_smul] at h1
    simp only [sc] at h1
    have h3 := D.zeta_pow_ne (by have := D.d_ge j; omega) (D.d_lt j hj)
    have : D.P D.v j = 0 := by
      have h4 : (Complex.exp (2 * Real.pi * Complex.I / D.h) ^ D.d j - 1) * D.P D.v j = 0 := by linear_combination h1
      exact (mul_eq_zero.mp h4).resolve_left (sub_ne_zero.mpr h3)
    rw [this]; simp [e, Pi.single_eq_of_ne hj]

theorem det_eta_ne : (D.eta 0).det ≠ 0 ∧ D.P D.v D.last ≠ 0 := by
  have h1 : (D.B (D.P D.v)).det ≠ 0 := by
    rw [B_P, det_mul]
    exact mul_ne_zero (D.det_J_ne_zero _ D.v_reg) (D.det_Tm_ne _ D.v_reg)
  rw [D.P_v, ← zero_add ((D.P D.v D.last) • D.e), B_line, B_zero, zero_add, det_smul] at h1
  haveI : Nonempty σ := ⟨D.last⟩
  exact ⟨right_ne_zero_of_mul h1, fun h => by rw [h, zero_pow Fintype.card_ne_zero, zero_mul] at h1; exact h1 rfl⟩

theorem det_eta_unit (z : σ → ℂ) : IsUnit (D.eta z).det := by rw [det_eta]; exact isUnit_iff_ne_zero.mpr D.det_eta_ne.1

theorem J_act (w : W) (x : σ → ℂ) : D.J (D.act w x) * D.R w = D.J x := by
  ext i s
  have := congrFun (D.grad_inv (D.p i) w (fun x => D.inv w x i) x) s
  rw [Matrix.mul_apply]
  refine Eq.trans ?_ this
  simp only [mulVec, dotProduct, transpose_apply]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

/-- the action of `c` in the frame of the gradients at `v` -/
theorem J_c (x : σ → ℂ) (j : σ) : (D.J D.v *ᵥ x) j = Complex.exp (2 * Real.pi * Complex.I / D.h) ^ (D.d j - 1) * (D.J D.v *ᵥ D.act D.c x) j := by
  have h1 := D.J_act D.c D.v
  have h2 : D.act D.c D.v = Complex.exp (2 * Real.pi * Complex.I / D.h) • D.v := D.cv
  rw [h2] at h1
  have h3 : D.J D.v *ᵥ x = D.J (Complex.exp (2 * Real.pi * Complex.I / D.h) • D.v) *ᵥ D.act D.c x := by
    rw [act_apply, mulVec_mulVec, h1]
  rw [h3]
  change ∑ s, D.J (Complex.exp (2 * Real.pi * Complex.I / D.h) • D.v) j s * D.act D.c x s = _ * ∑ s, D.J D.v j s * D.act D.c x s
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [J_smul, mul_assoc]

theorem J_v_inj {x : σ → ℂ} (h : D.J D.v *ᵥ x = 0) : x = 0 := by
  by_contra hne
  exact D.det_J_ne_zero D.v D.v_reg (exists_mulVec_eq_zero_iff.mp ⟨x, hne, h⟩)

theorem v_ne : D.v ≠ 0 := by
  intro h
  have h1 := D.det_J_ne_zero D.v D.v_reg
  apply h1
  refine det_eq_zero_of_row_eq_zero D.last fun s => ?_
  have h2 := D.J_smul 0 D.v D.last s
  rw [zero_smul, zero_pow (by have := D.d_ge D.last; omega), zero_mul] at h2
  rw [h]; exact h2

theorem c_mult (x : σ → ℂ) (hx : D.act D.c x = Complex.exp (2 * Real.pi * Complex.I / D.h) • x) : ∃ a : ℂ, x = a • D.v := by
  have key : ∀ x, D.act D.c x = Complex.exp (2 * Real.pi * Complex.I / D.h) • x → ∀ j, j ≠ D.last → (D.J D.v *ᵥ x) j = 0 := by
    intro x hx j hj
    have h1 := D.J_c x j
    rw [hx, mulVec_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by have := D.d_ge j; omega)] at h1
    have h2 := D.zeta_pow_ne (by have := D.d_ge j; omega) (D.d_lt j hj)
    have h3 : (Complex.exp (2 * Real.pi * Complex.I / D.h) ^ D.d j - 1) * (D.J D.v *ᵥ x) j = 0 := by linear_combination -h1
    exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr h2)
  have hv := key D.v D.cv
  have hvl : (D.J D.v *ᵥ D.v) D.last ≠ 0 := by
    intro h0
    refine D.v_ne (D.J_v_inj (funext fun j => ?_))
    by_cases hj : j = D.last
    · rw [hj]; exact h0
    · exact hv j hj
  refine ⟨(D.J D.v *ᵥ x) D.last / (D.J D.v *ᵥ D.v) D.last, sub_eq_zero.mp (D.J_v_inj (funext fun j => ?_))⟩
  rw [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  by_cases hj : j = D.last
  · subst hj; rw [div_mul_cancel₀ _ hvl, sub_self]
  · rw [key x hx j hj, hv j hj, mul_zero, sub_zero]

theorem c_fix (x : σ → ℂ) (hx : D.act D.c x = x) : x = 0 := by
  refine D.J_v_inj (funext fun j => ?_)
  have h1 := D.J_c x j
  rw [hx] at h1
  have h2 := D.zeta_pow_ne (m := D.d j - 1) (by have := D.d_ge j; omega) (by have := D.d_ge j; have := D.d_le j; omega)
  have h3 : (Complex.exp (2 * Real.pi * Complex.I / D.h) ^ (D.d j - 1) - 1) * (D.J D.v *ᵥ x) j = 0 := by linear_combination -h1
  exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr h2)

/-- normalized regular eigenvector -/
theorem exists_v1 : ∃ v1 : σ → ℂ, D.P v1 = -D.e ∧ D.act D.c v1 = Complex.exp (2 * Real.pi * Complex.I / D.h) • v1 ∧
    (∀ w, D.act w v1 = v1 → w = 1) ∧ v1 ≠ 0 ∧
    (∀ x, D.act D.c x = Complex.exp (2 * Real.pi * Complex.I / D.h) • x → ∃ a : ℂ, x = a • v1) := by
  have h0 : D.h ≠ 0 := by have := D.h_ge; omega
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (-(D.P D.v D.last)⁻¹) (Nat.pos_of_ne_zero h0)
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_pow h0] at ht
    exact D.det_eta_ne.2 (by simpa using ht.symm)
  refine ⟨t • D.v, ?_, ?_, ?_, ?_, ?_⟩
  · have := D.sc_line t 0 (D.P D.v D.last)
    rw [zero_add] at this
    rw [P_smul, P_v, this, ht, show D.sc t 0 = 0 from funext fun k => by simp [sc], zero_add]
    rw [neg_mul, inv_mul_cancel₀ D.det_eta_ne.2, neg_smul, one_smul]
  · rw [map_smul, show D.act D.c D.v = _ from D.cv, smul_comm]
  · intro w hw
    rw [map_smul] at hw
    exact D.v_reg w (smul_right_injective _ ht0 hw)
  · refine smul_ne_zero ht0 fun h => D.det_eta_ne.2 ?_
    rw [h]
    have := congrFun (D.P_smul 0 0) D.last
    rw [smul_zero] at this
    rw [this]; simp [sc, D.d_last, h0]
  · intro x hx
    obtain ⟨a, ha⟩ := D.c_mult x hx
    exact ⟨a * t⁻¹, by rw [ha, smul_smul, mul_assoc, inv_mul_cancel₀ ht0, mul_one]⟩

noncomputable def U (z : σ → ℂ) : Matrix σ σ ℂ := (D.eta z)⁻¹ * D.B z

theorem eta_U (z : σ → ℂ) : D.eta z * D.U z = D.B z := by
  rw [U, ← mul_assoc, mul_nonsing_inv _ (D.det_eta_unit z), one_mul]

theorem eta_U_sub (z : σ → ℂ) (s : ℂ) : D.eta z * (D.U z - s • 1) = D.B (z - s • D.e) := by
  rw [mul_sub, eta_U, sub_eq_add_neg z, ← neg_smul, B_line, neg_smul, ← sub_eq_add_neg]; simp

theorem eta_inj (z : σ → ℂ) {a : σ → ℂ} (h : D.eta z *ᵥ a = 0) : a = 0 := by
  have := congrArg ((D.eta z)⁻¹ *ᵥ ·) h
  simpa [mulVec_mulVec, nonsing_inv_mul _ (D.det_eta_unit z)] using this

theorem eigen_iff (z : σ → ℂ) (s : ℂ) (a : σ → ℂ) : D.U z *ᵥ a = s • a ↔ D.B (z - s • D.e) *ᵥ a = 0 := by
  rw [← eta_U_sub, ← mulVec_mulVec]
  constructor
  · intro h; rw [sub_mulVec, h, smul_mulVec, one_mulVec, sub_self, mulVec_zero]
  · intro h
    have := D.eta_inj z h
    rwa [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at this

/-! ### the Euler field -/
theorem Tm_e (x : σ → ℂ) : D.Tm x *ᵥ D.e = x := by
  funext s; rw [e, mulVec_single_one]; change eval x (D.q D.last s) = x s; rw [D.q_last, eval_X]

theorem B_e (z : σ → ℂ) : D.B z *ᵥ D.e = fun i => D.d i * z i := by
  obtain ⟨x, rfl⟩ := D.P_surj z
  rw [B_P, ← mulVec_mulVec, Tm_e]
  funext i
  have := euler_eval (D.hom i) x
  rw [P, ← this, mulVec, dotProduct_comm]; rfl

theorem eta_e (z : σ → ℂ) : D.eta z *ᵥ D.e = (D.h : ℂ) • D.e := by
  rw [eta, sub_mulVec, B_e, B_e]; funext i
  by_cases hi : i = D.last
  · subst hi; simp [e, D.d_last]; ring
  · simp [e, Pi.single_eq_of_ne hi]

/-- the codimension of the fixed space over `z` -/
noncomputable def rk (z : σ → ℂ) : ℕ := Fintype.card σ - finrank ℂ (D.Fx (D.P_surj z).choose)

theorem rk_P (y : σ → ℂ) : D.rk (D.P y) = Fintype.card σ - finrank ℂ (D.Fx y) := by
  obtain ⟨w, hw⟩ := D.orbit (x := y) (x' := (D.P_surj (D.P y)).choose) (D.P_surj (D.P y)).choose_spec.symm
  rw [rk, ← hw, D.Fx_act]

theorem finrank_ker_Tm (y : σ → ℂ) : finrank ℂ (LinearMap.ker (D.Tm y).mulVecLin) = Fintype.card σ - finrank ℂ (D.Fx y) := by
  have h2 := LinearMap.finrank_range_add_finrank_ker (D.Tm y).mulVecLin
  rw [range_Tm, finrank_fintype_fun_eq_card] at h2
  omega

theorem ker_Tm_le (y : σ → ℂ) : LinearMap.ker (D.Tm y).mulVecLin ≤ LinearMap.ker (D.B (D.P y)).mulVecLin := by
  intro a ha
  rw [LinearMap.mem_ker, mulVecLin_apply] at ha ⊢
  rw [B_P, ← mulVec_mulVec, ha, mulVec_zero]

theorem rk_le (z : σ → ℂ) : D.rk z ≤ finrank ℂ (LinearMap.ker (D.B z).mulVecLin) := by
  obtain ⟨y, rfl⟩ := D.P_surj z
  rw [rk_P, ← finrank_ker_Tm]; exact Submodule.finrank_mono (D.ker_Tm_le y)

end CDat

end NCL.CRG

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder

namespace NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace Rp

variable {W : Type} [Group W] [Fintype W] (D : Rp σ W)

noncomputable def fixS (w : W) : Submodule ℂ (σ → ℂ) := LinearMap.ker (D.act w - LinearMap.id)

theorem mem_fixS {w : W} {x : σ → ℂ} : x ∈ D.fixS w ↔ D.act w x = x := by simp [fixS, sub_eq_zero]

noncomputable def cod (w : W) : ℕ := Fintype.card σ - finrank ℂ (D.fixS w)

theorem fix_le (w : W) : finrank ℂ (D.fixS w) ≤ Fintype.card σ := by
  have := Submodule.finrank_le (D.fixS w); rwa [finrank_fintype_fun_eq_card] at this

theorem cod_mul (g h : W) : D.cod (g * h) ≤ D.cod g + D.cod h := by
  have h1 : D.fixS g ⊓ D.fixS h ≤ D.fixS (g * h) := by
    rintro x ⟨hx1, hx2⟩
    rw [mem_fixS, act_mul, D.mem_fixS.mp hx2, D.mem_fixS.mp hx1]
  have h2 := Submodule.finrank_mono h1
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (D.fixS g) (D.fixS h)
  have h4 := Submodule.finrank_le (D.fixS g ⊔ D.fixS h)
  rw [finrank_fintype_fun_eq_card] at h4
  have := D.fix_le g; have := D.fix_le h
  unfold cod; omega

theorem fixS_inv (g : W) : D.fixS g⁻¹ = D.fixS g := by
  ext x; rw [mem_fixS, mem_fixS]
  constructor <;> intro h
  · conv_lhs => rw [← h]
    exact D.act_act_inv g x
  · conv_lhs => rw [← h]
    exact D.act_inv_act g x

theorem cod_inv (g : W) : D.cod g⁻¹ = D.cod g := by rw [cod, fixS_inv]; rfl

theorem cod_one : D.cod 1 = 0 := by
  have : D.fixS 1 = ⊤ := by rw [eq_top_iff]; intro x _; rw [mem_fixS, act_one]
  rw [cod, this, finrank_top, finrank_fintype_fun_eq_card, Nat.sub_self]

theorem cod_pr (a : ℤ → W) (k : ℕ) : D.cod (pr a k) ≤ ∑ i ∈ Finset.range k, D.cod (a (i + 1)) := by
  induction k with
  | zero => simp [pr, cod_one]
  | succ k ih => rw [Finset.sum_range_succ]; exact (D.cod_mul _ _).trans (Nat.add_le_add_right ih _)

end Rp

section

namespace CDat

open Rp

variable {W : Type} [Group W] [Fintype W] (D : CDat σ W)

theorem hasStrictFDerivAt_P (x : σ → ℂ) : HasStrictFDerivAt D.P (LinearMap.toContinuousLinearMap (D.J x).mulVecLin) x := by
  rw [hasStrictFDerivAt_pi']
  intro j
  refine (hasStrictFDerivAt_eval (D.p j) x).congr_fderiv ?_
  ext v
  simp [mulVec, dotProduct, J, grad]

theorem continuous_P : Continuous D.P := continuous_pi fun j => MvPolynomial.continuous_eval _

/-- the complement of the discriminant -/
def Q : Set (σ → ℂ) := {z | (D.B z).det ≠ 0}

theorem act_eq_all {w : W} (h : ∀ x, D.act w x = x) : w = 1 := D.v_reg w (h D.v)

theorem mem_Q (x : σ → ℂ) : D.P x ∈ D.Q ↔ ∀ w, D.act w x = x → w = 1 := by
  constructor
  · intro h w hw
    have h1 : (D.Tm x).det ≠ 0 := by
      intro h0; apply h; rw [B_P, det_mul, h0, mul_zero]
    refine D.act_eq_all fun u => ?_
    have h2 : IsUnit (D.Tm x).det := isUnit_iff_ne_zero.mpr h1
    have h3 : u = D.Tm x *ᵥ ((D.Tm x)⁻¹ *ᵥ u) := by rw [mulVec_mulVec, mul_nonsing_inv _ h2, one_mulVec]
    rw [h3]; exact D.Tm_fixed x _ w hw
  · intro h
    change (D.B (D.P x)).det ≠ 0
    rw [B_P, det_mul]
    exact mul_ne_zero (D.det_J_ne_zero x h) (D.det_Tm_ne x h)

theorem isOpen_Q : IsOpen D.Q := isOpen_ne_fun D.continuous_B.matrix_det continuous_const

theorem P_zero : D.P 0 = 0 := by
  funext j
  have := congrFun (D.P_smul 0 0) j
  rw [smul_zero] at this
  rw [this]; have := D.d_ge j; simp [sc]; omega

theorem P_eq_zero {x : σ → ℂ} (h : D.P x = 0) : x = 0 := by
  obtain ⟨w, hw⟩ := D.orbit (h.trans D.P_zero.symm)
  exact D.act_injective w (by rw [hw, map_zero])

theorem P_bound : ∃ δ : ℝ, 0 < δ ∧ ∀ x : σ → ℂ, 1 ≤ ‖x‖ → δ * ‖x‖ ≤ ‖D.P x‖ := by
  haveI : Nonempty σ := ⟨D.last⟩
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : σ → ℂ) 1).exists_isMinOn (NormedSpace.sphere_nonempty.mpr zero_le_one) D.continuous_P.norm.continuousOn
  have hu0 : 0 < ‖D.P u‖ := by
    rw [norm_pos_iff]; intro h
    rw [D.P_eq_zero h] at hu; simp at hu
  refine ⟨‖D.P u‖, hu0, fun x hx => ?_⟩
  have hx0 : ‖x‖ ≠ 0 := by linarith
  let y : σ → ℂ := ((‖x‖ : ℂ)⁻¹) • x
  have hy : y ∈ Metric.sphere (0 : σ → ℂ) 1 := by simp [y, norm_smul, inv_mul_cancel₀ hx0]
  have h1 : ‖D.P u‖ ≤ ‖D.P y‖ := hmin hy
  obtain ⟨j, hj⟩ : ∃ j, ‖D.P y‖ = ‖D.P y j‖ := by
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := σ)) (fun j => ‖D.P y j‖)
    refine ⟨j, le_antisymm ?_ (norm_le_pi_norm _ j)⟩
    rw [← hj]
    exact (pi_norm_le_iff_of_nonempty _).mpr fun i => Finset.le_sup' (fun j => ‖D.P y j‖) (Finset.mem_univ i)
  have h2 : x = (‖x‖ : ℂ) • y := by simp only [y, smul_smul]; rw [mul_inv_cancel₀ (by exact_mod_cast hx0), one_smul]
  have h3 : ‖D.P x j‖ = ‖x‖ ^ D.d j * ‖D.P y j‖ := by
    conv_lhs => rw [h2, P_smul]
    simp [sc]
  calc ‖D.P u‖ * ‖x‖ ≤ ‖D.P y j‖ * ‖x‖ := by gcongr; rwa [← hj]
    _ ≤ ‖D.P y j‖ * ‖x‖ ^ D.d j := by
        gcongr; exact le_self_pow₀ hx (by have := D.d_ge j; omega)
    _ = ‖D.P x j‖ := by rw [h3]; ring
    _ ≤ _ := norm_le_pi_norm _ j

theorem isProperMap_P : IsProperMap D.P := by
  rw [isProperMap_iff_tendsto_cocompact]
  refine ⟨D.continuous_P, ?_⟩
  obtain ⟨δ, hδ, h⟩ := D.P_bound
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  refine Filter.tendsto_atTop_mono' _ ?_ (Filter.Tendsto.const_mul_atTop hδ tendsto_norm_cobounded_atTop)
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with x hx using h x hx

theorem fiber_finite (z : σ → ℂ) : (D.P ⁻¹' {z}).Finite := by
  obtain ⟨x, rfl⟩ := D.P_surj z
  refine (Set.finite_range fun w => D.act w x).subset fun y hy => ?_
  obtain ⟨w, hw⟩ := D.orbit (Set.mem_singleton_iff.mp hy).symm
  exact ⟨w, hw⟩

noncomputable def dP (x : σ → ℂ) (hx : D.P x ∈ D.Q) : (σ → ℂ) ≃L[ℂ] (σ → ℂ) :=
  ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero (LinearMap.toContinuousLinearMap (D.J x).mulVecLin) (by
    have h1 : (D.J x).det ≠ 0 := D.det_J_ne_zero x ((D.mem_Q x).mp hx)
    simpa [ContinuousLinearMap.det, LinearMap.det_toLin', ← Matrix.toLin'_apply'] using h1)

theorem hasStrict' (x : σ → ℂ) (hx : D.P x ∈ D.Q) : HasStrictFDerivAt D.P (D.dP x hx : (σ → ℂ) →L[ℂ] (σ → ℂ)) x :=
  (D.hasStrictFDerivAt_P x).congr_fderiv (by ext; rfl)

theorem covering : IsCoveringMapOn D.P D.Q := by
  refine D.isProperMap_P.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun z _ => D.fiber_finite z) fun x hx => ?_
  exact ⟨(D.hasStrict' x hx).toOpenPartialHomeomorph D.P, (D.hasStrict' x hx).mem_toOpenPartialHomeomorph_source, rfl⟩

/-- a continuous lift of `q` on `Ω` -/
def IsLift (Ω : Set ℂ) (q f : ℂ → σ → ℂ) : Prop := ContinuousOn f Ω ∧ ∀ u ∈ Ω, D.P (f u) = q u

theorem exists_lift {Ω : Set ℂ} (hc : Convex ℝ Ω) (ho : IsOpen Ω) {q : ℂ → σ → ℂ} (hq : ContinuousOn q Ω)
    (hQ : ∀ u ∈ Ω, q u ∈ D.Q) {u0 : ℂ} (hu : u0 ∈ Ω) {x0 : σ → ℂ} (hx : D.P x0 = q u0) :
    ∃ f, D.IsLift Ω q f ∧ f u0 = x0 := by
  haveI : ContractibleSpace Ω := hc.contractibleSpace ⟨u0, hu⟩
  haveI : LocallyPathConnectedSpace Ω := ho.locallyPathConnectedSpace
  have cov := D.covering.isCoveringMap_restrictPreimage
  let q' : C(Ω, D.Q) := ⟨fun u => ⟨q u, hQ u u.2⟩, (hq.restrict).subtype_mk _⟩
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts q' ⟨u0, hu⟩ ⟨x0, by rw [Set.mem_preimage, hx]; exact hQ u0 hu⟩ (Subtype.ext hx)
  classical
  refine ⟨fun u => if h : u ∈ Ω then (F ⟨u, h⟩).1 else 0, ⟨?_, ?_⟩, by simp [hu, hF0]⟩
  · rw [continuousOn_iff_continuous_restrict]
    refine (continuous_subtype_val.comp F.continuous).congr fun u => ?_
    simp
  · intro u hu
    simp only [hu, dite_true]
    exact congrArg Subtype.val (congrFun hF ⟨u, hu⟩)

theorem lift_unique {Ω : Set ℂ} (hc : IsPreconnected Ω) (hne : Ω.Nonempty) {q f g : ℂ → σ → ℂ} (hQ : ∀ u ∈ Ω, q u ∈ D.Q)
    (hf : D.IsLift Ω q f) (hg : D.IsLift Ω q g) : ∃ w, ∀ u ∈ Ω, g u = D.act w (f u) := by
  obtain ⟨u0, hu0⟩ := hne
  obtain ⟨w, hw⟩ := D.orbit ((hf.2 u0 hu0).trans (hg.2 u0 hu0).symm)
  refine ⟨w, fun u hu => ?_⟩
  have cov := D.covering.isCoveringMap_restrictPreimage
  have hcont : Continuous (D.act w) := (D.act w).continuous_of_finiteDimensional
  haveI : PreconnectedSpace Ω := isPreconnected_iff_preconnectedSpace.mp hc
  let g' : Ω → D.P ⁻¹' D.Q := fun u => ⟨g u, by rw [Set.mem_preimage, hg.2 u u.2]; exact hQ u u.2⟩
  let f' : Ω → D.P ⁻¹' D.Q := fun u => ⟨D.act w (f u), by rw [Set.mem_preimage, P_act, hf.2 u u.2]; exact hQ u u.2⟩
  have := cov.eq_of_comp_eq (g₁ := g') (g₂ := f') (hg.1.restrict.subtype_mk _) ((hcont.comp hf.1.restrict).subtype_mk _)
    (by funext u; exact Subtype.ext ((hg.2 u u.2).trans ((D.P_act w _).trans (hf.2 u u.2)).symm)) ⟨u0, hu0⟩ (Subtype.ext hw.symm)
  exact congrArg Subtype.val (congrFun this ⟨u, hu⟩)

theorem act_unique {q : ℂ → σ → ℂ} {u : ℂ} (hQ : q u ∈ D.Q) {x : σ → ℂ} (hx : D.P x = q u) {w w' : W}
    (h : D.act w x = D.act w' x) : w = w' := by
  have h1 : D.act (w'⁻¹ * w) x = x := by rw [act_mul, h, act_inv_act]
  have := (D.mem_Q x).mp (hx ▸ hQ) _ h1
  exact (inv_mul_eq_one.mp this).symm

theorem lift_differentiable {Ω : Set ℂ} (ho : IsOpen Ω) {q f : ℂ → σ → ℂ} (hQ : ∀ u ∈ Ω, q u ∈ D.Q)
    (hq : DifferentiableOn ℂ q Ω) (hf : D.IsLift Ω q f) : DifferentiableOn ℂ f Ω := by
  intro u hu
  have h1 : D.P (f u) ∈ D.Q := hf.2 u hu ▸ hQ u hu
  have hs := D.hasStrict' (f u) h1
  have hc : ContinuousAt f u := hf.1.continuousAt (ho.mem_nhds hu)
  have h2 : ∀ᶠ t in 𝓝 u, f t = hs.localInverse _ _ _ (q t) := by
    filter_upwards [hc.eventually hs.eventually_left_inverse, ho.mem_nhds hu] with t ht htΩ
    rw [← hf.2 t htΩ, ht]
  have h3 : DifferentiableAt ℂ (hs.localInverse _ _ _) (q u) := by
    rw [← hf.2 u hu]; exact hs.to_localInverse.hasFDerivAt.differentiableAt
  exact ((h3.comp u (hq.differentiableAt (ho.mem_nhds hu))).congr_of_eventuallyEq h2).differentiableWithinAt

theorem tube {z : σ → ℂ} {V : Set (σ → ℂ)} (hV : IsOpen V) (h : D.P ⁻¹' {z} ⊆ V) : ∃ N ∈ 𝓝 z, D.P ⁻¹' N ⊆ V := by
  refine ⟨(D.P '' Vᶜ)ᶜ, (D.isProperMap_P.isClosedMap _ hV.isClosed_compl).isOpen_compl.mem_nhds ?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩; exact hx (h rfl)
  · intro x hx; by_contra hc; exact hx ⟨x, hc, rfl⟩

/-- a lift on a convex set has a limit at each boundary point -/
theorem lift_limit {Ω : Set ℂ} (hc : Convex ℝ Ω) {q f : ℂ → σ → ℂ} {u0 : ℂ} (hq : ContinuousAt q u0)
    (hu : u0 ∈ closure Ω) (hf : D.IsLift Ω q f) : ∃ y, D.P y = q u0 ∧ Tendsto f (𝓝[Ω] u0) (𝓝 y) := by
  classical
  obtain ⟨U, hU, hdis⟩ := (D.fiber_finite (q u0)).t2_separation
  have key : ∀ V : Set (σ → ℂ), IsOpen V → D.P ⁻¹' {q u0} ⊆ V → ∃ ρ > 0, ∀ t ∈ Metric.ball u0 ρ ∩ Ω, f t ∈ V := by
    intro V hV h
    obtain ⟨N, hN, hNV⟩ := D.tube hV h
    obtain ⟨ρ, hρ, hb⟩ := Metric.mem_nhds_iff.mp (hq hN)
    exact ⟨ρ, hρ, fun t ht => hNV (by rw [Set.mem_preimage, hf.2 t ht.2]; exact hb ht.1)⟩
  obtain ⟨ρ, hρ, h1⟩ := key (⋃ y ∈ D.P ⁻¹' {q u0}, U y) (isOpen_biUnion fun y _ => (hU y).2)
    (fun y hy => Set.mem_biUnion hy (hU y).1)
  obtain ⟨t0, ht0Ω, ht0⟩ := Metric.mem_closure_iff.mp hu ρ hρ
  have ht0' : t0 ∈ Metric.ball u0 ρ ∩ Ω := ⟨by rwa [Metric.mem_ball, dist_comm], ht0Ω⟩
  obtain ⟨y, hy, hty⟩ := Set.mem_iUnion₂.mp (h1 t0 ht0')
  let V' := ⋃ y' ∈ (D.P ⁻¹' {q u0}) \ {y}, U y'
  have hV' : IsOpen V' := isOpen_biUnion fun y _ => (hU y).2
  have hd : Disjoint (U y) V' := by
    rw [Set.disjoint_iUnion₂_right]
    intro y' hy'
    exact hdis hy hy'.1 (Ne.symm hy'.2)
  have hsub : ∀ t ∈ Metric.ball u0 ρ ∩ Ω, f t ∈ U y := by
    have hpre : IsPreconnected (f '' (Metric.ball u0 ρ ∩ Ω)) :=
      (((convex_ball u0 ρ).inter hc).isPreconnected).image f (hf.1.mono Set.inter_subset_right)
    have := hpre.subset_left_of_subset_union (hU y).2 hV' hd (by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨y', hy', hty'⟩ := Set.mem_iUnion₂.mp (h1 t ht)
      by_cases h : y' = y
      · left; rwa [← h]
      · right; exact Set.mem_biUnion (show y' ∈ (D.P ⁻¹' {q u0}) \ {y} from ⟨hy', h⟩) hty') ⟨f t0, Set.mem_inter (Set.mem_image_of_mem f ht0') hty⟩
    exact fun t ht => this ⟨t, ht, rfl⟩
  refine ⟨y, hy, fun N hN => ?_⟩
  obtain ⟨N', hN'N, hN'o, hyN'⟩ := mem_nhds_iff.mp hN
  obtain ⟨ρ', hρ', h2⟩ := key (N' ∪ V') (hN'o.union hV') (fun y' hy' => by
    by_cases h : y' = y
    · left; rwa [h]
    · right; exact Set.mem_biUnion (show y' ∈ (D.P ⁻¹' {q u0}) \ {y} from ⟨hy', h⟩) (hU y').1)
  rw [mem_map]
  refine mem_nhdsWithin.mpr ⟨Metric.ball u0 (min ρ ρ'), Metric.isOpen_ball, Metric.mem_ball_self (lt_min hρ hρ'), fun t ht => hN'N ?_⟩
  have ht1 : t ∈ Metric.ball u0 ρ ∩ Ω := ⟨Metric.ball_subset_ball (min_le_left _ _) ht.1, ht.2⟩
  have ht2 : t ∈ Metric.ball u0 ρ' ∩ Ω := ⟨Metric.ball_subset_ball (min_le_right _ _) ht.1, ht.2⟩
  exact (h2 t ht2).resolve_right fun h => Set.disjoint_left.mp hd (hsub t ht1) h

noncomputable def ze : ℂ := Complex.exp (2 * Real.pi * Complex.I / D.h)

theorem h_pos : 0 < D.h := by have := D.h_ge; omega

theorem ze_pow : D.ze ^ D.h = 1 := (Complex.isPrimitiveRoot_exp D.h D.h_pos.ne').pow_eq_one

theorem ze_ne : D.ze ≠ 0 := Complex.exp_ne_zero _

theorem ze_norm : ‖D.ze‖ = 1 := by
  have := D.ze_pow
  exact (isOfFinOrder_iff_pow_eq_one.mpr ⟨D.h, D.h_pos, this⟩).norm_eq_one

theorem sc_mul (a b : ℂ) (z : σ → ℂ) : D.sc (a * b) z = D.sc a (D.sc b z) := by
  funext k; simp [sc, mul_pow, mul_assoc]

theorem sc_add (a : ℂ) (z z' : σ → ℂ) : D.sc a (z + z') = D.sc a z + D.sc a z' := by
  funext k; simp [sc, mul_add]

theorem sc_e (a : ℂ) : D.sc a (-D.e) = (-a ^ D.h) • D.e := by
  have := D.sc_line a 0 (-1)
  rw [show D.sc a 0 = 0 from funext fun k => by simp [sc], zero_add, zero_add, neg_one_smul] at this
  rw [this]; simp

/-- the chart at infinity -/
theorem infty (z : σ → ℂ) : ∃ (v1 : σ → ℂ) (R : ℝ) (F : ℂ → σ → ℂ), 0 < R ∧ v1 ≠ 0 ∧ D.P v1 = -D.e ∧
    D.act D.c v1 = D.ze • v1 ∧
    (∀ x, D.act D.c x = D.ze • x → ∃ a : ℂ, x = a • v1) ∧
    ContinuousOn F {t | R < ‖t‖} ∧
    (∀ t, R < ‖t‖ → D.P (F t) = z + (-t ^ D.h) • D.e ∧ F (D.ze * t) = D.act D.c (F t)) ∧
    Tendsto (fun t => t⁻¹ • F t) (Bornology.cobounded ℂ) (𝓝 v1) := by
  obtain ⟨v1, hP, hc, hreg, hne, hmul⟩ := D.exists_v1
  have hQ : D.P v1 ∈ D.Q := (D.mem_Q v1).mpr hreg
  have hs := D.hasStrict' v1 hQ
  let ψ := hs.toOpenPartialHomeomorph D.P
  have hψs : v1 ∈ ψ.source := hs.mem_toOpenPartialHomeomorph_source
  have hψ : ∀ x, ψ x = D.P x := fun _ => rfl
  let N : Set (σ → ℂ) := {x | x ∈ ψ.source ∧ D.ze • D.act D.c⁻¹ x ∈ ψ.source}
  have hcont : Continuous (fun x => D.ze • D.act D.c⁻¹ x) := ((D.act D.c⁻¹).continuous_of_finiteDimensional).const_smul D.ze
  have hNo : IsOpen N := ψ.open_source.inter (ψ.open_source.preimage hcont)
  have hvN : v1 ∈ N := by
    refine ⟨hψs, ?_⟩
    have : D.ze • D.act D.c⁻¹ v1 = v1 := by
      rw [← map_smul, show D.ze • v1 = D.act D.c v1 from hc.symm, act_inv_act]
    simpa only [this] using hψs
  let T : Set (σ → ℂ) := ψ.target ∩ ψ.symm ⁻¹' N
  have hTo : IsOpen T := ψ.isOpen_inter_preimage_symm hNo
  have hvT : -D.e ∈ T := by
    rw [← hP]
    refine ⟨ψ.map_source hψs, ?_⟩
    rw [Set.mem_preimage, ← hψ, ψ.left_inv hψs]; exact hvN
  let k : ℂ → σ → ℂ := fun t => -D.e + D.sc t⁻¹ z
  have hk : Tendsto k (Bornology.cobounded ℂ) (𝓝 (-D.e)) := by
    have h1 : Tendsto (fun t : ℂ => -D.e + D.sc t z) (𝓝 0) (𝓝 (-D.e)) := by
      have : Continuous (fun t : ℂ => -D.e + D.sc t z) := by unfold sc; fun_prop
      have h2 := this.tendsto 0
      rwa [show D.sc 0 z = 0 from funext fun k => by have := D.d_ge k; simp [sc]; omega, add_zero] at h2
    exact h1.comp tendsto_inv₀_cobounded
  have hev : ∀ᶠ t in Bornology.cobounded ℂ, k t ∈ T := hk (hTo.mem_nhds hvT)
  rw [← comap_norm_atTop, eventually_comap] at hev
  obtain ⟨R0, hR0⟩ := (hev.and (eventually_ge_atTop 0)).exists_forall_of_atTop
  have hkT : ∀ t : ℂ, R0 + 1 < ‖t‖ → k t ∈ T := fun t ht => (hR0 ‖t‖ (by linarith)).1 t rfl
  have hR00 := (hR0 R0 le_rfl).2
  have hnz : ∀ t : ℂ, R0 + 1 < ‖t‖ → t ≠ 0 := fun t ht h => by rw [h, norm_zero] at ht; linarith
  refine ⟨v1, R0 + 1, fun t => t • ψ.symm (k t), by linarith, hne, hP, hc, hmul, ?_, ?_, ?_⟩
  · refine continuousOn_id.smul (ψ.continuousOn_symm.comp ?_ fun t ht => (hkT t ht).1)
    have : ContinuousOn (fun t : ℂ => t⁻¹) {t | R0 + 1 < ‖t‖} := continuousOn_inv₀.mono fun t ht => hnz t ht
    have h2 : Continuous (fun t : ℂ => -D.e + D.sc t z) := by unfold sc; fun_prop
    exact h2.comp_continuousOn this
  · intro t ht
    have ht0 := hnz t ht
    have h1 : D.P (ψ.symm (k t)) = k t := ψ.right_inv (hkT t ht).1
    constructor
    · rw [P_smul, h1, sc_add, ← sc_mul, mul_inv_cancel₀ ht0, sc_e, add_comm]
      congr 1; funext j; simp [sc]
    · show (D.ze * t) • ψ.symm (k (D.ze * t)) = D.act D.c (t • ψ.symm (k t))
      have hzt : R0 + 1 < ‖D.ze * t‖ := by rw [norm_mul, D.ze_norm, one_mul]; exact ht
      have h2 : D.P (ψ.symm (k (D.ze * t))) = k (D.ze * t) := ψ.right_inv (hkT _ hzt).1
      have h3 : D.ze • D.act D.c⁻¹ (ψ.symm (k (D.ze * t))) ∈ ψ.source := (hkT _ hzt).2.2
      have h4 : D.P (D.ze • D.act D.c⁻¹ (ψ.symm (k (D.ze * t)))) = k t := by
        rw [P_smul, P_act, h2, sc_add, ← sc_mul, sc_e, D.ze_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ D.ze_ne, one_mul, neg_one_smul]
      have h5 : ψ.symm (k t) = D.ze • D.act D.c⁻¹ (ψ.symm (k (D.ze * t))) := by rw [← h4, ← hψ, ψ.left_inv h3]
      rw [h5, map_smul, map_smul, D.act_act_inv, smul_smul, mul_comm t]
  · have h1 : Tendsto (fun t => ψ.symm (k t)) (Bornology.cobounded ℂ) (𝓝 v1) := by
      have h2 := (ψ.continuousAt_symm hvT.1).tendsto
      rw [show ψ.symm (-D.e) = v1 by rw [← hP, ← hψ, ψ.left_inv hψs]] at h2
      exact h2.comp hk
    refine h1.congr' ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with t ht
    have ht : t ≠ 0 := fun h => by rw [h, norm_zero] at ht; linarith
    rw [smul_smul, inv_mul_cancel₀ ht, one_smul]

end CDat

end

section

namespace CDat

open Rp

variable {W : Type} [Group W] [Fintype W] (D : CDat σ W)

theorem IsLift.mono {D : CDat σ W} {Ω Ω' : Set ℂ} {q f : ℂ → σ → ℂ} (h : D.IsLift Ω q f) (hs : Ω' ⊆ Ω) : D.IsLift Ω' q f :=
  ⟨h.1.mono hs, fun u hu => h.2 u (hs hu)⟩

theorem IsLift.act {D : CDat σ W} {Ω : Set ℂ} {q f : ℂ → σ → ℂ} (h : D.IsLift Ω q f) (w : W) : D.IsLift Ω q (fun u => D.act w (f u)) :=
  ⟨((D.act w).continuous_of_finiteDimensional).comp_continuousOn h.1, fun u hu => by rw [P_act]; exact h.2 u hu⟩

def Ml (q la mu : ℂ → σ → ℂ) (R a b : ℝ) (w : W) : Prop :=
  ∃ f, D.IsLift (strip a b) q f ∧ (∀ u ∈ strip a b, u.re < -R → f u = la u) ∧ (∀ u ∈ strip a b, R < u.re → f u = D.act w (mu u))

structure Ends (q la mu : ℂ → σ → ℂ) (R : ℝ) (S : Finset ℂ) : Prop where
  hR : 0 < R
  hq : Continuous q
  hS : ∀ u, q u ∈ D.Q ↔ u ∉ S
  box : ∀ u ∈ S, |u.re| < R ∧ |u.im| < R
  inj : ∀ u ∈ S, ∀ u' ∈ S, u.im = u'.im → u = u'
  la : D.IsLift {u | u.re < -R} q la
  mu : D.IsLift {u | R < u.re} q mu

variable {D} {q la mu : ℂ → σ → ℂ} {R : ℝ} {S : Finset ℂ} (E : D.Ends q la mu R S)

include E

theorem Ends.Q_left {u : ℂ} (h : u.re < -R) : q u ∈ D.Q := (E.hS u).mpr fun hu => by
  have := (abs_lt.mp (E.box u hu).1).1; linarith

theorem Ends.Q_right {u : ℂ} (h : R < u.re) : q u ∈ D.Q := (E.hS u).mpr fun hu => by
  have := (abs_lt.mp (E.box u hu).1).2; linarith

theorem Ends.ex {a b : ℝ} (hab : a < b) (hn : ∀ u ∈ S, ¬ (a < u.im ∧ u.im < b)) : ∃ w, D.Ml q la mu R a b w := by
  have hR := E.hR
  have hQ : ∀ u ∈ strip a b, q u ∈ D.Q := fun u hu => (E.hS u).mpr fun h => hn u h hu
  let u0 : ℂ := ⟨-R - 1, (a + b) / 2⟩
  have hu0 : u0 ∈ strip a b := ⟨by change a < (a + b) / 2; linarith, by change (a + b) / 2 < b; linarith⟩
  have hu0' : u0.re < -R := by change -R - 1 < -R; linarith
  obtain ⟨f, hf, hf0⟩ := D.exists_lift (strip_convex a b) (strip_open a b) E.hq.continuousOn hQ hu0 (E.la.2 u0 hu0')
  obtain ⟨w1, h1⟩ := D.lift_unique (Ω := strip a b ∩ {u | u.re < -R}) ((strip_convex a b).inter (left_convex _)).isPreconnected ⟨u0, hu0, hu0'⟩
    (fun u hu => hQ u hu.1) (hf.mono Set.inter_subset_left) (E.la.mono Set.inter_subset_right)
  have hw1 : w1 = 1 := by
    refine D.act_unique (hQ u0 hu0) (hf.2 u0 hu0) ?_
    rw [← h1 u0 ⟨hu0, hu0'⟩, act_one, hf0]
  let u1 : ℂ := ⟨R + 1, (a + b) / 2⟩
  have hu1 : u1 ∈ strip a b := ⟨by change a < (a + b) / 2; linarith, by change (a + b) / 2 < b; linarith⟩
  have hu1' : R < u1.re := by change R < R + 1; linarith
  obtain ⟨w2, h2⟩ := D.lift_unique (Ω := strip a b ∩ {u | R < u.re}) ((strip_convex a b).inter (right_convex _)).isPreconnected ⟨u1, hu1, hu1'⟩
    (fun u hu => hQ u hu.1) (E.mu.mono Set.inter_subset_right) (hf.mono Set.inter_subset_left)
  refine ⟨w2, f, hf, fun u hu hu' => ?_, fun u hu hu' => h2 u ⟨hu, hu'⟩⟩
  have := h1 u ⟨hu, hu'⟩
  rw [hw1, act_one] at this; exact this.symm

theorem Ends.uniq {a b : ℝ} (hab : a < b) (hn : ∀ u ∈ S, ¬ (a < u.im ∧ u.im < b)) {w w' : W}
    (h : D.Ml q la mu R a b w) (h' : D.Ml q la mu R a b w') : w = w' := by
  have hR := E.hR
  have hQ : ∀ u ∈ strip a b, q u ∈ D.Q := fun u hu => (E.hS u).mpr fun h => hn u h hu
  obtain ⟨f, hf, hl, hr⟩ := h
  obtain ⟨f', hf', hl', hr'⟩ := h'
  let u0 : ℂ := ⟨-R - 1, (a + b) / 2⟩
  have hu0 : u0 ∈ strip a b := ⟨by change a < (a + b) / 2; linarith, by change (a + b) / 2 < b; linarith⟩
  have hu0' : u0.re < -R := by change -R - 1 < -R; linarith
  let u1 : ℂ := ⟨R + 1, (a + b) / 2⟩
  have hu1 : u1 ∈ strip a b := ⟨by change a < (a + b) / 2; linarith, by change (a + b) / 2 < b; linarith⟩
  have hu1' : R < u1.re := by change R < R + 1; linarith
  obtain ⟨w1, h1⟩ := D.lift_unique (strip_convex a b).isPreconnected ⟨u0, hu0⟩ hQ hf hf'
  have hw1 : w1 = 1 := by
    refine D.act_unique (hQ u0 hu0) (hf.2 u0 hu0) ?_
    rw [← h1 u0 hu0, act_one, hl u0 hu0 hu0', hl' u0 hu0 hu0']
  have h2 := h1 u1 hu1
  rw [hw1, act_one, hr u1 hu1 hu1', hr' u1 hu1 hu1'] at h2
  exact (D.act_unique (hQ u1 hu1) (E.mu.2 u1 hu1') h2).symm

omit E in
theorem Ml.mono {a b a' b' : ℝ} {w : W} (h : D.Ml q la mu R a b w) (h1 : a ≤ a') (h2 : b' ≤ b) : D.Ml q la mu R a' b' w := by
  have hs : strip a' b' ⊆ strip a b := fun u hu => ⟨h1.trans_lt hu.1, hu.2.trans_le h2⟩
  obtain ⟨f, hf, hl, hr⟩ := h
  exact ⟨f, hf.mono hs, fun u hu => hl u (hs hu), fun u hu => hr u (hs hu)⟩

theorem Ends.jump {a b : ℝ} {u0 : ℂ} (h0 : u0 ∈ S) (ha : a < u0.im) (hb : u0.im < b)
    (hn1 : ∀ u ∈ S, ¬ (a < u.im ∧ u.im < u0.im)) (hn2 : ∀ u ∈ S, ¬ (u0.im < u.im ∧ u.im < b)) {w w' : W}
    (h : D.Ml q la mu R a u0.im w) (h' : D.Ml q la mu R u0.im b w') : ∃ y, D.P y = q u0 ∧ D.act (w' * w⁻¹) y = y := by
  have hR := E.hR
  have hbox := (abs_lt.mp (E.box u0 h0).1)
  have honly : ∀ u ∈ strip a b, u ∈ S → u = u0 := by
    intro u hu hS
    refine E.inj u hS u0 h0 ?_
    rcases lt_trichotomy u.im u0.im with h | h | h
    · exact absurd ⟨hu.1, h⟩ (hn1 u hS)
    · exact h
    · exact absurd ⟨h, hu.2⟩ (hn2 u hS)
  let L : Set ℂ := strip a b ∩ {u | u.re < u0.re}
  let G : Set ℂ := strip a b ∩ {u | u0.re < u.re}
  have hLc : Convex ℝ L := (strip_convex a b).inter (left_convex _)
  have hGc : Convex ℝ G := (strip_convex a b).inter (right_convex _)
  have hLo : IsOpen L := (strip_open a b).inter (left_open _)
  have hGo : IsOpen G := (strip_open a b).inter (right_open _)
  have hLQ : ∀ u ∈ L, q u ∈ D.Q := fun u hu => (E.hS u).mpr fun h => by
    have := hu.2; rw [honly u hu.1 h] at this; exact lt_irrefl u0.re this
  have hGQ : ∀ u ∈ G, q u ∈ D.Q := fun u hu => (E.hS u).mpr fun h => by
    have := hu.2; rw [honly u hu.1 h] at this; exact lt_irrefl u0.re this
  have hsub1 : strip a u0.im ⊆ strip a b := fun u hu => ⟨hu.1, hu.2.trans hb⟩
  have hsub2 : strip u0.im b ⊆ strip a b := fun u hu => ⟨ha.trans hu.1, hu.2⟩
  obtain ⟨f, hf, hl, hr⟩ := h
  obtain ⟨f', hf', hl', hr'⟩ := h'
  -- base points
  obtain ⟨m1, hm1, hm1'⟩ := exists_between ha
  obtain ⟨m2, hm2, hm2'⟩ := exists_between hb
  -- left lift
  let a0 : ℂ := ⟨-R - 1, m1⟩
  let a1 : ℂ := ⟨-R - 1, m2⟩
  have ha0 : a0 ∈ strip a u0.im := ⟨hm1, hm1'⟩
  have ha1 : a1 ∈ strip u0.im b := ⟨hm2, hm2'⟩
  have ha0' : a0.re < -R := by change -R - 1 < -R; linarith
  have ha1' : a1.re < -R := by change -R - 1 < -R; linarith
  have ha0L : a0 ∈ L := ⟨hsub1 ha0, by change -R - 1 < u0.re; linarith⟩
  have ha1L : a1 ∈ L := ⟨hsub2 ha1, by change -R - 1 < u0.re; linarith⟩
  obtain ⟨g, hg, hg0⟩ := D.exists_lift hLc hLo E.hq.continuousOn hLQ ha0L (E.la.2 a0 ha0')
  have hgl : ∀ u ∈ strip a b, u.re < -R → g u = la u := by
    obtain ⟨w1, h1⟩ := D.lift_unique (Ω := strip a b ∩ {u | u.re < -R}) ((strip_convex a b).inter (left_convex _)).isPreconnected ⟨a0, hsub1 ha0, ha0'⟩
      (fun u hu => E.Q_left hu.2) (E.la.mono Set.inter_subset_right) (hg.mono fun u hu => ⟨hu.1, by have := hu.2; change u.re < -R at this; change u.re < u0.re; linarith⟩)
    have hw1 : w1 = 1 := by
      refine D.act_unique (E.Q_left ha0') (E.la.2 a0 ha0') ?_
      rw [← h1 a0 ⟨hsub1 ha0, ha0'⟩, act_one, hg0]
    intro u hu hu'
    rw [h1 u ⟨hu, hu'⟩, hw1, act_one]
  have hgf : ∀ u ∈ strip a u0.im ∩ {u | u.re < u0.re}, f u = g u := by
    obtain ⟨w1, h1⟩ := D.lift_unique (Ω := strip a u0.im ∩ {u | u.re < u0.re}) ((strip_convex _ _).inter (left_convex _)).isPreconnected ⟨a0, ha0, ha0L.2⟩
      (fun u hu => hLQ u ⟨hsub1 hu.1, hu.2⟩) (hg.mono fun u hu => ⟨hsub1 hu.1, hu.2⟩) (hf.mono Set.inter_subset_left)
    have hw1 : w1 = 1 := by
      refine D.act_unique (hLQ a0 ha0L) (hg.2 a0 ha0L) ?_
      rw [← h1 a0 ⟨ha0, ha0L.2⟩, act_one, hg0, hl a0 ha0 ha0']
    intro u hu; rw [h1 u hu, hw1, act_one]
  have hgf' : ∀ u ∈ strip u0.im b ∩ {u | u.re < u0.re}, f' u = g u := by
    obtain ⟨w1, h1⟩ := D.lift_unique (Ω := strip u0.im b ∩ {u | u.re < u0.re}) ((strip_convex _ _).inter (left_convex _)).isPreconnected ⟨a1, ha1, ha1L.2⟩
      (fun u hu => hLQ u ⟨hsub2 hu.1, hu.2⟩) (hg.mono fun u hu => ⟨hsub2 hu.1, hu.2⟩) (hf'.mono Set.inter_subset_left)
    have hw1 : w1 = 1 := by
      refine D.act_unique (hLQ a1 ha1L) (hg.2 a1 ha1L) ?_
      rw [← h1 a1 ⟨ha1, ha1L.2⟩, act_one, hgl a1 (hsub2 ha1) ha1', hl' a1 ha1 ha1']
    intro u hu; rw [h1 u hu, hw1, act_one]
  -- right lift
  let b0 : ℂ := ⟨R + 1, m1⟩
  let b1 : ℂ := ⟨R + 1, m2⟩
  have hb0 : b0 ∈ strip a u0.im := ⟨hm1, hm1'⟩
  have hb1 : b1 ∈ strip u0.im b := ⟨hm2, hm2'⟩
  have hb0' : R < b0.re := by change R < R + 1; linarith
  have hb1' : R < b1.re := by change R < R + 1; linarith
  have hb0G : b0 ∈ G := ⟨hsub1 hb0, by change u0.re < R + 1; linarith⟩
  have hb1G : b1 ∈ G := ⟨hsub2 hb1, by change u0.re < R + 1; linarith⟩
  obtain ⟨k, hk, hk0⟩ := D.exists_lift hGc hGo E.hq.continuousOn hGQ hb0G (E.mu.2 b0 hb0')
  have hkr : ∀ u ∈ strip a b, R < u.re → k u = mu u := by
    obtain ⟨w1, h1⟩ := D.lift_unique (Ω := strip a b ∩ {u | R < u.re}) ((strip_convex a b).inter (right_convex _)).isPreconnected ⟨b0, hsub1 hb0, hb0'⟩
      (fun u hu => E.Q_right hu.2) (E.mu.mono Set.inter_subset_right) (hk.mono fun u hu => ⟨hu.1, by have := hu.2; change R < u.re at this; change u0.re < u.re; linarith⟩)
    have hw1 : w1 = 1 := by
      refine D.act_unique (E.Q_right hb0') (E.mu.2 b0 hb0') ?_
      rw [← h1 b0 ⟨hsub1 hb0, hb0'⟩, act_one, hk0]
    intro u hu hu'
    rw [h1 u ⟨hu, hu'⟩, hw1, act_one]
  have hkf : ∀ u ∈ strip a u0.im ∩ {u | u0.re < u.re}, f u = D.act w (k u) := by
    obtain ⟨w1, h1⟩ := D.lift_unique (Ω := strip a u0.im ∩ {u | u0.re < u.re}) ((strip_convex _ _).inter (right_convex _)).isPreconnected ⟨b0, hb0, hb0G.2⟩
      (fun u hu => hGQ u ⟨hsub1 hu.1, hu.2⟩) (hk.mono fun u hu => ⟨hsub1 hu.1, hu.2⟩) (hf.mono Set.inter_subset_left)
    have hw1 : w1 = w := by
      refine D.act_unique (hGQ b0 hb0G) (hk.2 b0 hb0G) ?_
      rw [← h1 b0 ⟨hb0, hb0G.2⟩, hr b0 hb0 hb0', hk0]
    intro u hu; rw [h1 u hu, hw1]
  have hkf' : ∀ u ∈ strip u0.im b ∩ {u | u0.re < u.re}, f' u = D.act w' (k u) := by
    obtain ⟨w1, h1⟩ := D.lift_unique (Ω := strip u0.im b ∩ {u | u0.re < u.re}) ((strip_convex _ _).inter (right_convex _)).isPreconnected ⟨b1, hb1, hb1G.2⟩
      (fun u hu => hGQ u ⟨hsub2 hu.1, hu.2⟩) (hk.mono fun u hu => ⟨hsub2 hu.1, hu.2⟩) (hf'.mono Set.inter_subset_left)
    have hw1 : w1 = w' := by
      refine D.act_unique (hGQ b1 hb1G) (hk.2 b1 hb1G) ?_
      rw [← h1 b1 ⟨hb1, hb1G.2⟩, hr' b1 hb1 hb1', hkr b1 (hsub2 hb1) hb1']
    intro u hu; rw [h1 u hu, hw1]
  -- corner closures
  have corner : ∀ (s1 s2 : ℝ), s1 ≠ 0 → s2 ≠ 0 → Tendsto (fun e : ℝ => u0 + ((e * s1 : ℝ) + (e * s2 : ℝ) * Complex.I)) (𝓝[>] 0) (𝓝 u0) := by
    intro s1 s2 _ _
    have : Continuous (fun e : ℝ => u0 + ((e * s1 : ℝ) + (e * s2 : ℝ) * Complex.I)) := by fun_prop
    have h := this.tendsto 0
    simp only [zero_mul, Complex.ofReal_zero, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have small : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ e < u0.im - a ∧ e < b - u0.im := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr ha)), mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hb))] with e h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have tw : ∀ (s1 s2 : ℝ) (A : Set ℂ), s1 ≠ 0 → s2 ≠ 0 → (∀ᶠ e : ℝ in 𝓝[>] 0, u0 + ((e * s1 : ℝ) + (e * s2 : ℝ) * Complex.I) ∈ A) →
      Tendsto (fun e : ℝ => u0 + ((e * s1 : ℝ) + (e * s2 : ℝ) * Complex.I)) (𝓝[>] 0) (𝓝[A] u0) := fun s1 s2 A h1 h2 h =>
    tendsto_nhdsWithin_iff.mpr ⟨corner s1 s2 h1 h2, h⟩
  have cl : ∀ {A : Set ℂ} {g : ℝ → ℂ}, Tendsto g (𝓝[>] 0) (𝓝[A] u0) → u0 ∈ closure A := fun {A g} h =>
    mem_closure_iff_nhdsWithin_neBot.mpr (h.neBot)
  have t1 := tw (-1) (-1) (strip a u0.im ∩ {u | u.re < u0.re}) (by norm_num) (by norm_num) (by
    filter_upwards [small] with e he
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp <;> linarith [he.1, he.2.1, he.2.2])
  have t2 := tw (-1) 1 (strip u0.im b ∩ {u | u.re < u0.re}) (by norm_num) (by norm_num) (by
    filter_upwards [small] with e he
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp <;> linarith [he.1, he.2.1, he.2.2])
  have t3 := tw 1 (-1) (strip a u0.im ∩ {u | u0.re < u.re}) (by norm_num) (by norm_num) (by
    filter_upwards [small] with e he
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp <;> linarith [he.1, he.2.1, he.2.2])
  have t4 := tw 1 1 (strip u0.im b ∩ {u | u0.re < u.re}) (by norm_num) (by norm_num) (by
    filter_upwards [small] with e he
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp <;> linarith [he.1, he.2.1, he.2.2])
  have mo : ∀ {A B : Set ℂ} {g : ℝ → ℂ}, Tendsto g (𝓝[>] 0) (𝓝[A] u0) → A ⊆ B → Tendsto g (𝓝[>] 0) (𝓝[B] u0) := fun h hs =>
    h.mono_right (nhdsWithin_mono _ hs)
  have aL1 : strip a u0.im ∩ {u | u.re < u0.re} ⊆ L := fun u hu => ⟨hsub1 hu.1, hu.2⟩
  have aL2 : strip u0.im b ∩ {u | u.re < u0.re} ⊆ L := fun u hu => ⟨hsub2 hu.1, hu.2⟩
  have aG1 : strip a u0.im ∩ {u | u0.re < u.re} ⊆ G := fun u hu => ⟨hsub1 hu.1, hu.2⟩
  have aG2 : strip u0.im b ∩ {u | u0.re < u.re} ⊆ G := fun u hu => ⟨hsub2 hu.1, hu.2⟩
  obtain ⟨yg, hyg, tg⟩ := D.lift_limit hLc E.hq.continuousAt (cl (mo t1 aL1)) hg
  obtain ⟨yk, hyk, tk⟩ := D.lift_limit hGc E.hq.continuousAt (cl (mo t3 aG1)) hk
  obtain ⟨yf, hyf, tf⟩ := D.lift_limit (strip_convex a u0.im) E.hq.continuousAt (cl (mo t1 Set.inter_subset_left)) hf
  obtain ⟨yf', hyf', tf'⟩ := D.lift_limit (strip_convex u0.im b) E.hq.continuousAt (cl (mo t2 Set.inter_subset_left)) hf'
  have ev : ∀ {A : Set ℂ} {g : ℝ → ℂ}, Tendsto g (𝓝[>] 0) (𝓝[A] u0) → ∀ᶠ e in 𝓝[>] 0, g e ∈ A := fun h => (tendsto_nhdsWithin_iff.mp h).2
  have e1 : yf = yg := tendsto_nhds_unique (tf.comp (mo t1 Set.inter_subset_left))
    ((tg.comp (mo t1 aL1)).congr' (by filter_upwards [ev t1] with e he using (hgf _ he).symm))
  have e2 : yf' = yg := tendsto_nhds_unique (tf'.comp (mo t2 Set.inter_subset_left))
    ((tg.comp (mo t2 aL2)).congr' (by filter_upwards [ev t2] with e he using (hgf' _ he).symm))
  have ca : ∀ w, Tendsto (D.act w) (𝓝 yk) (𝓝 (D.act w yk)) := fun w => ((D.act w).continuous_of_finiteDimensional).tendsto _
  have e3 : yf = D.act w yk := tendsto_nhds_unique (tf.comp (mo t3 Set.inter_subset_left))
    (((ca w).comp (tk.comp (mo t3 aG1))).congr' (by filter_upwards [ev t3] with e he using (hkf _ he).symm))
  have e4 : yf' = D.act w' yk := tendsto_nhds_unique (tf'.comp (mo t4 Set.inter_subset_left))
    (((ca w').comp (tk.comp (mo t4 aG2))).congr' (by filter_upwards [ev t4] with e he using (hkf' _ he).symm))
  refine ⟨yg, hyg, ?_⟩
  rw [act_mul, ← e1, e3, act_inv_act, ← e4, e2, ← e1, e3]

end CDat

end

section

namespace CDat

open Rp

variable {W : Type} [Group W] [Fintype W] (D : CDat σ W)

variable {D} {q la mu : ℂ → σ → ℂ} {R : ℝ} {S : Finset ℂ}

theorem Ends.count (E : D.Ends q la mu R S) {c0 : W} (hbot : D.Ml q la mu R (-R - 1) (-R) c0) : ∀ n : ℕ, ∀ (a b : ℝ) (w : W), -R - 1 ≤ a → a < b →
    (∀ u ∈ S, ¬ (a < u.im ∧ u.im < b)) → (S.filter fun u => u.im ≤ a).card = n → D.Ml q la mu R a b w →
    Fintype.card σ ≤ finrank ℂ (D.fixS (w * c0⁻¹)) + ∑ u ∈ S.filter (fun u => u.im ≤ a), D.rk (q u) := by
  intro n
  have hR := E.hR
  induction n with
  | zero =>
    intro a b w ha hab hn hcard hw
    have hT : ∀ u ∈ S, ¬ u.im ≤ a := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard; exact fun u hu => hcard hu
    have hn' : ∀ u ∈ S, ¬ (-R - 1 < u.im ∧ u.im < b) := fun u hu h => hn u hu ⟨not_le.mp (hT u hu), h.2⟩
    have hb : -R - 1 < b := by linarith
    obtain ⟨w2, h2⟩ := E.ex hb hn'
    have e1 := E.uniq hab hn hw (h2.mono ha le_rfl)
    have hm : -R - 1 < min b (-R) := lt_min hb (by linarith)
    have e2 := E.uniq hm (fun u hu h => hn' u hu ⟨h.1, h.2.trans_le (min_le_left _ _)⟩) (h2.mono le_rfl (min_le_left _ _)) (hbot.mono le_rfl (min_le_right _ _))
    have : D.fixS (w * c0⁻¹) = ⊤ := by
      rw [e1, e2, mul_inv_cancel, eq_top_iff]; intro x _; rw [mem_fixS, act_one]
    rw [this, finrank_top, finrank_fintype_fun_eq_card]; omega
  | succ n ih =>
    intro a b w ha hab hn hcard hw
    set T := S.filter fun u => u.im ≤ a with hTdef
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u0, hu0, hmax⟩ := T.exists_max_image (fun u => u.im) hTne
    obtain ⟨hu0S, hu0a⟩ := Finset.mem_filter.mp hu0
    have hbox := abs_lt.mp (E.box u0 hu0S).2
    let A : Finset ℝ := insert (-R - 1) ((T.erase u0).image fun u => u.im)
    have hAne : A.Nonempty := Finset.insert_nonempty _ _
    let a' := A.max' hAne
    have ha' : -R - 1 ≤ a' := A.le_max' _ (Finset.mem_insert_self _ _)
    have hlt : a' < u0.im := by
      rw [Finset.max'_lt_iff]
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · linarith
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨hne, huT⟩ := Finset.mem_erase.mp hu
        exact lt_of_le_of_ne (hmax u huT) fun h => hne (E.inj u (Finset.mem_filter.mp huT).1 u0 hu0S h)
    have hin : ∀ u ∈ S, u.im < u0.im → u ∈ T.erase u0 := fun u hu h =>
      Finset.mem_erase.mpr ⟨fun h' => by rw [h'] at h; exact lt_irrefl _ h, Finset.mem_filter.mpr ⟨hu, h.le.trans hu0a⟩⟩
    have hle : ∀ u ∈ T.erase u0, u.im ≤ a' := fun u hu =>
      A.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu))
    have hT' : S.filter (fun u => u.im ≤ a') = T.erase u0 := by
      ext u; constructor
      · intro hu
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hu
        exact hin u h1 (h2.trans_lt hlt)
      · intro hu
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).1, hle u hu⟩
    have hn1 : ∀ u ∈ S, ¬ (a' < u.im ∧ u.im < u0.im) := fun u hu h => not_lt.mpr (hle u (hin u hu h.2)) h.1
    have hub : u0.im < b := hu0a.trans_lt hab
    have hn2 : ∀ u ∈ S, ¬ (u0.im < u.im ∧ u.im < b) := fun u hu h => by
      by_cases h' : u.im ≤ a
      · exact not_lt.mpr (hmax u (Finset.mem_filter.mpr ⟨hu, h'⟩)) h.1
      · exact hn u hu ⟨not_le.mp h', h.2⟩
    obtain ⟨w', hw'⟩ := E.ex hlt hn1
    obtain ⟨w2, hw2⟩ := E.ex hub hn2
    have e := E.uniq hab hn hw (hw2.mono hu0a le_rfl)
    subst e
    obtain ⟨y, hy, hfix⟩ := E.jump hu0S hlt hub hn1 hn2 hw' hw2
    have hI := ih a' u0.im w' ha' hlt hn1 (by rw [hT', Finset.card_erase_of_mem hu0]; omega) hw'
    rw [hT'] at hI
    rw [← Finset.add_sum_erase T _ hu0]
    have h1 : D.fixS (w' * c0⁻¹) ⊓ D.Fx y ≤ D.fixS (w * c0⁻¹) := by
      rintro x ⟨hx1, hx2⟩
      have hx1 := D.mem_fixS.mp hx1
      have hx2 : ∀ g, D.act g y = y → D.act g x = x := hx2
      rw [mem_fixS]
      have : w * c0⁻¹ = (w * w'⁻¹) * (w' * c0⁻¹) := by group
      rw [this, act_mul, hx1, hx2 _ hfix]
    have h2 := Submodule.finrank_mono h1
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq (D.fixS (w' * c0⁻¹)) (D.Fx y)
    have h4 := Submodule.finrank_le (D.fixS (w' * c0⁻¹) ⊔ D.Fx y)
    have h6 := Submodule.finrank_le (D.Fx y)
    rw [finrank_fintype_fun_eq_card] at h4 h6
    rw [← hy, rk_P]
    omega

variable (D)

theorem exists_ends (z : σ → ℂ) (κ : ℂ) (S : Finset ℂ) (hS : ∀ u, z + (Complex.exp κ * u) • D.e ∈ D.Q ↔ u ∉ S)
    (inj : ∀ u ∈ S, ∀ u' ∈ S, u.im = u'.im → u = u') :
    ∃ la mu R, D.Ends (fun u => z + (Complex.exp κ * u) • D.e) la mu R S ∧
      D.Ml (fun u => z + (Complex.exp κ * u) • D.e) la mu R R (R + 1) 1 ∧
      D.Ml (fun u => z + (Complex.exp κ * u) • D.e) la mu R (-R - 1) (-R) D.c := by
  obtain ⟨v1, R0, F, hR0, -, -, -, -, hFc, hF, -⟩ := D.infty z
  set q : ℂ → σ → ℂ := fun u => z + (Complex.exp κ * u) • D.e with hqdef
  have hw : 0 < ‖Complex.exp κ‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hh := D.h_pos
  have hhC : (D.h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  let R := R0 ^ D.h / ‖Complex.exp κ‖ + ∑ u ∈ S, ‖u‖ + 1
  have hsum : 0 ≤ ∑ u ∈ S, ‖u‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hR1 : 0 < R0 ^ D.h / ‖Complex.exp κ‖ := by positivity
  have hR : 0 < R := by positivity
  have hbox : ∀ u ∈ S, ‖u‖ < R := fun u hu => by
    have := Finset.single_le_sum (f := fun u : ℂ => ‖u‖) (fun _ _ => norm_nonneg _) hu
    change ‖u‖ ≤ _ at this
    change ‖u‖ < R0 ^ D.h / ‖Complex.exp κ‖ + ∑ u ∈ S, ‖u‖ + 1; linarith
  let gg : (ℂ → ℂ) → ℂ → σ → ℂ := fun l u => F (Complex.exp ((l u + κ) / D.h))
  have hpow : ∀ (l : ℂ → ℂ) u, Complex.exp (l u) = -u → Complex.exp ((l u + κ) / D.h) ^ D.h = -u * Complex.exp κ := by
    intro l u h
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hhC, Complex.exp_add, h]
  have hbig : ∀ (l : ℂ → ℂ) u, Complex.exp (l u) = -u → R < ‖u‖ → R0 < ‖Complex.exp ((l u + κ) / D.h)‖ := by
    intro l u h hu
    refine lt_of_pow_lt_pow_left₀ D.h (norm_nonneg _) ?_
    rw [← norm_pow, hpow l u h, norm_mul, norm_neg]
    rw [← div_lt_iff₀ hw]
    have : R0 ^ D.h / ‖Complex.exp κ‖ < R := by
      change _ < R0 ^ D.h / ‖Complex.exp κ‖ + ∑ u ∈ S, ‖u‖ + 1; linarith
    linarith
  have hlift : ∀ (l : ℂ → ℂ) (Ω : Set ℂ), ContinuousOn l Ω → (∀ u ∈ Ω, Complex.exp (l u) = -u ∧ R < ‖u‖) → D.IsLift Ω q (gg l) := by
    intro l Ω hl hΩ
    refine ⟨hFc.comp (by fun_prop) fun u hu => hbig l u (hΩ u hu).1 (hΩ u hu).2, fun u hu => ?_⟩
    change D.P (F _) = _
    rw [(hF _ (hbig l u (hΩ u hu).1 (hΩ u hu).2)).1, hpow l u (hΩ u hu).1]
    simp only [hqdef]; congr 2; ring
  have hshift : ∀ (l : ℂ → ℂ) u, Complex.exp (l u) = -u → R < ‖u‖ →
      gg (fun u => l u + 2 * Real.pi * Complex.I) u = D.act D.c (gg l u) := by
    intro l u h hu
    change F _ = D.act D.c (F _)
    rw [← (hF _ (hbig l u h hu)).2, ze, ← Complex.exp_add]
    congr 2; field_simp; ring
  let l0 : ℂ → ℂ := fun u => Complex.log (-u)
  let l1 : ℂ → ℂ := fun u => Complex.log u - Real.pi * Complex.I
  let l2 : ℂ → ℂ := fun u => l1 u + 2 * Real.pi * Complex.I
  have e0 : ∀ u, u ≠ 0 → Complex.exp (l0 u) = -u := fun u hu => Complex.exp_log (neg_ne_zero.mpr hu)
  have e1 : ∀ u, u ≠ 0 → Complex.exp (l1 u) = -u := fun u hu => by
    change Complex.exp (Complex.log u - Real.pi * Complex.I) = -u
    rw [Complex.exp_sub, Complex.exp_log hu, Complex.exp_pi_mul_I, div_neg, div_one]
  have e2 : ∀ u, u ≠ 0 → Complex.exp (l2 u) = -u := fun u hu => by
    change Complex.exp (l1 u + 2 * Real.pi * Complex.I) = -u
    rw [Complex.exp_add, e1 u hu, Complex.exp_two_pi_mul_I, mul_one]
  have c1 : ContinuousOn l1 Complex.slitPlane := (continuousOn_id.clog fun u hu => hu).sub continuousOn_const
  have c2 : ContinuousOn l2 Complex.slitPlane := c1.add continuousOn_const
  have c0 : ContinuousOn l0 {u | -u ∈ Complex.slitPlane} := continuous_neg.continuousOn.clog fun u hu => hu
  have nR : ∀ u : ℂ, R < u.re → R < ‖u‖ := fun u hu => hu.trans_le (Complex.re_le_norm u)
  have nL : ∀ u : ℂ, u.re < -R → R < ‖u‖ := fun u hu => by
    have := Complex.abs_re_le_norm u; have := neg_abs_le u.re; linarith
  have nU : ∀ u : ℂ, R < u.im → R < ‖u‖ := fun u hu => hu.trans_le (Complex.im_le_norm u)
  have nD : ∀ u : ℂ, u.im < -R → R < ‖u‖ := fun u hu => by
    have := Complex.abs_im_le_norm u; have := neg_abs_le u.im; linarith
  have nz : ∀ u : ℂ, R < ‖u‖ → u ≠ 0 := fun u hu h => by rw [h, norm_zero] at hu; linarith
  have ul : ∀ u : ℂ, 0 < u.im → l0 u = l1 u := fun u hu => by
    apply Complex.ext
    · simp [l0, l1, Complex.log_re]
    · change (Complex.log (-u)).im = (Complex.log u - Real.pi * Complex.I).im
      rw [Complex.sub_im, Complex.log_im, Complex.log_im, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hu]; simp
  have dl : ∀ u : ℂ, u.im < 0 → l0 u = l2 u := fun u hu => by
    apply Complex.ext
    · simp [l0, l1, l2, Complex.log_re]
    · change (Complex.log (-u)).im = (Complex.log u - Real.pi * Complex.I + 2 * Real.pi * Complex.I).im
      rw [Complex.add_im, Complex.sub_im, Complex.log_im, Complex.log_im, Complex.arg_neg_eq_arg_add_pi_of_im_neg hu]; simp; ring
  refine ⟨gg l0, gg l1, R, ⟨hR, ?_, hS, ?_, inj, ?_, ?_⟩, ?_, ?_⟩
  · simp only [hqdef]; fun_prop
  · exact fun u hu => ⟨(Complex.abs_re_le_norm u).trans_lt (hbox u hu), (Complex.abs_im_le_norm u).trans_lt (hbox u hu)⟩
  · refine hlift _ _ (c0.mono fun u hu => ?_) fun u hu => ⟨e0 u (nz u (nL u hu)), nL u hu⟩
    left; have : u.re < -R := hu; rw [Complex.neg_re]; linarith
  · refine hlift _ _ (c1.mono fun u hu => ?_) fun u hu => ⟨e1 u (nz u (nR u hu)), nR u hu⟩
    left; exact hR.trans hu
  · refine ⟨gg l1, hlift _ _ (c1.mono fun u hu => ?_) fun u hu => ⟨e1 u (nz u (nU u hu.1)), nU u hu.1⟩, ?_, ?_⟩
    · right; exact (hR.trans hu.1).ne'
    · intro u hu _
      change F _ = F _; rw [ul u (hR.trans hu.1)]
    · intro u _ _; rw [act_one]
  · refine ⟨gg l2, hlift _ _ (c2.mono fun u hu => ?_) fun u hu => ⟨e2 u (nz u (nD u hu.2)), nD u hu.2⟩, ?_, ?_⟩
    · right; have := hu.2; intro h; linarith
    · intro u hu _
      change F _ = F _; rw [dl u (by linarith [hu.2])]
    · intro u _ hu; exact hshift l1 u (e1 u (nz u (nR u hu))) (nR u hu)

/-- eigenspace of `U z` -/
noncomputable def K (z : σ → ℂ) (s : ℂ) : Submodule ℂ (σ → ℂ) := End.eigenspace ((D.U z).mulVecLin : End ℂ (σ → ℂ)) s

theorem mem_K {z : σ → ℂ} {s : ℂ} {a : σ → ℂ} : a ∈ D.K z s ↔ D.U z *ᵥ a = s • a := by rw [K, End.mem_eigenspace_iff]; rfl

theorem K_eq (z : σ → ℂ) (s : ℂ) : D.K z s = LinearMap.ker (D.B (z - s • D.e)).mulVecLin := by
  ext a; rw [mem_K, eigen_iff]; rfl

theorem K_indep (z : σ → ℂ) : iSupIndep (D.K z) := End.eigenspaces_iSupIndep _

theorem mem_Q_iff_K (z : σ → ℂ) (s : ℂ) : z - s • D.e ∈ D.Q ↔ D.K z s = ⊥ := by
  rw [K_eq, LinearMap.ker_eq_bot', Q, Set.mem_ofPred_eq, ne_eq, ← exists_mulVec_eq_zero_iff]
  push Not
  exact ⟨fun h a ha => by_contra fun h' => h a h' ha, fun h a ha h' => ha (h a h')⟩

theorem K_sum_le (z : σ → ℂ) (T : Finset ℂ) : ∑ s ∈ T, finrank ℂ (D.K z s) ≤ Fintype.card σ := by
  classical
  have hind : iSupIndep (fun s : T => D.K z s) := (D.K_indep z).comp Subtype.coe_injective
  have h1 := hind.dfinsupp_lsum_injective
  have h2 := LinearMap.finrank_range_of_inj h1
  have h3 : finrank ℂ (Π₀ s : T, D.K z s) = ∑ s : T, finrank ℂ (D.K z s) := finrank_directSum (R := ℂ) (fun s : T => D.K z s)
  rw [h3, Finset.sum_coe_sort T fun s => finrank ℂ (D.K z s)] at h2
  rw [← h2]
  exact (Submodule.finrank_le _).trans (by rw [finrank_fintype_fun_eq_card])

/-- Lemma 1, the squeeze: the codimensions add up to `n` -/
theorem squeeze (z : σ → ℂ) : ∃ T : Finset ℂ, (∀ s, s ∈ T ↔ D.K z s ≠ ⊥) ∧ Fintype.card σ ≤ ∑ s ∈ T, D.rk (z - s • D.e) := by
  classical
  have hfin : {s | D.K z s ≠ ⊥}.Finite := End.finite_hasEigenvalue ((D.U z).mulVecLin : End ℂ (σ → ℂ))
  let T := hfin.toFinset
  have hT : ∀ s, s ∈ T ↔ D.K z s ≠ ⊥ := fun s => hfin.mem_toFinset
  refine ⟨T, hT, ?_⟩
  obtain ⟨κ, hκ⟩ := generic T
  let S := T.image fun s => -s * Complex.exp (-κ)
  have hee : Complex.exp κ * Complex.exp (-κ) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hinj : ∀ s s', -s * Complex.exp (-κ) = -s' * Complex.exp (-κ) → s = s' := fun s s' h =>
    neg_injective (mul_right_cancel₀ (Complex.exp_ne_zero _) h)
  have hq : ∀ u, z + (Complex.exp κ * u) • D.e = z - (-(Complex.exp κ * u)) • D.e := fun u => by rw [neg_smul, sub_neg_eq_add]
  have hS : ∀ u, z + (Complex.exp κ * u) • D.e ∈ D.Q ↔ u ∉ S := by
    intro u
    rw [hq, mem_Q_iff_K, ← not_iff_not, not_not, ← ne_eq, ← hT, Finset.mem_image]
    constructor
    · intro h; exact ⟨_, h, by linear_combination u * hee⟩
    · rintro ⟨s, hs, rfl⟩
      have : -(Complex.exp κ * (-s * Complex.exp (-κ))) = s := by linear_combination s * hee
      rwa [this]
  obtain ⟨la, mu, R, E, htop, hbot⟩ := D.exists_ends z κ S hS (by
    intro u hu u' hu' h
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hu'
    skip
    rw [hκ s hs s' hs' h])
  have hR := E.hR
  have hc := E.count hbot _ R (R + 1) 1 (by linarith) (by linarith) (fun u hu h => by
    have := (abs_lt.mp (E.box u hu).2).2; linarith [h.1]) rfl htop
  have hall : S.filter (fun u => u.im ≤ R) = S := Finset.filter_true_of_mem fun u hu => ((abs_lt.mp (E.box u hu).2).2).le
  have hbotfix : D.fixS (1 * D.c⁻¹) = ⊥ := by
    rw [eq_bot_iff]; intro x hx
    rw [one_mul, mem_fixS] at hx
    have : D.act D.c x = x := by conv_lhs => rw [← hx]
                                 rw [act_act_inv]
    exact D.c_fix x this
  rw [hall, hbotfix, finrank_bot, zero_add, Finset.sum_image fun s _ s' _ h => hinj s s' h] at hc
  refine hc.trans (le_of_eq (Finset.sum_congr rfl fun s _ => ?_))
  rw [hq, show -(Complex.exp κ * (-s * Complex.exp (-κ))) = s by linear_combination s * hee]

theorem rk_le_K (z : σ → ℂ) (s : ℂ) : D.rk (z - s • D.e) ≤ finrank ℂ (D.K z s) := by rw [K_eq]; exact D.rk_le _

theorem rk_eq_K (z : σ → ℂ) (s : ℂ) : D.rk (z - s • D.e) = finrank ℂ (D.K z s) := by
  obtain ⟨T, hT, h1⟩ := D.squeeze z
  have h2 := D.K_sum_le z T
  by_cases hs : s ∈ T
  · refine le_antisymm (D.rk_le_K z s) ?_
    have h3 := (Finset.sum_eq_sum_iff_of_le fun s _ => D.rk_le_K z s).mp (le_antisymm (Finset.sum_le_sum fun s _ => D.rk_le_K z s) (h2.trans h1)) s hs
    exact h3.ge
  · have h3 : D.K z s = ⊥ := by by_contra h; exact hs ((hT s).mpr h)
    have := D.rk_le_K z s
    rw [h3, finrank_bot] at this ⊢; omega

/-- Lemma 1: every `U z` is diagonalizable. -/
theorem diagonalizable (z : σ → ℂ) : ⨆ s, D.K z s = ⊤ := by
  classical
  obtain ⟨T, hT, h1⟩ := D.squeeze z
  have hc2 : Fintype.card σ ≤ ∑ s ∈ T, finrank ℂ (D.K z s) := h1.trans (Finset.sum_le_sum fun s _ => D.rk_le_K z s)
  have hind : iSupIndep (fun s : T => D.K z s) := (D.K_indep z).comp Subtype.coe_injective
  have h1 := hind.dfinsupp_lsum_injective
  have h2 := LinearMap.finrank_range_of_inj h1
  rw [← Submodule.iSup_eq_range_dfinsupp_lsum] at h2
  have h3 : finrank ℂ (Π₀ s : T, D.K z s) = ∑ s : T, finrank ℂ (D.K z s) := finrank_directSum (R := ℂ) (fun s : T => D.K z s)
  rw [h3, Finset.sum_coe_sort T fun s => finrank ℂ (D.K z s)] at h2
  have h4 : (⨆ s : T, D.K z s) = ⊤ := Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by
    rw [h2, finrank_fintype_fun_eq_card]; exact hc2))
  rw [eq_top_iff, ← h4]
  exact iSup_le fun s => le_iSup (D.K z) s

theorem K_finrank {z y : σ → ℂ} {s : ℂ} (hy : D.P y = z - s • D.e) : finrank ℂ (D.K z s) = Fintype.card σ - finrank ℂ (D.Fx y) := by
  rw [← rk_eq_K, ← hy, rk_P]

/-- the kernel of `B` at the image of `y` is the kernel of the matrix of the fields at `y` -/
theorem K_ker {z y : σ → ℂ} {s : ℂ} (hy : D.P y = z - s • D.e) (a : σ → ℂ) : a ∈ D.K z s ↔ D.Tm y *ᵥ a = 0 := by
  have h1 : LinearMap.ker (D.Tm y).mulVecLin = D.K z s := by
    rw [K_eq, ← hy]
    refine Submodule.eq_of_le_of_finrank_eq (D.ker_Tm_le y) ?_
    rw [finrank_ker_Tm, hy, ← K_eq, D.K_finrank hy]
  rw [← h1]; rfl

theorem ker_B (y a : σ → ℂ) : D.B (D.P y) *ᵥ a = 0 ↔ D.Tm y *ᵥ a = 0 := by
  have h1 := D.K_ker (z := D.P y) (y := y) (s := 0) (by rw [zero_smul, sub_zero]) a
  rw [← h1, K_eq, zero_smul, sub_zero]; rfl

/-- decomposition along the eigenspaces -/
theorem decomp (z b : σ → ℂ) : ∃ (T : Finset ℂ) (κ : ℂ → σ → ℂ), (∀ s ∈ T, κ s ∈ D.K z s) ∧ (∀ s, D.K z s ≠ ⊥ → s ∈ T) ∧ ∑ s ∈ T, κ s = b := by
  classical
  have h1 : b ∈ ⨆ s, D.K z s := by rw [D.diagonalizable z]; trivial
  obtain ⟨f, hf, hs⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp h1
  have hfin : {s | D.K z s ≠ ⊥}.Finite := End.finite_hasEigenvalue ((D.U z).mulVecLin : End ℂ (σ → ℂ))
  refine ⟨hfin.toFinset ∪ f.support, f, fun s _ => hf s, fun s hs => Finset.mem_union_left _ (hfin.mem_toFinset.mpr hs), ?_⟩
  rw [← hs, Finsupp.sum]
  exact (Finset.sum_subset Finset.subset_union_right fun s _ h => by simpa using h).symm

theorem K_pow {z : σ → ℂ} {s : ℂ} {a : σ → ℂ} (ha : a ∈ D.K z s) (k : ℕ) : D.U z ^ k *ᵥ a = s ^ k • a := by
  rw [mem_K] at ha
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, ha, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

theorem K_sum_zero {z : σ → ℂ} {T : Finset ℂ} {v : ℂ → σ → ℂ} (h1 : ∀ s ∈ T, v s ∈ D.K z s) (h : ∑ s ∈ T, v s = 0) : ∀ s ∈ T, v s = 0 := by
  have := (iSupIndep_iff_forall_dfinsupp _).mp (D.K_indep z)
  classical
  intro s hs
  have hd := (D.K_indep z) s
  rw [Submodule.disjoint_def] at hd
  refine hd _ (h1 s hs) ?_
  have h2 : v s = -∑ t ∈ T.erase s, v t := by rw [← Finset.add_sum_erase T v hs] at h; exact eq_neg_of_add_eq_zero_left h
  rw [h2]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun t ht => ?_)
  obtain ⟨hts, htT⟩ := Finset.mem_erase.mp ht
  exact Submodule.mem_iSup_of_mem t (Submodule.mem_iSup_of_mem hts (h1 t htT))

/-- kernel and image of a shifted pencil meet in 0 -/
theorem ker_im (z : σ → ℂ) (s : ℂ) (b : σ → ℂ) (h : (D.U z *ᵥ b - s • b) ∈ D.K z s) : D.U z *ᵥ b - s • b = 0 := by
  obtain ⟨T, κ, h1, h2, h3⟩ := D.decomp z b
  have h4 : D.U z *ᵥ b - s • b = ∑ t ∈ T, (t - s) • κ t := by
    rw [← h3, mulVec_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t ht => by rw [(D.mem_K).mp (h1 t ht), sub_smul]
  have h5 : ∑ t ∈ T, ((t - s) * (t - s)) • κ t = 0 := by
    have h6 := (D.mem_K).mp h
    rw [h4, mulVec_sum, Finset.smul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h6
    rw [← h6]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [mulVec_smul, (D.mem_K).mp (h1 t ht), smul_smul, smul_smul, ← sub_smul]; congr 1; ring
  have h7 := D.K_sum_zero (v := fun t => ((t - s) * (t - s)) • κ t) (fun t ht => Submodule.smul_mem _ _ (h1 t ht)) h5
  rw [h4]
  refine Finset.sum_eq_zero fun t ht => ?_
  rcases smul_eq_zero.mp (h7 t ht) with h8 | h8
  · rw [mul_self_eq_zero.mp h8, zero_smul]
  · rw [h8, smul_zero]

end CDat

end

end NCL.CRG

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder

namespace NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

section

namespace Rp

variable {W : Type} [Group W] [Fintype W] (D : Rp σ W)

/-- flat sections on the plane of `log z` with jumps `a j` -/
structure Web (M : ℕ) (a : ℤ → W) (f : ℂ → σ → ℂ) : Prop where
  an1 : ∀ w : ℂ, (∀ j, w.im ≠ st M j) → AnalyticAt ℂ f w
  an2 : ∀ w : ℂ, 0 < w.re → AnalyticAt ℂ f w
  an3 : ∀ j, ∀ w : ℂ, w.im = st M j → w.re < 0 → AnalyticAt ℂ (fun u => if u.im < st M j then f u else D.act (a j) (f u)) w
  per : ∀ w, f (w + 2 * Real.pi * Complex.I) = D.act D.c (f w)

variable {D}

noncomputable def glu (M : ℕ) (a : ℤ → W) (f : ℂ → σ → ℂ) (j : ℤ) : ℂ → σ → ℂ := fun u => if u.im < st M j then f u else D.act (a j) (f u)

variable {M : ℕ} {a : ℤ → W} {f : ℂ → σ → ℂ}

theorem Web.glu_an (h : D.Web M a f) (hM : 1 ≤ M) (j : ℤ) {w : ℂ} (hw : w ∈ Bs M j) : AnalyticAt ℂ (glu (D := D) M a f j) w := by
  rcases lt_trichotomy w.im (st M j) with h1 | h1 | h1
  · have h2 : w ∈ strip (st M (j - 1)) (st M (j - 1 + 1)) := ⟨hw.1.1, by rw [sub_add_cancel]; exact h1⟩
    refine (h.an1 w (strip_ne hM h2)).congr ?_
    filter_upwards [(strip_open _ _).mem_nhds h2] with u hu
    have : u.im < st M j := by have := hu.2; rwa [sub_add_cancel] at this
    exact (if_pos this).symm
  · exact h.an3 j w h1 hw.2
  · have h2 : w ∈ strip (st M j) (st M (j + 1)) := ⟨h1, hw.1.2⟩
    have h3 : AnalyticAt ℂ (fun u => D.act (a j) (f u)) w :=
      ((LinearMap.toContinuousLinearMap (D.act (a j))).analyticAt _).comp (h.an1 w (strip_ne hM h2))
    refine h3.congr ?_
    filter_upwards [(strip_open _ _).mem_nhds h2] with u hu
    exact (if_neg (not_lt.mpr hu.1.le)).symm

/-- an invariant of a flat section is differentiable away from the roots of unity -/
theorem Web.inv_diff {M : ℕ} (hM : 1 ≤ M) {a : ℤ → W} {f : ℂ → σ → ℂ} (h : D.Web M a f) (q : MvPolynomial σ ℂ)
    (hq : ∀ w x, eval (D.act w x) q = eval x q) (w : ℂ) (hw : Complex.exp w ^ M ≠ 1) : DifferentiableAt ℂ (fun w => eval (f w) q) w := by
  have he : ∀ x, DifferentiableAt ℂ (fun x : σ → ℂ => eval x q) x := fun x => (hasStrictFDerivAt_eval q x).hasFDerivAt.differentiableAt
  by_cases h1 : ∀ j, w.im ≠ st M j
  · exact (he _).comp w (h.an1 w h1).differentiableAt
  · push Not at h1
    obtain ⟨j, hj⟩ := h1
    have h2 : w.re ≠ 0 := ((ns_iff hM w).mpr hw).resolve_right fun h => h j hj
    rcases lt_or_gt_of_ne h2 with h3 | h3
    · refine ((he _).comp w (h.an3 j w hj h3).differentiableAt).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
      simp only [Function.comp]
      split_ifs
      · rfl
      · exact (hq _ _).symm
    · exact (he _).comp w (h.an2 w h3).differentiableAt

theorem Web.smul {f : ℂ → σ → ℂ} (h : D.Web M a f) (s : ℂ) : D.Web M a (fun w => s • f w) := by
  refine ⟨fun w hw => (h.an1 w hw).const_smul (c := s), fun w hw => (h.an2 w hw).const_smul (c := s), fun j w h1 h2 => ?_, fun w => ?_⟩
  · refine ((h.an3 j w h1 h2).const_smul (c := s)).congr (Eventually.of_forall fun u => ?_)
    simp only [Pi.smul_apply]; split_ifs
    · rfl
    · rw [map_smul]
  · beta_reduce; rw [h.per, map_smul]

end Rp

end

section

namespace CDat

open Rp

variable {W : Type} [Group W] [Fintype W] (D : CDat σ W)

/-- the derivative of `B` in the last direction -/
theorem grad_last (z : σ → ℂ) (i j : σ) : Dat.grad (D.Bp i j) z D.last = D.eta z i j := by
  have h1 : HasDerivAt (fun s : ℂ => eval (z + s • D.e) (D.Bp i j)) (D.eta z i j) 0 := by
    have : (fun s : ℂ => eval (z + s • D.e) (D.Bp i j)) = fun s => D.B z i j + s * D.eta z i j := by
      funext s; exact congrFun (congrFun (D.B_line z s) i) j
    rw [this]
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (D.eta z i j)).const_add (D.B z i j)
  have h2 : HasDerivAt (fun s : ℂ => eval (z + s • D.e) (D.Bp i j)) (Dat.grad (D.Bp i j) z D.last) 0 := by
    have hf := (hasStrictFDerivAt_eval (D.Bp i j) (z + (0 : ℂ) • D.e)).hasFDerivAt
    have hg : HasDerivAt (fun s : ℂ => z + s • D.e) D.e 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const D.e).const_add z
    have := hf.comp_hasDerivAt (0 : ℂ) hg
    refine this.congr_deriv ?_
    rw [zero_smul, add_zero]
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [Finset.sum_eq_single D.last]
    · simp [e]
    · intro k _ hk; simp [e, Pi.single_eq_of_ne hk]
    · simp
  exact h2.unique h1

/-- Lemma 2: `e` is not in the image of the differential of the quotient map over a point of the discriminant -/
theorem e_im {y u : σ → ℂ} (hu : D.J y *ᵥ u = D.e) : D.P y ∈ D.Q := by
  classical
  by_contra hQ
  obtain ⟨w, hw, hw1⟩ : ∃ w, D.act w y = y ∧ w ≠ 1 := by
    rw [mem_Q] at hQ; push Not at hQ; exact hQ
  let S := Finset.univ.filter fun g : W => D.act g y = y
  have hSm : ∀ {g}, g ∈ S ↔ D.act g y = y := by simp [S]
  have hS : (S.card : ℂ) ≠ 0 := by
    have : 0 < S.card := Finset.card_pos.mpr ⟨1, hSm.mpr (D.act_one y)⟩
    exact_mod_cast this.ne'
  let u' : σ → ℂ := (S.card : ℂ)⁻¹ • ∑ g ∈ S, D.act g u
  have hu' : D.J y *ᵥ u' = D.e := by
    have h1 : ∀ g ∈ S, D.J y *ᵥ D.act g u = D.e := fun g hg => by
      have h2 := D.J_act g y
      rw [hSm.mp hg] at h2
      rw [act_apply, mulVec_mulVec, h2, hu]
    simp only [u']
    rw [mulVec_smul, mulVec_sum, Finset.sum_congr rfl h1, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hS, one_smul]
  have hfix : ∀ g, D.act g y = y → D.act g u' = u' := by
    intro g hg
    simp only [u']
    rw [map_smul, map_sum]; congr 1
    refine Finset.sum_bij (fun a _ => g * a) (fun a ha => hSm.mpr (by rw [act_mul, hSm.mp ha, hg])) (fun a _ b _ h => mul_left_cancel h)
      (fun a ha => ⟨g⁻¹ * a, hSm.mpr (by rw [act_mul, hSm.mp ha]; have := D.act_inv_act g y; rwa [hg] at this), by group⟩) (fun a _ => (D.act_mul g a u).symm)
  have hs : ∀ s : ℂ, D.P (y + s • u') ∉ D.Q := fun s h => hw1 ((D.mem_Q _).mp h w (by rw [map_add, map_smul, hw, hfix w hw]))
  set z := D.P y with hz
  let N : ℂ → Matrix σ σ ℂ := fun s => D.B (D.P (y + s • u'))
  have hN0 : N 0 = D.B z := by simp only [N]; rw [zero_smul, add_zero]
  have hd : ∀ i j, HasDerivAt (fun s => N s i j) (D.eta z i j) 0 := by
    intro i j
    have h1 : HasDerivAt (fun s : ℂ => y + s • u') u' 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const u').const_add y
    have h2 := (D.hasStrictFDerivAt_P (y + (0 : ℂ) • u')).hasFDerivAt.comp_hasDerivAt (0 : ℂ) h1
    have h3 := (hasStrictFDerivAt_eval (D.Bp i j) (D.P (y + (0 : ℂ) • u'))).hasFDerivAt.comp_hasDerivAt (0 : ℂ) h2
    refine h3.congr_deriv ?_
    rw [zero_smul, add_zero]
    change (∑ s, grad (D.Bp i j) (D.P y) s • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) s) (D.J y *ᵥ u') = _
    rw [hu', ← D.grad_last]
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [Finset.sum_eq_single D.last]
    · simp [e, hz]
    · intro k _ hk; simp [e, Pi.single_eq_of_ne hk]
    · simp
  have hdet : ∀ s, (N s).det = 0 := fun s => not_not.mp (hs s)
  have hv : ∀ s, ∃ a : σ → ℂ, ‖a‖ = 1 ∧ N s *ᵥ a = 0 := by
    intro s
    obtain ⟨a, ha, h⟩ := exists_mulVec_eq_zero_iff.mpr (hdet s)
    refine ⟨(‖a‖ : ℂ)⁻¹ • a, ?_, by rw [mulVec_smul, h, smul_zero]⟩
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]
  choose a ha1 ha0 using hv
  let t : ℕ → ℂ := fun k => ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)
  have ht0 : ∀ k, t k ≠ 0 := fun k => by
    have : (1 / ((k : ℝ) + 1) : ℝ) ≠ 0 := by positivity
    exact Complex.ofReal_ne_zero.mpr this
  have ht1 : Tendsto t atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [t, Function.comp_def] using this
  obtain ⟨b, hb, φ, hφ, hlim⟩ := (isCompact_sphere (0 : σ → ℂ) 1).tendsto_subseq (x := fun k => a (t k)) (fun k => by simp [ha1])
  have ht2 : Tendsto (fun k => t (φ k)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht1.comp hφ.tendsto_atTop, Eventually.of_forall fun k => ht0 _⟩
  have hcont : Continuous fun x : Matrix σ σ ℂ × (σ → ℂ) => x.1 *ᵥ x.2 := Continuous.matrix_mulVec continuous_fst continuous_snd
  have hNl : Tendsto (fun k => N (t (φ k))) atTop (𝓝 (D.B z)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have := (hd i j).continuousAt.tendsto.comp (tendsto_nhdsWithin_iff.mp ht2).1
    rwa [hN0] at this
  have h1 : D.B z *ᵥ b = 0 := by
    have h2 := (hcont.tendsto (D.B z, b)).comp (hNl.prodMk_nhds hlim)
    refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr fun k => ?_)
    exact (ha0 (t (φ k))).symm
  let Sl : ℕ → Matrix σ σ ℂ := fun k => (t (φ k))⁻¹ • (N (t (φ k)) - D.B z)
  have hSl : Tendsto Sl atTop (𝓝 (D.eta z)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have := (hasDerivAt_iff_tendsto_slope.mp (hd i j)).comp ht2
    refine this.congr fun k => ?_
    simp only [Function.comp, slope, sub_zero, vsub_eq_sub, smul_eq_mul, hN0, Sl, Matrix.smul_apply, Matrix.sub_apply]
  have h3 : D.eta z *ᵥ b ∈ LinearMap.range (D.B z).mulVecLin := by
    have h2 := (hcont.tendsto (D.eta z, b)).comp (hSl.prodMk_nhds hlim)
    refine (Submodule.closed_of_finiteDimensional _).mem_of_tendsto h2 (Eventually.of_forall fun k => ?_)
    refine ⟨-((t (φ k))⁻¹ • a (t (φ k))), ?_⟩
    simp only [Function.comp, Sl, mulVecLin_apply]
    rw [smul_mulVec, sub_mulVec, ha0, zero_sub, mulVec_neg, mulVec_smul, smul_neg]
  obtain ⟨b', hb'⟩ := h3
  rw [mulVecLin_apply, ← eta_U, ← mulVec_mulVec] at hb'
  have h4 : D.U z *ᵥ b' = b := by
    refine sub_eq_zero.mp (D.eta_inj z ?_)
    rw [mulVec_sub, hb', sub_self]
  have h5 : D.U z *ᵥ b = 0 := D.eta_inj z (by rw [mulVec_mulVec, eta_U, h1])
  have h6 := D.ker_im z 0 b' (by rw [zero_smul, sub_zero, h4, mem_K, h5, zero_smul])
  rw [zero_smul, sub_zero, h4] at h6
  rw [h6] at hb; simp at hb

noncomputable def v1 : σ → ℂ := D.exists_v1.choose

theorem P_v1 : D.P D.v1 = -D.e := D.exists_v1.choose_spec.1

theorem c_v1 : D.act D.c D.v1 = D.ze • D.v1 := D.exists_v1.choose_spec.2.1

theorem v1_reg : ∀ w, D.act w D.v1 = D.v1 → w = 1 := D.exists_v1.choose_spec.2.2.1

theorem v1_ne : D.v1 ≠ 0 := D.exists_v1.choose_spec.2.2.2.1

theorem v1_mult : ∀ x, D.act D.c x = D.ze • x → ∃ a : ℂ, x = a • D.v1 := D.exists_v1.choose_spec.2.2.2.2

/-- the chart at infinity with the sharp asymptotic form -/
theorem infty' (z : σ → ℂ) : ∃ (R : ℝ) (F : ℂ → σ → ℂ), 0 < R ∧
    ContinuousOn F {t | R < ‖t‖} ∧
    (∀ t, R < ‖t‖ → D.P (F t) = z + (-t ^ D.h) • D.e ∧ F (D.ze * t) = D.act D.c (F t)) ∧
    Tendsto (fun t => F t - t • D.v1) (Bornology.cobounded ℂ) (𝓝 0) := by
  have hP := D.P_v1
  have hc := D.c_v1
  have hreg := D.v1_reg
  set v1 := D.v1
  have hQ : D.P v1 ∈ D.Q := (D.mem_Q v1).mpr hreg
  have hs := D.hasStrict' v1 hQ
  let ψ := hs.toOpenPartialHomeomorph D.P
  have hψs : v1 ∈ ψ.source := hs.mem_toOpenPartialHomeomorph_source
  have hψ : ∀ x, ψ x = D.P x := fun _ => rfl
  let N : Set (σ → ℂ) := {x | x ∈ ψ.source ∧ D.ze • D.act D.c⁻¹ x ∈ ψ.source}
  have hcont : Continuous (fun x => D.ze • D.act D.c⁻¹ x) := ((D.act D.c⁻¹).continuous_of_finiteDimensional).const_smul D.ze
  have hNo : IsOpen N := ψ.open_source.inter (ψ.open_source.preimage hcont)
  have hvN : v1 ∈ N := by
    refine ⟨hψs, ?_⟩
    have : D.ze • D.act D.c⁻¹ v1 = v1 := by
      rw [← map_smul, show D.ze • v1 = D.act D.c v1 from hc.symm, act_inv_act]
    simpa only [this] using hψs
  let T : Set (σ → ℂ) := ψ.target ∩ ψ.symm ⁻¹' N
  have hTo : IsOpen T := ψ.isOpen_inter_preimage_symm hNo
  have hψe : ψ.symm (-D.e) = v1 := by rw [← hP, ← hψ, ψ.left_inv hψs]
  have hvT : -D.e ∈ T := by
    rw [← hP]
    refine ⟨ψ.map_source hψs, ?_⟩
    rw [Set.mem_preimage, ← hψ, ψ.left_inv hψs]; exact hvN
  let k : ℂ → σ → ℂ := fun t => -D.e + D.sc t⁻¹ z
  let k0 : ℂ → σ → ℂ := fun s => -D.e + D.sc s z
  have hk0 : k0 0 = -D.e := by
    simp only [k0]
    rw [show D.sc 0 z = 0 from funext fun k => by have := D.d_ge k; simp [sc]; omega, add_zero]
  have hk0c : Continuous k0 := by simp only [k0]; unfold sc; fun_prop
  have hk : Tendsto k (Bornology.cobounded ℂ) (𝓝 (-D.e)) := by
    have h2 := hk0c.tendsto 0
    rw [hk0] at h2
    exact h2.comp tendsto_inv₀_cobounded
  have hev : ∀ᶠ t in Bornology.cobounded ℂ, k t ∈ T := hk (hTo.mem_nhds hvT)
  rw [← comap_norm_atTop, eventually_comap] at hev
  obtain ⟨R0, hR0⟩ := (hev.and (eventually_ge_atTop 0)).exists_forall_of_atTop
  have hkT : ∀ t : ℂ, R0 + 1 < ‖t‖ → k t ∈ T := fun t ht => (hR0 ‖t‖ (by linarith)).1 t rfl
  have hR00 := (hR0 R0 le_rfl).2
  have hnz : ∀ t : ℂ, R0 + 1 < ‖t‖ → t ≠ 0 := fun t ht h => by rw [h, norm_zero] at ht; linarith
  have hF : ∀ t : ℂ, R0 + 1 < ‖t‖ → D.P (t • ψ.symm (k t)) = z + (-t ^ D.h) • D.e ∧
      (D.ze * t) • ψ.symm (k (D.ze * t)) = D.act D.c (t • ψ.symm (k t)) := by
    intro t ht
    have ht0 := hnz t ht
    have h1 : D.P (ψ.symm (k t)) = k t := ψ.right_inv (hkT t ht).1
    constructor
    · rw [P_smul, h1, sc_add, ← sc_mul, mul_inv_cancel₀ ht0, sc_e, add_comm]
      congr 1; funext j; simp [sc]
    · have hzt : R0 + 1 < ‖D.ze * t‖ := by rw [norm_mul, D.ze_norm, one_mul]; exact ht
      have h2 : D.P (ψ.symm (k (D.ze * t))) = k (D.ze * t) := ψ.right_inv (hkT _ hzt).1
      have h3 : D.ze • D.act D.c⁻¹ (ψ.symm (k (D.ze * t))) ∈ ψ.source := (hkT _ hzt).2.2
      have h4 : D.P (D.ze • D.act D.c⁻¹ (ψ.symm (k (D.ze * t)))) = k t := by
        rw [P_smul, P_act, h2, sc_add, ← sc_mul, sc_e, D.ze_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ D.ze_ne, one_mul, neg_one_smul]
      have h5 : ψ.symm (k t) = D.ze • D.act D.c⁻¹ (ψ.symm (k (D.ze * t))) := by rw [← h4, ← hψ, ψ.left_inv h3]
      rw [h5, map_smul, map_smul, D.act_act_inv, smul_smul, mul_comm t]
  refine ⟨R0 + 1, fun t => t • ψ.symm (k t), by linarith, ?_, hF, ?_⟩
  · refine continuousOn_id.smul (ψ.continuousOn_symm.comp ?_ fun t ht => (hkT t ht).1)
    have : ContinuousOn (fun t : ℂ => t⁻¹) {t | R0 + 1 < ‖t‖} := continuousOn_inv₀.mono fun t ht => hnz t ht
    exact hk0c.comp_continuousOn this
  · -- the limit exists and is fixed by `c`
    have hd : ∃ δ : σ → ℂ, Tendsto (fun t => t • ψ.symm (k t) - t • v1) (Bornology.cobounded ℂ) (𝓝 δ) := by
      have h1 : DifferentiableAt ℂ ψ.symm (k0 0) := by
        rw [hk0, ← hP]; exact hs.to_localInverse.hasFDerivAt.differentiableAt
      have h2 : DifferentiableAt ℂ k0 0 := by
        rw [differentiableAt_pi]; intro i; simp only [k0, sc]
        change DifferentiableAt ℂ (fun s : ℂ => (-D.e) i + s ^ D.d i * z i) 0
        fun_prop
      have h3 := (h1.comp (0 : ℂ) h2).hasDerivAt
      have h4 := h3.tendsto_slope
      refine ⟨_, (h4.comp (tendsto_inv₀_cobounded'  (α := ℂ))).congr' ?_⟩
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with t ht
      have ht : t ≠ 0 := fun h => by rw [h, norm_zero] at ht; linarith
      simp only [Function.comp, slope, sub_zero, inv_inv, vsub_eq_sub, hk0, hψe]
      rw [smul_sub]
    obtain ⟨δ, hδ⟩ := hd
    have h1 : Tendsto (fun t : ℂ => D.ze * t) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      simpa [norm_mul, D.ze_norm] using tendsto_norm_cobounded_atTop (E := ℂ)
    have h2 := hδ.comp h1
    have h3 : Tendsto (fun t => D.act D.c (t • ψ.symm (k t) - t • v1)) (Bornology.cobounded ℂ) (𝓝 (D.act D.c δ)) :=
      ((D.act D.c).continuous_of_finiteDimensional.tendsto δ).comp hδ
    have h4 : D.act D.c δ = δ := by
      refine tendsto_nhds_unique (h3.congr' ?_) h2
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (R0 + 1)] with t ht
      simp only [Function.comp]
      rw [(hF t ht).2, map_sub, map_smul _ t v1, hc, smul_smul, mul_comm t]
    rw [D.c_fix δ h4] at hδ; exact hδ

variable {D}

theorem lift_eq {Ω : Set ℂ} (hc : IsPreconnected Ω) {q f g : ℂ → σ → ℂ} (hQ : ∀ u ∈ Ω, q u ∈ D.Q)
    (hf : D.IsLift Ω q f) (hg : D.IsLift Ω q g) {u0 : ℂ} (h0 : u0 ∈ Ω) (h : f u0 = g u0) : ∀ u ∈ Ω, f u = g u := by
  obtain ⟨w, hw⟩ := D.lift_unique hc ⟨u0, h0⟩ hQ hf hg
  have : w = 1 := D.act_unique (hQ u0 h0) (hf.2 u0 h0) (by rw [← hw u0 h0, act_one, h])
  intro u hu; rw [hw u hu, this, act_one]

theorem lift_extend {Ω Ω0 : Set ℂ} (hc : Convex ℝ Ω) (ho : IsOpen Ω) (hc0 : Convex ℝ Ω0) {q f0 : ℂ → σ → ℂ} (hq : Continuous q)
    (hQ : ∀ u ∈ Ω, q u ∈ D.Q) (hf0 : D.IsLift Ω0 q f0) (hne : (Ω ∩ Ω0).Nonempty) :
    ∃ f, D.IsLift Ω q f ∧ ∀ u ∈ Ω ∩ Ω0, f u = f0 u := by
  obtain ⟨u0, h1, h2⟩ := hne
  obtain ⟨f, hf, hf1⟩ := D.exists_lift hc ho hq.continuousOn hQ h1 (hf0.2 u0 h2)
  exact ⟨f, hf, lift_eq (hc.inter hc0).isPreconnected (fun u hu => hQ u hu.1) (hf.mono Set.inter_subset_left) (hf0.mono Set.inter_subset_right) ⟨h1, h2⟩ hf1⟩

theorem lift_analytic {Ω : Set ℂ} (ho : IsOpen Ω) {q f : ℂ → σ → ℂ} (hq : Differentiable ℂ q) (hQ : ∀ u ∈ Ω, q u ∈ D.Q)
    (hf : D.IsLift Ω q f) {u : ℂ} (hu : u ∈ Ω) : AnalyticAt ℂ f u :=
  (D.lift_differentiable ho hQ hq.differentiableOn hf).analyticAt (ho.mem_nhds hu)

variable (D)

noncomputable def qe (p : σ → ℂ) (w : ℂ) : σ → ℂ := p - Complex.exp w • D.e

structure WL (M : ℕ) (a : ℤ → W) (p : σ → ℂ) (f : ℂ → σ → ℂ) : Prop extends D.Web M a f where
  lift : ∀ w : ℂ, (w.re ≠ 0 ∨ ∀ j, w.im ≠ st M j) → D.P (f w) = D.qe p w
  asym : Tendsto (fun w => f w - Complex.exp (w / D.h) • D.v1) (comap Complex.re atTop) (𝓝 0)

/-- all roots of the pencil are 0 or `M`-th roots of unity -/
def Rts (M : ℕ) (p : σ → ℂ) : Prop := ∀ u : ℂ, p - u • D.e ∉ D.Q → u * (u ^ M - 1) = 0

variable {D}

theorem qe_Q {M : ℕ} (hM : 1 ≤ M) {p : σ → ℂ} (hp : D.Rts M p) {w : ℂ} (hw : w.re ≠ 0 ∨ ∀ j, w.im ≠ st M j) : D.qe p w ∈ D.Q := by
  by_contra h
  have h1 := (mul_eq_zero.mp (hp _ h)).resolve_left (Complex.exp_ne_zero _)
  rw [sub_eq_zero, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have e1 := congrArg Complex.re hn
  have e2 := congrArg Complex.im hn
  simp at e1 e2
  rcases hw with h | h
  · exact h (e1.resolve_left (by omega))
  · refine h n ?_
    unfold st; rw [eq_div_iff hM0]; linear_combination e2

theorem qe_diff (p : σ → ℂ) : Differentiable ℂ (D.qe p) := by
  unfold qe; fun_prop

theorem qe_per (p : σ → ℂ) (w : ℂ) : D.qe p (w + 2 * Real.pi * Complex.I) = D.qe p w := by
  unfold qe; rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem IsLift.shift {Ω Ω' : Set ℂ} {p : σ → ℂ} {f : ℂ → σ → ℂ} (hf : D.IsLift Ω' (D.qe p) f)
    (h : ∀ w ∈ Ω, w + 2 * Real.pi * Complex.I ∈ Ω') : D.IsLift Ω (D.qe p) (fun w => f (w + 2 * Real.pi * Complex.I)) :=
  ⟨hf.1.comp (by fun_prop) h, fun w hw => by rw [hf.2 _ (h w hw), qe_per]⟩

/-- every point with admissible roots has a labelled flat section -/
theorem exists_WL {M : ℕ} (hM : 1 ≤ M) {p : σ → ℂ} (hp : D.Rts M p) :
    ∃ (a : ℤ → W) (f : ℂ → σ → ℂ), D.WL M a p f ∧ ∀ j, a (j + M) = D.c * a j * D.c⁻¹ := by
  classical
  have hq := (qe_diff (D := D) p).continuous
  have hh := D.h_pos
  have hhC : (D.h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  let H : Set ℂ := {u : ℂ | 0 < u.re}
  have hHQ : ∀ u ∈ H, D.qe p u ∈ D.Q := fun u hu => qe_Q hM hp (Or.inl (ne_of_gt hu))
  obtain ⟨R0, F, hR0, hFc, hF, hFa⟩ := D.infty' p
  -- large real part
  let R1 : ℝ := max 1 (D.h * Real.log R0 + 1)
  have hbig : ∀ w : ℂ, R1 < w.re → R0 < ‖Complex.exp (w / D.h)‖ := by
    intro w hw
    rw [Complex.norm_exp, ← Real.log_lt_iff_lt_exp hR0]
    have : (w / D.h).re = w.re / D.h := by
      rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]
    have h2 : (0 : ℝ) < D.h := by exact_mod_cast hh
    rw [this, lt_div_iff₀ h2]
    have := (le_max_right 1 (D.h * Real.log R0 + 1)).trans_lt hw
    linarith
  have hexp : ∀ w : ℂ, Complex.exp (w / D.h) ^ D.h = Complex.exp w := fun w => by
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hhC]
  have hFl : D.IsLift {u : ℂ | R1 < u.re} (D.qe p) (fun w => F (Complex.exp (w / D.h))) := by
    refine ⟨hFc.comp (by fun_prop) fun w hw => hbig w hw, fun w hw => ?_⟩
    change D.P (F _) = _
    rw [(hF _ (hbig w hw)).1, hexp, neg_smul, ← sub_eq_add_neg]; rfl
  have hR1 : 0 < R1 := lt_of_lt_of_le one_pos (le_max_left _ _)
  obtain ⟨FH, hFH, hFHF⟩ := lift_extend (right_convex 0) (right_open 0) (right_convex R1) hq hHQ hFl
    ⟨((R1 + 1 : ℝ) : ℂ), by change 0 < ((R1 + 1 : ℝ) : ℂ).re; rw [Complex.ofReal_re]; linarith, by change R1 < ((R1 + 1 : ℝ) : ℂ).re; rw [Complex.ofReal_re]; linarith⟩
  have hFHF' : ∀ w : ℂ, R1 < w.re → FH w = F (Complex.exp (w / D.h)) := fun w hw => hFHF w ⟨hR1.trans hw, hw⟩
  have hFHp : ∀ w ∈ H, FH (w + 2 * Real.pi * Complex.I) = D.act D.c (FH w) := by
    refine lift_eq (right_convex 0).isPreconnected hHQ (hFH.shift fun w hw => sh_pos hw) (hFH.act D.c)
      (u0 := ((R1 + 1 : ℝ) : ℂ)) (by change 0 < ((R1 + 1 : ℝ) : ℂ).re; rw [Complex.ofReal_re]; linarith) ?_
    have h1 : R1 < (((R1 + 1 : ℝ) : ℂ)).re := by rw [Complex.ofReal_re]; linarith
    rw [hFHF' _ (by rw [(im_shift _).2]; exact h1), hFHF' _ h1, ← (hF _ (hbig _ h1)).2, ze, ← Complex.exp_add]
    congr 2; field_simp; ring
  -- strips
  let A : ℤ → Set ℂ := fun j => strip (st M j) (st M (j + 1))
  have hAQ : ∀ j, ∀ u ∈ A j, D.qe p u ∈ D.Q := fun j u hu => qe_Q hM hp (Or.inr fun i hi => by
    have h1 := hu.1; have h2 := hu.2; rw [hi] at h1 h2
    rcases lt_trichotomy i j with h | h | h
    · exact absurd (st_lt hM h) (not_lt.mpr h1.le)
    · subst h; exact lt_irrefl _ h1
    · rcases eq_or_lt_of_le (Int.add_one_le_iff.mpr h) with h' | h'
      · rw [h'] at h2; exact lt_irrefl _ h2
      · exact absurd (st_lt hM h') (not_lt.mpr h2.le))
  have hmid : ∀ j, st M j < (st M j + st M (j + 1)) / 2 ∧ (st M j + st M (j + 1)) / 2 < st M (j + 1) := fun j => by
    have := st_lt hM (lt_add_one j); constructor <;> linarith
  have hf : ∀ j, ∃ f, D.IsLift (A j) (D.qe p) f ∧ ∀ u ∈ A j ∩ H, f u = FH u := fun j =>
    lift_extend (strip_convex _ _) (strip_open _ _) (right_convex 0) hq (hAQ j) hFH ⟨⟨1, (st M j + st M (j + 1)) / 2⟩, hmid j, by change (0 : ℝ) < 1; norm_num⟩
  choose fs hfs hfsH using hf
  let B : ℤ → Set ℂ := fun j => strip (st M (j - 1)) (st M (j + 1)) ∩ {u | u.re < 0}
  have hBc : ∀ j, Convex ℝ (B j) := fun j => (strip_convex _ _).inter (left_convex 0)
  have hBo : ∀ j, IsOpen (B j) := fun j => (strip_open _ _).inter (left_open 0)
  have hBQ : ∀ j, ∀ u ∈ B j, D.qe p u ∈ D.Q := fun j u hu => qe_Q hM hp (Or.inl (ne_of_lt hu.2))
  let lo : ℤ → ℂ := fun j => ⟨-1, (st M (j - 1) + st M (j - 1 + 1)) / 2⟩
  let up : ℤ → ℂ := fun j => ⟨-1, (st M j + st M (j + 1)) / 2⟩
  have hloA : ∀ j, lo j ∈ A (j - 1) := fun j => hmid (j - 1)
  have hupA : ∀ j, up j ∈ A j := fun j => hmid j
  have hneg : (-1 : ℝ) < 0 := by norm_num
  have hlB : ∀ j, ∀ u ∈ A (j - 1), u.re < 0 → u ∈ B j := fun j u hu h => ⟨⟨hu.1, by
    have := hu.2; rw [sub_add_cancel] at this; exact this.trans (st_lt hM (lt_add_one j))⟩, h⟩
  have huB : ∀ j, ∀ u ∈ A j, u.re < 0 → u ∈ B j := fun j u hu h => ⟨⟨(st_lt hM (sub_one_lt j)).trans hu.1, hu.2⟩, h⟩
  have hg : ∀ j, ∃ g, D.IsLift (B j) (D.qe p) g ∧ ∀ u ∈ B j ∩ A (j - 1), g u = fs (j - 1) u := fun j =>
    lift_extend (hBc j) (hBo j) (strip_convex _ _) hq (hBQ j) (hfs (j - 1)) ⟨lo j, hlB j _ (hloA j) hneg, hloA j⟩
  choose gs hgs hgsl using hg
  have ha : ∀ j, ∃ w, ∀ u ∈ B j ∩ A j, gs j u = D.act w (fs j u) := fun j =>
    D.lift_unique ((hBc j).inter (strip_convex _ _)).isPreconnected ⟨up j, huB j _ (hupA j) hneg, hupA j⟩ (fun u hu => hBQ j u hu.1)
      ((hfs j).mono Set.inter_subset_right) ((hgs j).mono Set.inter_subset_left)
  choose a hau using ha
  -- periodicity
  have shA : ∀ j, ∀ w ∈ A j, w + 2 * Real.pi * Complex.I ∈ A (j + M) := fun j w hw => by
    constructor
    · rw [(im_shift w).1, st_add hM]; linarith [hw.1]
    · rw [(im_shift w).1, show j + (M : ℤ) + 1 = j + 1 + M by ring, st_add hM]; linarith [hw.2]
  have shB : ∀ j, ∀ w ∈ B j, w + 2 * Real.pi * Complex.I ∈ B (j + M) := fun j w hw => by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [(im_shift w).1, show j + (M : ℤ) - 1 = j - 1 + M by ring, st_add hM]; linarith [hw.1.1]
    · rw [(im_shift w).1, show j + (M : ℤ) + 1 = j + 1 + M by ring, st_add hM]; linarith [hw.1.2]
    · exact sh_neg hw.2
  have pf : ∀ j, ∀ w ∈ A j, fs (j + M) (w + 2 * Real.pi * Complex.I) = D.act D.c (fs j w) := fun j => by
    have hu0 : (⟨1, (st M j + st M (j + 1)) / 2⟩ : ℂ) ∈ A j := hmid j
    have hu1 : (⟨1, (st M j + st M (j + 1)) / 2⟩ : ℂ) ∈ H := by change (0 : ℝ) < 1; norm_num
    refine lift_eq (strip_convex _ _).isPreconnected (hAQ j) ((hfs (j + M)).shift (shA j)) ((hfs j).act D.c) hu0 ?_
    rw [hfsH _ _ ⟨shA j _ hu0, sh_pos hu1⟩, hfsH _ _ ⟨hu0, hu1⟩, hFHp _ hu1]
  have pg : ∀ j, ∀ w ∈ B j, gs (j + M) (w + 2 * Real.pi * Complex.I) = D.act D.c (gs j w) := fun j => by
    have h1 := hlB j _ (hloA j) hneg
    refine lift_eq (hBc j).isPreconnected (hBQ j) ((hgs (j + M)).shift (shB j)) ((hgs j).act D.c) h1 ?_
    have h2 := shA (j - 1) _ (hloA j)
    rw [show j - 1 + (M : ℤ) = j + M - 1 by ring] at h2
    rw [hgsl _ _ ⟨shB j _ h1, h2⟩, hgsl _ _ ⟨h1, hloA j⟩, ← pf (j - 1) _ (hloA j)]
    rw [show j - 1 + (M : ℤ) = j + M - 1 by ring]
  have pa : ∀ j, a (j + M) = D.c * a j * D.c⁻¹ := fun j => by
    have h1 := huB j _ (hupA j) hneg
    have h2 := hau (j + M) _ ⟨shB j _ h1, shA j _ (hupA j)⟩
    rw [pg j _ h1, pf j _ (hupA j), hau j _ ⟨h1, hupA j⟩, ← act_mul, ← act_mul] at h2
    have := D.act_unique (hAQ j _ (hupA j)) ((hfs j).2 _ (hupA j)) h2
    rw [this]; group
  -- the global function
  let f : ℂ → σ → ℂ := fun w => if 0 < w.re then FH w else
    if w.im = st M (fl M w.im) then (if w.re = 0 then 0 else D.act (a (fl M w.im))⁻¹ (gs (fl M w.im) w)) else fs (fl M w.im) w
  have flA : ∀ j, ∀ w ∈ A j, fl M w.im = j := fun j w hw => (fl_iff hM _ _).mpr ⟨hw.1.le, hw.2⟩
  have fA : ∀ j, ∀ w ∈ A j, f w = fs j w := fun j w hw => by
    simp only [f]
    split_ifs with h1 h2 h3
    · exact (hfsH j w ⟨hw, h1⟩).symm
    · rw [flA j w hw] at h2; exact absurd hw.1 (by rw [h2]; exact lt_irrefl _)
    · rw [flA j w hw] at h2; exact absurd hw.1 (by rw [h2]; exact lt_irrefl _)
    · rw [flA j w hw]
  have fH : ∀ w ∈ H, f w = FH w := fun w hw => if_pos hw
  have fB : ∀ j, ∀ u ∈ B j, (if u.im < st M j then f u else D.act (a j) (f u)) = gs j u := fun j u hu => by
    have hnp : ¬ 0 < u.re := not_lt.mpr (le_of_lt hu.2)
    split_ifs with h
    · have h1 : u ∈ A (j - 1) := ⟨hu.1.1, by rw [sub_add_cancel]; exact h⟩
      rw [fA _ u h1, hgsl j u ⟨hu, h1⟩]
    · rcases eq_or_lt_of_le (not_lt.mp h) with h' | h'
      · have h2 : fl M u.im = j := (fl_iff hM _ _).mpr ⟨h'.le, hu.1.2⟩
        simp only [f]
        rw [if_neg hnp, h2, if_pos h'.symm, if_neg (ne_of_lt hu.2), act_act_inv]
      · have h1 : u ∈ A j := ⟨h', hu.1.2⟩
        rw [fA j u h1, hau j u ⟨hu, h1⟩]
  have hflst : ∀ w : ℂ, w.im ≠ st M (fl M w.im) → w ∈ A (fl M w.im) := fun w hw => by
    have := (fl_iff hM w.im _).mp rfl
    exact ⟨lt_of_le_of_ne this.1 (Ne.symm hw), this.2⟩
  have hline : ∀ j, ∀ w : ℂ, w.im = st M j → w.re < 0 → w ∈ B j := fun j w h h' =>
    ⟨⟨by rw [h]; exact st_lt hM (sub_one_lt j), by rw [h]; exact st_lt hM (lt_add_one j)⟩, h'⟩
  refine ⟨a, f, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, pa⟩
  · intro w hw
    have h1 := hflst w (hw _)
    refine (lift_analytic (strip_open _ _) (qe_diff p) (hAQ _) (hfs _) h1).congr ?_
    filter_upwards [(strip_open _ _).mem_nhds h1] with u hu using (fA _ u hu).symm
  · intro w hw
    refine (lift_analytic (right_open 0) (qe_diff p) hHQ hFH hw).congr ?_
    filter_upwards [(right_open 0).mem_nhds hw] with u hu using (fH u hu).symm
  · intro j w h1 h2
    have h3 := hline j w h1 h2
    refine (lift_analytic (hBo j) (qe_diff p) (hBQ j) (hgs j) h3).congr ?_
    filter_upwards [(hBo j).mem_nhds h3] with u hu using (fB j u hu).symm
  · intro w
    have hflp : fl M (w + 2 * Real.pi * Complex.I).im = fl M w.im + M := by
      have h1 := (fl_iff hM w.im _).mp rfl
      rw [fl_iff hM, (im_shift w).1, show fl M w.im + (M : ℤ) + 1 = fl M w.im + 1 + M by ring, st_add hM, st_add hM]
      constructor <;> linarith [h1.1, h1.2]
    by_cases h1 : 0 < w.re
    · rw [fH w h1, fH _ (sh_pos h1), hFHp w h1]
    · by_cases h2 : w.im = st M (fl M w.im)
      · have h2' : (w + 2 * Real.pi * Complex.I).im = st M (fl M (w + 2 * Real.pi * Complex.I).im) := by rw [hflp, st_add hM, (im_shift w).1, ← h2]
        simp only [f]
        rw [if_neg (by rw [(im_shift w).2]; exact h1), if_pos h2', if_neg h1, if_pos h2, (im_shift w).2]
        by_cases h3 : w.re = 0
        · rw [if_pos h3, if_pos h3, map_zero]
        · rw [if_neg h3, if_neg h3, hflp, pg _ w (hline _ w h2 (lt_of_le_of_ne (not_lt.mp h1) h3)), pa, ← act_mul, ← act_mul]
          congr 2; group
      · have h3 := hflst w h2
        rw [fA _ w h3, fA _ _ (shA _ w h3), pf _ w h3]
  · intro w hw
    by_cases h1 : 0 < w.re
    · rw [fH w h1]; exact hFH.2 w h1
    · by_cases h2 : w.im = st M (fl M w.im)
      · have h3 : w.re ≠ 0 := hw.resolve_right fun h => h _ h2
        have h4 := lt_of_le_of_ne (not_lt.mp h1) h3
        simp only [f]
        rw [if_neg h1, if_pos h2, if_neg h3, P_act]
        exact (hgs _).2 w (hline _ w h2 h4)
      · have h3 := hflst w h2
        rw [fA _ w h3]; exact (hfs _).2 w h3
  · have h1 : Tendsto (fun w : ℂ => Complex.exp (w / D.h)) (comap Complex.re atTop) (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      have h2 : (0 : ℝ) < D.h := by exact_mod_cast hh
      have : (fun w : ℂ => ‖Complex.exp (w / D.h)‖) = fun w => Real.exp (w.re / D.h) := by
        funext w; rw [Complex.norm_exp, ← Complex.ofReal_natCast, Complex.div_ofReal_re]
      rw [this]
      exact Real.tendsto_exp_atTop.comp ((tendsto_comap (f := Complex.re) (x := atTop)).atTop_div_const h2)
    refine (hFa.comp h1).congr' ?_
    filter_upwards [(tendsto_comap (f := Complex.re) (x := atTop)).eventually_gt_atTop R1] with w hw
    simp only [Function.comp]
    rw [fH w (hR1.trans hw), hFHF' w hw]

theorem lift_limit' {l : Filter ℂ} {B : ℝ → Set ℂ} (hb : l.HasBasis (fun r => r < 0) B) (hc : ∀ r, IsPreconnected (B r)) (hne : ∀ r, (B r).Nonempty)
    {q f : ℂ → σ → ℂ} {q0 : σ → ℂ} (hq : Tendsto q l (𝓝 q0)) (hf : ∀ r < 0, D.IsLift (B r) q f) :
    ∃ y, D.P y = q0 ∧ Tendsto f l (𝓝 y) := by
  classical
  obtain ⟨U, hU, hdis⟩ := (D.fiber_finite q0).t2_separation
  have key : ∀ V : Set (σ → ℂ), IsOpen V → D.P ⁻¹' {q0} ⊆ V → ∃ r < 0, ∀ t ∈ B r, f t ∈ V := by
    intro V hV h
    obtain ⟨N, hN, hNV⟩ := D.tube hV h
    obtain ⟨r, hr, hb⟩ := hb.mem_iff.mp (hq hN)
    exact ⟨r, hr, fun t ht => hNV (by rw [Set.mem_preimage, (hf r hr).2 t ht]; exact hb ht)⟩
  obtain ⟨r, hr, h1⟩ := key (⋃ y ∈ D.P ⁻¹' {q0}, U y) (isOpen_biUnion fun y _ => (hU y).2)
    (fun y hy => Set.mem_biUnion hy (hU y).1)
  obtain ⟨t0, ht0'⟩ := hne r
  obtain ⟨y, hy, hty⟩ := Set.mem_iUnion₂.mp (h1 t0 ht0')
  let V' := ⋃ y' ∈ (D.P ⁻¹' {q0}) \ {y}, U y'
  have hV' : IsOpen V' := isOpen_biUnion fun y _ => (hU y).2
  have hd : Disjoint (U y) V' := by
    rw [Set.disjoint_iUnion₂_right]
    intro y' hy'
    exact hdis hy hy'.1 (Ne.symm hy'.2)
  have hsub : ∀ t ∈ B r, f t ∈ U y := by
    have hpre : IsPreconnected (f '' (B r)) := (hc r).image f (hf r hr).1
    have := hpre.subset_left_of_subset_union (hU y).2 hV' hd (by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨y', hy', hty'⟩ := Set.mem_iUnion₂.mp (h1 t ht)
      by_cases h : y' = y
      · left; rwa [← h]
      · right; exact Set.mem_biUnion (show y' ∈ (D.P ⁻¹' {q0}) \ {y} from ⟨hy', h⟩) hty') ⟨f t0, Set.mem_inter (Set.mem_image_of_mem f ht0') hty⟩
    exact fun t ht => this ⟨t, ht, rfl⟩
  refine ⟨y, hy, fun N hN => ?_⟩
  obtain ⟨N', hN'N, hN'o, hyN'⟩ := mem_nhds_iff.mp hN
  obtain ⟨r', hr', h2⟩ := key (N' ∪ V') (hN'o.union hV') (fun y' hy' => by
    by_cases h : y' = y
    · left; rwa [h]
    · right; exact Set.mem_biUnion (show y' ∈ (D.P ⁻¹' {q0}) \ {y} from ⟨hy', h⟩) (hU y').1)
  rw [mem_map]
  filter_upwards [hb.mem_of_mem hr, hb.mem_of_mem hr'] with t ht1 ht2
  exact hN'N ((h2 t ht2).resolve_right fun h => Set.disjoint_left.mp hd (hsub t ht1) h)

theorem qe_lim (p : σ → ℂ) (a b : ℝ) : Tendsto (D.qe p) (le a b) (𝓝 p) := by
  have h1 : Tendsto Complex.exp (le a b) (𝓝 0) := (Complex.tendsto_exp_comap_re_atBot).mono_left inf_le_left
  have h2 : Tendsto (fun w => p - Complex.exp w • D.e) (le a b) (𝓝 (p - (0 : ℂ) • D.e)) := tendsto_const_nhds.sub (h1.smul_const _)
  rwa [zero_smul, sub_zero] at h2

variable {M : ℕ} {a : ℤ → W} {p : σ → ℂ} {f : ℂ → σ → ℂ}

theorem WL.onA (h : D.WL M a p f) (hM : 1 ≤ M) (j : ℤ) : D.IsLift (strip (st M j) (st M (j + 1))) (D.qe p) f :=
  ⟨fun w hw => (h.an1 w (strip_ne hM hw)).continuousAt.continuousWithinAt, fun w hw => h.lift w (Or.inr (strip_ne hM hw))⟩

theorem WL.onH (h : D.WL M a p f) : D.IsLift {u | 0 < u.re} (D.qe p) f :=
  ⟨fun w hw => (h.an2 w hw).continuousAt.continuousWithinAt, fun w hw => h.lift w (Or.inl (ne_of_gt hw))⟩

theorem WL.onB (h : D.WL M a p f) (hM : 1 ≤ M) (j : ℤ) : D.IsLift (Bs M j) (D.qe p) (glu (D := D.toRp) M a f j) :=
  ⟨fun w hw => (h.toWeb.glu_an hM j hw).continuousAt.continuousWithinAt, fun w hw => by
    have := h.lift w (Or.inl (ne_of_lt hw.2))
    simp only [glu]; split_ifs
    · exact this
    · rw [P_act]; exact this⟩

/-- the limits at the centre -/
theorem WL.left (h : D.WL M a p f) (hM : 1 ≤ M) : ∃ Y : ℤ → σ → ℂ, (∀ j, D.P (Y j) = p) ∧
    (∀ j, Tendsto f (le (st M j) (st M (j + 1))) (𝓝 (Y j))) ∧ (∀ j, Y (j - 1) = D.act (a j) (Y j)) ∧ (∀ j, Y (j + M) = D.act D.c (Y j)) := by
  have h1 : ∀ j, ∃ y, D.P y = p ∧ Tendsto f (le (st M j) (st M (j + 1))) (𝓝 y) := fun j =>
    lift_limit' (le_basis _ _) (fun r => ((strip_convex _ _).inter (left_convex r)).isPreconnected) (fun r => le_ne (st_lt hM (lt_add_one j)) r)
      (qe_lim p _ _) fun r _ => (h.onA hM j).mono Set.inter_subset_left
  choose Y hY1 hY2 using h1
  refine ⟨Y, hY1, hY2, fun j => ?_, fun j => ?_⟩
  · have hlt : st M (j - 1) < st M (j + 1) := st_lt hM (by omega)
    obtain ⟨y, -, hy⟩ := lift_limit' (le_basis (st M (j - 1)) (st M (j + 1))) (fun r => ((strip_convex _ _).inter (left_convex r)).isPreconnected) (fun r => le_ne hlt r)
      (qe_lim (D := D) p _ _) fun r hr => (h.onB hM j).mono fun u hu => ⟨hu.1, lt_trans (show u.re < r from hu.2) hr⟩
    have e1 : Y (j - 1) = y := by
      haveI := le_neBot (st_lt hM (lt_add_one (j - 1)))
      refine tendsto_nhds_unique (hY2 (j - 1)) ((hy.mono_left (le_mono le_rfl (st_lt hM (by omega)).le)).congr' ?_)
      filter_upwards [(le_basis _ _).mem_of_mem (show (-1 : ℝ) < 0 by norm_num)] with u hu
      have : u.im < st M j := by have := hu.1.2; rwa [sub_add_cancel] at this
      exact if_pos this
    have e2 : D.act (a j) (Y j) = y := by
      haveI := le_neBot (st_lt hM (lt_add_one j))
      refine tendsto_nhds_unique (((D.act (a j)).continuous_of_finiteDimensional.tendsto _).comp (hY2 j)) ((hy.mono_left (le_mono (st_lt hM (by omega)).le le_rfl)).congr' ?_)
      filter_upwards [(le_basis _ _).mem_of_mem (show (-1 : ℝ) < 0 by norm_num)] with u hu
      exact if_neg (not_lt.mpr hu.1.1.le)
    rw [e1, e2]
  · haveI := le_neBot (st_lt hM (lt_add_one j))
    have h2 : Tendsto (fun w : ℂ => w + 2 * Real.pi * Complex.I) (le (st M j) (st M (j + 1))) (le (st M (j + M)) (st M (j + M + 1))) := by
      rw [(le_basis _ _).tendsto_iff (le_basis _ _)]
      intro r hr
      refine ⟨r, hr, fun w hw => ⟨⟨?_, ?_⟩, ?_⟩⟩
      · rw [(im_shift w).1, st_add hM]; linarith [hw.1.1]
      · rw [(im_shift w).1, show j + (M : ℤ) + 1 = j + 1 + M by ring, st_add hM]; linarith [hw.1.2]
      · rw [Set.mem_ofPred_eq, (im_shift w).2]; exact hw.2
    refine tendsto_nhds_unique ((hY2 (j + M)).comp h2) ((((D.act D.c).continuous_of_finiteDimensional.tendsto _).comp (hY2 j)).congr fun w => ?_)
    exact (h.per w).symm

/-- at a root of unity the jump fixes a point over the root -/
theorem WL.sing (h : D.WL M a p f) (hM : 1 ≤ M) (j : ℤ) : ∃ y, D.P y = D.qe p ⟨0, st M j⟩ ∧ D.act (a j) y = y := by
  set w0 : ℂ := ⟨0, st M j⟩
  have hqc : ContinuousAt (D.qe p) w0 := (qe_diff p).continuous.continuousAt
  have hl : st M (j - 1) < st M j := st_lt hM (by omega)
  have hu : st M j < st M (j + 1) := st_lt hM (by omega)
  have tw : ∀ (s1 s2 : ℝ) (A : Set ℂ), (∀ᶠ e : ℝ in 𝓝[>] 0, (⟨e * s1, st M j + e * s2⟩ : ℂ) ∈ A) →
      Tendsto (fun e : ℝ => (⟨e * s1, st M j + e * s2⟩ : ℂ)) (𝓝[>] 0) (𝓝[A] w0) := by
    intro s1 s2 A hA
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hA⟩
    have h2 : (fun e : ℝ => (⟨e * s1, st M j + e * s2⟩ : ℂ)) = fun e : ℝ => ((e * s1 : ℝ) : ℂ) + ((st M j + e * s2 : ℝ) : ℂ) * Complex.I := by
      funext e; exact (Complex.mk_eq_add_mul_I _ _)
    have h3 : Continuous (fun e : ℝ => (⟨e * s1, st M j + e * s2⟩ : ℂ)) := by rw [h2]; fun_prop
    have h4 := (h3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [w0] using h4
  have small : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ e < st M j - st M (j - 1) ∧ e < st M (j + 1) - st M j := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hl)), mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hu))] with e h1 h2 h3
    exact ⟨h1, h2, h3⟩
  let Am := strip (st M (j - 1)) (st M (j - 1 + 1))
  let Ap := strip (st M j) (st M (j + 1))
  have hjj : st M (j - 1 + 1) = st M j := by rw [sub_add_cancel]
  have mk : ∀ (s1 s2 : ℝ) (A : Set ℂ), (∀ e : ℝ, 0 < e → e < st M j - st M (j - 1) → e < st M (j + 1) - st M j → (⟨e * s1, st M j + e * s2⟩ : ℂ) ∈ A) →
      Tendsto (fun e : ℝ => (⟨e * s1, st M j + e * s2⟩ : ℂ)) (𝓝[>] 0) (𝓝[A] w0) := fun s1 s2 A hA =>
    tw s1 s2 A (by filter_upwards [small] with e he using hA e he.1 he.2.1 he.2.2)
  have t1 := mk 1 (-1) (Am ∩ {u | 0 < u.re}) (fun e h1 h2 h3 => ⟨⟨by change _ < st M j + e * (-1); linarith, by rw [hjj]; change st M j + e * (-1) < _; linarith⟩, by change 0 < e * 1; linarith⟩)
  have t2 := mk 1 1 (Ap ∩ {u | 0 < u.re}) (fun e h1 h2 h3 => ⟨⟨by change _ < st M j + e * 1; linarith, by change st M j + e * 1 < _; linarith⟩, by change 0 < e * 1; linarith⟩)
  have t3 := mk (-1) (-1) (Am ∩ Bs M j) (fun e h1 h2 h3 => ⟨⟨by change _ < st M j + e * (-1); linarith, by rw [hjj]; change st M j + e * (-1) < _; linarith⟩,
    ⟨by change _ < st M j + e * (-1); linarith, by change st M j + e * (-1) < _; linarith⟩, by change e * (-1) < 0; linarith⟩)
  have t4 := mk (-1) 1 (Ap ∩ Bs M j) (fun e h1 h2 h3 => ⟨⟨by change _ < st M j + e * 1; linarith, by change st M j + e * 1 < _; linarith⟩,
    ⟨by change _ < st M j + e * 1; linarith, by change st M j + e * 1 < _; linarith⟩, by change e * (-1) < 0; linarith⟩)
  have cl : ∀ {A : Set ℂ} {g : ℝ → ℂ}, Tendsto g (𝓝[>] 0) (𝓝[A] w0) → w0 ∈ closure A := fun h => mem_closure_iff_nhdsWithin_neBot.mpr h.neBot
  have mo : ∀ {A B : Set ℂ} {g : ℝ → ℂ}, Tendsto g (𝓝[>] 0) (𝓝[A] w0) → A ⊆ B → Tendsto g (𝓝[>] 0) (𝓝[B] w0) := fun h hs => h.mono_right (nhdsWithin_mono _ hs)
  have ev : ∀ {A : Set ℂ} {g : ℝ → ℂ}, Tendsto g (𝓝[>] 0) (𝓝[A] w0) → ∀ᶠ e in 𝓝[>] 0, g e ∈ A := fun h => (tendsto_nhdsWithin_iff.mp h).2
  obtain ⟨yh, hyh, th⟩ := D.lift_limit (right_convex 0) hqc (cl (mo t1 Set.inter_subset_right)) h.onH
  obtain ⟨ym, -, tm⟩ := D.lift_limit (strip_convex _ _) hqc (cl (mo t1 Set.inter_subset_left)) (h.onA hM (j - 1))
  obtain ⟨yp, -, tp⟩ := D.lift_limit (strip_convex _ _) hqc (cl (mo t2 Set.inter_subset_left)) (h.onA hM j)
  obtain ⟨yb, -, tb⟩ := D.lift_limit ((strip_convex _ _).inter (left_convex 0)) hqc (cl (mo t3 Set.inter_subset_right)) (h.onB hM j)
  have e1 : ym = yh := tendsto_nhds_unique (tm.comp (mo t1 Set.inter_subset_left)) (th.comp (mo t1 Set.inter_subset_right))
  have e2 : yp = yh := tendsto_nhds_unique (tp.comp (mo t2 Set.inter_subset_left)) (th.comp (mo t2 Set.inter_subset_right))
  have e3 : ym = yb := tendsto_nhds_unique (tm.comp (mo t3 Set.inter_subset_left)) ((tb.comp (mo t3 Set.inter_subset_right)).congr' (by
    filter_upwards [ev t3] with e he
    have : ((⟨e * (-1), st M j + e * (-1)⟩ : ℂ)).im < st M j := by have := he.1.2; rwa [hjj] at this
    exact if_pos this))
  have e4 : D.act (a j) yp = yb := tendsto_nhds_unique (((D.act (a j)).continuous_of_finiteDimensional.tendsto _).comp (tp.comp (mo t4 Set.inter_subset_left)))
    ((tb.comp (mo t4 Set.inter_subset_right)).congr' (by
    filter_upwards [ev t4] with e he
    exact if_neg (not_lt.mpr he.1.1.le)))
  exact ⟨yh, hyh, by rw [← e2, e4, ← e3, e1, e2]⟩

/-- the label of a point is unique -/
theorem WL.uniq {a' : ℤ → W} {f' : ℂ → σ → ℂ} (h : D.WL M a p f) (h' : D.WL M a' p f') (hM : 1 ≤ M) (hp : D.Rts M p) :
    a = a' ∧ (∀ j, ∀ w ∈ strip (st M j) (st M (j + 1)), f w = f' w) := by
  have hHQ : ∀ u ∈ {u : ℂ | 0 < u.re}, D.qe p u ∈ D.Q := fun u hu => qe_Q hM hp (Or.inl (ne_of_gt hu))
  obtain ⟨g, hg⟩ := D.lift_unique (right_convex 0).isPreconnected ⟨1, by change (0 : ℝ) < (1 : ℂ).re; simp⟩ hHQ h.onH h'.onH
  have hg1 : g = 1 := by
    refine D.v1_reg g ?_
    have h1 : Tendsto (fun w : ℂ => (f' w - Complex.exp (w / D.h) • D.v1) - D.act g (f w - Complex.exp (w / D.h) • D.v1)) (comap Complex.re atTop) (𝓝 (0 - D.act g 0)) :=
      h'.asym.sub (((D.act g).continuous_of_finiteDimensional.tendsto _).comp h.asym)
    rw [map_zero, sub_zero] at h1
    have h2 : Tendsto (fun x : ℝ => ((x : ℝ) : ℂ)) atTop (comap Complex.re atTop) := by
      rw [tendsto_comap_iff]; exact tendsto_id.congr fun x => (Complex.ofReal_re x).symm
    have h3 := h1.comp h2
    have h4 : Tendsto (fun x : ℝ => D.act g D.v1 - D.v1) atTop (𝓝 ((0 : ℂ) • 0)) := by
      have h5 : Tendsto (fun x : ℝ => Complex.exp (-((x : ℂ) / D.h))) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hh : (0 : ℝ) < D.h := by exact_mod_cast D.h_pos
        have : (fun x : ℝ => ‖Complex.exp (-((x : ℂ) / D.h))‖) = fun x : ℝ => Real.exp (-(x / D.h)) := by
          funext x; rw [Complex.norm_exp]; congr 1
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_div, ← Complex.ofReal_neg, Complex.ofReal_re]
        rw [this]
        exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const hh)
      refine (h5.smul h3).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      simp only [Function.comp]
      rw [hg x (by change 0 < ((x : ℝ) : ℂ).re; rwa [Complex.ofReal_re]), map_sub, sub_sub_sub_cancel_left, map_smul, ← smul_sub, smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul]
    rw [smul_zero] at h4
    exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h4)
  have hH : ∀ u : ℂ, 0 < u.re → f u = f' u := fun u hu => by rw [hg u hu, hg1, act_one]
  have hmid : ∀ j, st M j < (st M j + st M (j + 1)) / 2 ∧ (st M j + st M (j + 1)) / 2 < st M (j + 1) := fun j => by
    have := st_lt hM (lt_add_one j); constructor <;> linarith
  have hA : ∀ j, ∀ w ∈ strip (st M j) (st M (j + 1)), f w = f' w := fun j =>
    lift_eq (strip_convex _ _).isPreconnected (fun u hu => qe_Q hM hp (Or.inr (strip_ne hM hu))) (h.onA hM j) (h'.onA hM j)
      (u0 := ⟨1, (st M j + st M (j + 1)) / 2⟩) (hmid j) (hH _ (by change (0 : ℝ) < 1; norm_num))
  refine ⟨funext fun j => ?_, hA⟩
  let lo : ℂ := ⟨-1, (st M (j - 1) + st M (j - 1 + 1)) / 2⟩
  let up : ℂ := ⟨-1, (st M j + st M (j + 1)) / 2⟩
  have hlo : lo ∈ strip (st M (j - 1)) (st M (j - 1 + 1)) := hmid (j - 1)
  have hup : up ∈ strip (st M j) (st M (j + 1)) := hmid j
  have hneg : (-1 : ℝ) < 0 := by norm_num
  have hlo' : lo.im < st M j := by have := hlo.2; rwa [sub_add_cancel] at this
  have hup' : ¬ up.im < st M j := not_lt.mpr hup.1.le
  have hloB : lo ∈ Bs M j := ⟨⟨hlo.1, hlo'.trans (st_lt hM (by omega))⟩, hneg⟩
  have hupB : up ∈ Bs M j := ⟨⟨(st_lt hM (by omega)).trans hup.1, hup.2⟩, hneg⟩
  have hBQ : ∀ u ∈ Bs M j, D.qe p u ∈ D.Q := fun u hu => qe_Q hM hp (Or.inl (ne_of_lt hu.2))
  have h1 := lift_eq ((strip_convex _ _).inter (left_convex 0)).isPreconnected hBQ (h.onB hM j) (h'.onB hM j) hloB (by
    simp only [glu]; rw [if_pos hlo', if_pos hlo', hA _ lo hlo]) up hupB
  simp only [glu] at h1
  rw [if_neg hup', if_neg hup', hA _ up hup] at h1
  exact D.act_unique (hBQ up hupB) ((h'.onA hM j).2 up hup) h1

variable (D)

theorem cod_c : D.cod D.c = Fintype.card σ := by
  have : D.fixS D.c = ⊥ := by rw [eq_bot_iff]; intro x hx; exact D.c_fix x (D.mem_fixS.mp hx)
  rw [cod, this, finrank_bot, Nat.sub_zero]

variable {D}

/-- the label is a reduced factorization, and the fixed space of `x` is the fixed space of the stabilizer of the centre -/
theorem WL.len (h : D.WL M a p f) (hM : 1 ≤ M) {Y : ℤ → σ → ℂ} (hP : ∀ j, D.P (Y j) = p) (hY : ∀ j, Y (j - 1) = D.act (a j) (Y j))
    (hYM : ∀ j, Y (j + M) = D.act D.c (Y j)) :
    D.act (pr a M * D.c) (Y 0) = Y 0 ∧ D.fixS (pr a M * D.c) = D.Fx (Y 0) ∧
    D.cod (pr a M * D.c) + ∑ i ∈ Finset.range M, D.cod (a (i + 1)) = Fintype.card σ := by
  classical
  have h0 : ∀ k : ℕ, D.act (pr a k) (Y k) = Y 0 := by
    intro k
    induction k with
    | zero => rw [pr, act_one]; rfl
    | succ k ih =>
      have := hY (k + 1)
      rw [add_sub_cancel_right] at this
      rw [pr, act_mul]; push_cast; rw [← this, ih]
  have hx : D.act (pr a M * D.c) (Y 0) = Y 0 := by
    have := hYM 0
    rw [zero_add] at this
    rw [act_mul, ← this, h0]
  have hle : D.Fx (Y 0) ≤ D.fixS (pr a M * D.c) := fun u hu => D.mem_fixS.mpr (hu _ hx)
  have hFle : ∀ y, finrank ℂ (D.Fx y) ≤ Fintype.card σ := fun y => by
    have := Submodule.finrank_le (D.Fx y); rwa [finrank_fintype_fun_eq_card] at this
  have hK0 : D.cod (pr a M * D.c) ≤ finrank ℂ (D.K p 0) := by
    rw [D.K_finrank (y := Y 0) (by rw [hP, zero_smul, sub_zero]), cod]
    have := Submodule.finrank_mono hle; omega
  let ω : ℕ → ℂ := fun i => Complex.exp (⟨0, st M ((i : ℤ) + 1)⟩ : ℂ)
  have hKj : ∀ i : ℕ, D.cod (a ((i : ℤ) + 1)) ≤ finrank ℂ (D.K p (ω i)) := by
    intro i
    obtain ⟨y, hy1, hy2⟩ := h.sing hM ((i : ℤ) + 1)
    rw [D.K_finrank (y := y) hy1, cod]
    have : D.Fx y ≤ D.fixS (a ((i : ℤ) + 1)) := fun u hu => D.mem_fixS.mpr (hu _ hy2)
    have := Submodule.finrank_mono this; omega
  have hinj : Set.InjOn ω (Finset.range M : Set ℕ) := by
    intro i hi i' hi' he
    rw [Finset.coe_range, Set.mem_Iio] at hi hi'
    simp only [ω] at he
    rw [Complex.exp_eq_exp_iff_exists_int] at he
    obtain ⟨n, hn⟩ := he
    have e2 := congrArg Complex.im hn
    simp at e2
    have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    have hpi := Real.pi_pos
    unfold st at e2
    push_cast at e2
    have e3 : (i : ℝ) = i' + n * M := by
      field_simp at e2
      linarith
    have e4 : (i : ℤ) = i' + n * M := by exact_mod_cast e3
    have : n = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hh | hh
      · have : n * M ≤ -1 * M := Int.mul_le_mul_of_nonneg_right (by omega) (by omega); omega
      · have : 1 * (M : ℤ) ≤ n * M := Int.mul_le_mul_of_nonneg_right (by omega) (by omega); omega
    rw [this] at e4; omega
  have h0n : (0 : ℂ) ∉ (Finset.range M).image ω := by
    intro h; obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h; exact Complex.exp_ne_zero _ hi
  have hsum := D.K_sum_le p (insert 0 ((Finset.range M).image ω))
  rw [Finset.sum_insert h0n, Finset.sum_image hinj] at hsum
  have h1 : Fintype.card σ ≤ D.cod (pr a M * D.c) + ∑ i ∈ Finset.range M, D.cod (a (i + 1)) := by
    have e : D.c = (pr a M)⁻¹ * (pr a M * D.c) := by group
    have := D.cod_mul (pr a M)⁻¹ (pr a M * D.c)
    rw [← e, cod_c, cod_inv] at this
    have := D.cod_pr a M; omega
  have h2 : ∑ i ∈ Finset.range M, D.cod (a (i + 1)) ≤ ∑ i ∈ Finset.range M, finrank ℂ (D.K p (ω i)) := Finset.sum_le_sum fun i _ => hKj i
  refine ⟨hx, ?_, by omega⟩
  have h3 : D.cod (pr a M * D.c) = finrank ℂ (D.K p 0) := by omega
  rw [D.K_finrank (y := Y 0) (by rw [hP, zero_smul, sub_zero]), cod] at h3
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have := hFle (Y 0); have := D.fix_le (pr a M * D.c); omega

end CDat

end

section

namespace CDat

open Rp

variable {W : Type} [Group W] [Fintype W] {D : CDat σ W}

theorem inv_p (j : σ) : ∀ w x, eval (D.act w x) (D.p j) = eval x (D.p j) := fun w x => congrFun (D.P_act w x) j

theorem WL.bdd {M : ℕ} (hM : 1 ≤ M) {a : ℤ → W} {p : σ → ℂ} {f : ℂ → σ → ℂ} (h : D.WL M a p f) (R : ℝ) :
    ∃ C, ∀ w : ℂ, Complex.exp w ^ M ≠ 1 → ‖Complex.exp w‖ ≤ R → ‖f w‖ ≤ C := by
  have h1 := D.isProperMap_P.isCompact_preimage (isCompact_closedBall (0 : σ → ℂ) (‖p‖ + R * ‖D.e‖))
  obtain ⟨C, hC⟩ := h1.isBounded.exists_norm_le
  refine ⟨C, fun w hw hR => hC _ ?_⟩
  rw [Set.mem_preimage, h.lift w ((ns_iff hM w).mpr hw), mem_closedBall_zero_iff]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul]; gcongr

/-- Lemma 9: the label determines the point -/
theorem WL.inj {M : ℕ} (hM : 1 ≤ M) {a : ℤ → W} {p p' : σ → ℂ} {f f' : ℂ → σ → ℂ} (h : D.WL M a p f) (h' : D.WL M a p' f') : p = p' := by
  let g : ℂ → σ → ℂ := fun w => f w - f' w
  have hg : D.Web M a g := by
    refine ⟨fun w hw => (h.an1 w hw).sub (h'.an1 w hw), fun w hw => (h.an2 w hw).sub (h'.an2 w hw), fun j w h1 h2 => ?_, fun w => ?_⟩
    · refine ((h.an3 j w h1 h2).sub (h'.an3 j w h1 h2)).congr (Eventually.of_forall fun u => ?_)
      simp only [g, Pi.sub_apply]; split_ifs
      · rfl
      · rw [map_sub]
    · simp only [g]; rw [h.per, h'.per, map_sub]
  have hg0 : Tendsto g (comap Complex.re atTop) (𝓝 0) := by
    have := h.asym.sub h'.asym
    rw [sub_zero] at this
    exact this.congr fun w => by simp only [g]; abel
  have key : ∀ j, ∀ w, Complex.exp w ^ M ≠ 1 → eval (g w) (D.p j) = 0 := by
    intro j
    obtain ⟨Φ, h1, h2⟩ := desc hM (G := fun w => eval (g w) (D.p j)) (hg.inv_diff hM (D.p j) (inv_p j))
      (fun w => by beta_reduce; rw [hg.per]; exact inv_p j _ _) (by
      intro z0 _
      obtain ⟨C, hC⟩ := h.bdd hM (‖z0‖ + 1)
      obtain ⟨C', hC'⟩ := h'.bdd hM (‖z0‖ + 1)
      have hcomp := (isCompact_closedBall (0 : σ → ℂ) (C + C')).image (MvPolynomial.continuous_eval (D.p j))
      obtain ⟨C2, hC2⟩ := hcomp.isBounded.exists_norm_le
      have hS : ({z : ℂ | z ^ M = 1} \ {z0}).Finite := by
        have : {z : ℂ | z ^ M = 1} ⊆ ((Polynomial.nthRoots M (1 : ℂ)).toFinset : Set ℂ) := fun z hz => by
          simp [Polynomial.mem_nthRoots (by omega : 0 < M)]; exact hz
        exact ((Finset.finite_toSet _).subset this).subset Set.diff_subset
      refine ⟨C2, ?_⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z0 one_pos),
        mem_nhdsWithin_of_mem_nhds (hS.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)] with z hz1 hz2 hz3 w hw
      have hw1 : Complex.exp w ^ M ≠ 1 := fun h => hz3 ⟨by rw [← hw]; exact h, hz1⟩
      have hw2 : ‖Complex.exp w‖ ≤ ‖z0‖ + 1 := by
        rw [hw]; rw [Metric.mem_ball, dist_eq_norm] at hz2
        have := norm_add_le (z - z0) z0; rw [sub_add_cancel] at this; linarith
      refine hC2 _ ⟨g w, ?_, rfl⟩
      rw [mem_closedBall_zero_iff]
      exact (norm_sub_le _ _).trans (add_le_add (hC w hw1 hw2) (hC' w hw1 hw2)))
    have h3 : Tendsto Φ (Bornology.cobounded ℂ) (𝓝 0) := by
      refine desc_lim hM h2 ?_
      have h4 := ((MvPolynomial.continuous_eval (D.p j)).tendsto 0).comp hg0
      rwa [show eval 0 (D.p j) = 0 from congrFun D.P_zero j] at h4
    intro w hw
    have h5 := h2 w hw
    rw [entire_zero h1 h3] at h5; exact h5.symm
  have h1 : Complex.exp (1 : ℂ) ^ M ≠ 1 := (ns_iff hM 1).mp (Or.inl (by simp))
  have h2 : g 1 = 0 := D.P_eq_zero (funext fun j => key j 1 h1)
  have h3 := h.lift 1 (Or.inl (by simp))
  rw [sub_eq_zero.mp h2, h'.lift 1 (Or.inl (by simp))] at h3
  exact (sub_left_injective h3).symm

/-- `exp (2 pi i / (M h))` -/
noncomputable def th (D : CDat σ W) (M : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((M : ℂ) * D.h))

/-- Lemma 12: rotation of the labels -/
theorem WL.rot {M : ℕ} (hM : 1 ≤ M) {a : ℤ → W} {p : σ → ℂ} {f : ℂ → σ → ℂ} (h : D.WL M a p f) :
    D.WL M (fun j => a (j + 1)) (D.sc (D.th M)⁻¹ p) (fun w => (D.th M)⁻¹ • f (w + (st M 1 : ℝ) * Complex.I)) := by
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hh0 : (D.h : ℂ) ≠ 0 := by exact_mod_cast D.h_pos.ne'
  have hth : D.th M ≠ 0 := Complex.exp_ne_zero _
  have hst1 : ((st M 1 : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I / M := by unfold st; push_cast; ring
  have im1 : ∀ w : ℂ, (w + (st M 1 : ℝ) * Complex.I).im = w.im + st M 1 := fun w => by simp
  have re1 : ∀ w : ℂ, (w + (st M 1 : ℝ) * Complex.I).re = w.re := fun w => by simp
  have stp : ∀ j, st M (j + 1) = st M j + st M 1 := fun j => by unfold st; push_cast; ring
  have hsh : ∀ w : ℂ, AnalyticAt ℂ (fun w : ℂ => w + (st M 1 : ℝ) * Complex.I) w := fun w => by fun_prop
  have hthh : D.th M ^ D.h = Complex.exp ((st M 1 : ℝ) * Complex.I) := by
    rw [th, ← Complex.exp_nat_mul, hst1]; congr 1; field_simp
  refine ⟨⟨fun w hw => ?_, fun w hw => ?_, fun j w h1 h2 => ?_, fun w => ?_⟩, fun w hw => ?_, ?_⟩
  · have h1 := (h.an1 (w + (st M 1 : ℝ) * Complex.I) (fun j hj => hw (j - 1) (by
      have := stp (j - 1); rw [sub_add_cancel] at this; rw [im1] at hj; linarith)))
    exact AnalyticAt.const_smul (c := (D.th M)⁻¹) (AnalyticAt.comp (x := w) (f := fun w : ℂ => w + (st M 1 : ℝ) * Complex.I) h1 (hsh w))
  · have h1 := h.an2 (w + (st M 1 : ℝ) * Complex.I) (by rw [re1]; exact hw)
    exact AnalyticAt.const_smul (c := (D.th M)⁻¹) (AnalyticAt.comp (x := w) (f := fun w : ℂ => w + (st M 1 : ℝ) * Complex.I) h1 (hsh w))
  · have h3 := h.an3 (j + 1) (w + (st M 1 : ℝ) * Complex.I) (by rw [im1, stp, h1]) (by rw [re1]; exact h2)
    have h4 := (AnalyticAt.comp (x := w) (f := fun w : ℂ => w + (st M 1 : ℝ) * Complex.I) h3 (hsh w)).const_smul (c := (D.th M)⁻¹)
    refine h4.congr (Eventually.of_forall fun u => ?_)
    simp only [Pi.smul_apply, Function.comp, im1, stp, add_lt_add_iff_right]
    split_ifs
    · rfl
    · rw [map_smul]
  · beta_reduce
    rw [show w + 2 * Real.pi * Complex.I + (st M 1 : ℝ) * Complex.I = w + (st M 1 : ℝ) * Complex.I + 2 * Real.pi * Complex.I by ring, h.per, map_smul]
  · beta_reduce
    rw [P_smul, h.lift _ (by
      rw [im1, re1]
      exact hw.imp id fun h j hj => h (j - 1) (by have := stp (j - 1); rw [sub_add_cancel] at this; linarith))]
    unfold qe
    rw [sub_eq_add_neg, ← neg_smul, sc_line, sub_eq_add_neg, ← neg_smul]
    congr 2
    rw [Complex.exp_add, ← hthh, inv_pow]; field_simp
  · have h1 : Tendsto (fun w : ℂ => w + (st M 1 : ℝ) * Complex.I) (comap Complex.re atTop) (comap Complex.re atTop) := by
      rw [tendsto_comap_iff]
      exact tendsto_comap.congr fun w => (re1 w).symm
    have h2 := (h.asym.comp h1).const_smul (D.th M)⁻¹
    rw [smul_zero] at h2
    refine h2.congr fun w => ?_
    simp only [Function.comp]
    rw [smul_sub, smul_smul]; congr 2
    rw [add_div, Complex.exp_add, th, ← Complex.exp_neg, mul_comm, mul_assoc, ← Complex.exp_add]
    have : ((st M 1 : ℝ) : ℂ) * Complex.I / D.h + -(2 * Real.pi * Complex.I / (M * D.h)) = 0 := by rw [hst1]; field_simp; ring
    rw [this, Complex.exp_zero, mul_one]

end CDat

end

section

namespace CDat

open Rp

variable {W : Type} [Group W] [Fintype W] {D : CDat σ W} {M : ℕ} {a : ℤ → W}

/-- no root of the pencil outside the marked points -/
theorem WL.rts (hM : 1 ≤ M) {p : σ → ℂ} {f : ℂ → σ → ℂ} (h : D.WL M a p f) : D.Rts M p := by
  intro z0 hz
  by_contra hne
  have hz0 : z0 ≠ 0 := fun h => hne (by rw [h, zero_mul])
  have hzM : z0 ^ M ≠ 1 := fun h => hne (by rw [h, sub_self, mul_zero])
  set w0 := Complex.log z0
  have he : Complex.exp w0 = z0 := Complex.exp_log hz0
  have hw0 := (ns_iff hM w0).mpr (by rwa [he])
  -- an analytic local lift
  have hF : ∃ F : ℂ → σ → ℂ, AnalyticAt ℂ F w0 ∧ ∀ᶠ u in 𝓝 w0, D.P (F u) = D.qe p u := by
    have ho : ∀ᶠ u in 𝓝 w0, Complex.exp u ^ M ≠ 1 := by
      have : Continuous fun u : ℂ => Complex.exp u ^ M := by fun_prop
      exact this.continuousAt.eventually_ne (by rwa [he])
    have hl : ∀ᶠ u in 𝓝 w0, D.P (f u) = D.qe p u := ho.mono fun u hu => h.lift u ((ns_iff hM u).mpr hu)
    by_cases h1 : ∀ j, w0.im ≠ st M j
    · exact ⟨f, h.an1 w0 h1, hl⟩
    · push Not at h1
      obtain ⟨j, hj⟩ := h1
      rcases lt_or_gt_of_ne (hw0.resolve_right fun h => h j hj) with h3 | h3
      · refine ⟨_, h.an3 j w0 hj h3, hl.mono fun u hu => ?_⟩
        beta_reduce; split_ifs
        · exact hu
        · rw [P_act]; exact hu
      · exact ⟨f, h.an2 w0 h3, hl⟩
  obtain ⟨F, hF1, hF2⟩ := hF
  have hP0 : D.P (F w0) = p - z0 • D.e := by rw [hF2.self_of_nhds, qe, he]
  have hd := (hasStrictFDerivAt_P (D := D) (F w0)).hasFDerivAt.comp_hasDerivAt w0 hF1.differentiableAt.hasDerivAt
  have hd2 : HasDerivAt (D.qe p) (-(z0 • D.e)) w0 := by
    have := ((Complex.hasDerivAt_exp w0).smul_const D.e).const_sub p
    rwa [he] at this
  have hd3 := hd.unique (hd2.congr_of_eventuallyEq hF2)
  have h6 : D.J (F w0) *ᵥ deriv F w0 = -(z0 • D.e) := hd3
  have h7 := D.e_im (y := F w0) (u := -(z0⁻¹ • deriv F w0)) (by rw [mulVec_neg, mulVec_smul, h6, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hz0, one_smul])
  rw [hP0] at h7; exact hz h7

end CDat

end

end NCL.CRG

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder

namespace NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

section

namespace Rp

variable {W : Type} [Group W] [Fintype W] (D : Rp σ W)

theorem R_det (g : W) : IsUnit (D.R g).det := by
  have := congrArg Matrix.det (D.R_mul g g⁻¹)
  rw [mul_inv_cancel, R_one, det_one, det_mul] at this
  exact IsUnit.of_mul_eq_one _ this.symm

theorem R_pow (g : W) (k : ℕ) : D.R (g ^ k) = D.R g ^ k := map_pow D.ρ g k

theorem R_det_pow (g : W) : (D.R g).det ^ Fintype.card W = 1 := by
  rw [← det_pow, ← R_pow, pow_card_eq_one, R_one, det_one]

theorem R_R (x y : W) (A : Matrix σ σ ℂ) : D.R x * (D.R y * A) = D.R (x * y) * A := by
  rw [Rp.R_mul, Matrix.mul_assoc]

/-- a frame over the open set `U` -/
structure FrOK (M : ℕ) (a : ℤ → W) (U : Set ℂ) (F : ℂ → Matrix σ σ ℂ) : Prop where
  per : ∀ w, F (w + 2 * Real.pi * Complex.I) = D.R D.c * F w
  an : ∀ w0, Complex.exp w0 ∈ U → Complex.exp w0 ^ M ≠ 1 → AnM (fun u => D.R (lf M a w0 u) * F u) w0
  det : ∀ w, IsUnit (F w).det

variable {D} {M : ℕ} {a : ℤ → W}

theorem a_addM (ha : ∀ j, a (j + M) = D.c * a j * D.c⁻¹) (j n : ℤ) : a (j + n * M) = D.c ^ n * a j * (D.c ^ n)⁻¹ := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => rw [show j + ((k : ℤ) + 1) * M = j + k * M + M by ring, ha, ih, _root_.zpow_add_one]; group
  | pred k ih =>
    have := ha (j + (-(k : ℤ) - 1) * M)
    rw [show j + (-(k : ℤ) - 1) * M + M = j + -(k : ℤ) * M by ring, ih] at this
    have h2 : a (j + (-(k : ℤ) - 1) * M) = D.c⁻¹ * (D.c ^ (-(k : ℤ)) * a j * (D.c ^ (-(k : ℤ)))⁻¹) * D.c := by rw [this]; group
    rw [h2]; group

theorem lf_shift (hM : 1 ≤ M) (ha : ∀ j, a (j + M) = D.c * a j * D.c⁻¹) (w u : ℂ) (n : ℤ) :
    lf M a (w + n * (2 * Real.pi * Complex.I)) (u + n * (2 * Real.pi * Complex.I)) = D.c ^ n * lf M a w u * (D.c ^ n)⁻¹ := by
  have e1 : ∀ w : ℂ, (w + n * (2 * Real.pi * Complex.I)).im = w.im + 2 * Real.pi * n := fun w => by simp; ring
  have e2 : (w + n * (2 * Real.pi * Complex.I)).re = w.re := by simp
  simp only [lf, e1, e2, fl_addM hM, st_addM hM, add_left_inj, add_lt_add_iff_right, a_addM ha]
  split_ifs
  · rfl
  · group

/-- extension of a frame on a strip to all translates -/
noncomputable def ex (D : Rp σ W) (α : ℝ) (Φ : ℂ → Matrix σ σ ℂ) (w : ℂ) : Matrix σ σ ℂ :=
  D.R (D.c ^ ⌊(w.im - α) / (2 * Real.pi)⌋) * Φ (w - ⌊(w.im - α) / (2 * Real.pi)⌋ * (2 * Real.pi * Complex.I))

theorem ex_eq {α β : ℝ} (hβ : β ≤ α + 2 * Real.pi) (Φ : ℂ → Matrix σ σ ℂ) {w : ℂ} (hw : w ∈ strip α β) (n : ℤ) :
    ex D α Φ (w + n * (2 * Real.pi * Complex.I)) = D.R (D.c ^ n) * Φ w := by
  rw [ex, ex_fl hβ hw, add_sub_cancel_right]

theorem ex_eq0 {α β : ℝ} (hβ : β ≤ α + 2 * Real.pi) (Φ : ℂ → Matrix σ σ ℂ) {w : ℂ} (hw : w ∈ strip α β) : ex D α Φ w = Φ w := by
  have := ex_eq (D := D) hβ Φ hw 0
  simpa [R_one] using this

theorem ex_ok (hM : 1 ≤ M) (ha : ∀ j, a (j + M) = D.c * a j * D.c⁻¹) {α β : ℝ} (hβ : β ≤ α + 2 * Real.pi) {Φ : ℂ → Matrix σ σ ℂ}
    (h1 : ∀ w0 ∈ strip α β, Complex.exp w0 ^ M ≠ 1 → AnM (fun u => D.R (lf M a w0 u) * Φ u) w0) (h2 : ∀ w, IsUnit (Φ w).det) :
    D.FrOK M a (Complex.exp '' strip α β) (ex D α Φ) := by
  have hpi := Real.pi_pos
  refine ⟨fun w => ?_, fun w0 hw hns => ?_, fun w => ?_⟩
  · have e1 : ((w + 2 * Real.pi * Complex.I).im - α) / (2 * Real.pi) = (w.im - α) / (2 * Real.pi) + 1 := by
      rw [(im_shift w).1]; field_simp; ring
    simp only [ex]
    rw [e1, Int.floor_add_one, R_R, ← _root_.zpow_one_add, add_comm (1 : ℤ)]
    congr 2; push_cast; ring
  · obtain ⟨w', hw', he⟩ := hw
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he.symm
    subst hn
    have h3 : AnM (fun u => D.R (D.c ^ n) * (D.R (lf M a w' (u - n * (2 * Real.pi * Complex.I))) * Φ (u - n * (2 * Real.pi * Complex.I)))) (w' + n * (2 * Real.pi * Complex.I)) := by
      refine (AnM.const _ _).mul ?_
      have := h1 w' hw' (by rwa [he])
      refine AnM.comp (F := fun u => D.R (lf M a w' u) * Φ u) (g := fun u => u - n * (2 * Real.pi * Complex.I)) ?_ (by fun_prop)
      rw [add_sub_cancel_right]; exact this
    refine h3.congr ?_
    have h4 : ∀ᶠ u in 𝓝 (w' + n * (2 * Real.pi * Complex.I)), u - n * (2 * Real.pi * Complex.I) ∈ strip α β := by
      have hc : Continuous fun u : ℂ => u - n * (2 * Real.pi * Complex.I) := by fun_prop
      refine hc.continuousAt.eventually_mem ((strip_open α β).mem_nhds ?_)
      rw [add_sub_cancel_right]; exact hw'
    filter_upwards [h4] with u hu
    have h5 := ex_eq (D := D) hβ Φ hu n
    have h6 := lf_shift hM ha w' (u - n * (2 * Real.pi * Complex.I)) n
    rw [sub_add_cancel] at h5 h6
    rw [h5, h6, R_R, R_R]
    congr 2; group
  · rw [ex, det_mul]; exact (D.R_det _).mul (h2 _)

theorem PhE_an (hM : 1 ≤ M) (j : ℤ) {C : Matrix σ σ ℂ} {t : σ → ℝ}
    (hs : D.R (a j)⁻¹ * C = C * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * t k))) :
    ∀ w0 ∈ strip (st M j - Real.pi / M) (st M j + Real.pi / M), Complex.exp w0 ^ M ≠ 1 →
      AnM (fun u => D.R (lf M a w0 u) * PhE C t ⟨0, st M j⟩ u) w0 := by
  intro w0 hw hns
  have hns := (ns_iff hM w0).mpr hns
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hpi := Real.pi_pos
  have stp : ∀ j, st M (j + 1) = st M j + 2 * Real.pi / M := fun j => by unfold st; push_cast; field_simp
  have hhalf : 2 * Real.pi / M = Real.pi / M + Real.pi / M := by ring
  have hpM : 0 < Real.pi / M := by positivity
  have hfl : w0.im = st M (fl M w0.im) → fl M w0.im = j := by
    intro h
    rcases lt_trichotomy (fl M w0.im) j with h' | h' | h'
    · have : st M (fl M w0.im + 1) ≤ st M j := by
        rcases eq_or_lt_of_le (Int.add_one_le_iff.mpr h') with e | e
        · rw [e]
        · exact (st_lt hM e).le
      rw [stp, ← h] at this; linarith [hw.1]
    · exact h'
    · have : st M (j + 1) ≤ st M (fl M w0.im) := by
        rcases eq_or_lt_of_le (Int.add_one_le_iff.mpr h') with e | e
        · rw [e]
        · exact (st_lt hM e).le
      rw [stp, ← h] at this; linarith [hw.2]
  have him : ∀ u : ℂ, (u - (⟨0, st M j⟩ : ℂ)).im = u.im - st M j := fun u => by simp
  have hre : ∀ u : ℂ, (u - (⟨0, st M j⟩ : ℂ)).re = u.re := fun u => by simp
  have main : (w0 - (⟨0, st M j⟩ : ℂ)) ∈ Complex.slitPlane → AnM (fun u => PhE C t ⟨0, st M j⟩ u) w0 := fun h =>
    (AnM.const _ _).mul (AnM.diag fun k => by simpa using an_el (t k) 0 h)
  by_cases h1 : w0.im = st M j
  · have h2 : w0.re ≠ 0 := hns.resolve_right fun h => h j h1
    rcases lt_or_gt_of_ne h2 with h3 | h3
    · have hj : fl M w0.im = j := (fl_iff hM _ _).mpr ⟨h1.ge, by rw [h1]; exact st_lt hM (lt_add_one j)⟩
      have h4 : AnM (fun u => C * diagonal (fun k => Complex.exp (t k * (Complex.log (-(u - (⟨0, st M j⟩ : ℂ))) - Real.pi * Complex.I)))) w0 := by
        refine (AnM.const _ _).mul (AnM.diag fun k => an_eln (t k) (Real.pi * Complex.I) ?_)
        left; rw [Complex.neg_re, hre]; linarith
      refine h4.congr ?_
      have h5 : ∀ᶠ u : ℂ in 𝓝 w0, u.re < 0 := (left_open 0).mem_nhds h3
      filter_upwards [h5] with u hu
      have hlf : lf M a w0 u = if u.im < st M j then 1 else a j := by
        rw [lf, hj]; split_ifs with a1 a2 a2
        · exact absurd a2 a1.2.2
        · rfl
        · rfl
        · exact absurd ⟨h1, h3, a2⟩ a1
      rw [hlf, PhE]
      split_ifs with h6
      · rw [R_one, one_mul]; congr 2; funext k; congr 2
        apply Complex.ext
        · simp only [Complex.log_re, Complex.sub_re, norm_neg]; simp
        · have h7 : (u - (⟨0, st M j⟩ : ℂ)).im < 0 := by rw [him]; linarith
          rw [Complex.sub_im, Complex.log_im, Complex.log_im, Complex.arg_neg_eq_arg_add_pi_of_im_neg h7]; simp
      · have h8 : D.R (a j) * C = C * diagonal (fun k => Complex.exp (-(2 * Real.pi * Complex.I * t k))) := by
          have e1 : D.R (a j) * (D.R (a j)⁻¹ * C) = C := by rw [← mul_assoc, ← Rp.R_mul, mul_inv_cancel, R_one, one_mul]
          rw [hs, ← mul_assoc] at e1
          conv_rhs => rw [← e1]
          rw [mul_assoc, diagonal_mul_diagonal]
          have : (fun k => Complex.exp (2 * Real.pi * Complex.I * t k) * Complex.exp (-(2 * Real.pi * Complex.I * t k))) = fun _ : σ => (1 : ℂ) := by
            funext k; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
          rw [this, diagonal_one, mul_one]
        rw [← mul_assoc, h8, mul_assoc, diagonal_mul_diagonal]; congr 2; funext k
        rw [← Complex.exp_add]; congr 1
        have h9 : Complex.log (u - (⟨0, st M j⟩ : ℂ)) = Complex.log (-(u - (⟨0, st M j⟩ : ℂ))) + Real.pi * Complex.I := by
          have hv : (u - (⟨0, st M j⟩ : ℂ)).re < 0 := by rw [hre]; exact hu
          have hv2 : 0 ≤ (u - (⟨0, st M j⟩ : ℂ)).im := by rw [him]; linarith
          apply Complex.ext
          · simp only [Complex.log_re, Complex.add_re, norm_neg]; simp
          · rw [Complex.add_im, Complex.log_im, Complex.log_im]
            rcases eq_or_lt_of_le hv2 with e | e
            · have hvr : (u - (⟨0, st M j⟩ : ℂ)) = (((u - (⟨0, st M j⟩ : ℂ)).re : ℝ) : ℂ) := Complex.ext (by simp) (by rw [← e]; simp)
              rw [hvr, ← Complex.ofReal_neg, Complex.arg_ofReal_of_neg hv, Complex.arg_ofReal_of_nonneg (by linarith)]; simp
            · rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos e]; simp
        rw [h9]; ring
    · have h4 := main (Or.inl (by rw [hre]; exact h3))
      refine h4.congr (Eventually.of_forall fun u => ?_)
      beta_reduce
      rw [lf_one (Or.inr h3.le), R_one, one_mul]
  · have h4 := main (Or.inr (by rw [him]; exact sub_ne_zero.mpr h1))
    refine h4.congr (Eventually.of_forall fun u => ?_)
    beta_reduce
    rw [lf_one (Or.inl fun h => h1 (by rw [hfl h] at h; exact h)), R_one, one_mul]

theorem PhI_ok {C : Matrix σ σ ℂ} (hC : IsUnit C.det) {b : σ → ℝ}
    (hs : D.R D.c * C = C * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * b k))) : D.FrOK M a {z | 1 < ‖z‖} (PhI C b) := by
  refine ⟨fun w => ?_, fun w0 hw _ => ?_, fun w => expdiag_det C hC _⟩
  · rw [PhI, PhI, ← Matrix.mul_assoc, hs, Matrix.mul_assoc, diagonal_mul_diagonal]; congr 2; funext k
    rw [← Complex.exp_add]; congr 1; ring
  · have h1 : 0 < w0.re := by
      have : 1 < ‖Complex.exp w0‖ := hw
      rw [Complex.norm_exp] at this; exact Real.one_lt_exp_iff.mp this
    have : AnM (fun u => PhI C b u) w0 := (AnM.const _ _).mul (AnM.diag fun k => (by fun_prop))
    refine this.congr (Eventually.of_forall fun u => ?_)
    beta_reduce
    rw [lf_one (Or.inr h1.le), R_one, one_mul]

theorem lam_addM (ha : ∀ j, a (j + M) = D.c * a j * D.c⁻¹) (j : ℤ) : lam a (j + M) = pr a M * D.c * lam a j * D.c⁻¹ := by
  induction j using Int.induction_on with
  | zero => rw [zero_add]; change pr a M = _ * 1 * _; group
  | succ k ih => rw [show (k : ℤ) + 1 + M = k + M + 1 by ring, lam_succ, ih, lam_succ, show (k : ℤ) + M + 1 = k + 1 + M by ring, ha]; group
  | pred k ih =>
    have h1 := lam_succ a (-(k : ℤ) - 1 + M)
    have h2 := lam_succ a (-(k : ℤ) - 1)
    rw [show -(k : ℤ) - 1 + M + 1 = -k + M by ring, ih, show -(k : ℤ) + M = (-k) + M from rfl, ha] at h1
    rw [sub_add_cancel] at h2
    have h3 : lam a (-(k : ℤ) - 1 + M) = pr a M * D.c * lam a (-k) * D.c⁻¹ * (D.c * a (-k) * D.c⁻¹)⁻¹ := by rw [h1]; group
    rw [h3, h2]; group

/-- frame at the centre -/
noncomputable def Ph0 (D : Rp σ W) (M : ℕ) (a : ℤ → W) (C : Matrix σ σ ℂ) (t : σ → ℝ) (u : ℂ) : Matrix σ σ ℂ :=
  D.R (lam a (fl M u.im))⁻¹ * PhI C t u

theorem Ph0_ok (hM : 1 ≤ M) (ha : ∀ j, a (j + M) = D.c * a j * D.c⁻¹) {C : Matrix σ σ ℂ} (hC : IsUnit C.det) {t : σ → ℝ}
    (hs : D.R (pr a M * D.c) * C = C * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * t k))) :
    D.FrOK M a (Metric.ball 0 1) (Ph0 D M a C t) := by
  have hI : ∀ w : ℂ, PhI C t (w + 2 * Real.pi * Complex.I) = D.R (pr a M * D.c) * PhI C t w := fun w => by
    rw [PhI, PhI, ← Matrix.mul_assoc, hs, Matrix.mul_assoc, diagonal_mul_diagonal]; congr 2; funext k
    rw [← Complex.exp_add]; congr 1; ring
  have hIa : ∀ w0, AnM (fun u => PhI C t u) w0 := fun w0 => (AnM.const _ _).mul (AnM.diag fun k => (by fun_prop))
  refine ⟨fun w => ?_, fun w0 hw hns => ?_, fun w => ?_⟩
  · have h1 := fl_addM hM w.im 1
    rw [Int.cast_one, mul_one, one_mul] at h1
    rw [Ph0, Ph0, (im_shift w).1, h1, lam_addM ha, hI, ← mul_assoc, ← mul_assoc, ← Rp.R_mul, ← Rp.R_mul]
    congr 2; group
  · have hre : w0.re < 0 := by
      have : ‖Complex.exp w0‖ < 1 := by simpa using hw
      rw [Complex.norm_exp] at this; exact Real.exp_lt_one_iff.mp this
    have hf := (fl_iff hM w0.im _).mp rfl
    set j := fl M w0.im with hj
    by_cases h1 : w0.im = st M j
    · have h2 : ∀ᶠ u : ℂ in 𝓝 w0, u ∈ strip (st M (j - 1)) (st M (j + 1)) :=
        (strip_open _ _).mem_nhds ⟨by rw [h1]; exact st_lt hM (sub_one_lt j), hf.2⟩
      refine ((AnM.const (D.R (lam a (j - 1))⁻¹) w0).mul (hIa w0)).congr ?_
      filter_upwards [h2] with u hu
      rw [Ph0, ← mul_assoc, ← Rp.R_mul, lf, ← hj]
      congr 2
      split_ifs with h3
      · have h4 : fl M u.im = j := (fl_iff hM _ _).mpr ⟨not_lt.mp h3.2.2, hu.2⟩
        have h5 := lam_succ a (j - 1)
        rw [sub_add_cancel] at h5
        rw [h4, h5]; group
      · have h4 : u.im < st M j := by by_contra h; exact h3 ⟨h1, hre, h⟩
        rw [(fl_iff hM u.im (j - 1)).mpr ⟨hu.1.le, by rw [sub_add_cancel]; exact h4⟩, one_mul]
    · have h2 : ∀ᶠ u : ℂ in 𝓝 w0, u ∈ strip (st M j) (st M (j + 1)) :=
        (strip_open _ _).mem_nhds ⟨lt_of_le_of_ne hf.1 (Ne.symm h1), hf.2⟩
      refine ((AnM.const (D.R (lam a j)⁻¹) w0).mul (hIa w0)).congr ?_
      filter_upwards [h2] with u hu
      rw [lf_one (Or.inl h1), R_one, one_mul, Ph0, (fl_iff hM u.im j).mpr ⟨hu.1.le, hu.2⟩]
  · rw [Ph0, det_mul]; exact (D.R_det _).mul (expdiag_det C hC _)

noncomputable def Frr (D : Rp σ W) (M : ℕ) (a : ℤ → W) (C0 : Matrix σ σ ℂ) (t0 : σ → ℝ) (Ce : ℕ → Matrix σ σ ℂ) (te : ℕ → σ → ℝ) (Cc : Matrix σ σ ℂ) (b : σ → ℝ) :
    Ch M → ℂ → Matrix σ σ ℂ
  | .inf => PhI Cc b
  | .zer => Ph0 D M a C0 t0
  | .E j => ex D (st M ((j : ℕ) : ℤ) - Real.pi / M) (PhE (Ce j) (te j) ⟨0, st M ((j : ℕ) : ℤ)⟩)
  | .G j => ex D (st M j) (fun _ => 1)

theorem Frr_ok (hM : 1 ≤ M) (ha : ∀ j, a (j + M) = D.c * a j * D.c⁻¹) {C0 : Matrix σ σ ℂ} {t0 : σ → ℝ} {Ce : ℕ → Matrix σ σ ℂ} {te : ℕ → σ → ℝ} {Cc : Matrix σ σ ℂ} {b : σ → ℝ}
    (hC0 : IsUnit C0.det) (hs0 : D.R (pr a M * D.c) * C0 = C0 * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * t0 k)))
    (hCe : ∀ j, IsUnit (Ce j).det) (hse : ∀ j : ℕ, D.R (a j)⁻¹ * Ce j = Ce j * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * te j k)))
    (hCc : IsUnit Cc.det) (hsc : D.R D.c * Cc = Cc * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * b k))) (i : Ch M) :
    D.FrOK M a (UU M i) (Frr D M a C0 t0 Ce te Cc b i) := by
  obtain ⟨h1, h2⟩ := piM hM
  cases i with
  | inf => exact PhI_ok hCc hsc
  | zer => exact Ph0_ok hM ha hC0 hs0
  | E j => exact ex_ok hM ha (by linarith) (PhE_an hM _ (hse j)) (fun w => expdiag_det _ (hCe j) _)
  | G j =>
    refine ex_ok hM ha (β := st M (j + 1)) (Φ := fun _ => 1) (by rw [st1 hM, mul_div_assoc]; linarith) (fun w0 hw _ => ?_) (fun w => by simp)
    refine (AnM.const 1 w0).congr (Eventually.of_forall fun u => ?_)
    beta_reduce
    rw [lf_one (Or.inl fun h => strip_ne hM hw _ h), R_one, one_mul]

theorem glue (hBG : BGSplit) (hM : 1 ≤ M) (ha : ∀ j, a (j + M) = D.c * a j * D.c⁻¹) {C0 : Matrix σ σ ℂ} {t0 : σ → ℝ} {Ce : ℕ → Matrix σ σ ℂ} {te : ℕ → σ → ℝ} {Cc : Matrix σ σ ℂ} {b : σ → ℝ}
    (hC0 : IsUnit C0.det) (hs0 : D.R (pr a M * D.c) * C0 = C0 * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * t0 k)))
    (hCe : ∀ j, IsUnit (Ce j).det) (hse : ∀ j : ℕ, D.R (a j)⁻¹ * Ce j = Ce j * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * te j k)))
    (hCc : IsUnit Cc.det) (hsc : D.R D.c * Cc = Cc * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * b k))) :
    ∃ (e : σ → ℤ) (φ0 : ℂ → Matrix σ σ ℂ) (φe : ℕ → ℂ → Matrix σ σ ℂ) (H Y : ℂ → Matrix σ σ ℂ),
      (∀ w, Y (w + 2 * Real.pi * Complex.I) = D.R D.c * Y w) ∧ (∀ w, IsUnit (Y w).det) ∧
      (∀ w0, Complex.exp w0 ^ M ≠ 1 → AnM (fun u => D.R (lf M a w0 u) * Y u) w0) ∧
      (AnM φ0 0 ∧ IsUnit (φ0 0).det ∧ ∀ w, ‖Complex.exp w‖ < 1 → Y w = Ph0 D M a C0 t0 w * φ0 (Complex.exp w)) ∧
      (∀ j < M, AnM (φe j) (Complex.exp ⟨0, st M j⟩) ∧ IsUnit (φe j (Complex.exp ⟨0, st M j⟩)).det ∧
        ∀ w ∈ hs' M j, Y w = PhE (Ce j) (te j) ⟨0, st M j⟩ w * φe j (Complex.exp w)) ∧
      AnM H 0 ∧ IsUnit (H 0).det ∧ ∀ w, 0 < w.re → Y w = PhI Cc b w * H (Complex.exp (-w)) * diagonal (fun k => Complex.exp (e k * w)) := by
  classical
  have hF := Frr_ok hM ha hC0 hs0 hCe hse hCc hsc
  set F := Frr D M a C0 t0 Ce te Cc b with hFdef
  let g : Ch M → Ch M → ℂ → Matrix σ σ ℂ := fun i j z => (F i (Complex.log z))⁻¹ * F j (Complex.log z)
  have hper : ∀ i j w, (F i (w + 2 * Real.pi * Complex.I))⁻¹ * F j (w + 2 * Real.pi * Complex.I) = (F i w)⁻¹ * F j w := by
    intro i j w
    rw [(hF i).per, (hF j).per, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (D.R D.c)⁻¹, nonsing_inv_mul _ (D.R_det _), Matrix.one_mul]
  have hg : ∀ i j w, g i j (Complex.exp w) = (F i w)⁻¹ * F j w := fun i j w =>
    per_exp (G := fun w => (F i w)⁻¹ * F j w) (hper i j) (Complex.exp_log (Complex.exp_ne_zero w))
  obtain ⟨e, φ, H, h1, h2, h3, h4, h5⟩ := hBG σ (Ch M) (UU M) .inf 1 g one_pos UU_open (UU_cover hM) rfl (by
    intro i j z hi hj
    by_cases hij : i = j
    · subst hij
      refine (AnM.const 1 z).congr (Eventually.of_forall fun u => ?_)
      exact (nonsing_inv_mul _ ((hF i).det _)).symm
    have hzM : z ^ M ≠ 1 := fun h => by
      obtain ⟨k, rfl, h'⟩ := root_ov hM h hi
      obtain ⟨k', rfl, h''⟩ := root_ov hM h hj
      apply hij
      congr 1
      have h6 := h'.symm.trans h''
      rw [Complex.exp_eq_exp_iff_exists_int] at h6
      obtain ⟨n, hn⟩ := h6
      have h7 := congrArg Complex.im hn
      have h8 := st_addM hM ((k' : ℕ) : ℤ) n
      have h9 : st M ((k : ℕ) : ℤ) = st M (((k' : ℕ) : ℤ) + n * M) := by
        rw [h8]; simp at h7; linarith
      have h10 : ((k : ℕ) : ℤ) = ((k' : ℕ) : ℤ) + n * M := by
        rcases lt_trichotomy ((k : ℕ) : ℤ) (((k' : ℕ) : ℤ) + n * M) with h | h | h
        · exact absurd h9 (st_lt hM h).ne
        · exact h
        · exact absurd h9 (st_lt hM h).ne'
      have a1 := k.2; have a2 := k'.2
      have hM' : (0 : ℤ) < M := by exact_mod_cast hM
      have h11 := congrArg (· % (M : ℤ)) h10
      simp only [Int.add_mul_emod_self_right] at h11
      rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h11
      exact Fin.ext (by omega)
    have hz0 : z ≠ 0 := by
      rintro rfl
      have nz : ∀ i : Ch M, (0 : ℂ) ∈ UU M i → i = .zer := by
        intro i hi
        cases i with
        | inf => have : (1 : ℝ) < ‖(0 : ℂ)‖ := hi
                 rw [norm_zero] at this; linarith
        | zer => rfl
        | E j => obtain ⟨w, _, hw⟩ := hi; exact absurd hw (Complex.exp_ne_zero w)
        | G j => obtain ⟨w, _, hw⟩ := hi; exact absurd hw (Complex.exp_ne_zero w)
      exact hij ((nz i hi).trans (nz j hj).symm)
    set w0 := Complex.log z with hw0
    have he : Complex.exp w0 = z := Complex.exp_log hz0
    have a1 := (hF i).an w0 (by rwa [he]) (by rwa [he])
    have a2 := (hF j).an w0 (by rwa [he]) (by rwa [he])
    have a3 : AnM (fun u => (F i u)⁻¹ * F j u) w0 := by
      refine ((a1.inv (by rw [det_mul]; exact (D.R_det _).mul ((hF i).det _))).mul a2).congr (Eventually.of_forall fun u => ?_)
      beta_reduce
      rw [Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (D.R _)⁻¹, nonsing_inv_mul _ (D.R_det _), Matrix.one_mul]
    have a4 := AnM.comp (F := fun u => (F i u)⁻¹ * F j u) (g := ll z) (w := z) (by rw [ll_self hz0]; exact a3) (ll_an hz0)
    refine a4.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hz0] with u hu
    rw [← hg, ll_exp hz0 hu]) (fun i z _ => nonsing_inv_mul _ ((hF i).det _)) (by
    intro i j k z _ _ _
    simp only [g]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (F j _), mul_nonsing_inv _ ((hF j).det _), Matrix.one_mul])
  let ch : ℂ → Ch M := fun z => (UU_cover hM z).choose
  have hch : ∀ z, z ∈ UU M (ch z) := fun z => (UU_cover hM z).choose_spec
  let Y : ℂ → Matrix σ σ ℂ := fun w => F (ch (Complex.exp w)) w * φ (ch (Complex.exp w)) (Complex.exp w)
  have hY : ∀ i w, Complex.exp w ∈ UU M i → Y w = F i w * φ i (Complex.exp w) := by
    intro i w hi
    have := h2 (ch (Complex.exp w)) i _ (hch _) hi
    simp only [Y]
    rw [← this, hg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ ((hF _).det _), Matrix.one_mul]
  have hep : ∀ w : ℂ, Complex.exp (w + 2 * Real.pi * Complex.I) = Complex.exp w := fun w => by rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  refine ⟨e, φ .zer, fun j => if h : j < M then φ (.E ⟨j, h⟩) else fun _ => 1, H, Y, fun w => ?_, fun w => ?_, fun w0 hns => ?_, ⟨?_, ?_, fun w hw => ?_⟩, fun j hj => ⟨?_, ?_, fun w hw => ?_⟩, h3, h4, fun w hw => ?_⟩
  · simp only [Y, hep]; rw [(hF _).per, Matrix.mul_assoc]
  · simp only [Y]; rw [det_mul]; exact ((hF _).det _).mul (h1 _ _ (hch _)).2
  · set i := ch (Complex.exp w0) with hi
    have hi' : Complex.exp w0 ∈ UU M i := hch _
    have a1 := ((hF i).an w0 hi' hns).mul (AnM.comp (h1 i _ hi').1 (Complex.differentiable_exp.analyticAt w0))
    refine a1.congr ?_
    filter_upwards [Complex.continuous_exp.continuousAt.eventually_mem ((UU_open i).mem_nhds hi')] with u hu
    rw [hY i u hu, Matrix.mul_assoc]
  · exact (h1 .zer 0 (Metric.mem_ball_self one_pos)).1
  · exact (h1 .zer 0 (Metric.mem_ball_self one_pos)).2
  · exact hY .zer w (by simpa [UU] using hw)
  · beta_reduce; rw [dif_pos hj]
    exact (h1 (.E ⟨j, hj⟩) _ ⟨_, ⟨by change _ < st M j; linarith [(piM hM).1], by change st M j < _; linarith [(piM hM).1]⟩, rfl⟩).1
  · beta_reduce; rw [dif_pos hj]
    exact (h1 (.E ⟨j, hj⟩) _ ⟨_, ⟨by change _ < st M j; linarith [(piM hM).1], by change st M j < _; linarith [(piM hM).1]⟩, rfl⟩).2
  · beta_reduce
    rw [dif_pos hj, hY (.E ⟨j, hj⟩) w ⟨w, hw, rfl⟩]
    congr 1
    exact ex_eq0 (by linarith [piM hM]) _ hw
  · have hw' : Complex.exp w ∈ UU M (.inf : Ch M) := by
      change 1 < ‖_‖
      rw [Complex.norm_exp]; exact Real.one_lt_exp_iff.mpr hw
    rw [hY .inf w hw', h5 _ hw', Matrix.mul_assoc, Complex.exp_neg]
    congr 3; funext k
    rw [← Complex.exp_int_mul]

theorem fixS_conj (g x : W) (y : σ → ℂ) : y ∈ D.fixS (g * x * g⁻¹) ↔ D.act g⁻¹ y ∈ D.fixS x := by
  rw [mem_fixS, mem_fixS, act_mul, act_mul]
  constructor <;> intro h
  · have := congrArg (D.act g⁻¹) h
    rwa [← act_mul D g⁻¹ g, inv_mul_cancel, act_one] at this
  · rw [h, ← act_mul, mul_inv_cancel, act_one]

theorem cod_conj (g x : W) : D.cod (g * x * g⁻¹) = D.cod x := by
  have h1 : ∀ g x : W, D.cod (g * x * g⁻¹) ≤ D.cod x := by
    intro g x
    have h : finrank ℂ (D.fixS x) ≤ finrank ℂ (D.fixS (g * x * g⁻¹)) := by
      refine LinearMap.finrank_le_finrank_of_injective (f := ((D.act g).restrict (p := D.fixS x) (q := D.fixS (g * x * g⁻¹)) fun y hy => ?_)) ?_
      · rw [fixS_conj, ← act_mul, inv_mul_cancel, act_one]; exact hy
      · intro y y' h
        have := congrArg (fun z => D.act g⁻¹ z.1) h
        simp only [LinearMap.restrict_coe_apply] at this
        rw [← act_mul, ← act_mul, inv_mul_cancel, act_one, act_one] at this
        exact Subtype.ext this
    unfold cod; omega
  refine le_antisymm (h1 g x) ?_
  have := h1 g⁻¹ (g * x * g⁻¹)
  rwa [show g⁻¹ * (g * x * g⁻¹) * g⁻¹⁻¹ = x by group] at this

theorem sum_shift (ha : ∀ j, a (j + M) = D.c * a j * D.c⁻¹) : ∑ i ∈ Finset.range M, D.cod (a (i + 1)) = ∑ i ∈ Finset.range M, D.cod (a i) := by
  have h1 := Finset.sum_range_succ (fun i : ℕ => D.cod (a i)) M
  have h2 := Finset.sum_range_succ' (fun i : ℕ => D.cod (a i)) M
  have h3 : D.cod (a (M : ℤ)) = D.cod (a ((0 : ℕ) : ℤ)) := by
    have := ha 0; rw [zero_add] at this
    rw [this, cod_conj]; rfl
  push_cast at h1 h2 h3
  omega

theorem Web.of (hM : 1 ≤ M) {Y : ℂ → Matrix σ σ ℂ} (y1 : ∀ w, Y (w + 2 * Real.pi * Complex.I) = D.R D.c * Y w)
    (y3 : ∀ w0, Complex.exp w0 ^ M ≠ 1 → AnM (fun u => D.R (lf M a w0 u) * Y u) w0) (m : σ) : D.Web M a (fun w i => Y w i m) := by
  have hc : ∀ (g : W) (A : Matrix σ σ ℂ), (fun i => (D.R g * A) i m) = D.act g (fun i => A i m) := fun g A => rfl
  have h1 : ∀ w0, Complex.exp w0 ^ M ≠ 1 → AnalyticAt ℂ (fun u => D.act (lf M a w0 u) (fun i => Y u i m)) w0 := fun w0 h =>
    analyticAt_pi_iff.mpr fun i => y3 w0 h i m
  refine ⟨fun w hw => ?_, fun w hw => ?_, fun j w h2 h3 => ?_, fun w => ?_⟩
  · refine (h1 w ((ns_iff hM w).mp (Or.inr hw))).congr (Eventually.of_forall fun u => ?_)
    beta_reduce; rw [lf_one (Or.inl (hw _)), act_one]
  · refine (h1 w ((ns_iff hM w).mp (Or.inl (ne_of_gt hw)))).congr (Eventually.of_forall fun u => ?_)
    beta_reduce; rw [lf_one (Or.inr hw.le), act_one]
  · refine (h1 w ((ns_iff hM w).mp (Or.inl (ne_of_lt h3)))).congr (Eventually.of_forall fun u => ?_)
    beta_reduce
    have hj : fl M w.im = j := (fl_iff hM _ _).mpr ⟨h2.ge, by rw [h2]; exact st_lt hM (lt_add_one j)⟩
    rw [lf, hj]
    by_cases h4 : u.im < st M j
    · rw [if_neg (fun h => h.2.2 h4), if_pos h4, act_one]
    · rw [if_pos ⟨h2, h3, h4⟩, if_neg h4]
  · beta_reduce; rw [y1, hc]

theorem ev_pow {g : W} {x : σ → ℂ} {μ : ℂ} (h : D.act g x = μ • x) (k : ℕ) : D.act (g ^ k) x = μ ^ k • x := by
  induction k with
  | zero => rw [pow_zero, pow_zero, act_one, one_smul]
  | succ k ih => rw [_root_.pow_succ', act_mul, ih, map_smul, h, smul_smul, _root_.pow_succ]

theorem col_rel {g : W} {C : Matrix σ σ ℂ} {μ : σ → ℂ} (h : D.R g * C = C * diagonal μ) (k : σ) :
    D.act g (fun i => C i k) = μ k • fun i => C i k := by
  funext i
  have := congrFun (congrFun h i) k
  rw [mul_diagonal, mul_comm] at this
  exact this

theorem col_ne {C : Matrix σ σ ℂ} (hC : IsUnit C.det) (k : σ) : (fun i => C i k) ≠ 0 := fun h =>
  hC.ne_zero (det_eq_zero_of_column_eq_zero k fun i => congrFun h i)

/-- the order of the group clears the denominators of the angles -/
theorem ang_nat {g : W} {C : Matrix σ σ ℂ} (hC : IsUnit C.det) {t : σ → ℝ} (ht : ∀ k, 0 ≤ t k)
    (h : D.R g * C = C * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * t k))) : ∃ l : ℕ, (Fintype.card W : ℝ) * ∑ k, t k = l := by
  have key : ∀ k, ∃ l : ℕ, (Fintype.card W : ℝ) * t k = l := by
    intro k
    have h1 := ev_pow (col_rel h k) (Fintype.card W)
    rw [pow_card_eq_one, act_one] at h1
    have h2 : (Complex.exp (2 * Real.pi * Complex.I * t k) ^ Fintype.card W - 1) • (fun i => C i k) = 0 := by
      rw [sub_smul, one_smul, ← h1, sub_self]
    have h3 := sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right (col_ne hC k))
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h3
    obtain ⟨n, hn⟩ := h3
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    have h4 : ((Fintype.card W : ℝ) * t k : ℝ) = (n : ℝ) := by
      have : ((Fintype.card W : ℂ) * t k) * (2 * Real.pi * Complex.I) = n * (2 * Real.pi * Complex.I) := by rw [← hn]; ring
      have := mul_right_cancel₀ hpi this
      exact_mod_cast this
    have h5 : (0 : ℝ) ≤ n := by rw [← h4]; exact mul_nonneg (Nat.cast_nonneg _) (ht k)
    refine ⟨n.toNat, ?_⟩
    rw [h4]
    have h6 : (0 : ℤ) ≤ n := by exact_mod_cast h5
    exact_mod_cast (Int.toNat_of_nonneg h6).symm
  choose l hl using key
  refine ⟨∑ k, l k, ?_⟩
  rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ => hl k]; push_cast; rfl

variable (D) in
/-- the spectral data of an element -/
theorem spec (g : W) : ∃ (C : Matrix σ σ ℂ) (t : σ → ℝ), IsUnit C.det ∧ (∀ k, 0 ≤ t k ∧ t k < 1) ∧
    D.R g * C = C * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * t k)) ∧ (D.cod g : ℝ) = ∑ k, if t k = 0 then 0 else 1 := by
  classical
  set f : End ℂ (σ → ℂ) := D.act g with hf
  have hm : 0 < orderOf g := orderOf_pos g
  have hpow : ∀ k : ℕ, f ^ k = D.act (g ^ k) := by
    intro k
    induction k with
    | zero => exact LinearMap.ext fun x => by rw [pow_zero, pow_zero]; exact (D.act_one x).symm
    | succ k ih => refine LinearMap.ext fun x => ?_; rw [pow_succ, pow_succ, act_mul, ih]; rfl
  have h1 : f ^ orderOf g = 1 := by rw [hpow, pow_orderOf_eq_one]; exact LinearMap.ext fun x => D.act_one x
  have hss : f.IsSemisimple := by
    refine End.isSemisimple_of_squarefree_aeval_eq_zero (p := Polynomial.X ^ orderOf g - 1) ?_ ?_
    · exact (Polynomial.X_pow_sub_one_separable_iff.mpr (by exact_mod_cast hm.ne')).squarefree
    · simp [h1]
  have hint : DirectSum.IsInternal f.eigenspace :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top f.eigenspaces_iSupIndep hss.iSup_eigenspace_eq_top
  let b0 := hint.collectedBasis fun μ => Module.finBasis ℂ (f.eigenspace μ)
  let b : Basis σ ℂ (σ → ℂ) := b0.reindex (b0.indexEquiv (Pi.basisFun ℂ σ))
  let μ : σ → ℂ := fun k => ((b0.indexEquiv (Pi.basisFun ℂ σ)).symm k).1
  have hb : ∀ k, f (b k) = μ k • b k := fun k => by
    have : b k ∈ f.eigenspace (μ k) := by
      rw [Basis.reindex_apply]; exact hint.collectedBasis_mem _ _
    exact End.mem_eigenspace_iff.mp this
  let C : Matrix σ σ ℂ := Matrix.of fun i k => b k i
  have hC : IsUnit C.det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_cols_iff_isUnit]
    exact b.linearIndependent
  have hRC : D.R g * C = C * diagonal μ := by
    ext i k
    rw [mul_diagonal]
    have := congrFun (hb k) i
    rw [Pi.smul_apply, smul_eq_mul, mul_comm] at this
    exact this
  have hμ1 : ∀ k, ‖μ k‖ = 1 := by
    intro k
    have h3 := ev_pow (col_rel hRC k) (orderOf g)
    rw [pow_orderOf_eq_one, act_one] at h3
    have h4 : (μ k ^ orderOf g - 1) • (fun i => C i k) = 0 := by rw [sub_smul, one_smul, ← h3, sub_self]
    have h5 := (smul_eq_zero.mp h4).resolve_right (col_ne hC k)
    exact (isOfFinOrder_iff_pow_eq_one.mpr ⟨orderOf g, hm, sub_eq_zero.mp h5⟩).norm_eq_one
  refine ⟨C, fun k => tau (μ k), hC, fun k => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_, ?_⟩
  · rw [hRC]; congr 2; funext k; exact (exp_tau (hμ1 k)).symm
  · have h7 : D.cod g = Fintype.card {k // μ k - 1 ≠ 0} := by
      have e1 : (D.R g - 1) * C = C * diagonal (fun k => μ k - 1) := by
        rw [Matrix.sub_mul, one_mul, hRC]
        rw [show (diagonal fun k => μ k - 1) = diagonal μ - 1 by rw [← diagonal_one, diagonal_sub], mul_sub, mul_one]
      have e2 : (D.R g - 1).rank = Fintype.card {k // μ k - 1 ≠ 0} := by
        rw [← rank_diagonal, ← rank_mul_eq_left_of_isUnit_det C (D.R g - 1) hC, e1, rank_mul_eq_right_of_isUnit_det C _ hC]
      have e3 := LinearMap.finrank_range_add_finrank_ker (D.R g - 1).mulVecLin
      rw [finrank_fintype_fun_eq_card] at e3
      have e4 : LinearMap.ker (D.R g - 1).mulVecLin = D.fixS g := by
        ext x; rw [mem_fixS, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero]; rfl
      rw [e4] at e3
      rw [← e2, Matrix.rank, cod]; omega
    rw [h7, Fintype.card_subtype, Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : μ k = 1
    · have : tau (μ k) = 0 := by rw [h]; simp only [tau, Complex.arg_one, zero_div, Int.fract_zero]
      rw [if_pos this, if_neg (fun h' => h' (by rw [h, sub_self]))]
    · have : tau (μ k) ≠ 0 := fun h' => h (by rw [← exp_tau (hμ1 k), h']; simp)
      simp [h, this, sub_eq_zero]

/-- the degree inequality -/
theorem deg (hM : 1 ≤ M) {e : σ → ℤ} {l0 : ℕ} {l : ℕ → ℕ} {m : ℕ} (hRm : ∀ g, (D.R g).det ^ m = 1)
    {C0 : Matrix σ σ ℂ} {t0 : σ → ℝ} {Ce : ℕ → Matrix σ σ ℂ} {te : ℕ → σ → ℝ} {Cc : Matrix σ σ ℂ} {b : σ → ℝ}
    (hC0 : IsUnit C0.det) (hCe : ∀ j, IsUnit (Ce j).det) (hCc : IsUnit Cc.det)
    (ht0 : (m : ℝ) * ∑ k, t0 k = l0) (hte : ∀ j, (m : ℝ) * ∑ k, te j k = l j)
    {φ0 : ℂ → Matrix σ σ ℂ} {φe : ℕ → ℂ → Matrix σ σ ℂ} {H Y : ℂ → Matrix σ σ ℂ}
    (y1 : ∀ w, Y (w + 2 * Real.pi * Complex.I) = D.R D.c * Y w) (y2 : ∀ w, IsUnit (Y w).det)
    (y3 : ∀ w0, Complex.exp w0 ^ M ≠ 1 → AnM (fun u => D.R (lf M a w0 u) * Y u) w0)
    (y4 : AnM φ0 0 ∧ IsUnit (φ0 0).det ∧ ∀ w, ‖Complex.exp w‖ < 1 → Y w = Ph0 D M a C0 t0 w * φ0 (Complex.exp w))
    (y5 : ∀ j < M, AnM (φe j) (Complex.exp ⟨0, st M j⟩) ∧ IsUnit (φe j (Complex.exp ⟨0, st M j⟩)).det ∧
        ∀ w ∈ hs' M j, Y w = PhE (Ce j) (te j) ⟨0, st M j⟩ w * φe j (Complex.exp w))
    (y6 : AnM H 0) (y7 : IsUnit (H 0).det) (y8 : ∀ w, 0 < w.re → Y w = PhI Cc b w * H (Complex.exp (-w)) * diagonal (fun k => Complex.exp (e k * w))) :
    (m : ℝ) * (∑ k, b k + ∑ k, (e k : ℝ)) ≤ l0 + ∑ j ∈ Finset.range M, (l j : ℝ) := by
  classical
  by_contra hcon
  push Not at hcon
  let s : ℕ → ℂ := fun j => Complex.exp ⟨0, st M j⟩
  let G : ℂ → ℂ := fun w => Complex.exp (l0 * w) * (∏ j ∈ Finset.range M, (Complex.exp w - s j) ^ l j) * ((Y w).det ^ m)⁻¹
  have hRs : ∀ g (A : Matrix σ σ ℂ), (D.R g * A).det ^ m = A.det ^ m := fun g A => by rw [det_mul, mul_pow, hRm, one_mul]
  have hG1 : ∀ w, G (w + 2 * Real.pi * Complex.I) = G w := by
    intro w
    simp only [G]
    rw [y1, hRs]
    have : Complex.exp (l0 * (w + 2 * Real.pi * Complex.I)) = Complex.exp (l0 * w) := by
      rw [mul_add, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    rw [this]
    have h2 : Complex.exp (w + 2 * Real.pi * Complex.I) = Complex.exp w := by rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [h2]
  have hG2 : ∀ w : ℂ, Complex.exp w ^ M ≠ 1 → DifferentiableAt ℂ G w := by
    intro w hw
    have h1 := (y3 w hw).det.differentiableAt
    have h2 : (fun u => ((Y u).det ^ m)⁻¹) = fun u => ((D.R (lf M a w u) * Y u).det ^ m)⁻¹ := by funext u; rw [hRs]
    have h3 : DifferentiableAt ℂ (fun u => ((Y u).det ^ m)⁻¹) w := by
      rw [h2]; exact (h1.pow m).inv (by change (D.R (lf M a w w) * Y w).det ^ m ≠ 0; rw [hRs]; exact pow_ne_zero m (y2 w).ne_zero)
    exact DifferentiableAt.mul (by fun_prop) h3
  obtain ⟨Φ, hΦ1, hΦ2⟩ := desc hM hG2 hG1 (by
    intro z0 hz0
    rcases hz0 with rfl | hz0
    · let Ψ : ℂ → ℂ := fun z => (∏ j ∈ Finset.range M, (z - s j) ^ l j) * (C0.det ^ m * (φ0 z).det ^ m)⁻¹
      have h1 : ContinuousAt Ψ 0 := by
        refine ContinuousAt.mul (by fun_prop) (ContinuousAt.inv₀ (continuousAt_const.mul (y4.1.det.continuousAt.pow m)) ?_)
        exact mul_ne_zero (pow_ne_zero m hC0.ne_zero) (pow_ne_zero m y4.2.1.ne_zero)
      obtain ⟨C, hC⟩ := bnd h1
      refine ⟨C, ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds hC, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with z hz1 hz2 w hw
      have h2 : G w = Ψ z := by
        simp only [G, Ψ]
        rw [y4.2.2 w (by rw [hw]; simpa using hz2), Ph0, Matrix.mul_assoc, hRs, det_mul, PhI, expd, hw]
        have h3 : Complex.exp ((∑ k, t0 k : ℝ) * w) ^ m = Complex.exp (l0 * w) := by
          rw [← Complex.exp_nat_mul]; congr 1
          have : (((m : ℝ) * ∑ k, t0 k : ℝ) : ℂ) = l0 := by rw [ht0]; simp
          rw [← this]; push_cast; ring
        rw [mul_pow, mul_pow, h3]
        have := Complex.exp_ne_zero (l0 * w)
        field_simp
      rw [h2]; exact hz1
    · obtain ⟨j, hj, rfl⟩ := root_cases hM hz0
      set w1 : ℂ := ⟨0, st M j⟩ with hw1
      let Ψ : ℂ → ℂ := fun u => Complex.exp (l0 * u) * ((∏ i ∈ (Finset.range M).erase j, (Complex.exp u - s i) ^ l i) * (dslope Complex.exp w1 u) ^ l j) * ((Ce j).det ^ m * (φe j (Complex.exp u)).det ^ m)⁻¹
      have h1 : ContinuousAt Ψ w1 := by
        have h2 : ContinuousAt (dslope Complex.exp w1) w1 := continuousAt_dslope_same.mpr (Complex.differentiable_exp _)
        have h3 : ContinuousAt (fun u => (φe j (Complex.exp u)).det) w1 :=
          ContinuousAt.comp (f := Complex.exp) (g := fun z => (φe j z).det) (y5 j hj).1.det.continuousAt Complex.continuous_exp.continuousAt
        refine ContinuousAt.mul (ContinuousAt.mul (by fun_prop) (ContinuousAt.mul (by fun_prop) (h2.pow _))) (ContinuousAt.inv₀ (continuousAt_const.mul (h3.pow m)) ?_)
        exact mul_ne_zero (pow_ne_zero m (hCe j).ne_zero) (pow_ne_zero m (y5 j hj).2.1.ne_zero)
      obtain ⟨C, hC⟩ := bnd h1
      refine bd_root hG1 w1 (C := C) ?_
      have h4 : hs' M j ∈ 𝓝 w1 := (strip_open _ _).mem_nhds ⟨by change _ < st M j; linarith [(piM hM).1], by change st M j < _; linarith [(piM hM).1]⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds hC, mem_nhdsWithin_of_mem_nhds h4, self_mem_nhdsWithin] with u hu1 hu2 hu3
      have hu0 : u - w1 ≠ 0 := sub_ne_zero.mpr hu3
      have h2 : G u = Ψ u := by
        simp only [G, Ψ]
        rw [(y5 j hj).2.2 u hu2, det_mul, PhE, expd, ← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hj)]
        have h3 : Complex.exp ((∑ k, te j k : ℝ) * Complex.log (u - w1)) ^ m = (u - w1) ^ l j := by
          rw [← Complex.exp_nat_mul]
          have : (((m : ℝ) * ∑ k, te j k : ℝ) : ℂ) = l j := by rw [hte]; simp
          rw [← mul_assoc, show ((m : ℕ) : ℂ) * ((∑ k, te j k : ℝ) : ℂ) = l j by rw [← this]; push_cast; ring, Complex.exp_nat_mul, Complex.exp_log hu0]
        have h5 : Complex.exp u - s j = dslope Complex.exp w1 u * (u - w1) := by
          rw [dslope_of_ne _ hu3, slope_def_field, div_mul_cancel₀ _ hu0]
        rw [mul_pow, mul_pow, h3, h5, mul_pow]
        have := pow_ne_zero (l j) hu0
        field_simp
      rw [h2]; exact hu1)
  -- infinity
  set N : ℝ := (m : ℝ) * (∑ k, b k + ∑ k, (e k : ℝ)) - (l0 + ∑ j ∈ Finset.range M, (l j : ℝ)) with hN
  have hN1 : 0 < N := by rw [hN]; linarith
  let Ψ : ℂ → ℂ := fun z => (∏ j ∈ Finset.range M, (1 - s j * z) ^ l j) * (Cc.det ^ m * (H z).det ^ m)⁻¹
  have hΨ : ContinuousAt Ψ 0 := by
    refine ContinuousAt.mul (by fun_prop) (ContinuousAt.inv₀ (continuousAt_const.mul (y6.det.continuousAt.pow m)) ?_)
    exact mul_ne_zero (pow_ne_zero m hCc.ne_zero) (pow_ne_zero m y7.ne_zero)
  have hG3 : Tendsto G (comap Complex.re atTop) (𝓝 0) := by
    have h1 := (hΨ.tendsto.comp eln).mul (el (c := -N) (by linarith))
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with w hw
    simp only [Function.comp, Ψ, G]
    rw [y8 w hw, det_mul, det_mul, PhI, expd, det_diagonal, ← Complex.exp_sum]
    have h2 : ∀ j, (Complex.exp w - s j) ^ l j = Complex.exp (l j * w) * (1 - s j * Complex.exp (-w)) ^ l j := by
      intro j
      rw [Complex.exp_nat_mul, ← mul_pow, mul_sub, mul_one, mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    simp only [h2]
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum, mul_pow, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    simp only [mul_inv, ← Complex.exp_neg]
    have h3 : Complex.exp (((-N : ℝ) : ℂ) * w) = Complex.exp (l0 * w) * Complex.exp (∑ j ∈ Finset.range M, l j * w) *
        Complex.exp (-(((m : ℕ) : ℂ) * (((∑ k, b k : ℝ) : ℂ) * w))) * Complex.exp (-(((m : ℕ) : ℂ) * ∑ k, e k * w)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      have e3 : ((N : ℝ) : ℂ) = m * (∑ k, (b k : ℂ) + ∑ k, (e k : ℂ)) - (l0 + ∑ j ∈ Finset.range M, (l j : ℂ)) := by rw [hN]; push_cast; ring
      push_cast at e3 ⊢
      rw [e3]; ring
    rw [h3]; ring
  have h4 := hΦ2 1 ((ns_iff hM 1).mp (Or.inl (by simp)))
  rw [entire_zero hΦ1 (desc_lim hM hΦ2 hG3)] at h4
  have h5 : G 1 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (sub_ne_zero.mpr fun h => ?_))) (inv_ne_zero (pow_ne_zero m (y2 1).ne_zero))
    exact (ns_iff hM 1).mp (Or.inl (by simp)) (by rw [h]; exact st_exp hM j)
  exact h5 h4.symm

/-- the invariants of a column of the glued frame are bounded near the marked points -/
theorem col_bd (hM : 1 ≤ M) {C0 : Matrix σ σ ℂ} {t0 : σ → ℝ} {Ce : ℕ → Matrix σ σ ℂ} {te : ℕ → σ → ℝ}
    (ht0 : ∀ k, 0 ≤ t0 k) (hte : ∀ j k, 0 ≤ te j k) {φ0 : ℂ → Matrix σ σ ℂ} {φe : ℕ → ℂ → Matrix σ σ ℂ} {Y : ℂ → Matrix σ σ ℂ}
    (y1 : ∀ w, Y (w + 2 * Real.pi * Complex.I) = D.R D.c * Y w)
    (y4 : AnM φ0 0 ∧ IsUnit (φ0 0).det ∧ ∀ w, ‖Complex.exp w‖ < 1 → Y w = Ph0 D M a C0 t0 w * φ0 (Complex.exp w))
    (y5 : ∀ j < M, AnM (φe j) (Complex.exp ⟨0, st M j⟩) ∧ IsUnit (φe j (Complex.exp ⟨0, st M j⟩)).det ∧
        ∀ w ∈ hs' M j, Y w = PhE (Ce j) (te j) ⟨0, st M j⟩ w * φe j (Complex.exp w)) (m : σ)
    (q : MvPolynomial σ ℂ) (hq : ∀ w x, eval (D.act w x) q = eval x q) (z0 : ℂ) (hz0 : z0 = 0 ∨ z0 ^ M = 1) :
    ∃ C, ∀ᶠ z in 𝓝[≠] z0, ∀ w, Complex.exp w = z → ‖eval (fun i => Y w i m) q‖ ≤ C := by
  have hper : ∀ w, eval (fun i => Y (w + 2 * Real.pi * Complex.I) i m) q = eval (fun i => Y w i m) q := fun w => by
    rw [y1]; exact hq D.c _
  rcases hz0 with rfl | hz0
  · obtain ⟨B, hB⟩ := colbd y4.1 m
    obtain ⟨K, hK⟩ := pbd q C0 B
    refine ⟨K, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds hB, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with z hz1 hz2 w hw
    have hz3 : ‖Complex.exp w‖ < 1 := by rw [hw]; simpa using hz2
    have h3 : (fun i => Y w i m) = D.act (lam a (fl M w.im))⁻¹ (C0 *ᵥ fun k => Complex.exp (t0 k * w) * φ0 z k m) := by
      rw [← colmul, ← hw, y4.2.2 w hz3, Ph0, Matrix.mul_assoc]; rfl
    rw [h3, hq]
    refine hK _ (hz1 _ fun k => ?_)
    rw [Complex.norm_exp] at hz3 ⊢
    have h5 : w.re < 0 := Real.exp_lt_one_iff.mp hz3
    have h6 : (t0 k * w : ℂ).re = t0 k * w.re := by simp
    rw [h6]; exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (ht0 k) h5.le)
  · obtain ⟨i, hi, rfl⟩ := root_cases hM hz0
    set w1 : ℂ := ⟨0, st M i⟩ with hw1
    obtain ⟨B, hB⟩ := colbd (y5 i hi).1 m
    obtain ⟨K, hK⟩ := pbd q (Ce i) B
    refine bd_root hper w1 (C := K) ?_
    have h4 : hs' M i ∈ 𝓝 w1 := (strip_open _ _).mem_nhds ⟨by change _ < st M i; linarith [(piM hM).1], by change st M i < _; linarith [(piM hM).1]⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Complex.continuous_exp.continuousAt.eventually hB), mem_nhdsWithin_of_mem_nhds h4,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds w1 one_pos)] with u hu1 hu2 hu3
    have h3 : (fun i' => Y u i' m) = Ce i *ᵥ fun k => Complex.exp (te i k * Complex.log (u - w1)) * φe i (Complex.exp u) k m := by
      rw [← colmul, (y5 i hi).2.2 u hu2, PhE]
    rw [h3]
    refine hK _ (hu1 _ fun k => ?_)
    rw [Complex.norm_exp]
    have h6 : (te i k * Complex.log (u - w1) : ℂ).re = te i k * Real.log ‖u - w1‖ := by simp [Complex.log_re]
    rw [h6]
    refine Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (hte i k) (Real.log_nonpos (norm_nonneg _) ?_))
    rw [Metric.mem_ball, dist_eq_norm] at hu3; exact hu3.le

/-- a flat section whose invariants are bounded near the marked points and that tends to 0 at infinity is 0 -/
theorem Web.zero (hM : 1 ≤ M) {f : ℂ → σ → ℂ} (h : D.Web M a f)
    (hb : ∀ q : MvPolynomial σ ℂ, (∀ w x, eval (D.act w x) q = eval x q) → ∀ z0 : ℂ, (z0 = 0 ∨ z0 ^ M = 1) →
      ∃ C, ∀ᶠ z in 𝓝[≠] z0, ∀ w, Complex.exp w = z → ‖eval (f w) q‖ ≤ C)
    (h0 : Tendsto f (comap Complex.re atTop) (𝓝 0)) (w : ℂ) (hw : Complex.exp w ^ M ≠ 1) : f w = 0 := by
  classical
  funext s
  let q : ℂ → MvPolynomial σ ℂ := fun T => ∏ g : W, (C T - sub (D.R g) (X s))
  have hqe : ∀ T x, eval x (q T) = ∏ g : W, (T - D.act g x s) := by
    intro T x; simp only [q, map_prod, map_sub, eval_C, eval_sub, eval_X]; rfl
  have hq : ∀ T w x, eval (D.act w x) (q T) = eval x (q T) := by
    intro T w x
    rw [hqe, hqe]
    refine Fintype.prod_equiv (Equiv.mulRight w) _ _ fun g => ?_
    rw [Equiv.coe_mulRight, act_mul]
  have key : ∀ T, eval (f w) (q T) = T ^ Fintype.card W := by
    intro T
    obtain ⟨Φ, h1, h2⟩ := desc hM (G := fun w => eval (f w) (q T)) (h.inv_diff hM (q T) (hq T))
      (fun w => by beta_reduce; rw [h.per]; exact hq T _ _) (hb (q T) (hq T))
    have h3 : Tendsto Φ (Bornology.cobounded ℂ) (𝓝 (T ^ Fintype.card W)) := by
      refine desc_lim hM h2 ?_
      have h4 := ((MvPolynomial.continuous_eval (q T)).tendsto 0).comp h0
      have h5 : eval 0 (q T) = T ^ Fintype.card W := by
        rw [hqe]; simp
      rw [h5] at h4; exact h4
    have h6 := h2 w hw
    rw [Metric.cobounded_eq_cocompact] at h3
    rw [← h1.apply_eq_of_tendsto_cocompact (Complex.exp w) h3, h6]
  have h7 := key (f w s)
  rw [hqe, Finset.prod_eq_zero (Finset.mem_univ (1 : W)) (by rw [act_one, sub_self])] at h7
  exact pow_eq_zero_iff (Fintype.card_ne_zero) |>.mp h7.symm

/-- one half of Lemma 7: the angles at the marked points add up to at least the angles at infinity -/
theorem ang_le (hBG : BGSplit) (hM : 1 ≤ M) (ha : ∀ j, a (j + M) = D.c * a j * D.c⁻¹) {C0 : Matrix σ σ ℂ} {t0 : σ → ℝ} {Ce : ℕ → Matrix σ σ ℂ} {te : ℕ → σ → ℝ} {Cc : Matrix σ σ ℂ} {tc : σ → ℝ}
    (hC0 : IsUnit C0.det) (ht0 : ∀ k, 0 ≤ t0 k) (hs0 : D.R (pr a M * D.c) * C0 = C0 * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * t0 k)))
    (hCe : ∀ j, IsUnit (Ce j).det) (hte : ∀ j k, 0 ≤ te j k) (hse : ∀ j : ℕ, D.R (a j)⁻¹ * Ce j = Ce j * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * te j k)))
    (hCc : IsUnit Cc.det) (htc : ∀ k, tc k < 1) (hsc : D.R D.c * Cc = Cc * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * tc k))) :
    ∑ k, tc k ≤ ∑ k, t0 k + ∑ j ∈ Finset.range M, ∑ k, te j k := by
  classical
  have hsb : D.R D.c * Cc = Cc * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * ((tc k - 1 : ℝ) : ℂ))) := by
    rw [hsc]; congr 2; funext k
    push_cast; rw [mul_sub, Complex.exp_sub, mul_one, Complex.exp_two_pi_mul_I, div_one]
  obtain ⟨e, φ0, φe, H, Y, y1, y2, y3, y4, y5, y6, y7, y8⟩ := glue hBG hM ha hC0 hs0 hCe hse hCc (b := fun k => tc k - 1) hsb
  have he : ∀ m, 1 ≤ e m := by
    intro m
    by_contra hcon
    have hem : (e m : ℝ) ≤ 0 := by exact_mod_cast (by omega : e m ≤ 0)
    let f0 : ℂ → σ → ℂ := fun w i => Y w i m
    have hf0 : D.Web M a f0 := Web.of hM y1 y3 m
    let gI : ℂ → σ → ℂ := fun w k => Complex.exp (((tc k - 1 : ℝ) : ℂ) * w) * (H (Complex.exp (-w)) k m * Complex.exp (e m * w))
    have hfI : ∀ w : ℂ, 0 < w.re → f0 w = Cc *ᵥ gI w := by
      intro w hw
      simp only [f0]
      rw [y8 w hw, PhI, Matrix.mul_assoc, colmul]
      simp only [mul_diagonal]; rfl
    have hH : ∀ k, Tendsto (fun w : ℂ => H (Complex.exp (-w)) k m) (comap Complex.re atTop) (𝓝 (H 0 k m)) := fun k =>
      ((y6 k m).continuousAt.tendsto).comp eln
    have h1 : Tendsto gI (comap Complex.re atTop) (𝓝 0) := by
      rw [tendsto_pi_nhds]; intro k
      have h2 := (el (c := tc k - 1 + e m) (by linarith [htc k])).mul (hH k)
      rw [zero_mul] at h2
      refine h2.congr fun w => ?_
      simp only [gI]
      rw [show (((tc k - 1 + e m : ℝ)) : ℂ) * w = ((tc k - 1 : ℝ) : ℂ) * w + e m * w by push_cast; ring, Complex.exp_add]; ring
    have h2 : Tendsto f0 (comap Complex.re atTop) (𝓝 0) := by
      have hcts : Continuous fun x : σ → ℂ => Cc *ᵥ x := by fun_prop
      have h3 := (hcts.tendsto 0).comp h1
      rw [mulVec_zero] at h3
      refine h3.congr' ?_
      filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with w hw
      exact (hfI w hw).symm
    have h3 := hf0.zero hM (fun q hq z0 hz0 => col_bd hM ht0 hte y1 y4 y5 m q hq z0 hz0) h2 1 ((ns_iff hM 1).mp (Or.inl (by simp)))
    exact (y2 1).ne_zero (Matrix.det_eq_zero_of_column_eq_zero m fun i => congrFun h3 i)
  obtain ⟨l0, hl0⟩ := ang_nat hC0 ht0 hs0
  choose l hl using fun j => ang_nat (hCe j) (hte j) (hse j)
  have hdeg := deg hM (fun g => D.R_det_pow g) hC0 hCe hCc hl0 hl y1 y2 y3 y4 y5 y6 y7 y8
  have hsum : (Fintype.card σ : ℝ) ≤ ∑ k, (e k : ℝ) := by
    calc (Fintype.card σ : ℝ) = ∑ _k : σ, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun k _ => by exact_mod_cast he k
  have hm : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  rw [← hl0, Finset.sum_congr rfl fun j _ => (hl j).symm, ← Finset.mul_sum, ← mul_add] at hdeg
  have h4 := le_of_mul_le_mul_left hdeg hm
  rw [Finset.sum_sub_distrib] at h4
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h4
  linarith

/-- the conjugate representation -/
noncomputable def bar (D : Rp σ W) : Rp σ W := ⟨((starRingEnd ℂ).mapMatrix : Matrix σ σ ℂ →+* Matrix σ σ ℂ).toMonoidHom.comp D.ρ, D.c⟩

noncomputable def tb (t : σ → ℝ) : σ → ℝ := fun k => if t k = 0 then 0 else 1 - t k

theorem tb_sum (t : σ → ℝ) : ∑ k, tb t k = (∑ k, if t k = 0 then (0 : ℝ) else 1) - ∑ k, t k := by
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
  simp only [tb]; split_ifs with h
  · rw [h, sub_zero]
  · rfl

theorem bar_rel {g : W} {C : Matrix σ σ ℂ} {t : σ → ℝ} (h : D.R g * C = C * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * t k))) :
    D.bar.R g * (starRingEnd ℂ).mapMatrix C = (starRingEnd ℂ).mapMatrix C * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * tb t k)) := by
  have h1 := congrArg (starRingEnd ℂ).mapMatrix h
  rw [map_mul, map_mul] at h1
  refine h1.trans ?_
  congr 1
  rw [RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero _)]
  congr 1; funext k
  change (starRingEnd ℂ) (Complex.exp (2 * Real.pi * Complex.I * t k)) = _
  rw [← Complex.exp_conj]
  have h2 : (starRingEnd ℂ) (2 * Real.pi * Complex.I * t k) = -(2 * Real.pi * Complex.I * t k) := by
    simp [Complex.conj_ofReal, map_ofNat]
  rw [h2]
  simp only [tb]; split_ifs with h3
  · rw [h3]; simp
  · push_cast; rw [mul_sub, Complex.exp_sub, mul_one, Complex.exp_two_pi_mul_I, Complex.exp_neg, one_div]

theorem bar_unit {C : Matrix σ σ ℂ} (hC : IsUnit C.det) : IsUnit ((starRingEnd ℂ).mapMatrix C).det := by
  rw [← RingHom.map_det]; exact hC.map _

/-- Lemma 7: the angle sums are equal when the codimensions add up to `n` -/
theorem ang_eq (hBG : BGSplit) (hM : 1 ≤ M) (ha : ∀ j, a (j + M) = D.c * a j * D.c⁻¹) {C0 : Matrix σ σ ℂ} {t0 : σ → ℝ} {Ce : ℕ → Matrix σ σ ℂ} {te : ℕ → σ → ℝ} {Cc : Matrix σ σ ℂ} {tc : σ → ℝ}
    (hC0 : IsUnit C0.det) (ht0 : ∀ k, 0 ≤ t0 k ∧ t0 k < 1) (hs0 : D.R (pr a M * D.c) * C0 = C0 * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * t0 k)))
    (hc0 : (D.cod (pr a M * D.c) : ℝ) = ∑ k, if t0 k = 0 then 0 else 1)
    (hCe : ∀ j, IsUnit (Ce j).det) (hte : ∀ j k, 0 ≤ te j k ∧ te j k < 1) (hse : ∀ j : ℕ, D.R (a j)⁻¹ * Ce j = Ce j * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * te j k)))
    (hce : ∀ j : ℕ, (D.cod (a j)⁻¹ : ℝ) = ∑ k, if te j k = 0 then 0 else 1)
    (hCc : IsUnit Cc.det) (htc : ∀ k, 0 ≤ tc k ∧ tc k < 1) (hsc : D.R D.c * Cc = Cc * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * tc k)))
    (hcc : (D.cod D.c : ℝ) = ∑ k, if tc k = 0 then 0 else 1) (hfull : D.cod D.c = Fintype.card σ)
    (hlen : D.cod (pr a M * D.c) + ∑ i ∈ Finset.range M, D.cod (a (i + 1)) = Fintype.card σ) :
    ∑ k, tc k = ∑ k, t0 k + ∑ j ∈ Finset.range M, ∑ k, te j k := by
  have hpos : ∀ k, tc k ≠ 0 := by
    intro k hk
    have h1 : (∑ k, if tc k = 0 then (0 : ℝ) else 1) < ∑ _k : σ, (1 : ℝ) := by
      refine Finset.sum_lt_sum (fun k _ => by split_ifs <;> norm_num) ⟨k, Finset.mem_univ _, by rw [if_pos hk]; norm_num⟩
    rw [← hcc, hfull] at h1; simp at h1
  have tb0 : ∀ {t : σ → ℝ}, (∀ k, 0 ≤ t k ∧ t k < 1) → ∀ k, 0 ≤ tb t k := fun h k => by
    simp only [tb]; split_ifs
    · exact le_rfl
    · linarith [(h k).2]
  refine le_antisymm (ang_le hBG hM ha hC0 (fun k => (ht0 k).1) hs0 hCe (fun j k => (hte j k).1) hse hCc (fun k => (htc k).2) hsc) ?_
  have h1 := ang_le (D := D.bar) hBG hM ha (bar_unit hC0) (tb0 ht0) (bar_rel hs0) (Ce := fun j => (starRingEnd ℂ).mapMatrix (Ce j)) (te := fun j => tb (te j))
    (fun j => bar_unit (hCe j)) (fun j => tb0 (hte j)) (fun j => bar_rel (hse j)) (bar_unit hCc) (tc := tb tc) (fun k => by
      simp only [tb]; rw [if_neg (hpos k)]; linarith [lt_of_le_of_ne (htc k).1 (Ne.symm (hpos k))]) (bar_rel hsc)
  simp only [tb_sum] at h1
  rw [← hcc, ← hc0, Finset.sum_sub_distrib, Finset.sum_congr rfl fun j _ => (hce j).symm] at h1
  have h2 : (D.cod (pr a M * D.c) : ℝ) + ∑ j ∈ Finset.range M, (D.cod (a j)⁻¹ : ℝ) = D.cod D.c := by
    rw [hfull, ← hlen, sum_shift ha]; push_cast
    congr 1; exact Finset.sum_congr rfl fun j _ => by rw [cod_inv]
  linarith

end Rp

end

section

namespace CDat

open Rp

variable {W : Type} [Group W] [Fintype W] {D : CDat σ W} {M : ℕ} {a : ℤ → W}

/-- the exponents at infinity -/
theorem specInf (D : CDat σ W) {C : Matrix σ σ ℂ} {t : σ → ℝ} (hC : IsUnit C.det) (ht : ∀ k, 0 ≤ t k ∧ t k < 1)
    (hs : D.R D.c * C = C * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * t k))) : ∃ (b : σ → ℝ) (k0 : σ) (β : ℂ),
    D.R D.c * C = C * diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * b k)) ∧ ∑ k, b k = ∑ k, t k - (Fintype.card σ - 1) ∧
    b k0 = 1 / D.h ∧ (∀ k, k ≠ k0 → b k < 0) ∧ (fun i => C i k0) = β • D.v1 := by
  classical
  have hh : (2 : ℝ) ≤ D.h := by exact_mod_cast D.h_ge
  have hcol : ∀ k, D.act D.c (fun i => C i k) = Complex.exp (2 * Real.pi * Complex.I * t k) • (fun i => C i k) := fun k => col_rel hs k
  have hx : C *ᵥ (C⁻¹ *ᵥ D.v1) = D.v1 := by rw [mulVec_mulVec, mul_nonsing_inv _ hC, one_mulVec]
  set x := C⁻¹ *ᵥ D.v1
  have hx0 : ∃ k, x k ≠ 0 := by
    by_contra h; push Not at h
    apply D.v1_ne; rw [← hx, show x = 0 from funext h, mulVec_zero]
  obtain ⟨k0, hk0⟩ := hx0
  have h1 : Complex.exp (2 * Real.pi * Complex.I * t k0) = D.ze := by
    have h2 : C *ᵥ ((diagonal (fun k => Complex.exp (2 * Real.pi * Complex.I * t k))) *ᵥ x) = C *ᵥ (D.ze • x) := by
      rw [mulVec_mulVec, ← hs, ← mulVec_mulVec, hx, mulVec_smul, hx]; exact D.c_v1
    have h3 := congrArg (fun y => C⁻¹ *ᵥ y) h2
    simp only [mulVec_mulVec, ← Matrix.mul_assoc, nonsing_inv_mul _ hC, Matrix.one_mul, one_mulVec] at h3
    have h4 := congrFun h3 k0
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h4
    exact mul_right_cancel₀ hk0 h4
  have h2 : t k0 = 1 / D.h := by
    have h3 := tau_exp (t k0)
    have h4 := tau_exp (1 / D.h)
    rw [h1] at h3
    have h5 : Complex.exp (2 * Real.pi * Complex.I * ((1 / D.h : ℝ) : ℂ)) = D.ze := by rw [ze]; congr 1; push_cast; ring
    rw [h5, h3, Int.fract_eq_self.mpr (ht k0), Int.fract_eq_self.mpr ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩] at h4
    exact h4
  obtain ⟨β, hβ⟩ := D.v1_mult (fun i => C i k0) (by rw [hcol, h1])
  refine ⟨fun k => if k = k0 then t k else t k - 1, k0, β, ?_, ?_, by simp [h2], fun k hk => ?_, hβ⟩
  · rw [hs]; congr 2; funext k
    beta_reduce
    split_ifs
    · rfl
    · push_cast; rw [mul_sub, Complex.exp_sub, mul_one, Complex.exp_two_pi_mul_I, div_one]
  · have h3 : ∀ k, (if k = k0 then t k else t k - 1) = t k - 1 + if k = k0 then 1 else 0 := fun k => by split_ifs <;> ring
    simp only [h3]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ k0]
    simp; linarith
  · simp only [if_neg hk]; linarith [(ht k).2]

theorem eLL : D.e D.last = 1 := by simp [CDat.e]

theorem eLN (j : σ) (h : j ≠ D.last) : D.e j = 0 := by simp [CDat.e, h]

/-- Lemma 10: each label with the length condition comes from a point (uses the splitting theorem) -/
theorem sur (hBG : BGSplit) (hM : 1 ≤ M) (ha : ∀ j, a (j + M) = D.c * a j * D.c⁻¹)
    (hlen : D.cod (pr a M * D.c) + ∑ i ∈ Finset.range M, D.cod (a (i + 1)) = Fintype.card σ) :
    ∃ p f, D.WL M a p f ∧ D.Rts M p := by
  classical
  obtain ⟨C0, t0, hC0, ht0, hs0, hc0⟩ := D.spec (pr a M * D.c)
  choose Ce te hCe hte hse hce using fun j : ℕ => D.spec (a j)⁻¹
  obtain ⟨Cc, tc, hCc, htc, hsc', hcc⟩ := D.spec D.c
  obtain ⟨b, k0, β, hsc, hb, hb0, hbn, hβ⟩ := D.specInf hCc htc hsc'
  have hang := ang_eq hBG hM ha hC0 ht0 hs0 hc0 hCe hte hse hce hCc htc hsc' hcc D.cod_c hlen
  obtain ⟨e, φ0, φe, H, Y, y1, y2, y3, y4, y5, y6, y7, y8⟩ := glue hBG hM ha hC0 hs0 hCe hse hCc hsc
  have hh : (2 : ℝ) ≤ D.h := by exact_mod_cast D.h_ge
  have hh0 : (D.h : ℂ) ≠ 0 := by exact_mod_cast D.h_pos.ne'
  obtain ⟨l0, hl0⟩ := ang_nat hC0 (fun k => (ht0 k).1) hs0
  choose l hl using fun j => ang_nat (hCe j) (fun k => (hte j k).1) (hse j)
  have hdeg0 := deg hM (fun g => D.R_det_pow g) hC0 hCe hCc hl0 hl y1 y2 y3 y4 y5 y6 y7 y8
  have hmW : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  rw [← hl0, Finset.sum_congr rfl fun j _ => (hl j).symm, ← Finset.mul_sum, ← mul_add] at hdeg0
  have hdeg1 := le_of_mul_le_mul_left hdeg0 hmW
  have hdeg : ∑ k, e k ≤ Fintype.card σ - 1 := by
    have : (∑ k, (e k : ℝ)) ≤ Fintype.card σ - 1 := by linarith
    exact_mod_cast this
  obtain ⟨m, hm⟩ : ∃ m, e m ≤ 0 := by
    by_contra h; push Not at h
    have : (Fintype.card σ : ℤ) ≤ ∑ k, e k := by
      calc (Fintype.card σ : ℤ) = ∑ _k : σ, (1 : ℤ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun k _ => h k
    omega
  let f0 : ℂ → σ → ℂ := fun w i => Y w i m
  have hf0 : D.Web M a f0 := Web.of hM y1 y3 m
  have hne0 : ∀ w, f0 w ≠ 0 := fun w h => (y2 w).ne_zero (Matrix.det_eq_zero_of_column_eq_zero m fun i => congrFun h i)
  let gI : ℂ → σ → ℂ := fun w k => Complex.exp (b k * w) * (H (Complex.exp (-w)) k m * Complex.exp (e m * w))
  have hfI : ∀ w : ℂ, 0 < w.re → f0 w = Cc *ᵥ gI w := by
    intro w hw
    simp only [f0]
    rw [y8 w hw, PhI, Matrix.mul_assoc, colmul]
    simp only [mul_diagonal]; rfl
  let xI : σ → ℂ := fun k => if k = k0 ∧ e m = 0 then H 0 k m else 0
  have hH : ∀ k, Tendsto (fun w : ℂ => H (Complex.exp (-w)) k m) (comap Complex.re atTop) (𝓝 (H 0 k m)) := fun k =>
    ((y6 k m).continuousAt.tendsto).comp eln
  have hem : (e m : ℝ) ≤ 0 := by exact_mod_cast hm
  have hlimI : Tendsto (fun w => Complex.exp (-(w / D.h)) • f0 w) (comap Complex.re atTop) (𝓝 (Cc *ᵥ xI)) := by
    have h1 : Tendsto (fun w => fun k => Complex.exp (((b k - 1 / D.h + e m : ℝ) : ℂ) * w) * H (Complex.exp (-w)) k m) (comap Complex.re atTop) (𝓝 xI) := by
      rw [tendsto_pi_nhds]; intro k
      by_cases h : k = k0 ∧ e m = 0
      · simp only [xI, if_pos h]
        refine (hH k).congr fun w => ?_
        rw [h.1, hb0, h.2]; simp
      · simp only [xI, if_neg h]
        have hneg : b k - 1 / D.h + e m < 0 := by
          have hp : (0 : ℝ) < 1 / D.h := by positivity
          by_cases hk : k = k0
          · have : e m ≠ 0 := fun h' => h ⟨hk, h'⟩
            have h2 : (e m : ℝ) < 0 := lt_of_le_of_ne hem (by exact_mod_cast this)
            rw [hk, hb0]; linarith
          · linarith [hbn k hk]
        simpa using (el hneg).mul (hH k)
    have hcts : Continuous fun x : σ → ℂ => Cc *ᵥ x := by fun_prop
    refine ((hcts.tendsto xI).comp h1).congr' ?_
    filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with w hw
    rw [hfI w hw, ← mulVec_smul]
    simp only [Function.comp]
    congr 1; funext k
    simp only [gI, Pi.smul_apply, smul_eq_mul]
    rw [show ((b k - 1 / D.h + e m : ℝ) : ℂ) * w = -(w / D.h) + b k * w + e m * w by push_cast; ring, Complex.exp_add, Complex.exp_add]; ring
  -- the basic invariants along the section
  let γ : σ → ℂ := fun j => if j = D.last then D.P (Cc *ᵥ xI) D.last else 0
  have key : ∀ j, ∃ q : ℂ, ∀ w, Complex.exp w ^ M ≠ 1 → eval (f0 w) (D.p j) = q + γ j * Complex.exp w := by
    intro j
    have hper : ∀ w, eval (f0 (w + 2 * Real.pi * Complex.I)) (D.p j) = eval (f0 w) (D.p j) := fun w => by rw [hf0.per]; exact inv_p j _ _
    obtain ⟨Φ, h1, h2⟩ := desc hM (G := fun w => eval (f0 w) (D.p j)) (hf0.inv_diff hM (D.p j) (inv_p j)) hper (by
      intro z0 hz0
      rcases hz0 with rfl | hz0
      · obtain ⟨B, hB⟩ := colbd y4.1 m
        obtain ⟨K, hK⟩ := pbd (D.p j) C0 B
        refine ⟨K, ?_⟩
        filter_upwards [mem_nhdsWithin_of_mem_nhds hB, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with z hz1 hz2 w hw
        have hz3 : ‖Complex.exp w‖ < 1 := by rw [hw]; simpa using hz2
        have h3 : f0 w = D.act (lam a (fl M w.im))⁻¹ (C0 *ᵥ fun k => Complex.exp (t0 k * w) * φ0 z k m) := by
          rw [← colmul, ← hw]
          simp only [f0]; rw [y4.2.2 w hz3, Ph0, Matrix.mul_assoc]; rfl
        rw [h3, inv_p]
        refine hK _ (hz1 _ fun k => ?_)
        rw [Complex.norm_exp] at hz3 ⊢
        have h5 : w.re < 0 := Real.exp_lt_one_iff.mp hz3
        have h6 : (t0 k * w : ℂ).re = t0 k * w.re := by simp
        rw [h6]; exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (ht0 k).1 h5.le)
      · obtain ⟨i, hi, rfl⟩ := root_cases hM hz0
        set w1 : ℂ := ⟨0, st M i⟩ with hw1
        obtain ⟨B, hB⟩ := colbd (y5 i hi).1 m
        obtain ⟨K, hK⟩ := pbd (D.p j) (Ce i) B
        refine bd_root hper w1 (C := K) ?_
        have h4 : hs' M i ∈ 𝓝 w1 := (strip_open _ _).mem_nhds ⟨by change _ < st M i; linarith [(piM hM).1], by change st M i < _; linarith [(piM hM).1]⟩
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Complex.continuous_exp.continuousAt.eventually hB), mem_nhdsWithin_of_mem_nhds h4,
          mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds w1 one_pos)] with u hu1 hu2 hu3
        have h3 : f0 u = Ce i *ᵥ fun k => Complex.exp (te i k * Complex.log (u - w1)) * φe i (Complex.exp u) k m := by
          rw [← colmul]
          simp only [f0]; rw [(y5 i hi).2.2 u hu2, PhE]
        rw [h3]
        refine hK _ (hu1 _ fun k => ?_)
        rw [Complex.norm_exp]
        have h6 : (te i k * Complex.log (u - w1) : ℂ).re = te i k * Real.log ‖u - w1‖ := by simp [Complex.log_re]
        rw [h6]
        refine Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (hte i k).1 (Real.log_nonpos (norm_nonneg _) ?_))
        rw [Metric.mem_ball, dist_eq_norm] at hu3; exact hu3.le)
    have h3 : Tendsto (fun w => (Complex.exp w)⁻¹ * eval (f0 w) (D.p j)) (comap Complex.re atTop) (𝓝 (γ j)) := by
      have h4 : Tendsto (fun w => eval (Complex.exp (-(w / D.h)) • f0 w) (D.p j)) (comap Complex.re atTop) (𝓝 (D.P (Cc *ᵥ xI) j)) :=
        ((MvPolynomial.continuous_eval (D.p j)).tendsto _).comp hlimI
      have h5 : ∀ w, (Complex.exp w)⁻¹ * eval (f0 w) (D.p j) = Complex.exp ((((D.d j : ℝ) / D.h - 1 : ℝ) : ℂ) * w) * eval (Complex.exp (-(w / D.h)) • f0 w) (D.p j) := by
        intro w
        rw [hom_eval (D.hom j), ← mul_assoc, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_neg]
        congr 2; push_cast; ring
      simp only [h5]
      by_cases hj : j = D.last
      · simp only [γ, if_pos hj]
        subst hj
        rw [D.d_last]
        have : ((D.h : ℝ) / D.h - 1) = 0 := by rw [div_self (by linarith), sub_self]
        simpa [this] using h4
      · simp only [γ, if_neg hj]
        have hneg : (D.d j : ℝ) / D.h - 1 < 0 := by
          have : (D.d j : ℝ) < D.h := by exact_mod_cast D.d_lt j hj
          rw [sub_neg, div_lt_one (by linarith)]; exact this
        simpa using (el hneg).mul h4
    refine ⟨Φ 0, fun w hw => ?_⟩
    have h4 := entire_affine h1 (desc_lim hM (G := fun w => (Complex.exp w)⁻¹ * eval (f0 w) (D.p j)) (Φ := fun z => z⁻¹ * Φ z) (fun w hw => by rw [h2 w hw]) h3) (Complex.exp w)
    rw [← h2 w hw]; exact h4
  choose q hq using key
  set g0 : ℂ := D.P (Cc *ᵥ xI) D.last with hg0
  have hPf : ∀ w, Complex.exp w ^ M ≠ 1 → D.P (f0 w) = q + (Complex.exp w * g0) • D.e := by
    intro w hw; funext j
    rw [Pi.add_apply, Pi.smul_apply]
    refine (hq j w hw).trans ?_
    simp only [γ]
    by_cases hj : j = D.last
    · subst hj; rw [if_pos rfl, eLL]; simp [hg0, mul_comm]
    · rw [if_neg hj, eLN _ hj]; simp
  have hg0n : g0 ≠ 0 := by
    intro h0
    -- constant on the right half plane
    have h1 : ∀ w ∈ {u : ℂ | 0 < u.re}, f0 w ∈ D.P ⁻¹' {q} := fun w hw => by
      rw [Set.mem_preimage, hPf w ((ns_iff hM w).mp (Or.inl (ne_of_gt hw))), h0, mul_zero, zero_smul, add_zero]; rfl
    have h2 : ContinuousOn f0 {u : ℂ | 0 < u.re} := fun w hw => (hf0.an2 w hw).continuousAt.continuousWithinAt
    have h3 : (f0 '' {u : ℂ | 0 < u.re}).Subsingleton :=
      Set.Countable.isTotallyDisconnected ((D.fiber_finite q).subset (Set.image_subset_iff.mpr h1)).countable _ subset_rfl ((right_convex 0).isPreconnected.image _ h2)
    have h4 : (1 : ℂ) ∈ {u : ℂ | 0 < u.re} := by simp
    have h5 := h3 ⟨_, sh_pos h4, rfl⟩ ⟨_, h4, rfl⟩
    rw [hf0.per] at h5
    exact hne0 1 (D.c_fix _ h5)
  have hxI : xI ≠ 0 := by
    intro h; apply hg0n; rw [hg0, h, mulVec_zero, P_zero]; rfl
  have hem0 : e m = 0 := by
    by_contra h; exact hxI (funext fun k => if_neg fun h' => h h'.2)
  have hxv : Cc *ᵥ xI = (H 0 k0 m * β) • D.v1 := by
    have h1 : xI = Pi.single k0 (H 0 k0 m) := by
      funext k; simp only [xI, hem0, and_true]
      by_cases h : k = k0
      · subst h; simp
      · simp [h]
    rw [h1, mulVec_single, mul_smul, ← hβ]; funext i; simp [mul_comm]
  set α : ℂ := H 0 k0 m * β with hα
  have hαn : α ≠ 0 := by
    intro h; apply hg0n; rw [hg0, hxv, h, zero_smul, P_zero]; rfl
  have hgα : g0 = -α ^ D.h := by
    rw [hg0, hxv, P_smul, P_v1, sc_e, Pi.smul_apply, eLL]; simp
  have hWL : D.WL M a (D.sc α⁻¹ q) (fun w => α⁻¹ • f0 w) := by
    refine ⟨hf0.smul _, fun w hw => ?_, ?_⟩
    · beta_reduce
      rw [P_smul, hPf w ((ns_iff hM w).mp hw), sc_line, qe, sub_eq_add_neg, ← neg_smul]
      congr 2
      rw [hgα, inv_pow]; field_simp
    · have h1 : Tendsto (fun w => fun k => gI w k - Complex.exp (w / D.h) * xI k) (comap Complex.re atTop) (𝓝 0) := by
        rw [tendsto_pi_nhds]; intro k
        by_cases hk : k = k0
        · subst hk
          have h2 : Tendsto (fun w : ℂ => dslope (fun z => H z k m) 0 (Complex.exp (-w))) (comap Complex.re atTop) (𝓝 (dslope (fun z => H z k m) 0 0)) :=
            ((continuousAt_dslope_same.mpr (y6 k m).differentiableAt).tendsto).comp eln
          have h3 := (el (c := 1 / D.h - 1) (by rw [sub_neg, div_lt_one (by linarith)]; linarith)).mul h2
          rw [zero_mul] at h3
          refine h3.congr fun w => ?_
          have h4 : H (Complex.exp (-w)) k m - H 0 k m = Complex.exp (-w) * dslope (fun z => H z k m) 0 (Complex.exp (-w)) := by
            rw [dslope_of_ne _ (Complex.exp_ne_zero _), slope_def_field, sub_zero, mul_div_cancel₀ _ (Complex.exp_ne_zero _)]
          simp only [gI, xI, hem0, and_true, if_true]
          rw [hb0]
          have h5 : Complex.exp (((1 / D.h - 1 : ℝ) : ℂ) * w) = Complex.exp (w / D.h) * Complex.exp (-w) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [h5, mul_assoc, ← h4]
          have h6 : (((1 / D.h : ℝ) : ℂ)) * w = w / D.h := by push_cast; ring
          rw [h6]; simp; ring
        · have h3 := (el (hbn k hk)).mul (hH k)
          rw [zero_mul] at h3
          refine h3.congr fun w => ?_
          simp only [gI, xI, hem0, and_true, if_neg hk]; simp
      have hcts : Continuous fun x : σ → ℂ => α⁻¹ • (Cc *ᵥ x) := by fun_prop
      have h2 := (hcts.tendsto 0).comp h1
      rw [mulVec_zero, smul_zero] at h2
      refine h2.congr' ?_
      filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with w hw
      simp only [Function.comp]
      have h3 : (fun k => gI w k - Complex.exp (w / D.h) * xI k) = gI w - Complex.exp (w / D.h) • xI := rfl
      rw [h3, mulVec_sub, mulVec_smul, hxv, ← hfI w hw, smul_sub, smul_smul, smul_smul, show α⁻¹ * Complex.exp (w / D.h) * α = Complex.exp (w / D.h) by field_simp]
  exact ⟨_, _, hWL, hWL.rts hM⟩

end CDat

end

end NCL.CRG

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder

namespace NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

section

namespace Rp

variable {W : Type} [Group W] [Fintype W] (D : Rp σ W) {M : ℕ}

def rp {G : Type} [Group G] {M : ℕ} (y : Fin M → G) : G := (List.ofFn y).reverse.prod

/-- extension of a tuple to all integers -/
def xt (hM : 1 ≤ M) (y : Fin M → W) (j : ℤ) : W :=
  D.c ^ (j / M) * y ⟨(j % M).toNat, by
    have h1 : (0 : ℤ) < M := by exact_mod_cast hM
    have := Int.emod_nonneg j h1.ne'; have := Int.emod_lt_of_pos j h1; omega⟩ * (D.c ^ (j / M))⁻¹

/-- the label of a tuple -/
def lab (hM : 1 ≤ M) (y : Fin M → W) (j : ℤ) : W := (D.xt hM y (j - 1))⁻¹

theorem xt_nat (hM : 1 ≤ M) (y : Fin M → W) (i : Fin M) : D.xt hM y ((i : ℕ) : ℤ) = y i := by
  have hi : ((i : ℕ) : ℤ) < M := by exact_mod_cast i.2
  have h1 : ((i : ℕ) : ℤ) / M = 0 := Int.ediv_eq_zero_of_lt (by omega) hi
  have h2 : ((i : ℕ) : ℤ) % M = (i : ℕ) := Int.emod_eq_of_lt (by omega) hi
  simp only [xt, h1, h2, zpow_zero, one_mul, inv_one, mul_one, Int.toNat_natCast]

theorem xt_per (hM : 1 ≤ M) (y : Fin M → W) (j : ℤ) : D.xt hM y (j + M) = D.c * D.xt hM y j * D.c⁻¹ := by
  have h1 : (M : ℤ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have h2 : (j + M) / M = j / M + 1 := by rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self h1]
  simp only [xt, Int.add_emod_right, h2]
  rw [add_comm (j / (M : ℤ)) 1, _root_.zpow_one_add]; group

theorem xt_uniq (hM : 1 ≤ M) {g : ℤ → W} (h : ∀ j, g (j + M) = D.c * g j * D.c⁻¹) {y : Fin M → W} (hy : ∀ i : Fin M, g ((i : ℕ) : ℤ) = y i) : g = D.xt hM y := by
  have h1 : (0 : ℤ) < M := by exact_mod_cast hM
  funext j
  have h2 := a_addM h (j % M) (j / M)
  rw [show j % M + j / M * M = j by have := Int.emod_add_mul_ediv j M; linarith] at h2
  have h3 := Int.emod_nonneg j h1.ne'
  have h4 := Int.emod_lt_of_pos j h1
  rw [h2, xt, ← hy]; simp only [Int.toNat_of_nonneg h3]

theorem lab_per (hM : 1 ≤ M) (y : Fin M → W) (j : ℤ) : D.lab hM y (j + M) = D.c * D.lab hM y j * D.c⁻¹ := by
  rw [lab, show j + M - 1 = j - 1 + M by ring, xt_per, lab]; group

theorem lab_succ (hM : 1 ≤ M) (y : Fin M → W) (i : Fin M) : D.lab hM y (((i : ℕ) : ℤ) + 1) = (y i)⁻¹ := by
  rw [lab, add_sub_cancel_right, xt_nat]

theorem pr_eq (a : ℤ → W) (k : ℕ) : pr a k = (rp fun i : Fin k => (a ((i : ℕ) + 1))⁻¹)⁻¹ := by
  induction k with
  | zero => simp [pr, rp]
  | succ k ih =>
    rw [pr, ih, rp, rp, List.ofFn_succ']
    simp

theorem pr_lab (hM : 1 ≤ M) (y : Fin M → W) : pr (D.lab hM y) M = (rp y)⁻¹ := by
  rw [pr_eq]; congr 2; funext i; rw [lab_succ, inv_inv]

theorem lab_of (hM : 1 ≤ M) {a : ℤ → W} (h : ∀ j, a (j + M) = D.c * a j * D.c⁻¹) : a = D.lab hM (fun i => (a ((i : ℕ) + 1))⁻¹) := by
  have h1 : (fun j => (a (j + 1))⁻¹) = D.xt hM (fun i => (a ((i : ℕ) + 1))⁻¹) := xt_uniq D hM (fun j => by
    rw [show j + M + 1 = j + 1 + M by ring, h]; group) (fun i => rfl)
  funext j
  have := congrFun h1 (j - 1)
  rw [lab, ← this, sub_add_cancel, inv_inv]

theorem lab_inj (hM : 1 ≤ M) {y y' : Fin M → W} (h : D.lab hM y = D.lab hM y') : y = y' := by
  funext i
  have := congrFun h (((i : ℕ) : ℤ) + 1)
  rwa [lab_succ, lab_succ, _root_.inv_inj] at this

/-- the length condition -/
def Len (y : Fin M → W) : Prop := D.cod ((rp y)⁻¹ * D.c) + ∑ i, D.cod (y i) = Fintype.card σ

/-- parking elements -/
def PkD (M : ℕ) : Set (Set W × (Fin M → W)) :=
  {a | (∃ u, a.1 = {g | ∃ t, D.fixS ((rp a.2)⁻¹ * D.c) ≤ D.fixS t ∧ g = u * t}) ∧ D.Len a.2}

variable {D}

theorem sum_lab (hM : 1 ≤ M) (y : Fin M → W) : ∑ i ∈ Finset.range M, D.cod (D.lab hM y (i + 1)) = ∑ i, D.cod (y i) := by
  rw [Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => by rw [lab_succ, cod_inv]

end Rp

end

section

namespace CDat

open Rp

variable {W : Type} [Group W] [Fintype W] (D : CDat σ W) {M : ℕ}

/-- `z` is the limit at the centre of the section with label `y` -/
def IsB (hM : 1 ≤ M) (y : Fin M → W) (z : σ → ℂ) : Prop :=
  ∃ p f, D.WL M (D.lab hM y) p f ∧ D.Rts M p ∧ Tendsto f (le (st M 0) (st M (0 + 1))) (𝓝 z)

variable {D}

theorem B_exists (hBG : BGSplit) (hM : 1 ≤ M) {y : Fin M → W} (h : D.Len y) : ∃ z, D.IsB hM y z := by
  obtain ⟨p, f, h1, h2⟩ := sur hBG hM (D.lab_per hM y) (by rw [pr_lab, sum_lab]; exact h)
  obtain ⟨Y, -, h3, -⟩ := h1.left hM
  exact ⟨Y 0, p, f, h1, h2, h3 0⟩

theorem lims (hM : 1 ≤ M) {a : ℤ → W} {p : σ → ℂ} {f : ℂ → σ → ℂ} (h1 : D.WL M a p f) {z : σ → ℂ} (h3 : Tendsto f (le (st M 0) (st M (0 + 1))) (𝓝 z)) :
    ∃ Y : ℤ → σ → ℂ, Y 0 = z ∧ (∀ j, D.P (Y j) = p) ∧ (∀ j, Tendsto f (le (st M j) (st M (j + 1))) (𝓝 (Y j))) ∧
      (∀ j, Y (j - 1) = D.act (a j) (Y j)) ∧ (∀ j, Y (j + M) = D.act D.c (Y j)) := by
  obtain ⟨Y, a1, a2, a3, a4⟩ := h1.left hM
  haveI := le_neBot (st_lt hM (lt_add_one 0))
  exact ⟨Y, tendsto_nhds_unique (a2 0) h3, a1, a2, a3, a4⟩

theorem IsB_P (hM : 1 ≤ M) {y : Fin M → W} {z z' : σ → ℂ} {y' : Fin M → W} (h : D.IsB hM y z) (h' : D.IsB hM y' z') (hP : D.P z = D.P z') : y = y' ∧ z = z' := by
  obtain ⟨p, f, h1, h2, h3⟩ := h
  obtain ⟨p', f', h1', h2', h3'⟩ := h'
  obtain ⟨Y, a0, a1, a2, -⟩ := lims hM h1 h3
  obtain ⟨Y', b0, b1, b2, -⟩ := lims hM h1' h3'
  have hp : p = p' := by rw [← a1 0, ← b1 0, a0, b0, hP]
  subst hp
  obtain ⟨c1, c2⟩ := h1.uniq h1' hM h2
  refine ⟨D.lab_inj hM c1, ?_⟩
  haveI := le_neBot (st_lt hM (lt_add_one 0))
  refine tendsto_nhds_unique (h3.congr' ?_) h3'
  exact ((le_basis _ _).eventually_iff).mpr ⟨-1, by norm_num, fun w hw => c2 0 w hw.1⟩

theorem B_uniq (hM : 1 ≤ M) {y : Fin M → W} {z z' : σ → ℂ} (h : D.IsB hM y z) (h' : D.IsB hM y z') : z = z' := by
  have hh := h; have hh' := h'
  obtain ⟨p, f, h1, h2, h3⟩ := h
  obtain ⟨p', f', h1', h2', h3'⟩ := h'
  obtain ⟨Y, a0, a1, -⟩ := lims hM h1 h3
  obtain ⟨Y', b0, b1, -⟩ := lims hM h1' h3'
  exact (IsB_P hM hh hh' (by rw [← a0, ← b0, a1, b1, h1.inj hM h1'])).2

theorem B_fix (hM : 1 ≤ M) {y : Fin M → W} {z : σ → ℂ} (h : D.IsB hM y z) :
    z ∈ D.fixS ((rp y)⁻¹ * D.c) ∧ D.fixS ((rp y)⁻¹ * D.c) = D.Fx z ∧ D.Rts M (D.P z) ∧ D.Len y := by
  obtain ⟨p, f, h1, h2, h3⟩ := h
  obtain ⟨Y, a0, a1, -, a3, a4⟩ := lims hM h1 h3
  obtain ⟨l1, l2, l3⟩ := h1.len hM a1 a3 a4
  rw [pr_lab] at l1 l2 l3
  rw [sum_lab] at l3
  rw [a0] at l1 l2
  exact ⟨D.mem_fixS.mpr l1, l2, by rw [← a0, a1]; exact h2, l3⟩

theorem B_surj (hM : 1 ≤ M) {z : σ → ℂ} (h1 : D.Rts M (D.P z)) : ∃ y z' w, D.IsB hM y z' ∧ D.act w z' = z := by
  obtain ⟨a, f, h2, h3⟩ := exists_WL (D := D) hM h1
  obtain ⟨Y, a1, a2, -⟩ := h2.left hM
  have h4 := D.lab_of hM h3
  obtain ⟨w, hw⟩ := D.orbit (x := Y 0) (x' := z) (a1 0)
  exact ⟨_, Y 0, w, ⟨_, f, h4 ▸ h2, h1, a2 0⟩, hw⟩

theorem st0 (M : ℕ) : st M 0 = 0 := by simp [st]

theorem th_ne : D.th M ≠ 0 := Complex.exp_ne_zero _

theorem B_rot {m : ℕ} (hM : 1 ≤ m + 1) {y : Fin (m + 1) → W} {z : σ → ℂ} (h : D.IsB hM y z) :
    D.IsB hM (Fin.snoc (Fin.tail y) (D.c * y 0 * D.c⁻¹) : Fin (m + 1) → W) ((D.th (m + 1))⁻¹ • D.act (y 0) z) := by
  obtain ⟨p, f, h1, h2, h3⟩ := h
  obtain ⟨Y, a0, a1, a2, a3, a4⟩ := lims hM h1 h3
  have hl : (fun j => D.lab hM y (j + 1)) = D.lab hM (Fin.snoc (Fin.tail y) (D.c * y 0 * D.c⁻¹) : Fin (m + 1) → W) := by
    have h5 : (fun j => D.xt hM y (j + 1)) = D.xt hM (Fin.snoc (Fin.tail y) (D.c * y 0 * D.c⁻¹) : Fin (m + 1) → W) := by
      refine D.xt_uniq hM (fun j => by rw [show j + ((m + 1 : ℕ) : ℤ) + 1 = j + 1 + ((m + 1 : ℕ) : ℤ) by ring, xt_per]) fun i => ?_
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last]
        have h6 := D.xt_per hM y 0
        have h7 := D.xt_nat hM y 0
        rw [Fin.val_zero, Nat.cast_zero] at h7
        rw [h7, zero_add] at h6
        rw [← h6]; congr 1
      · rw [Fin.snoc_castSucc, Fin.tail, ← D.xt_nat hM y i.succ]; congr 1
    funext j
    have := congrFun h5 (j - 1)
    rw [lab, lab, ← this]; congr 2; ring
  have hr := h1.rot hM
  rw [hl] at hr
  refine ⟨_, _, hr, hr.rts hM, ?_⟩
  have h6 : Y 1 = D.act (y 0) z := by
    have h7 := a3 1
    have h8 := D.lab_succ hM y 0
    rw [Fin.val_zero, Nat.cast_zero, zero_add] at h8
    rw [sub_self, a0, h8] at h7
    rw [h7, ← act_mul, mul_inv_cancel, act_one]
  have h7 : Tendsto (fun w : ℂ => w + (st (m + 1) 1 : ℝ) * Complex.I) (le (st (m + 1) 0) (st (m + 1) (0 + 1))) (le (st (m + 1) 1) (st (m + 1) (1 + 1))) := by
    rw [(le_basis _ _).tendsto_iff (le_basis _ _)]
    intro r hr0
    refine ⟨r, hr0, fun w hw => ⟨⟨?_, ?_⟩, ?_⟩⟩
    · have := hw.1.1; rw [st0] at this; simp; exact this
    · have h9 := hw.1.2
      have h10 : st (m + 1) (1 + 1) = st (m + 1) 1 + st (m + 1) 1 := by unfold st; push_cast; ring
      rw [h10]; rw [zero_add] at h9; simpa using h9
    · have := hw.2; simpa using this
  have h8 := ((a2 1).comp h7).const_smul (D.th (m + 1))⁻¹
  rw [h6] at h8
  exact h8

variable (D) in
def Rel (hM : 1 ≤ M) (a : Set W × (Fin M → W)) (v : σ → ℂ) : Prop := ∃ z, ∃ u ∈ a.1, D.IsB hM a.2 z ∧ v = D.act u z

theorem R1 (hBG : BGSplit) (hM : 1 ≤ M) {a : Set W × (Fin M → W)} (h : a ∈ D.PkD M) : ∃ v, D.Rel hM a v := by
  obtain ⟨⟨u, hu⟩, h2⟩ := h
  obtain ⟨z, hz⟩ := B_exists hBG hM h2
  exact ⟨D.act u z, z, u, by rw [hu]; exact ⟨1, fun x _ => D.mem_fixS.mpr (D.act_one x), by simp⟩, hz, rfl⟩

theorem R2 (hM : 1 ≤ M) {a : Set W × (Fin M → W)} (h : a ∈ D.PkD M) {v v' : σ → ℂ} (h1 : D.Rel hM a v) (h2 : D.Rel hM a v') : v = v' := by
  obtain ⟨⟨u, hu⟩, -⟩ := h
  obtain ⟨z, g, hg, hz, rfl⟩ := h1
  obtain ⟨z', g', hg', hz', rfl⟩ := h2
  obtain rfl := B_uniq hM hz hz'
  have hf := (B_fix hM hz).1
  rw [hu] at hg hg'
  obtain ⟨t, ht, rfl⟩ := hg
  obtain ⟨t', ht', rfl⟩ := hg'
  rw [act_mul, act_mul, D.mem_fixS.mp (ht hf), D.mem_fixS.mp (ht' hf)]

theorem R3 (hM : 1 ≤ M) {a : Set W × (Fin M → W)} {v : σ → ℂ} (w : W) (h : D.Rel hM a v) : D.Rel hM ({g | ∃ t ∈ a.1, g = w * t}, a.2) (D.act w v) := by
  obtain ⟨z, u, hu, hz, rfl⟩ := h
  exact ⟨z, w * u, ⟨u, hu, rfl⟩, hz, by rw [act_mul]⟩

theorem R4 {m : ℕ} (hM : 1 ≤ m + 1) {a : Set W × (Fin (m + 1) → W)} {v : σ → ℂ} (h : D.Rel hM a v) :
    D.Rel hM ({g | ∃ t ∈ a.1, g = t * (a.2 0)⁻¹}, (Fin.snoc (Fin.tail a.2) (D.c * a.2 0 * D.c⁻¹) : Fin (m + 1) → W)) ((D.th (m + 1))⁻¹ • v) := by
  obtain ⟨z, u, hu, hz, rfl⟩ := h
  refine ⟨_, u * (a.2 0)⁻¹, ⟨u, hu, rfl⟩, B_rot hM hz, ?_⟩
  rw [map_smul, act_mul, ← act_mul D.toRp (a.2 0)⁻¹, inv_mul_cancel, act_one]

theorem R5 (hM : 1 ≤ M) {a a' : Set W × (Fin M → W)} (h : a ∈ D.PkD M) (h' : a' ∈ D.PkD M) {v : σ → ℂ} (h1 : D.Rel hM a v) (h2 : D.Rel hM a' v) : a = a' := by
  obtain ⟨A, y⟩ := a
  obtain ⟨A', y'⟩ := a'
  obtain ⟨⟨u, hu⟩, -⟩ := h
  obtain ⟨⟨u', hu'⟩, -⟩ := h'
  obtain ⟨z, g, hg, hz, hv⟩ := h1
  obtain ⟨z', g', hg', hz', hv'⟩ := h2
  simp only at hu hu' hg hg' hz hz'
  have hP : D.P z = D.P z' := by rw [← D.P_act g z, ← D.P_act g' z', ← hv, ← hv']
  obtain ⟨rfl, rfl⟩ := IsB_P hM hz hz' hP
  obtain ⟨hf, hF, -, -⟩ := B_fix hM hz
  rw [hu] at hg; rw [hu'] at hg'
  obtain ⟨t, ht, rfl⟩ := hg
  obtain ⟨t', ht', rfl⟩ := hg'
  rw [hv, act_mul, act_mul, D.mem_fixS.mp (ht hf), D.mem_fixS.mp (ht' hf)] at hv'
  have key : ∀ u u' : W, D.act u z = D.act u' z → {g | ∃ t, D.fixS ((rp y)⁻¹ * D.c) ≤ D.fixS t ∧ g = u * t} ⊆ {g | ∃ t, D.fixS ((rp y)⁻¹ * D.c) ≤ D.fixS t ∧ g = u' * t} := by
    rintro u u' he _ ⟨t, ht, rfl⟩
    refine ⟨u'⁻¹ * u * t, fun x hx => ?_, by group⟩
    rw [mem_fixS, act_mul, D.mem_fixS.mp (ht hx)]
    rw [hF] at hx
    refine hx _ ?_
    rw [act_mul, he, ← act_mul, inv_mul_cancel, act_one]
  refine Prod.ext ?_ rfl
  simp only
  rw [hu, hu']
  exact Set.Subset.antisymm (key u u' hv') (key u' u hv'.symm)

theorem R6 (hM : 1 ≤ M) {a : Set W × (Fin M → W)} {v : σ → ℂ} (h1 : D.Rel hM a v) : D.Rts M (D.P v) := by
  obtain ⟨z, u, -, hz, rfl⟩ := h1
  rw [P_act]; exact (B_fix hM hz).2.2.1

theorem R7 (hM : 1 ≤ M) {v : σ → ℂ} (h : D.Rts M (D.P v)) : ∃ a ∈ D.PkD M, D.Rel hM a v := by
  obtain ⟨y, z, w, hz, hw⟩ := B_surj hM h
  exact ⟨({g | ∃ t, D.fixS ((rp y)⁻¹ * D.c) ≤ D.fixS t ∧ g = w * t}, y), ⟨⟨w, rfl⟩, (B_fix hM hz).2.2.2⟩, z, w,
    ⟨1, fun x _ => D.mem_fixS.mpr (D.act_one x), by simp⟩, hz, hw.symm⟩

end CDat

end

end NCL.CRG

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

open scoped ComplexOrder

namespace NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace CDat

open Rp

variable {W : Type} [Group W] [Fintype W] (D : CDat σ W)

/-! ### polynomial matrices -/
/-- polynomial matrices -/
noncomputable def Jp : Matrix σ σ (MvPolynomial σ ℂ) := Matrix.of fun j s => pderiv s (D.p j)

noncomputable def etap : Matrix σ σ (MvPolynomial σ ℂ) := Matrix.of fun i j => tr D.e (D.Bp i j) - D.Bp i j

noncomputable def Up : Matrix σ σ (MvPolynomial σ ℂ) := (C ((D.eta 0).det)⁻¹ : MvPolynomial σ ℂ) • (D.etap.adjugate * Matrix.of D.Bp)

noncomputable def cp (A : Matrix σ σ (MvPolynomial σ ℂ)) : Matrix σ σ (MvPolynomial σ ℂ) := A.map (aeval D.p)

theorem ev_Jp (x : σ → ℂ) : ev x D.Jp = D.J x := rfl

theorem ev_etap (z : σ → ℂ) : ev z D.etap = D.eta z := by
  ext i j; change eval z (tr D.e (D.Bp i j) - D.Bp i j) = _
  rw [map_sub, eval_tr]; rfl

theorem ev_Up (z : σ → ℂ) : ev z D.Up = D.U z := by
  have h1 : ev z (D.etap.adjugate) = (D.eta z).adjugate := by
    rw [ev, RingHom.map_adjugate]; exact congrArg adjugate (D.ev_etap z)
  have h2 : ev z D.Up = ((D.eta 0).det)⁻¹ • ev z (D.etap.adjugate * Matrix.of D.Bp) := by
    ext i j
    change eval z (((C ((D.eta 0).det)⁻¹ : MvPolynomial σ ℂ) • (D.etap.adjugate * Matrix.of D.Bp)) i j) = _
    rw [Matrix.smul_apply, smul_eq_mul, map_mul, eval_C]; rfl
  rw [h2, ev_mul, h1, U, Matrix.inv_def, D.det_eta z, smul_mul_assoc, Ring.inverse_eq_inv']; rfl

theorem ev_cp (x : σ → ℂ) (A : Matrix σ σ (MvPolynomial σ ℂ)) : ev x (D.cp A) = ev (D.P x) A := by
  ext i j; exact eval_aeval _ _ _

noncomputable def Tmp : Matrix σ σ (MvPolynomial σ ℂ) := Matrix.of fun s j => D.q j s

theorem ev_Tmp (x : σ → ℂ) : ev x D.Tmp = D.Tm x := rfl

noncomputable def Tp (M : ℕ) (s : σ) : MvPolynomial σ ℂ := (D.Tmp * (D.cp D.Up) ^ M) s D.last

/-- the map Theta -/
noncomputable def Th (M : ℕ) (x : σ → ℂ) : σ → ℂ := fun s => eval x (D.Tp M s)

theorem Th_eq (M : ℕ) (x : σ → ℂ) : D.Th M x = D.Tm x *ᵥ (D.U (D.P x) ^ M *ᵥ D.e) := by
  funext s
  have : ev x (D.Tmp * (D.cp D.Up) ^ M) = D.Tm x * D.U (D.P x) ^ M := by
    rw [ev_mul, ev_pow, ev_cp, ev_Up]; rfl
  have h2 := congrFun (congrFun this s) D.last
  rw [mulVec_mulVec, e, mulVec_single_one]; exact h2

theorem Th_act (M : ℕ) (w : W) (x : σ → ℂ) : D.Th M (D.act w x) = D.act w (D.Th M x) := by
  rw [Th_eq, Th_eq, P_act, Tm_act, ← mulVec_mulVec]; rfl

theorem U_sc (z : σ → ℂ) {t : ℂ} (ht : t ≠ 0) :
    diagonal (fun k => t ^ (D.h - D.d k)) * D.U (D.sc t z) = t ^ D.h • (D.U z * diagonal (fun k => t ^ (D.h - D.d k))) := by
  set Δ : Matrix σ σ ℂ := diagonal (fun k => t ^ (D.h - D.d k))
  set Δ' : Matrix σ σ ℂ := diagonal (fun k => t ^ D.d k)
  have h1 : t ^ D.h • D.eta (D.sc t z) = Δ' * D.eta z * Δ := D.eta_sc t z
  have h2 : D.B (D.sc t z) = Δ' * D.B z * Δ := by
    ext i j
    rw [mul_diagonal, diagonal_mul, B_sc]
    have h6 := D.d_le j
    rw [show D.d i + D.h - D.d j = D.d i + (D.h - D.d j) by omega, pow_add]; ring
  have hΔ : IsUnit Δ'.det := by
    rw [det_diagonal]; exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ ht)
  have hu : IsUnit (Δ' * D.eta z).det := by rw [det_mul]; exact hΔ.mul (D.det_eta_unit z)
  have h3 : Δ' * D.eta z * (Δ * D.U (D.sc t z)) = Δ' * D.eta z * (t ^ D.h • (D.U z * Δ)) := by
    rw [← mul_assoc, ← h1, smul_mul_assoc, eta_U, mul_smul_comm, mul_assoc, ← mul_assoc (D.eta z), eta_U, ← mul_assoc, ← h2]
  have := congrArg ((Δ' * D.eta z)⁻¹ * ·) h3
  simpa only [← mul_assoc, nonsing_inv_mul _ hu, one_mul] using this

theorem Th_smul (M : ℕ) (x : σ → ℂ) {t : ℂ} (ht : t ≠ 0) : D.Th M (t • x) = t ^ (M * D.h + 1) • D.Th M x := by
  set Δ : Matrix σ σ ℂ := diagonal (fun k => t ^ (D.h - D.d k)) with hΔ
  have h1 : ∀ k : ℕ, Δ * D.U (D.sc t (D.P x)) ^ k = t ^ (k * D.h) • (D.U (D.P x) ^ k * Δ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, D.U_sc _ ht, mul_smul_comm, smul_smul, ← mul_assoc, ← pow_succ, ← pow_add, add_mul, one_mul]
  have h2 : D.Tm (t • x) = t • (D.Tm x * Δ) := by
    ext s j
    rw [Matrix.smul_apply, Tm_smul, hΔ, mul_diagonal, smul_eq_mul]
    have h5 := D.d_le j
    rw [show D.h + 1 - D.d j = (D.h - D.d j) + 1 by omega, pow_succ]; ring
  have h3 : Δ *ᵥ D.e = D.e := by
    funext i; rw [hΔ, mulVec_diagonal]
    by_cases hi : i = D.last
    · subst hi; simp [e, D.d_last]
    · simp [e, Pi.single_eq_of_ne hi]
  rw [Th_eq, Th_eq, P_smul, h2, smul_mulVec, ← mulVec_mulVec, mulVec_mulVec _ Δ, h1, smul_mulVec, ← mulVec_mulVec, h3]
  simp only [mulVec_smul, smul_smul]
  congr 1; ring

theorem Tp_hom (M : ℕ) (s : σ) : (D.Tp M s).IsHomogeneous (M * D.h + 1) := hom_of_eval fun x =>
  congrFun (D.Th_smul M x two_ne_zero) s

theorem exists_kap (z : σ → ℂ) : ∃ (T : Finset ℂ) (κ : ℂ → σ → ℂ), (∀ s ∈ T, κ s ∈ D.K z s) ∧ (∀ s, D.K z s ≠ ⊥ → s ∈ T) ∧ ∑ s ∈ T, κ s = D.e := D.decomp z D.e

/-- Lemma 2, second half: the component of `e` at a root is not zero -/
theorem kap_ne {z : σ → ℂ} {s : ℂ} {T : Finset ℂ} {κ : ℂ → σ → ℂ} (h1 : ∀ s ∈ T, κ s ∈ D.K z s) (h3 : ∑ s ∈ T, κ s = D.e)
    (hs : s ∈ T) (hK : D.K z s ≠ ⊥) : κ s ≠ 0 := by
  classical
  intro h0
  obtain ⟨y, hy⟩ := D.P_surj (z - s • D.e)
  apply hK
  rw [← mem_Q_iff_K, ← hy]
  let b : σ → ℂ := ∑ t ∈ T, (t - s)⁻¹ • κ t
  have h4 : D.U z *ᵥ b - s • b = D.e := by
    rw [← h3]; simp only [b]
    rw [mulVec_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [mulVec_smul, (D.mem_K).mp (h1 t ht), smul_smul, smul_smul, ← sub_smul]
    by_cases hts : t = s
    · subst hts; rw [h0, smul_zero]
    · have : (t - s)⁻¹ * t - s * (t - s)⁻¹ = 1 := by have := sub_ne_zero.mpr hts; field_simp
      rw [this, one_smul]
  have h5 : D.J y *ᵥ (D.Tm y *ᵥ b) = (D.h : ℂ) • D.e := by
    rw [mulVec_mulVec, ← B_P, hy, ← eta_U_sub, ← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec, h4, eta_e]
  have hh : (D.h : ℂ) ≠ 0 := by exact_mod_cast D.h_pos.ne'
  exact D.e_im (y := y) (u := (D.h : ℂ)⁻¹ • (D.Tm y *ᵥ b)) (by rw [mulVec_smul, h5, smul_smul, inv_mul_cancel₀ hh, one_smul])

theorem Bx (x a : σ → ℂ) (h : D.Tm x *ᵥ a = 0) : D.U (D.P x) *ᵥ a = 0 := by
  have h1 := (D.ker_B x a).mpr h
  rw [← eta_U, ← mulVec_mulVec] at h1
  exact D.eta_inj _ h1

/-- Lemma 6, fixed points: the eigenvalues are 0 or `M`-th roots of unity -/
theorem Th_fix (M : ℕ) (x : σ → ℂ) : D.Th M x = x ↔ ∀ s, D.K (D.P x) s ≠ ⊥ → s * (s ^ M - 1) = 0 := by
  obtain ⟨T, κ, h1, h2, h3⟩ := D.exists_kap (D.P x)
  have e0 : D.Th M x = x ↔ D.Tm x *ᵥ (D.U (D.P x) ^ M *ᵥ D.e - D.e) = 0 := by
    rw [Th_eq, mulVec_sub, Tm_e, sub_eq_zero]
  have e2 : D.U (D.P x) ^ M *ᵥ D.e - D.e = ∑ s ∈ T, (s ^ M - 1) • κ s := by
    rw [← h3, mulVec_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s hs => by rw [D.K_pow (h1 s hs), sub_smul, one_smul]
  rw [e0, e2]
  constructor
  · intro h s hs
    have h4 := D.Bx x _ h
    rw [mulVec_sum] at h4
    have h5 := D.K_sum_zero (v := fun s => D.U (D.P x) *ᵥ ((s ^ M - 1) • κ s)) (fun s hs => by
      rw [mulVec_smul, (D.mem_K).mp (h1 s hs)]; exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (h1 s hs))) h4 s (h2 s hs)
    simp only [mulVec_smul, (D.mem_K).mp (h1 s (h2 s hs)), smul_smul] at h5
    rw [mul_comm]; exact (smul_eq_zero.mp h5).resolve_right (D.kap_ne h1 h3 (h2 s hs) hs)
  · intro h
    refine (D.ker_B x _).mp ?_
    rw [← eta_U, ← mulVec_mulVec, mulVec_sum]
    rw [Finset.sum_eq_zero, mulVec_zero]
    intro s hs
    by_cases hK : D.K (D.P x) s = ⊥
    · have := h1 s hs; rw [hK, Submodule.mem_bot] at this; rw [this, smul_zero, mulVec_zero]
    · rw [mulVec_smul, (D.mem_K).mp (h1 s hs), smul_smul, mul_comm, h s hK, zero_smul]

/-- Lemma 6, zeros -/
theorem Th_zero (M : ℕ) (x : σ → ℂ) (h : D.Th M x = 0) : x = 0 := by
  obtain ⟨T, κ, h1, h2, h3⟩ := D.exists_kap (D.P x)
  rw [Th_eq] at h
  have h4 := D.Bx x _ h
  rw [← h3, mulVec_sum, mulVec_sum] at h4
  have h5 := D.K_sum_zero (v := fun s => D.U (D.P x) *ᵥ (D.U (D.P x) ^ M *ᵥ κ s)) (fun s hs => by
      rw [D.K_pow (h1 s hs), mulVec_smul, (D.mem_K).mp (h1 s hs)]; exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (h1 s hs))) h4
  have h6 : ∀ s, D.K (D.P x) s ≠ ⊥ → s = 0 := by
    intro s hs
    have h7 := h5 s (h2 s hs)
    rw [D.K_pow (h1 s (h2 s hs)), mulVec_smul, (D.mem_K).mp (h1 s (h2 s hs)), smul_smul] at h7
    have h8 := (smul_eq_zero.mp h7).resolve_right (D.kap_ne h1 h3 (h2 s hs) hs)
    rw [← pow_succ] at h8; exact pow_eq_zero_iff (Nat.succ_ne_zero M) |>.mp h8
  have h7 : D.K (D.P x) 0 = ⊤ := by
    rw [eq_top_iff, ← D.diagonalizable (D.P x)]
    refine iSup_le fun s => ?_
    by_cases hs : D.K (D.P x) s = ⊥
    · rw [hs]; exact bot_le
    · rw [h6 s hs]
  have h8 : D.e ∈ D.K (D.P x) 0 := by rw [h7]; trivial
  rw [← D.Tm_e x]; exact (D.K_ker (by rw [zero_smul, sub_zero]) _).mp h8

theorem Th_of_Rts {M : ℕ} {z : σ → ℂ} (h : D.Rts M (D.P z)) : D.Th M z = z := by
  rw [Th_fix]; intro s hs
  exact h s fun h' => hs ((D.mem_Q_iff_K _ s).mp h')

theorem Rts_of_Th {M : ℕ} {z : σ → ℂ} (h : D.Th M z = z) : D.Rts M (D.P z) := by
  rw [Th_fix] at h; intro s hs
  exact h s fun h' => hs ((D.mem_Q_iff_K _ s).mpr h')

/-! ### the derivative of the pencil -/
theorem de_cp (x x' : σ → ℂ) (f : MvPolynomial σ ℂ) : de x x' (aeval D.p f) = Dat.grad f (D.P x) ⬝ᵥ (D.J x *ᵥ x') := by
  have h1 : de x x' (aeval D.p f) = Dat.grad (aeval D.p f) x ⬝ᵥ x' := rfl
  rw [h1, D.grad_comp, mulVec_transpose, ← dotProduct_mulVec]

/-- derivative of `U` at `z` in the direction `ξ` -/
noncomputable def Ud (z ξ : σ → ℂ) : Matrix σ σ ℂ := Matrix.of fun i j => grad (D.Up i j) z ⬝ᵥ ξ

theorem dv_Ux (x x' : σ → ℂ) : dv x x' (D.cp D.Up) = D.Ud (D.P x) (D.J x *ᵥ x') := by
  ext i j; exact D.de_cp x x' (D.Up i j)

theorem Ud_add (z ξ ξ' : σ → ℂ) : D.Ud z (ξ + ξ') = D.Ud z ξ + D.Ud z ξ' := by
  ext i j; simp [Ud, dotProduct_add]

theorem Ud_smul (z ξ : σ → ℂ) (a : ℂ) : D.Ud z (a • ξ) = a • D.Ud z ξ := by
  ext i j; simp [Ud, dotProduct_smul]

theorem U_line (z : σ → ℂ) (s : ℂ) : D.U (z + s • D.e) = D.U z + s • 1 := by
  rw [U, eta_line, B_line, mul_add, mul_smul_comm, nonsing_inv_mul _ (D.det_eta_unit z)]; rfl

theorem U_sub (z : σ → ℂ) (s : ℂ) : D.U (z - s • D.e) = D.U z - s • 1 := by
  rw [sub_eq_add_neg z, ← neg_smul, U_line, neg_smul, ← sub_eq_add_neg]

theorem eval_Up (z : σ → ℂ) (i j : σ) : eval z (D.Up i j) = D.U z i j := congrFun (congrFun (D.ev_Up z) i) j

theorem Up_tr (s : ℂ) (i j : σ) : tr (s • D.e) (D.Up i j) = D.Up i j + C (s * (1 : Matrix σ σ ℂ) i j) := pext fun z => by
  rw [eval_tr, map_add, eval_C, eval_Up, eval_Up, U_line]; simp

theorem Ud_shift (z ξ : σ → ℂ) (s : ℂ) : D.Ud (z - s • D.e) ξ = D.Ud z ξ := by
  ext i j
  have h1 := grad_tr ((-s) • D.e) (D.Up i j) z
  rw [Up_tr, grad_add, grad_C, add_zero] at h1
  simp only [Ud, of_apply]
  rw [h1, sub_eq_add_neg, neg_smul]

theorem Ud_e (z : σ → ℂ) : D.Ud z D.e = 1 := by
  ext i j
  have h1 : HasDerivAt (fun s : ℂ => eval (z + s • D.e) (D.Up i j)) ((1 : Matrix σ σ ℂ) i j) 0 := by
    have : (fun s : ℂ => eval (z + s • D.e) (D.Up i j)) = fun s => D.U z i j + s * (1 : Matrix σ σ ℂ) i j := by
      funext s; rw [eval_Up, U_line]; simp
    rw [this]
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const ((1 : Matrix σ σ ℂ) i j)).const_add (D.U z i j)
  have h2 : HasDerivAt (fun s : ℂ => eval (z + s • D.e) (D.Up i j)) (grad (D.Up i j) z ⬝ᵥ D.e) 0 := by
    have hf := (hasStrictFDerivAt_eval (D.Up i j) (z + (0 : ℂ) • D.e)).hasFDerivAt
    have hg : HasDerivAt (fun s : ℂ => z + s • D.e) D.e 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const D.e).const_add z
    have := hf.comp_hasDerivAt (0 : ℂ) hg
    refine this.congr_deriv ?_
    rw [zero_smul, add_zero]
    simp [ContinuousLinearMap.sum_apply, dotProduct]
  exact h2.unique h1

/-- the derivative of the basic fields at `y` along the fixed space stays in the fixed space -/
theorem dv_Tm_fixed (y u b : σ → ℂ) (hu : u ∈ D.Fx y) : dv y u D.Tmp *ᵥ b ∈ D.Fx y := by
  intro w hw
  have hq : ∀ j s, sub (D.R w) (D.q j s) = ∑ t, C (D.R w s t) * D.q j t := fun j s => pext fun x => by
    rw [eval_sub]
    have := congrFun (D.qinv w x j) s
    refine this.trans ?_
    simp [mulVec, dotProduct, Rp.R]
  have hd : ∀ j s, de y u (D.q j s) = ∑ t, D.R w s t * de y u (D.q j t) := by
    intro j s
    have h1 : de y u (sub (D.R w) (D.q j s)) = de y u (D.q j s) := by
      change grad (sub (D.R w) (D.q j s)) y ⬝ᵥ u = grad (D.q j s) y ⬝ᵥ u
      rw [grad_sub, mulVec_transpose, ← dotProduct_mulVec, ← act_apply, ← act_apply, hw, hu w hw]
    rw [← h1, hq, de_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [de_mul, de_C, zero_mul, zero_add, eval_C]
  have h2 : dv y u D.Tmp = D.R w * dv y u D.Tmp := by
    ext s j; rw [Matrix.mul_apply]; exact hd j s
  conv_rhs => rw [h2, ← mulVec_mulVec]
  rfl

/-- the derivative of the pencil along a direction tangent to the stratum maps a kernel vector into the image -/
theorem Ud_tangent (z a b : σ → ℂ) (s : ℂ) (hb : b ∈ D.K z s) : ∃ a', D.Ud z (D.B (z - s • D.e) *ᵥ a) *ᵥ b = D.U z *ᵥ a' - s • a' := by
  obtain ⟨y, hy⟩ := D.P_surj (z - s • D.e)
  have hTb : D.Tm y *ᵥ b = 0 := (D.K_ker hy b).mp hb
  have hUb : D.U (D.P y) *ᵥ b = 0 := by rw [hy, U_sub, sub_mulVec, (D.mem_K).mp hb, smul_mulVec, one_mulVec, sub_self]
  set u := D.Tm y *ᵥ a with hu
  have huF : u ∈ D.Fx y := D.Tm_fixed y a
  have h1 : D.Jp * D.Tmp = D.cp D.etap * D.cp D.Up := by
    refine Matrix.ext fun i j => pext fun x => ?_
    have e3 : ev x (D.Jp * D.Tmp) = ev x (D.cp D.etap * D.cp D.Up) := by
      rw [ev_mul, ev_mul, ev_cp, ev_etap, ev_cp, ev_Up, eta_U, B_P]; rfl
    exact congrFun (congrFun e3 i) j
  have h2 := congrArg (fun A => dv y u A *ᵥ b) h1
  simp only [dv_mul, add_mulVec, ← mulVec_mulVec] at h2
  rw [ev_Tmp, hTb, mulVec_zero, zero_add, ev_cp, ev_Up, hUb, mulVec_zero, zero_add, ev_Jp, ev_cp, ev_etap, dv_Ux] at h2
  obtain ⟨a', ha'⟩ := D.field_span y _ (D.dv_Tm_fixed y u b huF)
  refine ⟨a', ?_⟩
  rw [← ha', mulVec_mulVec (M := D.J y), ← B_P, ← eta_U, ← mulVec_mulVec] at h2
  have h3 : D.U (D.P y) *ᵥ a' = D.Ud (D.P y) (D.J y *ᵥ u) *ᵥ b := by
    refine sub_eq_zero.mp (D.eta_inj (D.P y) ?_)
    rw [mulVec_sub, h2, sub_self]
  rw [hy, Ud_shift, hu, mulVec_mulVec, ← B_P, hy, U_sub, sub_mulVec, smul_mulVec, one_mulVec] at h3
  exact h3.symm

/-- the field `Theta - id` moves the pencil: on the eigenspace of `s` the derivative is `h f(s)` up to the image of `U - s`, `f(s) = s^(M+1) - s` -/
theorem Ud_field (M : ℕ) (x b : σ → ℂ) (s : ℂ) (hb : b ∈ D.K (D.P x) s) :
    ∃ a', D.Ud (D.P x) (D.J x *ᵥ (D.Th M x - x)) *ᵥ b = (D.h * (s ^ (M + 1) - s)) • b + (D.U (D.P x) *ᵥ a' - s • a') := by
  set z := D.P x with hz
  -- f(U) - f(s) = (U - s) g(U)
  obtain ⟨g, hg⟩ : ∃ g : Polynomial ℂ, (Polynomial.X ^ (M + 1) - Polynomial.X) - Polynomial.C (s ^ (M + 1) - s) = (Polynomial.X - Polynomial.C s) * g :=
    Polynomial.dvd_iff_isRoot.mpr (by simp)
  let G : Matrix σ σ ℂ := Polynomial.aeval (D.U z) g
  have hG : D.U z ^ (M + 1) - D.U z - (s ^ (M + 1) - s) • (1 : Matrix σ σ ℂ) = (D.U z - s • 1) * G := by
    have := congrArg (Polynomial.aeval (D.U z)) hg
    simpa [Algebra.smul_def, G] using this
  have h1 : D.J x *ᵥ (D.Th M x - x) = (D.h * (s ^ (M + 1) - s)) • D.e + D.B (z - s • D.e) *ᵥ (G *ᵥ D.e) := by
    have h2 : D.Th M x - x = D.Tm x *ᵥ ((D.U z ^ M - 1) *ᵥ D.e) := by
      rw [sub_mulVec, one_mulVec, mulVec_sub, Tm_e, ← Th_eq]
    rw [h2, mulVec_mulVec, ← B_P, ← hz, ← eta_U, ← eta_U_sub, ← mulVec_mulVec, ← mulVec_mulVec (M := D.eta z), mulVec_mulVec (M := D.U z), mulVec_mulVec (M := D.U z - s • 1), ← hG]
    have h3 : D.U z * (D.U z ^ M - 1) = (D.U z ^ (M + 1) - D.U z - (s ^ (M + 1) - s) • (1 : Matrix σ σ ℂ)) + (s ^ (M + 1) - s) • (1 : Matrix σ σ ℂ) := by
      rw [sub_add_cancel, mul_sub, mul_one, pow_succ']
    rw [h3, add_mulVec, mulVec_add, smul_mulVec, one_mulVec, mulVec_smul, eta_e, smul_smul, add_comm, mul_comm (D.h : ℂ)]
  obtain ⟨a', ha'⟩ := D.Ud_tangent z (G *ᵥ D.e) b s hb
  refine ⟨a', ?_⟩
  rw [h1, Ud_add, Ud_smul, Ud_e, add_mulVec, ha', smul_mulVec, one_mulVec]

end CDat

end NCL.CRG

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter

namespace NCL.CRG.Jet

open NCL.Dat (grad grad_sub' grad_add grad_mul grad_C)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

section alg

variable {Q : Type} [CommRing Q] [Algebra ℂ Q] (δ : Module.End ℂ Q)

theorem gen_mul_aux (hL : ∀ a b, δ (a * b) = δ a * b + a * δ b) (μ ν : ℂ) : ∀ i j a b, ((δ - μ • (1 : Module.End ℂ Q)) ^ i) a = 0 → ((δ - ν • (1 : Module.End ℂ Q)) ^ j) b = 0 →
    ((δ - (μ + ν) • (1 : Module.End ℂ Q)) ^ (i + j)) (a * b) = 0 := by
  intro i
  induction i with
  | zero => intro j a b ha _; rw [pow_zero, Module.End.one_apply] at ha; rw [ha, zero_mul, map_zero]
  | succ i ih =>
    intro j
    induction j with
    | zero => intro a b _ hb; rw [pow_zero, Module.End.one_apply] at hb; rw [hb, mul_zero, map_zero]
    | succ j ihj =>
      intro a b ha hb
      have e : (δ - (μ + ν) • (1 : Module.End ℂ Q)) (a * b) = ((δ - μ • (1 : Module.End ℂ Q)) a) * b + a * ((δ - ν • (1 : Module.End ℂ Q)) b) := by
        rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, Module.End.one_apply, Module.End.one_apply, Module.End.one_apply, hL, add_smul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]; abel
      have h1 := ih (j + 1) ((δ - μ • (1 : Module.End ℂ Q)) a) b (by rw [← Module.End.mul_apply, ← pow_succ]; exact ha) hb
      have h2 := ihj a ((δ - ν • (1 : Module.End ℂ Q)) b) ha (by rw [← Module.End.mul_apply, ← pow_succ]; exact hb)
      rw [show i + 1 + (j + 1) = (i + (j + 1)) + 1 by ring, pow_succ, Module.End.mul_apply, e, map_add, h1, zero_add]
      rw [show i + (j + 1) = i + 1 + j by ring]; exact h2

theorem gen_mul (hL : ∀ a b, δ (a * b) = δ a * b + a * δ b) {a b : Q} {μ ν : ℂ} (ha : a ∈ δ.maxGenEigenspace μ) (hb : b ∈ δ.maxGenEigenspace ν) :
    a * b ∈ δ.maxGenEigenspace (μ + ν) := by
  rw [Module.End.mem_maxGenEigenspace] at ha hb ⊢
  obtain ⟨i, hi⟩ := ha; obtain ⟨j, hj⟩ := hb
  exact ⟨i + j, gen_mul_aux δ hL μ ν i j a b hi hj⟩

theorem gen_const (hL : ∀ a b, δ (a * b) = δ a * b + a * δ b) (c : ℂ) : algebraMap ℂ Q c ∈ δ.maxGenEigenspace 0 := by
  have h1 : δ 1 = 0 := by have := hL 1 1; simpa using this
  rw [Module.End.mem_maxGenEigenspace]
  refine ⟨1, ?_⟩
  rw [pow_one, zero_smul, sub_zero, Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]

theorem gen_pow (hL : ∀ a b, δ (a * b) = δ a * b + a * δ b) {a : Q} {μ : ℂ} (ha : a ∈ δ.maxGenEigenspace μ) (k : ℕ) : a ^ k ∈ δ.maxGenEigenspace (k * μ) := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; have := gen_const δ hL 1; rwa [map_one] at this
  | succ k ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact gen_mul δ hL ih ha

theorem gen_prod (hL : ∀ a b, δ (a * b) = δ a * b + a * δ b) {x : σ → Q} {μ : σ → ℂ} (h : ∀ i, x i ∈ δ.maxGenEigenspace (μ i)) (α : σ → ℕ) (s : Finset σ) :
    ∏ i ∈ s, x i ^ α i ∈ δ.maxGenEigenspace (∑ i ∈ s, α i * μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; have := gen_const δ hL 1; rwa [map_one] at this
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi]; exact gen_mul δ hL (gen_pow δ hL (h i) _) ih

/-- the sum of the generalized eigenspaces of the non-zero eigenvalues -/
def HH : Submodule ℂ Q := ⨆ (μ : ℂ) (_ : μ ≠ 0), δ.maxGenEigenspace μ

theorem gen_disj : Disjoint (δ.maxGenEigenspace 0) (HH δ) := (Module.End.independent_maxGenEigenspace δ) 0

theorem le_HH {μ : ℂ} (h : μ ≠ 0) : δ.maxGenEigenspace μ ≤ HH δ := le_iSup₂_of_le μ h le_rfl

theorem HH_stable {b : Q} (hb : b ∈ HH δ) : δ b ∈ HH δ := by
  have : HH δ ≤ (HH δ).comap δ := by
    refine iSup₂_le fun μ hμ x hx => ?_
    exact le_HH δ hμ (Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl δ) μ hx)
  exact this hb

theorem gen_top [FiniteDimensional ℂ Q] (u : Q) : ∃ a ∈ δ.maxGenEigenspace 0, ∃ b ∈ HH δ, a + b = u := by
  have h : (⊤ : Submodule ℂ Q) ≤ δ.maxGenEigenspace 0 ⊔ HH δ := by
    rw [← Module.End.iSup_maxGenEigenspace_eq_top δ]
    refine iSup_le fun μ => ?_
    by_cases hμ : μ = 0
    · subst hμ; exact le_sup_left
    · exact (le_HH δ hμ).trans le_sup_right
  exact Submodule.mem_sup.mp (h (Submodule.mem_top (x := u)))

theorem mem_HH [FiniteDimensional ℂ Q] {u : Q} {l : ℂ} (hl : l ≠ 0) (h : δ u - l • u ∈ HH δ) : u ∈ HH δ := by
  obtain ⟨a, ha, b, hb, rfl⟩ := gen_top δ u
  have h1 : δ a - l • a ∈ HH δ := by
    have h2 := (HH δ).sub_mem h ((HH δ).sub_mem (HH_stable δ hb) ((HH δ).smul_mem l hb))
    rw [map_add, smul_add] at h2
    convert h2 using 1; abel
  have h2 : δ a - l • a ∈ δ.maxGenEigenspace 0 :=
    Submodule.sub_mem _ (Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl δ) 0 ha) (Submodule.smul_mem _ l ha)
  have h3 : δ a = l • a := sub_eq_zero.mp (Submodule.disjoint_def.mp (gen_disj δ) _ h2 h1)
  rw [Module.End.mem_maxGenEigenspace] at ha
  obtain ⟨k, hk⟩ := ha
  have h4 : ∀ k : ℕ, ((δ - (0 : ℂ) • (1 : Module.End ℂ Q)) ^ k) a = l ^ k • a := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, zero_smul, sub_zero, h3, smul_smul, pow_succ]
  rw [h4] at hk
  rw [(smul_eq_zero.mp hk).resolve_left (pow_ne_zero _ hl), zero_add]; exact hb

end alg

/-! ### the quotients by the powers of the maximal ideal -/
abbrev QN (σ : Type) (N : ℕ) := MvPolynomial σ ℂ ⧸ O σ N

noncomputable def pi (N : ℕ) : MvPolynomial σ ℂ →ₐ[ℂ] QN σ N := Ideal.Quotient.mkₐ ℂ (O σ N)

theorem pi_surj (N : ℕ) : Function.Surjective (pi (σ := σ) N) := Ideal.Quotient.mkₐ_surjective ℂ _

theorem pi_zero {N : ℕ} {f : MvPolynomial σ ℂ} : pi N f = 0 ↔ f ∈ O σ N := Ideal.Quotient.eq_zero_iff_mem

noncomputable def dsc {E : Type} [AddCommGroup E] [Module ℂ E] {N : ℕ} (φ : MvPolynomial σ ℂ →ₗ[ℂ] E) (h : ∀ f ∈ O σ N, φ f = 0) : QN σ N →ₗ[ℂ] E :=
  (Submodule.liftQ ((O σ N).restrictScalars ℂ) φ fun f hf => LinearMap.mem_ker.mpr (h f hf)) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv ℂ (O σ N)).symm.toLinearMap

theorem dsc_pi {E : Type} [AddCommGroup E] [Module ℂ E] {N : ℕ} (φ : MvPolynomial σ ℂ →ₗ[ℂ] E) (h : ∀ f ∈ O σ N, φ f = 0) (f : MvPolynomial σ ℂ) :
    dsc φ h (pi N f) = φ f := rfl

instance (N : ℕ) : FiniteDimensional ℂ (QN σ N) := by
  classical
  let S : Finset (σ →₀ ℕ) := (Finset.range N).biUnion fun k => Finset.univ.finsuppAntidiag k
  have hS : ∀ m : σ →₀ ℕ, m.degree < N → m ∈ S := by
    intro m hm
    simp only [S, Finset.mem_biUnion, Finset.mem_range, Finset.mem_finsuppAntidiag, Finset.subset_univ, and_true]
    refine ⟨_, hm, ?_⟩
    rw [Finsupp.degree_eq_sum]
  refine Module.finite_def.mpr ⟨S.image fun m => pi N (monomial m 1), ?_⟩
  rw [eq_top_iff]
  rintro q -
  obtain ⟨f, rfl⟩ := pi_surj N q
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m _ => ?_
  have e : (monomial m (f.coeff m) : MvPolynomial σ ℂ) = f.coeff m • monomial m 1 := by rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul]
  refine Submodule.smul_mem _ _ ?_
  by_cases hm : m.degree < N
  · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (hS m hm)))
  · have : pi N (monomial m (1 : ℂ)) = 0 := by
      rw [pi_zero, mem_pow_idealOfVars_iff']
      intro x hx
      rw [coeff_monomial, if_neg]
      rintro rfl; exact hm hx
    rw [this]; exact Submodule.zero_mem _

/-- the derivation of the field `A` -/
noncomputable def Dl (A : σ → MvPolynomial σ ℂ) : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ := ∑ s, (LinearMap.mulLeft ℂ (A s)).comp (pderiv s).toLinearMap

theorem Dl_apply (A : σ → MvPolynomial σ ℂ) (f : MvPolynomial σ ℂ) : Dl A f = ∑ s, A s * pderiv s f := by simp [Dl]

theorem Dl_mul (A : σ → MvPolynomial σ ℂ) (f g : MvPolynomial σ ℂ) : Dl A (f * g) = Dl A f * g + f * Dl A g := by
  simp only [Dl_apply, Derivation.leibniz, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem Dl_O {A : σ → MvPolynomial σ ℂ} (hA : ∀ s, eval 0 (A s) = 0) {N : ℕ} {f : MvPolynomial σ ℂ} (hf : f ∈ O σ N) : Dl A f ∈ O σ N := by
  cases N with
  | zero => simp [O]
  | succ N =>
    rw [Dl_apply]
    refine Ideal.sum_mem _ fun s _ => ?_
    have := O_mul (mem_O1.mpr (hA s)) (pderiv_mem_O f N hf s)
    rwa [add_comm] at this

noncomputable def dq (A : σ → MvPolynomial σ ℂ) (hA : ∀ s, eval 0 (A s) = 0) (N : ℕ) : Module.End ℂ (QN σ N) :=
  dsc ((pi N).toLinearMap ∘ₗ Dl A) fun f hf => pi_zero.mpr (Dl_O hA hf)

variable {A : σ → MvPolynomial σ ℂ} {hA : ∀ s, eval 0 (A s) = 0} {N : ℕ}

theorem dq_pi (f : MvPolynomial σ ℂ) : dq A hA N (pi N f) = pi N (Dl A f) := rfl

theorem dq_mul (a b : QN σ N) : dq A hA N (a * b) = dq A hA N a * b + a * dq A hA N b := by
  obtain ⟨f, rfl⟩ := pi_surj N a
  obtain ⟨g, rfl⟩ := pi_surj N b
  rw [← map_mul, dq_pi, dq_pi, dq_pi, Dl_mul, map_add, map_mul, map_mul]

theorem dq_pow (μ : ℂ) (k : ℕ) (f : MvPolynomial σ ℂ) : ((dq A hA N - μ • (1 : Module.End ℂ (QN σ N))) ^ k) (pi N f) = pi N (((Dl A - μ • (1 : Module.End ℂ (MvPolynomial σ ℂ))) ^ k) f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]
    simp [dq_pi]

/-- a linear form that is killed by the field is zero on the generalized eigenvectors of the non-zero eigenvalues -/
theorem kill {E : Type} [AddCommGroup E] [Module ℂ E] (φ : MvPolynomial σ ℂ →ₗ[ℂ] E) (h : ∀ f ∈ O σ N, φ f = 0) (h0 : ∀ f, φ (Dl A f) = 0) {μ : ℂ} (hμ : μ ≠ 0)
    {f : MvPolynomial σ ℂ} (hf : pi N f ∈ (dq A hA N).maxGenEigenspace μ) : φ f = 0 := by
  rw [Module.End.mem_maxGenEigenspace] at hf
  obtain ⟨k, hk⟩ := hf
  rw [dq_pow, pi_zero] at hk
  have h1 : ∀ k : ℕ, ∀ f, φ (((Dl A - μ • (1 : Module.End ℂ (MvPolynomial σ ℂ))) ^ k) f) = (-μ) ^ k • φ f := by
    intro k
    induction k with
    | zero => intro f; simp
    | succ k ih =>
      intro f
      rw [pow_succ, Module.End.mul_apply, ih, LinearMap.sub_apply, map_sub, h0, LinearMap.smul_apply, Module.End.one_apply, map_smul, zero_sub, ← neg_smul, smul_smul, pow_succ]
  have h2 := h _ hk
  rw [h1] at h2
  exact (smul_eq_zero.mp h2).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr hμ))

noncomputable def gr0 : MvPolynomial σ ℂ →ₗ[ℂ] (σ → ℂ) :=
  { toFun := fun f => grad f 0, map_add' := fun f g => grad_add f g 0, map_smul' := fun c f => by funext s; simp [grad] }

theorem gr0_apply (f : MvPolynomial σ ℂ) : gr0 f = grad f 0 := rfl

theorem gr0_O (hN : 2 ≤ N) (f : MvPolynomial σ ℂ) (hf : f ∈ O σ N) : gr0 f = 0 := (mem_O2.mp (O_mono hN hf)).2

noncomputable def ev0 : MvPolynomial σ ℂ →ₗ[ℂ] ℂ := (aeval (0 : σ → ℂ)).toLinearMap

theorem ev0_apply (f : MvPolynomial σ ℂ) : ev0 f = eval 0 f := by simp [ev0, ← coe_aeval_eq_eval]

theorem ev0_O (hN : 2 ≤ N) (f : MvPolynomial σ ℂ) (hf : f ∈ O σ N) : ev0 f = 0 := by rw [ev0_apply]; exact (mem_O2.mp (O_mono hN hf)).1

/-- a polynomial in a high power of the maximal ideal is small -/
theorem small {r : MvPolynomial σ ℂ} (hr : r ∈ O σ N) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : σ → ℂ, ‖x‖ ≤ 1 → ‖eval x r‖ ≤ C * ‖x‖ ^ N := by
  refine ⟨∑ m ∈ r.support, ‖r.coeff m‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun x hx => ?_⟩
  rw [eval_eq', Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h1 : N ≤ m.degree := by
    by_contra h
    exact mem_support_iff.mp hm ((mem_pow_idealOfVars_iff' _ _).mp hr m (by omega))
  calc ‖∏ i, x i ^ m i‖ = ∏ i, ‖x i‖ ^ m i := by rw [norm_prod]; exact Finset.prod_congr rfl fun i _ => norm_pow _ _
    _ ≤ ∏ i, ‖x‖ ^ m i := by gcongr with i _; exact norm_le_pi_norm x i
    _ = ‖x‖ ^ m.degree := by rw [Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
    _ ≤ ‖x‖ ^ N := pow_le_pow_of_le_one (norm_nonneg _) hx h1

/-- finite jets -/
theorem jets [Nonempty σ] (A : σ → MvPolynomial σ ℂ) (hA : ∀ s, eval 0 (A s) = 0) (E : Set (MvPolynomial σ ℂ))
    (hE : ∀ N, ∀ u ∈ E, pi N u ∈ HH (dq A hA N)) (N0 : ℕ) (hz : ∀ s, ∃ g : MvPolynomial σ ℂ, eval 0 g ≠ 0 ∧ X s ^ N0 * g ∈ Ideal.span E)
    (v : σ → ℂ) (hv : ∀ t, ∑ j, eval 0 (pderiv j (A t)) * v j = 0) : v = 0 := by
  classical
  by_contra hne
  let N := N0 + 2
  have hN : 2 ≤ N := by omega
  let δ := dq A hA N
  have hL : ∀ a b, δ (a * b) = δ a * b + a * δ b := dq_mul
  -- the pairing with `v`
  let φ : MvPolynomial σ ℂ →ₗ[ℂ] ℂ := (dotProductBilin ℂ ℂ v) ∘ₗ gr0
  have hφ : ∀ f, φ f = v ⬝ᵥ grad f 0 := fun f => rfl
  have hφO : ∀ f ∈ O σ N, φ f = 0 := fun f hf => by
    have : gr0 f = 0 := gr0_O hN f hf
    simp only [φ, LinearMap.comp_apply, this, map_zero]
  have hφD : ∀ f, φ (Dl A f) = 0 := by
    intro f
    have h1 : ∀ s, grad (Dl A f) 0 s = ∑ t, eval 0 (pderiv s (A t)) * eval 0 (pderiv t f) := by
      intro s
      simp only [grad, Dl_apply, map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul, hA, zero_mul, zero_add]
      exact Finset.sum_congr rfl fun t _ => mul_comm _ _
    rw [hφ, dotProduct]
    simp only [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ => ?_
    have h2 := hv t
    calc ∑ s, v s * (eval 0 (pderiv s (A t)) * eval 0 (pderiv t f)) = (∑ s, eval 0 (pderiv s (A t)) * v s) * eval 0 (pderiv t f) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ => by ring
      _ = 0 := by rw [h2, zero_mul]
  have hevD : ∀ f, ev0 (Dl A f) = 0 := by
    intro f; rw [ev0_apply, Dl_apply, map_sum]
    exact Finset.sum_eq_zero fun s _ => by rw [map_mul, hA, zero_mul]
  have hφH : ∀ q ∈ HH δ, dsc φ hφO q = 0 := by
    intro q hq
    have : HH δ ≤ LinearMap.ker (dsc φ hφO) := by
      refine iSup₂_le fun μ hμ q hq => ?_
      obtain ⟨f, rfl⟩ := pi_surj N q
      exact kill φ hφO hφD hμ hq
    exact this hq
  -- an eigenvector of weight 0 that sees `v`
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  obtain ⟨z, hz0, hzG, hzv⟩ : ∃ z : MvPolynomial σ ℂ, eval 0 z = 0 ∧ pi N z ∈ δ.maxGenEigenspace 0 ∧ grad z 0 ≠ 0 := by
    obtain ⟨a, ha, b, hb, hab⟩ := gen_top δ (pi N (X i))
    obtain ⟨z', rfl⟩ := pi_surj N a
    have h1 : φ z' = v i := by
      have h2 := congrArg (dsc φ hφO) hab
      rw [map_add, hφH b hb, add_zero, dsc_pi, dsc_pi, hφ (X i)] at h2
      rw [h2, dotProduct, Finset.sum_eq_single i]
      · simp [grad]
      · intro j _ hj; simp [grad, pderiv_X_of_ne (Ne.symm hj)]
      · simp
    refine ⟨z' - C (eval 0 z'), by simp, ?_, fun h => hi ?_⟩
    · rw [map_sub]; refine Submodule.sub_mem _ ha ?_
      have := gen_const δ hL (eval 0 z')
      rwa [← (pi (σ := σ) N).commutes, algebraMap_eq] at this
    · rw [grad_sub', grad_C, sub_zero] at h
      rw [← h1, hφ, h, dotProduct_zero]; rfl
  -- coordinates made of generalized eigenvectors
  let T : Set (σ → ℂ) := {w | ∃ (f : MvPolynomial σ ℂ) (μ : ℂ), eval 0 f = 0 ∧ pi N f ∈ δ.maxGenEigenspace μ ∧ grad f 0 = w}
  have hT : Submodule.span ℂ T = ⊤ := by
    have h1 : (⊤ : Submodule ℂ (QN σ N)) ≤ (Submodule.span ℂ T).comap (dsc gr0 (gr0_O hN)) := by
      rw [← Module.End.iSup_maxGenEigenspace_eq_top δ]
      refine iSup_le fun μ q hq => ?_
      obtain ⟨f, rfl⟩ := pi_surj N q
      rw [Submodule.mem_comap, dsc_pi, gr0_apply]
      by_cases hμ : μ = 0
      · subst hμ
        refine Submodule.subset_span ⟨f - C (eval 0 f), 0, by simp, ?_, by rw [grad_sub', grad_C, sub_zero]⟩
        rw [map_sub]; refine Submodule.sub_mem _ hq ?_
        have := gen_const δ hL (eval 0 f)
        rwa [← (pi (σ := σ) N).commutes, algebraMap_eq] at this
      · refine Submodule.subset_span ⟨f, μ, ?_, hq, rfl⟩
        rw [← ev0_apply]; exact kill ev0 (ev0_O hN) hevD hμ hq
    rw [eq_top_iff, ← (Pi.basisFun ℂ σ).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have h2 := h1 (Submodule.mem_top (x := pi N (X j)))
    rw [Submodule.mem_comap, dsc_pi, gr0_apply] at h2
    have h3 : grad (X j : MvPolynomial σ ℂ) 0 = Pi.basisFun ℂ σ j := by
      funext s; rw [Pi.basisFun_apply]
      by_cases hs : s = j
      · subst hs; simp [grad]
      · simp [grad, pderiv_X_of_ne (Ne.symm hs), Pi.single_eq_of_ne hs]
    rwa [h3] at h2
  obtain ⟨B, hBT, hzB, hTB, hBi⟩ := exists_linearIndepOn_id_extension (K := ℂ) (s := {grad z 0}) (t := T)
    (LinearIndepOn.singleton (v := id) hzv) (by rintro _ rfl; exact ⟨z, 0, hz0, hzG, rfl⟩)
  have hBs : ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val : B → σ → ℂ)) := by
    rw [Subtype.range_coe, ← hT, Submodule.span_le]; exact hTB
  let bB : Basis B ℂ (σ → ℂ) := Basis.mk hBi hBs
  have hbB : ∀ b : B, bB b = b.1 := fun b => Basis.mk_apply hBi hBs b
  let e := bB.indexEquiv (Pi.basisFun ℂ σ)
  haveI : Fintype B := Fintype.ofEquiv σ e.symm
  have hch : ∀ w : B, ∃ (f : MvPolynomial σ ℂ) (μ : ℂ), eval 0 f = 0 ∧ pi N f ∈ δ.maxGenEigenspace μ ∧ grad f 0 = w.1 ∧ (w.1 = grad z 0 → μ = 0) := by
    intro w
    by_cases h : w.1 = grad z 0
    · exact ⟨z, 0, hz0, hzG, h.symm, fun _ => rfl⟩
    · obtain ⟨f, μ, h1, h2, h3⟩ := hBT w.2
      exact ⟨f, μ, h1, h2, h3, fun h' => absurd h' h⟩
  choose y0 μ0 hy1 hy2 hy3 hy4 using hch
  let y : σ → MvPolynomial σ ℂ := fun i => y0 (e.symm i)
  let μ : σ → ℂ := fun i => μ0 (e.symm i)
  let i0 : σ := e ⟨grad z 0, hzB rfl⟩
  have hμ0 : μ i0 = 0 := by simp only [μ, i0, Equiv.symm_apply_apply]; exact hy4 _ rfl
  have hyg : ∀ i, pi N (y i) ∈ δ.maxGenEigenspace (μ i) := fun i => hy2 _
  have hspan : ∀ w : σ → ℂ, ∃ c : σ → ℂ, w = ∑ i, c i • grad (y i) 0 := by
    intro w
    refine ⟨fun i => bB.repr w (e.symm i), ?_⟩
    conv_lhs => rw [← bB.sum_repr w]
    refine Fintype.sum_equiv e _ _ fun b => ?_
    simp only [y, Equiv.symm_apply_apply, hy3, hbB]
  -- every polynomial is a polynomial in the new coordinates, up to a high power
  have step1 : ∀ f ∈ O σ 1, ∃ p : MvPolynomial σ ℂ, f - aeval y p ∈ O σ 2 := by
    intro f hf
    obtain ⟨c, hc⟩ := hspan (grad f 0)
    refine ⟨∑ i, C (c i) * X i, mem_O2.mpr ⟨?_, ?_⟩⟩
    · rw [map_sub, mem_O1.mp hf, map_sum, map_sum, Finset.sum_eq_zero, sub_zero]
      intro i _; rw [map_mul, map_mul, aeval_X, show eval 0 (y i) = 0 from hy1 _, mul_zero]
    · rw [← gr0_apply, map_sub, gr0_apply, hc, sub_eq_zero, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [gr0_apply, map_mul, aeval_C, aeval_X, algebraMap_eq, grad_mul, grad_C, smul_zero, add_zero, eval_C]
  have step : ∀ k, ∀ f ∈ O σ k, ∃ p : MvPolynomial σ ℂ, f - aeval y p ∈ O σ (k + 1) := by
    intro k
    induction k with
    | zero => intro f _; exact ⟨C (eval 0 f), mem_O1.mpr (by simp)⟩
    | succ k ih =>
      intro f hf
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; exact step1 f hf
      · have hf' : f ∈ O σ k * O σ 1 := by rw [O, O, ← pow_add]; exact hf
        refine Submodule.mul_induction_on hf' ?_ ?_
        · intro a ha b hb
          obtain ⟨p, hp⟩ := ih a ha
          obtain ⟨p', hp'⟩ := step1 b hb
          refine ⟨p * p', ?_⟩
          have hs : aeval y p ∈ O σ k := by
            have := Ideal.sub_mem _ ha (O_mono (Nat.le_succ k) hp); rwa [sub_sub_cancel] at this
          have e1 := O_mul hs hp'
          have e2 := O_mul hp hb
          have : a * b - aeval y (p * p') = (a - aeval y p) * b + aeval y p * (b - aeval y p') := by rw [map_mul]; ring
          rw [this]; exact Ideal.add_mem _ e2 e1
        · rintro a b ⟨p, hp⟩ ⟨p', hp'⟩
          refine ⟨p + p', ?_⟩
          have : a + b - aeval y (p + p') = (a - aeval y p) + (b - aeval y p') := by rw [map_add]; ring
          rw [this]; exact Ideal.add_mem _ hp hp'
  have stepN : ∀ k, ∀ f, ∃ p : MvPolynomial σ ℂ, f - aeval y p ∈ O σ k := by
    intro k
    induction k with
    | zero => intro f; exact ⟨0, by simp [O]⟩
    | succ k ih =>
      intro f
      obtain ⟨p, hp⟩ := ih f
      obtain ⟨p', hp'⟩ := step k _ hp
      exact ⟨p + p', by rw [map_add, ← _root_.sub_sub]; exact hp'⟩
  -- functions of non-zero weight vanish on the axis of the coordinate of weight 0
  have axis : ∀ u, pi N u ∈ HH δ → ∃ p : MvPolynomial σ ℂ, u - aeval y p ∈ O σ N ∧ ∀ τ : ℂ, eval (Pi.single i0 τ) p = 0 := by
    intro u hu
    obtain ⟨p, hp⟩ := stepN N u
    let wt : (σ →₀ ℕ) → ℂ := fun α => ∑ i, α i * μ i
    let p0 : MvPolynomial σ ℂ := ∑ α ∈ p.support.filter (fun α => wt α = 0), monomial α (p.coeff α)
    let p1 : MvPolynomial σ ℂ := ∑ α ∈ p.support.filter (fun α => ¬ wt α = 0), monomial α (p.coeff α)
    have hpp : p = p0 + p1 := by
      conv_lhs => rw [p.as_sum]
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hmon : ∀ (α : σ →₀ ℕ) (c : ℂ), pi N (aeval y (monomial α c)) ∈ δ.maxGenEigenspace (wt α) := by
      intro α c
      rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_mul, map_prod]
      have h1 := gen_prod δ hL hyg α Finset.univ
      have h2 := gen_mul δ hL (gen_const δ hL c) h1
      rw [zero_add] at h2
      simp only [map_pow]
      rw [AlgHom.commutes]; exact h2
    have h0 : pi N (aeval y p0) ∈ δ.maxGenEigenspace 0 := by
      simp only [p0, map_sum]
      refine Submodule.sum_mem _ fun α hα => ?_
      have := hmon α (p.coeff α); rwa [(Finset.mem_filter.mp hα).2] at this
    have h1 : pi N (aeval y p1) ∈ HH δ := by
      simp only [p1, map_sum]
      exact Submodule.sum_mem _ fun α hα => le_HH δ (Finset.mem_filter.mp hα).2 (hmon α (p.coeff α))
    have h2 : pi N u = pi N (aeval y p0) + pi N (aeval y p1) := by
      rw [← map_add, ← map_add, ← hpp, ← sub_eq_zero, ← map_sub, pi_zero]; exact hp
    have h3 : pi N (aeval y p0) = 0 := by
      refine Submodule.disjoint_def.mp (gen_disj δ) _ h0 ?_
      have := (HH δ).sub_mem hu h1
      rwa [h2, add_sub_cancel_right] at this
    refine ⟨p1, ?_, fun τ => ?_⟩
    · rw [← pi_zero, map_sub, h2, h3, zero_add, sub_self]
    · simp only [p1, map_sum]
      refine Finset.sum_eq_zero fun α hα => ?_
      obtain ⟨j, hj, hαj⟩ : ∃ j, j ≠ i0 ∧ α j ≠ 0 := by
        by_contra hcon; push Not at hcon
        apply (Finset.mem_filter.mp hα).2
        simp only [wt]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : j = i0
        · rw [hj, hμ0, mul_zero]
        · rw [hcon j hj, Nat.cast_zero, zero_mul]
      rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
      rw [Pi.single_eq_of_ne hj, zero_pow hαj]
  -- the coordinate map
  let Ξ : (σ → ℂ) → (σ → ℂ) := fun x i => eval x (y i)
  let Mt : Matrix σ σ ℂ := Matrix.of fun i j => grad (y i) 0 j
  have hΞd : HasStrictFDerivAt Ξ (LinearMap.toContinuousLinearMap Mt.mulVecLin) 0 := by
    rw [hasStrictFDerivAt_pi']
    intro i
    refine (hasStrictFDerivAt_eval (y i) 0).congr_fderiv ?_
    ext v
    simp [mulVec, dotProduct, Mt]
  have hΞ0 : Ξ 0 = 0 := by funext i; exact hy1 _
  have hsurj : (LinearMap.toContinuousLinearMap Mt.mulVecLin : (σ → ℂ) →L[ℂ] (σ → ℂ)).range = ⊤ := by
    have hdet : IsUnit Mt := by
      rw [← Matrix.linearIndependent_rows_iff_isUnit]
      have h1 : Mt.row = fun i => bB.reindex e i := by
        funext i; rw [Basis.reindex_apply, hbB]; exact hy3 _
      rw [h1]; exact (bB.reindex e).linearIndependent
    rw [eq_top_iff]; rintro w -
    refine ⟨Mt⁻¹ *ᵥ w, ?_⟩
    change Mt *ᵥ (Mt⁻¹ *ᵥ w) = w
    rw [mulVec_mulVec, mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hdet), one_mulVec]
  have hmap := hΞd.map_nhds_eq_of_surj hsurj
  rw [hΞ0] at hmap
  -- bounds on the axis
  have bound : ∀ w ∈ Ideal.span E, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : σ → ℂ, ‖x‖ ≤ 1 → (∃ τ : ℂ, Ξ x = Pi.single i0 τ) → ‖eval x w‖ ≤ C * ‖x‖ ^ N := by
    intro w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · intro u hu
      obtain ⟨p, hp1, hp2⟩ := axis u (hE N u hu)
      obtain ⟨C, hC0, hC⟩ := small hp1
      refine ⟨C, hC0, fun x hx hτ => ?_⟩
      obtain ⟨τ, hτ⟩ := hτ
      have h1 : eval x u = eval x (u - aeval y p) := by
        rw [map_sub, eval_aeval, show (fun j => eval x (y j)) = Pi.single i0 τ from hτ, hp2, sub_zero]
      rw [h1]; exact hC x hx
    · exact ⟨0, le_rfl, fun x _ _ => by simp⟩
    · rintro a b _ _ ⟨C, hC0, hC⟩ ⟨C', hC0', hC'⟩
      refine ⟨C + C', by positivity, fun x hx hτ => ?_⟩
      rw [map_add, add_mul]; exact (norm_add_le _ _).trans (add_le_add (hC x hx hτ) (hC' x hx hτ))
    · rintro a b _ ⟨C, hC0, hC⟩
      obtain ⟨K, hK⟩ := ((isCompact_closedBall (0 : σ → ℂ) 1).image (MvPolynomial.continuous_eval a)).isBounded.exists_norm_le
      refine ⟨|K| * C, by positivity, fun x hx hτ => ?_⟩
      rw [smul_eq_mul, map_mul, norm_mul, mul_assoc]
      exact mul_le_mul ((hK _ ⟨x, mem_closedBall_zero_iff.mpr hx, rfl⟩).trans (le_abs_self K)) (hC x hx hτ) (norm_nonneg _) (abs_nonneg _)
  choose g hg1 hg2 using hz
  choose Cs hCs0 hCs using fun s => bound _ (hg2 s)
  let K : ℝ := ∑ s, 2 * Cs s / ‖eval 0 (g s)‖
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun s _ => div_nonneg (mul_nonneg (by norm_num) (hCs0 s)) (norm_nonneg _)
  have hU : ∀ᶠ x : σ → ℂ in 𝓝 0, ‖x‖ < 1 / (K + 1) ∧ ∀ s, ‖eval 0 (g s)‖ / 2 < ‖eval x (g s)‖ := by
    refine Filter.Eventually.and ?_ (Filter.eventually_all.mpr fun s => ?_)
    · have := Metric.ball_mem_nhds (0 : σ → ℂ) (show 0 < 1 / (K + 1) by positivity)
      filter_upwards [this] with x hx; simpa using hx
    · have h1 : Tendsto (fun x : σ → ℂ => ‖eval x (g s)‖) (𝓝 0) (𝓝 ‖eval 0 (g s)‖) := (MvPolynomial.continuous_eval (g s)).norm.tendsto 0
      exact h1.eventually_const_lt (half_lt_self (norm_pos_iff.mpr (hg1 s)))
  have hU2 : Ξ '' {x | ‖x‖ < 1 / (K + 1) ∧ ∀ s, ‖eval 0 (g s)‖ / 2 < ‖eval x (g s)‖} ∈ 𝓝 (0 : σ → ℂ) := by
    rw [← hmap]; exact Filter.image_mem_map hU
  have hax : Tendsto (fun τ : ℂ => (Pi.single i0 τ : σ → ℂ)) (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Continuous fun τ : ℂ => (Pi.single i0 τ : σ → ℂ) := continuous_pi fun j => by
      by_cases h : j = i0
      · subst h; simp only [Pi.single_eq_same]; exact continuous_id
      · simpa [Pi.single_eq_of_ne h] using continuous_const
    have h2 := h1.tendsto 0
    rw [Pi.single_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  obtain ⟨τ, ⟨x, ⟨hx1, hx2⟩, hxτ⟩, hτ⟩ := ((hax.eventually hU2).and self_mem_nhdsWithin).exists
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [hΞ0] at hxτ
    exact hτ (by have := congrFun hxτ i0; simpa using this.symm)
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hx11 : ‖x‖ ≤ 1 := hx1.le.trans (by rw [div_le_one (by positivity)]; linarith)
  obtain ⟨s, hs⟩ : ∃ s, ‖x‖ = ‖x s‖ := by
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := σ)) (fun j => ‖x j‖)
    refine ⟨j, le_antisymm ?_ (norm_le_pi_norm _ j)⟩
    rw [← hj]
    exact (pi_norm_le_iff_of_nonempty _).mpr fun i => Finset.le_sup' (fun j => ‖x j‖) (Finset.mem_univ i)
  have h1 := hCs s x hx11 ⟨τ, hxτ⟩
  rw [map_mul, map_pow, eval_X, norm_mul, norm_pow, ← hs] at h1
  have hgp : 0 < ‖eval 0 (g s)‖ := norm_pos_iff.mpr (hg1 s)
  have h2 : ‖x‖ ^ N0 * (‖eval 0 (g s)‖ / 2) ≤ Cs s * ‖x‖ ^ N := (mul_le_mul_of_nonneg_left (hx2 s).le (by positivity)).trans h1
  have h3 : ‖x‖ ^ N0 ≤ K * ‖x‖ ^ N := by
    have h4 : 2 * Cs s / ‖eval 0 (g s)‖ ≤ K := Finset.single_le_sum (f := fun s => 2 * Cs s / ‖eval 0 (g s)‖)
      (fun s _ => div_nonneg (mul_nonneg (by norm_num) (hCs0 s)) (norm_nonneg _)) (Finset.mem_univ s)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h4 (by positivity))
    rw [div_mul_eq_mul_div, le_div_iff₀ hgp]; linarith
  have h4 : ‖x‖ ^ N = ‖x‖ ^ N0 * (‖x‖ * ‖x‖) := by simp only [N]; ring
  rw [h4] at h3
  have h5 : 1 ≤ K * (‖x‖ * ‖x‖) := by
    have : ‖x‖ ^ N0 * 1 ≤ ‖x‖ ^ N0 * (K * (‖x‖ * ‖x‖)) := by linarith
    exact le_of_mul_le_mul_left this (by positivity)
  have h6 : K * (‖x‖ * ‖x‖) < 1 := by
    have h7 : ‖x‖ * ‖x‖ ≤ ‖x‖ := by nlinarith
    calc K * (‖x‖ * ‖x‖) ≤ K * ‖x‖ := mul_le_mul_of_nonneg_left h7 hK0
      _ ≤ (K + 1) * ‖x‖ := by nlinarith
      _ < (K + 1) * (1 / (K + 1)) := by gcongr
      _ = 1 := by field_simp
  linarith

end NCL.CRG.Jet

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder

namespace NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-! ### trace functions -/
theorem ev_aeval (x : σ → ℂ) (A : Matrix σ σ (MvPolynomial σ ℂ)) (φ : Polynomial ℂ) : ev x (Polynomial.aeval A φ) = Polynomial.aeval (ev x A) φ := by
  induction φ using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, ← hp, ← hq]; exact map_add _ _ _
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, ev_mul, ev_pow]
    congr 1
    ext i j
    simp only [ev, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.algebraMap_matrix_apply]
    split_ifs <;> simp

theorem de_trace (x x' : σ → ℂ) (A : Matrix σ σ (MvPolynomial σ ℂ)) : de x x' A.trace = (dv x x' A).trace := by
  simp only [Matrix.trace, Matrix.diag_apply]; rw [de_sum]; rfl

theorem trace_dpow (U A : Matrix σ σ ℂ) (k j : ℕ) : (dpow U A (k + 1) * U ^ j).trace = (k + 1) * (U ^ (k + j) * A).trace := by
  induction k generalizing j with
  | zero => simp only [dpow]; rw [zero_mul, zero_add, pow_zero, one_mul, Matrix.trace_mul_comm]; simp
  | succ k ih =>
    rw [dpow, add_mul, trace_add, mul_assoc, ← pow_succ', ih, mul_assoc, Matrix.trace_mul_comm (U ^ (k + 1)), mul_assoc, ← pow_add, Matrix.trace_mul_comm A]
    rw [show k + (j + 1) = k + 1 + j by ring, show j + (k + 1) = k + 1 + j by ring]; push_cast; ring

theorem dv_Csmul (x x' : σ → ℂ) (a : ℂ) (B : Matrix σ σ (MvPolynomial σ ℂ)) : dv x x' ((C a : MvPolynomial σ ℂ) • B) = a • dv x x' B := by
  ext i j; simp only [dv, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, de_mul, de_C, zero_mul, zero_add, eval_C]

theorem aeval_mono (A : Matrix σ σ (MvPolynomial σ ℂ)) (n : ℕ) (a : ℂ) : (Polynomial.aeval A (Polynomial.monomial n a)) = (C a : MvPolynomial σ ℂ) • A ^ n := by
  rw [Polynomial.aeval_monomial]
  generalize A ^ n = B
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.algebraMap_eq_diagonal, diagonal_mul]; rfl

theorem trace_alg_mul (c : ℂ) (B : Matrix σ σ ℂ) : (algebraMap ℂ (Matrix σ σ ℂ) c * B).trace = c * B.trace := by
  rw [← Algebra.smul_def, trace_smul, smul_eq_mul]

theorem trace_dv_aeval (x x' : σ → ℂ) (A : Matrix σ σ (MvPolynomial σ ℂ)) (φ : Polynomial ℂ) :
    (dv x x' (Polynomial.aeval A φ)).trace = (Polynomial.aeval (ev x A) (Polynomial.derivative φ) * dv x x' A).trace := by
  induction φ using Polynomial.induction_on' with
  | add p q hp hq =>
    have h : dv x x' (Polynomial.aeval A p + Polynomial.aeval A q) = dv x x' (Polynomial.aeval A p) + dv x x' (Polynomial.aeval A q) := by
      ext i j; exact de_add _ _ _ _
    rw [map_add, h, trace_add, hp, hq, map_add, map_add, add_mul, trace_add]
  | monomial n a =>
    rw [aeval_mono, dv_Csmul, dv_pow, trace_smul, Polynomial.derivative_monomial, Polynomial.aeval_monomial]
    cases n with
    | zero => simp [dpow]
    | succ k =>
      have := trace_dpow (ev x A) (dv x x' A) k 0
      rw [pow_zero, mul_one, add_zero] at this
      rw [this, Nat.add_sub_cancel, mul_assoc, trace_alg_mul, smul_eq_mul]; push_cast; ring

theorem mat_pow_mem {R : Type} [CommRing R] (I : Ideal R) (F : Matrix σ σ R) (hF : ∀ i j, F i j ∈ I) (k : ℕ) : ∀ i j, (F ^ k) i j ∈ I ^ k := by
  induction k with
  | zero => intro i j; simp
  | succ k ih =>
    intro i j
    rw [pow_succ F k, Matrix.mul_apply, pow_succ I k]
    exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_mul (ih i l) (hF l j)

/-- the polynomial `f(T) = T^(M+1) - T` -/
noncomputable def ff (M : ℕ) : Polynomial ℂ := Polynomial.X ^ (M + 1) - Polynomial.X

theorem ff_eval (M : ℕ) (s : ℂ) : (ff M).eval s = s * (s ^ M - 1) := by simp [ff]; ring

theorem ff_der (M : ℕ) (hM : 1 ≤ M) {s : ℂ} (hs : (ff M).eval s = 0) : (Polynomial.derivative (ff M)).eval s ≠ 0 := by
  have h1 : (Polynomial.derivative (ff M)).eval s = (M + 1) * s ^ M - 1 := by simp [ff]
  rw [h1]
  rw [ff_eval] at hs
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  rcases mul_eq_zero.mp hs with h | h
  · rw [h, zero_pow (by omega)]; simp
  · rw [sub_eq_zero.mp h]; simpa using hMc

theorem ff_ne (M : ℕ) (hM : 1 ≤ M) : ff M ≠ 0 := fun h => by
  have := ff_der M hM (s := 0) (by rw [ff_eval]; simp)
  rw [h] at this; simp at this

/-- a polynomial that vanishes at the roots of `f` is a multiple of `f` -/
theorem ff_dvd (M : ℕ) (hM : 1 ≤ M) {p : Polynomial ℂ} (h : ∀ s, (ff M).eval s = 0 → p.eval s = 0) : ff M ∣ p := by
  classical
  by_cases hp : p = 0
  · rw [hp]; exact dvd_zero _
  have hnd : (ff M).roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]; intro s
    rw [Polynomial.count_roots]
    by_contra hc; push Not at hc
    obtain ⟨h1, h2⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot (ff_ne M hM)).mp hc
    exact ff_der M hM h1 h2
  have h1 : (ff M).roots ≤ p.roots := by
    rw [Multiset.le_iff_subset hnd]
    intro s hs
    exact (Polynomial.mem_roots hp).mpr (h s (Polynomial.isRoot_of_mem_roots hs))
  exact (IsAlgClosed.splits (ff M)).dvd_of_roots_le_roots (ff_ne M hM) h1

namespace CDat

open Rp

variable {W : Type} [Group W] [Fintype W] (D : CDat σ W)

/-- an eigenbasis of the pencil -/
theorem eigC (z : σ → ℂ) : ∃ (C : Matrix σ σ ℂ) (μ : σ → ℂ), IsUnit C.det ∧ D.U z * C = C * diagonal μ := by
  classical
  set f : End ℂ (σ → ℂ) := (D.U z).mulVecLin with hf
  have hint : DirectSum.IsInternal f.eigenspace :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top f.eigenspaces_iSupIndep (D.diagonalizable z)
  let b0 := hint.collectedBasis fun μ => Module.finBasis ℂ (f.eigenspace μ)
  let b : Basis σ ℂ (σ → ℂ) := b0.reindex (b0.indexEquiv (Pi.basisFun ℂ σ))
  let μ : σ → ℂ := fun k => ((b0.indexEquiv (Pi.basisFun ℂ σ)).symm k).1
  have hb : ∀ k, f (b k) = μ k • b k := fun k => by
    have : b k ∈ f.eigenspace (μ k) := by
      rw [Basis.reindex_apply]; exact hint.collectedBasis_mem _ _
    exact End.mem_eigenspace_iff.mp this
  refine ⟨Matrix.of fun i k => b k i, μ, ?_, ?_⟩
  · rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_cols_iff_isUnit]
    exact b.linearIndependent
  · ext i k
    rw [mul_diagonal]
    have := congrFun (hb k) i
    rw [Pi.smul_apply, smul_eq_mul, mul_comm] at this
    exact this

variable {D} in
theorem eig_col {z : σ → ℂ} {C : Matrix σ σ ℂ} {μ : σ → ℂ} (h : D.U z * C = C * diagonal μ) (k : σ) : (fun i => C i k) ∈ D.K z (μ k) := by
  rw [mem_K]; funext i
  have := congrFun (congrFun h i) k
  rw [mul_diagonal, mul_comm] at this
  exact this

variable {D} in
theorem eig_poly {z : σ → ℂ} {C : Matrix σ σ ℂ} {μ : σ → ℂ} (h : D.U z * C = C * diagonal μ) (φ : Polynomial ℂ) :
    Polynomial.aeval (D.U z) φ * C = C * diagonal fun k => φ.eval (μ k) := by
  have hp : ∀ n : ℕ, D.U z ^ n * C = C * diagonal fun k => μ k ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_assoc, h, ← mul_assoc, ih, mul_assoc, diagonal_mul_diagonal]; congr 2
  induction φ using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mul, hp, hq, ← mul_add, diagonal_add]; congr 2; funext k; rw [Polynomial.eval_add]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, mul_assoc, hp, ← mul_assoc, Algebra.commutes a C, mul_assoc, Matrix.algebraMap_eq_diagonal, diagonal_mul_diagonal]
    congr 2; funext k; rw [Polynomial.eval_monomial]; rfl

variable {D} in
theorem eig_trace {z : σ → ℂ} {C : Matrix σ σ ℂ} {μ : σ → ℂ} (hC : IsUnit C.det) (h : D.U z * C = C * diagonal μ) (φ : Polynomial ℂ) :
    (Polynomial.aeval (D.U z) φ).trace = ∑ k, φ.eval (μ k) := by
  have h1 : Polynomial.aeval (D.U z) φ = C * (diagonal (fun k => φ.eval (μ k)) * C⁻¹) := by
    rw [← mul_assoc, ← eig_poly h, mul_assoc, mul_nonsing_inv _ hC, mul_one]
  rw [h1, Matrix.trace_mul_comm, mul_assoc, nonsing_inv_mul _ hC, mul_one, trace_diagonal]

/-- the trace functions -/
noncomputable def tp (φ : Polynomial ℂ) : MvPolynomial σ ℂ := (Polynomial.aeval (D.cp D.Up) φ).trace

theorem eval_tp (x : σ → ℂ) (φ : Polynomial ℂ) : eval x (D.tp φ) = (Polynomial.aeval (D.U (D.P x)) φ).trace := by
  rw [← ev_Up, ← ev_cp, ← ev_aeval, tp, Matrix.trace, map_sum]; rfl

theorem tp_add (φ ψ : Polynomial ℂ) : D.tp (φ + ψ) = D.tp φ + D.tp ψ := by rw [tp, map_add, trace_add]; rfl

theorem tp_smul (a : ℂ) (φ : Polynomial ℂ) : D.tp (a • φ) = a • D.tp φ := by rw [tp, map_smul, trace_smul]; rfl

/-- Lemma 5, the identity: the field `Theta - id` acts on the trace functions by `φ ↦ h φ' f` -/
theorem tp_field (M : ℕ) (x : σ → ℂ) (φ : Polynomial ℂ) :
    de x (D.Th M x - x) (D.tp φ) = D.h * eval x (D.tp (Polynomial.derivative φ * ff M)) := by
  obtain ⟨C, μ, hC, h⟩ := D.eigC (D.P x)
  rw [tp, de_trace, trace_dv_aeval, dv_Ux, ev_cp, ev_Up, eval_tp]
  set z := D.P x
  set B := D.Ud z (D.J x *ᵥ (D.Th M x - x))
  set ψ := Polynomial.derivative φ
  have h1 : Polynomial.aeval (D.U z) ψ = C * (diagonal (fun k => ψ.eval (μ k)) * C⁻¹) := by
    rw [← mul_assoc, ← eig_poly h, mul_assoc, mul_nonsing_inv _ hC, mul_one]
  have h2 : ∀ k, (C⁻¹ * (B * C)) k k = D.h * (ff M).eval (μ k) := by
    intro k
    obtain ⟨a', ha'⟩ := D.Ud_field M x (fun i => C i k) (μ k) (eig_col h k)
    have h3 : (C⁻¹ * (B * C)) k k = (C⁻¹ *ᵥ (B *ᵥ fun i => C i k)) k := rfl
    rw [h3, ha', mulVec_add, mulVec_smul, mulVec_sub, mulVec_smul, mulVec_mulVec]
    have h4 : C⁻¹ * D.U z = diagonal μ * C⁻¹ := by
      have := congrArg (fun A => C⁻¹ * A * C⁻¹) h
      simp only [← mul_assoc, nonsing_inv_mul _ hC, one_mul] at this
      rwa [mul_assoc, mul_nonsing_inv _ hC, mul_one] at this
    have h5 : (C⁻¹ *ᵥ fun i => C i k) k = 1 := by
      have : (C⁻¹ *ᵥ fun i => C i k) k = (C⁻¹ * C) k k := rfl
      rw [this, nonsing_inv_mul _ hC, Matrix.one_apply_eq]
    rw [h4, ← mulVec_mulVec]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_diagonal, h5]
    rw [ff_eval]; ring
  rw [h1, mul_assoc, mul_assoc, Matrix.trace_mul_comm, mul_assoc, mul_assoc, Matrix.trace, eig_trace hC h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.diag_apply, diagonal_mul, h2, Polynomial.eval_mul]; ring

variable {D}

theorem FF_finite (hBG : BGSplit) {M : ℕ} (hM : 1 ≤ M) : {x : σ → ℂ | D.Rts M (D.P x)}.Finite := by
  classical
  let F : Set W × (Fin M → W) → (σ → ℂ) := fun a => if h : ∃ v, D.Rel hM a v then h.choose else 0
  refine (Set.finite_range F).subset fun v hv => ?_
  obtain ⟨a, ha, hav⟩ := R7 hM hv
  refine ⟨a, ?_⟩
  have h : ∃ v, D.Rel hM a v := ⟨v, hav⟩
  simp only [F, dif_pos h]
  exact R2 hM ha h.choose_spec hav

/-- the common zeros of the trace functions of the multiples of `f` -/
theorem Rts_of_tp {M : ℕ} {x : σ → ℂ} (h : ∀ a : Polynomial ℂ, eval x (D.tp (a * ff M)) = 0) : D.Rts M (D.P x) := by
  classical
  intro t0 ht0
  by_contra hne
  have hf : (ff M).eval t0 ≠ 0 := by rw [ff_eval]; exact hne
  have hK : D.K (D.P x) t0 ≠ ⊥ := fun h' => ht0 ((D.mem_Q_iff_K _ t0).mpr h')
  obtain ⟨C, μ, hC, hU⟩ := D.eigC (D.P x)
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  obtain ⟨k0, hk0⟩ : ∃ k, μ k = t0 := by
    by_contra hcon; push Not at hcon
    have h1 : C *ᵥ (C⁻¹ *ᵥ b) = b := by rw [mulVec_mulVec, mul_nonsing_inv _ hC, one_mulVec]
    apply hb0
    rw [← h1]
    have h2 : C⁻¹ *ᵥ b = 0 := by
      funext k
      have h3 : C *ᵥ (diagonal μ *ᵥ (C⁻¹ *ᵥ b)) = C *ᵥ (t0 • (C⁻¹ *ᵥ b)) := by
        rw [mulVec_mulVec, ← hU, ← mulVec_mulVec, h1, (D.mem_K).mp hb, mulVec_smul, h1]
      have h4 := congrFun (congrArg (fun y => C⁻¹ *ᵥ y) h3) k
      simp only [mulVec_mulVec, ← Matrix.mul_assoc, nonsing_inv_mul _ hC, Matrix.one_mul, one_mulVec] at h4
      rw [← mulVec_mulVec, mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h4
      have h5 : (μ k - t0) * (C⁻¹ *ᵥ b) k = 0 := by linear_combination h4
      exact (mul_eq_zero.mp h5).resolve_left (sub_ne_zero.mpr (hcon k))
    rw [h2, mulVec_zero]
  let L := Finset.univ.image μ
  have ht0L : t0 ∈ L := Finset.mem_image.mpr ⟨k0, Finset.mem_univ _, hk0⟩
  have h1 := h (Polynomial.C ((ff M).eval t0)⁻¹ * Lagrange.basis L id t0)
  rw [eval_tp, eig_trace hC hU] at h1
  have h2 : ∀ k, (Polynomial.C ((ff M).eval t0)⁻¹ * Lagrange.basis L id t0 * ff M).eval (μ k) = if μ k = t0 then 1 else 0 := by
    intro k
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C]
    split_ifs with hk
    · have := Lagrange.eval_basis_self (v := id) (s := L) Function.injective_id.injOn ht0L
      rw [id] at this; rw [hk, this, mul_one, inv_mul_cancel₀ hf]
    · have := Lagrange.eval_basis_of_ne (v := id) (s := L) (F := ℂ) (Ne.symm hk) (Finset.mem_image_of_mem μ (Finset.mem_univ k))
      rw [id] at this; rw [this, mul_zero, zero_mul]
  simp only [h2] at h1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_eq_zero, Finset.card_eq_zero] at h1
  have : k0 ∈ Finset.univ.filter fun k => μ k = t0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk0⟩
  rw [h1] at this; exact absurd this (Finset.notMem_empty _)

/-- the function `f(U)` vanishes at the points of the fixed set -/
theorem ff_U {M : ℕ} {x : σ → ℂ} (h : D.Rts M (D.P x)) : Polynomial.aeval (D.U (D.P x)) (ff M) = 0 := by
  obtain ⟨C, μ, hC, hU⟩ := D.eigC (D.P x)
  have h1 := eig_poly hU (ff M)
  have h2 : (fun k => (ff M).eval (μ k)) = fun _ => 0 := by
    funext k
    rw [ff_eval]
    refine h _ fun h' => ?_
    have h3 := (D.mem_Q_iff_K _ (μ k)).mp h'
    have h4 := eig_col hU k
    rw [h3] at h4
    exact col_ne hC k ((Submodule.mem_bot ℂ).mp h4)
  rw [h2, diagonal_zero, mul_zero] at h1
  have := congrArg (· * C⁻¹) h1
  simpa [mul_assoc, mul_nonsing_inv _ hC] using this

variable (D) in
/-- the field `Theta - id` in the coordinates centred at `x0` -/
noncomputable def A0 (M : ℕ) (x0 : σ → ℂ) : σ → MvPolynomial σ ℂ := fun s => tr x0 (D.Tp M s - X s)

theorem A0_zero {M : ℕ} {x0 : σ → ℂ} (h : D.Th M x0 = x0) (s : σ) : eval 0 (D.A0 M x0 s) = 0 := by
  rw [A0, eval_tr, zero_add, map_sub, eval_X, sub_eq_zero]; exact congrFun h s

theorem Dl_tp (M : ℕ) (x0 : σ → ℂ) (φ : Polynomial ℂ) : Jet.Dl (D.A0 M x0) (tr x0 (D.tp φ)) = (D.h : ℂ) • tr x0 (D.tp (Polynomial.derivative φ * ff M)) := pext fun x => by
  have h1 := D.tp_field M (x + x0) φ
  rw [Jet.Dl_apply, map_sum, smul_eval, eval_tr, ← h1, de]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, pderiv_tr, eval_tr, A0, eval_tr, map_sub, eval_X, mul_comm]; rfl

/-- the trace functions of the multiples of `f` have non-zero weights -/
theorem tp_HH (hBG : BGSplit) {M : ℕ} (hM : 1 ≤ M) {x0 : σ → ℂ} (h0 : D.Th M x0 = x0) (N : ℕ) :
    ∀ k j, 1 ≤ j → N ≤ j + k → ∀ a : Polynomial ℂ, Jet.pi N (tr x0 (D.tp (a * ff M ^ j))) ∈ Jet.HH (Jet.dq (D.A0 M x0) (A0_zero h0) N) := by
  classical
  have hFO : ∀ j (a : Polynomial ℂ), tr x0 (D.tp (a * ff M ^ j)) ∈ O σ j := by
    intro j a
    let t : MvPolynomial σ ℂ →+* MvPolynomial σ ℂ := (aeval (fun i => X i + C (x0 i)) : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ).toRingHom
    have ht : ∀ f, t f = tr x0 f := fun _ => rfl
    let F := t.mapMatrix (Polynomial.aeval (D.cp D.Up) (ff M))
    have hF : ∀ i j, F i j ∈ idealOfVars σ ℂ := by
      intro i j
      rw [mem_O_one]
      change eval 0 (tr x0 _) = 0
      rw [eval_tr, zero_add]
      have h1 : ev x0 (Polynomial.aeval (D.cp D.Up) (ff M)) = 0 := by
        rw [ev_aeval, ev_cp, ev_Up]; exact ff_U (D.Rts_of_Th h0)
      exact congrFun (congrFun h1 i) j
    have h2 := mat_pow_mem _ F hF j
    have h3 : tr x0 (D.tp (a * ff M ^ j)) = (t.mapMatrix (Polynomial.aeval (D.cp D.Up) a) * F ^ j).trace := by
      rw [← ht, tp, map_mul, map_pow, ← map_pow (t.mapMatrix), ← map_mul, Matrix.trace, map_sum]; rfl
    rw [h3, Matrix.trace]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (h2 l i)
  have hh : (D.h : ℂ) ≠ 0 := by exact_mod_cast D.h_pos.ne'
  have trs : ∀ (c : ℂ) (f : MvPolynomial σ ℂ), tr x0 (c • f) = c • tr x0 f := fun c f => map_smul _ _ _
  intro k
  induction k with
  | zero =>
    intro j _ hN a
    rw [Jet.pi_zero.mpr (O_mono (by omega) (hFO j a))]; exact Submodule.zero_mem _
  | succ k ih =>
    intro j hj hN a
    -- one root at a time
    have one : ∀ (l : Polynomial ℂ) (s : ℂ), (ff M).eval s = 0 → (∀ s', (ff M).eval s' = 0 → s' ≠ s → l.eval s' = 0) →
        Jet.pi N (tr x0 (D.tp (l * ff M ^ j))) ∈ Jet.HH (Jet.dq (D.A0 M x0) (A0_zero h0) N) := by
      intro l s hs hl
      obtain ⟨b, hb⟩ : ff M ∣ l * Polynomial.derivative (ff M) - Polynomial.C ((Polynomial.derivative (ff M)).eval s) * l := by
        refine ff_dvd M hM fun s' hs' => ?_
        rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C]
        by_cases h : s' = s
        · subst h; ring
        · rw [hl s' hs' h]; ring
      set c := (Polynomial.derivative (ff M)).eval s with hc
      have hcne : c ≠ 0 := ff_der M hM hs
      have hjc : (j : ℂ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
      refine Jet.mem_HH _ (l := D.h * (j * c)) (mul_ne_zero hh (mul_ne_zero hjc hcne)) ?_
      have h1 : Polynomial.derivative (l * ff M ^ j) * ff M = (j * c : ℂ) • (l * ff M ^ j) + (Polynomial.derivative l + Polynomial.C (j : ℂ) * b) * ff M ^ (j + 1) := by
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Nat.add_sub_cancel, Polynomial.smul_eq_C_mul, Polynomial.C_mul]
        have hb' : l * Polynomial.derivative (ff M) = Polynomial.C c * l + ff M * b := by rw [← hb]; ring
        have e1 : l * (Polynomial.C ((j' + 1 : ℕ) : ℂ) * ff M ^ j' * Polynomial.derivative (ff M)) * ff M =
            Polynomial.C ((j' + 1 : ℕ) : ℂ) * ff M ^ (j' + 1) * (l * Polynomial.derivative (ff M)) := by ring
        rw [add_mul, e1, hb']; ring
      rw [Jet.dq_pi, Dl_tp, h1, tp_add, tp_smul, tr_add, trs, smul_add, map_add, map_smul, map_smul, map_smul, smul_smul, add_sub_cancel_left]
      exact Submodule.smul_mem _ _ (ih (j + 1) (by omega) (by omega) _)
    -- Lagrange decomposition of `a`
    let S := (ff M).roots.toFinset
    have hS : ∀ s, s ∈ S ↔ (ff M).eval s = 0 := fun s => by
      simp only [S, Multiset.mem_toFinset]; exact Polynomial.mem_roots (ff_ne M hM)
    obtain ⟨b, hb⟩ : ff M ∣ a - ∑ s ∈ S, Polynomial.C (a.eval s) * Lagrange.basis S id s := by
      refine ff_dvd M hM fun s hs => ?_
      have hsS := (hS s).mpr hs
      rw [Polynomial.eval_sub, Polynomial.eval_finsetSum, Finset.sum_eq_single s]
      · have := Lagrange.eval_basis_self (v := id) (s := S) Function.injective_id.injOn hsS
        rw [id] at this; rw [Polynomial.eval_mul, Polynomial.eval_C, this, mul_one, sub_self]
      · intro s' hs' hne
        have := Lagrange.eval_basis_of_ne (v := id) (s := S) (F := ℂ) hne hsS
        rw [id] at this; rw [Polynomial.eval_mul, this, mul_zero]
      · exact fun h => absurd hsS h
    have h1 : a * ff M ^ j = b * ff M ^ (j + 1) + ∑ s ∈ S, a.eval s • (Lagrange.basis S id s * ff M ^ j) := by
      have : a = ff M * b + ∑ s ∈ S, Polynomial.C (a.eval s) * Lagrange.basis S id s := by rw [← hb]; ring
      conv_lhs => rw [this]
      rw [add_mul, Finset.sum_mul]; congr 1
      · ring
      · exact Finset.sum_congr rfl fun s _ => by rw [Polynomial.smul_eq_C_mul, mul_assoc]
    let u : Polynomial ℂ →ₗ[ℂ] Jet.QN σ N :=
      { toFun := fun φ => Jet.pi N (tr x0 (D.tp φ)), map_add' := fun φ ψ => by rw [tp_add, tr_add, map_add], map_smul' := fun c φ => by rw [tp_smul, trs, map_smul]; rfl }
    change u _ ∈ _
    rw [h1, map_add, map_sum]
    refine Submodule.add_mem _ (ih (j + 1) (by omega) (by omega) b) (Submodule.sum_mem _ fun s hs => ?_)
    rw [map_smul]
    refine Submodule.smul_mem _ _ (one _ s ((hS s).mp hs) fun s' hs' hne => ?_)
    have := Lagrange.eval_basis_of_ne (v := id) (s := S) (F := ℂ) (Ne.symm hne) ((hS s').mpr hs')
    rwa [id] at this

/-- Lemma 5: the fixed points of Theta are simple -/
theorem Th_simple (hBG : BGSplit) (M : ℕ) (hM : 1 ≤ M) (x : σ → ℂ) (hx : D.Th M x = x) (x' : σ → ℂ)
    (hd : ∀ t, ∑ j, eval x (pderiv j (D.Tp M t)) * x' j = x' t) : x' = 0 := by
  classical
  haveI : Nonempty σ := ⟨D.last⟩
  let I0 : Ideal (MvPolynomial σ ℂ) := Ideal.span (Set.range fun a : Polynomial ℂ => D.tp (a * ff M))
  let E : Set (MvPolynomial σ ℂ) := Set.range fun a : Polynomial ℂ => tr x (D.tp (a * ff M))
  have hfin := FF_finite (D := D) hBG hM
  have hxF : x ∈ hfin.toFinset := hfin.mem_toFinset.mpr (D.Rts_of_Th hx)
  obtain ⟨g, hg1, hg0⟩ := NCBez.interp hfin.toFinset x hxF
  have hrad : ∀ s, ∃ n : ℕ, ((X s - C (x s)) * g) ^ n ∈ I0 := by
    intro s
    have h1 : (X s - C (x s)) * g ∈ I0.radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
      intro y hy
      have hyF : D.Rts M (D.P y) := Rts_of_tp fun a => by
        have := hy _ (Ideal.subset_span ⟨a, rfl⟩); simpa using this
      by_cases h : y = x
      · subst h; simp
      · have := hg0 y (hfin.mem_toFinset.mpr hyF) h
        simp [this]
    exact h1
  choose n hn using hrad
  let N0 := ∑ s, n s
  refine Jet.jets (D.A0 M x) (A0_zero hx) E ?_ N0 ?_ x' ?_
  · rintro N _ ⟨a, rfl⟩
    have := tp_HH hBG hM hx N N 1 le_rfl (by omega) a
    rwa [pow_one] at this
  · intro s
    refine ⟨tr x g ^ N0, by rw [map_pow, eval_tr, zero_add, hg1, one_pow]; exact one_ne_zero, ?_⟩
    have h1 : ((X s - C (x s)) * g) ^ N0 ∈ I0 := I0.pow_mem_of_pow_mem (hn s) (Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s))
    let t : MvPolynomial σ ℂ →+* MvPolynomial σ ℂ := (aeval (fun i => X i + C (x i)) : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ).toRingHom
    have h2 := Ideal.mem_map_of_mem t h1
    rw [Ideal.map_span, ← Set.range_comp] at h2
    have h3 : t (((X s - C (x s)) * g) ^ N0) = X s ^ N0 * tr x g ^ N0 := by
      rw [map_pow, map_mul, mul_pow]
      have : t (X s - C (x s)) = X s := by simp [t, algebraMap_eq]
      rw [this]; rfl
    rw [h3] at h2; exact h2
  · intro t
    have h1 : ∀ j, eval 0 (pderiv j (D.A0 M x t)) = eval x (pderiv j (D.Tp M t)) - if t = j then 1 else 0 := by
      intro j
      rw [A0, pderiv_tr, eval_tr, zero_add, map_sub, map_sub]
      congr 1
      split_ifs with h
      · subst h; simp
      · rw [pderiv_X_of_ne h, map_zero]
    simp only [h1, sub_mul, Finset.sum_sub_distrib, hd, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, sub_self]

/-- the number of fixed points of Theta in each stable subspace -/
theorem Th_count (hBG : BGSplit) (M : ℕ) (hM : 1 ≤ M) (E : Submodule ℂ (σ → ℂ)) (hE : ∀ x ∈ E, D.Th M x ∈ E) :
    Set.ncard {x : σ → ℂ | x ∈ E ∧ D.Th M x = x} = (M * D.h + 1) ^ finrank ℂ E := by
  have h1 := NCBez.bez_sub (D.Tp M) (M * D.h + 1) (by have := Nat.mul_le_mul hM D.h_ge; omega) (D.Tp_hom M)
    (fun x hx => D.Th_zero M x (funext hx)) (fun x hx x' hx' => Th_simple hBG M hM x (funext hx) x' hx') E hE
  rw [← h1]; congr 1; ext x
  exact and_congr_right fun _ => ⟨fun h t => congrFun h t, fun h => funext h⟩

end CDat

end NCL.CRG

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

open scoped ComplexOrder

namespace NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

section words

variable {W : Type} [Group W] [Fintype W] [DecidableEq W]

open Rp (rp)

/-- the number of non-trivial letters -/
def sz {M : ℕ} (y : Fin M → W) : ℕ := ∑ i, if y i = 1 then 0 else 1

theorem sz_cons {M : ℕ} (w : W) (y : Fin M → W) : sz (Fin.cons w y : Fin (M + 1) → W) = (if w = 1 then 0 else 1) + sz y := by
  rw [sz, Fin.sum_univ_succ]; rfl

theorem rp_cons {M : ℕ} (w : W) (y : Fin M → W) : rp (Fin.cons w y : Fin (M + 1) → W) = rp y * w := by
  simp [rp, List.ofFn_succ]

theorem sz_le {M : ℕ} (y : Fin M → W) : sz y ≤ M := by
  calc sz y ≤ ∑ _i : Fin M, 1 := Finset.sum_le_sum fun i _ => by split_ifs <;> omega
    _ = M := by simp

theorem sum_cons {M : ℕ} (F : (Fin (M + 1) → W) → ℕ) : ∑ y, F y = ∑ w : W, ∑ y : Fin M → W, F (Fin.cons w y) := by
  rw [← Fintype.sum_prod_type', ← (Fin.consEquiv (fun _ : Fin (M + 1) => W)).sum_comp]; rfl

/-- words with letters in `A ∪ {1}`, `j` non-trivial letters and the product `g` -/
def cT (A : W → Prop) [DecidablePred A] (M j : ℕ) (g : W) : ℕ := ∑ y : Fin M → W, if (∀ i, y i = 1 ∨ A (y i)) ∧ sz y = j ∧ rp y = g then 1 else 0

variable (A : W → Prop) [DecidablePred A]

theorem cT_succ_zero (M : ℕ) (g : W) : cT A (M + 1) 0 g = cT A M 0 g := by
  rw [cT, sum_cons, Finset.sum_eq_single 1]
  · refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    rw [sz_cons, rp_cons, Fin.forall_fin_succ]; simp
  · intro w _ hw
    refine Finset.sum_eq_zero fun y _ => if_neg fun h => ?_
    rw [sz_cons, if_neg hw] at h; omega
  · simp

theorem cT_succ (M j : ℕ) (g : W) (hA : ¬ A 1) : cT A (M + 1) (j + 1) g = cT A M (j + 1) g + ∑ w ∈ Finset.univ.filter A, cT A M j (g * w⁻¹) := by
  rw [cT, sum_cons, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : W))]
  congr 1
  · refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    rw [sz_cons, rp_cons, Fin.forall_fin_succ]; simp
  · symm
    refine Finset.sum_subset_zero_on_sdiff (fun w hw => ?_) (fun w hw => ?_) (fun w hw => ?_)
    · exact Finset.mem_erase.mpr ⟨fun h => hA (h ▸ (Finset.mem_filter.mp hw).2), Finset.mem_univ _⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hw
      refine Finset.sum_eq_zero fun y _ => if_neg fun h => h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      have := h.1 0
      rw [Fin.cons_zero] at this
      exact this.resolve_left (Finset.ne_of_mem_erase h1)
    · have hwA := (Finset.mem_filter.mp hw).2
      have hw1 : w ≠ 1 := fun h => hA (h ▸ hwA)
      rw [cT]
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1
      rw [sz_cons, rp_cons, Fin.forall_fin_succ, if_neg hw1]
      simp only [Fin.cons_zero, Fin.cons_succ, eq_iff_iff]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨Or.inr hwA, h1⟩, by omega, by rw [h3]; group⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1.2, by omega, by rw [← h3]; group⟩

theorem cT_big (M j : ℕ) (h : M < j) (g : W) : cT A M j g = 0 :=
  Finset.sum_eq_zero fun y _ => if_neg fun h' => by have := sz_le y; omega

/-- the binomial law -/
theorem cT_choose (hA : ¬ A 1) (M j : ℕ) (g : W) : cT A M j g = M.choose j * cT A j j g := by
  induction M generalizing j g with
  | zero =>
    cases j with
    | zero => simp
    | succ j => rw [cT_big A 0 (j + 1) (by omega)]; simp
  | succ M ih =>
    cases j with
    | zero => rw [cT_succ_zero, ih]; simp
    | succ j =>
      rw [cT_succ A M j g hA, ih, cT_succ A j j g hA, cT_big A j (j + 1) (by omega), zero_add, Nat.choose_succ_succ, Finset.sum_congr rfl fun w _ => ih j (g * w⁻¹), ← Finset.mul_sum]
      ring

/-- a bound for the number of words with few non-trivial letters -/
theorem few (M j : ℕ) : (∑ y : Fin M → W, if sz y = j then 1 else 0) ≤ (M * Fintype.card W) ^ j := by
  induction M generalizing j with
  | zero =>
    cases j with
    | zero => simp [sz]
    | succ j => simp [sz]
  | succ M ih =>
    rw [sum_cons]
    cases j with
    | zero =>
      rw [pow_zero, Finset.sum_eq_single 1]
      · refine le_trans (le_of_eq ?_) (ih 0)
        exact Finset.sum_congr rfl fun y _ => by rw [sz_cons]; simp
      · intro w _ hw; exact Finset.sum_eq_zero fun y _ => if_neg fun h => by rw [sz_cons, if_neg hw] at h; omega
      · simp
    | succ j =>
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : W))]
      have h1 : (∑ y : Fin M → W, if sz (Fin.cons 1 y : Fin (M + 1) → W) = j + 1 then 1 else 0) ≤ (M * Fintype.card W) ^ (j + 1) := by
        refine le_trans (le_of_eq ?_) (ih (j + 1))
        exact Finset.sum_congr rfl fun y _ => by rw [sz_cons]; simp
      have h2 : ∑ w ∈ Finset.univ.erase (1 : W), (∑ y : Fin M → W, if sz (Fin.cons w y : Fin (M + 1) → W) = j + 1 then 1 else 0) ≤ Fintype.card W * (M * Fintype.card W) ^ j := by
        calc _ ≤ ∑ w ∈ Finset.univ.erase (1 : W), (M * Fintype.card W) ^ j := by
              refine Finset.sum_le_sum fun w hw => le_trans (le_of_eq ?_) (ih j)
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [sz_cons, if_neg (Finset.ne_of_mem_erase hw)]; congr 1
              rw [eq_iff_iff]; omega
          _ = (Finset.univ.erase (1 : W)).card * (M * Fintype.card W) ^ j := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_univ _)
      refine (add_le_add h1 h2).trans ?_
      calc (M * Fintype.card W) ^ (j + 1) + Fintype.card W * (M * Fintype.card W) ^ j = ((M + 1) * Fintype.card W) * (M * Fintype.card W) ^ j := by ring
        _ ≤ ((M + 1) * Fintype.card W) * ((M + 1) * Fintype.card W) ^ j := by gcongr; omega
        _ = _ := by ring

end words

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace CDat

open Rp

variable {W : Type} [Group W] [Fintype W] {D : CDat σ W}

theorem FF_ncard (hBG : BGSplit) {M : ℕ} (hM : 1 ≤ M) : {x : σ → ℂ | D.Rts M (D.P x)}.ncard = (M * D.h + 1) ^ Fintype.card σ := by
  have h1 := Th_count (D := D) hBG M hM ⊤ (fun _ _ => Submodule.mem_top)
  rw [finrank_top, finrank_fintype_fun_eq_card] at h1
  rw [← h1]; congr 1; ext x
  exact ⟨fun h => ⟨Submodule.mem_top, D.Th_of_Rts h⟩, fun h => D.Rts_of_Th h.2⟩

/-- the number of parking elements -/
theorem park_ncard (hBG : BGSplit) {M : ℕ} (hM : 1 ≤ M) : (D.PkD M).ncard = (M * D.h + 1) ^ Fintype.card σ := by
  classical
  rw [← FF_ncard hBG hM]
  choose F hF using fun (a : Set W × (Fin M → W)) (ha : a ∈ D.PkD M) => R1 hBG hM ha
  refine Set.ncard_congr F (fun a ha => R6 hM (hF a ha)) (fun a a' ha ha' h => ?_) (fun v hv => ?_)
  · exact R5 hM ha ha' (hF a ha) (h ▸ hF a' ha')
  · obtain ⟨a, ha, hav⟩ := R7 hM hv
    exact ⟨a, ha, R2 hM ha (hF a ha) hav⟩

theorem cod_zero {g : W} (h : D.cod g = 0) : g = 1 := by
  refine D.act_eq_all fun x => ?_
  have h1 : D.fixS g = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_fintype_fun_eq_card]
    have := D.fix_le g; unfold Rp.cod at h; omega
  exact D.mem_fixS.mp (h1 ▸ Submodule.mem_top)

theorem cod_pos {g : W} (h : g ≠ 1) : 1 ≤ D.cod g := Nat.one_le_iff_ne_zero.mpr fun h' => h (cod_zero h')

theorem sz_le_cod [DecidableEq W] {M : ℕ} (y : Fin M → W) : sz y ≤ ∑ i, D.cod (y i) :=
  Finset.sum_le_sum fun i _ => by split_ifs with h; exacts [Nat.zero_le _, cod_pos h]

/-- the tuples with `n` non-trivial letters are the factorizations in reflections -/
theorem Len_full [DecidableEq W] {M : ℕ} (y : Fin M → W) : (D.Len y ∧ sz y = Fintype.card σ) ↔
    ((∀ i, y i = 1 ∨ D.cod (y i) = 1) ∧ sz y = Fintype.card σ ∧ rp y = D.c) := by
  have h0 := sz_le_cod (D := D) y
  constructor
  · rintro ⟨h1, h2⟩
    unfold Rp.Len at h1
    have h3 : D.cod ((rp y)⁻¹ * D.c) = 0 := by omega
    have h4 : ∑ i, D.cod (y i) = sz y := by omega
    refine ⟨fun i => ?_, h2, (inv_mul_eq_one.mp (cod_zero h3))⟩
    have h5 := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := fun i => if y i = 1 then 0 else 1) (g := fun i => D.cod (y i))
      (fun i _ => by split_ifs with h; exacts [Nat.zero_le _, cod_pos h])).mp h4.symm i (Finset.mem_univ _)
    by_cases h : y i = 1
    · exact Or.inl h
    · right; simp only [if_neg h] at h5; exact h5.symm
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, h2⟩
    unfold Rp.Len
    rw [h3, inv_mul_cancel, D.cod_one, zero_add, ← h2, sz]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases h1 i with h | h
    · rw [h, D.cod_one, if_pos rfl]
    · rw [h, if_neg]; intro h'; rw [h', D.cod_one] at h; omega

/-- the count of Corollary 12, for tuples in the reversed order -/
theorem red_count (hBG : BGSplit) [DecidableEq W] [DecidablePred fun g => D.cod g = 1] :
    cT (fun g => D.cod g = 1) (Fintype.card σ) (Fintype.card σ) D.c * Fintype.card W = (Fintype.card σ).factorial * D.h ^ Fintype.card σ := by
  classical
  set n := Fintype.card σ with hn
  have hn1 : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨D.last⟩
  set R := cT (fun g => D.cod g = 1) n n D.c with hR
  have hA : ¬ (fun g => D.cod g = 1) (1 : W) := by simp [D.cod_one]
  set K := Fintype.card W with hK
  have hK1 : 1 ≤ K := Fintype.card_pos
  -- cosets
  let cs : W → {M : ℕ} → (Fin M → W) → Set W := fun u _ y => {g | ∃ t, D.fixS ((rp y)⁻¹ * D.c) ≤ D.fixS t ∧ g = u * t}
  let good : (M : ℕ) → Finset (Fin M → W) := fun M => Finset.univ.filter fun y => (∀ i, y i = 1 ∨ D.cod (y i) = 1) ∧ sz y = n ∧ rp y = D.c
  have hgood : ∀ M, (good M).card = M.choose n * R := by
    intro M; rw [hR, ← cT_choose _ hA, cT, Finset.card_filter]
  have lower : ∀ M, 1 ≤ M → K * (M.choose n * R) ≤ (M * D.h + 1) ^ n := by
    intro M hM
    rw [← hgood, ← park_ncard hBG hM, hK, ← Finset.card_univ (α := W), ← Finset.card_product, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn (fun x : W × (Fin M → W) => ((cs x.1 x.2, x.2) : Set W × (Fin M → W))) ?_ ?_ (Set.toFinite _)
    · rintro ⟨u, y⟩ hy
      have hy := (Finset.mem_product.mp (Finset.mem_coe.mp hy)).2
      exact ⟨⟨u, rfl⟩, ((Len_full y).mpr (Finset.mem_filter.mp hy).2).1⟩
    · rintro ⟨u, y⟩ hy ⟨u', y'⟩ hy' h
      have h2 : y = y' := congrArg Prod.snd h
      subst h2
      have h1 : cs u y = cs u' y := congrArg Prod.fst h
      have hy := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_coe.mp hy)).2).2
      have h3 : u ∈ cs u' y := by rw [← h1]; exact ⟨1, fun x _ => D.mem_fixS.mpr (D.act_one x), by simp⟩
      obtain ⟨t, ht, hut⟩ := h3
      have ht1 : t = 1 := by
        refine D.act_eq_all fun x => D.mem_fixS.mp (ht ?_)
        rw [mem_fixS]; change D.act ((rp y)⁻¹ * D.c) x = x
        rw [hy.2.2, inv_mul_cancel, act_one]
      rw [ht1, mul_one] at hut; exact Prod.ext hut rfl
  have upper : ∀ M, 1 ≤ M → (M * D.h + 1) ^ n ≤ K * (M.choose n * R) + (K * (n * K ^ n)) * M ^ (n - 1) := by
    intro M hM
    rw [← park_ncard hBG hM]
    let len : Finset (Fin M → W) := Finset.univ.filter fun y => D.Len y
    have h1 : (D.PkD M).ncard ≤ ((Finset.univ : Finset W) ×ˢ len).card := by
      rw [← Set.ncard_coe_finset]
      refine (Set.ncard_le_ncard (t := (fun x : W × (Fin M → W) => ((cs x.1 x.2, x.2) : Set W × (Fin M → W))) '' (((Finset.univ : Finset W) ×ˢ len : Finset _) : Set (W × (Fin M → W)))) ?_ (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
      rintro ⟨A, y⟩ ⟨⟨u, hu⟩, hy⟩
      exact ⟨(u, y), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩), Prod.ext hu.symm rfl⟩
    refine h1.trans ?_
    rw [Finset.card_product, Finset.card_univ, ← hK, ← hgood, mul_assoc K, ← mul_add]
    refine Nat.mul_le_mul_left _ ?_
    have h2 : len ⊆ good M ∪ (Finset.range n).biUnion fun j => Finset.univ.filter fun y => sz y = j := by
      intro y hy
      have hy := (Finset.mem_filter.mp hy).2
      have h3 : sz y ≤ n := by have := sz_le_cod (D := D) y; unfold Rp.Len at hy; omega
      rcases eq_or_lt_of_le h3 with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Len_full y).mp ⟨hy, h⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, Finset.mem_range.mpr h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
    refine (Finset.card_le_card h2).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ j ∈ Finset.range n, (Finset.univ.filter fun y : Fin M → W => sz y = j).card ≤ ∑ _j ∈ Finset.range n, K ^ n * M ^ (n - 1) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj := Finset.mem_range.mp hj
          rw [Finset.card_filter]
          refine (few M j).trans ?_
          rw [mul_pow, mul_comm]
          exact Nat.mul_le_mul (Nat.pow_le_pow_right hK1 (by omega)) (Nat.pow_le_pow_right hM (by omega))
      _ = _ := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
  refine le_antisymm ?_ ?_
  · refine NCBez.le_of_growth n (R * K) n.factorial D.h (n * D.h + 1) fun m => ?_
    have h1 := lower (m + n) (by omega)
    have h2 := NCBez.choose_lower m n
    calc R * K * (m + 1) ^ n ≤ R * K * (n.factorial * (m + n).choose n) := Nat.mul_le_mul_left _ h2
      _ = n.factorial * (K * ((m + n).choose n * R)) := by ring
      _ ≤ n.factorial * ((m + n) * D.h + 1) ^ n := Nat.mul_le_mul_left _ h1
      _ = _ := by congr 2; ring
  · by_contra hcon
    push Not at hcon
    set K' := n.factorial * (K * (n * K ^ n)) with hK'
    have h1 := upper (K' + 1) (by omega)
    set M := K' + 1 with hM
    have h2 : n.factorial * M.choose n ≤ M ^ n := by rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow _ _
    have h3 : (R * K + 1) * M ^ n ≤ R * K * M ^ n + K' * M ^ (n - 1) := by
      calc (R * K + 1) * M ^ n ≤ n.factorial * D.h ^ n * M ^ n := Nat.mul_le_mul_right _ hcon
        _ = n.factorial * (M * D.h) ^ n := by rw [mul_pow]; ring
        _ ≤ n.factorial * (M * D.h + 1) ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ ≤ n.factorial * (K * (M.choose n * R) + (K * (n * K ^ n)) * M ^ (n - 1)) := Nat.mul_le_mul_left _ h1
        _ = R * K * (n.factorial * M.choose n) + K' * M ^ (n - 1) := by rw [hK']; ring
        _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ h2) _
    have h4 : M ^ n = M * M ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
    have h5 : M ^ n ≤ K' * M ^ (n - 1) := by linarith
    rw [h4] at h5
    have h6 := Nat.le_of_mul_le_mul_right h5 (Nat.pow_pos (by omega))
    omega

end CDat

end NCL.CRG

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

open scoped ComplexOrder

namespace NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- invariants and fields only -/
structure PDat (σ : Type) [Fintype σ] [DecidableEq σ] (W : Type) [Group W] [Fintype W] extends Rp σ W where
  p : σ → MvPolynomial σ ℂ
  q : σ → σ → MvPolynomial σ ℂ
  gen : ∀ f : MvPolynomial σ ℂ, (∀ w x, eval (ρ w *ᵥ x) f = eval x f) → ∃ g : MvPolynomial σ ℂ, f = aeval p g
  qgen : ∀ f : σ → MvPolynomial σ ℂ, (∀ w x, (fun s => eval (ρ w *ᵥ x) (f s)) = ρ w *ᵥ fun s => eval x (f s)) →
    ∃ a : σ → MvPolynomial σ ℂ, ∀ s, f s = ∑ j, aeval p (a j) * q j s

namespace PDat

open Rp

variable {W : Type} [Group W] [Fintype W] (D : PDat σ W)

/-- the quotient map `V → V/W = C^n` -/
noncomputable def P (x : σ → ℂ) : σ → ℂ := fun j => eval x (D.p j)

noncomputable def J (x : σ → ℂ) : Matrix σ σ ℂ := Matrix.of fun j s => eval x (pderiv s (D.p j))

theorem grad_comp (φ : MvPolynomial σ ℂ) (x : σ → ℂ) : grad (aeval D.p φ) x = (D.J x)ᵀ *ᵥ grad φ (D.P x) := by
  funext s
  simp only [grad, NCBez.pderiv_aeval, map_sum, map_mul, mulVec, dotProduct, transpose_apply, eval_aeval]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

/-- approximation of a function that is invariant under the stabilizer of `y` by an invariant of `W` -/
theorem loc1 (y : σ → ℂ) (M : ℕ) (f : MvPolynomial σ ℂ)
    (hf : ∀ w, D.act w y = y → ∀ x, eval (D.act w x) f = eval x f) :
    ∃ φ : MvPolynomial σ ℂ, tr y (aeval D.p φ) - f ∈ O σ M := by
  classical
  obtain ⟨g, hg1, hg0⟩ := NCBez.interp (Finset.univ.image fun w => D.act w y) y
    (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, D.act_one y⟩)
  let χ : MvPolynomial σ ℂ := 1 - (1 - g ^ M) ^ M
  let f' := χ * tr (-y) f
  let F := ∑ w : W, sub (D.R w) f'
  obtain ⟨φ, hφ⟩ := D.gen F (by
    intro u x
    simp only [F, map_sum, eval_sub]
    refine Fintype.sum_equiv (Equiv.mulRight u) _ _ fun w => ?_
    simp only [Equiv.coe_mulRight, Rp.R_mul, mulVec_mulVec]; rfl)
  let S := Finset.univ.filter fun w : W => D.act w y = y
  have hS : (S.card : ℂ) ≠ 0 := by
    have : 0 < S.card := Finset.card_pos.mpr ⟨1, by simp [S, D.act_one]⟩
    exact_mod_cast this.ne'
  have h1 : ∀ w, tr y (sub (D.R w) f') - (if D.act w y = y then f else 0) ∈ O σ M := by
    intro w
    have h2 : tr y (sub (D.R w) f') = tr y (sub (D.R w) χ) * sub (D.R w) (tr (D.act w y - y) f) := by
      refine pext fun x => ?_
      simp only [f', map_mul, eval_tr, eval_sub, mulVec_add, act_apply]
      congr 2; ext i; simp; ring
    rw [h2]
    split_ifs with hw
    · have h3 : sub (D.R w) (tr (D.act w y - y) f) = f := by
        refine pext fun x => ?_
        rw [eval_sub, eval_tr, hw, sub_self, add_zero]; exact hf w hw x
      have h4 : tr y (sub (D.R w) χ) = 1 - (tr y (sub (D.R w) (1 - g ^ M))) ^ M := by
        simp only [χ, tr, sub, map_sub, map_one, map_pow]
      rw [h3, h4]
      have h5 : (tr y (sub (D.R w) (1 - g ^ M))) ^ M ∈ O σ M := by
        refine pow_mem_O ?_ M
        rw [eval_tr, zero_add, eval_sub, ← act_apply, hw]; simp [hg1]
      have := Ideal.mul_mem_left _ (-f) h5
      convert this using 1; ring
    · have h4 : tr y (sub (D.R w) g) ^ M ∣ tr y (sub (D.R w) χ) := by
        have : g ^ M ∣ χ := by
          have := sub_dvd_pow_sub_pow (1 : MvPolynomial σ ℂ) (1 - g ^ M) M
          simpa [χ] using this
        obtain ⟨q, hq⟩ := this
        exact ⟨tr y (sub (D.R w) q), by rw [hq, sub_mul', tr_mul]; simp only [tr, sub, map_pow]⟩
      have h5 : (tr y (sub (D.R w) g)) ^ M ∈ O σ M := by
        refine pow_mem_O ?_ M
        rw [eval_tr, zero_add, eval_sub, ← act_apply]
        exact hg0 _ (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩) hw
      obtain ⟨q, hq⟩ := h4
      rw [sub_zero, hq, mul_assoc]
      exact Ideal.mul_mem_right _ _ h5
  refine ⟨C (S.card : ℂ)⁻¹ * φ, ?_⟩
  have h6 : tr y (aeval D.p (C (S.card : ℂ)⁻¹ * φ)) - f =
      C (S.card : ℂ)⁻¹ * ∑ w, (tr y (sub (D.R w) f') - (if D.act w y = y then f else 0)) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, map_mul, ← hφ, tr_mul, mul_sub]
    congr 1
    · simp only [F, tr, map_sum, aeval_C, algebraMap_eq]
    · have : (C (S.card : ℂ)⁻¹ : MvPolynomial σ ℂ) * C (S.card : ℂ) = 1 := by rw [← C_mul, inv_mul_cancel₀ hS, C_1]
      rw [nsmul_eq_mul, ← mul_assoc]
      have h7 : ((S.card : ℕ) : MvPolynomial σ ℂ) = C (S.card : ℂ) := by simp
      change f = C (S.card : ℂ)⁻¹ * ((S.card : ℕ) : MvPolynomial σ ℂ) * f
      rw [h7, this, one_mul]
  rw [h6]
  exact Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun w _ => h1 w)

/-- the gradients at `y` of the invariants span the forms that are invariant under the stabilizer -/
theorem grad_span (y u : σ → ℂ) (hu : ∀ w, D.act w y = y → ∀ x, u ⬝ᵥ D.act w x = u ⬝ᵥ x) : ∃ a : σ → ℂ, (D.J y)ᵀ *ᵥ a = u := by
  obtain ⟨φ, hφ⟩ := D.loc1 y 2 (∑ i, C (u i) * X i) (by
    intro w hw x
    have : ∀ x : σ → ℂ, eval x (∑ i, C (u i) * X i) = u ⬝ᵥ x := fun x => by simp [dotProduct]
    rw [this, this, hu w hw])
  refine ⟨grad φ (D.P y), ?_⟩
  rw [← grad_comp]
  funext s
  have h1 := pderiv_mem_O _ 1 hφ s
  rw [O, pow_one, mem_O_one, map_sub, map_sub] at h1
  have h2 : eval 0 (pderiv s (∑ i, C (u i) * X i : MvPolynomial σ ℂ)) = u s := by
    rw [map_sum, Finset.sum_eq_single s]
    · simp [pderiv_C_mul]
    · intro j _ hj; simp [pderiv_C_mul, pderiv_X_of_ne hj]
    · simp
  have h3 : eval 0 (pderiv s (tr y (aeval D.p φ))) = grad (aeval D.p φ) y s := by
    rw [pderiv_tr, eval_tr, zero_add]; rfl
  rw [h2, h3, sub_eq_zero] at h1
  exact h1

theorem det_J_ne_zero (y : σ → ℂ) (hy : ∀ w, D.act w y = y → w = 1) : (D.J y).det ≠ 0 := by
  intro h0
  rw [← det_transpose] at h0
  obtain ⟨u, hu, hu0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  obtain ⟨a, ha⟩ := D.grad_span y (star u) (fun w hw x => by rw [hy w hw, act_one])
  have : u ⬝ᵥ star u = 0 := by rw [← ha, dotProduct_mulVec, hu0, zero_dotProduct]
  exact hu (dotProduct_self_star_eq_zero.mp this)

/-- the matrix with the columns `q j (x)` -/
noncomputable def Tm (x : σ → ℂ) : Matrix σ σ ℂ := Matrix.of fun s j => eval x (D.q j s)

theorem field_span (y u : σ → ℂ) (hu : u ∈ D.Fx y) : ∃ a : σ → ℂ, D.Tm y *ᵥ a = u := by
  classical
  obtain ⟨g, hg1, hg0⟩ := NCBez.interp (Finset.univ.image fun w => D.act w y) y
    (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, D.act_one y⟩)
  let f : σ → MvPolynomial σ ℂ := fun s => ∑ w : W, C (D.act w u s) * sub (D.R w⁻¹) g
  have hf : ∀ x s, eval x (f s) = ∑ w, D.act w u s * eval (D.act w⁻¹ x) g := by
    intro x s; simp [f, eval_sub, act_apply]
  obtain ⟨a, ha⟩ := D.qgen f (by
    intro h x; funext s
    change eval (D.act h x) (f s) = D.act h (fun s => eval x (f s)) s
    have e : (fun s => eval x (f s)) = ∑ w, eval (D.act w⁻¹ x) g • D.act w u := by
      funext s; rw [hf]; simp [Finset.sum_apply, mul_comm]
    rw [e, hf, map_sum, Finset.sum_apply]
    refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun w => ?_
    rw [Equiv.coe_mulLeft, map_smul, ← act_mul, ← act_mul, mul_inv_cancel_left, _root_.mul_inv_rev, inv_inv, Pi.smul_apply, smul_eq_mul, mul_comm])
  let S := Finset.univ.filter fun w : W => D.act w y = y
  have hS : (S.card : ℂ) ≠ 0 := by
    have : 0 < S.card := Finset.card_pos.mpr ⟨1, by simp [S, D.act_one]⟩
    exact_mod_cast this.ne'
  have h1 : ∀ s, eval y (f s) = S.card * u s := by
    intro s
    rw [hf]
    have h2 : ∀ w, D.act w u s * eval (D.act w⁻¹ y) g = if D.act w y = y then u s else 0 := by
      intro w
      split_ifs with hw
      · have : D.act w⁻¹ y = y := by
          have h := D.act_inv_act w y
          rwa [hw] at h
        rw [this, hg1, hu w hw, mul_one]
      · rw [hg0 _ (Finset.mem_image.mpr ⟨w⁻¹, Finset.mem_univ _, rfl⟩) (fun h => hw (by
          have h' := D.act_act_inv w y
          rwa [h] at h')), mul_zero]
    simp only [h2]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine ⟨(S.card : ℂ)⁻¹ • fun j => eval (D.P y) (a j), ?_⟩
  funext s
  have h3 := h1 s
  rw [ha s, map_sum] at h3
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
  have h4 : ∑ j, D.Tm y s j * eval (D.P y) (a j) = S.card * u s := by
    rw [← h3]; exact Finset.sum_congr rfl fun j _ => by rw [map_mul, eval_aeval, mul_comm]; rfl
  rw [h4, inv_mul_cancel_left₀ hS]

theorem det_Tm_ne (y : σ → ℂ) (hy : ∀ w, D.act w y = y → w = 1) : (D.Tm y).det ≠ 0 := by
  intro h0
  obtain ⟨u, hu, hu0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  obtain ⟨a, ha⟩ := D.field_span y (star u) (fun w hw => by rw [hy w hw, act_one])
  have : u ⬝ᵥ star u = 0 := by rw [← ha, dotProduct_mulVec, hu0, zero_dotProduct]
  exact hu (dotProduct_self_star_eq_zero.mp this)

end PDat

end NCL.CRG

namespace ComplexParking

open NCL NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {n : ℕ}

/-- the matrix of an element of the group -/
abbrev mat {W : Subgroup (GL (Fin n) ℂ)} (w : W) : Matrix (Fin n) (Fin n) ℂ := ((w : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)

/-- a finite irreducible group of complex matrices, not trivial -/
structure IsFinIrr (W : Subgroup (GL (Fin n) ℂ)) : Prop where
  finite : Finite W
  irr : ∀ U : Submodule ℂ (Fin n → ℂ), (∀ w : W, ∀ x ∈ U, mat w *ᵥ x ∈ U) → U = ⊥ ∨ U = ⊤
  nontriv : ∃ w : W, w ≠ 1

/-- `f` is a system of basic invariants of degrees `d` -/
structure BasicInv (W : Subgroup (GL (Fin n) ℂ)) (f : Fin n → MvPolynomial (Fin n) ℂ) (d : Fin n → ℕ) : Prop where
  hom : ∀ i, (f i).IsHomogeneous (d i)
  inv : ∀ i (w : W) x, eval (mat w *ᵥ x) (f i) = eval x (f i)
  gen : ∀ p : MvPolynomial (Fin n) ℂ, (∀ (w : W) x, eval (mat w *ᵥ x) p = eval x p) → ∃ q : MvPolynomial (Fin n) ℂ, p = aeval f q

/-- the polynomial field `F` is equivariant: `F(w x) = w F(x)` -/
def IsEquiv (W : Subgroup (GL (Fin n) ℂ)) (F : Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ (w : W) x, (fun s => eval (mat w *ᵥ x) (F s)) = mat w *ᵥ fun s => eval x (F s)

/-- `θ` is a system of basic equivariant fields of codegrees `ds`: the coefficients of `θ j` have the degree `ds j + 1` -/
structure BasicFields (W : Subgroup (GL (Fin n) ℂ)) (f : Fin n → MvPolynomial (Fin n) ℂ) (θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ) (ds : Fin n → ℕ) : Prop where
  hom : ∀ j s, (θ j s).IsHomogeneous (ds j + 1)
  equiv : ∀ j, IsEquiv W (θ j)
  gen : ∀ F, IsEquiv W F → ∃ a : Fin n → MvPolynomial (Fin n) ℂ, ∀ s, F s = ∑ j, aeval f (a j) * θ j s

/-- the duality `d_i + d*_i = h` of the degrees and the codegrees -/
def IsDuality (W : Subgroup (GL (Fin n) ℂ)) (h : ℕ) : Prop :=
  ∃ f d θ ds, BasicInv W f d ∧ BasicFields W f θ ds ∧ ∀ i, d i + ds i = h

/-- `c` has an eigenvector with trivial stabilizer for the eigenvalue `ζ` -/
def IsRegFor (W : Subgroup (GL (Fin n) ℂ)) (c : W) (ζ : ℂ) : Prop :=
  ∃ v : Fin n → ℂ, (∀ w : W, mat w *ᵥ v = v → w = 1) ∧ mat c *ᵥ v = ζ • v

variable {W : Subgroup (GL (Fin n) ℂ)}

theorem mat_ext {w : W} (h : ∀ x : Fin n → ℂ, mat w *ᵥ x = x) : w = 1 := by
  refine Subtype.ext (Units.ext (Matrix.mulVec_injective (funext fun x => ?_)))
  refine (h x).trans ?_
  change x = (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ x
  rw [one_mulVec]

/-- the datum of the group -/
theorem exists_datum [Fintype W] (hW : IsFinIrr W) {h : ℕ} (hD : IsDuality W h) {c : W} (hc : IsRegFor W c (Complex.exp (2 * Real.pi * Complex.I / h))) :
    ∃ D : CDat (Fin n) W, D.h = h ∧ D.c = c ∧ ∀ w, D.R w = mat w := by
  classical
  obtain ⟨f, d, θ, ds, hf, hθ, hds⟩ := hD
  obtain ⟨v, hv, hcv⟩ := hc
  let ρ : W →* Matrix (Fin n) (Fin n) ℂ := (Units.coeHom (Matrix (Fin n) (Fin n) ℂ)).comp W.subtype
  have hρ : ∀ w, ρ w = mat w := fun _ => rfl
  let D0 : PDat (Fin n) W := { ρ := ρ, c := c, p := f, q := θ, gen := fun p hp => hf.gen p hp, qgen := fun F hF => hθ.gen F hF }
  have hreg : ∀ w, D0.act w v = v → w = 1 := hv
  have hJ : (D0.J v).det ≠ 0 := D0.det_J_ne_zero v hreg
  have hT : (D0.Tm v).det ≠ 0 := D0.det_Tm_ne v hreg
  obtain ⟨w1, hw1⟩ := hW.nontriv
  have hv0 : v ≠ 0 := fun h0 => hw1 (hv w1 (by rw [h0, mulVec_zero]))
  haveI : Nontrivial (Fin n → ℂ) := ⟨v, 0, hv0⟩
  -- degrees are at least two
  have hrow : ∀ i, ∃ s, eval v (pderiv s (f i)) ≠ 0 := by
    intro i; by_contra hcon; push Not at hcon
    exact hJ (det_eq_zero_of_row_eq_zero i hcon)
  have hd2 : ∀ i, 2 ≤ d i := by
    intro i
    obtain ⟨s, hs⟩ := hrow i
    by_contra hlt
    rcases (by omega : d i = 0 ∨ d i = 1) with h0 | h1
    · have h2 := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp ((hf.hom i).totalDegree_le.trans h0.le))
      apply hs; rw [h2, pderiv_C, map_zero]
    · let ℓ : Fin n → ℂ := grad (f i) v
      have hconst : ∀ x t, eval x (pderiv t (f i)) = ℓ t := by
        intro x t
        have h2 : (pderiv t (f i)).IsHomogeneous 0 := by have := (hf.hom i).pderiv (i := t); rwa [h1] at this
        have h3 := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp h2.totalDegree_le)
        change _ = eval v (pderiv t (f i))
        rw [h3, eval_C, eval_C]
      have hfx : ∀ x, eval x (f i) = x ⬝ᵥ ℓ := by
        intro x
        have h2 := euler_eval (hf.hom i) x
        rw [h1, Nat.cast_one, one_mul] at h2
        rw [← h2]; congr 1; funext t; exact hconst x t
      let U : Submodule ℂ (Fin n → ℂ) := LinearMap.ker (dotProductBilin ℂ ℂ ℓ)
      have hU : ∀ x, x ∈ U ↔ eval x (f i) = 0 := fun x => by rw [hfx, dotProduct_comm]; exact LinearMap.mem_ker
      rcases hW.irr U (fun w x hx => (hU _).mpr (by rw [hf.inv]; exact (hU x).mp hx)) with h2 | h2
      · refine hw1 (mat_ext fun x => sub_eq_zero.mp ?_)
        have h3 : mat w1 *ᵥ x - x ∈ U := by
          rw [hU, hfx, sub_dotProduct, ← hfx, ← hfx, hf.inv, sub_self]
        rwa [h2, Submodule.mem_bot] at h3
      · have h3 : (Pi.single s 1 : Fin n → ℂ) ∈ U := by rw [h2]; trivial
        rw [hU, hfx, single_dotProduct, one_mul] at h3
        exact hs h3
  -- the Euler field
  obtain ⟨a, ha⟩ := hθ.gen (fun s => X s) (fun w x => by funext s; simp [mulVec, dotProduct])
  have hex : ∃ j, ds j = 0 := by
    by_contra hcon; push Not at hcon
    have h1 : (fun t : ℂ => ∑ j, (eval (fun i => eval (t • v) (f i)) (a j) * t ^ ds j) • (fun s => eval v (θ j s))) = fun _ => v := by
      refine Continuous.ext_on (dense_compl_singleton (0 : ℂ)) ?_ continuous_const ?_
      · refine continuous_finsetSum _ fun j _ => ?_
        have e1 : Continuous fun t : ℂ => eval (fun i => eval (t • v) (f i)) (a j) :=
          (MvPolynomial.continuous_eval (a j)).comp (continuous_pi fun i => (MvPolynomial.continuous_eval (f i)).comp (continuous_id.smul continuous_const))
        exact (e1.mul (continuous_id.pow (ds j))).smul continuous_const
      · intro t ht
        have ht : t ≠ 0 := ht
        funext s
        have h2 := congrArg (eval (t • v)) (ha s)
        rw [eval_X, map_sum] at h2
        beta_reduce
        rw [Finset.sum_apply]
        refine mul_left_cancel₀ ht (Eq.trans ?_ h2.symm)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, eval_aeval, hom_eval (hθ.hom j s), Pi.smul_apply, smul_eq_mul, pow_succ]; ring
    have h3 := congrFun h1 0
    apply hv0; beta_reduce at h3
    rw [← h3]
    exact Finset.sum_eq_zero fun j _ => by rw [zero_pow (hcon j), mul_zero, zero_smul]
  obtain ⟨last, hlast⟩ := hex
  -- Schur
  have schur : ∀ j, ds j = 0 → ∃ l : ℂ, ∀ s, θ j s = C l * X s := by
    intro j hj
    let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun s t => eval 0 (pderiv t (θ j s))
    have hA : ∀ x, (fun s => eval x (θ j s)) = A *ᵥ x := by
      intro x; funext s
      have h1 : (θ j s).IsHomogeneous 1 := by have := hθ.hom j s; rwa [hj, zero_add] at this
      have h2 := euler_eval h1 x
      rw [Nat.cast_one, one_mul] at h2
      rw [← h2, mulVec, dotProduct_comm]; congr 1; funext t
      have h3 : (pderiv t (θ j s)).IsHomogeneous 0 := h1.pderiv
      have h4 := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp h3.totalDegree_le)
      change eval x (pderiv t (θ j s)) = eval 0 (pderiv t (θ j s))
      rw [h4, eval_C, eval_C]
    obtain ⟨l, hl⟩ := Module.End.exists_eigenvalue (A.mulVecLin : Module.End ℂ (Fin n → ℂ))
    refine ⟨l, fun s => ?_⟩
    rcases hW.irr (Module.End.eigenspace (A.mulVecLin : Module.End ℂ (Fin n → ℂ)) l) (fun w x hx => by
      rw [Module.End.mem_eigenspace_iff, mulVecLin_apply] at hx ⊢
      rw [← hA, hθ.equiv j w x, hA, hx, mulVec_smul]) with h1 | h1
    · exact absurd h1 hl
    · refine pext fun x => ?_
      have h2 : x ∈ Module.End.eigenspace (A.mulVecLin : Module.End ℂ (Fin n → ℂ)) l := by rw [h1]; trivial
      rw [Module.End.mem_eigenspace_iff, mulVecLin_apply, ← hA] at h2
      have := congrFun h2 s
      rw [map_mul, eval_C, eval_X]; exact this
  obtain ⟨l, hl⟩ := schur last hlast
  have hl0 : l ≠ 0 := by
    rintro rfl
    refine hT (det_eq_zero_of_column_eq_zero last fun s => ?_)
    change eval v (θ last s) = 0
    rw [hl]; simp
  have huniq : ∀ j, j ≠ last → ds j ≠ 0 := by
    intro j hj h0
    obtain ⟨m, hm⟩ := schur j h0
    refine hT (exists_mulVec_eq_zero_iff.mp ⟨l • Pi.single j 1 - m • Pi.single last 1, fun h1 => hl0 ?_, ?_⟩)
    · have := congrFun h1 j
      simpa [Pi.single_eq_of_ne hj] using this
    · rw [mulVec_sub, mulVec_smul, mulVec_smul, mulVec_single_one, mulVec_single_one]
      funext s
      change l * eval v (θ j s) - m * eval v (θ last s) = 0
      rw [hm, hl]; simp; ring
  refine ⟨{ ρ := ρ, c := c, p := f, d := d, q := fun j => if j = last then fun s => X s else θ j, last := last, h := h, hom := hf.hom,
            inv := fun w x j => hf.inv j w x, gen := fun p hp => hf.gen p hp, qhom := ?_, qinv := ?_, qgen := ?_, q_last := fun s => by rw [if_pos rfl],
            d_ge := hd2, d_last := by have := hds last; omega, d_lt := fun j hj => by have := hds j; have := huniq j hj; omega,
            v := v, cv := hcv, v_reg := hv }, rfl, rfl, fun w => rfl⟩
  · intro j s
    have h1 := hds j
    split_ifs with hj
    · subst hj; rw [show h + 1 - d j = 1 by omega]; exact isHomogeneous_X _ _
    · rw [show h + 1 - d j = ds j + 1 by omega]; exact hθ.hom j s
  · intro w x j
    split_ifs with hj
    · funext s; simp [mulVec, dotProduct]
    · exact hθ.equiv j w x
  · intro F hF
    obtain ⟨b, hb⟩ := hθ.gen F hF
    refine ⟨fun j => if j = last then C l * b j else b j, fun s => ?_⟩
    rw [hb]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = last
    · simp only [if_pos hj]; rw [hj, hl, map_mul, aeval_C, algebraMap_eq]; ring
    · simp only [if_neg hj]

/-- `w` is a complex reflection: `1 - w` has rank one -/
def IsRefl (w : W) : Prop := (1 - mat w).rank = 1

theorem cod_rank [Fintype W] {D : CDat (Fin n) W} (hR : ∀ w, D.R w = mat w) (w : W) : D.cod w = (1 - mat w).rank := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (1 - mat w).mulVecLin
  have h2 : LinearMap.ker (1 - mat w).mulVecLin = D.fixS w := by
    ext x; rw [Rp.mem_fixS, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero, Rp.act_apply, hR]; exact eq_comm
  rw [h2, finrank_fintype_fun_eq_card] at h1
  rw [Matrix.rank, Rp.cod]; omega

theorem rev_ofFn {G : Type} {k : ℕ} (f : Fin k → G) : (List.ofFn f).reverse = List.ofFn fun i => f (Fin.rev i) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_ofFn]
  congr 1; apply Fin.ext
  simp only [List.length_ofFn, Fin.val_rev]; omega

/-- **the count of Corollary 12**: the number of factorizations of `c` in `n` reflections is `n! h^n / |W|` -/
theorem factorization_count (hW : IsFinIrr W) {h : ℕ} (hD : IsDuality W h) {c : W} (hc : IsRegFor W c (Complex.exp (2 * Real.pi * Complex.I / h))) :
    Set.ncard {t : Fin n → W | (∀ i, IsRefl (t i)) ∧ (List.ofFn t).prod = c} * Nat.card W = n.factorial * h ^ n := by
  classical
  haveI := hW.finite
  haveI := Fintype.ofFinite W
  obtain ⟨D, hDh, hDc, hR⟩ := exists_datum hW hD hc
  have h1 := CDat.red_count (D := D) bgSplit
  rw [Fintype.card_fin, hDh] at h1
  rw [Nat.card_eq_fintype_card, ← h1]
  congr 1
  rw [cT, ← Finset.card_filter]
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun t _ => fun i => t (Fin.rev i)) ?_ ?_ ?_
  · rintro t ⟨h2, h3⟩
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => Or.inr ?_, ?_, ?_⟩)
    · rw [cod_rank hR]; exact h2 _
    · rw [sz]
      have : ∀ i : Fin n, (if t (Fin.rev i) = 1 then 0 else 1) = 1 := fun i => if_neg fun h4 => by
        have h5 := h2 (Fin.rev i)
        rw [h4, IsRefl] at h5
        have : (1 - mat (1 : W)) = 0 := sub_self _
        rw [this, Matrix.rank_zero] at h5; omega
      simp [this]
    · rw [Rp.rp, rev_ofFn, hDc, ← h3]; congr 2; funext i; rw [Fin.rev_rev]
  · intro t t' _ _ h2
    funext i; have := congrFun h2 (Fin.rev i); simpa using this
  · intro y hy
    obtain ⟨h2, h3, h4⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    refine ⟨fun i => y (Fin.rev i), ⟨fun i => ?_, ?_⟩, by funext i; simp⟩
    · rw [IsRefl, ← cod_rank hR]
      refine (h2 _).resolve_left fun h5 => ?_
      have h6 : sz y < n := by
        rw [sz]
        calc ∑ i, (if y i = 1 then 0 else 1) < ∑ _i : Fin n, 1 := Finset.sum_lt_sum (fun i _ => by split_ifs <;> omega) ⟨Fin.rev i, Finset.mem_univ _, by rw [if_pos h5]; omega⟩
          _ = n := by simp
      omega
    · rw [← rev_ofFn, ← hDc, ← h4]; rfl

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

open scoped ComplexOrder

namespace ComplexParking.Marks

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]

theorem pair {A : Finset X} {B : Finset Y} (hm : ∀ H : Subgroup G, Set.ncard {x | x ∈ A ∧ ∀ g ∈ H, g • x = x} = Set.ncard {y | y ∈ B ∧ ∀ g ∈ H, g • y = y})
    (hAn : A.Nonempty) : ∃ x0 ∈ A, ∃ y0 ∈ B, MulAction.stabilizer G x0 = MulAction.stabilizer G y0 := by
  classical
  have fin1 : ∀ H : Subgroup G, {x | x ∈ A ∧ ∀ g ∈ H, g • x = x}.Finite := fun H => A.finite_toSet.subset fun x hx => hx.1
  have fin2 : ∀ H : Subgroup G, {y | y ∈ B ∧ ∀ g ∈ H, g • y = y}.Finite := fun H => B.finite_toSet.subset fun x hx => hx.1
  let S : Finset (Subgroup G) := A.image (MulAction.stabilizer G) ∪ B.image (MulAction.stabilizer G)
  obtain ⟨a, ha⟩ := hAn
  obtain ⟨H, hH⟩ := S.exists_maximal ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)⟩
  rcases Finset.mem_union.mp hH.1 with h | h
  · obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp h
    have h1 : 0 < Set.ncard {x | x ∈ A ∧ ∀ g ∈ MulAction.stabilizer G x0, g • x = x} := (Set.ncard_pos (fin1 _)).mpr ⟨x0, hx0, fun g hg => hg⟩
    rw [hm, Set.ncard_pos (fin2 _)] at h1
    obtain ⟨y0, hy0, h2⟩ := h1
    have h3 : MulAction.stabilizer G x0 ≤ MulAction.stabilizer G y0 := fun g hg => h2 g hg
    exact ⟨x0, hx0, y0, hy0, le_antisymm h3 (hH.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy0)) h3)⟩
  · obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp h
    have h1 : 0 < Set.ncard {y | y ∈ B ∧ ∀ g ∈ MulAction.stabilizer G y0, g • y = y} := (Set.ncard_pos (fin2 _)).mpr ⟨y0, hy0, fun g hg => hg⟩
    rw [← hm, Set.ncard_pos (fin1 _)] at h1
    obtain ⟨x0, hx0, h2⟩ := h1
    have h3 : MulAction.stabilizer G y0 ≤ MulAction.stabilizer G x0 := fun g hg => h2 g hg
    exact ⟨x0, hx0, y0, hy0, le_antisymm (hH.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx0)) h3) h3⟩

/-- the map between two orbits with the same stabilizer -/
theorem orb [Nonempty Y] {x0 : X} {y0 : Y} (h : MulAction.stabilizer G x0 = MulAction.stabilizer G y0) : ∃ f : X → Y, ∀ g : G, f (g • x0) = g • y0 := by
  classical
  refine ⟨fun x => if hx : ∃ g : G, g • x0 = x then hx.choose • y0 else Classical.arbitrary Y, fun g => ?_⟩
  have hx : ∃ g' : G, g' • x0 = g • x0 := ⟨g, rfl⟩
  simp only [dif_pos hx]
  have h1 := hx.choose_spec
  have h2 : g⁻¹ * hx.choose ∈ MulAction.stabilizer G x0 := by rw [MulAction.mem_stabilizer_iff, mul_smul, h1, inv_smul_smul]
  rw [h, MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] at h2
  exact h2

/-- Burnside: equal marks give an equivariant bijection -/
theorem marks [Nonempty Y] (N : ℕ) : ∀ (A : Finset X) (B : Finset Y), A.card = N → (∀ g : G, ∀ x ∈ A, g • x ∈ A) → (∀ g : G, ∀ y ∈ B, g • y ∈ B) →
    (∀ H : Subgroup G, Set.ncard {x | x ∈ A ∧ ∀ g ∈ H, g • x = x} = Set.ncard {y | y ∈ B ∧ ∀ g ∈ H, g • y = y}) →
    ∃ f : X → Y, Set.BijOn f A B ∧ ∀ g : G, ∀ x ∈ A, f (g • x) = g • f x := by
  classical
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro A B hN hA hB hm
    have fin1 : ∀ (A : Finset X) (H : Subgroup G), {x | x ∈ A ∧ ∀ g ∈ H, g • x = x}.Finite := fun A H => A.finite_toSet.subset fun x hx => hx.1
    have fin2 : ∀ (B : Finset Y) (H : Subgroup G), {y | y ∈ B ∧ ∀ g ∈ H, g • y = y}.Finite := fun B H => B.finite_toSet.subset fun x hx => hx.1
    rcases A.eq_empty_or_nonempty with hAe | hAn
    · subst hAe
      have h1 := hm ⊥
      have e1 : {x : X | x ∈ (∅ : Finset X) ∧ ∀ g ∈ (⊥ : Subgroup G), g • x = x} = ∅ := by ext x; simp
      have e2 : {y | y ∈ B ∧ ∀ g ∈ (⊥ : Subgroup G), g • y = y} = (B : Set Y) := by ext x; simp [Subgroup.mem_bot]
      rw [e1, e2, Set.ncard_empty, Set.ncard_coe_finset] at h1
      have hBe : B = ∅ := Finset.card_eq_zero.mp h1.symm
      subst hBe
      exact ⟨fun _ => Classical.arbitrary Y, by simp, by simp⟩
    · obtain ⟨x0, hx0, y0, hy0, hst⟩ := pair hm hAn
      obtain ⟨f0, hf0⟩ := orb (G := G) hst
      obtain ⟨f1, hf1⟩ : ∃ f1 : Y → X, ∀ g : G, f1 (g • y0) = g • x0 := by haveI : Nonempty X := ⟨x0⟩; exact orb (G := G) hst.symm
      let A' := A.filter fun x => x ∉ MulAction.orbit G x0
      let B' := B.filter fun y => y ∉ MulAction.orbit G y0
      have orbA : ∀ x ∈ MulAction.orbit G x0, x ∈ A := by rintro _ ⟨g, rfl⟩; exact hA g x0 hx0
      have orbB : ∀ y ∈ MulAction.orbit G y0, y ∈ B := by rintro _ ⟨g, rfl⟩; exact hB g y0 hy0
      have hm' : ∀ H : Subgroup G, Set.ncard {x | x ∈ A' ∧ ∀ g ∈ H, g • x = x} = Set.ncard {y | y ∈ B' ∧ ∀ g ∈ H, g • y = y} := by
        intro H
        have eA : {x | x ∈ A ∧ ∀ g ∈ H, g • x = x} = {x | x ∈ A' ∧ ∀ g ∈ H, g • x = x} ∪ {x | x ∈ MulAction.orbit G x0 ∧ ∀ g ∈ H, g • x = x} := by
          ext x; constructor
          · rintro ⟨h1, h2⟩
            by_cases hx : x ∈ MulAction.orbit G x0
            · exact Or.inr ⟨hx, h2⟩
            · exact Or.inl ⟨Finset.mem_filter.mpr ⟨h1, hx⟩, h2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨(Finset.mem_filter.mp h1).1, h2⟩
            · exact ⟨orbA x h1, h2⟩
        have eB : {x | x ∈ B ∧ ∀ g ∈ H, g • x = x} = {x | x ∈ B' ∧ ∀ g ∈ H, g • x = x} ∪ {x | x ∈ MulAction.orbit G y0 ∧ ∀ g ∈ H, g • x = x} := by
          ext x; constructor
          · rintro ⟨h1, h2⟩
            by_cases hx : x ∈ MulAction.orbit G y0
            · exact Or.inr ⟨hx, h2⟩
            · exact Or.inl ⟨Finset.mem_filter.mpr ⟨h1, hx⟩, h2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨(Finset.mem_filter.mp h1).1, h2⟩
            · exact ⟨orbB x h1, h2⟩
        have dA : Disjoint {x | x ∈ A' ∧ ∀ g ∈ H, g • x = x} {x | x ∈ MulAction.orbit G x0 ∧ ∀ g ∈ H, g • x = x} :=
          Set.disjoint_left.mpr fun x h1 h2 => (Finset.mem_filter.mp h1.1).2 h2.1
        have dB : Disjoint {x | x ∈ B' ∧ ∀ g ∈ H, g • x = x} {x | x ∈ MulAction.orbit G y0 ∧ ∀ g ∈ H, g • x = x} :=
          Set.disjoint_left.mpr fun x h1 h2 => (Finset.mem_filter.mp h1.1).2 h2.1
        have h1 := hm H
        rw [eA, eB, Set.ncard_union_eq dA (fin1 A' H) ((fin1 A H).subset fun x hx => ⟨orbA x hx.1, hx.2⟩),
          Set.ncard_union_eq dB (fin2 B' H) ((fin2 B H).subset fun x hx => ⟨orbB x hx.1, hx.2⟩)] at h1
        have h2 : Set.ncard {x | x ∈ MulAction.orbit G x0 ∧ ∀ g ∈ H, g • x = x} = Set.ncard {x | x ∈ MulAction.orbit G y0 ∧ ∀ g ∈ H, g • x = x} := by
          refine Set.ncard_congr (fun x _ => f0 x) ?_ ?_ ?_
          · rintro _ ⟨⟨g, rfl⟩, h2⟩
            simp only [hf0]
            refine ⟨⟨g, rfl⟩, fun k hk => ?_⟩
            have h3 := congrArg f0 (h2 k hk)
            rwa [← mul_smul, hf0, hf0, mul_smul] at h3
          · rintro _ _ ⟨⟨g, rfl⟩, -⟩ ⟨⟨g', rfl⟩, -⟩ h3
            simp only [hf0] at h3
            have := congrArg f1 h3
            rwa [hf1, hf1] at this
          · rintro _ ⟨⟨g, rfl⟩, h2⟩
            refine ⟨g • x0, ⟨⟨g, rfl⟩, fun k hk => ?_⟩, hf0 g⟩
            have h3 := congrArg f1 (h2 k hk)
            simp only at h3
            rwa [← mul_smul, hf1, hf1, mul_smul] at h3
        omega
      have notin : ∀ (g : G) (x : X), x ∉ MulAction.orbit G x0 → g • x ∉ MulAction.orbit G x0 := fun g x h h' => by
        obtain ⟨k, hk⟩ := h'
        have hk : k • x0 = g • x := hk
        exact h ⟨g⁻¹ * k, by change (g⁻¹ * k) • x0 = x; rw [mul_smul, hk, inv_smul_smul]⟩
      have notin' : ∀ (g : G) (x : Y), x ∉ MulAction.orbit G y0 → g • x ∉ MulAction.orbit G y0 := fun g x h h' => by
        obtain ⟨k, hk⟩ := h'
        have hk : k • y0 = g • x := hk
        exact h ⟨g⁻¹ * k, by change (g⁻¹ * k) • y0 = x; rw [mul_smul, hk, inv_smul_smul]⟩
      have hlt : A'.card < N := by
        rw [← hN]; refine Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨x0, hx0, not_not.mpr (MulAction.mem_orbit_self x0)⟩)
      obtain ⟨f', hb, he⟩ := ih _ hlt A' B' rfl (fun g x hx => Finset.mem_filter.mpr ⟨hA g x (Finset.mem_filter.mp hx).1, notin g x (Finset.mem_filter.mp hx).2⟩)
        (fun g x hx => Finset.mem_filter.mpr ⟨hB g x (Finset.mem_filter.mp hx).1, notin' g x (Finset.mem_filter.mp hx).2⟩) hm'
      let f : X → Y := fun x => if x ∈ MulAction.orbit G x0 then f0 x else f' x
      have fo : ∀ g : G, f (g • x0) = g • y0 := fun g => by simp only [f]; rw [if_pos ⟨g, rfl⟩, hf0]
      have fn : ∀ x, x ∉ MulAction.orbit G x0 → f x = f' x := fun x hx => if_neg hx
      have mA' : ∀ {x}, x ∈ A → x ∉ MulAction.orbit G x0 → x ∈ (A' : Set X) := fun h h' => Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨h, h'⟩)
      refine ⟨f, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro x hx
        by_cases h : x ∈ MulAction.orbit G x0
        · obtain ⟨g, rfl⟩ := h
          change f (g • x0) ∈ _
          rw [fo]; exact Finset.mem_coe.mpr (hB g y0 hy0)
        · rw [fn x h]; exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp (hb.1 (mA' (Finset.mem_coe.mp hx) h)))).1
      · intro x hx x' hx' h
        have sep : ∀ x ∈ A, x ∉ MulAction.orbit G x0 → ∀ g : G, f x ≠ g • y0 := fun x hx hn g h2 => by
          rw [fn x hn] at h2
          exact (Finset.mem_filter.mp (Finset.mem_coe.mp (hb.1 (mA' hx hn)))).2 ⟨g, h2.symm⟩
        by_cases h1 : x ∈ MulAction.orbit G x0
        · obtain ⟨g, rfl⟩ := h1
          by_cases h2 : x' ∈ MulAction.orbit G x0
          · obtain ⟨g', rfl⟩ := h2
            change f (g • x0) = f (g' • x0) at h
            rw [fo, fo] at h
            have := congrArg f1 h; rw [hf1, hf1] at this; exact this
          · exfalso; change f (g • x0) = _ at h; rw [fo] at h; exact sep x' (Finset.mem_coe.mp hx') h2 g h.symm
        · by_cases h2 : x' ∈ MulAction.orbit G x0
          · obtain ⟨g', rfl⟩ := h2
            exfalso; change _ = f (g' • x0) at h; rw [fo] at h; exact sep x (Finset.mem_coe.mp hx) h1 g' h
          · rw [fn x h1, fn x' h2] at h
            exact hb.2.1 (mA' (Finset.mem_coe.mp hx) h1) (mA' (Finset.mem_coe.mp hx') h2) h
      · intro y hy
        by_cases h : y ∈ MulAction.orbit G y0
        · obtain ⟨g, rfl⟩ := h; exact ⟨g • x0, Finset.mem_coe.mpr (hA g x0 hx0), fo g⟩
        · obtain ⟨x, hx, hxy⟩ := hb.2.2 (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hy, h⟩) : y ∈ (B' : Set Y))
          have hx := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
          exact ⟨x, Finset.mem_coe.mpr hx.1, by rw [fn x hx.2, hxy]⟩
      · intro g x hx
        by_cases h : x ∈ MulAction.orbit G x0
        · obtain ⟨g', rfl⟩ := h
          change f (g • g' • x0) = g • f (g' • x0)
          rw [← mul_smul, fo, fo, mul_smul]
        · rw [fn x h, fn _ (notin g x h)]; exact he g x (Finset.mem_filter.mpr ⟨hx, h⟩)

end ComplexParking.Marks

namespace ComplexParking

open NCL NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

/-- the coset `u W_X`, `X` the fixed space of `x` -/
def cosetFix (u x : W) : Set W := {g | ∃ t : W, (∀ y : Fin n → ℂ, mat x *ᵥ y = y → mat t *ᵥ y = y) ∧ g = u * t}

/-- the `k`-noncrossing parking functions: a coset `u W_X`, `X = Fix(v_0)`, and a factorization `c = v_0 v_1 ... v_k` with
`rank(1 - v_0) + ... + rank(1 - v_k) = n` -/
def RPark (c : W) (k : ℕ) : Set (Set W × (Fin (k + 1) → W)) :=
  {a | (∃ u, a.1 = cosetFix u (a.2 0)) ∧ (List.ofFn a.2).prod = c ∧ ∑ i, (1 - mat (a.2 i)).rank = n}

/-- the generator of the cyclic group: `(C; v_0, ..., v_k) ↦ (C v_0 ... v_(k-1) c⁻¹; b v_0 b⁻¹, b, v_1, ..., v_(k-1))`, `b = c v_k c⁻¹` -/
def Rgen (c : W) {m : ℕ} (a : Set W × (Fin (m + 2) → W)) : Set W × (Fin (m + 2) → W) :=
  ({g | ∃ t ∈ a.1, g = t * ((List.ofFn (Fin.init a.2)).prod * c⁻¹)},
    Fin.cons (c * a.2 (Fin.last _) * c⁻¹ * a.2 0 * (c * a.2 (Fin.last _) * c⁻¹)⁻¹)
      (Fin.cons (c * a.2 (Fin.last _) * c⁻¹) (fun i : Fin m => a.2 i.succ.castSucc)))

/-- the action of `W` on the coset -/
def Ract (w : W) {k : ℕ} (a : Set W × (Fin k → W)) : Set W × (Fin k → W) := ({g | ∃ t ∈ a.1, g = w * t}, a.2)

/-- the points with `θ(x) = x` -/
def VT (θ : Fin n → MvPolynomial (Fin n) ℂ) : Set (Fin n → ℂ) := {x | ∀ i, eval x (θ i) = x i}

/-- a homogeneous `W`-map of degree `D` with the only zero 0 and simple fixed points -/
structure IsGoodMap (W : Subgroup (GL (Fin n) ℂ)) (D : ℕ) (θ : Fin n → MvPolynomial (Fin n) ℂ) : Prop where
  hom : ∀ i, (θ i).IsHomogeneous D
  zero : ∀ x, (∀ i, eval x (θ i) = 0) → x = 0
  equiv : IsEquiv W θ
  simple : ∀ x ∈ VT θ, (Matrix.of fun i j => eval x (pderiv j (θ i - X i))).det ≠ 0

/-- the root of unity `exp(2 pi i / (k h))` -/
noncomputable def om (k h : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((k : ℂ) * h))

section dictionary

variable (c : W) {m : ℕ}

open Rp (rp)

theorem prod_inv' {G : Type} [Group G] {M : ℕ} (y : Fin M → G) : (List.ofFn fun i => (y i)⁻¹).prod = (rp y)⁻¹ := by
  rw [rp, List.prod_inv_reverse, List.map_reverse, List.reverse_reverse, List.map_ofFn]; rfl

theorem mat_inv_fix (x : W) (v : Fin n → ℂ) : mat x⁻¹ *ᵥ v = v ↔ mat x *ᵥ v = v := by
  have h1 : mat x⁻¹ * mat x = 1 := by
    change ((((x⁻¹ : W) : GL (Fin n) ℂ) * (x : GL (Fin n) ℂ) : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = 1
    rw [← Subgroup.coe_mul, inv_mul_cancel]; rfl
  have h2 : mat x * mat x⁻¹ = 1 := by
    change (((x : GL (Fin n) ℂ) * ((x⁻¹ : W) : GL (Fin n) ℂ) : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = 1
    rw [← Subgroup.coe_mul, mul_inv_cancel]; rfl
  constructor
  · intro h; have := congrArg (mat x *ᵥ ·) h; simp only [mulVec_mulVec, h2, one_mulVec] at this; exact this.symm
  · intro h; have := congrArg (mat x⁻¹ *ᵥ ·) h; simp only [mulVec_mulVec, h1, one_mulVec] at this; exact this.symm

theorem cosetFix_inv (u x : W) : cosetFix u x⁻¹ = cosetFix u x := by
  unfold cosetFix; ext g; simp only [Set.mem_setOf_eq, mat_inv_fix]

/-- `(C; y) ↦ (C; x⁻¹, y_0⁻¹, ..., y_(M-1)⁻¹)`, `x = (y_(M-1) ... y_0)⁻¹ c` -/
def dict (a : Set W × (Fin (m + 1) → W)) : Set W × (Fin (m + 2) → W) := (a.1, Fin.cons ((rp a.2)⁻¹ * c)⁻¹ (fun i => (a.2 i)⁻¹))

/-- the rotation -/
def rot (a : Set W × (Fin (m + 1) → W)) : Set W × (Fin (m + 1) → W) := ({g | ∃ t ∈ a.1, g = t * (a.2 0)⁻¹}, (Fin.snoc (Fin.tail a.2) (c * a.2 0 * c⁻¹) : Fin (m + 1) → W))

theorem rp_snoc {G : Type} [Group G] {M : ℕ} (y : Fin M → G) (z : G) : rp (Fin.snoc y z : Fin (M + 1) → G) = z * rp y := by
  rw [rp, rp, List.ofFn_succ', List.concat_eq_append, List.reverse_append]; simp

theorem rot_x (a : Set W × (Fin (m + 1) → W)) : (rp (rot c a).2)⁻¹ * c = a.2 0 * ((rp a.2)⁻¹ * c) * (a.2 0)⁻¹ := by
  have h1 : rp a.2 = rp (Fin.tail a.2) * a.2 0 := by
    conv_lhs => rw [← Fin.cons_self_tail a.2]
    simp [rp, List.ofFn_succ]; rfl
  rw [rot, rp_snoc, h1]; group

theorem dict_rot (a : Set W × (Fin (m + 1) → W)) : Rgen c⁻¹ (dict c (rot c a)) = dict c a := by
  have hlast : (dict c (rot c a)).2 (Fin.last (m + 1)) = (c * a.2 0 * c⁻¹)⁻¹ := by
    simp only [dict, ← Fin.succ_last, Fin.cons_succ, rot, Fin.snoc_last]
  have hb : c⁻¹ * (c * a.2 0 * c⁻¹)⁻¹ * c⁻¹⁻¹ = (a.2 0)⁻¹ := by group
  have h0 : (dict c (rot c a)).2 0 = a.2 0 * ((rp a.2)⁻¹ * c)⁻¹ * (a.2 0)⁻¹ := by
    simp only [dict, Fin.cons_zero]; rw [rot_x]; group
  have hprod : (List.ofFn (Fin.init (dict c (rot c a)).2)).prod * c⁻¹⁻¹ = a.2 0 := by
    have h1 : (List.ofFn (dict c (rot c a)).2).prod = c⁻¹ := by
      rw [dict, List.ofFn_succ, List.prod_cons]; simp only [Fin.cons_zero, Fin.cons_succ]; rw [prod_inv']; group
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton, hlast] at h1
    have h2 : (List.ofFn (Fin.init (dict c (rot c a)).2)).prod * (c * a.2 0 * c⁻¹)⁻¹ = c⁻¹ := h1
    rw [mul_inv_eq_iff_eq_mul] at h2
    rw [h2]; group
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp only [Rgen]
    rw [hprod]
    ext g; constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; simpa [dict] using ht
    · intro hg; exact ⟨g * (a.2 0)⁻¹, ⟨g, hg, rfl⟩, by group⟩
  · simp only [Rgen]
    rw [hlast, hb, h0]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero]; simp only [dict, Fin.cons_zero]; group
    · rw [Fin.cons_succ]; simp only [dict, Fin.cons_succ]
      refine Fin.cases ?_ (fun l => ?_) j
      · rw [Fin.cons_zero]
      · rw [Fin.cons_succ]
        rw [← Fin.succ_castSucc, Fin.cons_succ]
        simp only [rot, Fin.snoc_castSucc, Fin.tail]

end dictionary

section datum

variable [Fintype W] {D : CDat (Fin n) W} (hR : ∀ w, D.R w = mat w)

include hR

theorem act_mat (w : W) (x : Fin n → ℂ) : D.act w x = mat w *ᵥ x := by rw [Rp.act_apply, hR]

theorem coset_eq (u x : W) : {g | ∃ t, D.fixS x ≤ D.fixS t ∧ g = u * t} = cosetFix u x := by
  ext g; unfold cosetFix
  simp only [Set.mem_setOf_eq, SetLike.le_def, Rp.mem_fixS, act_mat hR]

theorem dict_bij {m : ℕ} : Set.BijOn (dict D.c) (D.PkD (m + 1)) (RPark D.c⁻¹ (m + 1)) := by
  have hci : ∀ g : W, (1 - mat g⁻¹).rank = (1 - mat g).rank := fun g => by rw [← cod_rank hR, ← cod_rank hR, D.cod_inv]
  refine ⟨?_, ?_, ?_⟩
  · rintro a ⟨⟨u, hu⟩, hl⟩
    refine ⟨⟨u, by simp only [dict, Fin.cons_zero]; rw [cosetFix_inv, ← coset_eq hR]; exact hu⟩, ?_, ?_⟩
    · rw [dict, List.ofFn_succ, List.prod_cons]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [prod_inv']; group
    · rw [Fin.sum_univ_succ]
      simp only [dict, Fin.cons_zero, Fin.cons_succ, hci]
      unfold Rp.Len at hl
      simp only [cod_rank hR, Fintype.card_fin] at hl
      exact hl
  · rintro ⟨A, y⟩ _ ⟨A', y'⟩ _ h
    simp only [dict, Prod.mk.injEq] at h
    refine Prod.ext h.1 (funext fun i => ?_)
    have := congrFun h.2 i.succ
    simp only [Fin.cons_succ] at this
    exact _root_.inv_injective this
  · rintro ⟨A, v⟩ ⟨⟨u, hu⟩, hp, hl⟩
    simp only at hu hp hl
    have hx : ((Rp.rp fun i : Fin (m + 1) => (v i.succ)⁻¹)⁻¹ * D.c) = (v 0)⁻¹ := by
      rw [← prod_inv']
      simp only [inv_inv]
      rw [List.ofFn_succ, List.prod_cons] at hp
      rw [eq_inv_iff_mul_eq_one, ← inv_inv D.c, ← hp]; group
    refine ⟨(A, fun i => (v i.succ)⁻¹), ⟨⟨u, ?_⟩, ?_⟩, ?_⟩
    · simp only; rw [hx, coset_eq hR, cosetFix_inv]; exact hu
    · unfold Rp.Len; simp only
      rw [hx, Fintype.card_fin]
      simp only [cod_rank hR, hci]
      rw [Fin.sum_univ_succ] at hl; exact hl
    · refine Prod.ext rfl (funext fun i => ?_)
      simp only [dict]; rw [hx]
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Fin.cons_zero, inv_inv]
      · rw [Fin.cons_succ, inv_inv]

end datum

/-- the derivative condition in the form of a kernel vector -/
theorem simple_of {θ : Fin n → MvPolynomial (Fin n) ℂ} {x : Fin n → ℂ} (h : ∀ x' : Fin n → ℂ, (∀ t, ∑ j, eval x (pderiv j (θ t)) * x' j = x' t) → x' = 0) :
    (Matrix.of fun i j => eval x (pderiv j (θ i - X i))).det ≠ 0 := by
  intro h0
  obtain ⟨x', hx', h9⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  refine hx' (h x' fun t => ?_)
  have h10 := congrFun h9 t
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, map_sub, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply, sub_eq_zero] at h10
  rw [h10, Finset.sum_eq_single t]
  · simp
  · intro j _ hj; rw [pderiv_X_of_ne (Ne.symm hj)]; simp
  · simp

theorem of_simple {θ : Fin n → MvPolynomial (Fin n) ℂ} {x : Fin n → ℂ} (h : (Matrix.of fun i j => eval x (pderiv j (θ i - X i))).det ≠ 0)
    (x' : Fin n → ℂ) (h1 : ∀ t, ∑ j, eval x (pderiv j (θ t)) * x' j = x' t) : x' = 0 := by
  by_contra hne
  refine h (Matrix.exists_mulVec_eq_zero_iff.mp ⟨x', hne, funext fun t => ?_⟩)
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, map_sub, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply]
  rw [h1, Finset.sum_eq_single t]
  · simp
  · intro j _ hj; rw [pderiv_X_of_ne (Ne.symm hj)]; simp
  · simp

theorem reg_inv {c : W} {ζ : ℂ} (hζ : ζ ≠ 0) (h : IsRegFor W c ζ) : IsRegFor W c⁻¹ ζ⁻¹ := by
  obtain ⟨v, h1, h2⟩ := h
  refine ⟨v, h1, ?_⟩
  have h3 : mat c⁻¹ * mat c = 1 := by
    change ((((c⁻¹ : W) : GL (Fin n) ℂ) * (c : GL (Fin n) ℂ) : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = 1
    rw [← Subgroup.coe_mul, inv_mul_cancel]; rfl
  have h4 := congrArg (mat c⁻¹ *ᵥ ·) h2
  simp only [mulVec_mulVec, h3, one_mulVec, mulVec_smul] at h4
  rw [← smul_right_injective _ hζ |>.eq_iff]
  simp only [smul_smul, mul_inv_cancel₀ hζ, one_smul]; exact h4.symm

/-- **Theorem B (1)**, `k = m + 1`, `ω = exp(2 pi i/(k h))`, `c` with a regular eigenvector for `ω^(-k)` -/
theorem parking (hW : IsFinIrr W) {h : ℕ} (hD : IsDuality W h) {c : W} (hc : IsRegFor W c (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹) (m : ℕ) :
    ∃ θ : Fin n → MvPolynomial (Fin n) ℂ, IsGoodMap W ((m + 1) * h + 1) θ ∧ (VT θ).ncard = ((m + 1) * h + 1) ^ n ∧
      ∃ Φ : (Fin n → ℂ) → Set W × (Fin (m + 2) → W), Set.BijOn Φ (VT θ) (RPark c (m + 1)) ∧
        (∀ w : W, ∀ x ∈ VT θ, mat w *ᵥ x ∈ VT θ ∧ Φ (mat w *ᵥ x) = Ract w (Φ x)) ∧
        (∀ x ∈ VT θ, om (m + 1) h • x ∈ VT θ ∧ Φ (om (m + 1) h • x) = Rgen c (Φ x)) := by
  classical
  haveI := hW.finite
  haveI := Fintype.ofFinite W
  have hc' := reg_inv (inv_ne_zero (Complex.exp_ne_zero _)) hc
  rw [inv_inv] at hc'
  obtain ⟨D, hDh, hDc, hR⟩ := exists_datum hW hD hc'
  have hM : 1 ≤ m + 1 := by omega
  have hth : om (m + 1) h = D.th (m + 1) := by rw [om, CDat.th, hDh]
  have hV : ∀ x, x ∈ VT (D.Tp (m + 1)) ↔ D.Rts (m + 1) (D.P x) := by
    intro x
    exact ⟨fun hx => D.Rts_of_Th (funext hx), fun hx i => congrFun (D.Th_of_Rts hx) i⟩
  have hdc : D.c⁻¹ = c := by rw [hDc, inv_inv]
  -- the points
  choose! ψ hψ using fun (a : Set W × (Fin (m + 1) → W)) (ha : a ∈ D.PkD (m + 1)) => CDat.R1 bgSplit hM ha
  have hψu : ∀ a ∈ D.PkD (m + 1), ∀ v, D.Rel hM a v → ψ a = v := fun a ha v hv => CDat.R2 hM ha (hψ a ha) hv
  have hψb : Set.BijOn ψ (D.PkD (m + 1)) (VT (D.Tp (m + 1))) := by
    refine ⟨fun a ha => (hV _).mpr (CDat.R6 hM (hψ a ha)), fun a ha a' ha' h1 => CDat.R5 hM ha ha' (hψ a ha) (h1 ▸ hψ a' ha'), fun x hx => ?_⟩
    obtain ⟨a, ha, h1⟩ := CDat.R7 hM ((hV x).mp hx)
    exact ⟨a, ha, hψu a ha _ h1⟩
  let φ := Function.invFunOn ψ (D.PkD (m + 1))
  have hφ : ∀ a ∈ D.PkD (m + 1), φ (ψ a) = a := fun a ha => hψb.2.1.leftInvOn_invFunOn ha
  have hφb : Set.BijOn φ (VT (D.Tp (m + 1))) (D.PkD (m + 1)) := by
    refine ⟨fun x hx => ?_, fun x hx y hy h1 => ?_, fun a ha => ⟨ψ a, hψb.1 ha, hφ a ha⟩⟩
    · obtain ⟨a, ha, rfl⟩ := hψb.2.2 hx; rw [hφ a ha]; exact ha
    · obtain ⟨a, ha, rfl⟩ := hψb.2.2 hx
      obtain ⟨b, hb, rfl⟩ := hψb.2.2 hy
      rw [hφ a ha, hφ b hb] at h1; rw [h1]
  have hdict := dict_bij (D := D) hR (m := m)
  rw [hdc] at hdict
  have act_mem : ∀ (w : W), ∀ a ∈ D.PkD (m + 1), Ract w a ∈ D.PkD (m + 1) := by
    rintro w a ⟨⟨u, hu⟩, hl⟩
    refine ⟨⟨w * u, ?_⟩, hl⟩
    ext g; simp only [Ract, Set.mem_setOf_eq, hu]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, by group⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨u * t, ⟨t, ht, rfl⟩, by group⟩
  have rot_mem : ∀ a ∈ D.PkD (m + 1), rot D.c a ∈ D.PkD (m + 1) := by
    rintro a ha
    have h1 := CDat.R4 hM (hψ a ha)
    obtain ⟨z, g, hg, hz, -⟩ := h1
    have hl := (CDat.B_fix hM hz).2.2.2
    obtain ⟨⟨u, hu⟩, -⟩ := ha
    refine ⟨⟨u * (a.2 0)⁻¹, ?_⟩, hl⟩
    rw [rot_x]
    ext g; simp only [rot, Set.mem_setOf_eq, hu]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨a.2 0 * t * (a.2 0)⁻¹, fun x hx => ?_, by group⟩
      rw [Rp.fixS_conj] at hx ⊢; exact ht hx
    · rintro ⟨t, ht, rfl⟩
      refine ⟨u * ((a.2 0)⁻¹ * t * a.2 0), ⟨_, fun x hx => ?_, rfl⟩, by group⟩
      have h2 : D.act (a.2 0) x ∈ D.fixS (a.2 0 * ((Rp.rp a.2)⁻¹ * D.c) * (a.2 0)⁻¹) := by
        rw [Rp.fixS_conj, Rp.act_inv_act]; exact hx
      have h3 := ht h2
      have h4 := (Rp.fixS_conj (D := D.toRp) (a.2 0)⁻¹ t x)
      rw [inv_inv] at h4; exact h4.mpr h3
  have hω0 : om (m + 1) h ≠ 0 := Complex.exp_ne_zero _
  have hω1 : om (m + 1) h ^ ((m + 1) * h + 1) = om (m + 1) h := by
    have h0 : (((m + 1 : ℕ) : ℂ) * h) ≠ 0 := mul_ne_zero (by exact_mod_cast (by omega : m + 1 ≠ 0)) (by rw [← hDh]; exact_mod_cast D.h_pos.ne')
    have h9 : om (m + 1) h ^ ((m + 1) * h) = 1 := by
      rw [om, ← Complex.exp_nat_mul]
      have e : (((m + 1) * h : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (((m + 1 : ℕ) : ℂ) * h)) = 2 * Real.pi * Complex.I := by
        rw [Nat.cast_mul, mul_div_cancel₀ _ h0]
      rw [e, Complex.exp_two_pi_mul_I]
    rw [pow_succ, h9, one_mul]
  refine ⟨D.Tp (m + 1), ⟨fun i => hDh ▸ D.Tp_hom (m + 1) i, fun x hx => D.Th_zero _ x (funext hx), ?_, ?_⟩, ?_, fun x => dict D.c (φ x), hdict.comp hφb, ?_, ?_⟩
  · intro w x
    have h1 := D.Th_act (m + 1) w x
    rw [act_mat hR, act_mat hR] at h1; exact h1
  · intro x hx; exact simple_of fun x' h1 => CDat.Th_simple bgSplit (m + 1) hM x (funext hx) x' h1
  · have h1 := CDat.FF_ncard (D := D) bgSplit hM
    rw [hDh, Fintype.card_fin] at h1
    rw [← h1]; congr 1; ext x; exact hV x
  · intro w x hx
    obtain ⟨a, ha, rfl⟩ := hψb.2.2 hx
    have h1 : ψ (Ract w a) = mat w *ᵥ ψ a := by
      rw [← act_mat hR]; exact hψu _ (act_mem w a ha) _ (CDat.R3 hM w (hψ a ha))
    rw [← h1]
    refine ⟨hψb.1 (act_mem w a ha), ?_⟩
    simp only [hφ _ (act_mem w a ha), hφ a ha]; rfl
  · intro x hx
    have hy : om (m + 1) h • x ∈ VT (D.Tp (m + 1)) := by
      intro i
      have h11 := hom_eval (D.Tp_hom (m + 1) i) (om (m + 1) h) x
      rw [h11, hDh, hω1, hx i]; rfl
    refine ⟨hy, ?_⟩
    obtain ⟨a, ha, hax⟩ := hψb.2.2 hy
    have h12 : x = ψ (rot D.c a) := by
      have h13 := hψu _ (rot_mem a ha) _ (CDat.R4 hM (hψ a ha))
      rw [h13, ← hth, hax, inv_smul_smul₀ hω0]
    simp only [← hax, hφ a ha]
    rw [h12, hφ _ (rot_mem a ha)]
    have := dict_rot D.c a
    rw [hdc] at this; exact this.symm

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

open scoped ComplexOrder

namespace ComplexParking

open NCL NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

theorem mat_mul (w u : W) : mat (w * u) = mat w * mat u := by
  change (((w * u : W) : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = _
  rw [Subgroup.coe_mul]; rfl

theorem mat_one : mat (1 : W) = 1 := rfl

/-- `W × ℤ` acts on `V`: `W` by its matrices, the generator of `ℤ` by the scalar `ω` -/
noncomputable def gact (ω : ℂ) (hω : ω ≠ 0) : MulAction (W × Multiplicative ℤ) (Fin n → ℂ) where
  smul g x := ω ^ (Multiplicative.toAdd g.2) • (mat g.1 *ᵥ x)
  one_smul x := by
    change ω ^ (Multiplicative.toAdd (1 : Multiplicative ℤ)) • (mat (1 : W) *ᵥ x) = x
    rw [mat_one, one_mulVec, toAdd_one, zpow_zero, one_smul]
  mul_smul g g' x := by
    change ω ^ (Multiplicative.toAdd (g.2 * g'.2)) • (mat (g.1 * g'.1) *ᵥ x) = ω ^ (Multiplicative.toAdd g.2) • (mat g.1 *ᵥ (ω ^ (Multiplicative.toAdd g'.2) • (mat g'.1 *ᵥ x)))
    rw [toAdd_mul, zpow_add₀ hω, mat_mul, mulVec_smul, smul_smul, mulVec_mulVec]

theorem om_ne (k h : ℕ) : om k h ≠ 0 := Complex.exp_ne_zero _

theorem om_pow {k h : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h) : om k h ^ (k * h + 1) = om k h := by
  have h0 : ((k : ℂ) * h) ≠ 0 := mul_ne_zero (by exact_mod_cast (by omega : k ≠ 0)) (by exact_mod_cast (by omega : h ≠ 0))
  have h9 : om k h ^ (k * h) = 1 := by
    rw [om, ← Complex.exp_nat_mul]
    have e : ((k * h : ℕ) : ℂ) * (2 * Real.pi * Complex.I / ((k : ℂ) * h)) = 2 * Real.pi * Complex.I := by
      rw [Nat.cast_mul, mul_div_cancel₀ _ h0]
    rw [e, Complex.exp_two_pi_mul_I]
  rw [pow_succ, h9, one_mul]

/-- a good map commutes with the action -/
theorem good_equiv {k h : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h) {θ : Fin n → MvPolynomial (Fin n) ℂ} (hθ : IsGoodMap W (k * h + 1) θ) (w : W) (j : ℤ) (x : Fin n → ℂ) :
    (fun s => eval (om k h ^ j • (mat w *ᵥ x)) (θ s)) = om k h ^ j • (mat w *ᵥ fun s => eval x (θ s)) := by
  funext s
  rw [hom_eval (hθ.hom s), Pi.smul_apply, smul_eq_mul]
  have h1 : (om k h ^ j) ^ (k * h + 1) = om k h ^ j := by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, om_pow hk hh]
  rw [h1]; congr 1
  exact congrFun (hθ.equiv w x) s

/-- the fixed space of a set of pairs -/
def Efix (S : Set (W × ℤ)) (ω : ℂ) : Submodule ℂ (Fin n → ℂ) where
  carrier := {x | ∀ g ∈ S, ω ^ g.2 • (mat g.1 *ᵥ x) = x}
  add_mem' := fun ha hb g hg => by rw [mulVec_add, smul_add, ha g hg, hb g hg]
  zero_mem' := fun g _ => by rw [mulVec_zero, smul_zero]
  smul_mem' := fun c x hx g hg => by rw [mulVec_smul, smul_comm, hx g hg]

/-- the count for each good map on each fixed space -/
theorem good_count {k h : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h) {θ : Fin n → MvPolynomial (Fin n) ℂ} (hθ : IsGoodMap W (k * h + 1) θ) (S : Set (W × ℤ)) :
    Set.ncard {x | x ∈ VT θ ∧ ∀ g ∈ S, om k h ^ g.2 • (mat g.1 *ᵥ x) = x} = (k * h + 1) ^ finrank ℂ (Efix S (om k h)) := by
  have h1 := NCBez.bez_sub θ (k * h + 1) (by have := Nat.mul_le_mul hk hh; omega) hθ.hom hθ.zero (fun x hx x' h1 => of_simple (hθ.simple x hx) x' h1)
    (Efix S (om k h)) (fun x hx g hg => by rw [← good_equiv hk hh hθ, hx g hg])
  rw [← h1]; congr 1; ext x; exact and_comm

/-- two good maps have isomorphic sets of fixed points -/
theorem good_iso {k h : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h) {θ θ' : Fin n → MvPolynomial (Fin n) ℂ} (hθ : IsGoodMap W (k * h + 1) θ) (hθ' : IsGoodMap W (k * h + 1) θ') :
    ∃ f : (Fin n → ℂ) → (Fin n → ℂ), Set.BijOn f (VT θ) (VT θ') ∧ (∀ w : W, ∀ x ∈ VT θ, f (mat w *ᵥ x) = mat w *ᵥ f x) ∧ (∀ x ∈ VT θ, f (om k h • x) = om k h • f x) := by
  classical
  letI := gact (W := W) (om k h) (om_ne k h)
  have sm : ∀ (g : W × Multiplicative ℤ) (x : Fin n → ℂ), g • x = om k h ^ (Multiplicative.toAdd g.2) • (mat g.1 *ᵥ x) := fun _ _ => rfl
  have fin : ∀ {θ : Fin n → MvPolynomial (Fin n) ℂ}, IsGoodMap W (k * h + 1) θ → (VT θ).Finite := fun {θ} hθ => by
    refine Set.finite_of_ncard_ne_zero ?_
    have h1 := good_count hk hh hθ ∅
    have e : {x | x ∈ VT θ ∧ ∀ g ∈ (∅ : Set (W × ℤ)), om k h ^ g.2 • (mat g.1 *ᵥ x) = x} = VT θ := by ext x; simp
    rw [e] at h1; rw [h1]; positivity
  have stab : ∀ {θ : Fin n → MvPolynomial (Fin n) ℂ}, IsGoodMap W (k * h + 1) θ → ∀ (g : W × Multiplicative ℤ), ∀ x ∈ VT θ, g • x ∈ VT θ := fun {θ} hθ g x hx i => by
    rw [sm]
    refine (congrFun (good_equiv hk hh hθ g.1 (Multiplicative.toAdd g.2) x) i).trans ?_
    rw [show (fun s => eval x (θ s)) = x from funext hx]
  have mk : ∀ {θ : Fin n → MvPolynomial (Fin n) ℂ} (hθ : IsGoodMap W (k * h + 1) θ) (H : Subgroup (W × Multiplicative ℤ)),
      Set.ncard {x | x ∈ (fin hθ).toFinset ∧ ∀ g ∈ H, g • x = x} = (k * h + 1) ^ finrank ℂ (Efix {g : W × ℤ | (g.1, Multiplicative.ofAdd g.2) ∈ H} (om k h)) := fun {θ} hθ H => by
    rw [← good_count hk hh hθ]; congr 1; ext x
    simp only [Set.mem_setOf_eq, Set.Finite.mem_toFinset]
    refine and_congr_right fun _ => ⟨fun h1 g hg => h1 _ hg, fun h1 g hg => h1 (g.1, Multiplicative.toAdd g.2) hg⟩
  obtain ⟨f, h1, h2⟩ := Marks.marks (G := W × Multiplicative ℤ) _ (fin hθ).toFinset (fin hθ').toFinset rfl
    (fun g x hx => (fin hθ).mem_toFinset.mpr (stab hθ g x ((fin hθ).mem_toFinset.mp hx)))
    (fun g x hx => (fin hθ').mem_toFinset.mpr (stab hθ' g x ((fin hθ').mem_toFinset.mp hx))) (fun H => by rw [mk hθ, mk hθ'])
  rw [Set.Finite.coe_toFinset, Set.Finite.coe_toFinset] at h1
  refine ⟨f, h1, fun w x hx => ?_, fun x hx => ?_⟩
  · have := h2 (w, 1) x ((fin hθ).mem_toFinset.mpr hx)
    simpa [sm] using this
  · have := h2 (1, Multiplicative.ofAdd 1) x ((fin hθ).mem_toFinset.mpr hx)
    rw [sm, sm, mat_one] at this
    simpa using this

/-- **Theorem B (2)**: the same for every good map -/
theorem parking_all (hW : IsFinIrr W) {h : ℕ} (hh : 1 ≤ h) (hD : IsDuality W h) {c : W} (hc : IsRegFor W c (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹) (m : ℕ)
    {θ' : Fin n → MvPolynomial (Fin n) ℂ} (hθ' : IsGoodMap W ((m + 1) * h + 1) θ') :
    ∃ Φ : (Fin n → ℂ) → Set W × (Fin (m + 2) → W), Set.BijOn Φ (VT θ') (RPark c (m + 1)) ∧
        (∀ w : W, ∀ x ∈ VT θ', mat w *ᵥ x ∈ VT θ' ∧ Φ (mat w *ᵥ x) = Ract w (Φ x)) ∧
        (∀ x ∈ VT θ', om (m + 1) h • x ∈ VT θ' ∧ Φ (om (m + 1) h • x) = Rgen c (Φ x)) := by
  obtain ⟨θ, hθ, -, Φ, h1, h2, h3⟩ := parking hW hD hc m
  have hk : 1 ≤ m + 1 := by omega
  obtain ⟨f, f1, f2, f3⟩ := good_iso hk hh hθ' hθ
  refine ⟨fun x => Φ (f x), h1.comp f1, fun w x hx => ⟨?_, ?_⟩, fun x hx => ⟨?_, ?_⟩⟩
  · intro i
    have := congrFun (good_equiv hk hh hθ' w 0 x) i
    simp only [zpow_zero, one_smul] at this
    rw [this, show (fun s => eval x (θ' s)) = x from funext hx]
  · simp only [f2 w x hx]; exact (h2 w _ (f1.1 hx)).2
  · intro i
    have := congrFun (good_equiv hk hh hθ' 1 1 x) i
    simp only [zpow_one, mat_one, one_mulVec] at this
    rw [this, show (fun s => eval x (θ' s)) = x from funext hx]
  · simp only [f3 x hx]; exact (h3 _ (f1.1 hx)).2

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder

namespace NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace CDat

open Rp

variable {W : Type} [Group W] [Fintype W] (D : CDat σ W)

/-! ### lifts over subsets of a normed space -/
def LiftOn {E : Type} [TopologicalSpace E] (Ω : Set E) (q f : E → σ → ℂ) : Prop := ContinuousOn f Ω ∧ ∀ u ∈ Ω, D.P (f u) = q u

theorem exists_liftE {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set E} (hc : Convex ℝ Ω) (ho : IsOpen Ω) {q : E → σ → ℂ} (hq : ContinuousOn q Ω)
    (hQ : ∀ u ∈ Ω, q u ∈ D.Q) {u0 : E} (hu : u0 ∈ Ω) {x0 : σ → ℂ} (hx : D.P x0 = q u0) :
    ∃ f, D.LiftOn Ω q f ∧ f u0 = x0 := by
  haveI : ContractibleSpace Ω := hc.contractibleSpace ⟨u0, hu⟩
  haveI : LocallyPathConnectedSpace Ω := ho.locallyPathConnectedSpace
  have cov := D.covering.isCoveringMap_restrictPreimage
  let q' : C(Ω, D.Q) := ⟨fun u => ⟨q u, hQ u u.2⟩, (hq.restrict).subtype_mk _⟩
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts q' ⟨u0, hu⟩ ⟨x0, by rw [Set.mem_preimage, hx]; exact hQ u0 hu⟩ (Subtype.ext hx)
  classical
  refine ⟨fun u => if h : u ∈ Ω then (F ⟨u, h⟩).1 else 0, ⟨?_, ?_⟩, by simp [hu, hF0]⟩
  · rw [continuousOn_iff_continuous_restrict]
    refine (continuous_subtype_val.comp F.continuous).congr fun u => ?_
    simp
  · intro u hu
    simp only [hu, dite_true]
    exact congrArg Subtype.val (congrFun hF ⟨u, hu⟩)

theorem lift_uniqueE {E : Type} [TopologicalSpace E] {Ω : Set E} (hc : IsPreconnected Ω) (hne : Ω.Nonempty) {q f g : E → σ → ℂ} (hQ : ∀ u ∈ Ω, q u ∈ D.Q)
    (hf : D.LiftOn Ω q f) (hg : D.LiftOn Ω q g) : ∃ w, ∀ u ∈ Ω, g u = D.act w (f u) := by
  obtain ⟨u0, hu0⟩ := hne
  obtain ⟨w, hw⟩ := D.orbit ((hf.2 u0 hu0).trans (hg.2 u0 hu0).symm)
  refine ⟨w, fun u hu => ?_⟩
  have cov := D.covering.isCoveringMap_restrictPreimage
  have hcont : Continuous (D.act w) := (D.act w).continuous_of_finiteDimensional
  haveI : PreconnectedSpace Ω := isPreconnected_iff_preconnectedSpace.mp hc
  let g' : Ω → D.P ⁻¹' D.Q := fun u => ⟨g u, by rw [Set.mem_preimage, hg.2 u u.2]; exact hQ u u.2⟩
  let f' : Ω → D.P ⁻¹' D.Q := fun u => ⟨D.act w (f u), by rw [Set.mem_preimage, P_act, hf.2 u u.2]; exact hQ u u.2⟩
  have := cov.eq_of_comp_eq (g₁ := g') (g₂ := f') (hg.1.restrict.subtype_mk _) ((hcont.comp hf.1.restrict).subtype_mk _)
    (by funext u; exact Subtype.ext ((hg.2 u u.2).trans ((D.P_act w _).trans (hf.2 u u.2)).symm)) ⟨u0, hu0⟩ (Subtype.ext hw.symm)
  exact congrArg Subtype.val (congrFun this ⟨u, hu⟩)

variable {D}

theorem reg_unique {z x : σ → ℂ} (hQ : z ∈ D.Q) (hx : D.P x = z) {w w' : W} (h : D.act w x = D.act w' x) : w = w' := by
  have h1 : D.act (w'⁻¹ * w) x = x := by rw [act_mul, h, act_inv_act]
  have := (D.mem_Q x).mp (hx ▸ hQ) _ h1
  exact (inv_mul_eq_one.mp this).symm

/-- two lifts on a preconnected set that agree at a point agree -/
theorem lift_eqE {E : Type} [TopologicalSpace E] {Ω : Set E} (hc : IsPreconnected Ω) {q f g : E → σ → ℂ} (hQ : ∀ u ∈ Ω, q u ∈ D.Q)
    (hf : D.LiftOn Ω q f) (hg : D.LiftOn Ω q g) {u0 : E} (h0 : u0 ∈ Ω) (h : f u0 = g u0) : ∀ u ∈ Ω, f u = g u := by
  obtain ⟨w, hw⟩ := D.lift_uniqueE hc ⟨u0, h0⟩ hQ hf hg
  have : w = 1 := reg_unique (hQ u0 h0) (hf.2 u0 h0) (by rw [← hw u0 h0, act_one, h])
  intro u hu; rw [hw u hu, this, act_one]

theorem LiftOn.mono {E : Type} [TopologicalSpace E] {Ω Ω' : Set E} {q f : E → σ → ℂ} (h : D.LiftOn Ω q f) (hs : Ω' ⊆ Ω) : D.LiftOn Ω' q f :=
  ⟨h.1.mono hs, fun u hu => h.2 u (hs hu)⟩

theorem LiftOn.act {E : Type} [TopologicalSpace E] {Ω : Set E} {q f : E → σ → ℂ} (h : D.LiftOn Ω q f) (w : W) : D.LiftOn Ω q (fun u => D.act w (f u)) :=
  ⟨((D.act w).continuous_of_finiteDimensional).comp_continuousOn h.1, fun u hu => by rw [P_act]; exact h.2 u hu⟩

variable (D)

/-- the line through `z` -/
noncomputable def ql (z : σ → ℂ) (s : ℂ) : σ → ℂ := z - s • D.e

theorem ql_cont (z : σ → ℂ) : Continuous (D.ql z) := by unfold ql; fun_prop

/-- a normalized lift near infinity, in the logarithmic coordinate -/
structure IsCh (z : σ → ℂ) (ρ : ℝ) (ξ : ℂ → σ → ℂ) : Prop where
  cont : ContinuousOn ξ {w | ρ < w.re}
  lift : ∀ w : ℂ, ρ < w.re → D.P (ξ w) = D.ql z (Complex.exp w)
  reg : ∀ w : ℂ, ρ < w.re → D.ql z (Complex.exp w) ∈ D.Q
  per : ∀ w : ℂ, ρ < w.re → ξ (w + 2 * Real.pi * Complex.I) = D.act D.c (ξ w)
  asym : Tendsto (fun w => ξ w - Complex.exp (w / D.h) • D.v1) (comap Complex.re atTop) (𝓝 0)

theorem smul_Q {t : ℂ} (ht : t ≠ 0) {x : σ → ℂ} (h : D.P x ∈ D.Q) : D.P (t • x) ∈ D.Q := by
  rw [mem_Q] at h ⊢
  intro w hw
  rw [map_smul] at hw
  exact h w (smul_right_injective _ ht hw)

/-- a chart that is uniform on a ball -/
theorem inftyU (z0 : σ → ℂ) : ∃ (ρ : ℝ) (ξ : (σ → ℂ) → ℂ → σ → ℂ), (∀ z ∈ Metric.ball z0 1, D.IsCh z ρ (ξ z)) ∧
    ContinuousOn (fun x : (σ → ℂ) × ℂ => ξ x.1 x.2) (Metric.ball z0 1 ×ˢ {w | ρ < w.re}) := by
  have hP := D.P_v1
  have hc := D.c_v1
  have hreg := D.v1_reg
  set v1 := D.v1
  have hh := D.h_pos
  have hhC : (D.h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hhR : (0 : ℝ) < D.h := by exact_mod_cast hh
  have hQ : D.P v1 ∈ D.Q := (D.mem_Q v1).mpr hreg
  have hs := D.hasStrict' v1 hQ
  let ψ := hs.toOpenPartialHomeomorph D.P
  have hψs : v1 ∈ ψ.source := hs.mem_toOpenPartialHomeomorph_source
  have hψ : ∀ x, ψ x = D.P x := fun _ => rfl
  let N : Set (σ → ℂ) := {x | x ∈ ψ.source ∧ D.ze • D.act D.c⁻¹ x ∈ ψ.source}
  have hcont : Continuous (fun x => D.ze • D.act D.c⁻¹ x) := ((D.act D.c⁻¹).continuous_of_finiteDimensional).const_smul D.ze
  have hNo : IsOpen N := ψ.open_source.inter (ψ.open_source.preimage hcont)
  have hvN : v1 ∈ N := by
    refine ⟨hψs, ?_⟩
    have : D.ze • D.act D.c⁻¹ v1 = v1 := by
      rw [← map_smul, show D.ze • v1 = D.act D.c v1 from hc.symm, act_inv_act]
    simpa only [this] using hψs
  let T : Set (σ → ℂ) := (ψ.target ∩ ψ.symm ⁻¹' N) ∩ D.Q
  have hTo : IsOpen T := (ψ.isOpen_inter_preimage_symm hNo).inter D.isOpen_Q
  have hψe : ψ.symm (-D.e) = v1 := by rw [← hP, ← hψ, ψ.left_inv hψs]
  have hvT : -D.e ∈ T := by
    rw [← hP]
    refine ⟨⟨ψ.map_source hψs, ?_⟩, hQ⟩
    rw [Set.mem_preimage, ← hψ, ψ.left_inv hψs]; exact hvN
  let k : (σ → ℂ) × ℂ → σ → ℂ := fun x => -D.e + D.sc x.2 x.1
  have hkc : Continuous k := by simp only [k]; unfold sc; fun_prop
  have hk0 : ∀ z, k (z, 0) = -D.e := fun z => by
    simp only [k]
    rw [show D.sc 0 z = 0 from funext fun k => by have := D.d_ge k; simp [sc]; omega, add_zero]
  obtain ⟨u, v, hu, hv, hsu, htv, huv⟩ := generalized_tube_lemma (isCompact_closedBall z0 1) (isCompact_singleton (x := (0 : ℂ))) (hTo.preimage hkc) (by
    rintro ⟨z, t⟩ ⟨-, ht⟩
    have ht : t = 0 := ht
    subst ht; rw [Set.mem_preimage, hk0]; exact hvT)
  obtain ⟨δ, hδ, hδv⟩ := Metric.isOpen_iff.mp hv 0 (htv rfl)
  let ρ : ℝ := D.h * Real.log (1 / δ)
  have hbig : ∀ w : ℂ, ρ < w.re → 1 / δ < ‖Complex.exp (w / D.h)‖ := by
    intro w hw
    rw [Complex.norm_exp, ← Real.log_lt_iff_lt_exp (by positivity)]
    have : (w / D.h).re = w.re / D.h := by rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]
    rw [this, lt_div_iff₀ hhR, mul_comm]; exact hw
  have hkT : ∀ z ∈ Metric.ball z0 1, ∀ t : ℂ, 1 / δ < ‖t‖ → k (z, t⁻¹) ∈ T := by
    intro z hz t ht
    refine huv ⟨hsu (Metric.ball_subset_closedBall hz), hδv ?_⟩
    rw [Metric.mem_ball, dist_zero_right, norm_inv]
    exact inv_lt_of_inv_lt₀ hδ (by rwa [one_div] at ht)
  have hF : ∀ z ∈ Metric.ball z0 1, ∀ t : ℂ, 1 / δ < ‖t‖ → D.P (t • ψ.symm (k (z, t⁻¹))) = z + (-t ^ D.h) • D.e ∧
      (D.ze * t) • ψ.symm (k (z, (D.ze * t)⁻¹)) = D.act D.c (t • ψ.symm (k (z, t⁻¹))) := by
    intro z hz t ht
    have ht0 : t ≠ 0 := fun h => by rw [h, norm_zero] at ht; exact absurd ht (not_lt.mpr (by positivity))
    have h1 : D.P (ψ.symm (k (z, t⁻¹))) = k (z, t⁻¹) := ψ.right_inv (hkT z hz t ht).1.1
    constructor
    · rw [P_smul, h1, sc_add, ← sc_mul, mul_inv_cancel₀ ht0, sc_e, add_comm]
      congr 1; funext j; simp [sc]
    · have hzt : 1 / δ < ‖D.ze * t‖ := by rw [norm_mul, D.ze_norm, one_mul]; exact ht
      have h2 : D.P (ψ.symm (k (z, (D.ze * t)⁻¹))) = k (z, (D.ze * t)⁻¹) := ψ.right_inv (hkT z hz _ hzt).1.1
      have h3 : D.ze • D.act D.c⁻¹ (ψ.symm (k (z, (D.ze * t)⁻¹))) ∈ ψ.source := (hkT z hz _ hzt).1.2.2
      have h4 : D.P (D.ze • D.act D.c⁻¹ (ψ.symm (k (z, (D.ze * t)⁻¹)))) = k (z, t⁻¹) := by
        rw [P_smul, P_act, h2, sc_add, ← sc_mul, sc_e, D.ze_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ D.ze_ne, one_mul, neg_one_smul]
      have h5 : ψ.symm (k (z, t⁻¹)) = D.ze • D.act D.c⁻¹ (ψ.symm (k (z, (D.ze * t)⁻¹))) := by rw [← h4, ← hψ, ψ.left_inv h3]
      rw [h5, map_smul, map_smul, D.act_act_inv, smul_smul, mul_comm t]
  have hexp : ∀ w : ℂ, Complex.exp (w / D.h) ^ D.h = Complex.exp w := fun w => by
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hhC]
  refine ⟨ρ, fun z w => Complex.exp (w / D.h) • ψ.symm (k (z, (Complex.exp (w / D.h))⁻¹)), fun z hz => ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have e1 : Continuous fun w : ℂ => Complex.exp (w / D.h) := by fun_prop
    have e2 : Continuous fun w : ℂ => k (z, (Complex.exp (w / D.h))⁻¹) := hkc.comp (continuous_const.prodMk (e1.inv₀ fun w => Complex.exp_ne_zero _))
    exact e1.continuousOn.smul (ψ.continuousOn_symm.comp e2.continuousOn fun w hw => (hkT z hz _ (hbig w hw)).1.1)
  · intro w hw
    beta_reduce
    rw [(hF z hz _ (hbig w hw)).1, hexp, neg_smul, ← sub_eq_add_neg]; rfl
  · intro w hw
    have h1 := (hF z hz _ (hbig w hw)).1
    rw [hexp, neg_smul, ← sub_eq_add_neg] at h1
    change z - Complex.exp w • D.e ∈ D.Q
    rw [← h1]
    refine D.smul_Q (Complex.exp_ne_zero _) ?_
    have h2 := hkT z hz _ (hbig w hw)
    rw [← hψ, ψ.right_inv h2.1.1]; exact h2.2
  · intro w hw
    beta_reduce
    rw [← (hF z hz _ (hbig w hw)).2]
    have : Complex.exp ((w + 2 * Real.pi * Complex.I) / D.h) = D.ze * Complex.exp (w / D.h) := by
      rw [ze, ← Complex.exp_add]; congr 1; field_simp; ring
    rw [this]
  · -- the sharp asymptotic form
    let k0 : ℂ → σ → ℂ := fun s => k (z, s)
    have hk00 : k0 0 = -D.e := hk0 z
    have hd : ∃ d : σ → ℂ, Tendsto (fun t : ℂ => t • ψ.symm (k (z, t⁻¹)) - t • v1) (Bornology.cobounded ℂ) (𝓝 d) := by
      have h1 : DifferentiableAt ℂ ψ.symm (k0 0) := by
        rw [hk00, ← hP]; exact hs.to_localInverse.hasFDerivAt.differentiableAt
      have h2 : DifferentiableAt ℂ k0 0 := by
        rw [differentiableAt_pi]; intro i; simp only [k0, k, sc]
        change DifferentiableAt ℂ (fun s : ℂ => (-D.e) i + s ^ D.d i * z i) 0
        fun_prop
      have h3 := (h1.comp (0 : ℂ) h2).hasDerivAt
      have h4 := h3.tendsto_slope
      refine ⟨_, (h4.comp (tendsto_inv₀_cobounded' (α := ℂ))).congr' ?_⟩
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with t ht
      have ht : t ≠ 0 := fun h => by rw [h, norm_zero] at ht; linarith
      simp only [Function.comp, slope, sub_zero, inv_inv, vsub_eq_sub, hk00, hψe]
      rw [smul_sub]
    obtain ⟨d, hd⟩ := hd
    have h1 : Tendsto (fun t : ℂ => D.ze * t) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      simpa [norm_mul, D.ze_norm] using tendsto_norm_cobounded_atTop (E := ℂ)
    have h2 := hd.comp h1
    have h3 : Tendsto (fun t : ℂ => D.act D.c (t • ψ.symm (k (z, t⁻¹)) - t • v1)) (Bornology.cobounded ℂ) (𝓝 (D.act D.c d)) :=
      ((D.act D.c).continuous_of_finiteDimensional.tendsto d).comp hd
    have h4 : D.act D.c d = d := by
      refine tendsto_nhds_unique (h3.congr' ?_) h2
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (1 / δ)] with t ht
      simp only [Function.comp]
      rw [(hF z hz t ht).2, map_sub, map_smul _ t v1, hc, smul_smul, mul_comm t]
    rw [D.c_fix d h4] at hd
    have h5 : Tendsto (fun w : ℂ => Complex.exp (w / D.h)) (comap Complex.re atTop) (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      have : (fun w : ℂ => ‖Complex.exp (w / D.h)‖) = fun w => Real.exp (w.re / D.h) := by
        funext w; rw [Complex.norm_exp, ← Complex.ofReal_natCast, Complex.div_ofReal_re]
      rw [this]
      exact Real.tendsto_exp_atTop.comp ((tendsto_comap (f := Complex.re) (x := atTop)).atTop_div_const hhR)
    exact hd.comp h5
  · have e1 : Continuous fun x : (σ → ℂ) × ℂ => Complex.exp (x.2 / D.h) := by fun_prop
    have e2 : Continuous fun x : (σ → ℂ) × ℂ => k (x.1, (Complex.exp (x.2 / D.h))⁻¹) := hkc.comp (continuous_fst.prodMk (e1.inv₀ fun x => Complex.exp_ne_zero _))
    exact e1.continuousOn.smul (ψ.continuousOn_symm.comp e2.continuousOn fun x hx => (hkT x.1 hx.1 _ (hbig x.2 hx.2)).1.1)

variable {D}

/-- the chart is unique -/
theorem ch_uniq {z : σ → ℂ} {ρ ρ' : ℝ} {ξ ξ' : ℂ → σ → ℂ} (h : D.IsCh z ρ ξ) (h' : D.IsCh z ρ' ξ') : ∀ w : ℂ, max ρ ρ' < w.re → ξ w = ξ' w := by
  set r := max ρ ρ' with hr
  have hr1 : ρ ≤ r := le_max_left _ _
  have hr2 : ρ' ≤ r := le_max_right _ _
  have hL : D.LiftOn {w : ℂ | r < w.re} (fun w => D.ql z (Complex.exp w)) ξ := ⟨h.cont.mono fun w hw => hr1.trans_lt hw, fun w hw => h.lift w (hr1.trans_lt hw)⟩
  have hL' : D.LiftOn {w : ℂ | r < w.re} (fun w => D.ql z (Complex.exp w)) ξ' := ⟨h'.cont.mono fun w hw => hr2.trans_lt hw, fun w hw => h'.lift w (hr2.trans_lt hw)⟩
  obtain ⟨g, hg⟩ := D.lift_uniqueE (right_convex r).isPreconnected ⟨((r + 1 : ℝ) : ℂ), by change r < ((r + 1 : ℝ) : ℂ).re; rw [Complex.ofReal_re]; linarith⟩
    (fun w hw => h.reg w (hr1.trans_lt hw)) hL hL'
  have hg1 : g = 1 := by
    refine D.v1_reg g ?_
    have h1 : Tendsto (fun w : ℂ => (ξ' w - Complex.exp (w / D.h) • D.v1) - D.act g (ξ w - Complex.exp (w / D.h) • D.v1)) (comap Complex.re atTop) (𝓝 (0 - D.act g 0)) :=
      h'.asym.sub (((D.act g).continuous_of_finiteDimensional.tendsto _).comp h.asym)
    rw [map_zero, sub_zero] at h1
    have h2 : Tendsto (fun x : ℝ => ((x : ℝ) : ℂ)) atTop (comap Complex.re atTop) := by
      rw [tendsto_comap_iff]; exact tendsto_id.congr fun x => (Complex.ofReal_re x).symm
    have h3 := h1.comp h2
    have h4 : Tendsto (fun x : ℝ => D.act g D.v1 - D.v1) atTop (𝓝 ((0 : ℂ) • 0)) := by
      have h5 : Tendsto (fun x : ℝ => Complex.exp (-((x : ℂ) / D.h))) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hh : (0 : ℝ) < D.h := by exact_mod_cast D.h_pos
        have : (fun x : ℝ => ‖Complex.exp (-((x : ℂ) / D.h))‖) = fun x : ℝ => Real.exp (-(x / D.h)) := by
          funext x; rw [Complex.norm_exp]; congr 1
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_div, ← Complex.ofReal_neg, Complex.ofReal_re]
        rw [this]
        exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const hh)
      refine (h5.smul h3).congr' ?_
      filter_upwards [eventually_gt_atTop r] with x hx
      simp only [Function.comp]
      rw [hg x (by change r < ((x : ℝ) : ℂ).re; rwa [Complex.ofReal_re]), map_sub, sub_sub_sub_cancel_left, map_smul, ← smul_sub, smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul]
    rw [smul_zero] at h4
    exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h4)
  intro w hw; rw [hg w hw, hg1, act_one]

/-- the flat section of a labelled point is a chart -/
theorem WL.ch {M : ℕ} (hM : 1 ≤ M) {a : ℤ → W} {p : σ → ℂ} {f : ℂ → σ → ℂ} (h : D.WL M a p f) (hp : D.Rts M p) : D.IsCh p 0 f :=
  ⟨fun w hw => (h.an2 w hw).continuousAt.continuousWithinAt, fun w hw => h.lift w (Or.inl (ne_of_gt hw)), fun w hw => qe_Q hM hp (Or.inl (ne_of_gt hw)), fun w _ => h.per w, h.asym⟩

end CDat

end NCL.CRG

end

